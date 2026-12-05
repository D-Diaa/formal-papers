module

public import PaperLib.Dynamics.SymbolicDynamics.BratteliVershik.Vershik
public import PaperLib.Dynamics.SymbolicDynamics.Subshift

/-!
# Symbolic Codings, Depth Pairs, and Inherent Expansiveness of Bratteli--Vershik Systems

This module develops two-sided symbolic codings of ordered Bratteli--Vershik transformations on the
non-extremal locus `EdgeOrdering.NonExtremal`, the associated closed coding subshifts and vertex
substitution words `EdgeOrdering.vertexWord`, bilateral and inherent expansiveness, depth-$i$ pairs,
the depth-pair criterion for bilateral expansiveness, level-$(i + 1)$ vertex separation of depth-$i$
pairs, non-expansiveness of `PaperLib.Dynamics.dyadicDiagram`, and the nontrivial inherently
expansive diagram `PaperLib.Dynamics.fibonacciDiagram`.

## Main declarations

- `PaperLib.Dynamics.EdgeOrdering.pathCoding`, `PaperLib.Dynamics.EdgeOrdering.edgeCoding`,
  `PaperLib.Dynamics.EdgeOrdering.vertCoding`, `PaperLib.Dynamics.EdgeOrdering.codingSubshift`,
  `PaperLib.Dynamics.EdgeOrdering.vertexWord`: two-sided root-path, edge, and vertex codings with
  shift equivariance, continuity, Borel measurability, closed coding subshifts, and recursive
  vertex substitution words.
- `PaperLib.Dynamics.EdgeOrdering.IsBilaterallyExpansiveAt`,
  `PaperLib.Dynamics.EdgeOrdering.IsBilaterallyExpansive`,
  `PaperLib.Dynamics.BratteliDiagram.IsInherentlyExpansive`,
  `PaperLib.Dynamics.EdgeOrdering.IsDepthPair`: bilateral expansiveness on the generic locus,
  inherent expansiveness across all edge orderings, and depth-$i$ pairs with orbit-shift and
  opposite-ordering invariance.
- `PaperLib.Dynamics.EdgeOrdering.isBilaterallyExpansiveAt_iff_no_depthPair`: depth-pair
  characterization of bilateral expansiveness at any level `N : ℕ`.
- `PaperLib.Dynamics.EdgeOrdering.exists_vert_succ_ne_of_isDepthPair`,
  `PaperLib.Dynamics.EdgeOrdering.exists_vert_succ_ne_of_isDepthPair_of_two_le_card_V`:
  level-$(i + 1)$ vertex separation for generic depth-$i$ pairs when `2 ≤ Nat.card (B.V (i + 1))`.
- `PaperLib.Dynamics.dyadicDiagram_exists_depthPair`,
  `PaperLib.Dynamics.not_isBilaterallyExpansive_dyadicDiagram`,
  `PaperLib.Dynamics.not_isInherentlyExpansive_dyadicDiagram`,
  `PaperLib.Dynamics.fibonacciDiagram`, `PaperLib.Dynamics.fibonacciDiagram_isInherentlyExpansive`:
  separation witnesses showing `dyadicDiagram` admits depth-$i$ pairs at every level for every
  ordering (hence is not inherently expansive) while `fibonacciDiagram` is topologically transitive
  and bilaterally $1$-expansive for every ordering (hence inherently expansive).
-/

public section

open Function MeasureTheory Set
open scoped Topology

universe u v

namespace PaperLib.Dynamics

namespace EdgeOrdering

/-! ### 1. Two-sided symbolic codings, continuity, measurability, and coding subshifts -/

section SymbolicCodings

variable {B : BratteliDiagram.{u, v}}

/-- Two-sided root-path $k$-coding map $\pi_k : X_B \setminus X'_\xi \to (P_k)^{\mathbb{Z}}$,
recording the length-$k$ root-path prefix of each Vershik iterate `ξ.iter x.2 m`. -/
noncomputable def pathCoding (ξ : EdgeOrdering B) (k : ℕ) (x : ξ.NonExtremal) :
    ℤ → B.RootPath k :=
  fun m ↦ (ξ.iter x.2 m).prefixPath k

theorem pathCoding_def (ξ : EdgeOrdering B) (k : ℕ) (x : ξ.NonExtremal) :
    ξ.pathCoding k x = fun m ↦ (ξ.iter x.2 m).prefixPath k := by rfl

@[simp, grind =]
theorem pathCoding_apply (ξ : EdgeOrdering B) (k : ℕ) (x : ξ.NonExtremal) (m : ℤ) :
    ξ.pathCoding k x m = (ξ.iter x.2 m).prefixPath k := by rfl

/-- Two-sided level-$(n + 1)$ edge coding map recording the level-$n$ edge of each iterate
`ξ.iter x.2 m`. -/
noncomputable def edgeCoding (ξ : EdgeOrdering B) (n : ℕ) (x : ξ.NonExtremal) : ℤ → B.E n :=
  fun m ↦ (ξ.iter x.2 m).edge n

theorem edgeCoding_def (ξ : EdgeOrdering B) (n : ℕ) (x : ξ.NonExtremal) :
    ξ.edgeCoding n x = fun m ↦ (ξ.iter x.2 m).edge n := by rfl

@[simp, grind =]
theorem edgeCoding_apply (ξ : EdgeOrdering B) (n : ℕ) (x : ξ.NonExtremal) (m : ℤ) :
    ξ.edgeCoding n x m = (ξ.iter x.2 m).edge n := by rfl

/-- Two-sided level-$n$ vertex coding map recording the level-$n$ vertex of each iterate
`ξ.iter x.2 m`. -/
noncomputable def vertCoding (ξ : EdgeOrdering B) (n : ℕ) (x : ξ.NonExtremal) : ℤ → B.V n :=
  fun m ↦ (ξ.iter x.2 m).vert n

theorem vertCoding_def (ξ : EdgeOrdering B) (n : ℕ) (x : ξ.NonExtremal) :
    ξ.vertCoding n x = fun m ↦ (ξ.iter x.2 m).vert n := by rfl

@[simp, grind =]
theorem vertCoding_apply (ξ : EdgeOrdering B) (n : ℕ) (x : ξ.NonExtremal) (m : ℤ) :
    ξ.vertCoding n x m = (ξ.iter x.2 m).vert n := by rfl

@[grind =]
theorem pathCoding_take (ξ : EdgeOrdering B) {m k : ℕ} (h : m ≤ k) (x : ξ.NonExtremal) (t : ℤ) :
    (ξ.pathCoding k x t).take m h = ξ.pathCoding m x t :=
  (ξ.iter x.2 t).prefixPath_take h

theorem pathCoding_eq_of_le (ξ : EdgeOrdering B) {m k : ℕ} (h : m ≤ k) {x y : ξ.NonExtremal}
    (hxy : ξ.pathCoding k x = ξ.pathCoding k y) :
    ξ.pathCoding m x = ξ.pathCoding m y := by
  funext t
  rw [← ξ.pathCoding_take h x t, ← ξ.pathCoding_take h y t, hxy]

@[grind =]
theorem target_pathCoding (ξ : EdgeOrdering B) (n : ℕ) (x : ξ.NonExtremal) (m : ℤ) :
    (ξ.pathCoding n x m).target = ξ.vertCoding n x m :=
  (ξ.iter x.2 m).prefixPath_target n

@[grind =]
theorem src_edgeCoding (ξ : EdgeOrdering B) (n : ℕ) (x : ξ.NonExtremal) (m : ℤ) :
    B.src n (ξ.edgeCoding n x m) = ξ.vertCoding n x m :=
  (ξ.iter x.2 m).src_edge n

@[grind =]
theorem tgt_edgeCoding (ξ : EdgeOrdering B) (n : ℕ) (x : ξ.NonExtremal) (m : ℤ) :
    B.tgt n (ξ.edgeCoding n x m) = ξ.vertCoding (n + 1) x m :=
  (ξ.iter x.2 m).tgt_edge n

/-- Equality of $(k + 1)$-codings is equivalent to equality of $k$-codings together with equality
of level-$k$ edge codings. -/
theorem pathCoding_succ_eq_iff (ξ : EdgeOrdering B) (k : ℕ) {x y : ξ.NonExtremal} :
    ξ.pathCoding (k + 1) x = ξ.pathCoding (k + 1) y ↔
      ξ.pathCoding k x = ξ.pathCoding k y ∧ ξ.edgeCoding k x = ξ.edgeCoding k y := by
  refine ⟨fun h ↦ ⟨ξ.pathCoding_eq_of_le (Nat.le_succ k) h, ?_⟩, fun ⟨hk, he⟩ ↦ ?_⟩
  · funext m
    have hm := congrArg (fun p : B.RootPath (k + 1) ↦ p.edge (Fin.last k)) (congrFun h m)
    simpa only [pathCoding_apply, BratteliDiagram.PathSpace.prefixPath_edge, Fin.val_last,
      edgeCoding_apply] using hm
  · funext m
    refine BratteliDiagram.RootPath.ext_edge fun j ↦ Fin.lastCases ?_ (fun r ↦ ?_) j
    · simpa only [pathCoding_apply, BratteliDiagram.PathSpace.prefixPath_edge, Fin.val_last,
        edgeCoding_apply] using congrFun he m
    · have hr := congrArg (fun p : B.RootPath k ↦ p.edge r) (congrFun hk m)
      simpa only [pathCoding_apply, BratteliDiagram.PathSpace.prefixPath_edge,
        Fin.val_castSucc] using hr

private lemma iter_vershikEquiv_eq (ξ : EdgeOrdering B) (x : ξ.NonExtremal) (m : ℤ) :
    ξ.iter (ξ.vershikEquiv x).2 m = ξ.iter x.2 (1 + m) := by
  rw [ξ.iter_def, ξ.iter_def, add_comm, zpow_add, zpow_one]; rfl

/-- Shift equivariance of `pathCoding` under integer iterates `ξ.iter`. -/
theorem pathCoding_iter (ξ : EdgeOrdering B) (k : ℕ) (x : ξ.NonExtremal) (g : ℤ) :
    ξ.pathCoding k ⟨ξ.iter x.2 g, ξ.iter_not_mem_exceptionalMinMax x.2 g⟩ =
      SymbolicDynamics.FullShift.shift g (ξ.pathCoding k x) := by
  funext m
  rw [pathCoding_apply, ← ξ.iter_add x.2 g m, SymbolicDynamics.FullShift.shift_apply,
    pathCoding_apply]

/-- Shift equivariance of `pathCoding` under `ξ.vershikEquiv`. -/
theorem pathCoding_vershikEquiv (ξ : EdgeOrdering B) (k : ℕ) (x : ξ.NonExtremal) :
    ξ.pathCoding k (ξ.vershikEquiv x) =
      SymbolicDynamics.FullShift.shift (1 : ℤ) (ξ.pathCoding k x) := by
  funext m
  rw [pathCoding_apply, ξ.iter_vershikEquiv_eq x m, SymbolicDynamics.FullShift.shift_apply,
    pathCoding_apply]

/-- Time-reversal identity for `pathCoding` under the opposite ordering `ξ.op`. -/
theorem pathCoding_op (ξ : EdgeOrdering B) (k : ℕ) (x : ξ.NonExtremal)
    (hxop : x.1 ∉ ξ.op.exceptionalMinMax := by rw [op_exceptionalMinMax]; exact x.2) :
    ξ.op.pathCoding k ⟨x.1, hxop⟩ = fun m ↦ ξ.pathCoding k x (-m) := by
  funext m; rw [pathCoding_apply, pathCoding_apply, ξ.op_iter x.2 hxop m]

/-- Shift equivariance of `edgeCoding` under integer iterates `ξ.iter`. -/
theorem edgeCoding_iter (ξ : EdgeOrdering B) (n : ℕ) (x : ξ.NonExtremal) (g : ℤ) :
    ξ.edgeCoding n ⟨ξ.iter x.2 g, ξ.iter_not_mem_exceptionalMinMax x.2 g⟩ =
      SymbolicDynamics.FullShift.shift g (ξ.edgeCoding n x) := by
  funext m
  rw [edgeCoding_apply, ← ξ.iter_add x.2 g m, SymbolicDynamics.FullShift.shift_apply,
    edgeCoding_apply]

/-- Shift equivariance of `edgeCoding` under `ξ.vershikEquiv`. -/
theorem edgeCoding_vershikEquiv (ξ : EdgeOrdering B) (n : ℕ) (x : ξ.NonExtremal) :
    ξ.edgeCoding n (ξ.vershikEquiv x) =
      SymbolicDynamics.FullShift.shift (1 : ℤ) (ξ.edgeCoding n x) := by
  funext m
  rw [edgeCoding_apply, ξ.iter_vershikEquiv_eq x m, SymbolicDynamics.FullShift.shift_apply,
    edgeCoding_apply]

/-- Time-reversal identity for `edgeCoding` under the opposite ordering `ξ.op`. -/
theorem edgeCoding_op (ξ : EdgeOrdering B) (n : ℕ) (x : ξ.NonExtremal)
    (hxop : x.1 ∉ ξ.op.exceptionalMinMax := by rw [op_exceptionalMinMax]; exact x.2) :
    ξ.op.edgeCoding n ⟨x.1, hxop⟩ = fun m ↦ ξ.edgeCoding n x (-m) := by
  funext m; rw [edgeCoding_apply, edgeCoding_apply, ξ.op_iter x.2 hxop m]

/-- Shift equivariance of `vertCoding` under integer iterates `ξ.iter`. -/
theorem vertCoding_iter (ξ : EdgeOrdering B) (n : ℕ) (x : ξ.NonExtremal) (g : ℤ) :
    ξ.vertCoding n ⟨ξ.iter x.2 g, ξ.iter_not_mem_exceptionalMinMax x.2 g⟩ =
      SymbolicDynamics.FullShift.shift g (ξ.vertCoding n x) := by
  funext m
  rw [vertCoding_apply, ← ξ.iter_add x.2 g m, SymbolicDynamics.FullShift.shift_apply,
    vertCoding_apply]

/-- Shift equivariance of `vertCoding` under `ξ.vershikEquiv`. -/
theorem vertCoding_vershikEquiv (ξ : EdgeOrdering B) (n : ℕ) (x : ξ.NonExtremal) :
    ξ.vertCoding n (ξ.vershikEquiv x) =
      SymbolicDynamics.FullShift.shift (1 : ℤ) (ξ.vertCoding n x) := by
  funext m
  rw [vertCoding_apply, ξ.iter_vershikEquiv_eq x m, SymbolicDynamics.FullShift.shift_apply,
    vertCoding_apply]

/-- Time-reversal identity for `vertCoding` under the opposite ordering `ξ.op`. -/
theorem vertCoding_op (ξ : EdgeOrdering B) (n : ℕ) (x : ξ.NonExtremal)
    (hxop : x.1 ∉ ξ.op.exceptionalMinMax := by rw [op_exceptionalMinMax]; exact x.2) :
    ξ.op.vertCoding n ⟨x.1, hxop⟩ = fun m ↦ ξ.vertCoding n x (-m) := by
  funext m; rw [vertCoding_apply, vertCoding_apply, ξ.op_iter x.2 hxop m]

private lemma vershikEquiv_val_eq_vershikSuccEquiv (ξ : EdgeOrdering B) (x : ξ.NonExtremal) :
    (ξ.vershikEquiv x).1 =
      (ξ.vershikSuccEquiv ⟨x.1, fun hm ↦ x.2 (ξ.maxPaths_subset_exceptionalMinMax hm)⟩).1 := by
  have hx_not_max : x.1 ∉ ξ.maxPaths := fun hm ↦ x.2 (ξ.maxPaths_subset_exceptionalMinMax hm)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ¬ ξ.IsMaxEdge n (x.1.edge n) := by
    by_contra! hall; exact hx_not_max (mem_maxPaths_iff.2 hall)
  have hne_max : x.1.finPrefix (n + 1) ≠ ξ.maxFinPath (n + 1) (x.1.vert (n + 1)) := by
    intro heq
    have hm := ξ.eq_maxFinPath_iff.1 heq (Fin.last n)
    exact hn (by simpa only [BratteliDiagram.PathSpace.coe_finPrefix,
      BratteliDiagram.PathSpace.prefixPath_edge, Fin.val_last] using hm)
  have hlt :
      (ξ.lexEquiv (n + 1) (x.1.vert (n + 1)) (x.1.finPrefix (n + 1))).val + 1 <
        B.dim (n + 1) (x.1.vert (n + 1)) :=
    lt_of_le_of_ne (ξ.lexEquiv (n + 1) (x.1.vert (n + 1)) (x.1.finPrefix (n + 1))).isLt
      (fun heq ↦ hne_max (ξ.lexEquiv_val_succ_eq_dim_iff.1 heq))
  let s : Fin (B.dim (n + 1) (x.1.vert (n + 1))) :=
    ⟨(ξ.lexEquiv (n + 1) (x.1.vert (n + 1)) (x.1.finPrefix (n + 1))).val + 1, hlt⟩
  have h1 : (s : ℤ) - (ξ.lexEquiv (n + 1) (x.1.vert (n + 1)) (x.1.finPrefix (n + 1)) : ℤ) = 1 := by
    dsimp only [s]; omega
  rw [← ξ.iter_one x.2, ← h1, ξ.iter_sub_lexEquiv_eq_replacePrefix x.2 (n + 1) s,
    ξ.vershikSuccEquiv_eq_replacePrefix hx_not_max hlt]

private lemma continuous_vershikEquiv (ξ : EdgeOrdering B) : Continuous ξ.vershikEquiv := by
  refine Continuous.subtype_mk ?_ _
  change Continuous fun x : ξ.NonExtremal ↦ (ξ.vershikEquiv x).1
  rw [funext ξ.vershikEquiv_val_eq_vershikSuccEquiv]
  exact ξ.continuous_vershikSuccEquiv.comp (continuous_subtype_val.subtype_mk _)

private lemma continuous_vershikEquiv_symm (ξ : EdgeOrdering B) :
    Continuous ξ.vershikEquiv.symm := by
  refine Continuous.subtype_mk ?_ _
  change Continuous fun x : ξ.NonExtremal ↦ (ξ.vershikEquiv.symm x).1
  have heq : (fun x : ξ.NonExtremal ↦ (ξ.vershikEquiv.symm x).1) =
      fun x : ξ.NonExtremal ↦
        (ξ.op.vershikEquiv ⟨x.1, by rw [op_exceptionalMinMax]; exact x.2⟩).1 := funext fun x ↦ by
    have hxop : x.1 ∉ ξ.op.exceptionalMinMax := by rw [op_exceptionalMinMax]; exact x.2
    rw [← ξ.iter_neg_one x.2, ← ξ.op_iter x.2 hxop 1, ξ.op.iter_one hxop]
  rw [heq]
  exact (continuous_subtype_val.comp ξ.op.continuous_vershikEquiv).comp
    (continuous_subtype_val.subtype_mk _)

private lemma continuous_vershikEquiv_zpow (ξ : EdgeOrdering B) (m : ℤ) :
    Continuous (fun x : ξ.NonExtremal ↦ (ξ.vershikEquiv ^ m) x) := by
  induction m using Int.induction_on with
  | zero =>
    simp only [zpow_zero, Equiv.Perm.coe_one, id_eq]
    exact continuous_id
  | succ k ih =>
    have heq : (fun x : ξ.NonExtremal ↦ (ξ.vershikEquiv ^ ((k : ℤ) + 1)) x) =
        fun x ↦ ξ.vershikEquiv ((ξ.vershikEquiv ^ (k : ℤ)) x) := funext fun x ↦ by
      rw [add_comm, zpow_add, zpow_one]; rfl
    rw [heq]; exact ξ.continuous_vershikEquiv.comp ih
  | pred k ih =>
    have heq : (fun x : ξ.NonExtremal ↦ (ξ.vershikEquiv ^ (-(k : ℤ) - 1)) x) =
        fun x ↦ ξ.vershikEquiv.symm ((ξ.vershikEquiv ^ (-(k : ℤ))) x) := funext fun x ↦ by
      have hs : -(k : ℤ) - 1 = (-1 : ℤ) + (-(k : ℤ)) := by omega
      rw [hs, zpow_add, zpow_neg_one]; rfl
    rw [heq]; exact ξ.continuous_vershikEquiv_symm.comp ih

/-- For every integer `m`, the iterate map `x ↦ ξ.iter x.2 m` is continuous on `ξ.NonExtremal`. -/
@[fun_prop]
theorem continuous_iter (ξ : EdgeOrdering B) (m : ℤ) :
    Continuous (fun x : ξ.NonExtremal ↦ ξ.iter x.2 m) := by
  have heq : (fun x : ξ.NonExtremal ↦ ξ.iter x.2 m) = fun x ↦ ((ξ.vershikEquiv ^ m) x).1 :=
    funext fun x ↦ ξ.iter_def x.2 m
  rw [heq]; exact continuous_subtype_val.comp (ξ.continuous_vershikEquiv_zpow m)

/-- The root-path $k$-coding map `ξ.pathCoding k` is continuous into the product topology when
`B.RootPath k` carries a discrete topology. -/
@[fun_prop]
theorem continuous_pathCoding (ξ : EdgeOrdering B) (k : ℕ)
    [TopologicalSpace (B.RootPath k)] [DiscreteTopology (B.RootPath k)] :
    Continuous (ξ.pathCoding k) :=
  continuous_pi fun m ↦
    ((continuous_discrete_rng (f := fun x : B.PathSpace ↦ x.prefixPath k)).2 fun p ↦ by
      change IsOpen {x : B.PathSpace | x.prefixPath k = p}
      rw [← B.cylinder_def]
      exact (B.isClopen_cylinder p).isOpen).comp (ξ.continuous_iter m)

/-- The edge coding map `ξ.edgeCoding n` is continuous into the product topology when `B.E n`
carries a discrete topology. -/
@[fun_prop]
theorem continuous_edgeCoding (ξ : EdgeOrdering B) (n : ℕ)
    [TopologicalSpace (B.E n)] [DiscreteTopology (B.E n)] :
    Continuous (ξ.edgeCoding n) :=
  continuous_pi fun m ↦
    (continuous_discrete_rng.2 fun e ↦ isOpen_edge_prop B n (· = e)).comp (ξ.continuous_iter m)

/-- The vertex coding map `ξ.vertCoding n` is continuous into the product topology when `B.V n`
carries a discrete topology. -/
@[fun_prop]
theorem continuous_vertCoding (ξ : EdgeOrdering B) (n : ℕ)
    [TopologicalSpace (B.V n)] [DiscreteTopology (B.V n)] :
    Continuous (ξ.vertCoding n) :=
  continuous_pi fun m ↦
    ((continuous_discrete_rng (f := fun x : B.PathSpace ↦ x.vert n)).2 fun w ↦ by
      change IsOpen {x : B.PathSpace | x.vert n = w}
      rw [← B.vertCylinder_def]
      exact (B.isClopen_vertCylinder n w).isOpen).comp (ξ.continuous_iter m)

private lemma measurable_pi_of_continuous_discrete {X A : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [MeasurableSpace A] (f : X → ℤ → A)
    (hf : ∀ [TopologicalSpace A] [DiscreteTopology A], Continuous f) :
    Measurable f := by
  let _ : TopologicalSpace A := ⊥
  have _ : DiscreteTopology A := ⟨rfl⟩
  rw [measurable_pi_iff]
  intro m S _
  exact (((continuous_apply m).comp hf).isOpen_preimage S (isOpen_discrete S)).measurableSet

/-- The root-path $k$-coding map `ξ.pathCoding k` is Borel measurable for any measurable space
structure on `B.RootPath k`. -/
@[fun_prop]
theorem measurable_pathCoding (ξ : EdgeOrdering B) (k : ℕ) [MeasurableSpace (B.RootPath k)] :
    Measurable (ξ.pathCoding k) :=
  measurable_pi_of_continuous_discrete (ξ.pathCoding k) (ξ.continuous_pathCoding k)

/-- The edge coding map `ξ.edgeCoding n` is Borel measurable for any measurable space structure on
`B.E n`. -/
@[fun_prop]
theorem measurable_edgeCoding (ξ : EdgeOrdering B) (n : ℕ) [MeasurableSpace (B.E n)] :
    Measurable (ξ.edgeCoding n) :=
  measurable_pi_of_continuous_discrete (ξ.edgeCoding n) (ξ.continuous_edgeCoding n)

/-- The vertex coding map `ξ.vertCoding n` is Borel measurable for any measurable space structure on
`B.V n`. -/
@[fun_prop]
theorem measurable_vertCoding (ξ : EdgeOrdering B) (n : ℕ) [MeasurableSpace (B.V n)] :
    Measurable (ξ.vertCoding n) :=
  measurable_pi_of_continuous_discrete (ξ.vertCoding n) (ξ.continuous_vertCoding n)

/-- The range of `ξ.pathCoding k` is invariant under every two-sided shift `shift g` (`g : ℤ`). -/
theorem mapsTo_shift_range_pathCoding (ξ : EdgeOrdering B) (k : ℕ) (g : ℤ) :
    MapsTo (SymbolicDynamics.FullShift.shift g) (range (ξ.pathCoding k))
      (range (ξ.pathCoding k)) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨⟨ξ.iter x.2 g, ξ.iter_not_mem_exceptionalMinMax x.2 g⟩, ξ.pathCoding_iter k x g⟩

/-- The closed two-sided coding subshift $\Sigma_k = \overline{\pi_k(X_B \setminus X'_\xi)}$
associated to the length-$k$ root-path coding of `ξ`. -/
noncomputable def codingSubshift (ξ : EdgeOrdering B) (k : ℕ) [TopologicalSpace (B.RootPath k)] :
    SymbolicDynamics.FullShift.Subshift (B.RootPath k) ℤ :=
  SymbolicDynamics.FullShift.Subshift.ofInvariantClosure (range (ξ.pathCoding k))
    (ξ.mapsTo_shift_range_pathCoding k)

theorem codingSubshift_def (ξ : EdgeOrdering B) (k : ℕ) [TopologicalSpace (B.RootPath k)] :
    ξ.codingSubshift k =
      SymbolicDynamics.FullShift.Subshift.ofInvariantClosure (range (ξ.pathCoding k))
        (ξ.mapsTo_shift_range_pathCoding k) := by rfl

@[simp, norm_cast]
theorem coe_codingSubshift (ξ : EdgeOrdering B) (k : ℕ) [TopologicalSpace (B.RootPath k)] :
    ((ξ.codingSubshift k : SymbolicDynamics.FullShift.Subshift (B.RootPath k) ℤ) :
      Set (ℤ → B.RootPath k)) = closure (range (ξ.pathCoding k)) := by rfl

@[simp, grind =]
theorem mem_codingSubshift_iff (ξ : EdgeOrdering B) (k : ℕ) [TopologicalSpace (B.RootPath k)]
    {ω : ℤ → B.RootPath k} :
    ω ∈ ξ.codingSubshift k ↔ ω ∈ closure (range (ξ.pathCoding k)) := by rfl

theorem pathCoding_mem_codingSubshift (ξ : EdgeOrdering B) (k : ℕ)
    [TopologicalSpace (B.RootPath k)] (x : ξ.NonExtremal) :
    ξ.pathCoding k x ∈ ξ.codingSubshift k :=
  subset_closure ⟨x, rfl⟩

end SymbolicCodings

/-! ### 2. Vertex substitution words -/

section VertexWords

variable {B : BratteliDiagram.{u, v}}

/-- Recursive level-$j$ vertex substitution word `C_j(w)` for a vertex `w : B.V n` at level
`n ≥ j`, obtained by listing directed paths from level `j` to `w` in increasing colexicographic
`ξ`-order and recording their level-$j$ source vertices. -/
noncomputable def vertexWord (ξ : EdgeOrdering B) (j : ℕ) :
    ∀ {n : ℕ}, j ≤ n → B.V n → List (B.V j)
  | 0, h, w => [Nat.eq_zero_of_le_zero h ▸ w]
  | n + 1, h, w =>
    if hEq : j = n + 1 then
      [hEq ▸ w]
    else
      (List.finRange (B.inDeg n w)).flatMap fun i ↦
        ξ.vertexWord j (Nat.le_of_lt_succ (lt_of_le_of_ne h hEq))
          (B.src n ((ξ.label n w).symm i).1)

@[simp, grind =]
theorem vertexWord_self (ξ : EdgeOrdering B) (j : ℕ) (w : B.V j) (h : j ≤ j := le_rfl) :
    ξ.vertexWord j h w = [w] := by
  cases j with | zero => rfl | succ _ => simp [vertexWord]

theorem vertexWord_succ (ξ : EdgeOrdering B) {j n : ℕ} (h : j ≤ n) (w : B.V (n + 1)) :
    ξ.vertexWord j (Nat.le_succ_of_le h) w =
      (List.finRange (B.inDeg n w)).flatMap fun i ↦
        ξ.vertexWord j h (B.src n ((ξ.label n w).symm i).1) := by
  have hne : j ≠ n + 1 := by omega
  simp [vertexWord, hne]

@[simp, grind =]
theorem vertexWord_succ_self (ξ : EdgeOrdering B) (j : ℕ) (w : B.V (j + 1))
    (h : j ≤ j + 1 := Nat.le_succ j) :
    ξ.vertexWord j h w =
      (List.finRange (B.inDeg j w)).map fun i ↦ B.src j ((ξ.label j w).symm i).1 := by
  rw [ξ.vertexWord_succ le_rfl w]
  simp only [vertexWord_self]
  induction List.finRange (B.inDeg j w) with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons, List.singleton_append, List.map_cons, ih]

/-- Transitivity (substitution concatenation) for vertex substitution words across levels
`j ≤ ℓ ≤ n`. -/
theorem vertexWord_trans (ξ : EdgeOrdering B) {j ℓ n : ℕ} (hjℓ : j ≤ ℓ) (hℓn : ℓ ≤ n)
    (w : B.V n) :
    ξ.vertexWord j (hjℓ.trans hℓn) w = (ξ.vertexWord ℓ hℓn w).flatMap (ξ.vertexWord j hjℓ) := by
  induction n, hℓn using Nat.le_induction with
  | base => simp
  | succ k hℓk ih =>
    rw [ξ.vertexWord_succ (hjℓ.trans hℓk) w, ξ.vertexWord_succ hℓk w, List.flatMap_assoc]
    congr 1; funext i; exact ih (B.src k ((ξ.label k w).symm i).1)

private lemma reaches_succ_iff {j k : ℕ} (hjk : j ≤ k) {u : B.V j} {w : B.V (k + 1)} :
    B.Reaches j (k + 1) u w ↔
      ∃ e : B.E k, B.tgt k e = w ∧ B.Reaches j k u (B.src k e) := by
  refine ⟨fun h ↦ ?_, fun ⟨e, he, hr⟩ ↦ he ▸ hr.step e rfl⟩
  have haux : ∀ {n : ℕ} {w' : B.V n}, B.Reaches j n u w' → n = k + 1 →
      ∃ e : B.E k, HEq (B.tgt k e) w' ∧ B.Reaches j k u (B.src k e) := by
    intro n w' hr hn
    cases hr with
    | refl => exact absurd hn (by omega)
    | @step m' _ _ hr' e he =>
      have hm' : m' = k := Nat.succ.inj hn
      subst hm'; exact ⟨e, HEq.rfl, he ▸ hr'⟩
  obtain ⟨e, hew, hre⟩ := haux h rfl
  exact ⟨e, eq_of_heq hew, hre⟩

/-- A vertex `u : B.V j` occurs in `ξ.vertexWord j h w` if and only if `u` reaches `w` in `B`. -/
theorem mem_vertexWord_iff_reaches (ξ : EdgeOrdering B) {j n : ℕ} (h : j ≤ n)
    {u : B.V j} {w : B.V n} :
    u ∈ ξ.vertexWord j h w ↔ B.Reaches j n u w := by
  induction n, h using Nat.le_induction with
  | base => rw [ξ.vertexWord_self, List.mem_singleton, B.reaches_self_iff]
  | succ k hjk ih =>
    rw [ξ.vertexWord_succ hjk w, List.mem_flatMap, reaches_succ_iff hjk]
    refine ⟨?_, ?_⟩
    · rintro ⟨i, -, hu⟩; exact ⟨((ξ.label k w).symm i).1, ((ξ.label k w).symm i).2, ih.1 hu⟩
    · rintro ⟨e, he, hre⟩
      let e' : B.inEdges k w := ⟨e, he⟩
      refine ⟨ξ.label k w e', List.mem_finRange _, ih.2 ?_⟩
      rw [(ξ.label k w).symm_apply_apply]; exact hre

/-- Every vertex substitution word `ξ.vertexWord j h w` has positive length. -/
theorem length_vertexWord_pos (ξ : EdgeOrdering B) {j n : ℕ} (h : j ≤ n) (w : B.V n) :
    0 < (ξ.vertexWord j h w).length := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ k hjk ih =>
    rw [ξ.vertexWord_succ hjk w]
    obtain ⟨u, hu⟩ := List.exists_mem_of_length_pos
      (ih (B.src k ((ξ.label k w).symm ⟨0, B.inDeg_pos k w⟩).1))
    exact List.length_pos_of_mem
      (List.mem_flatMap.2 ⟨⟨0, B.inDeg_pos k w⟩, List.mem_finRange _, hu⟩)

end VertexWords

/-! ### 3. Bilateral expansiveness, inherent expansiveness, and depth pairs -/

section ExpansivenessAndDepthPairs

variable {B : BratteliDiagram.{u, v}}

/-- Bilateral $i$-expansiveness of the generic Vershik system: the $i$-coding map restricted to
`ξ.GenericPath` is injective. -/
def IsBilaterallyExpansiveAt (ξ : EdgeOrdering B) (i : ℕ) : Prop :=
  Injective (fun x : ξ.GenericPath ↦ ξ.pathCoding i ⟨x.1, (mem_genericPaths_iff.1 x.2).2⟩)

theorem isBilaterallyExpansiveAt_def (ξ : EdgeOrdering B) (i : ℕ) :
    ξ.IsBilaterallyExpansiveAt i =
      Injective (fun x : ξ.GenericPath ↦
        ξ.pathCoding i ⟨x.1, (mem_genericPaths_iff.1 x.2).2⟩) := by rfl

theorem isBilaterallyExpansiveAt_iff {ξ : EdgeOrdering B} {i : ℕ} :
    ξ.IsBilaterallyExpansiveAt i ↔
      ∀ (x : B.PathSpace) (hx : x ∈ ξ.genericPaths)
        (y : B.PathSpace) (hy : y ∈ ξ.genericPaths),
        ξ.pathCoding i ⟨x, (mem_genericPaths_iff.1 hx).2⟩ =
          ξ.pathCoding i ⟨y, (mem_genericPaths_iff.1 hy).2⟩ → x = y :=
  ⟨fun h x hx y hy hxy ↦ congrArg Subtype.val (h (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hxy),
    fun h ⟨x, hx⟩ ⟨y, hy⟩ hxy ↦ Subtype.ext (h x hx y hy hxy)⟩

theorem IsBilaterallyExpansiveAt.mono {ξ : EdgeOrdering B} {i j : ℕ} (hij : i ≤ j)
    (hi : ξ.IsBilaterallyExpansiveAt i) : ξ.IsBilaterallyExpansiveAt j :=
  fun _ _ hxy ↦ hi (ξ.pathCoding_eq_of_le hij hxy)

/-- Bilateral expansiveness of the generic Vershik system: there exists a level `i ≥ 1` at which
`ξ.IsBilaterallyExpansiveAt i` holds. -/
def IsBilaterallyExpansive (ξ : EdgeOrdering B) : Prop :=
  ∃ i : ℕ, 1 ≤ i ∧ ξ.IsBilaterallyExpansiveAt i

theorem isBilaterallyExpansive_def (ξ : EdgeOrdering B) :
    ξ.IsBilaterallyExpansive = ∃ i : ℕ, 1 ≤ i ∧ ξ.IsBilaterallyExpansiveAt i := by rfl

theorem isBilaterallyExpansive_iff {ξ : EdgeOrdering B} :
    ξ.IsBilaterallyExpansive ↔ ∃ i : ℕ, 1 ≤ i ∧ ξ.IsBilaterallyExpansiveAt i := by rfl

@[simp, grind =]
theorem isBilaterallyExpansiveAt_op_iff (ξ : EdgeOrdering B) (i : ℕ) :
    ξ.op.IsBilaterallyExpansiveAt i ↔ ξ.IsBilaterallyExpansiveAt i := by
  have hdir : ∀ (η : EdgeOrdering B), η.IsBilaterallyExpansiveAt i →
      η.op.IsBilaterallyExpansiveAt i := by
    intro η hη
    rw [isBilaterallyExpansiveAt_iff] at hη ⊢
    intro x hx y hy hxy
    have hx' : x ∈ η.genericPaths := by rwa [op_genericPaths] at hx
    have hy' : y ∈ η.genericPaths := by rwa [op_genericPaths] at hy
    refine hη x hx' y hy' ?_
    rw [η.pathCoding_op i ⟨x, (mem_genericPaths_iff.1 hx').2⟩ _,
      η.pathCoding_op i ⟨y, (mem_genericPaths_iff.1 hy').2⟩ _] at hxy
    funext m; simpa only [neg_neg] using congrFun hxy (-m)
  exact ⟨fun h ↦ by simpa only [op_op] using hdir ξ.op h, hdir ξ⟩

@[simp, grind =]
theorem isBilaterallyExpansive_op_iff (ξ : EdgeOrdering B) :
    ξ.op.IsBilaterallyExpansive ↔ ξ.IsBilaterallyExpansive := by
  simp only [isBilaterallyExpansive_iff, isBilaterallyExpansiveAt_op_iff]

/-- Two non-extremal paths `x, x' : ξ.NonExtremal` form a depth-$i$ pair if their $i$-codings
agree while their $(i + 1)$-codings differ. -/
def IsDepthPair (ξ : EdgeOrdering B) (i : ℕ) (x x' : ξ.NonExtremal) : Prop :=
  ξ.pathCoding i x = ξ.pathCoding i x' ∧ ξ.pathCoding (i + 1) x ≠ ξ.pathCoding (i + 1) x'

theorem isDepthPair_def (ξ : EdgeOrdering B) (i : ℕ) (x x' : ξ.NonExtremal) :
    ξ.IsDepthPair i x x' =
      (ξ.pathCoding i x = ξ.pathCoding i x' ∧
        ξ.pathCoding (i + 1) x ≠ ξ.pathCoding (i + 1) x') := by rfl

theorem isDepthPair_iff {ξ : EdgeOrdering B} {i : ℕ} {x x' : ξ.NonExtremal} :
    ξ.IsDepthPair i x x' ↔
      ξ.pathCoding i x = ξ.pathCoding i x' ∧ ξ.pathCoding (i + 1) x ≠ ξ.pathCoding (i + 1) x' := by
  rfl

theorem isDepthPair_iff_pathCoding_and_edgeCoding {ξ : EdgeOrdering B} {i : ℕ}
    {x x' : ξ.NonExtremal} :
    ξ.IsDepthPair i x x' ↔
      ξ.pathCoding i x = ξ.pathCoding i x' ∧ ξ.edgeCoding i x ≠ ξ.edgeCoding i x' := by
  rw [isDepthPair_iff, ne_eq, ξ.pathCoding_succ_eq_iff i]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun he ↦ h2 ⟨h1, he⟩⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun h ↦ h2 h.2⟩⟩

theorem IsDepthPair.symm {ξ : EdgeOrdering B} {i : ℕ} {x x' : ξ.NonExtremal}
    (h : ξ.IsDepthPair i x x') : ξ.IsDepthPair i x' x :=
  ⟨h.1.symm, h.2.symm⟩

theorem IsDepthPair.ne {ξ : EdgeOrdering B} {i : ℕ} {x x' : ξ.NonExtremal}
    (h : ξ.IsDepthPair i x x') : x ≠ x' :=
  fun heq ↦ h.2 (heq ▸ rfl)

theorem IsDepthPair.prefixPath_eq {ξ : EdgeOrdering B} {i : ℕ} {x x' : ξ.NonExtremal}
    (h : ξ.IsDepthPair i x x') {k : ℕ} (hk : k ≤ i) (m : ℤ) :
    (ξ.iter x.2 m).prefixPath k = (ξ.iter x'.2 m).prefixPath k :=
  congrFun (ξ.pathCoding_eq_of_le hk h.1) m

theorem IsDepthPair.vert_eq {ξ : EdgeOrdering B} {i : ℕ} {x x' : ξ.NonExtremal}
    (h : ξ.IsDepthPair i x x') {k : ℕ} (hk : k ≤ i) (m : ℤ) :
    (ξ.iter x.2 m).vert k = (ξ.iter x'.2 m).vert k := by
  rw [← (ξ.iter x.2 m).prefixPath_target k, ← (ξ.iter x'.2 m).prefixPath_target k,
    h.prefixPath_eq hk m]

theorem IsDepthPair.vert_eq_self {ξ : EdgeOrdering B} {i : ℕ} {x x' : ξ.NonExtremal}
    (h : ξ.IsDepthPair i x x') (m : ℤ) :
    (ξ.iter x.2 m).vert i = (ξ.iter x'.2 m).vert i :=
  h.vert_eq le_rfl m

theorem IsDepthPair.exists_edge_ne {ξ : EdgeOrdering B} {i : ℕ} {x x' : ξ.NonExtremal}
    (h : ξ.IsDepthPair i x x') :
    ∃ m : ℤ, (ξ.iter x.2 m).edge i ≠ (ξ.iter x'.2 m).edge i :=
  Function.ne_iff.1 (isDepthPair_iff_pathCoding_and_edgeCoding.1 h).2

/-- Shifting both paths of a depth-$i$ pair by the same integer iterate `t : ℤ` preserves
`IsDepthPair`. -/
theorem IsDepthPair.iter {ξ : EdgeOrdering B} {i : ℕ} {x x' : ξ.NonExtremal}
    (h : ξ.IsDepthPair i x x') (t : ℤ) :
    ξ.IsDepthPair i ⟨ξ.iter x.2 t, ξ.iter_not_mem_exceptionalMinMax x.2 t⟩
      ⟨ξ.iter x'.2 t, ξ.iter_not_mem_exceptionalMinMax x'.2 t⟩ := by
  rw [isDepthPair_iff, ξ.pathCoding_iter i x t, ξ.pathCoding_iter i x' t,
    ξ.pathCoding_iter (i + 1) x t, ξ.pathCoding_iter (i + 1) x' t]
  refine ⟨congrArg _ h.1, fun heq ↦ h.2 ?_⟩
  have hcancel : ∀ ω : ℤ → B.RootPath (i + 1),
      SymbolicDynamics.FullShift.shift (-t) (SymbolicDynamics.FullShift.shift t ω) = ω :=
    fun ω ↦ by
      rw [← SymbolicDynamics.FullShift.shift_add, add_neg_cancel,
        SymbolicDynamics.FullShift.shift_zero]
  rw [← hcancel (ξ.pathCoding (i + 1) x), ← hcancel (ξ.pathCoding (i + 1) x'), heq]

/-- Switching from `ξ` to the opposite ordering `ξ.op` preserves `IsDepthPair`. -/
theorem IsDepthPair.op {ξ : EdgeOrdering B} {i : ℕ} {x x' : ξ.NonExtremal}
    (h : ξ.IsDepthPair i x x')
    (hxop : x.1 ∉ ξ.op.exceptionalMinMax := by rw [op_exceptionalMinMax]; exact x.2)
    (hx'op : x'.1 ∉ ξ.op.exceptionalMinMax := by rw [op_exceptionalMinMax]; exact x'.2) :
    ξ.op.IsDepthPair i ⟨x.1, hxop⟩ ⟨x'.1, hx'op⟩ := by
  rw [isDepthPair_iff, ξ.pathCoding_op i x hxop, ξ.pathCoding_op i x' hx'op,
    ξ.pathCoding_op (i + 1) x hxop, ξ.pathCoding_op (i + 1) x' hx'op]
  refine ⟨by rw [h.1], fun heq ↦ h.2 ?_⟩
  funext m; simpa only [neg_neg] using congrFun heq (-m)

end ExpansivenessAndDepthPairs

end EdgeOrdering

namespace BratteliDiagram

/-- A graded Bratteli diagram is inherently expansive if its tail equivalence relation is
topologically transitive and every edge ordering `ξ` on `B` yields a bilaterally expansive generic
Vershik system. -/
def IsInherentlyExpansive (B : BratteliDiagram.{u, v}) : Prop :=
  B.IsTopologicallyTransitive ∧ ∀ ξ : EdgeOrdering B, ξ.IsBilaterallyExpansive

theorem isInherentlyExpansive_def (B : BratteliDiagram.{u, v}) :
    B.IsInherentlyExpansive =
      (B.IsTopologicallyTransitive ∧ ∀ ξ : EdgeOrdering B, ξ.IsBilaterallyExpansive) := by rfl

theorem isInherentlyExpansive_iff (B : BratteliDiagram.{u, v}) :
    B.IsInherentlyExpansive ↔
      B.IsTopologicallyTransitive ∧ ∀ ξ : EdgeOrdering B, ξ.IsBilaterallyExpansive := by rfl

end BratteliDiagram

namespace EdgeOrdering

/-! ### 4. Depth-pair criterion for bilateral expansiveness -/

section DepthPairCriterion

variable {B : BratteliDiagram.{u, v}}

/-- Depth-pair criterion for bilateral expansiveness: for any level `N : ℕ`, the generic Vershik
system `(X(ξ), T_ξ)` is bilaterally $N$-expansive if and only if `ξ.GenericPath` admits no
depth-$i$ pair for any `i ≥ N`. -/
theorem isBilaterallyExpansiveAt_iff_no_depthPair (ξ : EdgeOrdering B) (N : ℕ) :
    ξ.IsBilaterallyExpansiveAt N ↔
      ∀ i ≥ N, ∀ x x' : ξ.GenericPath,
        ¬ ξ.IsDepthPair i ⟨x.1, (mem_genericPaths_iff.1 x.2).2⟩
          ⟨x'.1, (mem_genericPaths_iff.1 x'.2).2⟩ := by
  classical
  refine ⟨fun hexp i hiN x x' hdp ↦ ?_, fun hno x x' hN ↦ ?_⟩
  · have hxeq : x = x' := hexp (ξ.pathCoding_eq_of_le hiN hdp.1)
    subst hxeq; exact hdp.ne rfl
  · by_contra hne
    have hval_ne : x.1 ≠ x'.1 := fun hv ↦ hne (Subtype.ext hv)
    obtain ⟨n, hn⟩ : ∃ n : ℕ, x.1.edge n ≠ x'.1.edge n := by
      by_contra! hall; exact hval_ne (BratteliDiagram.PathSpace.ext_edge hall)
    let x₀ : ξ.NonExtremal := ⟨x.1, (mem_genericPaths_iff.1 x.2).2⟩
    let x₀' : ξ.NonExtremal := ⟨x'.1, (mem_genericPaths_iff.1 x'.2).2⟩
    have hex : ∃ m : ℕ, ξ.pathCoding (m + 1) x₀ ≠ ξ.pathCoding (m + 1) x₀' := by
      refine ⟨n, fun heq ↦ hn ?_⟩
      have h0 := congrArg (fun p : B.RootPath (n + 1) ↦ p.edge (Fin.last n)) (congrFun heq 0)
      simpa only [pathCoding_apply, iter_zero, BratteliDiagram.PathSpace.prefixPath_edge,
        Fin.val_last] using h0
    let i := Nat.find hex
    have hi_ne : ξ.pathCoding (i + 1) x₀ ≠ ξ.pathCoding (i + 1) x₀' := Nat.find_spec hex
    have hNi : N ≤ i := by
      by_contra! hlt; exact hi_ne (ξ.pathCoding_eq_of_le hlt hN)
    have hi_eq : ξ.pathCoding i x₀ = ξ.pathCoding i x₀' := by
      cases hi : i with
      | zero => funext m; exact Subsingleton.elim _ _
      | succ k => by_contra hkne; exact Nat.find_min hex (by omega : k < i) hkne
    exact hno i hNi x x' ⟨hi_eq, hi_ne⟩

end DepthPairCriterion

/-! ### 5. Level-$(i + 1)$ vertex separation of depth-$i$ pairs -/

section VertexSeparation

variable {B : BratteliDiagram.{u, v}}

private lemma lexEquiv_cast_val (ξ : EdgeOrdering B) {n : ℕ} {u w : B.V n} (hu : u = w)
    (p : B.FinPath n u) :
    (ξ.lexEquiv n w (cast (congrArg (B.FinPath n) hu) p)).val = (ξ.lexEquiv n u p).val := by
  subst hu; rfl

private lemma cast_finPath_val {n : ℕ} {u w : B.V n} (hu : u = w) (p : B.FinPath n u) :
    (cast (congrArg (B.FinPath n) hu) p).1 = p.1 := by
  subst hu; rfl

private lemma prefixPath_eq_of_exists_nat_vert_ne (ξ : EdgeOrdering B) (n : ℕ)
    {y y' : B.PathSpace} (hy : y ∉ ξ.exceptionalMinMax) (hy' : y' ∉ ξ.exceptionalMinMax)
    (hsame : ∀ k : ℕ, (ξ.iter hy (k : ℤ)).vert n = (ξ.iter hy' (k : ℤ)).vert n)
    (hexit : ∃ k : ℕ, (ξ.iter hy (k : ℤ)).vert n ≠ y.vert n) :
    y.prefixPath n = y'.prefixPath n := by
  classical
  let w := y.vert n
  have hwy' : y'.vert n = w := by simpa only [Nat.cast_zero, iter_zero] using (hsame 0).symm
  let k₀ := Nat.find hexit
  have hk₀_ne : (ξ.iter hy (k₀ : ℤ)).vert n ≠ w := Nat.find_spec hexit
  have hk₀_pos : 0 < k₀ := by
    by_contra hzero
    have hz : k₀ = 0 := Nat.eq_zero_of_not_pos hzero
    rw [hz, Nat.cast_zero, iter_zero] at hk₀_ne; exact hk₀_ne rfl
  let m := k₀ - 1
  have hm_succ_z : (m : ℤ) + 1 = (k₀ : ℤ) := by omega
  have hstay_y : ∀ j : ℕ, j ≤ m → (ξ.iter hy ((0 : ℤ) + (j : ℤ))).vert n = w := fun j hj ↦ by
    rw [zero_add]; by_contra hne; exact Nat.find_min hexit (by omega : j < k₀) hne
  have hstay_y' : ∀ j : ℕ, j ≤ m → (ξ.iter hy' ((0 : ℤ) + (j : ℤ))).vert n = w := fun j hj ↦ by
    rw [zero_add, ← hsame j]; simpa only [zero_add] using hstay_y j hj
  have hmax_at : ∀ {z : B.PathSpace} (hz : z ∉ ξ.exceptionalMinMax)
      (hzm : (ξ.iter hz (m : ℤ)).vert n = w) (hzk : (ξ.iter hz (k₀ : ℤ)).vert n ≠ w),
      (ξ.lexEquiv n ((ξ.iter hz (m : ℤ)).vert n) ((ξ.iter hz (m : ℤ)).finPrefix n)).val =
        B.dim n w - 1 := by
    intro z hz hzm hzk
    rw [ξ.finPrefix_eq_maxFinPath_of_vert_succ_ne hz n (m : ℤ) (by rw [hm_succ_z, hzm]; exact hzk),
      ξ.lexEquiv_maxFinPath_val, hzm]
  have hy0_w : (ξ.iter hy 0).vert n = w := by rw [iter_zero]
  have hy'0_w : (ξ.iter hy' 0).vert n = w := by rw [iter_zero]; exact hwy'
  have hy_mod := ξ.lexEquiv_iter_add_nat_mod hy m hstay_y hy0_w
  have hy'_mod := ξ.lexEquiv_iter_add_nat_mod hy' m hstay_y' hy'0_w
  rw [ξ.lexEquiv_cast_val (hstay_y m le_rfl), ξ.lexEquiv_cast_val hy0_w] at hy_mod
  rw [ξ.lexEquiv_cast_val (hstay_y' m le_rfl), ξ.lexEquiv_cast_val hy'0_w] at hy'_mod
  have hy_lhs : (ξ.lexEquiv n ((ξ.iter hy ((0 : ℤ) + (m : ℤ))).vert n)
      ((ξ.iter hy ((0 : ℤ) + (m : ℤ))).finPrefix n)).val = B.dim n w - 1 :=
    (ξ.lexEquiv_val_heq (by rw [zero_add]) (by rw [zero_add])).trans
      (hmax_at hy (by simpa only [zero_add] using hstay_y m le_rfl) hk₀_ne)
  have hy'_lhs : (ξ.lexEquiv n ((ξ.iter hy' ((0 : ℤ) + (m : ℤ))).vert n)
      ((ξ.iter hy' ((0 : ℤ) + (m : ℤ))).finPrefix n)).val = B.dim n w - 1 :=
    (ξ.lexEquiv_val_heq (by rw [zero_add]) (by rw [zero_add])).trans
      (hmax_at hy' (by simpa only [zero_add] using hstay_y' m le_rfl)
        (by rw [← hsame k₀]; exact hk₀_ne))
  rw [hy_lhs, ξ.lexEquiv_val_heq (by rw [iter_zero]) (by rw [iter_zero])] at hy_mod
  rw [hy'_lhs, ξ.lexEquiv_val_heq (by rw [iter_zero]) (by rw [iter_zero])] at hy'_mod
  have hmod :
      (ξ.lexEquiv n (y.vert n) (y.finPrefix n)).val % B.dim n w =
        (ξ.lexEquiv n (y'.vert n) (y'.finPrefix n)).val % B.dim n w :=
    Nat.ModEq.add_right_cancel' m (hy_mod.symm.trans hy'_mod)
  rw [Nat.mod_eq_of_lt (ξ.lexEquiv n (y.vert n) (y.finPrefix n)).isLt,
    Nat.mod_eq_of_lt (hwy' ▸ (ξ.lexEquiv n (y'.vert n) (y'.finPrefix n)).isLt)] at hmod
  let p' : B.FinPath n (y.vert n) := ⟨y'.prefixPath n, (y'.prefixPath_target n).trans hwy'⟩
  have hfin_eq : y.finPrefix n = p' := (ξ.lexEquiv n (y.vert n)).injective
    (Fin.ext (hmod.trans (ξ.lexEquiv_val_heq hwy'.symm rfl).symm))
  exact congrArg Subtype.val hfin_eq

/-- Level-$(i + 1)$ vertex separation for generic depth-$i$ pairs: whenever level `i + 1` has at
least two vertices, any generic depth-$i$ pair `x, x'` must visit distinct vertices at level
`i + 1` along some common integer iterate `m : ℤ`. -/
theorem exists_vert_succ_ne_of_isDepthPair (ξ : EdgeOrdering B) {i : ℕ}
    (hcard : 2 ≤ Nat.card (B.V (i + 1))) {x x' : ξ.GenericPath}
    (hdp : ξ.IsDepthPair i ⟨x.1, (mem_genericPaths_iff.1 x.2).2⟩
      ⟨x'.1, (mem_genericPaths_iff.1 x'.2).2⟩) :
    ∃ m : ℤ, (ξ.iter (mem_genericPaths_iff.1 x.2).2 m).vert (i + 1) ≠
      (ξ.iter (mem_genericPaths_iff.1 x'.2).2 m).vert (i + 1) := by
  by_contra! hsame
  obtain ⟨j, hj⟩ := hdp.exists_edge_ne
  let y := ξ.iter (mem_genericPaths_iff.1 x.2).2 j
  let y' := ξ.iter (mem_genericPaths_iff.1 x'.2).2 j
  have hy_gen : y ∈ ξ.genericPaths := ξ.iter_mem_genericPaths x.2 j
  have hy : y ∉ ξ.exceptionalMinMax := (mem_genericPaths_iff.1 hy_gen).2
  have hy' : y' ∉ ξ.exceptionalMinMax :=
    ξ.iter_not_mem_exceptionalMinMax (mem_genericPaths_iff.1 x'.2).2 j
  have hy_same : ∀ k : ℤ, (ξ.iter hy k).vert (i + 1) = (ξ.iter hy' k).vert (i + 1) := fun k ↦ by
    dsimp only [y, y']
    rw [← ξ.iter_add (mem_genericPaths_iff.1 x.2).2 j k,
      ← ξ.iter_add (mem_genericPaths_iff.1 x'.2).2 j k]
    exact hsame (j + k)
  obtain ⟨w', hw'_ne⟩ : ∃ w' : B.V (i + 1), w' ≠ y.vert (i + 1) := by
    let _ : Fintype (B.V (i + 1)) := Fintype.ofFinite (B.V (i + 1))
    have hlt : 1 < Fintype.card (B.V (i + 1)) := by rw [← Nat.card_eq_fintype_card]; omega
    obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.1 hlt
    by_cases haw : a = y.vert (i + 1)
    · exact ⟨b, fun hbw ↦ hab (haw.trans hbw.symm)⟩
    · exact ⟨a, haw⟩
  obtain ⟨z, hz_cyl, hz_orb⟩ := (mem_genericPaths_iff.1 hy_gen).1.inter_open_nonempty
    (B.vertCylinder (i + 1) w') (B.isClopen_vertCylinder (i + 1) w').isOpen
    (B.nonempty_vertCylinder (i + 1) w')
  rw [← ξ.range_iter_eq_tailOrbit hy] at hz_orb
  obtain ⟨K, hK⟩ := hz_orb
  have hK_ne : (ξ.iter hy K).vert (i + 1) ≠ y.vert (i + 1) := by
    rw [hK, BratteliDiagram.mem_vertCylinder_iff.1 hz_cyl]; exact hw'_ne
  have hpre : y.prefixPath (i + 1) = y'.prefixPath (i + 1) := by
    rcases le_or_gt 0 K with hKpos | hKneg
    · lift K to ℕ using hKpos
      exact ξ.prefixPath_eq_of_exists_nat_vert_ne (i + 1) hy hy'
        (fun k ↦ hy_same (k : ℤ)) ⟨K, hK_ne⟩
    · have hpos : 0 ≤ -K := by omega
      lift (-K) to ℕ using hpos with k hk
      have hyop : y ∉ ξ.op.exceptionalMinMax := by rwa [op_exceptionalMinMax]
      have hy'op : y' ∉ ξ.op.exceptionalMinMax := by rwa [op_exceptionalMinMax]
      refine ξ.op.prefixPath_eq_of_exists_nat_vert_ne (i + 1) hyop hy'op ?_ ⟨k, ?_⟩
      · intro n; rw [ξ.op_iter hy hyop (n : ℤ), ξ.op_iter hy' hy'op (n : ℤ)]; exact hy_same _
      · rw [ξ.op_iter hy hyop (k : ℤ), show -(k : ℤ) = K by omega]; exact hK_ne
  have hedge := congrArg (fun p : B.RootPath (i + 1) ↦ p.edge (Fin.last i)) hpre
  exact hj (by simpa only [BratteliDiagram.PathSpace.prefixPath_edge, Fin.val_last] using hedge)

/-- Corollary of `exists_vert_succ_ne_of_isDepthPair` under the uniform level-width hypothesis
`∀ n ≥ 1, 2 ≤ Nat.card (B.V n)` and `1 ≤ i`. -/
theorem exists_vert_succ_ne_of_isDepthPair_of_two_le_card_V (ξ : EdgeOrdering B)
    (hcard : ∀ n ≥ 1, 2 ≤ Nat.card (B.V n)) {i : ℕ} (hi : 1 ≤ i) {x x' : ξ.GenericPath}
    (hdp : ξ.IsDepthPair i ⟨x.1, (mem_genericPaths_iff.1 x.2).2⟩
      ⟨x'.1, (mem_genericPaths_iff.1 x'.2).2⟩) :
    ∃ m : ℤ, (ξ.iter (mem_genericPaths_iff.1 x.2).2 m).vert (i + 1) ≠
      (ξ.iter (mem_genericPaths_iff.1 x'.2).2 m).vert (i + 1) :=
  ξ.exists_vert_succ_ne_of_isDepthPair (hcard (i + 1) (Nat.le_succ_of_le hi)) hdp

end VertexSeparation

end EdgeOrdering

/-! ### 6. Non-expansiveness of `dyadicDiagram` -/

section DyadicNonExpansive

private def dyadicV (n : ℕ) : dyadicDiagram.V n := (dyadicConstPath false).vert n

private lemma dyadic_inDeg_two (n : ℕ) (w : dyadicDiagram.V (n + 1)) :
    dyadicDiagram.inDeg n w = 2 := by
  rw [dyadicDiagram.inDeg_def]
  let e : dyadicDiagram.inEdges n w ≃ Bool :=
    { toFun := Subtype.val, invFun := fun b ↦ ⟨b, rfl⟩,
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e]; simp

private lemma dyadic_minEdge_ne_maxEdge (ξ : EdgeOrdering dyadicDiagram) (n : ℕ) :
    ξ.minEdge n (dyadicV (n + 1)) ≠ ξ.maxEdge n (dyadicV (n + 1)) := by
  intro heq
  have hmin : (ξ.edgeRank (ξ.minEdge n (dyadicV (n + 1)))).val = 0 :=
    EdgeOrdering.isMinEdge_iff.1 (ξ.isMinEdge_minEdge n (dyadicV (n + 1)))
  have hmax : (ξ.edgeRank (ξ.maxEdge n (dyadicV (n + 1)))).val + 1 =
      dyadicDiagram.inDeg n (dyadicDiagram.tgt n (ξ.maxEdge n (dyadicV (n + 1)))) :=
    EdgeOrdering.isMaxEdge_iff.1 (ξ.isMaxEdge_maxEdge n (dyadicV (n + 1)))
  have hd : dyadicDiagram.inDeg n (dyadicDiagram.tgt n (ξ.maxEdge n (dyadicV (n + 1)))) = 2 :=
    dyadic_inDeg_two n _
  have hmax' := hmax.trans hd
  rw [← heq, hmin] at hmax'
  omega

private lemma dyadic_not_isMaxEdge_minEdge (ξ : EdgeOrdering dyadicDiagram) (n : ℕ) :
    ¬ ξ.IsMaxEdge n (ξ.minEdge n (dyadicV (n + 1))) := by
  intro hmax
  have h := ξ.isMaxEdge_iff_eq_maxEdge.1 hmax
  rw [ξ.tgt_minEdge n (dyadicV (n + 1))] at h
  exact dyadic_minEdge_ne_maxEdge ξ n h

private lemma dyadic_not_isMinEdge_maxEdge (ξ : EdgeOrdering dyadicDiagram) (n : ℕ) :
    ¬ ξ.IsMinEdge n (ξ.maxEdge n (dyadicV (n + 1))) := by
  intro hmin
  have h := ξ.isMinEdge_iff_eq_minEdge.1 hmin
  rw [ξ.tgt_maxEdge n (dyadicV (n + 1))] at h
  exact dyadic_minEdge_ne_maxEdge ξ n h.symm

private lemma pathCoding_eq_of_prefixPath_eq_of_subsingleton {B : BratteliDiagram.{u, v}}
    (ξ : EdgeOrdering B) {i : ℕ} [Subsingleton (B.V i)] {x x' : ξ.NonExtremal}
    (hpre : x.1.prefixPath i = x'.1.prefixPath i) :
    ξ.pathCoding i x = ξ.pathCoding i x' := by
  have hnat : ∀ (η : EdgeOrdering B) (y y' : η.NonExtremal),
      y.1.prefixPath i = y'.1.prefixPath i →
        ∀ k : ℕ, (η.iter y.2 (k : ℤ)).prefixPath i = (η.iter y'.2 (k : ℤ)).prefixPath i := by
    intro η y y' hypre k
    induction k with
    | zero => simpa only [Nat.cast_zero, EdgeOrdering.iter_zero] using hypre
    | succ k ih =>
      have hk_step : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by omega
      rw [hk_step]
      let w : B.V i := (η.iter y.2 (k : ℤ)).vert i
      have hy0 : (η.iter y.2 (k : ℤ)).vert i = w := rfl
      have hy1 : (η.iter y.2 ((k : ℤ) + 1)).vert i = w := Subsingleton.elim _ _
      have hy'0 : (η.iter y'.2 (k : ℤ)).vert i = w := Subsingleton.elim _ _
      have hy'1 : (η.iter y'.2 ((k : ℤ) + 1)).vert i = w := Subsingleton.elim _ _
      have h0_fin : cast (congrArg (B.FinPath i) hy0) ((η.iter y.2 (k : ℤ)).finPrefix i) =
          cast (congrArg (B.FinPath i) hy'0) ((η.iter y'.2 (k : ℤ)).finPrefix i) :=
        Subtype.ext (by
          rw [EdgeOrdering.cast_finPath_val hy0, EdgeOrdering.cast_finPath_val hy'0]; exact ih)
      have h1_fin : cast (congrArg (B.FinPath i) hy1) ((η.iter y.2 ((k : ℤ) + 1)).finPrefix i) =
          cast (congrArg (B.FinPath i) hy'1) ((η.iter y'.2 ((k : ℤ) + 1)).finPrefix i) :=
        (η.lexEquiv i w).injective (Fin.ext (by
          rw [η.lexEquiv_iter_add_one_mod y.2 hy0 hy1, η.lexEquiv_iter_add_one_mod y'.2 hy'0 hy'1,
            h0_fin]))
      have h1_val := congrArg Subtype.val h1_fin
      rwa [EdgeOrdering.cast_finPath_val hy1, EdgeOrdering.cast_finPath_val hy'1] at h1_val
  funext m
  rw [EdgeOrdering.pathCoding_apply, EdgeOrdering.pathCoding_apply]
  rcases le_or_gt 0 m with hm | hm
  · lift m to ℕ using hm; exact hnat ξ x x' hpre m
  · have hpos : 0 ≤ -m := by omega
    lift (-m) to ℕ using hpos with k hk
    have hxop : x.1 ∉ ξ.op.exceptionalMinMax := by rw [EdgeOrdering.op_exceptionalMinMax]; exact x.2
    have hx'op : x'.1 ∉ ξ.op.exceptionalMinMax := by
      rw [EdgeOrdering.op_exceptionalMinMax]; exact x'.2
    rw [show m = -(k : ℤ) by omega, ← ξ.op_iter x.2 hxop (k : ℤ), ← ξ.op_iter x'.2 hx'op (k : ℤ)]
    exact hnat ξ.op ⟨x.1, hxop⟩ ⟨x'.1, hx'op⟩ hpre k

/-- Every edge ordering `ξ` on `dyadicDiagram` admits a generic depth-$i$ pair at every level
`i : ℕ`. -/
theorem dyadicDiagram_exists_depthPair (ξ : EdgeOrdering dyadicDiagram) (i : ℕ) :
    ∃ x x' : ξ.GenericPath,
      ξ.IsDepthPair i ⟨x.1, (EdgeOrdering.mem_genericPaths_iff.1 x.2).2⟩
        ⟨x'.1, (EdgeOrdering.mem_genericPaths_iff.1 x'.2).2⟩ := by
  have _ : Subsingleton (dyadicDiagram.V i) := inferInstanceAs (Subsingleton Unit)
  let x : dyadicDiagram.PathSpace :=
    { edge := fun k ↦ if k ≤ i then ξ.minEdge k (dyadicV (k + 1)) else
        if Even k then ξ.minEdge k (dyadicV (k + 1)) else ξ.maxEdge k (dyadicV (k + 1))
      tgt_eq_src := fun _ ↦ rfl }
  let x' : dyadicDiagram.PathSpace :=
    { edge := fun k ↦ if k = i then ξ.maxEdge k (dyadicV (k + 1)) else x.edge k
      tgt_eq_src := fun _ ↦ rfl }
  have hnot_exc : ∀ z : dyadicDiagram.PathSpace,
      (∀ k > i, z.edge k =
          if Even k then ξ.minEdge k (dyadicV (k + 1)) else ξ.maxEdge k (dyadicV (k + 1))) →
        z ∉ ξ.exceptionalMinMax := by
    intro z hz
    rw [EdgeOrdering.mem_exceptionalMinMax_iff, EdgeOrdering.mem_evMinPaths_iff,
      EdgeOrdering.mem_evMaxPaths_iff]
    rintro (⟨N, hmin⟩ | ⟨N, hmax⟩)
    · let k := 2 * max N i + 1
      have hzk := hmin k (by omega)
      rw [hz k (by omega), ite_eq_right (fun ⟨r, hr⟩ ↦ by omega)] at hzk
      exact dyadic_not_isMinEdge_maxEdge ξ k hzk
    · let k := 2 * (max N i + 1)
      have hzk := hmax k (by omega)
      rw [hz k (by omega), ite_eq_left ⟨max N i + 1, by omega⟩] at hzk
      exact dyadic_not_isMaxEdge_minEdge ξ k hzk
  have hx_gen : x ∈ ξ.genericPaths := EdgeOrdering.mem_genericPaths_iff.2
    ⟨dense_tailOrbit_dyadicDiagram x, hnot_exc x fun k hk ↦ by
      dsimp only [x]; rw [ite_eq_right (by omega : ¬ k ≤ i)]⟩
  have hx'_gen : x' ∈ ξ.genericPaths := EdgeOrdering.mem_genericPaths_iff.2
    ⟨dense_tailOrbit_dyadicDiagram x', hnot_exc x' fun k hk ↦ by
      dsimp only [x', x]
      rw [ite_eq_right (by omega : k ≠ i), ite_eq_right (by omega : ¬ k ≤ i)]⟩
  refine ⟨⟨x, hx_gen⟩, ⟨x', hx'_gen⟩, ?_, ?_⟩
  · refine pathCoding_eq_of_prefixPath_eq_of_subsingleton ξ
      (BratteliDiagram.RootPath.ext_edge fun k ↦ ?_)
    change x.edge k.1 = x'.edge k.1
    dsimp only [x']; rw [ite_eq_right (Nat.ne_of_lt k.2)]
  · intro heq
    have h0 := congrArg (fun p : dyadicDiagram.RootPath (i + 1) ↦ p.edge (Fin.last i))
      (congrFun heq 0)
    have hxe : x.edge i = x'.edge i := by
      simpa only [EdgeOrdering.pathCoding_apply, EdgeOrdering.iter_zero,
        BratteliDiagram.PathSpace.prefixPath_edge, Fin.val_last] using h0
    exact dyadic_minEdge_ne_maxEdge ξ i (by simpa only [x, x', le_refl, ↓reduceIte] using hxe)

/-- For every edge ordering `ξ` on `dyadicDiagram` and every level `N : ℕ`, the generic Vershik
system is not bilaterally $N$-expansive. -/
theorem not_isBilaterallyExpansiveAt_dyadicDiagram (ξ : EdgeOrdering dyadicDiagram) (N : ℕ) :
    ¬ ξ.IsBilaterallyExpansiveAt N := by
  rw [ξ.isBilaterallyExpansiveAt_iff_no_depthPair N]
  push Not
  obtain ⟨x, x', hdp⟩ := dyadicDiagram_exists_depthPair ξ N
  exact ⟨N, le_rfl, x, x', hdp⟩

/-- For every edge ordering `ξ` on `dyadicDiagram`, the generic Vershik system is not bilaterally
expansive. -/
theorem not_isBilaterallyExpansive_dyadicDiagram (ξ : EdgeOrdering dyadicDiagram) :
    ¬ ξ.IsBilaterallyExpansive := by
  rw [EdgeOrdering.isBilaterallyExpansive_iff]
  rintro ⟨N, -, hexp⟩
  exact not_isBilaterallyExpansiveAt_dyadicDiagram ξ N hexp

/-- `dyadicDiagram` is not inherently expansive. -/
theorem not_isInherentlyExpansive_dyadicDiagram : ¬ dyadicDiagram.IsInherentlyExpansive := by
  rw [BratteliDiagram.isInherentlyExpansive_iff]
  rintro ⟨-, hall⟩
  exact not_isBilaterallyExpansive_dyadicDiagram dyadicOrdering (hall dyadicOrdering)

end DyadicNonExpansive

/-! ### 7. A nontrivial inherently expansive diagram: `fibonacciDiagram` -/

section FibonacciExpansive

/-- Stationary Fibonacci Bratteli diagram with root `Unit` at level $0$, two vertices `Bool`
(`false` and `true`) at every level $n + 1$, two root edges `Bool`, and three edges `Fin 3` at
every higher level: `0` (`false → false`), `1` (`true → false`), and `2` (`false → true`). -/
@[expose] def fibonacciDiagram : BratteliDiagram where
  V | 0 => Unit | _ + 1 => Bool
  E | 0 => Bool | _ + 1 => Fin 3
  src | 0 => fun _ ↦ () | _ + 1 => fun e ↦ decide (e.1 = 1)
  tgt | 0 => id | _ + 1 => fun e ↦ decide (e.1 = 2)
  finite_V | 0 => inferInstanceAs (Finite Unit) | _ + 1 => inferInstanceAs (Finite Bool)
  finite_E | 0 => inferInstanceAs (Finite Bool) | _ + 1 => inferInstanceAs (Finite (Fin 3))
  nonempty_root := ⟨()⟩
  subsingleton_root := inferInstanceAs (Subsingleton Unit)
  surjective_src
    | 0 => fun () ↦ ⟨false, rfl⟩
    | _ + 1 => fun b ↦ by cases b with | false => exact ⟨0, rfl⟩ | true => exact ⟨1, rfl⟩
  surjective_tgt
    | 0 => fun b ↦ ⟨b, rfl⟩
    | _ + 1 => fun b ↦ by cases b with | false => exact ⟨0, rfl⟩ | true => exact ⟨2, rfl⟩

private def fibE0 (k : ℕ) : fibonacciDiagram.E (k + 1) := (0 : Fin 3)

private def fibE1 (k : ℕ) : fibonacciDiagram.E (k + 1) := (1 : Fin 3)

private def fibE2 (k : ℕ) : fibonacciDiagram.E (k + 1) := (2 : Fin 3)

private def fibFalse (k : ℕ) : fibonacciDiagram.V (k + 1) := fibonacciDiagram.src (k + 1) (fibE0 k)

private def fibTrue (k : ℕ) : fibonacciDiagram.V (k + 1) := fibonacciDiagram.src (k + 1) (fibE1 k)

private lemma fibFalse_ne_fibTrue (k : ℕ) : fibFalse k ≠ fibTrue k := Bool.false_ne_true

private lemma fibE0_ne_fibE1 (k : ℕ) : fibE0 k ≠ fibE1 k := by change (0 : Fin 3) ≠ 1; decide

private lemma fibE0_ne_fibE2 (k : ℕ) : fibE0 k ≠ fibE2 k := by change (0 : Fin 3) ≠ 2; decide

private lemma fibV_cases (k : ℕ) (v : fibonacciDiagram.V (k + 1)) :
    v = fibFalse k ∨ v = fibTrue k := by
  change (v : Bool) = false ∨ (v : Bool) = true
  exact (Bool.eq_false_or_eq_true v).symm

private lemma fibE_cases (k : ℕ) (e : fibonacciDiagram.E (k + 1)) :
    e = fibE0 k ∨ e = fibE1 k ∨ e = fibE2 k := by
  rcases (e : Fin 3) with ⟨_ | _ | _ | n, hn⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · omega

private lemma fib_src_E0 (k : ℕ) : fibonacciDiagram.src (k + 1) (fibE0 k) = fibFalse k := rfl

private lemma fib_src_E1 (k : ℕ) : fibonacciDiagram.src (k + 1) (fibE1 k) = fibTrue k := rfl

private lemma fib_src_E2 (k : ℕ) : fibonacciDiagram.src (k + 1) (fibE2 k) = fibFalse k := rfl

private lemma fib_tgt_E0 (k : ℕ) : fibonacciDiagram.tgt (k + 1) (fibE0 k) = fibFalse (k + 1) := rfl

private lemma fib_tgt_E1 (k : ℕ) : fibonacciDiagram.tgt (k + 1) (fibE1 k) = fibFalse (k + 1) := rfl

private lemma fib_tgt_E2 (k : ℕ) : fibonacciDiagram.tgt (k + 1) (fibE2 k) = fibTrue (k + 1) := rfl

/-- Periodic infinite paths in `fibonacciDiagram.PathSpace` shifted by phase `s : ℕ`, repeating
the 3-step edge cycle `(0, 2, 1)` (`false → false → true → false`). -/
@[expose] def fibonacciCyclePath (s : ℕ) : fibonacciDiagram.PathSpace where
  edge
    | 0 => decide (s % 3 = 2)
    | k + 1 =>
      ((if (k + s) % 3 = 0 then (0 : Fin 3) else if (k + s) % 3 = 1 then 2 else 1) : Fin 3)
  tgt_eq_src
    | 0 => by
      change decide (s % 3 = 2) =
        decide ((if (0 + s) % 3 = 0 then (0 : Fin 3) else if (0 + s) % 3 = 1 then 2 else 1).1 = 1)
      rcases (by omega : s % 3 = 0 ∨ s % 3 = 1 ∨ s % 3 = 2) with h | h | h <;> simp [h]
    | k + 1 => by
      change decide ((if (k + s) % 3 = 0 then (0 : Fin 3) else
          if (k + s) % 3 = 1 then 2 else 1).1 = 2) =
        decide ((if (k + 1 + s) % 3 = 0 then (0 : Fin 3) else
          if (k + 1 + s) % 3 = 1 then 2 else 1).1 = 1)
      rcases (by omega : (k + s) % 3 = 0 ∨ (k + s) % 3 = 1 ∨ (k + s) % 3 = 2) with h | h | h
      · have h1 : (k + 1 + s) % 3 = 1 := by omega
        simp [h, h1]
      · have h1 : (k + 1 + s) % 3 = 2 := by omega
        simp [h, h1]
      · have h1 : (k + 1 + s) % 3 = 0 := by omega
        simp [h, h1]

private lemma fibonacciCyclePath_edge_succ (s k : ℕ) :
    (fibonacciCyclePath s).edge (k + 1) =
      if (k + s) % 3 = 0 then fibE0 k else if (k + s) % 3 = 1 then fibE2 k else fibE1 k := rfl

/-- The path space `fibonacciDiagram.PathSpace` is nontrivial. -/
instance instNontrivialFibonacciDiagramPathSpace : Nontrivial fibonacciDiagram.PathSpace :=
  ⟨⟨fibonacciCyclePath 0, fibonacciCyclePath 1, fun h ↦ by
    have h1 := congrArg (fun x : fibonacciDiagram.PathSpace ↦ x.edge 1) h
    rw [fibonacciCyclePath_edge_succ, fibonacciCyclePath_edge_succ] at h1
    exact fibE0_ne_fibE2 0 (by simpa using h1)⟩⟩

private lemma fibonacci_reaches_false_succ :
    ∀ (n : ℕ) (v : fibonacciDiagram.V n), fibonacciDiagram.Reaches n (n + 1) v (fibFalse n)
  | 0, () => (BratteliDiagram.Reaches.refl (B := fibonacciDiagram) (n := 0) ()).step false rfl
  | k + 1, v => by
    rcases fibV_cases k v with rfl | rfl
    · exact (BratteliDiagram.Reaches.refl (fibFalse k)).step (fibE0 k) (fib_src_E0 k)
    · exact (BratteliDiagram.Reaches.refl (fibTrue k)).step (fibE1 k) (fib_src_E1 k)

/-- `fibonacciDiagram` is connected. -/
theorem fibonacciDiagram_isConnected : fibonacciDiagram.IsConnected :=
  fibonacciDiagram.isConnected_iff.2 fun n v₁ v₂ ↦ ⟨n + 1, Nat.lt_succ_self n, fibFalse n,
    fibonacci_reaches_false_succ n v₁, fibonacci_reaches_false_succ n v₂⟩

/-- `fibonacciDiagram` is topologically transitive. -/
theorem fibonacciDiagram_isTopologicallyTransitive : fibonacciDiagram.IsTopologicallyTransitive :=
  fibonacciDiagram_isConnected.isTopologicallyTransitive

/-- Every tail orbit in `fibonacciDiagram.PathSpace` is dense. -/
theorem dense_tailOrbit_fibonacciDiagram (z : fibonacciDiagram.PathSpace) :
    Dense (fibonacciDiagram.tailOrbit z) := by
  rw [fibonacciDiagram.dense_iff_forall_cylinder]
  intro n p
  have hreach_z : ∃ k : ℕ, n ≤ k ∧ z.vert (k + 1) = fibFalse k := by
    rcases fibV_cases n (z.vert (n + 1)) with hz | hz
    · exact ⟨n, le_rfl, hz⟩
    · refine ⟨n + 1, Nat.le_succ n, ?_⟩
      have hsrc : fibonacciDiagram.src (n + 1) (z.edge (n + 1)) = fibTrue n := by
        rw [z.src_edge (n + 1), hz]
      have he : z.edge (n + 1) = fibE1 n := by
        rcases fibE_cases n (z.edge (n + 1)) with h | h | h
        · rw [h, fib_src_E0] at hsrc; exact absurd hsrc (fibFalse_ne_fibTrue n)
        · exact h
        · rw [h, fib_src_E2] at hsrc; exact absurd hsrc (fibFalse_ne_fibTrue n)
      rw [← z.tgt_edge (n + 1), he]; exact fib_tgt_E1 n
  obtain ⟨k, hnk, hzk⟩ := hreach_z
  have hreach_false : ∀ r : ℕ, n ≤ r →
      fibonacciDiagram.Reaches n (r + 1) p.target (fibFalse r) := by
    intro r hr
    induction r, hr using Nat.le_induction with
    | base => exact fibonacci_reaches_false_succ n p.target
    | succ s _ ih => exact ih.step (fibE0 s) (fib_src_E0 s)
  have hr : fibonacciDiagram.Reaches n (k + 1) p.target (z.vert (k + 1)) := by
    rw [hzk]; exact hreach_false k hnk
  obtain ⟨q, hq⟩ := hr.exists_finPath_take_eq ⟨p, rfl⟩
  refine ⟨z.replacePrefix q,
    fibonacciDiagram.mem_tailOrbit_iff.2 (fibonacciDiagram.tailSetoid_replacePrefix z q), ?_⟩
  rw [BratteliDiagram.mem_cylinder_iff, ← (z.replacePrefix q).prefixPath_take hr.le,
    z.replacePrefix_prefixPath q, hq]

private def fib_inEdges_true_equiv (k : ℕ) :
    fibonacciDiagram.inEdges (k + 1) (fibTrue (k + 1)) ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨fibE2 k, fib_tgt_E2 k⟩
  left_inv := fun ⟨f, hf⟩ ↦ by
    rcases fibE_cases k f with rfl | rfl | rfl
    · exact absurd hf (fibFalse_ne_fibTrue (k + 1))
    · exact absurd hf (fibFalse_ne_fibTrue (k + 1))
    · rfl
  right_inv _ := rfl

private def fib_inEdges_false_equiv (k : ℕ) :
    fibonacciDiagram.inEdges (k + 1) (fibFalse (k + 1)) ≃ Bool where
  toFun f := decide ((f.1 : Fin 3).1 = 1)
  invFun b := if b then ⟨fibE1 k, fib_tgt_E1 k⟩ else ⟨fibE0 k, fib_tgt_E0 k⟩
  left_inv := fun ⟨f, hf⟩ ↦ by
    rcases fibE_cases k f with rfl | rfl | rfl
    · rfl
    · rfl
    · exact absurd hf.symm (fibFalse_ne_fibTrue (k + 1))
  right_inv b := by cases b <;> rfl

private lemma fibonacci_inDeg_zero (w : fibonacciDiagram.V 1) : fibonacciDiagram.inDeg 0 w = 1 := by
  rw [fibonacciDiagram.inDeg_def]
  let e : fibonacciDiagram.inEdges 0 w ≃ Unit :=
    { toFun := fun _ ↦ (), invFun := fun _ ↦ ⟨w, rfl⟩,
      left_inv := fun ⟨_, hf⟩ ↦ Subtype.ext hf.symm, right_inv := fun () ↦ rfl }
  rw [Nat.card_congr e]; simp

private lemma fibonacci_inDeg_false (k : ℕ) :
    fibonacciDiagram.inDeg (k + 1) (fibFalse (k + 1)) = 2 := by
  rw [fibonacciDiagram.inDeg_def, Nat.card_congr (fib_inEdges_false_equiv k)]; simp

private lemma fibonacci_inDeg_true (k : ℕ) :
    fibonacciDiagram.inDeg (k + 1) (fibTrue (k + 1)) = 1 := by
  rw [fibonacciDiagram.inDeg_def, Nat.card_congr (fib_inEdges_true_equiv k)]; simp

private lemma fibonacci_dim_succ_true (k : ℕ) :
    fibonacciDiagram.dim (k + 2) (fibTrue (k + 1)) =
      fibonacciDiagram.dim (k + 1) (fibFalse k) := by
  let _ : Fintype (fibonacciDiagram.inEdges (k + 1) (fibTrue (k + 1))) := Fintype.ofFinite _
  rw [fibonacciDiagram.dim_succ_eq_sum,
    ← (fib_inEdges_true_equiv k).symm.sum_comp (fun e ↦ fibonacciDiagram.dim (k + 1)
      (fibonacciDiagram.src (k + 1) e.1)), Fintype.sum_unique]
  exact congrArg (fibonacciDiagram.dim (k + 1)) (fib_src_E2 k)

private lemma fibonacci_dim_succ_false (k : ℕ) :
    fibonacciDiagram.dim (k + 2) (fibFalse (k + 1)) =
      fibonacciDiagram.dim (k + 1) (fibFalse k) + fibonacciDiagram.dim (k + 1) (fibTrue k) := by
  let _ : Fintype (fibonacciDiagram.inEdges (k + 1) (fibFalse (k + 1))) := Fintype.ofFinite _
  rw [fibonacciDiagram.dim_succ_eq_sum,
    ← (fib_inEdges_false_equiv k).symm.sum_comp (fun e ↦ fibonacciDiagram.dim (k + 1)
      (fibonacciDiagram.src (k + 1) e.1)), Fintype.sum_bool, add_comm]
  exact congrArg₂ (· + ·) (congrArg (fibonacciDiagram.dim (k + 1)) (fib_src_E0 k))
    (congrArg (fibonacciDiagram.dim (k + 1)) (fib_src_E1 k))

private lemma lexEquiv_succ_val_of_edgeRank_zero {B : BratteliDiagram.{u, v}}
    (ξ : EdgeOrdering B) (n : ℕ) (w : B.V (n + 1)) (p : B.FinPath (n + 1) w)
    (h0 : (ξ.edgeRank (p.1.edge (Fin.last n))).val = 0) :
    (ξ.lexEquiv (n + 1) w p).val =
      (ξ.lexEquiv n (B.src n (p.1.edge (Fin.last n))) ⟨p.1.init, p.1.init_target⟩).val := by
  rw [ξ.lexEquiv_succ_val n w p]
  have hlbl : (ξ.label n w (B.finPathSuccEquiv n w p).1).val = 0 := by
    rw [← ξ.edgeRank_val_of_tgt_eq]; exact h0
  have hIio : Finset.Iio (ξ.label n w (B.finPathSuccEquiv n w p).1) = ∅ := by
    ext j; simp only [Finset.mem_Iio, Fin.lt_def, hlbl, Nat.not_lt_zero, Finset.notMem_empty]
  rw [hIio, Finset.sum_empty, zero_add]; rfl

private lemma fibonacci_step_contra_of_min_zero (ξ : EdgeOrdering fibonacciDiagram) (k : ℕ)
    (hmin0 : (ξ.edgeRank (fibE0 k)).val = 0)
    {y y' : fibonacciDiagram.PathSpace} (hy : y ∉ ξ.exceptionalMinMax)
    (hy' : y' ∉ ξ.exceptionalMinMax)
    (hcode : ξ.pathCoding (k + 1) ⟨y, hy⟩ = ξ.pathCoding (k + 1) ⟨y', hy'⟩)
    (he0 : y.edge (k + 1) = fibE0 k) (he2 : y'.edge (k + 1) = fibE2 k) :
    False := by
  have hy_v1 : y.vert (k + 1) = fibFalse k := by rw [← y.src_edge (k + 1), he0, fib_src_E0]
  have hy'_v1 : y'.vert (k + 1) = fibFalse k := by rw [← y'.src_edge (k + 1), he2, fib_src_E2]
  have hy_v2 : y.vert (k + 2) = fibFalse (k + 1) := by rw [← y.tgt_edge (k + 1), he0, fib_tgt_E0]
  have hy'_v2 : y'.vert (k + 2) = fibTrue (k + 1) := by rw [← y'.tgt_edge (k + 1), he2, fib_tgt_E2]
  have hpre0 : y.prefixPath (k + 1) = y'.prefixPath (k + 1) := by
    simpa only [EdgeOrdering.pathCoding_apply, EdgeOrdering.iter_zero] using congrFun hcode 0
  let d := fibonacciDiagram.dim (k + 1) (fibFalse k)
  let r := (ξ.lexEquiv (k + 1) (y.vert (k + 1)) (y.finPrefix (k + 1))).val
  have hr_y : (ξ.lexEquiv (k + 2) (y.vert (k + 2)) (y.finPrefix (k + 2))).val = r :=
    (lexEquiv_succ_val_of_edgeRank_zero ξ (k + 1) _ (y.finPrefix (k + 2))
      (by change (ξ.edgeRank (y.edge (k + 1))).val = 0; rw [he0]; exact hmin0)).trans
      (ξ.lexEquiv_val_heq (y.src_edge (k + 1)) rfl)
  have hr_y' : (ξ.lexEquiv (k + 2) (y'.vert (k + 2)) (y'.finPrefix (k + 2))).val = r := by
    have h0' : (ξ.edgeRank ((y'.finPrefix (k + 2)).1.edge (Fin.last (k + 1)))).val = 0 := by
      change (ξ.edgeRank (y'.edge (k + 1))).val = 0
      have hlt := (ξ.edgeRank (y'.edge (k + 1))).isLt
      have hdeg1 : fibonacciDiagram.inDeg (k + 1) (fibonacciDiagram.tgt (k + 1) (y'.edge (k + 1))) =
          1 := by rw [y'.tgt_edge (k + 1), hy'_v2, fibonacci_inDeg_true k]
      omega
    refine (lexEquiv_succ_val_of_edgeRank_zero ξ (k + 1) _ (y'.finPrefix (k + 2)) h0').trans
      (ξ.lexEquiv_val_heq ?_ hpre0.symm)
    change fibonacciDiagram.src (k + 1) (y'.edge (k + 1)) = y.vert (k + 1)
    rw [y'.src_edge (k + 1), hy'_v1, hy_v1]
  let t : ℤ := (d : ℤ) - (r : ℤ)
  have hd_lt_false : d < fibonacciDiagram.dim (k + 2) (y.vert (k + 2)) := by
    rw [hy_v2, fibonacci_dim_succ_false k]
    have hpos := fibonacciDiagram.dim_pos (k + 1) (fibTrue k); dsimp only [d]; omega
  let s : Fin (fibonacciDiagram.dim (k + 2) (y.vert (k + 2))) := ⟨d, hd_lt_false⟩
  have ht_eq : (s : ℤ) - (ξ.lexEquiv (k + 2) (y.vert (k + 2)) (y.finPrefix (k + 2)) : ℤ) = t := by
    dsimp only [s, t]; rw [hr_y]
  have hy_t_vert2 : (ξ.iter hy t).vert (k + 2) = fibFalse (k + 1) := by
    rw [← ht_eq, ξ.vert_iter_eq_of_mem_block hy (k + 2) s le_rfl, hy_v2]
  have hy_t_rank :
      (ξ.lexEquiv (k + 2) ((ξ.iter hy t).vert (k + 2)) ((ξ.iter hy t).finPrefix (k + 2))).val =
        d := by rw [← ht_eq]; exact ξ.finPrefix_iter_eq_of_mem_block hy (k + 2) s
  have hy_t_v1 : (ξ.iter hy t).vert (k + 1) = fibTrue k := by
    rw [← (ξ.iter hy t).src_edge (k + 1)]
    have htgt : fibonacciDiagram.tgt (k + 1) ((ξ.iter hy t).edge (k + 1)) = fibFalse (k + 1) := by
      rw [(ξ.iter hy t).tgt_edge (k + 1), hy_t_vert2]
    rcases fibE_cases k ((ξ.iter hy t).edge (k + 1)) with h0 | h1 | h2
    · exfalso
      have hval := lexEquiv_succ_val_of_edgeRank_zero ξ (k + 1) _ ((ξ.iter hy t).finPrefix (k + 2))
        (by change (ξ.edgeRank ((ξ.iter hy t).edge (k + 1))).val = 0; rw [h0]; exact hmin0)
      have hsrc0 : fibonacciDiagram.src (k + 1)
          (((ξ.iter hy t).finPrefix (k + 2)).1.edge (Fin.last (k + 1))) = fibFalse k := by
        change fibonacciDiagram.src (k + 1) ((ξ.iter hy t).edge (k + 1)) = fibFalse k
        rw [h0, fib_src_E0]
      have hlt : (ξ.lexEquiv (k + 1)
          (fibonacciDiagram.src (k + 1)
            (((ξ.iter hy t).finPrefix (k + 2)).1.edge (Fin.last (k + 1))))
          ⟨((ξ.iter hy t).finPrefix (k + 2)).1.init,
            ((ξ.iter hy t).finPrefix (k + 2)).1.init_target⟩).val < d :=
        lt_of_lt_of_eq (Fin.isLt _) (congrArg (fibonacciDiagram.dim (k + 1)) hsrc0)
      rw [hy_t_rank] at hval; omega
    · rw [h1, fib_src_E1]
    · rw [h2, fib_tgt_E2] at htgt; exact absurd htgt.symm (fibFalse_ne_fibTrue (k + 1))
  have hd_true : fibonacciDiagram.dim (k + 2) (y'.vert (k + 2)) = d := by
    rw [hy'_v2]; exact fibonacci_dim_succ_true k
  have hd_pos : 0 < d := fibonacciDiagram.dim_pos (k + 1) (fibFalse k)
  let s' : Fin (fibonacciDiagram.dim (k + 2) (y'.vert (k + 2))) := ⟨d - 1, by rw [hd_true]; omega⟩
  have ht1_eq : (s' : ℤ) - (ξ.lexEquiv (k + 2) (y'.vert (k + 2)) (y'.finPrefix (k + 2)) : ℤ) =
      t - 1 := by dsimp only [s', t]; rw [hr_y']; omega
  have hy'_t1_v2 : (ξ.iter hy' (t - 1)).vert (k + 2) = fibTrue (k + 1) := by
    rw [← ht1_eq, ξ.vert_iter_eq_of_mem_block hy' (k + 2) s' le_rfl, hy'_v2]
  have hy'_t1_rank :
      (ξ.lexEquiv (k + 2) ((ξ.iter hy' (t - 1)).vert (k + 2))
        ((ξ.iter hy' (t - 1)).finPrefix (k + 2))).val = d - 1 := by
    rw [← ht1_eq]; exact ξ.finPrefix_iter_eq_of_mem_block hy' (k + 2) s'
  have hy'_t_min : (ξ.iter hy' t).finPrefix (k + 2) =
      ξ.minFinPath (k + 2) ((ξ.iter hy' t).vert (k + 2)) := by
    by_cases hstay : (ξ.iter hy' t).vert (k + 2) = fibTrue (k + 1)
    · have ht_step : (t - 1) + 1 = t := by omega
      have hstay' : (ξ.iter hy' ((t - 1) + 1)).vert (k + 2) = fibTrue (k + 1) := by rwa [ht_step]
      have hmod := ξ.lexEquiv_iter_add_one_mod hy' hy'_t1_v2 hstay'
      rw [ξ.lexEquiv_cast_val hstay', ξ.lexEquiv_cast_val hy'_t1_v2, hy'_t1_rank,
        fibonacci_dim_succ_true k] at hmod
      refine ξ.lexEquiv_val_eq_zero_iff.1 ?_
      have hstep : (ξ.lexEquiv (k + 2) ((ξ.iter hy' ((t - 1) + 1)).vert (k + 2))
          ((ξ.iter hy' ((t - 1) + 1)).finPrefix (k + 2))).val =
          (ξ.lexEquiv (k + 2) ((ξ.iter hy' t).vert (k + 2))
            ((ξ.iter hy' t).finPrefix (k + 2))).val :=
        ξ.lexEquiv_val_heq (by rw [ht_step]) (by rw [ht_step])
      rw [← hstep, hmod]; have hc : d - 1 + 1 = d := Nat.sub_add_cancel hd_pos
      dsimp only [d] at hc ⊢; rw [hc, Nat.mod_self]
    · exact ξ.finPrefix_eq_minFinPath_of_vert_pred_ne hy' (k + 2) t
        (by rw [hy'_t1_v2]; exact Ne.symm hstay)
  have hy'_t_min_edge : ξ.IsMinEdge (k + 1) ((ξ.iter hy' t).edge (k + 1)) := by
    simpa only [BratteliDiagram.PathSpace.coe_finPrefix,
      BratteliDiagram.PathSpace.prefixPath_edge, Fin.val_last] using
      ξ.eq_minFinPath_iff.1 hy'_t_min (Fin.last (k + 1))
  have hy'_t_v1 : (ξ.iter hy' t).vert (k + 1) = fibFalse k := by
    rw [← (ξ.iter hy' t).src_edge (k + 1)]
    rcases fibE_cases k ((ξ.iter hy' t).edge (k + 1)) with h0 | h1 | h2
    · rw [h0, fib_src_E0]
    · rw [h1, EdgeOrdering.isMinEdge_iff] at hy'_t_min_edge
      exact absurd ((ξ.edgeRank_val_eq_iff (fib_tgt_E0 k |>.trans (fib_tgt_E1 k).symm)).1
        (hmin0.trans hy'_t_min_edge.symm)) (fibE0_ne_fibE1 k)
    · rw [h2, fib_src_E2]
  have hsame_v1 : (ξ.iter hy t).vert (k + 1) = (ξ.iter hy' t).vert (k + 1) := by
    rw [← (ξ.iter hy t).prefixPath_target (k + 1), ← (ξ.iter hy' t).prefixPath_target (k + 1)]
    exact congrArg BratteliDiagram.RootPath.target (congrFun hcode t)
  rw [hy_t_v1, hy'_t_v1] at hsame_v1
  exact fibFalse_ne_fibTrue k hsame_v1.symm

private lemma fibonacci_pathCoding_succ_of_eq (ξ : EdgeOrdering fibonacciDiagram) (k : ℕ)
    {x x' : ξ.NonExtremal} (h : ξ.pathCoding (k + 1) x = ξ.pathCoding (k + 1) x') :
    ξ.pathCoding (k + 2) x = ξ.pathCoding (k + 2) x' := by
  rw [ξ.pathCoding_succ_eq_iff (k + 1)]
  refine ⟨h, funext fun m ↦ ?_⟩
  let y := ξ.iter x.2 m; let y' := ξ.iter x'.2 m
  have hy : y ∉ ξ.exceptionalMinMax := ξ.iter_not_mem_exceptionalMinMax x.2 m
  have hy' : y' ∉ ξ.exceptionalMinMax := ξ.iter_not_mem_exceptionalMinMax x'.2 m
  have hcode : ξ.pathCoding (k + 1) ⟨y, hy⟩ = ξ.pathCoding (k + 1) ⟨y', hy'⟩ := by
    dsimp only [y, y']; rw [ξ.pathCoding_iter (k + 1) x m, ξ.pathCoding_iter (k + 1) x' m, h]
  have hvert : y.vert (k + 1) = y'.vert (k + 1) := by
    simpa only [EdgeOrdering.pathCoding_apply, EdgeOrdering.iter_zero,
      BratteliDiagram.PathSpace.prefixPath_target] using
      congrArg BratteliDiagram.RootPath.target (congrFun hcode 0)
  have hcontra : ∀ (z z' : fibonacciDiagram.PathSpace) (hz : z ∉ ξ.exceptionalMinMax)
      (hz' : z' ∉ ξ.exceptionalMinMax),
      ξ.pathCoding (k + 1) ⟨z, hz⟩ = ξ.pathCoding (k + 1) ⟨z', hz'⟩ →
      z.edge (k + 1) = fibE0 k → z'.edge (k + 1) = fibE2 k → False := by
    intro z z' hz hz' hcz h0 h2
    have hdeg2 : fibonacciDiagram.inDeg (k + 1) (fibonacciDiagram.tgt (k + 1) (fibE0 k)) = 2 := by
      rw [fib_tgt_E0, fibonacci_inDeg_false k]
    have hlt2 : (ξ.edgeRank (fibE0 k)).val < 2 := lt_of_lt_of_eq (ξ.edgeRank (fibE0 k)).isLt hdeg2
    rcases (by omega : (ξ.edgeRank (fibE0 k)).val = 0 ∨ (ξ.edgeRank (fibE0 k)).val = 1) with
      hr0 | hr1
    · exact fibonacci_step_contra_of_min_zero ξ k hr0 hz hz' hcz h0 h2
    · have hzop : z ∉ ξ.op.exceptionalMinMax := by rw [EdgeOrdering.op_exceptionalMinMax]; exact hz
      have hz'op : z' ∉ ξ.op.exceptionalMinMax := by
        rw [EdgeOrdering.op_exceptionalMinMax]; exact hz'
      have hmin_op : (ξ.op.edgeRank (fibE0 k)).val = 0 := by
        rw [EdgeOrdering.edgeRank_op, Fin.val_rev, hr1, hdeg2]
      have hcz_op : ξ.op.pathCoding (k + 1) ⟨z, hzop⟩ = ξ.op.pathCoding (k + 1) ⟨z', hz'op⟩ := by
        rw [ξ.pathCoding_op (k + 1) ⟨z, hz⟩ hzop, ξ.pathCoding_op (k + 1) ⟨z', hz'⟩ hz'op, hcz]
      exact fibonacci_step_contra_of_min_zero ξ.op k hmin_op hzop hz'op hcz_op h0 h2
  change y.edge (k + 1) = y'.edge (k + 1)
  have hsrc : fibonacciDiagram.src (k + 1) (y.edge (k + 1)) =
      fibonacciDiagram.src (k + 1) (y'.edge (k + 1)) := by
    rw [y.src_edge (k + 1), y'.src_edge (k + 1), hvert]
  rcases fibE_cases k (y.edge (k + 1)) with he | he | he <;>
    rcases fibE_cases k (y'.edge (k + 1)) with he' | he' | he'
  · rw [he, he']
  · rw [he, he', fib_src_E0, fib_src_E1] at hsrc; exact absurd hsrc (fibFalse_ne_fibTrue k)
  · exact absurd (hcontra y y' hy hy' hcode he he') id
  · rw [he, he', fib_src_E1, fib_src_E0] at hsrc; exact absurd hsrc.symm (fibFalse_ne_fibTrue k)
  · rw [he, he']
  · rw [he, he', fib_src_E1, fib_src_E2] at hsrc; exact absurd hsrc.symm (fibFalse_ne_fibTrue k)
  · exact absurd (hcontra y' y hy' hy hcode.symm he' he) id
  · rw [he, he', fib_src_E2, fib_src_E1] at hsrc; exact absurd hsrc (fibFalse_ne_fibTrue k)
  · rw [he, he']

/-- Every edge ordering `ξ` on `fibonacciDiagram` is bilaterally $1$-expansive. -/
theorem fibonacciDiagram_isBilaterallyExpansiveAt_one (ξ : EdgeOrdering fibonacciDiagram) :
    ξ.IsBilaterallyExpansiveAt 1 := by
  intro x x' h1
  let x₀ : ξ.NonExtremal := ⟨x.1, (EdgeOrdering.mem_genericPaths_iff.1 x.2).2⟩
  let x₀' : ξ.NonExtremal := ⟨x'.1, (EdgeOrdering.mem_genericPaths_iff.1 x'.2).2⟩
  have hall : ∀ n : ℕ, ξ.pathCoding (n + 1) x₀ = ξ.pathCoding (n + 1) x₀' := fun n ↦ by
    induction n with | zero => exact h1 | succ k ih => exact fibonacci_pathCoding_succ_of_eq ξ k ih
  refine Subtype.ext (BratteliDiagram.PathSpace.ext_edge fun n ↦ ?_)
  simpa only [EdgeOrdering.pathCoding_apply, EdgeOrdering.iter_zero,
    BratteliDiagram.PathSpace.prefixPath_edge, Fin.val_last] using
    congrArg (fun p : fibonacciDiagram.RootPath (n + 1) ↦ p.edge (Fin.last n)) (congrFun (hall n) 0)

/-- Every edge ordering `ξ` on `fibonacciDiagram` is bilaterally expansive. -/
theorem fibonacciDiagram_isBilaterallyExpansive (ξ : EdgeOrdering fibonacciDiagram) :
    ξ.IsBilaterallyExpansive :=
  ⟨1, le_rfl, fibonacciDiagram_isBilaterallyExpansiveAt_one ξ⟩

/-- `fibonacciDiagram` is inherently expansive (positive `[Nontrivial]` witness). -/
theorem fibonacciDiagram_isInherentlyExpansive : fibonacciDiagram.IsInherentlyExpansive :=
  ⟨fibonacciDiagram_isTopologicallyTransitive, fibonacciDiagram_isBilaterallyExpansive⟩

private def boolEquivFin2 : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun i := decide (i.1 = 1)
  left_inv b := by cases b <;> rfl
  right_inv i := by rcases i with ⟨_ | _ | n, hn⟩ <;> [rfl; rfl; omega]

private def unitEquivFin1 : Unit ≃ Fin 1 where
  toFun _ := 0
  invFun _ := ()
  left_inv _ := rfl
  right_inv i := Fin.ext (Nat.lt_one_iff.1 i.2).symm

/-- Standard stationary incoming-edge ordering on `fibonacciDiagram`, ordering the two incoming
edges at `false` by `0 < 1` at every level `k + 1`. -/
noncomputable def fibonacciOrdering : EdgeOrdering fibonacciDiagram where
  label
    | 0, w =>
      { toFun := fun _ ↦ ⟨0, fibonacciDiagram.inDeg_pos 0 w⟩, invFun := fun _ ↦ ⟨w, rfl⟩,
        left_inv := fun ⟨_, hf⟩ ↦ Subtype.ext hf.symm,
        right_inv := fun ⟨i, hi⟩ ↦ by
          have hi1 : i < 1 := by simpa [fibonacci_inDeg_zero w] using hi
          ext; dsimp only; omega }
    | k + 1, false =>
      (fib_inEdges_false_equiv k).trans
        (boolEquivFin2.trans (finCongr (fibonacci_inDeg_false k).symm))
    | k + 1, true =>
      (fib_inEdges_true_equiv k).trans
        (unitEquivFin1.trans (finCongr (fibonacci_inDeg_true k).symm))

private lemma fibonacciOrdering_not_isMinEdge_one (k : ℕ) :
    ¬ fibonacciOrdering.IsMinEdge (k + 1) (fibE1 k) := by
  rw [EdgeOrdering.isMinEdge_iff, EdgeOrdering.edgeRank_def]
  change ¬ (1 : ℕ) = 0; decide

private lemma fibonacciOrdering_not_isMaxEdge_zero (k : ℕ) :
    ¬ fibonacciOrdering.IsMaxEdge (k + 1) (fibE0 k) := by
  intro hmax
  rw [EdgeOrdering.isMaxEdge_iff, EdgeOrdering.edgeRank_def] at hmax
  have h := hmax.trans (fibonacci_inDeg_false k)
  change (0 : ℕ) + 1 = 2 at h
  exact absurd h (by decide)

/-- Positive non-vacuity witness: every shifted cycle path `fibonacciCyclePath s` belongs to
`fibonacciOrdering.genericPaths`. -/
theorem fibonacciCyclePath_mem_genericPaths (s : ℕ) :
    fibonacciCyclePath s ∈ fibonacciOrdering.genericPaths := by
  rw [EdgeOrdering.mem_genericPaths_iff]
  refine ⟨dense_tailOrbit_fibonacciDiagram (fibonacciCyclePath s), ?_⟩
  rw [EdgeOrdering.mem_exceptionalMinMax_iff, EdgeOrdering.mem_evMinPaths_iff,
    EdgeOrdering.mem_evMaxPaths_iff]
  rintro (⟨N, hmin⟩ | ⟨N, hmax⟩)
  · let k := 3 * (N + s) + 2 - s
    have hmod : (k + s) % 3 = 2 := by omega
    have he : (fibonacciCyclePath s).edge (k + 1) = fibE1 k := by
      rw [fibonacciCyclePath_edge_succ]; simp [hmod]
    have h := hmin (k + 1) (by omega)
    rw [he] at h; exact fibonacciOrdering_not_isMinEdge_one k h
  · let k := 3 * (N + s) - s
    have hmod : (k + s) % 3 = 0 := by omega
    have he : (fibonacciCyclePath s).edge (k + 1) = fibE0 k := by
      rw [fibonacciCyclePath_edge_succ]; simp [hmod]
    have h := hmax (k + 1) (by omega)
    rw [he] at h; exact fibonacciOrdering_not_isMaxEdge_zero k h

/-- `fibonacciOrdering.GenericPath` is `[Nontrivial]`. -/
instance instNontrivialFibonacciOrderingGenericPath : Nontrivial fibonacciOrdering.GenericPath :=
  ⟨⟨⟨fibonacciCyclePath 0, fibonacciCyclePath_mem_genericPaths 0⟩,
    ⟨fibonacciCyclePath 1, fibonacciCyclePath_mem_genericPaths 1⟩, fun h ↦ by
      have h1 := congrArg (fun x : fibonacciOrdering.GenericPath ↦ x.1.edge 1) h
      dsimp only at h1
      rw [fibonacciCyclePath_edge_succ, fibonacciCyclePath_edge_succ] at h1
      exact fibE0_ne_fibE2 0 (by simpa using h1)⟩⟩

/-- Negative `[Nontrivial]` witness for `IsDepthPair`: for every `i ≥ 1`, the distinct generic
paths `fibonacciCyclePath 0` and `fibonacciCyclePath 1` do not form a depth-$i$ pair. -/
theorem not_isDepthPair_fibonacciCyclePath {i : ℕ} (hi : 1 ≤ i) :
    ¬ fibonacciOrdering.IsDepthPair i
        ⟨fibonacciCyclePath 0,
          (EdgeOrdering.mem_genericPaths_iff.1 (fibonacciCyclePath_mem_genericPaths 0)).2⟩
        ⟨fibonacciCyclePath 1,
          (EdgeOrdering.mem_genericPaths_iff.1 (fibonacciCyclePath_mem_genericPaths 1)).2⟩ :=
  (fibonacciOrdering.isBilaterallyExpansiveAt_iff_no_depthPair 1).1
    (fibonacciDiagram_isBilaterallyExpansiveAt_one fibonacciOrdering) i hi
    ⟨fibonacciCyclePath 0, fibonacciCyclePath_mem_genericPaths 0⟩
    ⟨fibonacciCyclePath 1, fibonacciCyclePath_mem_genericPaths 1⟩

end FibonacciExpansive

end PaperLib.Dynamics
