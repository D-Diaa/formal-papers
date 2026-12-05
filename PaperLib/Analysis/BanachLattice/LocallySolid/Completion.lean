module

public import PaperLib.Analysis.LocallyConvex.Completion
public import PaperLib.Analysis.BanachLattice.LocallySolid.Basic

import TauCeti.Topology.Algebra.UniformMulAction

/-!
# Topological Completions of Locally Solid Vector Lattices and Kawai's Theorem

Theory of topological completions of Hausdorff locally solid vector lattices on top of
`PaperLib.Analysis.BanachLattice.LocallySolid.Basic`, `PaperLib.Analysis.LocallyConvex.Completion`,
and Mathlib's `UniformSpace.Completion` / `AbstractCompletion`, proved under standard Lean axioms:

1. **Topological completion predicate & checklist**: `PaperLib.VectorLattice.IsCompletion`, its
   projection API, and the three-point completion checklist
   `PaperLib.VectorLattice.isCompletion_of_dense_nonneg` (completeness, vector-lattice embedding,
   and density of `J(X_+)` in `Y_+`).
2. **Canonical locally solid completion `UniformSpace.Completion`**: canonical uniformly continuous
   lattice operations `⊔`, `⊓`, partial order `≤`, ordered monoid and `PosSMulMono` structure,
   `PaperLib.IsLocallySolid (UniformSpace.Completion X)`, stability of solid seminorms under
   `Seminorm.completion`, `PaperLib.VectorLattice.isCompletion_uniformCompletion`, and uniqueness
   up to continuous linear homeomorphism and vector-lattice isomorphism
   (`PaperLib.VectorLattice.IsCompletion.continuousLinearEquiv` and
   `PaperLib.VectorLattice.IsCompletion.orderIso`).
3. **Aliprantis's Lebesgue permanence theorem**: if `X` has the Lebesgue property, then any
   topological completion `(Y, J)` of `X` also has the Lebesgue property
   (`PaperLib.VectorLattice.IsCompletion.isLebesgue`).
4. **Kawai–Aliprantis regularity criterion**: for any topological completion `(Y, J)` of a
   Hausdorff locally solid vector lattice `X`, `J(X)` is regular in `Y` if and only if every
   topologically Cauchy net in `X_+` that order converges to `0` converges to `0` topologically
   (`PaperLib.VectorLattice.IsCompletion.isRegularSublattice_range_iff` and
   `PaperLib.VectorLattice.IsCompletion.isRegularHom_iff`).
5. **Non-vacuity witnesses**: `UniformSpace.Completion ℝ` and the identity completion `(ℝ, id)`.

## Main declarations

- `PaperLib.VectorLattice.IsCompletion`, `PaperLib.VectorLattice.isCompletion_def`,
  `PaperLib.VectorLattice.isCompletion_iff`, `PaperLib.VectorLattice.isCompletion_of_dense_nonneg`
- `PaperLib.VectorLattice.exists_closed_solid_nhds_seq`,
  `PaperLib.VectorLattice.sum_mem_of_nhds_seq`
- `PaperLib.UniformSpace.Completion.instLattice`,
  `PaperLib.UniformSpace.Completion.instIsOrderedAddMonoid`,
  `PaperLib.UniformSpace.Completion.instPosSMulMono`,
  `PaperLib.UniformSpace.Completion.instIsLocallySolid`,
  `PaperLib.Seminorm.IsSolid.completion`,
  `PaperLib.VectorLattice.isCompletion_uniformCompletion`
- `PaperLib.VectorLattice.IsCompletion.continuousLinearEquiv`,
  `PaperLib.VectorLattice.IsCompletion.orderIso`
- `PaperLib.VectorLattice.IsCompletion.isLebesgue`
- `PaperLib.VectorLattice.IsCompletion.isRegularSublattice_range_iff`,
  `PaperLib.VectorLattice.IsCompletion.isRegularHom_iff`
-/

public section

open Filter Set Topology UniformSpace
open scoped Uniformity
open VectorLattice

universe u v

namespace PaperLib

namespace VectorLattice

/-! ### Neighborhood-Sequence Helpers for Locally Solid Completions -/

section NhdsSequence

/-- In any locally solid topological additive group, every neighborhood `U` of `0` yields a
decreasing sequence `V : ℕ → Set E` of closed solid neighborhoods of `0` with `V 0 ⊆ U` and
`V (k + 1) + V (k + 1) ⊆ V k`. -/
theorem exists_closed_solid_nhds_seq {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [TopologicalSpace E] [IsTopologicalAddGroup E] [IsLocallySolid E]
    {U : Set E} (hU : U ∈ 𝓝 (0 : E)) :
    ∃ V : ℕ → Set E,
      V 0 ⊆ U ∧
      (∀ k, V k ∈ 𝓝 (0 : E)) ∧
      (∀ k, IsClosed (V k)) ∧
      (∀ k, LatticeOrderedAddCommGroup.IsSolid (V k)) ∧
      (∀ k, V (k + 1) ⊆ V k) ∧
      (∀ k, ∀ a ∈ V (k + 1), ∀ b ∈ V (k + 1), a + b ∈ V k) := by
  classical
  let step : {W : Set E // W ∈ 𝓝 (0 : E) ∧ IsClosed W ∧
      LatticeOrderedAddCommGroup.IsSolid W} →
      {W : Set E // W ∈ 𝓝 (0 : E) ∧ IsClosed W ∧
        LatticeOrderedAddCommGroup.IsSolid W} := fun S ↦
    let hhalf := exists_nhds_zero_half S.2.1
    let hmem : hhalf.choose ∩ S.1 ∈ 𝓝 (0 : E) := Filter.inter_mem hhalf.choose_spec.1 S.2.1
    let hsol := IsLocallySolid.exists_isClosed_isSolid_nhds_zero hmem
    ⟨hsol.choose, hsol.choose_spec.1, hsol.choose_spec.2.1, hsol.choose_spec.2.2.1⟩
  have hstep_sub : ∀ S, (step S).1 ⊆ S.1 := fun S ↦ by
    dsimp [step]
    let hhalf := exists_nhds_zero_half S.2.1
    let hsol := IsLocallySolid.exists_isClosed_isSolid_nhds_zero
      (Filter.inter_mem hhalf.choose_spec.1 S.2.1)
    exact hsol.choose_spec.2.2.2.trans Set.inter_subset_right
  have hstep_add : ∀ S, ∀ a ∈ (step S).1, ∀ b ∈ (step S).1, a + b ∈ S.1 := fun S a ha b hb ↦ by
    dsimp [step] at ha hb
    let hhalf := exists_nhds_zero_half S.2.1
    let hsol := IsLocallySolid.exists_isClosed_isSolid_nhds_zero
      (Filter.inter_mem hhalf.choose_spec.1 S.2.1)
    exact hhalf.choose_spec.2 _ (hsol.choose_spec.2.2.2 ha).1 _ (hsol.choose_spec.2.2.2 hb).1
  have h0 := IsLocallySolid.exists_isClosed_isSolid_nhds_zero hU
  let S₀ : {W : Set E // W ∈ 𝓝 (0 : E) ∧ IsClosed W ∧
      LatticeOrderedAddCommGroup.IsSolid W} :=
    ⟨h0.choose, h0.choose_spec.1, h0.choose_spec.2.1, h0.choose_spec.2.2.1⟩
  let seq : ℕ → {W : Set E // W ∈ 𝓝 (0 : E) ∧ IsClosed W ∧
      LatticeOrderedAddCommGroup.IsSolid W} := Nat.rec S₀ (fun _ prev ↦ step prev)
  refine ⟨fun k ↦ (seq k).1, h0.choose_spec.2.2.2, fun k ↦ (seq k).2.1,
    fun k ↦ (seq k).2.2.1, fun k ↦ (seq k).2.2.2,
    fun k ↦ hstep_sub (seq k), fun k ↦ hstep_add (seq k)⟩

/-- Telescoping finite sum inclusion for a neighborhood sequence satisfying `V (k + 1) + V (k + 1)
⊆ V k`: if `a k ∈ V (m + k + 1)` for all `k < n`, then `∑ k ∈ Finset.range n, a k ∈ V m`. -/
theorem sum_mem_of_nhds_seq {E : Type*} [AddCommGroup E]
    {V : ℕ → Set E} (h0 : ∀ k, (0 : E) ∈ V k)
    (hadd : ∀ k, ∀ a ∈ V (k + 1), ∀ b ∈ V (k + 1), a + b ∈ V k)
    (m n : ℕ) {a : ℕ → E} (ha : ∀ k < n, a k ∈ V (m + k + 1)) :
    ∑ k ∈ Finset.range n, a k ∈ V m := by
  induction n generalizing m a with
  | zero => simpa using h0 m
  | succ n ih =>
    rw [Finset.sum_range_succ']
    have ha0 : a 0 ∈ V (m + 1) := by simpa using ha 0 (Nat.succ_pos n)
    have htail : ∑ k ∈ Finset.range n, a (k + 1) ∈ V (m + 1) := by
      refine ih (m + 1) (a := fun k ↦ a (k + 1)) fun k hk ↦ ?_
      simpa [add_assoc, add_left_comm, add_comm] using ha (k + 1) (Nat.add_lt_add_right hk 1)
    rw [add_comm]
    exact hadd m _ ha0 _ htail

end NhdsSequence

/-! ### Topological Completion Predicate and 3-Point Checklist -/

section CompletionPredicate

/-- A pair `(Y, J)` is a *topological completion* of a locally solid vector lattice `X` if `Y` is
a complete Hausdorff locally solid real topological vector lattice, `J : X →ₗ[ℝ] Y` is a
topological embedding and vector lattice homomorphism with dense range, and `closure (J '' X₊) =
Y₊`. -/
@[expose] def IsCompletion {X Y : Type*}
    [AddCommGroup X] [Lattice X] [Module ℝ X] [TopologicalSpace X]
    [AddCommGroup Y] [Lattice Y] [Module ℝ Y] [UniformSpace Y]
    (J : X →ₗ[ℝ] Y) : Prop :=
  CompleteSpace Y ∧ T2Space Y ∧ IsUniformAddGroup Y ∧ ContinuousSMul ℝ Y ∧
    IsLocallySolid Y ∧ Topology.IsEmbedding J ∧ VectorLattice.IsLatticeHom J ∧
    DenseRange J ∧
    closure (J '' positiveCone X) = positiveCone Y

theorem isCompletion_def {X Y : Type*}
    [AddCommGroup X] [Lattice X] [Module ℝ X] [TopologicalSpace X]
    [AddCommGroup Y] [Lattice Y] [Module ℝ Y] [UniformSpace Y]
    (J : X →ₗ[ℝ] Y) :
    IsCompletion J =
      (CompleteSpace Y ∧ T2Space Y ∧ IsUniformAddGroup Y ∧ ContinuousSMul ℝ Y ∧
        IsLocallySolid Y ∧ Topology.IsEmbedding J ∧ VectorLattice.IsLatticeHom J ∧
        DenseRange J ∧
        closure (J '' positiveCone X) = positiveCone Y) := rfl

@[grind =]
theorem isCompletion_iff {X Y : Type*}
    [AddCommGroup X] [Lattice X] [Module ℝ X] [TopologicalSpace X]
    [AddCommGroup Y] [Lattice Y] [Module ℝ Y] [UniformSpace Y]
    {J : X →ₗ[ℝ] Y} :
    IsCompletion J ↔
      (CompleteSpace Y ∧ T2Space Y ∧ IsUniformAddGroup Y ∧ ContinuousSMul ℝ Y ∧
        IsLocallySolid Y ∧ Topology.IsEmbedding J ∧ VectorLattice.IsLatticeHom J ∧
        DenseRange J ∧
        closure (J '' positiveCone X) = positiveCone Y) := Iff.rfl

section Projections

variable {X Y : Type*}
  [AddCommGroup X] [Lattice X] [Module ℝ X] [TopologicalSpace X]
  [AddCommGroup Y] [Lattice Y] [Module ℝ Y] [UniformSpace Y]
  {J : X →ₗ[ℝ] Y}

theorem IsCompletion.completeSpace (h : IsCompletion J) : CompleteSpace Y := h.1

theorem IsCompletion.t2Space (h : IsCompletion J) : T2Space Y := h.2.1

theorem IsCompletion.isUniformAddGroup (h : IsCompletion J) : IsUniformAddGroup Y := h.2.2.1

theorem IsCompletion.continuousSMul (h : IsCompletion J) : ContinuousSMul ℝ Y := h.2.2.2.1

theorem IsCompletion.isLocallySolid (h : IsCompletion J) : IsLocallySolid Y := h.2.2.2.2.1

theorem IsCompletion.isEmbedding (h : IsCompletion J) : Topology.IsEmbedding J := h.2.2.2.2.2.1

theorem IsCompletion.isLatticeHom (h : IsCompletion J) : VectorLattice.IsLatticeHom J :=
  h.2.2.2.2.2.2.1

theorem IsCompletion.denseRange (h : IsCompletion J) : DenseRange J := h.2.2.2.2.2.2.2.1

theorem IsCompletion.closure_image_positiveCone (h : IsCompletion J) :
    closure (J '' positiveCone X) = positiveCone Y := h.2.2.2.2.2.2.2.2

theorem IsCompletion.injective (h : IsCompletion J) : Function.Injective J :=
  h.isEmbedding.injective

theorem IsCompletion.le_iff [IsOrderedAddMonoid X] [IsOrderedAddMonoid Y] (h : IsCompletion J)
    {x₁ x₂ : X} :
    J x₁ ≤ J x₂ ↔ x₁ ≤ x₂ :=
  h.isLatticeHom.le_iff_of_injective h.injective

theorem IsCompletion.mem_closure_image_nonneg (h : IsCompletion J) {y : Y} (hy : 0 ≤ y) :
    y ∈ closure (J '' positiveCone X) :=
  h.closure_image_positiveCone ▸ hy

/-- Density approximation of nonnegative elements of a completion `Y` by nonnegative elements of
`X` within any zero-neighborhood `U` of `Y`. -/
theorem IsCompletion.exists_nonneg_sub_mem_nhds (h : IsCompletion J) {y : Y} (hy : 0 ≤ y)
    {U : Set Y} (hU : U ∈ 𝓝 (0 : Y)) : ∃ x : X, 0 ≤ x ∧ J x - y ∈ U := by
  have : IsUniformAddGroup Y := h.isUniformAddGroup
  have hnhds : {z : Y | z - y ∈ U} ∈ 𝓝 y :=
    (continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds (by simpa using hU)
  obtain ⟨z, hzU, x, hx0, rfl⟩ :=
    mem_closure_iff_nhds.mp (h.mem_closure_image_nonneg hy) _ hnhds
  exact ⟨x, hx0, hzU⟩

end Projections

/-- **Three-point completion checklist**: if `Y` is a complete Hausdorff locally solid real
topological vector lattice, `J : X →ₗ[ℝ] Y` is a topological embedding and vector lattice
homomorphism, and `J(X_+)` is dense in `Y_+`, then `(Y, J)` is a topological completion of `X`. -/
theorem isCompletion_of_dense_nonneg {X Y : Type*}
    [AddCommGroup X] [Lattice X] [Module ℝ X] [TopologicalSpace X]
    [AddCommGroup Y] [Lattice Y] [IsOrderedAddMonoid Y] [Module ℝ Y] [UniformSpace Y]
    [IsUniformAddGroup Y] [CompleteSpace Y] [T2Space Y] [ContinuousSMul ℝ Y] [IsLocallySolid Y]
    {J : X →ₗ[ℝ] Y} (hind : Topology.IsEmbedding J) (hJ : VectorLattice.IsLatticeHom J)
    (hdense : positiveCone Y ⊆ closure (J '' positiveCone X)) :
    IsCompletion J := by
  have hcone : closure (J '' positiveCone X) = positiveCone Y := by
    refine le_antisymm (closure_minimal ?_ IsLocallySolid.isClosed_nonneg) hdense
    rintro _ ⟨x, hx, rfl⟩
    exact hJ.nonneg_of_nonneg hx
  have hrange : DenseRange J := by
    let _ : TopologicalLattice Y := IsLocallySolid.toTopologicalLattice
    intro y
    have hypos : y⁺ ∈ closure (J '' positiveCone X) := hcone ▸ posPart_nonneg y
    have hyneg : y⁻ ∈ closure (J '' positiveCone X) := hcone ▸ negPart_nonneg y
    rw [mem_closure_iff_nhds]
    intro U hU
    have hcont : ContinuousAt (fun p : Y × Y ↦ p.1 - p.2) (y⁺, y⁻) :=
      (continuous_fst.sub continuous_snd).continuousAt
    have hU' : (fun p : Y × Y ↦ p.1 - p.2) ⁻¹' U ∈ 𝓝 (y⁺, y⁻) :=
      hcont.preimage_mem_nhds (by simpa [posPart_sub_negPart] using hU)
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hU'
    obtain ⟨V₁, hV₁, V₂, hV₂, hV₁₂⟩ := hU'
    obtain ⟨_, haV₁, a, _, rfl⟩ := mem_closure_iff_nhds.mp hypos V₁ hV₁
    obtain ⟨_, hbV₂, b, _, rfl⟩ := mem_closure_iff_nhds.mp hyneg V₂ hV₂
    refine ⟨J (a - b), ?_, ⟨a - b, rfl⟩⟩
    simpa [map_sub] using hV₁₂ (Set.mk_mem_prod haV₁ hbV₂)
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    hind, hJ, hrange, hcone⟩

end CompletionPredicate

end VectorLattice

/-! ### Locally Solid Lattice Structure on `UniformSpace.Completion` -/

namespace UniformSpace.Completion

open _root_.UniformSpace.Completion

section LatticeStructure

variable {X : Type*} [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]
  [UniformSpace X] [IsUniformAddGroup X] [IsLocallySolid X]

/-- Continuous extension of binary join `⊔` to `UniformSpace.Completion X`. -/
noncomputable instance instMax : Max (Completion X) where
  max := Completion.map₂ (· ⊔ ·)

/-- Continuous extension of binary meet `⊓` to `UniformSpace.Completion X`. -/
noncomputable instance instMin : Min (Completion X) where
  min := Completion.map₂ (· ⊓ ·)

@[simp, norm_cast, grind =]
theorem coe_sup (a b : X) :
    ((a ⊔ b : X) : Completion X) = (a : Completion X) ⊔ (b : Completion X) :=
  (Completion.map₂_coe_coe a b (· ⊔ ·) IsLocallySolid.uniformContinuous_sup).symm

@[simp, norm_cast, grind =]
theorem coe_inf (a b : X) :
    ((a ⊓ b : X) : Completion X) = (a : Completion X) ⊓ (b : Completion X) :=
  (Completion.map₂_coe_coe a b (· ⊓ ·) IsLocallySolid.uniformContinuous_inf).symm

omit [AddCommGroup X] [IsOrderedAddMonoid X] [IsUniformAddGroup X] [IsLocallySolid X] in
theorem continuous_sup_completion :
    Continuous (fun p : Completion X × Completion X ↦ p.1 ⊔ p.2) :=
  Completion.continuous_map₂ continuous_fst continuous_snd

omit [AddCommGroup X] [IsOrderedAddMonoid X] [IsUniformAddGroup X] [IsLocallySolid X] in
theorem continuous_inf_completion :
    Continuous (fun p : Completion X × Completion X ↦ p.1 ⊓ p.2) :=
  Completion.continuous_map₂ continuous_fst continuous_snd

private lemma sup_comm_compl (x y : Completion X) : x ⊔ y = y ⊔ x := by
  induction x, y using Completion.induction_on₂ with
  | hp =>
    exact isClosed_eq (continuous_sup_completion (X := X))
      ((continuous_sup_completion (X := X)).comp continuous_swap)
  | ih a b => simp only [← coe_sup, sup_comm]

private lemma sup_assoc_compl (x y z : Completion X) : (x ⊔ y) ⊔ z = x ⊔ (y ⊔ z) := by
  induction x, y, z using Completion.induction_on₃ with
  | hp =>
    exact isClosed_eq
      ((continuous_sup_completion (X := X)).comp
        (((continuous_sup_completion (X := X)).comp
          (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
            (continuous_snd.comp continuous_snd)))
      ((continuous_sup_completion (X := X)).comp
        (continuous_fst.prodMk ((continuous_sup_completion (X := X)).comp continuous_snd)))
  | ih a b c => simp only [← coe_sup, sup_assoc]

private lemma sup_idem_compl (x : Completion X) : x ⊔ x = x := by
  induction x using Completion.induction_on with
  | hp =>
    exact isClosed_eq
      ((continuous_sup_completion (X := X)).comp (continuous_id.prodMk continuous_id))
      continuous_id
  | ih a => simp only [← coe_sup, sup_idem]

private lemma inf_comm_compl (x y : Completion X) : x ⊓ y = y ⊓ x := by
  induction x, y using Completion.induction_on₂ with
  | hp =>
    exact isClosed_eq (continuous_inf_completion (X := X))
      ((continuous_inf_completion (X := X)).comp continuous_swap)
  | ih a b => simp only [← coe_inf, inf_comm]

private lemma sup_inf_self_compl (x y : Completion X) : x ⊔ (x ⊓ y) = x := by
  induction x, y using Completion.induction_on₂ with
  | hp =>
    exact isClosed_eq
      ((continuous_sup_completion (X := X)).comp
        (continuous_fst.prodMk (continuous_inf_completion (X := X))))
      continuous_fst
  | ih a b => simp only [← coe_inf, ← coe_sup, sup_inf_self]

private lemma sup_inf_distrib_left_compl (x y z : Completion X) :
    x ⊔ (y ⊓ z) = (x ⊔ y) ⊓ (x ⊔ z) := by
  let _ : DistribLattice X := AddGroup.toDistribLattice X
  induction x, y, z using Completion.induction_on₃ with
  | hp =>
    exact isClosed_eq
      ((continuous_sup_completion (X := X)).comp (continuous_fst.prodMk
        ((continuous_inf_completion (X := X)).comp continuous_snd)))
      ((continuous_inf_completion (X := X)).comp
        (((continuous_sup_completion (X := X)).comp
          (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
          ((continuous_sup_completion (X := X)).comp
            (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))))
  | ih a b c => simp only [← coe_inf, ← coe_sup, sup_inf_left]

/-- Canonical partial order on `UniformSpace.Completion X` defined via `x ≤ y ↔ x ⊔ y = y`. -/
noncomputable instance instPartialOrder : PartialOrder (Completion X) where
  le x y := x ⊔ y = y
  le_refl x := by exact sup_idem_compl x
  le_antisymm x y hxy hyx := by
    calc x = y ⊔ x := hyx.symm
      _ = x ⊔ y := sup_comm_compl y x
      _ = y := hxy
  le_trans x y z hxy hyz := by
    calc x ⊔ z = x ⊔ (y ⊔ z) := by rw [hyz]
      _ = (x ⊔ y) ⊔ z := (sup_assoc_compl x y z).symm
      _ = y ⊔ z := by rw [hxy]
      _ = z := hyz

theorem le_iff_sup_eq (x y : Completion X) : x ≤ y ↔ x ⊔ y = y := Iff.rfl

@[simp, norm_cast, grind =]
theorem coe_le_coe [T0Space X] {a b : X} :
    (a : Completion X) ≤ (b : Completion X) ↔ a ≤ b := by
  rw [le_iff_sup_eq, ← coe_sup, coe_inj, sup_eq_right]

/-- Canonical lattice structure on `UniformSpace.Completion X`. -/
noncomputable instance instLattice : Lattice (Completion X) where
  sup := (· ⊔ ·)
  inf := (· ⊓ ·)
  le_sup_left x y := by
    change x ⊔ (x ⊔ y) = x ⊔ y
    rw [← sup_assoc_compl, sup_idem_compl]
  le_sup_right x y := by
    change y ⊔ (x ⊔ y) = x ⊔ y
    rw [sup_comm_compl y (x ⊔ y), sup_assoc_compl, sup_idem_compl]
  sup_le x y z hxz hyz := by
    change (x ⊔ y) ⊔ z = z
    rw [sup_assoc_compl, hyz, hxz]
  inf_le_left x y := by
    change (x ⊓ y) ⊔ x = x
    rw [sup_comm_compl, sup_inf_self_compl]
  inf_le_right x y := by
    change (x ⊓ y) ⊔ y = y
    rw [inf_comm_compl, sup_comm_compl, sup_inf_self_compl]
  le_inf x y z hxy hxz := by
    change x ⊔ (y ⊓ z) = y ⊓ z
    rw [sup_inf_distrib_left_compl, hxy, hxz]

/-- Join on `UniformSpace.Completion X` is jointly continuous. -/
instance instContinuousSup : ContinuousSup (Completion X) := ⟨continuous_sup_completion⟩

/-- Meet on `UniformSpace.Completion X` is jointly continuous. -/
instance instContinuousInf : ContinuousInf (Completion X) := ⟨continuous_inf_completion⟩

/-- `UniformSpace.Completion X` carries `TopologicalLattice`. -/
instance instTopologicalLattice : TopologicalLattice (Completion X) := TopologicalLattice.mk

/-- Translation invariance of the order on `UniformSpace.Completion X`. -/
instance instIsOrderedAddMonoid : IsOrderedAddMonoid (Completion X) where
  add_le_add_left x y hxy z := by
    have hdist : ∀ u v w : Completion X, (w + u) ⊔ (w + v) = w + (u ⊔ v) := fun u v w ↦ by
      induction u, v, w using Completion.induction_on₃ with
      | hp =>
        exact isClosed_eq
          ((continuous_sup_completion (X := X)).comp
            (((continuous_snd.comp continuous_snd).add continuous_fst).prodMk
              ((continuous_snd.comp continuous_snd).add (continuous_fst.comp continuous_snd))))
          ((continuous_snd.comp continuous_snd).add
            ((continuous_sup_completion (X := X)).comp
              (continuous_fst.prodMk (continuous_fst.comp continuous_snd))))
      | ih a b c => simp only [← coe_add, ← coe_sup, add_sup]
    rw [le_iff_sup_eq] at hxy ⊢
    rw [add_comm x z, add_comm y z, hdist x y z, hxy]

@[simp, norm_cast, grind =]
theorem coe_abs (a : X) : ((|a| : X) : Completion X) = |(a : Completion X)| := by
  change ((a ⊔ -a : X) : Completion X) = (a : Completion X) ⊔ -(a : Completion X)
  rw [coe_sup, coe_neg]

@[simp, norm_cast, grind =]
theorem coe_posPart (a : X) : ((a⁺ : X) : Completion X) = (a : Completion X)⁺ := by
  change ((a ⊔ 0 : X) : Completion X) = (a : Completion X) ⊔ 0
  rw [coe_sup, coe_zero]

@[simp, norm_cast, grind =]
theorem coe_negPart (a : X) : ((a⁻ : X) : Completion X) = (a : Completion X)⁻ := by
  change (((-a) ⊔ 0 : X) : Completion X) = -(a : Completion X) ⊔ 0
  rw [coe_sup, coe_neg, coe_zero]

/-- The separated uniform completion of a locally solid vector lattice is locally solid. -/
instance instIsLocallySolid : IsLocallySolid (Completion X) where
  exists_isSolid_nhds_zero U hU := by
    obtain ⟨C, ⟨hC_nhds, hC_closed⟩, hCU⟩ := (closed_nhds_basis (0 : Completion X)).mem_iff.mp hU
    have hV_nhds : ((↑) : X → Completion X) ⁻¹' C ∈ 𝓝 (0 : X) :=
      (continuous_coe X).continuousAt (by simpa using hC_nhds)
    obtain ⟨W, hW_nhds, hW_solid, hWV⟩ := IsLocallySolid.exists_isSolid_nhds_zero hV_nhds
    have habs_cont : Continuous (abs : Completion X → Completion X) :=
      continuous_id.sup continuous_neg
    refine ⟨closure (((↑) : X → Completion X) '' W), ?_, ?_, ?_⟩
    · simpa using (isDenseInducing_coe (α := X)).closure_image_mem_nhds hW_nhds
    · intro x hx y hyx
      have hy_eq : (y ⊓ |x|) ⊔ -|x| = y := by
        rw [inf_eq_left.mpr ((le_abs_self y).trans hyx),
          sup_eq_left.mpr (neg_le.mp ((neg_le_abs y).trans hyx))]
      have hstep1 : ∀ a ∈ W, (y ⊓ |(a : Completion X)|) ⊔ -|(a : Completion X)| ∈
          closure (((↑) : X → Completion X) '' W) := fun a haW ↦ by
        let φ : Completion X → Completion X :=
          fun z ↦ (z ⊓ |(a : Completion X)|) ⊔ -|(a : Completion X)|
        have hcont : Continuous φ := (continuous_id.inf continuous_const).sup continuous_const
        have hyuniv : y ∈ closure (Set.range ((↑) : X → Completion X)) :=
          denseRange_coe (α := X) y
        have hφy : φ y ∈ closure (φ '' Set.range ((↑) : X → Completion X)) :=
          image_closure_subset_closure_image hcont ⟨y, hyuniv, rfl⟩
        refine closure_mono ?_ hφy
        rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
        refine ⟨(b ⊓ |a|) ⊔ -|a|, hW_solid haW ?_, ?_⟩
        · refine sup_le
            (sup_le inf_le_right ((neg_nonpos.mpr (abs_nonneg a)).trans (abs_nonneg a))) ?_
          rw [neg_sup, neg_neg]
          exact inf_le_right
        · simp only [coe_sup, coe_inf, coe_neg, coe_abs, φ]
      let ψ : Completion X → Completion X := fun w ↦ (y ⊓ |w|) ⊔ -|w|
      have hψ_cont : Continuous ψ := (continuous_const.inf habs_cont).sup habs_cont.neg
      have hψ_maps : MapsTo ψ (((↑) : X → Completion X) '' W)
          (closure (((↑) : X → Completion X) '' W)) := by
        rintro _ ⟨a, haW, rfl⟩
        exact hstep1 a haW
      have hfin := hψ_maps.closure hψ_cont hx
      rw [closure_closure] at hfin
      exact hy_eq ▸ hfin
    · exact (closure_minimal (Set.image_subset_iff.mpr hWV) hC_closed).trans hCU

end LatticeStructure

section ScalarAndSeminorms

variable {X : Type*} [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X] [Module ℝ X]
  [PosSMulMono ℝ X] [UniformSpace X] [IsUniformAddGroup X] [UniformContinuousConstSMul ℝ X]
  [IsLocallySolid X]

/-- Nonnegative scalar multiplication is monotone on `UniformSpace.Completion X`. -/
instance instPosSMulMono : PosSMulMono ℝ (Completion X) where
  smul_le_smul_of_nonneg_left c hc x y hxy := by
    have hsm : ∀ u v : Completion X, c • (u ⊔ v) = (c • u) ⊔ (c • v) := fun u v ↦ by
      induction u, v using Completion.induction_on₂ with
      | hp =>
        exact isClosed_eq
          ((continuous_const_smul c).comp (continuous_sup_completion (X := X)))
          ((continuous_sup_completion (X := X)).comp
            (((continuous_const_smul c).comp continuous_fst).prodMk
              ((continuous_const_smul c).comp continuous_snd)))
      | ih a b =>
        simp only [← coe_sup, ← coe_smul, VectorLattice.smul_sup_of_nonneg hc]
    rw [le_iff_sup_eq] at hxy ⊢
    rw [← hsm x y, hxy]

end ScalarAndSeminorms

end UniformSpace.Completion

/-- The continuous extension `p.completion hq` of a continuous solid seminorm `p` remains solid on
`UniformSpace.Completion X`. -/
theorem Seminorm.IsSolid.completion {X : Type*} [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]
    [Module ℝ X] [UniformSpace X] [IsUniformAddGroup X] [UniformContinuousConstSMul ℝ X]
    [IsLocallySolid X] {p : Seminorm ℝ X} (hp : Seminorm.IsSolid p) (hq : Continuous p) :
    Seminorm.IsSolid (p.completion hq) := by
  have hpos_cont : Continuous (posPart : UniformSpace.Completion X → UniformSpace.Completion X) :=
    continuous_id.sup continuous_const
  have habs_cont : Continuous (abs : UniformSpace.Completion X → UniformSpace.Completion X) :=
    continuous_id.sup continuous_neg
  have hpos_inf : ∀ u v : UniformSpace.Completion X,
      p.completion hq (u⁺ ⊓ v⁺) ≤ p.completion hq v⁺ := fun u v ↦ by
    induction u, v using UniformSpace.Completion.induction_on₂ with
    | hp =>
      exact isClosed_le
        ((p.continuous_completion hq).comp
          ((hpos_cont.comp continuous_fst).inf (hpos_cont.comp continuous_snd)))
        ((p.continuous_completion hq).comp (hpos_cont.comp continuous_snd))
    | ih a b =>
      rw [← UniformSpace.Completion.coe_posPart a, ← UniformSpace.Completion.coe_posPart b,
        ← UniformSpace.Completion.coe_inf, Seminorm.completion_coe, Seminorm.completion_coe]
      exact hp.map_le_of_nonneg_le (le_inf (posPart_nonneg a) (posPart_nonneg b)) inf_le_right
  have habs_eq : ∀ z : UniformSpace.Completion X,
      p.completion hq |z| = p.completion hq z := fun z ↦ by
    induction z using UniformSpace.Completion.induction_on with
    | hp =>
      exact isClosed_eq ((p.continuous_completion hq).comp habs_cont)
        (p.continuous_completion hq)
    | ih a =>
      rw [← UniformSpace.Completion.coe_abs a, Seminorm.completion_coe, Seminorm.completion_coe]
      exact hp.map_abs a
  intro x y hxy
  rw [← habs_eq x, ← habs_eq y]
  have hx0 : |x|⁺ = |x| := posPart_eq_self.mpr (abs_nonneg x)
  have hy0 : |y|⁺ = |y| := posPart_eq_self.mpr (abs_nonneg y)
  have hinf : |x| = |x|⁺ ⊓ |y|⁺ := by rw [hx0, hy0, inf_eq_left.mpr hxy]
  calc p.completion hq |x| = p.completion hq (|x|⁺ ⊓ |y|⁺) := by conv_lhs => rw [hinf]
    _ ≤ p.completion hq |y|⁺ := hpos_inf |x| |y|
    _ = p.completion hq |y| := by rw [hy0]

namespace VectorLattice

section CanonicalCompletionAndUniqueness

/-- The separated uniform completion `(UniformSpace.Completion X, toComplL)` is a topological
completion of a Hausdorff locally solid vector lattice `X`. -/
theorem isCompletion_uniformCompletion (X : Type*) [AddCommGroup X] [Lattice X]
    [IsOrderedAddMonoid X] [Module ℝ X] [UniformSpace X] [IsUniformAddGroup X]
    [ContinuousSMul ℝ X] [IsLocallySolid X] [T2Space X] :
    let _ : UniformContinuousConstSMul ℝ X :=
      uniformContinuousConstSMul_of_continuousConstSMul ℝ X
    IsCompletion (UniformSpace.Completion.toComplL (S := ℝ) (α := X)).toLinearMap := by
  let _ : UniformContinuousConstSMul ℝ X :=
    uniformContinuousConstSMul_of_continuousConstSMul ℝ X
  have hpos_cont : Continuous (posPart : UniformSpace.Completion X → UniformSpace.Completion X) :=
    continuous_id.sup continuous_const
  refine isCompletion_of_dense_nonneg
    (UniformSpace.Completion.isUniformEmbedding_coe X).isEmbedding
    (fun a b ↦ by
      change ((a ⊔ b : X) : UniformSpace.Completion X) =
        (a : UniformSpace.Completion X) ⊔ (b : UniformSpace.Completion X)
      exact UniformSpace.Completion.coe_sup a b) ?_
  intro y hy
  rw [mem_closure_iff_nhds]
  intro U hU
  have hU' : (posPart : UniformSpace.Completion X → UniformSpace.Completion X) ⁻¹' U ∈ 𝓝 y :=
    hpos_cont.continuousAt.preimage_mem_nhds (by
      simpa [posPart_eq_self.mpr (mem_positiveCone.mp hy)] using hU)
  obtain ⟨a, ha⟩ := (UniformSpace.Completion.denseRange_coe (α := X)).mem_nhds hU'
  refine ⟨((a⁺ : X) : UniformSpace.Completion X), ?_, ⟨a⁺, posPart_nonneg a, rfl⟩⟩
  simpa [UniformSpace.Completion.coe_posPart] using ha

/-- Uniqueness of topological completions: any two completions `(Y₁, J₁)` and `(Y₂, J₂)` of a
locally solid topological vector lattice `X` are continuously linearly homeomorphic via a map
satisfying `Φ (J₁ x) = J₂ x`. -/
noncomputable def IsCompletion.continuousLinearEquiv {X Y₁ Y₂ : Type*}
    [AddCommGroup X] [Lattice X] [Module ℝ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [AddCommGroup Y₁] [Lattice Y₁] [Module ℝ Y₁] [UniformSpace Y₁]
    [AddCommGroup Y₂] [Lattice Y₂] [Module ℝ Y₂] [UniformSpace Y₂]
    {J₁ : X →ₗ[ℝ] Y₁} {J₂ : X →ₗ[ℝ] Y₂}
    (h₁ : IsCompletion J₁) (h₂ : IsCompletion J₂) : Y₁ ≃L[ℝ] Y₂ :=
  let _ : UniformSpace X := IsTopologicalAddGroup.rightUniformSpace X
  have _ : IsUniformAddGroup X := isUniformAddGroup_of_addCommGroup
  have _ : IsUniformAddGroup Y₁ := h₁.isUniformAddGroup
  have _ : IsUniformAddGroup Y₂ := h₂.isUniformAddGroup
  have _ : CompleteSpace Y₁ := h₁.completeSpace
  have _ : CompleteSpace Y₂ := h₂.completeSpace
  have _ : T2Space Y₁ := h₁.t2Space
  have _ : T2Space Y₂ := h₂.t2Space
  have _ : ContinuousSMul ℝ Y₁ := h₁.continuousSMul
  have _ : ContinuousSMul ℝ Y₂ := h₂.continuousSMul
  let pkg₁ : AbstractCompletion X :=
    { space := Y₁
      coe := J₁
      uniformStruct := inferInstance
      complete := h₁.completeSpace
      separation := inferInstance
      isUniformInducing := (AddMonoidHom.isUniformEmbedding_of_isEmbedding
        (f := J₁.toAddMonoidHom) h₁.isEmbedding).isUniformInducing
      dense := h₁.denseRange }
  let pkg₂ : AbstractCompletion X :=
    { space := Y₂
      coe := J₂
      uniformStruct := inferInstance
      complete := h₂.completeSpace
      separation := inferInstance
      isUniformInducing := (AddMonoidHom.isUniformEmbedding_of_isEmbedding
        (f := J₂.toAddMonoidHom) h₂.isEmbedding).isUniformInducing
      dense := h₂.denseRange }
  let e : Y₁ ≃ᵤ Y₂ := pkg₁.compareEquiv pkg₂
  have he_coe : ∀ x : X, e (J₁ x) = J₂ x := fun x ↦ pkg₁.compare_coe pkg₂ x
  have he_add : ∀ y₁ y₂ : Y₁, e (y₁ + y₂) = e y₁ + e y₂ := fun y₁ y₂ ↦ by
    have hcont1 : Continuous (fun p : Y₁ × Y₁ ↦ e (p.1 + p.2)) :=
      e.continuous.comp continuous_add
    have hcont2 : Continuous (fun p : Y₁ × Y₁ ↦ e p.1 + e p.2) :=
      (e.continuous.comp continuous_fst).add (e.continuous.comp continuous_snd)
    have hdense : DenseRange (fun p : X × X ↦ (J₁ p.1, J₁ p.2)) :=
      h₁.denseRange.prodMap h₁.denseRange
    exact congrFun (hdense.equalizer hcont1 hcont2 (funext fun p ↦ by
      change e (J₁ p.1 + J₁ p.2) = e (J₁ p.1) + e (J₁ p.2)
      rw [← map_add J₁, he_coe, he_coe, he_coe, map_add])) (y₁, y₂)
  have he_smul : ∀ (c : ℝ) (y : Y₁), e (c • y) = c • e y := fun c y ↦ by
    have hcont1 : Continuous (fun y : Y₁ ↦ e (c • y)) :=
      e.continuous.comp (continuous_const_smul c)
    have hcont2 : Continuous (fun y : Y₁ ↦ c • e y) :=
      (continuous_const_smul c).comp e.continuous
    exact congrFun (h₁.denseRange.equalizer hcont1 hcont2 (funext fun x ↦ by
      change e (c • J₁ x) = c • e (J₁ x)
      rw [← map_smul J₁, he_coe, he_coe, map_smul])) y
  { toFun := e
    invFun := e.symm
    left_inv := e.left_inv
    right_inv := e.right_inv
    map_add' := he_add
    map_smul' := he_smul
    continuous_toFun := e.continuous
    continuous_invFun := e.symm.continuous }

@[simp, grind =]
theorem IsCompletion.continuousLinearEquiv_apply_coe {X Y₁ Y₂ : Type*}
    [AddCommGroup X] [Lattice X] [Module ℝ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [AddCommGroup Y₁] [Lattice Y₁] [Module ℝ Y₁] [UniformSpace Y₁]
    [AddCommGroup Y₂] [Lattice Y₂] [Module ℝ Y₂] [UniformSpace Y₂]
    {J₁ : X →ₗ[ℝ] Y₁} {J₂ : X →ₗ[ℝ] Y₂}
    (h₁ : IsCompletion J₁) (h₂ : IsCompletion J₂) (x : X) :
    h₁.continuousLinearEquiv h₂ (J₁ x) = J₂ x := by
  let _ : UniformSpace X := IsTopologicalAddGroup.rightUniformSpace X
  have _ : IsUniformAddGroup X := isUniformAddGroup_of_addCommGroup
  have _ : IsUniformAddGroup Y₁ := h₁.isUniformAddGroup
  have _ : IsUniformAddGroup Y₂ := h₂.isUniformAddGroup
  have _ : T2Space Y₁ := h₁.t2Space
  have _ : T2Space Y₂ := h₂.t2Space
  let pkg₁ : AbstractCompletion X :=
    { space := Y₁
      coe := J₁
      uniformStruct := inferInstance
      complete := h₁.completeSpace
      separation := inferInstance
      isUniformInducing := (AddMonoidHom.isUniformEmbedding_of_isEmbedding
        (f := J₁.toAddMonoidHom) h₁.isEmbedding).isUniformInducing
      dense := h₁.denseRange }
  let pkg₂ : AbstractCompletion X :=
    { space := Y₂
      coe := J₂
      uniformStruct := inferInstance
      complete := h₂.completeSpace
      separation := inferInstance
      isUniformInducing := (AddMonoidHom.isUniformEmbedding_of_isEmbedding
        (f := J₂.toAddMonoidHom) h₂.isEmbedding).isUniformInducing
      dense := h₂.denseRange }
  exact pkg₁.compare_coe pkg₂ x

/-- The canonical completion equivalence `IsCompletion.continuousLinearEquiv h₁ h₂` is also a
vector lattice isomorphism (`OrderIso`). -/
@[expose] noncomputable def IsCompletion.orderIso {X Y₁ Y₂ : Type*}
    [AddCommGroup X] [Lattice X] [Module ℝ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [AddCommGroup Y₁] [Lattice Y₁] [IsOrderedAddMonoid Y₁] [Module ℝ Y₁] [UniformSpace Y₁]
    [AddCommGroup Y₂] [Lattice Y₂] [IsOrderedAddMonoid Y₂] [Module ℝ Y₂] [UniformSpace Y₂]
    {J₁ : X →ₗ[ℝ] Y₁} {J₂ : X →ₗ[ℝ] Y₂}
    (h₁ : IsCompletion J₁) (h₂ : IsCompletion J₂) : Y₁ ≃o Y₂ :=
  let Φ := h₁.continuousLinearEquiv h₂
  have himg : Φ '' positiveCone Y₁ = positiveCone Y₂ := by
    have heq1 : Φ '' closure (J₁ '' positiveCone X) = closure (Φ '' (J₁ '' positiveCone X)) :=
      Φ.toHomeomorph.image_closure _
    have heq2 : Φ '' (J₁ '' positiveCone X) = J₂ '' positiveCone X := by
      ext y
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨x, hx, (h₁.continuousLinearEquiv_apply_coe h₂ x).symm⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨J₁ x, ⟨x, hx, rfl⟩, h₁.continuousLinearEquiv_apply_coe h₂ x⟩
    rw [← h₁.closure_image_positiveCone, heq1, heq2, h₂.closure_image_positiveCone]
  { toEquiv := Φ.toEquiv
    map_rel_iff' := fun {a b} ↦ by
      change Φ a ≤ Φ b ↔ a ≤ b
      rw [← sub_nonneg (a := Φ b) (b := Φ a), ← sub_nonneg (a := b) (b := a)]
      change Φ b - Φ a ∈ positiveCone Y₂ ↔ b - a ∈ positiveCone Y₁
      rw [← map_sub Φ b a, ← himg]
      exact ⟨fun ⟨u, hu, heq⟩ ↦ Φ.injective heq ▸ hu, fun hba ↦ ⟨b - a, hba, rfl⟩⟩ }

@[simp, grind =]
theorem IsCompletion.orderIso_apply {X Y₁ Y₂ : Type*}
    [AddCommGroup X] [Lattice X] [Module ℝ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [AddCommGroup Y₁] [Lattice Y₁] [IsOrderedAddMonoid Y₁] [Module ℝ Y₁] [UniformSpace Y₁]
    [AddCommGroup Y₂] [Lattice Y₂] [IsOrderedAddMonoid Y₂] [Module ℝ Y₂] [UniformSpace Y₂]
    {J₁ : X →ₗ[ℝ] Y₁} {J₂ : X →ₗ[ℝ] Y₂}
    (h₁ : IsCompletion J₁) (h₂ : IsCompletion J₂) (y : Y₁) :
    h₁.orderIso h₂ y = h₁.continuousLinearEquiv h₂ y := rfl

end CanonicalCompletionAndUniqueness

/-! ### Aliprantis's Lebesgue Permanence Theorem -/

section AliprantisLebesgue

private lemma abs_finset_sup'_sub_sup'_le_sum {ι Y : Type*} [AddCommGroup Y] [Lattice Y]
    [IsOrderedAddMonoid Y] (s : Finset ι) (hs : s.Nonempty) (f g : ι → Y) :
    |s.sup' hs f - s.sup' hs g| ≤ ∑ i ∈ s, |f i - g i| := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs_ne
    · simp
    · rw [Finset.sup'_insert hs_ne, Finset.sup'_insert hs_ne, Finset.sum_insert ha]
      calc |f a ⊔ s.sup' hs_ne f - (g a ⊔ s.sup' hs_ne g)|
          = |((f a ⊔ s.sup' hs_ne f) - (g a ⊔ s.sup' hs_ne f)) +
              ((g a ⊔ s.sup' hs_ne f) - (g a ⊔ s.sup' hs_ne g))| := by congr 1; abel
        _ ≤ |(f a ⊔ s.sup' hs_ne f) - (g a ⊔ s.sup' hs_ne f)| +
              |(g a ⊔ s.sup' hs_ne f) - (g a ⊔ s.sup' hs_ne g)| := abs_add_le _ _
        _ ≤ |f a - g a| + |s.sup' hs_ne f - s.sup' hs_ne g| := by
            refine add_le_add (abs_sup_sub_sup_le_abs _ _ _) ?_
            simpa only [sup_comm] using
              abs_sup_sub_sup_le_abs (s.sup' hs_ne f) (s.sup' hs_ne g) (g a)
        _ ≤ |f a - g a| + ∑ i ∈ s, |f i - g i| := add_le_add le_rfl (ih hs_ne)

private lemma map_finset_sup' {ι X Y : Type*} [AddCommGroup X] [Lattice X]
    [Module ℝ X] [AddCommGroup Y] [Lattice Y] [Module ℝ Y]
    {J : X →ₗ[ℝ] Y} (hJ : VectorLattice.IsLatticeHom J) (T : Finset ι) (hT : T.Nonempty)
    (f : ι → X) :
    J (T.sup' hT f) = T.sup' hT (fun i ↦ J (f i)) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hT).elim
  | insert a T ha ih =>
    rcases T.eq_empty_or_nonempty with rfl | hTne
    · simp
    · rw [Finset.sup'_insert hTne, Finset.sup'_insert hTne, hJ.map_sup, ih hTne]

private lemma isPreLebesgue_completion {X : Type u} {Y : Type v}
    [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [IsLocallySolid X]
    [T2Space X]
    [AddCommGroup Y] [Lattice Y] [IsOrderedAddMonoid Y] [Module ℝ Y] [UniformSpace Y]
    {J : X →ₗ[ℝ] Y} (hcompl : IsCompletion J) (hL : IsLebesgue X) : IsPreLebesgue Y := by
  have : IsUniformAddGroup Y := hcompl.isUniformAddGroup
  have : IsLocallySolid Y := hcompl.isLocallySolid
  have hpreX : IsPreLebesgue X := hL.isPreLebesgue
  intro xHat uHat hx0 hxmono hxu U hU
  obtain ⟨V, hV0, hVnhds, _, hVsolid, hVsub, hVadd⟩ := exists_closed_solid_nhds_seq hU
  have h0V : ∀ k, (0 : Y) ∈ V k := fun k ↦ mem_of_mem_nhds (hVnhds k)
  have hu0 : 0 ≤ uHat := (hx0 0).trans (hxu 0)
  obtain ⟨v, hv0, hvV⟩ := hcompl.exists_nonneg_sub_mem_nhds hu0 (hVnhds 3)
  have hy_choose : ∀ k : ℕ, ∃ y : X, 0 ≤ y ∧ J y - xHat k ∈ V (k + 4) :=
    fun k ↦ hcompl.exists_nonneg_sub_mem_nhds (hx0 k) (hVnhds (k + 4))
  choose y hy0 hyV using hy_choose
  let z : ℕ → X := fun n ↦ ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one y) ⊓ v
  have hz0 : ∀ n, 0 ≤ z n := fun n ↦
    le_inf ((hy0 0).trans (Finset.le_sup' y (Finset.mem_range.mpr (Nat.succ_pos n)))) hv0
  have hzmono : Monotone z := fun m n hmn ↦
    inf_le_inf_right v <| Finset.sup'_le _ _ fun k hk ↦
      Finset.le_sup' y (Finset.mem_range.mpr (by rw [Finset.mem_range] at hk; omega))
  have hzv : ∀ n, z n ≤ v := fun n ↦ inf_le_right
  have hpreX_cauchy := hpreX hz0 hzmono hzv
  have hV2_pre : J ⁻¹' V 2 ∈ 𝓝 (0 : X) :=
    hcompl.isEmbedding.continuous.continuousAt.preimage_mem_nhds (by
      simpa only [map_zero] using hVnhds 2)
  obtain ⟨N, hN⟩ := hpreX_cauchy hV2_pre
  have happrox : ∀ n, J (z n) - xHat n ∈ V 2 := fun n ↦ by
    have hJz : J (z n) =
        ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (J ∘ y)) ⊓ J v := by
      rw [show z n = ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one y) ⊓ v from rfl,
        hcompl.isLatticeHom.map_inf, map_finset_sup' hcompl.isLatticeHom]
      rfl
    have hxHat_eq : xHat n =
        ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one xHat) ⊓ uHat := by
      have hsup : (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one xHat = xHat n := by
        apply le_antisymm
        · exact Finset.sup'_le _ _ fun k hk ↦ hxmono (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
        · exact Finset.le_sup' xHat (Finset.mem_range.mpr (Nat.lt_succ_self n))
      rw [hsup, inf_eq_left.mpr (hxu n)]
    have hsum_mem : ∑ k ∈ Finset.range (n + 1), |J (y k) - xHat k| ∈ V 3 := by
      refine sum_mem_of_nhds_seq h0V hVadd 3 (n + 1) fun k _ ↦ ?_
      rw [show 3 + k + 1 = k + 4 by omega]
      exact hVsolid (k + 4) (hyV k) (by rw [abs_abs])
    have hv_abs : |J v - uHat| ∈ V 3 := hVsolid 3 hvV (by rw [abs_abs])
    have htot : (∑ k ∈ Finset.range (n + 1), |J (y k) - xHat k|) + |J v - uHat| ∈ V 2 :=
      hVadd 2 _ hsum_mem _ hv_abs
    refine hVsolid 2 htot ?_
    have hle_diff : |J (z n) - xHat n| ≤
        (∑ k ∈ Finset.range (n + 1), |J (y k) - xHat k|) + |J v - uHat| := by
      rw [hJz, hxHat_eq]
      calc |((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (J ∘ y) ⊓ J v) -
              ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one xHat ⊓ uHat)|
          = |(((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (J ∘ y) ⊓ J v) -
                ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one xHat ⊓ J v)) +
              (((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one xHat ⊓ J v) -
                ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one xHat ⊓ uHat))| := by
            congr 1; abel
        _ ≤ |((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (J ∘ y) ⊓ J v) -
                ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one xHat ⊓ J v)| +
              |((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one xHat ⊓ J v) -
                ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one xHat ⊓ uHat)| :=
            abs_add_le _ _
        _ ≤ |(Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (J ∘ y) -
                (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one xHat| +
              |J v - uHat| := by
            refine add_le_add (abs_inf_sub_inf_le_abs _ _ _) ?_
            simpa only [inf_comm] using abs_inf_sub_inf_le_abs (J v) uHat
              ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one xHat)
        _ ≤ (∑ k ∈ Finset.range (n + 1), |J (y k) - xHat k|) + |J v - uHat| :=
            add_le_add (abs_finset_sup'_sub_sup'_le_sum _ _ _ _) le_rfl
    exact hle_diff.trans (le_abs_self _)
  refine ⟨N, fun m n hm hn ↦ ?_⟩
  have h1 : xHat m - J (z m) ∈ V 2 := hVsolid 2 (happrox m) (by rw [abs_sub_comm])
  have h2 : J (z m) - J (z n) ∈ V 2 := by simpa [map_sub] using hN hm hn
  have h3 : J (z n) - xHat n ∈ V 2 := happrox n
  have heq : xHat m - xHat n =
      (xHat m - J (z m)) + ((J (z m) - J (z n)) + (J (z n) - xHat n)) := by abel
  rw [heq]
  exact hV0 (hVadd 0 _ (hVsub 1 h1) _ (hVadd 1 _ h2 _ h3))

/-- **Aliprantis's Lebesgue permanence theorem**: if `X` is a Hausdorff locally solid real
topological vector lattice with the Lebesgue property, then any topological completion `(Y, J)` of
`X` also has the Lebesgue property. -/
theorem IsCompletion.isLebesgue {X : Type u} {Y : Type v}
    [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [IsLocallySolid X]
    [T2Space X]
    [AddCommGroup Y] [Lattice Y] [IsOrderedAddMonoid Y] [Module ℝ Y] [UniformSpace Y]
    {J : X →ₗ[ℝ] Y} (hcompl : IsCompletion J) (hL : IsLebesgue X) : IsLebesgue Y := by
  have : CompleteSpace Y := hcompl.completeSpace
  have : T2Space Y := hcompl.t2Space
  have : IsUniformAddGroup Y := hcompl.isUniformAddGroup
  have : IsLocallySolid Y := hcompl.isLocallySolid
  let _ : OrderClosedTopology Y := IsLocallySolid.orderClosedTopology
  have hpreY : IsPreLebesgue Y := isPreLebesgue_completion hcompl hL
  rw [isLebesgue_iff_set]
  intro S ⟨s₀, hs₀⟩ hS0 hSdir hSglb U hU
  by_contra hnot
  push Not at hnot
  obtain ⟨U', hU'_nhds, hU'_solid, hU'U⟩ := IsLocallySolid.exists_isSolid_nhds_zero hU
  have hS_not_mem : ∀ s ∈ S, s ∉ U' := fun s hs hsin ↦ by
    obtain ⟨t, htS, hts, htU⟩ := hnot s hs
    exact htU (hU'U (hU'_solid hsin (by
      rw [abs_of_nonneg (hS0 t htS), abs_of_nonneg (hS0 s hs)]
      exact hts)))
  let T : Set Y := {z : Y | ∃ s ∈ S, s ≤ s₀ ∧ z = s₀ - s}
  have hT0 : ∀ t ∈ T, 0 ≤ t := by
    rintro _ ⟨s, _, hss₀, rfl⟩
    exact sub_nonneg.mpr hss₀
  have hTs₀ : ∀ t ∈ T, t ≤ s₀ := by
    rintro _ ⟨s, hs, _, rfl⟩
    exact sub_le_self s₀ (hS0 s hs)
  have hTdir : DirectedOn (· ≤ ·) T := by
    rintro _ ⟨s₁, hs₁, h₁, rfl⟩ _ ⟨s₂, hs₂, h₂, rfl⟩
    obtain ⟨s₃, hs₃, hs₃₁, hs₃₂⟩ := hSdir _ hs₁ _ hs₂
    exact ⟨s₀ - s₃, ⟨s₃, hs₃, hs₃₁.trans h₁, rfl⟩,
      sub_le_sub_left hs₃₁ s₀, sub_le_sub_left hs₃₂ s₀⟩
  have _ : Nonempty (↥T) := ⟨⟨0, s₀, hs₀, le_rfl, (sub_self s₀).symm⟩⟩
  have _ : IsDirectedOrder (↥T) := ⟨fun a b ↦ by
    obtain ⟨c, hc, hac, hbc⟩ := hTdir a.1 a.2 b.1 b.2
    exact ⟨⟨c, hc⟩, hac, hbc⟩⟩
  have hTcauchy : IsTopCauchyNet (Subtype.val : ↥T → Y) := by
    by_contra hnc
    rw [isTopCauchyNet_iff] at hnc
    push Not at hnc
    obtain ⟨V₀, hV₀, hstep⟩ := hnc
    obtain ⟨W₀, hW₀, hW₀sum⟩ := exists_nhds_zero_half hV₀
    obtain ⟨W₁, hW₁_nhds, hW₁_solid, hW₁sub⟩ := IsLocallySolid.exists_isSolid_nhds_zero hW₀
    have hsucc : ∀ a : ↥T, ∃ b : ↥T, a ≤ b ∧ b.1 - a.1 ∉ W₁ := fun a ↦ by
      obtain ⟨b₁, b₂, ha₁, ha₂, hnotV⟩ := hstep a
      by_contra hno
      push Not at hno
      have hb₁ : b₁.1 - a.1 ∈ W₁ := hno b₁ ha₁
      have hb₂ : a.1 - b₂.1 ∈ W₁ := hW₁_solid (hno b₂ ha₂) (by rw [abs_sub_comm])
      have heq : b₁.1 - b₂.1 = (b₁.1 - a.1) + (a.1 - b₂.1) := by abel
      exact hnotV (heq ▸ hW₀sum _ (hW₁sub hb₁) _ (hW₁sub hb₂))
    choose next hnext_le hnext_diff using hsucc
    let seq : ℕ → ↥T := Nat.rec ⟨0, s₀, hs₀, le_rfl, (sub_self s₀).symm⟩ (fun _ cur ↦ next cur)
    have hseq_mono : Monotone (fun n ↦ (seq n).1) :=
      monotone_nat_of_le_succ fun n ↦ hnext_le (seq n)
    have hseq_cauchy := hpreY (fun n ↦ hT0 (seq n).1 (seq n).2) hseq_mono
      (fun n ↦ hTs₀ (seq n).1 (seq n).2)
    obtain ⟨N, hN⟩ := hseq_cauchy hW₁_nhds
    exact hnext_diff (seq N) (hN (Nat.le_succ N) le_rfl)
  rw [isTopCauchyNet_iff_cauchy] at hTcauchy
  obtain ⟨z, hz⟩ := CompleteSpace.complete hTcauchy
  have hz_ge : ∀ t ∈ T, t ≤ z := fun t ht ↦
    ge_of_tendsto hz (Filter.eventually_atTop.mpr ⟨⟨t, ht⟩, fun _ h ↦ h⟩)
  have hz_le : z ≤ s₀ :=
    le_of_tendsto hz (Filter.Eventually.of_forall fun a ↦ hTs₀ a.1 a.2)
  have hs₀_le_z : s₀ ≤ z := by
    have hlow : s₀ - z ≤ 0 := hSglb.2 fun s hs ↦ by
      obtain ⟨s', hs', hs's, hs's₀⟩ := hSdir s hs s₀ hs₀
      have hmem : s₀ - s' ∈ T := ⟨s', hs', hs's₀, rfl⟩
      have hle : s₀ - s' ≤ z := hz_ge (s₀ - s') hmem
      have hs₀z : s₀ - z ≤ s' := sub_le_comm.mp hle
      exact hs₀z.trans hs's
    exact sub_nonpos.mp hlow
  have hzeq : z = s₀ := le_antisymm hz_le hs₀_le_z
  rw [hzeq] at hz
  have hmemU' : {w : Y | s₀ - w ∈ U'} ∈ 𝓝 s₀ :=
    (continuous_const.sub continuous_id).continuousAt.preimage_mem_nhds (by
      simpa [sub_self] using hU'_nhds)
  obtain ⟨t₀, ht₀⟩ := Filter.eventually_atTop.mp (Tendsto.eventually_mem hz hmemU')
  obtain ⟨s, hs, _, hs_eq⟩ := t₀.2
  have hs_in : s ∈ U' := by
    have h1 := ht₀ t₀ le_rfl
    change s₀ - t₀.1 ∈ U' at h1
    rw [hs_eq, sub_sub_cancel] at h1
    exact h1
  exact hS_not_mem s hs hs_in

end AliprantisLebesgue

/-! ### Kawai–Aliprantis Regularity Criterion -/

section KawaiRegularity

private lemma map_finset_inf' {X Y : Type*} [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]
    [Module ℝ X] [AddCommGroup Y] [Lattice Y] [IsOrderedAddMonoid Y] [Module ℝ Y]
    {J : X →ₗ[ℝ] Y} (hJ : VectorLattice.IsLatticeHom J) (T : Finset X) (hT : T.Nonempty) :
    J (T.inf' hT id) = T.inf' hT (fun t ↦ J t) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hT).elim
  | insert a T ha ih =>
    rcases T.eq_empty_or_nonempty with rfl | hTne
    · simp
    · rw [Finset.inf'_insert hTne, Finset.inf'_insert hTne, hJ.map_inf, ih hTne]
      rfl

/-- **Kawai–Aliprantis regularity criterion** (sublattice form): for a topological completion
`(Y, J)` of a Hausdorff locally solid vector lattice `X`, `J(X)` is a regular sublattice of `Y`
if and only if every topologically Cauchy net in `X_+` that order converges to `0` converges to `0`
topologically. -/
theorem IsCompletion.isRegularSublattice_range_iff {X : Type u} {Y : Type v}
    [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X] [Module ℝ X] [TopologicalSpace X]
    [AddCommGroup Y] [Lattice Y] [IsOrderedAddMonoid Y] [Module ℝ Y] [UniformSpace Y]
    {J : X →ₗ[ℝ] Y} (hcompl : IsCompletion J) :
    IsRegularVectorSublattice (LinearMap.range J) ↔
      ∀ ⦃Γ : Type u⦄ [Preorder Γ] [Nonempty Γ] [IsDirectedOrder Γ] ⦃x : Γ → X⦄,
        (∀ α, 0 ≤ x α) → IsTopCauchyNet x → OrderTendsto x 0 → Tendsto x atTop (𝓝 0) := by
  have : CompleteSpace Y := hcompl.completeSpace
  have : T2Space Y := hcompl.t2Space
  have : IsUniformAddGroup Y := hcompl.isUniformAddGroup
  have : IsLocallySolid Y := hcompl.isLocallySolid
  let _ : TopologicalLattice Y := IsLocallySolid.toTopologicalLattice
  let _ : OrderClosedTopology Y := IsLocallySolid.orderClosedTopology
  constructor
  · intro hreg Γ _ _ _ x hx0 hcauchy hord
    have hJreg : IsRegularHom J :=
      (isRegularHom_iff_isRegularVectorSublattice_range
        hcompl.isLatticeHom hcompl.injective).mpr hreg
    have hJcauchy : IsTopCauchyNet (fun α ↦ J (x α)) := fun U hU ↦ by
      have hU' : J ⁻¹' U ∈ 𝓝 (0 : X) :=
        hcompl.isEmbedding.continuous.continuousAt.preimage_mem_nhds (by
          simpa only [map_zero] using hU)
      obtain ⟨α₀, hα₀⟩ := hcauchy hU'
      exact ⟨α₀, fun α β hα hβ ↦ by simpa [map_sub] using hα₀ hα hβ⟩
    obtain ⟨y, hy⟩ := CompleteSpace.complete (isTopCauchyNet_iff_cauchy.mp hJcauchy)
    obtain ⟨S, hSne, _, hSglb, hSbound⟩ := hord
    have hy_le : ∀ s ∈ S, y ≤ J s := fun s hs ↦ by
      obtain ⟨α₀, hα₀⟩ := hSbound s hs
      refine le_of_tendsto hy (Filter.eventually_atTop.mpr ⟨α₀, fun α hα ↦ ?_⟩)
      have hxs : x α ≤ s := (le_abs_self (x α)).trans (by simpa using hα₀ α hα)
      exact hcompl.isLatticeHom.monotone hxs
    have hS0 : ∀ s ∈ S, 0 ≤ s := fun s hs ↦ hSglb.1 hs
    have hJglb : IsGLB (J '' S) 0 :=
      ((isRegularHom_iff_isGLB_zero hcompl.isLatticeHom).mp hJreg) hSne hS0 hSglb
    have hy0_le : y ≤ 0 := hJglb.2 (by rintro _ ⟨s, hs, rfl⟩; exact hy_le s hs)
    have hy0_ge : 0 ≤ y := ge_of_tendsto hy (Filter.Eventually.of_forall fun α ↦
      hcompl.isLatticeHom.nonneg_of_nonneg (hx0 α))
    have hyeq : y = 0 := le_antisymm hy0_le hy0_ge
    rw [hyeq] at hy
    have hJ0 : Tendsto (J ∘ x) atTop (𝓝 (J 0)) := by
      rw [map_zero]
      exact hy
    exact hcompl.isEmbedding.tendsto_nhds_iff.mpr hJ0
  · intro hcauchy_conv
    have hJreg : IsRegularHom J := (isRegularHom_iff_isGLB_zero hcompl.isLatticeHom).mpr fun
        S₀ ⟨s₀, hs₀⟩ hS₀_nonneg hS₀_glb ↦ by
      refine ⟨Set.forall_mem_image.mpr fun s hs ↦
        hcompl.isLatticeHom.nonneg_of_nonneg (hS₀_nonneg s hs), fun w hw ↦ ?_⟩
      classical
      let y : Y := w⁺
      have hy0 : 0 ≤ y := posPart_nonneg w
      have hy_le_S₀ : ∀ s ∈ S₀, y ≤ J s := fun s hs ↦
        sup_le (hw (mem_image_of_mem J hs))
          (hcompl.isLatticeHom.nonneg_of_nonneg (hS₀_nonneg s hs))
      let S : Set X :=
        {t : X | ∃ (T : Finset X) (hT : T.Nonempty), (T : Set X) ⊆ S₀ ∧ t = T.inf' hT id}
      have hs₀_S : s₀ ∈ S :=
        ⟨{s₀}, Finset.singleton_nonempty s₀, by simp [hs₀], by simp⟩
      have hS_nonneg : ∀ s ∈ S, 0 ≤ s := by
        rintro _ ⟨T, hT, hTS₀, rfl⟩
        exact Finset.le_inf' hT _ fun t ht ↦ hS₀_nonneg t (hTS₀ ht)
      have hS_dir : DirectedOn (· ≥ ·) S := by
        rintro _ ⟨T₁, hT₁, hT₁S₀, rfl⟩ _ ⟨T₂, hT₂, hT₂S₀, rfl⟩
        refine ⟨(T₁ ∪ T₂).inf' (hT₁.inl) id,
          ⟨T₁ ∪ T₂, hT₁.inl, Finset.coe_union T₁ T₂ ▸ Set.union_subset hT₁S₀ hT₂S₀, rfl⟩,
          ?_, ?_⟩
        · exact Finset.le_inf' hT₁ _ fun t ht ↦ Finset.inf'_le id (Finset.subset_union_left ht)
        · exact Finset.le_inf' hT₂ _ fun t ht ↦ Finset.inf'_le id (Finset.subset_union_right ht)
      have hS_glb : IsGLB S 0 := by
        refine ⟨fun s hs ↦ hS_nonneg s hs, fun u hu ↦ hS₀_glb.2 fun s hs ↦ ?_⟩
        exact hu ⟨{s}, Finset.singleton_nonempty s, by simp [hs], by simp⟩
      have hy_le_S : ∀ s ∈ S, y ≤ J s := by
        rintro _ ⟨T, hT, hTS₀, rfl⟩
        rw [map_finset_inf' hcompl.isLatticeHom T hT]
        exact Finset.le_inf' hT _ fun t ht ↦ hy_le_S₀ t (hTS₀ ht)
      let Fy : Filter X := Filter.comap J (𝓝 y)
      have hFy_ex : ∀ A : Set X, A ∈ Fy → ∃ a : X, 0 ≤ a ∧ a ∈ A := fun A hA ↦ by
        rw [Filter.mem_comap] at hA
        obtain ⟨U, hU, hUA⟩ := hA
        obtain ⟨_, hmemU, a, ha0, rfl⟩ :=
          mem_closure_iff_nhds.mp (hcompl.mem_closure_image_nonneg hy0) U hU
        exact ⟨a, ha0, hUA hmemU⟩
      let aOf : ↥(Fy.sets) → X := fun A ↦ (hFy_ex A.1 A.2).choose
      have haOf_nonneg : ∀ A : ↥(Fy.sets), 0 ≤ aOf A := fun A ↦ (hFy_ex A.1 A.2).choose_spec.1
      have haOf_mem : ∀ A : ↥(Fy.sets), aOf A ∈ A.1 := fun A ↦ (hFy_ex A.1 A.2).choose_spec.2
      let Γ : Type u := (↥(Fy.sets))ᵒᵈ × (↥S)ᵒᵈ
      have hΓ_ne : Nonempty Γ :=
        ⟨(OrderDual.toDual ⟨univ, Filter.univ_mem⟩, OrderDual.toDual ⟨s₀, hs₀_S⟩)⟩
      have hΓ_dir : IsDirectedOrder Γ := ⟨fun α₁ α₂ ↦ by
        let A₁ := OrderDual.ofDual α₁.1
        let A₂ := OrderDual.ofDual α₂.1
        let s₁ := OrderDual.ofDual α₁.2
        let s₂ := OrderDual.ofDual α₂.2
        obtain ⟨s₃, hs₃, hs₃₁, hs₃₂⟩ := hS_dir s₁.1 s₁.2 s₂.1 s₂.2
        refine ⟨(OrderDual.toDual ⟨A₁.1 ∩ A₂.1, Filter.inter_mem A₁.2 A₂.2⟩,
          OrderDual.toDual ⟨s₃, hs₃⟩), ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
        · exact show (A₁.1 ∩ A₂.1 : Set X) ⊆ A₁.1 from Set.inter_subset_left
        · exact hs₃₁
        · exact show (A₁.1 ∩ A₂.1 : Set X) ⊆ A₂.1 from Set.inter_subset_right
        · exact hs₃₂⟩
      let x : Γ → X := fun α ↦ aOf (OrderDual.ofDual α.1) ⊓ (OrderDual.ofDual α.2).1
      have hx0 : ∀ α : Γ, 0 ≤ x α := fun α ↦
        le_inf (haOf_nonneg _) (hS_nonneg _ (OrderDual.ofDual α.2).2)
      have hx_ord : OrderTendsto x 0 := by
        refine ⟨S, ⟨s₀, hs₀_S⟩, hS_dir, hS_glb, fun s hs ↦ ?_⟩
        refine ⟨(OrderDual.toDual ⟨univ, Filter.univ_mem⟩, OrderDual.toDual ⟨s, hs⟩),
          fun α hα ↦ ?_⟩
        rw [sub_zero, abs_of_nonneg (hx0 α)]
        exact inf_le_right.trans hα.2
      have hJx_tendsto : Tendsto (fun α : Γ ↦ J (x α)) atTop (𝓝 y) := by
        rw [Filter.tendsto_def]
        intro U hU
        have hmem0 : (· + y) ⁻¹' U ∈ 𝓝 (0 : Y) :=
          (continuous_id.add continuous_const).continuousAt.preimage_mem_nhds (by
            simpa [zero_add] using hU)
        obtain ⟨V, hV, hVs, hVp⟩ := IsLocallySolid.exists_isSolid_nhds_zero hmem0
        have hnhds_y : {w : Y | w - y ∈ V} ∈ 𝓝 y :=
          (continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds (by
            simpa [y, sub_self] using hV)
        have hpre_mem : J ⁻¹' {w : Y | w - y ∈ V} ∈ Fy :=
          Filter.mem_comap.mpr ⟨{w : Y | w - y ∈ V}, hnhds_y, Subset.rfl⟩
        rw [Filter.mem_atTop_sets]
        refine ⟨(OrderDual.toDual ⟨_, hpre_mem⟩, OrderDual.toDual ⟨s₀, hs₀_S⟩),
          fun α hα ↦ ?_⟩
        let A := OrderDual.ofDual α.1
        let s := OrderDual.ofDual α.2
        have ha_in : J (aOf A) - y ∈ V := hα.1 (haOf_mem A)
        have hJs : y ⊓ J s.1 = y := inf_eq_left.mpr (hy_le_S s.1 s.2)
        have hdiff_le : |J (x α) - y| ≤ |J (aOf A) - y| := by
          change |J (aOf A ⊓ s.1) - y| ≤ |J (aOf A) - y|
          rw [hcompl.isLatticeHom.map_inf]
          nth_rw 1 [← hJs]
          exact abs_inf_sub_inf_le_abs (J (aOf A)) y (J s.1)
        have hVdiff : J (x α) - y ∈ V := hVs ha_in hdiff_le
        simpa using hVp hVdiff
      have hJcauchy : IsTopCauchyNet (fun α : Γ ↦ J (x α)) :=
        isTopCauchyNet_of_tendsto hJx_tendsto
      have hxcauchy : IsTopCauchyNet x := fun U hU ↦ by
        have hnhds0 : 𝓝 (0 : X) = Filter.comap J (𝓝 (0 : Y)) := by
          simpa only [map_zero] using hcompl.isEmbedding.nhds_eq_comap 0
        rw [hnhds0, Filter.mem_comap] at hU
        obtain ⟨W, hW, hWU⟩ := hU
        obtain ⟨α₀, hα₀⟩ := hJcauchy hW
        exact ⟨α₀, fun α β hα hβ ↦ hWU (by simpa [map_sub] using hα₀ hα hβ)⟩
      have hx_tendsto : Tendsto x atTop (𝓝 0) := hcauchy_conv hx0 hxcauchy hx_ord
      have hJx_zero : Tendsto (fun α : Γ ↦ J (x α)) atTop (𝓝 0) := by
        have hcomp := (hcompl.isEmbedding.continuous.tendsto 0).comp hx_tendsto
        simpa only [Function.comp_def, map_zero] using hcomp
      have hy_zero : y = 0 := tendsto_nhds_unique hJx_tendsto hJx_zero
      exact (le_posPart w).trans_eq hy_zero
    exact (isRegularHom_iff_isRegularVectorSublattice_range
      hcompl.isLatticeHom hcompl.injective).mp hJreg

/-- **Kawai–Aliprantis regularity criterion** (homomorphism form). -/
theorem IsCompletion.isRegularHom_iff {X : Type u} {Y : Type v}
    [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X] [Module ℝ X] [TopologicalSpace X]
    [AddCommGroup Y] [Lattice Y] [IsOrderedAddMonoid Y] [Module ℝ Y] [UniformSpace Y]
    {J : X →ₗ[ℝ] Y} (hcompl : IsCompletion J) :
    IsRegularHom J ↔
      ∀ ⦃Γ : Type u⦄ [Preorder Γ] [Nonempty Γ] [IsDirectedOrder Γ] ⦃x : Γ → X⦄,
        (∀ α, 0 ≤ x α) → IsTopCauchyNet x → OrderTendsto x 0 → Tendsto x atTop (𝓝 0) :=
  (isRegularHom_iff_isRegularVectorSublattice_range hcompl.isLatticeHom hcompl.injective).trans
    hcompl.isRegularSublattice_range_iff

end KawaiRegularity

/-! ### Non-Vacuity Witnesses -/

section Witnesses

/-- Positive witness: `(ℝ, id)` is a topological completion of `ℝ`. -/
theorem isCompletion_id_real : IsCompletion (LinearMap.id (R := ℝ) (M := ℝ)) :=
  isCompletion_of_dense_nonneg IsEmbedding.id isLatticeHom_id (by simpa using subset_closure)

/-- Positive witness: `UniformSpace.Completion ℝ` with `toComplL` is a topological completion of
`ℝ`. -/
theorem isCompletion_uniformCompletion_real :
    let _ : UniformContinuousConstSMul ℝ ℝ := inferInstance
    IsCompletion (UniformSpace.Completion.toComplL (S := ℝ) (α := ℝ)).toLinearMap :=
  isCompletion_uniformCompletion ℝ

end Witnesses

end VectorLattice

end PaperLib
