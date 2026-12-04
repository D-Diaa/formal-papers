module

public import PaperLib.Analysis.BanachLattice.LocallySolid.Completion

/-!
# Metrizable Locally Solid Vector Lattices and Upper Elements

Theory of upper elements and Aliprantis's completion theorems for metrizable (more generally,
first-countable) locally solid vector lattices on top of
`PaperLib.Analysis.BanachLattice.LocallySolid.Completion`, proved under standard Lean axioms:

1. **Upper elements (`PaperLib.VectorLattice.IsUpperElement`)**: limits of increasing sequences in
   `J(X_+)` with closure under nonnegativity, binary and finite meets
   (`PaperLib.VectorLattice.IsUpperElement.inf`,
   `PaperLib.VectorLattice.IsUpperElement.finset_inf'`), and binary and finite joins
   (`PaperLib.VectorLattice.IsUpperElement.sup`,
   `PaperLib.VectorLattice.IsUpperElement.finset_sup'`).
2. **Countable solid neighborhood basis & Luxemburg–Aliprantis lemma**: every completion `(Y, J)` of
   a first-countable locally solid vector lattice admits a countable decreasing basis of closed
   solid zero-neighborhoods `V` with `V (k + 1) + V (k + 1) ⊆ V k`
   (`PaperLib.VectorLattice.IsCompletion.exists_countable_closed_solid_nhds_seq`), and every
   `y ∈ Y_+` is the limit of a decreasing sequence of upper elements
   (`PaperLib.VectorLattice.IsCompletion.exists_antitone_isUpperElement_tendsto`).
3. **Metrizable permanence of `σ`-Lebesgue and `(B, i)`**: for a first-countable Hausdorff locally
   solid vector lattice `X` and completion `(Y, J)`, `σ`-Lebesgue passes from `X` to `Y`
   (`PaperLib.VectorLattice.IsCompletion.isSigmaLebesgue`) and property `(B, i)` passes in both
   directions (`PaperLib.VectorLattice.IsCompletion.hasPropertyBi_iff`).
4. **Aliprantis's 5-way equivalence**
   (`PaperLib.VectorLattice.IsCompletion.tfae_regular_orderDense`): in the first-countable
   setting, property `(A, 0)` on `X`, order density of `J(X)` in `Y`, regularity of `J(X)` in `Y`,
   countable supremum preservation of `J`, and supremum approximation of `Y_+` by `J(X)_+` are all
   equivalent.
5. **Non-vacuity witnesses**: positive witnesses on `ℝ` and `UniformSpace.Completion ℝ`.

## Main declarations

- `PaperLib.VectorLattice.IsUpperElement`, `PaperLib.VectorLattice.isUpperElement_def`,
  `PaperLib.VectorLattice.isUpperElement_iff`, `PaperLib.VectorLattice.IsUpperElement.nonneg`,
  `PaperLib.VectorLattice.IsUpperElement.of_nonneg`, `PaperLib.VectorLattice.IsUpperElement.inf`,
  `PaperLib.VectorLattice.IsUpperElement.sup`,
  `PaperLib.VectorLattice.IsUpperElement.finset_inf'`,
  `PaperLib.VectorLattice.IsUpperElement.finset_sup'`
- `PaperLib.VectorLattice.IsCompletion.exists_countable_closed_solid_nhds_seq`,
  `PaperLib.VectorLattice.IsCompletion.exists_antitone_isUpperElement_tendsto`
- `PaperLib.VectorLattice.IsCompletion.isSigmaLebesgue`
- `PaperLib.VectorLattice.IsCompletion.hasPropertyBi_of_completion`,
  `PaperLib.VectorLattice.IsCompletion.hasPropertyBi_iff`
- `PaperLib.VectorLattice.IsCompletion.tfae_regular_orderDense`
- `PaperLib.VectorLattice.isUpperElement_id_real`,
  `PaperLib.VectorLattice.hasPropertyBi_uniformCompletion_real`
-/

public section

open Bornology Filter Set Topology UniformSpace
open scoped Pointwise Uniformity
open VectorLattice

universe u v

namespace PaperLib

namespace VectorLattice

/-! ### Upper Elements in Topological Completions -/

section UpperElement

/-- An element `y : Y` is an *upper element* with respect to `J : X →ₗ[ℝ] Y` if it is the limit
of `(J (x n))` for some increasing sequence `(x n)` in `X_+`. -/
@[expose] def IsUpperElement {X Y : Type*} [AddCommGroup X] [Lattice X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] (J : X →ₗ[ℝ] Y) (y : Y) : Prop :=
  ∃ x : ℕ → X, (∀ n, 0 ≤ x n) ∧ Monotone x ∧ Tendsto (fun n ↦ J (x n)) atTop (𝓝 y)

theorem isUpperElement_def {X Y : Type*} [AddCommGroup X] [Lattice X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] (J : X →ₗ[ℝ] Y) (y : Y) :
    IsUpperElement J y =
      ∃ x : ℕ → X, (∀ n, 0 ≤ x n) ∧ Monotone x ∧ Tendsto (fun n ↦ J (x n)) atTop (𝓝 y) := rfl

@[grind =]
theorem isUpperElement_iff {X Y : Type*} [AddCommGroup X] [Lattice X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] {J : X →ₗ[ℝ] Y} {y : Y} :
    IsUpperElement J y ↔
      ∃ x : ℕ → X, (∀ n, 0 ≤ x n) ∧ Monotone x ∧ Tendsto (fun n ↦ J (x n)) atTop (𝓝 y) :=
  Iff.rfl

/-- Every element of `J(X_+)` is an upper element. -/
theorem IsUpperElement.of_nonneg {X Y : Type*} [AddCommGroup X] [Lattice X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] {J : X →ₗ[ℝ] Y} {x : X} (hx : 0 ≤ x) :
    IsUpperElement J (J x) :=
  ⟨fun _ ↦ x, fun _ ↦ hx, fun _ _ _ ↦ le_rfl, tendsto_const_nhds⟩

/-- Every upper element in a Hausdorff locally solid space is nonnegative. -/
theorem IsUpperElement.nonneg {X Y : Type*} [AddCommGroup X] [Lattice X] [Module ℝ X]
    [AddCommGroup Y] [Lattice Y] [IsOrderedAddMonoid Y] [Module ℝ Y] [TopologicalSpace Y]
    [IsTopologicalAddGroup Y] [IsLocallySolid Y] [T2Space Y]
    {J : X →ₗ[ℝ] Y} (hJ : IsLatticeHom J) {y : Y} (hy : IsUpperElement J y) : 0 ≤ y := by
  obtain ⟨x, hx0, _, hx_lim⟩ := hy
  exact IsLocallySolid.isClosed_nonneg.mem_of_tendsto hx_lim
    (Filter.Eventually.of_forall fun n ↦ hJ.nonneg_of_nonneg (hx0 n))

/-- The meet of two upper elements is an upper element. -/
theorem IsUpperElement.inf {X Y : Type*} [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]
    [Module ℝ X] [AddCommGroup Y] [Lattice Y] [IsOrderedAddMonoid Y] [Module ℝ Y]
    [TopologicalSpace Y] [IsTopologicalAddGroup Y] [IsLocallySolid Y]
    {J : X →ₗ[ℝ] Y} (hJ : IsLatticeHom J) {y₁ y₂ : Y}
    (hy₁ : IsUpperElement J y₁) (hy₂ : IsUpperElement J y₂) : IsUpperElement J (y₁ ⊓ y₂) := by
  let _ : TopologicalLattice Y := IsLocallySolid.toTopologicalLattice
  obtain ⟨x₁, hx₁0, hx₁mono, hx₁lim⟩ := hy₁
  obtain ⟨x₂, hx₂0, hx₂mono, hx₂lim⟩ := hy₂
  refine ⟨fun n ↦ x₁ n ⊓ x₂ n, fun n ↦ le_inf (hx₁0 n) (hx₂0 n),
    fun _ _ hmn ↦ inf_le_inf (hx₁mono hmn) (hx₂mono hmn), ?_⟩
  simpa only [Function.comp_def, hJ.map_inf] using
    (continuous_inf.tendsto (y₁, y₂)).comp (hx₁lim.prodMk_nhds hx₂lim)

/-- The join of two upper elements is an upper element. -/
theorem IsUpperElement.sup {X Y : Type*} [AddCommGroup X] [Lattice X]
    [Module ℝ X] [AddCommGroup Y] [Lattice Y] [IsOrderedAddMonoid Y] [Module ℝ Y]
    [TopologicalSpace Y] [IsTopologicalAddGroup Y] [IsLocallySolid Y]
    {J : X →ₗ[ℝ] Y} (hJ : IsLatticeHom J) {y₁ y₂ : Y}
    (hy₁ : IsUpperElement J y₁) (hy₂ : IsUpperElement J y₂) : IsUpperElement J (y₁ ⊔ y₂) := by
  let _ : TopologicalLattice Y := IsLocallySolid.toTopologicalLattice
  obtain ⟨x₁, hx₁0, hx₁mono, hx₁lim⟩ := hy₁
  obtain ⟨x₂, hx₂0, hx₂mono, hx₂lim⟩ := hy₂
  refine ⟨fun n ↦ x₁ n ⊔ x₂ n, fun n ↦ le_sup_of_le_left (hx₁0 n),
    fun _ _ hmn ↦ sup_le_sup (hx₁mono hmn) (hx₂mono hmn), ?_⟩
  simpa only [Function.comp_def, hJ.map_sup] using
    (continuous_sup.tendsto (y₁, y₂)).comp (hx₁lim.prodMk_nhds hx₂lim)

/-- Nonempty finite meets of upper elements are upper elements. -/
theorem IsUpperElement.finset_inf' {ι X Y : Type*} [AddCommGroup X] [Lattice X]
    [IsOrderedAddMonoid X] [Module ℝ X] [AddCommGroup Y] [Lattice Y] [IsOrderedAddMonoid Y]
    [Module ℝ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y] [IsLocallySolid Y]
    {J : X →ₗ[ℝ] Y} (hJ : IsLatticeHom J) {s : Finset ι} (hs : s.Nonempty) {u : ι → Y}
    (hu : ∀ i ∈ s, IsUpperElement J (u i)) : IsUpperElement J (s.inf' hs u) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | insert a s _ ih =>
    rcases s.eq_empty_or_nonempty with rfl | hsne
    · simpa using hu a (Finset.mem_singleton_self a)
    · rw [Finset.inf'_insert hsne]
      exact (hu a (Finset.mem_insert_self a s)).inf hJ
        (ih hsne fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))

/-- Nonempty finite joins of upper elements are upper elements. -/
theorem IsUpperElement.finset_sup' {ι X Y : Type*} [AddCommGroup X] [Lattice X]
    [Module ℝ X] [AddCommGroup Y] [Lattice Y] [IsOrderedAddMonoid Y] [Module ℝ Y]
    [TopologicalSpace Y] [IsTopologicalAddGroup Y] [IsLocallySolid Y]
    {J : X →ₗ[ℝ] Y} (hJ : IsLatticeHom J) {s : Finset ι} (hs : s.Nonempty) {u : ι → Y}
    (hu : ∀ i ∈ s, IsUpperElement J (u i)) : IsUpperElement J (s.sup' hs u) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | insert a s _ ih =>
    rcases s.eq_empty_or_nonempty with rfl | hsne
    · simpa using hu a (Finset.mem_singleton_self a)
    · rw [Finset.sup'_insert hsne]
      exact (hu a (Finset.mem_insert_self a s)).sup hJ
        (ih hsne fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))

end UpperElement

/-! ### Countable Closed Solid Zero-Neighborhood Basis & Luxemburg–Aliprantis Lemma -/

section CountableBasisAndLuxemburgAliprantis

private lemma abs_finset_inf'_sub_inf'_le_sum {ι Y : Type*} [AddCommGroup Y] [Lattice Y]
    [IsOrderedAddMonoid Y] (s : Finset ι) (hs : s.Nonempty) (f g : ι → Y) :
    |s.inf' hs f - s.inf' hs g| ≤ ∑ i ∈ s, |f i - g i| := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs_ne
    · simp
    · rw [Finset.inf'_insert hs_ne, Finset.inf'_insert hs_ne, Finset.sum_insert ha]
      calc |f a ⊓ s.inf' hs_ne f - (g a ⊓ s.inf' hs_ne g)|
          = |((f a ⊓ s.inf' hs_ne f) - (g a ⊓ s.inf' hs_ne f)) +
              ((g a ⊓ s.inf' hs_ne f) - (g a ⊓ s.inf' hs_ne g))| := by congr 1; abel
        _ ≤ |(f a ⊓ s.inf' hs_ne f) - (g a ⊓ s.inf' hs_ne f)| +
              |(g a ⊓ s.inf' hs_ne f) - (g a ⊓ s.inf' hs_ne g)| := abs_add_le _ _
        _ ≤ |f a - g a| + |s.inf' hs_ne f - s.inf' hs_ne g| := by
            refine add_le_add (abs_inf_sub_inf_le_abs _ _ _) ?_
            simpa only [inf_comm] using
              abs_inf_sub_inf_le_abs (s.inf' hs_ne f) (s.inf' hs_ne g) (g a)
        _ ≤ |f a - g a| + ∑ i ∈ s, |f i - g i| := add_le_add le_rfl (ih hs_ne)

private lemma tendsto_of_mem_basis_seq {Y : Type*} [AddCommGroup Y] [TopologicalSpace Y]
    [IsTopologicalAddGroup Y] {V : ℕ → Set Y}
    (hbasis : (𝓝 (0 : Y)).HasBasis (fun _ : ℕ ↦ True) V) {u : ℕ → Y} {y : Y}
    (hmem : ∀ k, ∃ N, ∀ n ≥ N, u n - y ∈ V k) : Tendsto u atTop (𝓝 y) := by
  rw [← tendsto_sub_nhds_zero_iff]
  refine hbasis.tendsto_right_iff.mpr fun k _ ↦ ?_
  obtain ⟨N, hN⟩ := hmem k
  exact Filter.eventually_atTop.mpr ⟨N, hN⟩

private lemma isTopCauchySeq_of_mem_basis_seq {Y : Type*} [AddCommGroup Y] [TopologicalSpace Y]
    {V : ℕ → Set Y} (hbasis : (𝓝 (0 : Y)).HasBasis (fun _ : ℕ ↦ True) V) {u : ℕ → Y}
    (hmem : ∀ k, ∃ N, ∀ m ≥ N, ∀ n ≥ N, u m - u n ∈ V k) : IsTopCauchySeq u := fun U hU ↦ by
  obtain ⟨k, _, hkU⟩ := hbasis.mem_iff.mp hU
  obtain ⟨N, hN⟩ := hmem k
  exact ⟨N, fun m n hm hn ↦ hkU (hN m hm n hn)⟩

/-- Any topological completion `(Y, J)` of a first-countable locally solid vector lattice `X`
admits a countable decreasing basis `(V k)` of closed solid neighborhoods of `0` with
`V (k + 1) + V (k + 1) ⊆ V k`. -/
theorem IsCompletion.exists_countable_closed_solid_nhds_seq {X Y : Type*}
    [AddCommGroup X] [Lattice X] [Module ℝ X] [TopologicalSpace X] [FirstCountableTopology X]
    [AddCommGroup Y] [Lattice Y] [IsOrderedAddMonoid Y] [Module ℝ Y] [UniformSpace Y]
    {J : X →ₗ[ℝ] Y} (hcompl : IsCompletion J) :
    ∃ V : ℕ → Set Y,
      (∀ k, V k ∈ 𝓝 (0 : Y)) ∧
      (∀ k, IsClosed (V k)) ∧
      (∀ k, LatticeOrderedAddCommGroup.IsSolid (V k)) ∧
      Antitone V ∧
      (∀ k, ∀ a ∈ V (k + 1), ∀ b ∈ V (k + 1), a + b ∈ V k) ∧
      (𝓝 (0 : Y)).HasBasis (fun _ : ℕ ↦ True) V := by
  classical
  have : IsUniformAddGroup Y := hcompl.isUniformAddGroup
  have : IsLocallySolid Y := hcompl.isLocallySolid
  have hdi : IsDenseInducing J := ⟨hcompl.isEmbedding.isInducing, hcompl.denseRange⟩
  obtain ⟨W, hW⟩ := Filter.exists_antitone_basis (𝓝 (0 : X))
  have hW_cl : ∀ k : ℕ, closure (J '' W k) ∈ 𝓝 (0 : Y) := fun k ↦ by
    simpa only [map_zero] using hdi.closure_image_mem_nhds (hW.mem k)
  let step : (k : ℕ) → {S : Set Y // S ∈ 𝓝 (0 : Y) ∧ IsClosed S ∧
      LatticeOrderedAddCommGroup.IsSolid S ∧ S ⊆ closure (J '' W k)} →
      {S : Set Y // S ∈ 𝓝 (0 : Y) ∧ IsClosed S ∧
        LatticeOrderedAddCommGroup.IsSolid S ∧ S ⊆ closure (J '' W (k + 1))} := fun k S ↦
    let hhalf := exists_nhds_zero_half S.2.1
    let hmem : hhalf.choose ∩ S.1 ∩ closure (J '' W (k + 1)) ∈ 𝓝 (0 : Y) :=
      Filter.inter_mem (Filter.inter_mem hhalf.choose_spec.1 S.2.1) (hW_cl (k + 1))
    let hsol := IsLocallySolid.exists_isClosed_isSolid_nhds_zero hmem
    ⟨hsol.choose, hsol.choose_spec.1, hsol.choose_spec.2.1, hsol.choose_spec.2.2.1,
      hsol.choose_spec.2.2.2.trans Set.inter_subset_right⟩
  have hstep_sub : ∀ k S, (step k S).1 ⊆ S.1 := fun k S ↦ by
    dsimp [step]
    let hhalf := exists_nhds_zero_half S.2.1
    let hsol := IsLocallySolid.exists_isClosed_isSolid_nhds_zero
      (Filter.inter_mem (Filter.inter_mem hhalf.choose_spec.1 S.2.1) (hW_cl (k + 1)))
    exact (hsol.choose_spec.2.2.2.trans Set.inter_subset_left).trans Set.inter_subset_right
  have hstep_add : ∀ k S, ∀ a ∈ (step k S).1, ∀ b ∈ (step k S).1, a + b ∈ S.1 :=
    fun k S a ha b hb ↦ by
      dsimp [step] at ha hb
      let hhalf := exists_nhds_zero_half S.2.1
      let hsol := IsLocallySolid.exists_isClosed_isSolid_nhds_zero
        (Filter.inter_mem (Filter.inter_mem hhalf.choose_spec.1 S.2.1) (hW_cl (k + 1)))
      exact hhalf.choose_spec.2 _
        ((hsol.choose_spec.2.2.2 ha).1.1) _ ((hsol.choose_spec.2.2.2 hb).1.1)
  have h0 := IsLocallySolid.exists_isClosed_isSolid_nhds_zero (hW_cl 0)
  let S₀ : {S : Set Y // S ∈ 𝓝 (0 : Y) ∧ IsClosed S ∧
      LatticeOrderedAddCommGroup.IsSolid S ∧ S ⊆ closure (J '' W 0)} :=
    ⟨h0.choose, h0.choose_spec.1, h0.choose_spec.2.1, h0.choose_spec.2.2.1,
      h0.choose_spec.2.2.2⟩
  let seq : ∀ k : ℕ, {S : Set Y // S ∈ 𝓝 (0 : Y) ∧ IsClosed S ∧
      LatticeOrderedAddCommGroup.IsSolid S ∧ S ⊆ closure (J '' W k)} :=
    Nat.rec S₀ step
  let V : ℕ → Set Y := fun k ↦ (seq k).1
  have hV_anti : Antitone V := antitone_nat_of_succ_le fun k ↦ hstep_sub k (seq k)
  refine ⟨V, fun k ↦ (seq k).2.1, fun k ↦ (seq k).2.2.1, fun k ↦ (seq k).2.2.2.1, hV_anti,
    fun k ↦ hstep_add k (seq k), ⟨fun U ↦ ?_⟩⟩
  constructor
  · intro hU
    obtain ⟨C, ⟨hC_nhds, hC_closed⟩, hCU⟩ := (closed_nhds_basis (0 : Y)).mem_iff.mp hU
    have hpre : J ⁻¹' C ∈ 𝓝 (0 : X) :=
      hcompl.isEmbedding.continuous.continuousAt.preimage_mem_nhds (by
        simpa only [map_zero] using hC_nhds)
    obtain ⟨k, hkC⟩ := hW.mem_iff.mp hpre
    have hcl_sub : closure (J '' W k) ⊆ C :=
      closure_minimal (Set.image_subset_iff.mpr hkC) hC_closed
    exact ⟨k, trivial, ((seq k).2.2.2.2.trans hcl_sub).trans hCU⟩
  · rintro ⟨k, -, hkU⟩
    exact Filter.mem_of_superset (seq k).2.1 hkU

/-- **Luxemburg–Aliprantis upper-element approximation lemma**: in any topological completion
`(Y, J)` of a first-countable locally solid vector lattice `X`, every nonnegative element `y : Y`
is the limit of a decreasing sequence of upper elements dominating `y`. -/
theorem IsCompletion.exists_antitone_isUpperElement_tendsto {X Y : Type*}
    [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X] [Module ℝ X] [TopologicalSpace X]
    [FirstCountableTopology X]
    [AddCommGroup Y] [Lattice Y] [IsOrderedAddMonoid Y] [Module ℝ Y] [UniformSpace Y]
    {J : X →ₗ[ℝ] Y} (hcompl : IsCompletion J) {y : Y} (hy : 0 ≤ y) :
    ∃ w : ℕ → Y, (∀ n, IsUpperElement J (w n)) ∧ Antitone w ∧ (∀ n, y ≤ w n) ∧
      Tendsto w atTop (𝓝 y) := by
  classical
  have : CompleteSpace Y := hcompl.completeSpace
  have : T2Space Y := hcompl.t2Space
  have : IsUniformAddGroup Y := hcompl.isUniformAddGroup
  have : IsLocallySolid Y := hcompl.isLocallySolid
  let _ : OrderClosedTopology Y := IsLocallySolid.orderClosedTopology
  obtain ⟨V, hVnhds, hVclosed, hVsolid, hVanti, hVadd, hVbasis⟩ :=
    hcompl.exists_countable_closed_solid_nhds_seq
  have h0V : ∀ k, (0 : Y) ∈ V k := fun k ↦ mem_of_mem_nhds (hVnhds k)
  have hy_choose : ∀ k m : ℕ, ∃ a : X, 0 ≤ a ∧ J a - y ∈ V (k + m + 3) :=
    fun k m ↦ hcompl.exists_nonneg_sub_mem_nhds hy (hVnhds (k + m + 3))
  choose ykm hykm0 hykmV using hy_choose
  let z : ℕ → ℕ → X :=
    fun k m ↦ (Finset.range (m + 1)).sup' Finset.nonempty_range_add_one (ykm k)
  have hz0 : ∀ k m, 0 ≤ z k m := fun k m ↦
    (hykm0 k 0).trans (Finset.le_sup' (ykm k) (Finset.mem_range.mpr (Nat.succ_pos m)))
  have hz_mono : ∀ k, Monotone (z k) := fun k m n hmn ↦
    Finset.sup'_le _ _ fun j hj ↦
      Finset.le_sup' (ykm k) (Finset.mem_range.mpr (by rw [Finset.mem_range] at hj; omega))
  have hz_step : ∀ k j, J (z k (j + 1)) - J (z k j) ∈ V (k + j + 2) := fun k j ↦ by
    have hz_eq : z k (j + 1) = z k j ⊔ ykm k (j + 1) := by
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun i hi ↦ ?_
        rw [Finset.mem_range] at hi
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with rfl | hlt
        · exact le_sup_right
        · exact (Finset.le_sup' (ykm k) (Finset.mem_range.mpr hlt)).trans le_sup_left
      · exact sup_le (hz_mono k (Nat.le_succ j))
          (Finset.le_sup' (ykm k) (Finset.mem_range.mpr (Nat.lt_succ_self (j + 1))))
    have hdiff_le : |J (z k (j + 1)) - J (z k j)| ≤
        |J (ykm k (j + 1)) - y| + |y - J (ykm k j)| := by
      have h0_step : 0 ≤ J (z k (j + 1)) - J (z k j) :=
        sub_nonneg.mpr (hcompl.isLatticeHom.monotone (hz_mono k (Nat.le_succ j)))
      rw [abs_of_nonneg h0_step, ← map_sub, hz_eq, sup_sub, sub_self, sup_comm]
      have hsub1 : J ((ykm k (j + 1) - z k j) ⊔ 0) =
          (J (ykm k (j + 1)) - J (z k j))⁺ := by
        rw [← posPart_def, hcompl.isLatticeHom.map_posPart, map_sub]
      rw [hsub1]
      have hsub2 : J (ykm k (j + 1)) - J (z k j) ≤ J (ykm k (j + 1)) - J (ykm k j) :=
        sub_le_sub_left (hcompl.isLatticeHom.monotone
          (Finset.le_sup' (ykm k) (Finset.mem_range.mpr (Nat.lt_succ_self j)))) _
      calc (J (ykm k (j + 1)) - J (z k j))⁺
          ≤ (J (ykm k (j + 1)) - J (ykm k j))⁺ := posPart_mono hsub2
        _ ≤ |J (ykm k (j + 1)) - J (ykm k j)| := sup_le (le_abs_self _) (abs_nonneg _)
        _ = |(J (ykm k (j + 1)) - y) + (y - J (ykm k j))| := by congr 1; abel
        _ ≤ |J (ykm k (j + 1)) - y| + |y - J (ykm k j)| := abs_add_le _ _
    have hmem1 : |J (ykm k (j + 1)) - y| ∈ V (k + j + 3) :=
      hVanti (show k + j + 3 ≤ k + (j + 1) + 3 by omega)
        (hVsolid (k + (j + 1) + 3) (hykmV k (j + 1)) (by rw [abs_abs]))
    have hmem2 : |y - J (ykm k j)| ∈ V (k + j + 3) :=
      hVsolid (k + j + 3) (hykmV k j) (by rw [abs_abs, abs_sub_comm])
    exact hVsolid (k + j + 2) (hVadd (k + j + 2) _ hmem1 _ hmem2)
      (hdiff_le.trans (le_abs_self _))
  have hz_diff_mem : ∀ k m n, m ≤ n → J (z k n) - J (z k m) ∈ V (k + m + 1) :=
    fun k m n hmn ↦ by
      have hsum : J (z k n) - J (z k m) =
          ∑ j ∈ Finset.range (n - m), (J (z k (m + j + 1)) - J (z k (m + j))) := by
        have htele := Finset.sum_range_sub (fun j ↦ J (z k (m + j))) (n - m)
        simpa only [add_zero, Nat.add_sub_of_le hmn, add_assoc] using htele.symm
      rw [hsum]
      refine sum_mem_of_nhds_seq h0V hVadd (k + m + 1) (n - m) fun j _ ↦ ?_
      rw [show k + m + 1 + j + 1 = k + (m + j) + 2 by omega]
      exact hz_step k (m + j)
  have hu_ex : ∀ k : ℕ, ∃ u : Y, Tendsto (fun m ↦ J (z k m)) atTop (𝓝 u) := fun k ↦ by
    have hJc : IsTopCauchySeq (fun m ↦ J (z k m)) :=
      isTopCauchySeq_of_mem_basis_seq hVbasis fun r ↦ ⟨r, fun m hm n hn ↦ by
        rcases le_total m n with hmn | hnm
        · have hsub : J (z k n) - J (z k m) ∈ V r :=
            hVanti (by omega) (hz_diff_mem k m n hmn)
          exact hVsolid r hsub (by rw [abs_sub_comm])
        · exact hVanti (by omega) (hz_diff_mem k n m hnm)⟩
    exact CompleteSpace.complete (isTopCauchySeq_iff_cauchySeq.mp hJc)
  choose u hu_lim using hu_ex
  have hu_upper : ∀ k, IsUpperElement J (u k) := fun k ↦
    ⟨z k, hz0 k, hz_mono k, hu_lim k⟩
  have hy_le_u : ∀ k, y ≤ u k := fun k ↦ by
    have hy_lim : Tendsto (fun m ↦ J (ykm k m)) atTop (𝓝 y) :=
      tendsto_of_mem_basis_seq hVbasis fun r ↦ ⟨r, fun m hm ↦
        hVanti (by omega) (hykmV k m)⟩
    have hle : ∀ m, J (ykm k m) ≤ u k := fun m ↦
      ge_of_tendsto (hu_lim k) (Filter.eventually_atTop.mpr ⟨m, fun n hmn ↦
        hcompl.isLatticeHom.monotone (Finset.le_sup' (ykm k)
          (Finset.mem_range.mpr (by omega)))⟩)
    exact le_of_tendsto hy_lim (Filter.Eventually.of_forall hle)
  have hu_diff_mem : ∀ k, u k - y ∈ V k := fun k ↦ by
    have htail : u k - J (z k 0) ∈ V (k + 1) := by
      have hlim_sub : Tendsto (fun n ↦ J (z k n) - J (z k 0)) atTop (𝓝 (u k - J (z k 0))) :=
        (hu_lim k).sub tendsto_const_nhds
      exact (hVclosed (k + 1)).mem_of_tendsto hlim_sub
        (Filter.Eventually.of_forall fun n ↦
          by simpa only [add_zero] using hz_diff_mem k 0 n (Nat.zero_le n))
    have hhead : J (z k 0) - y ∈ V (k + 1) := by
      have h0_eq : z k 0 = ykm k 0 := by
        apply le_antisymm
        · exact Finset.sup'_le _ _ fun i hi ↦ by
            have hi0 : i = 0 := Nat.lt_one_iff.mp (Finset.mem_range.mp hi)
            subst hi0
            rfl
        · exact Finset.le_sup' (ykm k) (Finset.mem_range.mpr Nat.one_pos)
      rw [h0_eq]
      exact hVanti (by omega) (hykmV k 0)
    have heq : u k - y = (u k - J (z k 0)) + (J (z k 0) - y) := by abel
    rw [heq]
    exact hVadd k _ htail _ hhead
  let w : ℕ → Y := fun n ↦ (Finset.range (n + 1)).inf' Finset.nonempty_range_add_one u
  refine ⟨w, fun n ↦ IsUpperElement.finset_inf' hcompl.isLatticeHom _ fun j _ ↦ hu_upper j,
    fun m n hmn ↦ Finset.le_inf' _ _ fun j hj ↦
      Finset.inf'_le u (Finset.mem_range.mpr (by rw [Finset.mem_range] at hj; omega)),
    fun n ↦ Finset.le_inf' _ _ fun j _ ↦ hy_le_u j, ?_⟩
  refine tendsto_of_mem_basis_seq hVbasis fun k ↦ ⟨k, fun n hn ↦ ?_⟩
  have hwn_mem : w n - y ∈ V n := by
    refine hVsolid n (hu_diff_mem n) ?_
    have h0w : 0 ≤ w n - y := sub_nonneg.mpr (Finset.le_inf' _ _ fun j _ ↦ hy_le_u j)
    have h0u : 0 ≤ u n - y := sub_nonneg.mpr (hy_le_u n)
    rw [abs_of_nonneg h0w, abs_of_nonneg h0u]
    exact sub_le_sub_right (Finset.inf'_le u (Finset.mem_range.mpr (Nat.lt_succ_self n))) y
  exact hVanti hn hwn_mem

end CountableBasisAndLuxemburgAliprantis

/-! ### Metrizable Permanence of `σ`-Lebesgue and Property `(B, i)` -/

section MetrizablePermanence

private lemma map_finset_inf'_nat {X Y : Type*} [AddCommGroup X] [Lattice X]
    [IsOrderedAddMonoid X] [Module ℝ X] [AddCommGroup Y] [Lattice Y] [IsOrderedAddMonoid Y]
    [Module ℝ Y] {J : X →ₗ[ℝ] Y} (hJ : IsLatticeHom J) (T : Finset ℕ) (hT : T.Nonempty)
    (y : ℕ → X) :
    J (T.inf' hT y) = T.inf' hT (fun i ↦ J (y i)) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hT).elim
  | insert a T _ ih =>
    rcases T.eq_empty_or_nonempty with rfl | hTne
    · simp
    · rw [Finset.inf'_insert hTne, Finset.inf'_insert hTne, hJ.map_inf, ih hTne]

private lemma map_finset_sup'_nat {X Y : Type*} [AddCommGroup X] [Lattice X] [Module ℝ X]
    [AddCommGroup Y] [Lattice Y] [Module ℝ Y] {J : X →ₗ[ℝ] Y} (hJ : IsLatticeHom J)
    (T : Finset ℕ) (hT : T.Nonempty) (y : ℕ → X) :
    J (T.sup' hT y) = T.sup' hT (fun i ↦ J (y i)) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hT).elim
  | insert a T _ ih =>
    rcases T.eq_empty_or_nonempty with rfl | hTne
    · simp
    · rw [Finset.sup'_insert hTne, Finset.sup'_insert hTne, hJ.map_sup, ih hTne]

/-- **Aliprantis's metrizable `σ`-Lebesgue permanence theorem**: if `X` is a first-countable
Hausdorff locally solid vector lattice with the `σ`-Lebesgue property, then any topological
completion `(Y, J)` of `X` also has the `σ`-Lebesgue property. -/
theorem IsCompletion.isSigmaLebesgue {X Y : Type*}
    [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X] [Module ℝ X] [TopologicalSpace X]
    [FirstCountableTopology X]
    [AddCommGroup Y] [Lattice Y] [IsOrderedAddMonoid Y] [Module ℝ Y] [UniformSpace Y]
    {J : X →ₗ[ℝ] Y} (hcompl : IsCompletion J) (hSL : IsSigmaLebesgue X) : IsSigmaLebesgue Y := by
  classical
  have : T2Space Y := hcompl.t2Space
  have : IsUniformAddGroup Y := hcompl.isUniformAddGroup
  have : IsLocallySolid Y := hcompl.isLocallySolid
  let _ : OrderClosedTopology Y := IsLocallySolid.orderClosedTopology
  obtain ⟨V, hVnhds, _, hVsolid, hVanti, hVadd, hVbasis⟩ :=
    hcompl.exists_countable_closed_solid_nhds_seq
  have h0V : ∀ k, (0 : Y) ∈ V k := fun k ↦ mem_of_mem_nhds (hVnhds k)
  intro x hx0 hxdown
  rw [Filter.tendsto_iff_eventually]
  intro P hP
  rw [Filter.eventually_atTop]
  obtain ⟨k₀, _, hk₀P⟩ := hVbasis.mem_iff.mp hP
  let V' : ℕ → Set Y := fun m ↦ V (k₀ + m)
  have hV'nhds : ∀ m, V' m ∈ 𝓝 (0 : Y) := fun m ↦ hVnhds (k₀ + m)
  have h0V' : ∀ m, (0 : Y) ∈ V' m := fun m ↦ h0V (k₀ + m)
  have hV'solid : ∀ m, LatticeOrderedAddCommGroup.IsSolid (V' m) := fun m ↦ hVsolid (k₀ + m)
  have hV'add : ∀ m, ∀ a ∈ V' (m + 1), ∀ b ∈ V' (m + 1), a + b ∈ V' m := fun m a ha b hb ↦ by
    change a + b ∈ V (k₀ + m)
    exact hVadd (k₀ + m) _ (by simpa [V', add_assoc] using ha) _
      (by simpa [V', add_assoc] using hb)
  have hu_ex : ∀ j : ℕ, ∃ u : Y, IsUpperElement J u ∧ x j ≤ u ∧ u - x j ∈ V' (j + 3) := by
    intro j
    obtain ⟨w, hw_up, _, hxw, hw_lim⟩ :=
      hcompl.exists_antitone_isUpperElement_tendsto (hx0 j)
    have hmem : {z : Y | z - x j ∈ V' (j + 3)} ∈ 𝓝 (x j) :=
      (continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds (by
        simpa [sub_self] using hV'nhds (j + 3))
    obtain ⟨m, hm⟩ := (hw_lim.eventually_mem hmem).exists
    exact ⟨w m, hw_up m, hxw m, hm⟩
  choose u hu_up hxu hu_mem using hu_ex
  let w : ℕ → Y := fun n ↦ (Finset.range (n + 1)).inf' Finset.nonempty_range_add_one u
  have hw_up : ∀ n, IsUpperElement J (w n) :=
    fun n ↦ IsUpperElement.finset_inf' hcompl.isLatticeHom _ fun j _ ↦ hu_up j
  have hw_anti : Antitone w := fun m n hmn ↦
    Finset.le_inf' _ _ fun j hj ↦
      Finset.inf'_le u (Finset.mem_range.mpr (by rw [Finset.mem_range] at hj; omega))
  have hxw : ∀ n, x n ≤ w n := fun n ↦ Finset.le_inf' _ _ fun j hj ↦
    (hxdown.1 (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).trans (hxu j)
  have hwx_lim : Tendsto (fun n ↦ w n - x n) atTop (𝓝 0) := by
    refine tendsto_of_mem_basis_seq hVbasis fun r ↦ ⟨k₀ + r + 3, fun n hn ↦ ?_⟩
    have hmemn : w n - x n ∈ V (k₀ + n + 3) := by
      refine hVsolid (k₀ + n + 3) (hu_mem n) ?_
      have h0wx : 0 ≤ w n - x n := sub_nonneg.mpr (hxw n)
      have h0ux : 0 ≤ u n - x n := sub_nonneg.mpr (hxu n)
      rw [abs_of_nonneg h0wx, abs_of_nonneg h0ux]
      exact sub_le_sub_right (Finset.inf'_le u (Finset.mem_range.mpr (Nat.lt_succ_self n))) (x n)
    simpa only [sub_zero] using hVanti (show r ≤ k₀ + n + 3 by omega) hmemn
  have hw_down : TendstoDown w 0 := by
    refine ⟨hw_anti, fun _ hmem ↦ ?_, fun z hz ↦ ?_⟩
    · rcases hmem with ⟨n, rfl⟩
      exact (hx0 n).trans (hxw n)
    · refine hxdown.2.2 ?_
      rintro _ ⟨n, rfl⟩
      have hle : ∀ m ≥ n, z ≤ x n + (w m - x m) := fun m hm ↦ by
        calc z ≤ w m := hz ⟨m, rfl⟩
          _ = x m + (w m - x m) := (add_sub_cancel (x m) (w m)).symm
          _ ≤ x n + (w m - x m) := add_le_add (hxdown.1 hm) le_rfl
      have hlim_rhs : Tendsto (fun m ↦ x n + (w m - x m)) atTop (𝓝 (x n + 0)) :=
        tendsto_const_nhds.add hwx_lim
      simpa only [add_zero] using ge_of_tendsto hlim_rhs (Filter.eventually_atTop.mpr ⟨n, hle⟩)
  have hy_ex : ∀ j : ℕ, ∃ y : X, 0 ≤ y ∧ J y ≤ w j ∧ w j - J y ∈ V' (j + 3) := fun j ↦ by
    obtain ⟨seq, hseq0, hseq_mono, hseq_lim⟩ := hw_up j
    have hmem : {z : Y | w j - z ∈ V' (j + 3)} ∈ 𝓝 (w j) :=
      (continuous_sub_left (w j)).continuousAt.preimage_mem_nhds (by
        simpa only [sub_self] using hV'nhds (j + 3))
    obtain ⟨k, hk⟩ := (hseq_lim.eventually_mem hmem).exists
    have hle : J (seq k) ≤ w j :=
      ge_of_tendsto hseq_lim (Filter.eventually_atTop.mpr ⟨k, fun m hm ↦
        hcompl.isLatticeHom.monotone (hseq_mono hm)⟩)
    exact ⟨seq k, hseq0 k, hle, hk⟩
  choose y hy0 hyw hy_mem using hy_ex
  let z : ℕ → X := fun n ↦ (Finset.range (n + 1)).inf' Finset.nonempty_range_add_one y
  have hz0 : ∀ n, 0 ≤ z n := fun n ↦ Finset.le_inf' _ _ fun j _ ↦ hy0 j
  have hz_anti : Antitone z := fun m n hmn ↦
    Finset.le_inf' _ _ fun j hj ↦
      Finset.inf'_le y (Finset.mem_range.mpr (by rw [Finset.mem_range] at hj; omega))
  have hJz_eq : ∀ n, J (z n) =
      (Finset.range (n + 1)).inf' Finset.nonempty_range_add_one (J ∘ y) := fun n ↦
    map_finset_inf'_nat hcompl.isLatticeHom (Finset.range (n + 1)) Finset.nonempty_range_add_one y
  have hJz_le_w : ∀ n, J (z n) ≤ w n := fun n ↦ by
    rw [hJz_eq n]
    refine Finset.le_inf' _ _ fun j hj ↦ (Finset.inf'_le (J ∘ y) hj).trans ?_
    exact (hyw j).trans (Finset.inf'_le u (Finset.mem_range.mpr (Nat.lt_succ_self j)))
  have hz_down : TendstoDown z 0 := by
    refine ⟨hz_anti, fun _ hmem ↦ ?_, fun a ha ↦ ?_⟩
    · rcases hmem with ⟨n, rfl⟩
      exact hz0 n
    · have hJa : J a ≤ 0 := hw_down.2.2 ?_
      · exact hcompl.le_iff.mp (by simpa only [map_zero] using hJa)
      · rintro _ ⟨n, rfl⟩
        exact (hcompl.isLatticeHom.monotone (ha ⟨n, rfl⟩)).trans (hJz_le_w n)
  have hJz_lim : Tendsto (fun n ↦ J (z n)) atTop (𝓝 0) := by
    have hcomp := (hcompl.isEmbedding.continuous.tendsto 0).comp (hSL hz0 hz_down)
    simpa only [Function.comp_def, map_zero] using hcomp
  have hwz_mem : ∀ n, w n - J (z n) ∈ V' 2 := fun n ↦ by
    have hsum_mem : ∑ j ∈ Finset.range (n + 1), |w j - J (y j)| ∈ V' 2 := by
      refine sum_mem_of_nhds_seq h0V' hV'add 2 (n + 1) fun j _ ↦ ?_
      rw [show 2 + j + 1 = j + 3 by omega]
      exact hV'solid (j + 3) (hy_mem j) (by rw [abs_abs])
    refine hV'solid 2 hsum_mem ?_
    have h0wj : 0 ≤ w n - J (z n) := sub_nonneg.mpr (hJz_le_w n)
    have h0sum : 0 ≤ ∑ j ∈ Finset.range (n + 1), |w j - J (y j)| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hwn_eq : w n = (Finset.range (n + 1)).inf' Finset.nonempty_range_add_one w := by
      apply le_antisymm
      · exact Finset.le_inf' _ _ fun j hj ↦
          hw_anti (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
      · exact Finset.inf'_le w (Finset.mem_range.mpr (Nat.lt_succ_self n))
    rw [abs_of_nonneg h0wj, abs_of_nonneg h0sum, hwn_eq, hJz_eq n]
    exact (le_abs_self _).trans (abs_finset_inf'_sub_inf'_le_sum _ _ _ _)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hJz_lim.eventually_mem (hV'nhds 2))
  refine ⟨N, fun n hn ↦ hk₀P ?_⟩
  have hwn_V1 : w n ∈ V' 1 := by
    rw [show w n = (w n - J (z n)) + J (z n) from (sub_add_cancel _ _).symm]
    exact hV'add 1 _ (hwz_mem n) _ (hN n hn)
  have hwn_V0 : w n ∈ V k₀ := hVanti (Nat.le_add_right k₀ 1) hwn_V1
  have hxn_le : |x n| ≤ |w n| := by
    rw [abs_of_nonneg (hx0 n), abs_of_nonneg ((hx0 n).trans (hxw n))]
    exact hxw n
  exact hVsolid k₀ hwn_V0 hxn_le

/-- If the topological completion `(Y, J)` of `X` has property `(B, i)`, then `X` also has property
`(B, i)`. -/
theorem IsCompletion.hasPropertyBi_of_completion {X Y : Type*}
    [AddCommGroup X] [Lattice X] [Module ℝ X] [TopologicalSpace X]
    [AddCommGroup Y] [Lattice Y] [Module ℝ Y] [UniformSpace Y]
    {J : X →ₗ[ℝ] Y} (hcompl : IsCompletion J) (hBi : HasPropertyBi Y) : HasPropertyBi X := by
  intro x hx0 hbdd hxmono U hU
  let JCLM : X →L[ℝ] Y := ⟨J, hcompl.isEmbedding.continuous⟩
  have hJbdd : Bornology.IsVonNBounded ℝ (Set.range (J ∘ x)) := by
    rw [Set.range_comp]
    exact hbdd.image JCLM
  have hJcauchy : IsTopCauchySeq (J ∘ x) :=
    hBi (fun n ↦ hcompl.isLatticeHom.nonneg_of_nonneg (hx0 n)) hJbdd
      (fun _ _ hmn ↦ hcompl.isLatticeHom.monotone (hxmono hmn))
  have hnhds0 : 𝓝 (0 : X) = Filter.comap J (𝓝 (0 : Y)) := by
    simpa only [map_zero] using hcompl.isEmbedding.nhds_eq_comap 0
  rw [hnhds0, Filter.mem_comap] at hU
  obtain ⟨W, hW, hWU⟩ := hU
  obtain ⟨N, hN⟩ := hJcauchy hW
  exact ⟨N, fun m n hm hn ↦ hWU (by simpa [map_sub] using hN hm hn)⟩

/-- **Aliprantis's metrizable `(B, i)` permanence theorem**: for a first-countable Hausdorff locally
solid vector lattice `X` and any topological completion `(Y, J)`, `X` satisfies property `(B, i)`
if and only if `Y` satisfies property `(B, i)`. -/
theorem IsCompletion.hasPropertyBi_iff {X Y : Type*}
    [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X] [Module ℝ X] [TopologicalSpace X]
    [FirstCountableTopology X]
    [AddCommGroup Y] [Lattice Y] [IsOrderedAddMonoid Y] [Module ℝ Y] [PosSMulMono ℝ Y]
    [UniformSpace Y]
    {J : X →ₗ[ℝ] Y} (hcompl : IsCompletion J) : HasPropertyBi X ↔ HasPropertyBi Y := by
  refine ⟨fun hBi ↦ ?_, hcompl.hasPropertyBi_of_completion⟩
  classical
  have : T2Space Y := hcompl.t2Space
  have : IsUniformAddGroup Y := hcompl.isUniformAddGroup
  have : ContinuousSMul ℝ Y := hcompl.continuousSMul
  have : IsLocallySolid Y := hcompl.isLocallySolid
  let _ : OrderClosedTopology Y := IsLocallySolid.orderClosedTopology
  obtain ⟨V, hVnhds, _, hVsolid, hVanti, hVadd, hVbasis⟩ :=
    hcompl.exists_countable_closed_solid_nhds_seq
  have h0V : ∀ k, (0 : Y) ∈ V k := fun k ↦ mem_of_mem_nhds (hVnhds k)
  intro x hx0 hbdd hxmono
  by_contra hnot
  rw [isTopCauchySeq_iff] at hnot
  push Not at hnot
  obtain ⟨V₀, hV₀, hstep⟩ := hnot
  obtain ⟨k₀, _, hk₀V₀⟩ := hVbasis.mem_iff.mp hV₀
  let U : ℕ → Set Y := fun m ↦ V (k₀ + m)
  have hUnhds : ∀ m, U m ∈ 𝓝 (0 : Y) := fun m ↦ hVnhds (k₀ + m)
  have h0U : ∀ m, (0 : Y) ∈ U m := fun m ↦ h0V (k₀ + m)
  have hUsolid : ∀ m, LatticeOrderedAddCommGroup.IsSolid (U m) := fun m ↦ hVsolid (k₀ + m)
  have hUadd : ∀ m, ∀ a ∈ U (m + 1), ∀ b ∈ U (m + 1), a + b ∈ U m := fun m a ha b hb ↦ by
    change a + b ∈ V (k₀ + m)
    exact hVadd (k₀ + m) _ (by simpa [U, add_assoc] using ha) _
      (by simpa [U, add_assoc] using hb)
  have hUbasis : (𝓝 (0 : Y)).HasBasis (fun _ : ℕ ↦ True) U := ⟨fun S ↦ by
    rw [hVbasis.mem_iff]
    constructor
    · rintro ⟨k, -, hkS⟩
      exact ⟨k, trivial, (hVanti (Nat.le_add_left k k₀)).trans hkS⟩
    · rintro ⟨k, -, hkS⟩
      exact ⟨k₀ + k, trivial, hkS⟩⟩
  have hsucc : ∀ N : ℕ, ∃ M : ℕ, N < M ∧ x M - x N ∉ U 0 := fun N ↦ by
    obtain ⟨m, n, hm, hn, hmn⟩ := hstep N
    refine ⟨max m n, ?_, ?_⟩
    · by_contra hle
      have hmax : max m n = N := le_antisymm (not_lt.mp hle) (le_max_of_le_left hm)
      have h0m : x m - x n = 0 := by
        have hmN : x m = x N := le_antisymm (hxmono (hmax ▸ le_max_left m n)) (hxmono hm)
        have hnN : x n = x N := le_antisymm (hxmono (hmax ▸ le_max_right m n)) (hxmono hn)
        rw [hmN, hnN, sub_self]
      exact hmn (h0m ▸ mem_of_mem_nhds hV₀)
    · intro hmem
      apply hmn
      refine hk₀V₀ (hUsolid 0 hmem ?_)
      have h0max : 0 ≤ x (max m n) - x N :=
        sub_nonneg.mpr (hxmono (le_max_of_le_left hm))
      rw [abs_of_nonneg h0max]
      rcases le_total m n with hle | hle
      · rw [max_eq_right hle, abs_of_nonpos (sub_nonpos.mpr (hxmono hle)), neg_sub]
        exact sub_le_sub_left (hxmono hm) (x n)
      · rw [max_eq_left hle, abs_of_nonneg (sub_nonneg.mpr (hxmono hle))]
        exact sub_le_sub_left (hxmono hn) (x m)
  choose next hnext_lt hnext_mem using hsucc
  let φ : ℕ → ℕ := Nat.rec 0 (fun _ cur ↦ next cur)
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦ hnext_lt (φ k)
  let x' : ℕ → Y := fun k ↦ x (φ k)
  have hx'0 : ∀ k, 0 ≤ x' k := fun k ↦ hx0 (φ k)
  have hx'mono : Monotone x' := fun _ _ h ↦ hxmono (hφ_strict.monotone h)
  have hx'bdd : Bornology.IsVonNBounded ℝ (Set.range x') :=
    hbdd.subset (by rintro _ ⟨k, rfl⟩; exact ⟨φ k, rfl⟩)
  have hx'gap : ∀ k, x' (k + 1) - x' k ∉ U 0 := fun k ↦ hnext_mem (φ k)
  have hu_ex : ∀ j : ℕ, ∃ u : Y, IsUpperElement J u ∧ x' j ≤ u ∧ u - x' j ∈ U (j + 4) := by
    intro j
    obtain ⟨w, hw_up, _, hxw, hw_lim⟩ :=
      hcompl.exists_antitone_isUpperElement_tendsto (hx'0 j)
    have hmem : {z : Y | z - x' j ∈ U (j + 4)} ∈ 𝓝 (x' j) :=
      (continuous_sub_right (x' j)).continuousAt.preimage_mem_nhds (by
        simpa only [sub_self] using hUnhds (j + 4))
    obtain ⟨m, hm⟩ := (hw_lim.eventually_mem hmem).exists
    exact ⟨w m, hw_up m, hxw m, hm⟩
  choose u hu_up hxu hu_mem using hu_ex
  let w : ℕ → Y := fun n ↦ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one u
  have hw_up : ∀ n, IsUpperElement J (w n) :=
    fun n ↦ IsUpperElement.finset_sup' hcompl.isLatticeHom _ fun j _ ↦ hu_up j
  have hw_mono : Monotone w := fun m n hmn ↦
    Finset.sup'_le _ _ fun j hj ↦
      Finset.le_sup' u (Finset.mem_range.mpr (by rw [Finset.mem_range] at hj; omega))
  have hxw : ∀ n, x' n ≤ w n := fun n ↦
    (hxu n).trans (Finset.le_sup' u (Finset.mem_range.mpr (Nat.lt_succ_self n)))
  have hwx_bound : ∀ n, w n - x' n ≤ ∑ j ∈ Finset.range (n + 1), (u j - x' j) := fun n ↦ by
    have hsup : w n - x' n =
        (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun j ↦ u j - x' n) := by
      apply le_antisymm
      · refine sub_le_iff_le_add.mpr (Finset.sup'_le _ _ fun j hj ↦ ?_)
        exact sub_le_iff_le_add.mp (Finset.le_sup' (fun i ↦ u i - x' n) hj)
      · exact Finset.sup'_le _ _ fun j hj ↦ sub_le_sub_right (Finset.le_sup' u hj) (x' n)
    rw [hsup]
    refine Finset.sup'_le _ _ fun j hj ↦ ?_
    have hj_le : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hsub_le : u j - x' n ≤ u j - x' j := sub_le_sub_left (hx'mono hj_le) (u j)
    exact hsub_le.trans (Finset.single_le_sum (fun i _ ↦ sub_nonneg.mpr (hxu i)) hj)
  have hwx_mem3 : ∀ n, w n - x' n ∈ U 3 := fun n ↦ by
    have hsum : ∑ j ∈ Finset.range (n + 1), (u j - x' j) ∈ U 3 := by
      refine sum_mem_of_nhds_seq h0U hUadd 3 (n + 1) fun j _ ↦ ?_
      rw [show 3 + j + 1 = j + 4 by omega]
      exact hu_mem j
    refine hUsolid 3 hsum ?_
    have h0wx : 0 ≤ w n - x' n := sub_nonneg.mpr (hxw n)
    have h0sum : 0 ≤ ∑ j ∈ Finset.range (n + 1), (u j - x' j) :=
      Finset.sum_nonneg fun j _ ↦ sub_nonneg.mpr (hxu j)
    rw [abs_of_nonneg h0wx, abs_of_nonneg h0sum]
    exact hwx_bound n
  have hwx_bdd : Bornology.IsVonNBounded ℝ (Set.range (fun n ↦ w n - x' n)) := by
    intro G hG
    obtain ⟨G₁, hG₁, hG₁sum⟩ := exists_nhds_zero_half hG
    obtain ⟨G₂, hG₂nhds, hG₂solid, hG₂sub⟩ := IsLocallySolid.exists_isSolid_nhds_zero hG₁
    obtain ⟨m, _, hmG₂⟩ := hUbasis.mem_iff.mp hG₂nhds
    let sHead : Y := ∑ j ∈ Finset.range m, (u j - x' j)
    have hsHead0 : 0 ≤ sHead := Finset.sum_nonneg fun j _ ↦ sub_nonneg.mpr (hxu j)
    have hsmul : Tendsto (fun c : ℝ ↦ c • sHead) (𝓝 0) (𝓝 0) := by
      have hc : Continuous (fun c : ℝ ↦ c • sHead) := continuous_id.smul continuous_const
      simpa only [zero_smul] using hc.tendsto (0 : ℝ)
    obtain ⟨δ, hδ, hδG₂⟩ := Metric.mem_nhds_iff.mp (hsmul.eventually_mem hG₂nhds)
    change ∀ᶠ c : ℝ in cobounded ℝ, Set.range (fun n ↦ w n - x' n) ⊆ c • G
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop (max 1 δ⁻¹)] with c hc
    have h1c : (1 : ℝ) < ‖c‖ := lt_of_le_of_lt (le_max_left _ _) hc
    have hδc : δ⁻¹ < ‖c‖ := lt_of_le_of_lt (le_max_right _ _) hc
    have hc_pos : 0 < ‖c‖ := zero_lt_one.trans h1c
    have hcne : c ≠ 0 := norm_pos_iff.mp hc_pos
    have hinv_lt : dist (c⁻¹) 0 < δ := by
      rw [dist_zero_right, norm_inv]
      exact inv_lt_of_inv_lt₀ hδ hδc
    have hcinv_le_one : |c⁻¹| ≤ 1 := by
      rw [← Real.norm_eq_abs, norm_inv]
      exact inv_le_one_of_one_le₀ h1c.le
    have hhead_G₂ : c⁻¹ • sHead ∈ G₂ := hδG₂ hinv_lt
    rintro _ ⟨n, rfl⟩
    refine ⟨c⁻¹ • (w n - x' n), ?_, by simp [smul_smul, hcne]⟩
    have h0wn : 0 ≤ w n - x' n := sub_nonneg.mpr (hxw n)
    rcases lt_or_ge n m with hnm | hmn
    · have hle_head : w n - x' n ≤ sHead :=
        (hwx_bound n).trans (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (by omega)) fun j _ _ ↦ sub_nonneg.mpr (hxu j))
      have hmem1 : c⁻¹ • (w n - x' n) ∈ G₂ := by
        refine hG₂solid hhead_G₂ ?_
        rw [VectorLattice.abs_smul, VectorLattice.abs_smul,
          abs_of_nonneg h0wn, abs_of_nonneg hsHead0]
        exact smul_le_smul_of_nonneg_left hle_head (abs_nonneg _)
      simpa only [add_zero] using hG₁sum _ (hG₂sub hmem1) _ (hG₂sub (mem_of_mem_nhds hG₂nhds))
    · let sTail : Y := ∑ k ∈ Finset.range (n + 1 - m), (u (m + k) - x' (m + k))
      have hsTail0 : 0 ≤ sTail := Finset.sum_nonneg fun k _ ↦ sub_nonneg.mpr (hxu (m + k))
      have hsTail_U : sTail ∈ U m := by
        refine sum_mem_of_nhds_seq h0U hUadd m (n + 1 - m) fun k _ ↦ ?_
        rw [show m + k + 1 = (m + k) + 1 by omega]
        exact hVanti (show k₀ + (m + k + 1) ≤ k₀ + (m + k + 4) by omega) (hu_mem (m + k))
      have hsTail_G₂ : sTail ∈ G₂ := hmG₂ hsTail_U
      have hsplit_sum : ∑ j ∈ Finset.range (n + 1), (u j - x' j) = sHead + sTail := by
        rw [show n + 1 = m + (n + 1 - m) by omega, Finset.sum_range_add]
      let t₁ : Y := (w n - x' n) ⊓ sHead
      let t₂ : Y := (w n - x' n) - t₁
      have ht₁0 : 0 ≤ t₁ := le_inf h0wn hsHead0
      have ht₁le : t₁ ≤ sHead := inf_le_right
      have ht₂0 : 0 ≤ t₂ := sub_nonneg.mpr inf_le_left
      have ht₂le : t₂ ≤ sTail := by
        have hsum_le : w n - x' n ≤ sHead + sTail := hsplit_sum ▸ hwx_bound n
        change (w n - x' n) - ((w n - x' n) ⊓ sHead) ≤ sTail
        rw [sub_inf, sub_self]
        exact sup_le hsTail0 (sub_le_iff_le_add'.mpr hsum_le)
      have ht₁_G₂ : c⁻¹ • t₁ ∈ G₂ := by
        refine hG₂solid hhead_G₂ ?_
        rw [VectorLattice.abs_smul, VectorLattice.abs_smul,
          abs_of_nonneg ht₁0, abs_of_nonneg hsHead0]
        exact smul_le_smul_of_nonneg_left ht₁le (abs_nonneg _)
      have ht₂_G₂ : c⁻¹ • t₂ ∈ G₂ := by
        refine hG₂solid hsTail_G₂ ?_
        rw [VectorLattice.abs_smul, abs_of_nonneg ht₂0, abs_of_nonneg hsTail0]
        calc |c⁻¹| • t₂ ≤ (1 : ℝ) • t₂ := smul_le_smul_of_nonneg_right hcinv_le_one ht₂0
          _ = t₂ := one_smul ℝ t₂
          _ ≤ sTail := ht₂le
      have heq_sum : c⁻¹ • (w n - x' n) = c⁻¹ • t₁ + c⁻¹ • t₂ := by
        rw [← smul_add, show t₁ + t₂ = w n - x' n from add_sub_cancel _ _]
      rw [heq_sum]
      exact hG₁sum _ (hG₂sub ht₁_G₂) _ (hG₂sub ht₂_G₂)
  have hw_bdd : Bornology.IsVonNBounded ℝ (Set.range w) := by
    refine (hx'bdd.add hwx_bdd).subset ?_
    rintro _ ⟨n, rfl⟩
    exact ⟨x' n, ⟨n, rfl⟩, w n - x' n, ⟨n, rfl⟩, add_sub_cancel (x' n) (w n)⟩
  have hy_ex : ∀ j : ℕ, ∃ y : X, 0 ≤ y ∧ J y ≤ w j ∧ w j - J y ∈ U (j + 4) := fun j ↦ by
    obtain ⟨seq, hseq0, hseq_mono, hseq_lim⟩ := hw_up j
    have hmem : {z : Y | w j - z ∈ U (j + 4)} ∈ 𝓝 (w j) :=
      (continuous_sub_left (w j)).continuousAt.preimage_mem_nhds (by
        simpa only [sub_self] using hUnhds (j + 4))
    obtain ⟨k, hk⟩ := (hseq_lim.eventually_mem hmem).exists
    have hle : J (seq k) ≤ w j :=
      ge_of_tendsto hseq_lim (Filter.eventually_atTop.mpr ⟨k, fun m hm ↦
        hcompl.isLatticeHom.monotone (hseq_mono hm)⟩)
    exact ⟨seq k, hseq0 k, hle, hk⟩
  choose y hy0 hyw hy_mem using hy_ex
  let z : ℕ → X := fun n ↦ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one y
  have hz0 : ∀ n, 0 ≤ z n := fun n ↦
    (hy0 0).trans (Finset.le_sup' y (Finset.mem_range.mpr (Nat.succ_pos n)))
  have hz_mono : Monotone z := fun m n hmn ↦
    Finset.sup'_le _ _ fun j hj ↦
      Finset.le_sup' y (Finset.mem_range.mpr (by rw [Finset.mem_range] at hj; omega))
  have hJz_eq : ∀ n, J (z n) =
      (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (J ∘ y) := fun n ↦
    map_finset_sup'_nat hcompl.isLatticeHom (Finset.range (n + 1)) Finset.nonempty_range_add_one y
  have hJz_le_w : ∀ n, J (z n) ≤ w n := fun n ↦ by
    rw [hJz_eq n]
    exact Finset.sup'_le _ _ fun j hj ↦
      (hyw j).trans (hw_mono (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
  have hz_bdd : Bornology.IsVonNBounded ℝ (Set.range z) := by
    intro W hW
    have hnhds0 : 𝓝 (0 : X) = Filter.comap J (𝓝 (0 : Y)) := by
      simpa only [map_zero] using hcompl.isEmbedding.nhds_eq_comap 0
    rw [hnhds0, Filter.mem_comap] at hW
    obtain ⟨G, hG, hGW⟩ := hW
    obtain ⟨G₁, hG₁nhds, hG₁solid, hG₁sub⟩ := IsLocallySolid.exists_isSolid_nhds_zero hG
    filter_upwards [hw_bdd hG₁nhds,
      (tendsto_norm_cobounded_atTop.eventually_gt_atTop 0)] with c hc hcpos
    have hne : c ≠ 0 := norm_pos_iff.mp hcpos
    rintro _ ⟨n, rfl⟩
    have hwn_G₁ : c⁻¹ • w n ∈ G₁ := by
      obtain ⟨g, hg, hcg⟩ := hc ⟨n, rfl⟩
      rw [← hcg, inv_smul_smul₀ hne]
      exact hg
    have hJzn_G₁ : J (c⁻¹ • z n) ∈ G₁ := by
      refine hG₁solid hwn_G₁ ?_
      rw [map_smul, VectorLattice.abs_smul, VectorLattice.abs_smul,
        abs_of_nonneg (hcompl.isLatticeHom.nonneg_of_nonneg (hz0 n)),
        abs_of_nonneg ((hx'0 n).trans (hxw n))]
      exact smul_le_smul_of_nonneg_left (hJz_le_w n) (abs_nonneg _)
    exact ⟨c⁻¹ • z n, hGW (hG₁sub hJzn_G₁), smul_inv_smul₀ hne (z n)⟩
  have hz_cauchy : IsTopCauchySeq z := hBi hz0 hz_bdd hz_mono
  have hJz_cauchy : IsTopCauchySeq (fun n ↦ J (z n)) := fun S hS ↦ by
    have hpre : J ⁻¹' S ∈ 𝓝 (0 : X) :=
      hcompl.isEmbedding.continuous.continuousAt.preimage_mem_nhds (by
        simpa only [map_zero] using hS)
    obtain ⟨N, hN⟩ := hz_cauchy hpre
    exact ⟨N, fun m n hm hn ↦ by simpa [map_sub] using hN hm hn⟩
  have hwz_mem3 : ∀ n, w n - J (z n) ∈ U 3 := fun n ↦ by
    have hsum : ∑ j ∈ Finset.range (n + 1), |w j - J (y j)| ∈ U 3 := by
      refine sum_mem_of_nhds_seq h0U hUadd 3 (n + 1) fun j _ ↦ ?_
      rw [show 3 + j + 1 = j + 4 by omega]
      exact hUsolid (j + 4) (hy_mem j) (by rw [abs_abs])
    refine hUsolid 3 hsum ?_
    have h0wj : 0 ≤ w n - J (z n) := sub_nonneg.mpr (hJz_le_w n)
    have h0sum : 0 ≤ ∑ j ∈ Finset.range (n + 1), |w j - J (y j)| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hwn_eq : w n = (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one w := by
      apply le_antisymm
      · exact Finset.le_sup' w (Finset.mem_range.mpr (Nat.lt_succ_self n))
      · exact Finset.sup'_le _ _ fun j hj ↦
          hw_mono (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    let s := Finset.range (n + 1)
    have hsup_eq_neg_inf : ∀ (f : ℕ → Y),
        s.sup' Finset.nonempty_range_add_one f =
          -(s.inf' Finset.nonempty_range_add_one (fun j ↦ -f j)) := fun f ↦ by
      apply le_antisymm
      · exact Finset.sup'_le _ _ fun j hj ↦
          le_neg.mpr (Finset.inf'_le (fun i ↦ -f i) hj)
      · exact neg_le.mp (Finset.le_inf' _ _ fun j hj ↦
          neg_le_neg (Finset.le_sup' f hj))
    have hsup_le :
        |s.sup' Finset.nonempty_range_add_one w -
            s.sup' Finset.nonempty_range_add_one (J ∘ y)| ≤
          ∑ j ∈ Finset.range (n + 1), |w j - J (y j)| := by
      rw [hsup_eq_neg_inf w, hsup_eq_neg_inf (J ∘ y), neg_sub_neg, abs_sub_comm]
      refine (abs_finset_inf'_sub_inf'_le_sum s Finset.nonempty_range_add_one
        (fun j ↦ -w j) (fun j ↦ -J (y j))).trans_eq ?_
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [neg_sub_neg, abs_sub_comm]
    rw [abs_of_nonneg h0wj, abs_of_nonneg h0sum, hwn_eq, hJz_eq n]
    exact (le_abs_self _).trans hsup_le
  obtain ⟨N, hN⟩ := hJz_cauchy (hUnhds 3)
  have h1 : x' (N + 1) - w (N + 1) ∈ U 3 := hUsolid 3 (hwx_mem3 (N + 1)) (by rw [abs_sub_comm])
  have h2 : w (N + 1) - J (z (N + 1)) ∈ U 3 := hwz_mem3 (N + 1)
  have h3 : J (z (N + 1)) - J (z N) ∈ U 3 := hN (Nat.le_succ N) le_rfl
  have h4 : J (z N) - w N ∈ U 3 := hUsolid 3 (hwz_mem3 N) (by rw [abs_sub_comm])
  have h5 : w N - x' N ∈ U 3 := hwx_mem3 N
  have h12 : x' (N + 1) - J (z (N + 1)) ∈ U 1 := by
    have heq : x' (N + 1) - J (z (N + 1)) =
        (x' (N + 1) - w (N + 1)) + (w (N + 1) - J (z (N + 1))) := by abel
    rw [heq]
    exact hVanti (show k₀ + 1 ≤ k₀ + 2 by omega) (hUadd 2 _ h1 _ h2)
  have h45 : J (z N) - x' N ∈ U 2 := by
    have heq : J (z N) - x' N = (J (z N) - w N) + (w N - x' N) := by abel
    rw [heq]
    exact hUadd 2 _ h4 _ h5
  have h345 : J (z (N + 1)) - x' N ∈ U 1 := by
    have heq : J (z (N + 1)) - x' N = (J (z (N + 1)) - J (z N)) + (J (z N) - x' N) := by abel
    rw [heq]
    exact hUadd 1 _ (hVanti (show k₀ + 2 ≤ k₀ + 3 by omega) h3) _ h45
  have hgap_in : x' (N + 1) - x' N ∈ U 0 := by
    have heq : x' (N + 1) - x' N =
        (x' (N + 1) - J (z (N + 1))) + (J (z (N + 1)) - x' N) := by abel
    rw [heq]
    exact hUadd 0 _ h12 _ h345
  exact hx'gap N hgap_in

end MetrizablePermanence

/-! ### Aliprantis's 5-Way Equivalence on Regularity and Order Density -/

section RegularOrderDenseTFAE

private lemma preservesCountableSup_isGLB_zero {X Y : Type*}
    [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X] [Module ℝ X]
    [AddCommGroup Y] [Lattice Y] [IsOrderedAddMonoid Y] [Module ℝ Y]
    {J : X →ₗ[ℝ] Y} (hJ : PreservesCountableSup J)
    {S : Set X} (hSne : S.Nonempty) (hS : S.Countable) (hglb : IsGLB S 0) : IsGLB (J '' S) 0 := by
  have hlub : IsLUB (Neg.neg '' S) 0 := by
    simpa only [neg_zero] using isLUB_neg_iff_isGLB.mpr hglb
  have hJlub := hJ (hSne.image _) (hS.image _) hlub
  have himg : J '' (Neg.neg '' S) = Neg.neg '' (J '' S) := by
    ext y
    simp only [mem_image, exists_exists_and_eq_and, map_neg]
  rw [himg, map_zero, ← neg_zero] at hJlub
  simpa only [neg_zero] using isLUB_neg_iff_isGLB.mp hJlub

/-- **Aliprantis's theorem on regularity and order density in metrizable completions**: for a
first-countable Hausdorff locally solid vector lattice `X` and any topological completion `(Y, J)`,
the following five conditions are equivalent:
1. `X` satisfies property `(A, 0)`.
2. `J(X)` is order dense in `Y`.
3. `J(X)` is a regular sublattice of `Y`.
4. `J` preserves countable suprema.
5. Every `y ∈ Y_+` is the supremum in `Y` of `{z ∈ J(X) : 0 ≤ z ≤ y}`. -/
theorem IsCompletion.tfae_regular_orderDense {X Y : Type*}
    [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X] [Module ℝ X] [TopologicalSpace X]
    [FirstCountableTopology X]
    [AddCommGroup Y] [Lattice Y] [IsOrderedAddMonoid Y] [Module ℝ Y] [PosSMulMono ℝ Y]
    [UniformSpace Y]
    {J : X →ₗ[ℝ] Y} (hcompl : IsCompletion J) :
    List.TFAE
      [ HasPropertyA0 X,
        IsOrderDense (LinearMap.range J),
        IsRegularVectorSublattice (LinearMap.range J),
        PreservesCountableSup J,
        ∀ y : Y, 0 ≤ y → IsLUB {z : Y | z ∈ LinearMap.range J ∧ 0 ≤ z ∧ z ≤ y} y ] := by
  let _ : IsVectorSublattice (LinearMap.range J) := hcompl.isLatticeHom.range_isVectorSublattice
  have : CompleteSpace Y := hcompl.completeSpace
  have : T2Space Y := hcompl.t2Space
  have : IsUniformAddGroup Y := hcompl.isUniformAddGroup
  have : ContinuousSMul ℝ Y := hcompl.continuousSMul
  have : IsLocallySolid Y := hcompl.isLocallySolid
  have : IsArchimedeanLatticeGroup Y := IsLocallySolid.isArchimedeanLatticeGroup
  let _ : TopologicalLattice Y := IsLocallySolid.toTopologicalLattice
  let _ : OrderClosedTopology Y := IsLocallySolid.orderClosedTopology
  tfae_have 2 ↔ 5 := isOrderDense_iff_isLUB_setOf_le
  tfae_have 2 → 3 := fun h ↦ h.isRegularVectorSublattice
  tfae_have 3 → 4 := fun h ↦
    ((isRegularHom_iff_isRegularVectorSublattice_range hcompl.isLatticeHom hcompl.injective).mpr
      h).preservesCountableSup
  tfae_have 4 → 1 := by
    intro hcsup x hx0 hcauchy hdown
    have hJcauchy : IsTopCauchySeq (fun n ↦ J (x n)) := fun U hU ↦ by
      have hpre : J ⁻¹' U ∈ 𝓝 (0 : X) :=
        hcompl.isEmbedding.continuous.continuousAt.preimage_mem_nhds (by
          simpa only [map_zero] using hU)
      obtain ⟨N, hN⟩ := hcauchy hpre
      exact ⟨N, fun m n hm hn ↦ by simpa [map_sub] using hN hm hn⟩
    obtain ⟨y, hy⟩ := CompleteSpace.complete (isTopCauchySeq_iff_cauchySeq.mp hJcauchy)
    have hy0 : 0 ≤ y := (@IsLocallySolid.isClosed_nonneg Y _ _ _ _ _ _).mem_of_tendsto hy
      (Filter.Eventually.of_forall fun n ↦ hcompl.isLatticeHom.nonneg_of_nonneg (hx0 n))
    have hy_le : ∀ n, y ≤ J (x n) := fun n ↦
      le_of_tendsto hy (Filter.eventually_atTop.mpr ⟨n, fun m hm ↦
        hcompl.isLatticeHom.monotone (hdown.1 hm)⟩)
    have hJglb : IsGLB (J '' Set.range x) 0 :=
      preservesCountableSup_isGLB_zero hcsup (Set.range_nonempty x) (Set.countable_range x) hdown.2
    have hy_nonpos : y ≤ 0 := hJglb.2 (by rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩; exact hy_le n)
    have hyeq : y = 0 := le_antisymm hy_nonpos hy0
    rw [hyeq] at hy
    have hJ0 : Tendsto (J ∘ x) atTop (𝓝 (J 0)) := by
      rw [map_zero]
      exact hy
    exact hcompl.isEmbedding.tendsto_nhds_iff.mpr hJ0
  tfae_have 1 → 2 := by
    intro hA0 y hy_pos
    have hy0 : 0 ≤ y := hy_pos.le
    have hmeet_open : IsOpen {w : Y | y ⊓ w ≠ 0} :=
      isOpen_ne.preimage (continuous_const.inf continuous_id)
    have hy_in : y ∈ {w : Y | y ⊓ w ≠ 0} := by simpa using hy_pos.ne'
    obtain ⟨_, hmem, z, hz0, rfl⟩ := mem_closure_iff.mp (hcompl.mem_closure_image_nonneg hy0)
      _ hmeet_open hy_in
    have hmeet_pos : 0 < y ⊓ J z :=
      lt_of_le_of_ne (le_inf hy0 (hcompl.isLatticeHom.nonneg_of_nonneg hz0)) (Ne.symm hmem)
    let v : Y := J z - (y ⊓ J z)
    have hv0 : 0 ≤ v := sub_nonneg.mpr inf_le_right
    have hv_lt : v < J z := sub_lt_self (J z) hmeet_pos
    obtain ⟨u₀, hu₀_up, _, hvu₀, hu₀_lim⟩ :=
      hcompl.exists_antitone_isUpperElement_tendsto hv0
    have hlim_inf : Tendsto (fun k ↦ u₀ k ⊓ J z) atTop (𝓝 v) := by
      have hv_le_Jz : v ≤ J z :=
        sub_le_self (J z) (le_inf hy0 (hcompl.isLatticeHom.nonneg_of_nonneg hz0))
      simpa only [Function.comp_def, inf_eq_left.mpr hv_le_Jz] using
        (continuous_inf.tendsto (v, J z)).comp (hu₀_lim.prodMk_nhds tendsto_const_nhds)
    have hopen_ne : IsOpen {w : Y | w ≠ J z} := isOpen_ne
    obtain ⟨n, hn_ne⟩ := (hlim_inf.eventually_mem (hopen_ne.mem_nhds hv_lt.ne)).exists
    let u : Y := (u₀ n) ⊓ J z
    have hu_up : IsUpperElement J u :=
      (hu₀_up n).inf hcompl.isLatticeHom (IsUpperElement.of_nonneg hz0)
    have hvu : v ≤ u :=
      le_inf (hvu₀ n) (sub_le_self (J z) (le_inf hy0 (hcompl.isLatticeHom.nonneg_of_nonneg hz0)))
    have hu_le : u ≤ J z := inf_le_right
    have hu_lt : u < J z := lt_of_le_of_ne hu_le hn_ne
    obtain ⟨a₀, ha₀_0, ha₀_mono, ha₀_lim⟩ := hu_up
    let a : ℕ → X := fun m ↦ a₀ m ⊓ z
    have ha0 : ∀ m, 0 ≤ a m := fun m ↦ le_inf (ha₀_0 m) hz0
    have ha_mono : Monotone a := fun _ _ hm ↦ inf_le_inf_right z (ha₀_mono hm)
    have ha_le : ∀ m, a m ≤ z := fun m ↦ inf_le_right
    have hJa_lim : Tendsto (fun m ↦ J (a m)) atTop (𝓝 u) := by
      have hinf_eq : u ⊓ J z = u := inf_eq_left.mpr hu_le
      simpa only [Function.comp_def, a, hcompl.isLatticeHom.map_inf, hinf_eq] using
        (continuous_inf.tendsto (u, J z)).comp (ha₀_lim.prodMk_nhds tendsto_const_nhds)
    let b : ℕ → X := fun m ↦ z - a m
    have hb0 : ∀ m, 0 ≤ b m := fun m ↦ sub_nonneg.mpr (ha_le m)
    have hb_anti : Antitone b := fun _ _ hm ↦ sub_le_sub_left (ha_mono hm) z
    have hJb_lim : Tendsto (fun m ↦ J (b m)) atTop (𝓝 (J z - u)) := by
      simpa only [b, map_sub] using tendsto_const_nhds.sub hJa_lim
    have hJcauchy : IsTopCauchySeq (fun m ↦ J (b m)) := isTopCauchySeq_of_tendsto hJb_lim
    have hbcauchy : IsTopCauchySeq b := fun S hS ↦ by
      have hnhds0 : 𝓝 (0 : X) = Filter.comap J (𝓝 (0 : Y)) := by
        simpa only [map_zero] using hcompl.isEmbedding.nhds_eq_comap 0
      rw [hnhds0, Filter.mem_comap] at hS
      obtain ⟨T, hT, hTS⟩ := hS
      obtain ⟨N, hN⟩ := hJcauchy hT
      exact ⟨N, fun m₁ m₂ hm₁ hm₂ ↦ hTS (by simpa [map_sub] using hN hm₁ hm₂)⟩
    have hb_not_lim0 : ¬ Tendsto b atTop (𝓝 0) := fun hb0_lim ↦ by
      have hJb0 : Tendsto (fun m ↦ J (b m)) atTop (𝓝 0) := by
        have hcomp := (hcompl.isEmbedding.continuous.tendsto 0).comp hb0_lim
        simpa only [Function.comp_def, map_zero] using hcomp
      have heq0 : J z - u = 0 := tendsto_nhds_unique hJb_lim hJb0
      exact (sub_pos.mpr hu_lt).ne' heq0
    have hb_not_down : ¬ TendstoDown b 0 := fun hb_down ↦ hb_not_lim0 (hA0 hb0 hbcauchy hb_down)
    have hnot_glb : ¬ IsGLB (Set.range b) 0 := fun hglb ↦ hb_not_down ⟨hb_anti, hglb⟩
    have hlow0 : (0 : X) ∈ lowerBounds (Set.range b) := by
      rintro _ ⟨m, rfl⟩
      exact hb0 m
    have hnot_all : ¬ ∀ w : X, w ∈ lowerBounds (Set.range b) → w ≤ 0 := fun h ↦
      hnot_glb ⟨hlow0, h⟩
    push Not at hnot_all
    obtain ⟨w, hw_low, hw_not⟩ := hnot_all
    let w' : X := w⁺
    have hw'_pos : 0 < w' :=
      lt_of_le_of_ne (posPart_nonneg w) fun h ↦ hw_not ((le_posPart w).trans_eq h.symm)
    have hw'_le : ∀ m, w' ≤ b m := fun m ↦ sup_le (hw_low ⟨m, rfl⟩) (hb0 m)
    have hJw'_pos : 0 < J w' :=
      lt_of_le_of_ne (hcompl.isLatticeHom.nonneg_of_nonneg hw'_pos.le) fun h ↦
        hw'_pos.ne' (hcompl.injective (h.symm.trans (map_zero J).symm))
    have hJw'_le : J w' ≤ J z - u :=
      ge_of_tendsto hJb_lim (Filter.eventually_atTop.mpr ⟨0, fun m _ ↦
        hcompl.isLatticeHom.monotone (hw'_le m)⟩)
    have hJzu_le : J z - u ≤ y := by
      calc J z - u ≤ J z - v := sub_le_sub_left hvu (J z)
        _ = y ⊓ J z := sub_sub_cancel (J z) (y ⊓ J z)
        _ ≤ y := inf_le_left
    exact ⟨J w', ⟨w', rfl⟩, hJw'_pos, hJw'_le.trans hJzu_le⟩
  tfae_finish

end RegularOrderDenseTFAE

/-! ### Non-Vacuity Witnesses -/

section Witnesses

/-- Positive witness: every `t ≥ 0` in `ℝ` is an upper element for `LinearMap.id`. -/
theorem isUpperElement_id_real {t : ℝ} (ht : 0 ≤ t) :
    IsUpperElement (LinearMap.id (R := ℝ) (M := ℝ)) t :=
  IsUpperElement.of_nonneg ht

/-- Positive witness: `UniformSpace.Completion ℝ` has the `σ`-Lebesgue property. -/
theorem isSigmaLebesgue_uniformCompletion_real :
    IsSigmaLebesgue (UniformSpace.Completion ℝ) :=
  (isCompletion_uniformCompletion ℝ).isSigmaLebesgue isLebesgue_real.isSigmaLebesgue

/-- Positive witness: `UniformSpace.Completion ℝ` satisfies property `(B, i)`. -/
theorem hasPropertyBi_uniformCompletion_real :
    HasPropertyBi (UniformSpace.Completion ℝ) :=
  (isCompletion_uniformCompletion ℝ).hasPropertyBi_iff.mp hasPropertyBi_real

/-- Positive witness: `LinearMap.id` on `ℝ` satisfies all five equivalent conditions of
`IsCompletion.tfae_regular_orderDense`. -/
theorem orderDense_top_real_via_tfae :
    IsOrderDense (LinearMap.range (LinearMap.id (R := ℝ) (M := ℝ))) := by
  have h := (isCompletion_id_real).tfae_regular_orderDense
  exact (h.out 1 2).mp isLebesgue_real.hasGeneralizedA0.hasPropertyA0

end Witnesses

end VectorLattice

end PaperLib
