module

public import PaperLib.Geometry.Convex.ConeSubgroup.Pairing
public import Mathlib.Topology.Algebra.Group.Subgroup

import Mathlib.Algebra.Module.ZLattice.Basic

/-!
# Integer-Dual Subgroups, Cartan Classification, and Subgroup Biduality

Duality theory for additive subgroups of finite-dimensional Hausdorff real topological vector spaces
with respect to a continuous perfect pairing `B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ`: integer-dual subgroups
`intDual B G`, annihilators `annihilator B S`, closedness and closure invariance, Cartan's
line-extraction and discrete-lattice structure theorems in `Fin d → ℝ`, the Subgroup Biduality
Theorem `intDual B.flip (intDual B G) = G.topologicalClosure`, hyperplane coset structure, and
open-interval and open-strip avoidance criteria in dimensions `1` and `2`.

## Main declarations

- `PaperLib.ConeSubgroup.intDual`, `PaperLib.ConeSubgroup.annihilator`,
  `PaperLib.ConeSubgroup.singletonIntDual`, `PaperLib.ConeSubgroup.kerPairing`: integer-dual
  subgroups, annihilators, singleton integer duals, and hyperplane kernels, with membership lemmas.
- `PaperLib.ConeSubgroup.intDual_anti`, `PaperLib.ConeSubgroup.intDual_bot`,
  `PaperLib.ConeSubgroup.intDual_top_of_perfect`, `PaperLib.ConeSubgroup.intDual_sup`,
  `PaperLib.ConeSubgroup.intDual_iSup`, `PaperLib.ConeSubgroup.le_intDual_flip_intDual`,
  `PaperLib.ConeSubgroup.intDual_flip_intDual_intDual`, `PaperLib.ConeSubgroup.isClosed_intDual`,
  `PaperLib.ConeSubgroup.intDual_topologicalClosure`,
  `PaperLib.ConeSubgroup.forall_smul_mem_intDual_iff_mem_annihilator`,
  `PaperLib.ConeSubgroup.annihilator_le_intDual`: algebraic, topological, and annihilator
  properties.
- `PaperLib.ConeSubgroup.exists_unit_line_subset_of_not_discrete`,
  `PaperLib.ConeSubgroup.discrete_addSubgroup_exists_linearIndependent_span`,
  `PaperLib.ConeSubgroup.intDual_flip_intDual_eq_topologicalClosure`,
  `PaperLib.ConeSubgroup.intDual_flip_intDual_eq_iff_isClosed`: Cartan line-extraction, discrete
  lattice bases, and the Subgroup Biduality Theorem.
- `PaperLib.ConeSubgroup.le_singletonIntDual_and_disjoint_kerPairing_iff`,
  `PaperLib.ConeSubgroup.dense_singletonIntDual_iff`: cyclic and dense hyperplane coset structures.
- `PaperLib.ConeSubgroup.disjoint_Ioo_iff_intDual_mul`,
  `PaperLib.ConeSubgroup.disjoint_Ioo_prod_Ioi_iff_intDual_dotPairing`: open interval and open strip
  avoidance criteria in dimensions `1` and `2`.
-/

public section

namespace PaperLib.ConeSubgroup

section Definitions

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- The integer-dual subgroup of an additive subgroup `G ≤ V` in `W` with respect to an
`ℝ`-bilinear pairing `B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ`: all `φ : W` such that `B g φ ∈ ℤ` for every
`g ∈ G`. -/
def intDual (B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ) (G : AddSubgroup V) : AddSubgroup W where
  carrier := { φ : W | ∀ g ∈ G, ∃ z : ℤ, B g φ = (z : ℝ) }
  zero_mem' _ _ := ⟨0, by simp⟩
  add_mem' {φ₁ φ₂} h₁ h₂ g hg := by
    obtain ⟨z₁, hz₁⟩ := h₁ g hg
    obtain ⟨z₂, hz₂⟩ := h₂ g hg
    exact ⟨z₁ + z₂, by simp [hz₁, hz₂]⟩
  neg_mem' {φ} h g hg := by
    obtain ⟨z, hz⟩ := h g hg
    exact ⟨-z, by simp [hz]⟩

theorem mem_intDual_iff {B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ} {G : AddSubgroup V} {φ : W} :
    φ ∈ intDual B G ↔ ∀ g ∈ G, ∃ z : ℤ, B g φ = (z : ℝ) := by
  rfl

/-- The annihilator submodule of a subset `G : Set V` in `W` with respect to `B`: all `φ : W`
such that `B g φ = 0` for every `g ∈ G`. -/
def annihilator (B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ) (G : Set V) : Submodule ℝ W where
  carrier := { φ : W | ∀ g ∈ G, B g φ = 0 }
  zero_mem' _ _ := by simp
  add_mem' {φ₁ φ₂} h₁ h₂ g hg := by simp [h₁ g hg, h₂ g hg]
  smul_mem' c {φ} h g hg := by simp [h g hg]

theorem mem_annihilator_iff {B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ} {G : Set V} {φ : W} :
    φ ∈ annihilator B G ↔ ∀ g ∈ G, B g φ = 0 := by
  rfl

/-- The singleton integer dual of `v : V` in `W`, defined as `intDual B (AddSubgroup.zmultiples v)`.
-/
def singletonIntDual (B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ) (v : V) : AddSubgroup W :=
  intDual B (AddSubgroup.zmultiples v)

theorem mem_singletonIntDual_iff {B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ} {v : V} {φ : W} :
    φ ∈ singletonIntDual B v ↔ ∃ z : ℤ, B v φ = (z : ℝ) := by
  simp only [singletonIntDual, mem_intDual_iff, AddSubgroup.mem_zmultiples_iff]
  refine ⟨fun h ↦ h v ⟨1, one_zsmul v⟩, ?_⟩
  rintro ⟨z, hz⟩ _ ⟨k, rfl⟩
  refine ⟨k * z, ?_⟩
  have hlin : B (k • v) φ = (k : ℝ) * B v φ := by
    rw [← Int.cast_smul_eq_zsmul ℝ k v, map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [hlin, hz, Int.cast_mul]

/-- The hyperplane kernel of `v : V` in `W`, defined as `annihilator B {v}`. -/
def kerPairing (B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ) (v : V) : Submodule ℝ W :=
  annihilator B {v}

@[simp]
theorem mem_kerPairing_iff {B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ} {v : V} {φ : W} :
    φ ∈ kerPairing B v ↔ B v φ = 0 := by
  simp [kerPairing, mem_annihilator_iff]

end Definitions

section Properties

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

private theorem eq_zero_of_forall_mul_mem_int {x : ℝ}
    (hx : ∀ t : ℝ, ∃ z : ℤ, t * x = (z : ℝ)) : x = 0 := by
  by_contra hne
  obtain ⟨z, hz⟩ := hx (2 * x)⁻¹
  have hhalf : (z : ℝ) = 1 / 2 := by
    calc (z : ℝ) = (2 * x)⁻¹ * x := hz.symm
      _ = 1 / 2 := by field_simp [hne]
  have h2z : ((2 * z : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
  have h2z' : (2 * z : ℤ) = 1 := Int.cast_injective h2z
  omega

/-- Antitonicity of `intDual`: larger subgroups have smaller integer duals. -/
theorem intDual_anti {B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ} {G₁ G₂ : AddSubgroup V} (h : G₁ ≤ G₂) :
    intDual B G₂ ≤ intDual B G₁ :=
  fun _ hφ g hg ↦ hφ g (h hg)

/-- The integer dual of the trivial subgroup is the whole space. -/
@[simp]
theorem intDual_bot (B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ) : intDual B ⊥ = ⊤ := by
  ext φ
  simp only [mem_intDual_iff, AddSubgroup.mem_bot, forall_eq, map_zero, LinearMap.zero_apply,
    AddSubgroup.mem_top, iff_true]
  exact ⟨0, by simp⟩

/-- The integer dual of the whole space under a continuous perfect pairing is trivial. -/
theorem intDual_top_of_perfect [TopologicalSpace V] [TopologicalSpace W]
    {B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ} (hB : ContinuousPerfectPairing B) :
    intDual B ⊤ = ⊥ := by
  ext φ
  simp only [mem_intDual_iff, AddSubgroup.mem_top, forall_const, AddSubgroup.mem_bot]
  refine ⟨fun h ↦ hB.eq_zero_of_forall_left fun v ↦ eq_zero_of_forall_mul_mem_int fun t ↦ ?_,
    fun h v ↦ ⟨0, by simp [h]⟩⟩
  obtain ⟨z, hz⟩ := h (t • v)
  refine ⟨z, ?_⟩
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul] at hz
  exact hz

/-- The integer dual of a join of two subgroups is the infimum of their integer duals. -/
theorem intDual_sup (B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ) (G₁ G₂ : AddSubgroup V) :
    intDual B (G₁ ⊔ G₂) = intDual B G₁ ⊓ intDual B G₂ := by
  refine le_antisymm (le_inf (intDual_anti le_sup_left) (intDual_anti le_sup_right)) ?_
  intro φ hφ g hg
  rw [AddSubgroup.mem_sup] at hg
  obtain ⟨g₁, hg₁, g₂, hg₂, rfl⟩ := hg
  obtain ⟨z₁, hz₁⟩ := hφ.1 g₁ hg₁
  obtain ⟨z₂, hz₂⟩ := hφ.2 g₂ hg₂
  exact ⟨z₁ + z₂, by simp [hz₁, hz₂]⟩

/-- The integer dual of an arbitrary supremum of subgroups is the infimum of their integer duals.
-/
theorem intDual_iSup {ι : Sort*} (B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ) (G : ι → AddSubgroup V) :
    intDual B (⨆ i, G i) = ⨅ i, intDual B (G i) := by
  refine le_antisymm (le_iInf fun i ↦ intDual_anti (le_iSup G i)) ?_
  intro φ hφ g hg
  refine AddSubgroup.iSup_induction G (C := fun x ↦ ∃ z : ℤ, B x φ = (z : ℝ)) hg
    (fun i x hx ↦ (AddSubgroup.mem_iInf.mp hφ i) x hx) ⟨0, by simp⟩ ?_
  rintro x y ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩
  exact ⟨z₁ + z₂, by simp [hz₁, hz₂]⟩

/-- Canonical embedding `G ≤ intDual B.flip (intDual B G)`. -/
theorem le_intDual_flip_intDual (B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ) (G : AddSubgroup V) :
    G ≤ intDual B.flip (intDual B G) :=
  fun _ hg _ hφ ↦ hφ _ hg

/-- Triple integer-dual identity `intDual B (intDual B.flip (intDual B G)) = intDual B G`. -/
theorem intDual_flip_intDual_intDual (B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ) (G : AddSubgroup V) :
    intDual B (intDual B.flip (intDual B G)) = intDual B G := by
  refine le_antisymm (intDual_anti (le_intDual_flip_intDual B G)) ?_
  have h := le_intDual_flip_intDual B.flip (intDual B G)
  rwa [LinearMap.flip_flip] at h

/-- The integer dual of any additive subgroup under a continuous perfect pairing is closed. -/
theorem isClosed_intDual [TopologicalSpace V] [TopologicalSpace W]
    {B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ} (hB : ContinuousPerfectPairing B) (G : AddSubgroup V) :
    IsClosed (intDual B G : Set W) := by
  have heq : (intDual B G : Set W) =
      ⋂ g ∈ (G : Set V), (fun φ : W ↦ B g φ) ⁻¹' Set.range (Int.cast : ℤ → ℝ) := by
    ext φ
    simp [mem_intDual_iff, eq_comm]
  rw [heq]
  refine isClosed_biInter fun g _ ↦ ?_
  have hcont : Continuous (fun φ : W ↦ B g φ) :=
    hB.continuous_uncurry.comp (continuous_const.prodMk continuous_id)
  exact Int.isClosedEmbedding_coe_real.isClosed_range.preimage hcont

/-- Taking topological closure in `V` does not change the integer dual in `W`. -/
theorem intDual_topologicalClosure [TopologicalSpace V] [IsTopologicalAddGroup V]
    [TopologicalSpace W] {B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ} (hB : ContinuousPerfectPairing B)
    (G : AddSubgroup V) :
    intDual B G.topologicalClosure = intDual B G := by
  refine le_antisymm (intDual_anti G.le_topologicalClosure) ?_
  intro φ hφ g hg
  have hcont : Continuous (fun v : V ↦ B v φ) :=
    hB.continuous_uncurry.comp (continuous_id.prodMk continuous_const)
  have hcl : IsClosed ((fun v : V ↦ B v φ) ⁻¹' Set.range (Int.cast : ℤ → ℝ)) :=
    Int.isClosedEmbedding_coe_real.isClosed_range.preimage hcont
  have hsub : (G : Set V) ⊆ (fun v : V ↦ B v φ) ⁻¹' Set.range (Int.cast : ℤ → ℝ) := by
    intro x hx
    obtain ⟨z, hz⟩ := hφ x hx
    exact ⟨z, hz.symm⟩
  have hmem : g ∈ (fun v : V ↦ B v φ) ⁻¹' Set.range (Int.cast : ℤ → ℝ) :=
    closure_minimal hsub hcl hg
  obtain ⟨z, hz⟩ := hmem
  exact ⟨z, hz.symm⟩

/-- A real line `ℝ • φ` lies in `intDual B G` if and only if `φ` annihilates `G`. -/
theorem forall_smul_mem_intDual_iff_mem_annihilator (B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ)
    (G : AddSubgroup V) (φ : W) :
    (∀ t : ℝ, t • φ ∈ intDual B G) ↔ φ ∈ annihilator B (G : Set V) := by
  refine ⟨fun h g hg ↦ eq_zero_of_forall_mul_mem_int fun t ↦ ?_,
    fun h t g hg ↦ ⟨0, by simp [h g hg]⟩⟩
  obtain ⟨z, hz⟩ := h t g hg
  refine ⟨z, ?_⟩
  rw [map_smul] at hz
  exact hz

/-- Every element of `annihilator B (G : Set V)` belongs to `intDual B G`. -/
theorem annihilator_le_intDual (B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ) (G : AddSubgroup V) :
    (annihilator B (G : Set V)).toAddSubgroup ≤ intDual B G :=
  fun _ hφ g hg ↦ ⟨0, by simp [hφ g hg]⟩

end Properties

section Biduality

/-- **Cartan's line-extraction lemma**: any closed non-discrete additive subgroup `H ≤ Fin d → ℝ`
contains a full real line `ℝ • u` spanned by a unit vector `u` (`‖u‖ = 1`). -/
theorem exists_unit_line_subset_of_not_discrete {d : ℕ} (H : AddSubgroup (Fin d → ℝ))
    (hH : IsClosed (H : Set (Fin d → ℝ)))
    (hnd : ∀ ε > 0, ∃ h ∈ H, h ≠ 0 ∧ ‖h‖ < ε) :
    ∃ u : Fin d → ℝ, ‖u‖ = 1 ∧ ∀ t : ℝ, t • u ∈ H := by
  choose h hhH hh0 hhnorm using fun n : ℕ ↦
    hnd (1 / ((n : ℝ) + 1)) (by positivity)
  let useq : ℕ → Fin d → ℝ := fun n ↦ (‖h n‖)⁻¹ • h n
  have hunorm : ∀ n : ℕ, ‖useq n‖ = 1 := fun n ↦ by
    have hn : 0 < ‖h n‖ := norm_pos_iff.mpr (hh0 n)
    simp [useq, norm_smul, inv_mul_cancel₀ hn.ne']
  have husphere : ∀ n : ℕ, useq n ∈ Metric.sphere (0 : Fin d → ℝ) 1 := fun n ↦ by
    simp [hunorm n]
  obtain ⟨u, hu_mem, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_sphere (0 : Fin d → ℝ) 1).tendsto_subseq husphere
  refine ⟨u, by simpa using hu_mem, fun t ↦ ?_⟩
  let seq : ℕ → Fin d → ℝ := fun k ↦ ⌊t / ‖h (φ k)‖⌋ • h (φ k)
  have hseqH : ∀ k : ℕ, seq k ∈ H := fun k ↦ H.zsmul_mem (hhH (φ k)) _
  have hlim : Filter.Tendsto seq Filter.atTop (nhds (t • u)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbound : ∀ k : ℕ, ‖seq k - t • u‖ ≤
        1 / ((φ k : ℝ) + 1) + |t| * ‖useq (φ k) - u‖ := fun k ↦ by
      set rk := ‖h (φ k)‖
      have hrk : 0 < rk := norm_pos_iff.mpr (hh0 (φ k))
      set mk := ⌊t / rk⌋
      have hhk : h (φ k) = rk • useq (φ k) := by
        simp [useq, rk, smul_smul, mul_inv_cancel₀ hrk.ne']
      have hseqk : seq k = ((mk : ℝ) * rk) • useq (φ k) := by
        calc seq k = (mk : ℝ) • h (φ k) := (Int.cast_smul_eq_zsmul ℝ mk (h (φ k))).symm
          _ = ((mk : ℝ) * rk) • useq (φ k) := by rw [hhk, smul_smul]
      have hsplit : seq k - t • u =
          ((mk : ℝ) * rk - t) • useq (φ k) + t • (useq (φ k) - u) := by
        rw [hseqk, sub_smul, smul_sub]
        abel
      have hfl1 : (mk : ℝ) * rk ≤ t := (le_div_iff₀ hrk).mp (Int.floor_le (t / rk))
      have hfl2 : t < ((mk : ℝ) + 1) * rk :=
        (div_lt_iff₀ hrk).mp (Int.lt_floor_add_one (t / rk))
      have habs : |(mk : ℝ) * rk - t| ≤ 1 / ((φ k : ℝ) + 1) := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hfl1)]
        linarith [hhnorm (φ k)]
      calc ‖seq k - t • u‖
          ≤ ‖((mk : ℝ) * rk - t) • useq (φ k)‖ + ‖t • (useq (φ k) - u)‖ := by
            rw [hsplit]; exact norm_add_le _ _
        _ = |(mk : ℝ) * rk - t| * ‖useq (φ k)‖ + |t| * ‖useq (φ k) - u‖ := by
            simp [norm_smul]
        _ ≤ 1 / ((φ k : ℝ) + 1) + |t| * ‖useq (φ k) - u‖ := by
            rw [hunorm (φ k), mul_one]
            linarith
    have hinv : Filter.Tendsto (fun k : ℕ ↦ 1 / ((φ k : ℝ) + 1)) Filter.atTop (nhds 0) := by
      have hφ_top : Filter.Tendsto (fun k : ℕ ↦ (φ k : ℝ) + 1) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_add_const_right Filter.atTop 1
          (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop)
      exact tendsto_const_nhds.div_atTop hφ_top
    have hu_zero : Filter.Tendsto (fun k : ℕ ↦ |t| * ‖useq (φ k) - u‖) Filter.atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul (tendsto_iff_norm_sub_tendsto_zero.mp hφ_lim)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hinv.add hu_zero) (fun k ↦ norm_nonneg _) hbound
  exact hH.mem_of_tendsto hlim (Filter.Eventually.of_forall hseqH)

/-- Every discrete additive subgroup `Γ ≤ Fin d → ℝ` is generated over `ℤ` by an `ℝ`-linearly
independent family `v : Fin r → (Fin d → ℝ)`. -/
theorem discrete_addSubgroup_exists_linearIndependent_span {d : ℕ}
    (Γ : AddSubgroup (Fin d → ℝ))
    (hΓ : ∃ ε > 0, ∀ g ∈ Γ, ‖g‖ < ε → g = 0) :
    ∃ (r : ℕ) (v : Fin r → (Fin d → ℝ)),
      LinearIndependent ℝ v ∧
      (Γ : Set (Fin d → ℝ)) = Set.range (fun c : Fin r → ℤ ↦ ∑ i, (c i : ℝ) • v i) := by
  classical
  obtain ⟨ε, hε, hdisc⟩ := hΓ
  let L : Submodule ℤ (Fin d → ℝ) := Γ.toIntSubmodule
  have hL_coe : (L : Set (Fin d → ℝ)) = (Γ : Set (Fin d → ℝ)) := rfl
  have hL_disc : DiscreteTopology L := by
    rw [discreteTopology_iff_isOpen_singleton_zero]
    have hball : Metric.ball (0 : L) ε = {0} := by
      ext y
      simp only [Metric.mem_ball, dist_zero_right, Set.mem_singleton_iff]
      refine ⟨fun hy ↦ ?_, fun hy ↦ by simp [hy, hε]⟩
      exact Subtype.ext (hdisc y.1 y.2 hy)
    rw [← hball]
    exact Metric.isOpen_ball
  let F : Submodule ℝ (Fin d → ℝ) := Submodule.span ℝ (L : Set (Fin d → ℝ))
  let L₀ : Submodule ℤ F := L.comap (F.subtype.restrictScalars ℤ)
  have h_img : (F.subtype '' (L₀ : Set F)) = (L : Set (Fin d → ℝ)) := by
    ext x
    simp only [Set.mem_image, SetLike.mem_coe, Submodule.mem_comap, LinearMap.coe_restrictScalars,
      Submodule.coe_subtype, L₀]
    refine ⟨?_, fun hx ↦ ⟨⟨x, Submodule.subset_span hx⟩, hx, rfl⟩⟩
    rintro ⟨y, hy, rfl⟩
    exact hy
  have hL₀_disc : DiscreteTopology L₀ :=
    DiscreteTopology.preimage_of_continuous_injective (L : Set (Fin d → ℝ))
      F.subtype.continuous_of_finiteDimensional (Submodule.injective_subtype F)
  have hL₀_lat : IsZLattice ℝ L₀ := ⟨by
    apply Submodule.map_injective_of_injective (Submodule.injective_subtype F)
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype]
    exact congrArg (Submodule.span ℝ) h_img⟩
  have hfin : Module.Finite ℤ L₀ := ZLattice.module_finite ℝ L₀
  have hfree : Module.Free ℤ L₀ := ZLattice.module_free ℝ L₀
  let b₀ := Module.Free.chooseBasis ℤ L₀
  let r : ℕ := Module.finrank ℝ F
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ L₀) = Fintype.card (Fin r) := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ L₀, Fintype.card_fin]
  let e : Module.Free.ChooseBasisIndex ℤ L₀ ≃ Fin r := Fintype.equivOfCardEq hcard
  let b : Module.Basis (Fin r) ℤ L₀ := b₀.reindex e
  let bR : Module.Basis (Fin r) ℝ F := b.ofZLatticeBasis ℝ L₀
  let v : Fin r → (Fin d → ℝ) := fun i ↦ (bR i : Fin d → ℝ)
  refine ⟨r, v, bR.linearIndependent.map' F.subtype (Submodule.ker_subtype F), ?_⟩
  have hspan_v : Submodule.span ℤ (Set.range v) = L := by
    have h1 : Submodule.span ℤ (Set.range bR) = L₀ := b.ofZLatticeBasis_span ℝ
    have h2 : Submodule.map (F.subtype.restrictScalars ℤ) (Submodule.span ℤ (Set.range bR)) =
        Submodule.map (F.subtype.restrictScalars ℤ) L₀ := congrArg _ h1
    rw [Submodule.map_span] at h2
    have hrng : (F.subtype.restrictScalars ℤ) '' Set.range bR = Set.range v := by
      ext x; simp [v]
    rw [hrng] at h2
    rw [h2]
    ext x
    simp only [Submodule.mem_map, LinearMap.coe_restrictScalars, Submodule.coe_subtype]
    simpa [Set.mem_image] using Set.ext_iff.mp h_img x
  rw [← hL_coe, ← hspan_v]
  ext x
  simp only [SetLike.mem_coe, Set.mem_range]
  rw [Finsupp.mem_span_range_iff_exists_finsupp]
  refine ⟨?_, ?_⟩
  · rintro ⟨c, rfl⟩
    refine ⟨fun i ↦ c i, ?_⟩
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact Int.cast_smul_eq_zsmul ℝ (c i) (v i)
  · rintro ⟨c, rfl⟩
    refine ⟨Finsupp.equivFunOnFinite.symm c, ?_⟩
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Int.cast_smul_eq_zsmul ℝ]

private theorem intDual_flip_intDual_eq_of_isClosed_fin :
    ∀ (d : ℕ) {B : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) →ₗ[ℝ] ℝ},
      ContinuousPerfectPairing B →
      ∀ (H : AddSubgroup (Fin d → ℝ)), IsClosed (H : Set (Fin d → ℝ)) →
        intDual B.flip (intDual B H) = H
  | 0, _, _, H, _ => by
    refine le_antisymm (fun x _ ↦ ?_) (le_intDual_flip_intDual _ H)
    have hx : x = 0 := Subsingleton.elim x 0
    rw [hx]
    exact H.zero_mem
  | d + 1, B, hB, H, hH => by
    refine le_antisymm ?_ (le_intDual_flip_intDual B H)
    by_cases hdisc : ∃ ε > 0, ∀ h ∈ H, ‖h‖ < ε → h = 0
    · obtain ⟨r, v, hv, hspan⟩ := discrete_addSubgroup_exists_linearIndependent_span H hdisc
      let bExt := Module.Basis.sumExtend hv
      have : Finite (Fin r ⊕ Module.Basis.sumExtendIndex hv) :=
        Module.Finite.finite_basis bExt
      have : Fintype (Fin r ⊕ Module.Basis.sumExtendIndex hv) := Fintype.ofFinite _
      have hs_card :
          Fintype.card (Fin r ⊕ Module.Basis.sumExtendIndex hv) =
            Fintype.card (Fin (d + 1)) := by
        rw [← Module.finrank_eq_card_basis bExt, Module.finrank_fintype_fun_eq_card]
      let eIdx : (Fin r ⊕ Module.Basis.sumExtendIndex hv) ≃ Fin (d + 1) :=
        Fintype.equivOfCardEq hs_card
      let b : Module.Basis (Fin (d + 1)) ℝ (Fin (d + 1) → ℝ) := bExt.reindex eIdx
      let ι : Fin r → Fin (d + 1) := fun i ↦ eIdx (Sum.inl i)
      have hι_inj : Function.Injective ι := fun i j hij ↦
        Sum.inl.inj (eIdx.injective hij)
      have hbι : ∀ i : Fin r, b (ι i) = v i := fun i ↦ by
        simp only [b, ι, bExt, Module.Basis.reindex_apply, Equiv.symm_apply_apply,
          Module.Basis.sumExtend, Module.Basis.coe_extend, Equiv.Set.sumDiffSubset]
        rfl
      let w : Fin (d + 1) → (Fin (d + 1) → ℝ) := fun j ↦ hB.toDualRight.symm (b.dualBasis j)
      have hbw : ∀ k j : Fin (d + 1), B (b k) (w j) = if k = j then 1 else 0 := fun k j ↦ by
        have h1 : B (b k) (w j) = hB.toDualRight (w j) (b k) := (hB.toDualRight_apply _ _).symm
        rw [h1]
        simp [w, Finsupp.single_apply]
      have hw_mem : ∀ i : Fin r, w (ι i) ∈ intDual B H := fun i h hh ↦ by
        have hh' : h ∈ (H : Set (Fin (d + 1) → ℝ)) := hh
        rw [hspan, Set.mem_range] at hh'
        obtain ⟨c, rfl⟩ := hh'
        refine ⟨c i, ?_⟩
        simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
          ← hbι, hbw, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_eq_single i]
        · simp
        · intro m _ hm
          exact ite_eq_right_iff.mpr fun h' ↦ absurd (hι_inj h') hm
        · intro hi
          exact absurd (Finset.mem_univ i) hi
      have hw_ann : ∀ (j : Fin (d + 1)), (∀ i : Fin r, ι i ≠ j) →
          ∀ (t : ℝ), t • w j ∈ intDual B H := fun j hj t h hh ↦ by
        have hh' : h ∈ (H : Set (Fin (d + 1) → ℝ)) := hh
        rw [hspan, Set.mem_range] at hh'
        obtain ⟨c, rfl⟩ := hh'
        refine ⟨0, ?_⟩
        simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
          ← hbι, hbw, mul_ite, mul_one, mul_zero, Int.cast_zero]
        have hzero : ∀ m ∈ (Finset.univ : Finset (Fin r)),
            (if ι m = j then (c m : ℝ) else 0) = 0 := fun m _ ↦
          ite_eq_right_iff.mpr fun h' ↦ absurd h' (hj m)
        rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero, mul_zero]
      intro x hx
      have hx_repr : x = ∑ j : Fin (d + 1), b.repr x j • b j := (b.sum_repr x).symm
      have hcoord_zero : ∀ j : Fin (d + 1), (∀ i : Fin r, ι i ≠ j) → b.repr x j = 0 :=
        fun j hj ↦ eq_zero_of_forall_mul_mem_int fun t ↦ by
          obtain ⟨z, hz⟩ := hx (t • w j) (hw_ann j hj t)
          refine ⟨z, ?_⟩
          have hcalc : B x (t • w j) = t * b.repr x j := by
            conv_lhs => rw [hx_repr]
            simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
              hbw, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, reduceIte]
          rw [← hcalc]
          simpa using hz
      have hcoord_int : ∀ i : Fin r, ∃ z : ℤ, b.repr x (ι i) = (z : ℝ) := fun i ↦ by
        obtain ⟨z, hz⟩ := hx (w (ι i)) (hw_mem i)
        refine ⟨z, ?_⟩
        have hcalc : B x (w (ι i)) = b.repr x (ι i) := by
          conv_lhs => rw [hx_repr]
          simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
            hbw, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, reduceIte]
        rw [← hcalc]
        simpa using hz
      choose c hc using hcoord_int
      have hx_eq : x = ∑ i : Fin r, (c i : ℝ) • v i := by
        calc x = ∑ j : Fin (d + 1), b.repr x j • b j := hx_repr
          _ = ∑ j ∈ Finset.univ.image ι, b.repr x j • b j := by
              symm
              refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj_not ↦ ?_
              have hj' : ∀ i : Fin r, ι i ≠ j := fun i hi ↦
                hj_not (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
              rw [hcoord_zero j hj', zero_smul]
          _ = ∑ i : Fin r, b.repr x (ι i) • b (ι i) :=
              Finset.sum_image (fun i _ j _ hij ↦ hι_inj hij)
          _ = ∑ i : Fin r, (c i : ℝ) • v i :=
              Finset.sum_congr rfl fun i _ ↦ by rw [hc i, hbι i]
      have hx_mem : x ∈ (H : Set (Fin (d + 1) → ℝ)) := by
        rw [hspan]
        exact ⟨c, hx_eq.symm⟩
      exact hx_mem
    · push Not at hdisc
      have hnd : ∀ ε > 0, ∃ h ∈ H, h ≠ 0 ∧ ‖h‖ < ε := fun ε hε ↦ by
        obtain ⟨h, hhH, hhnorm, hh0⟩ := hdisc ε hε
        exact ⟨h, hhH, hh0, hhnorm⟩
      obtain ⟨u, hunorm, huH⟩ := exists_unit_line_subset_of_not_discrete H hH hnd
      have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by simp [hunorm])
      have hBu_ne : B u ≠ 0 := fun h ↦ hu_ne (hB.bijective_left.1 (h.trans (map_zero B).symm))
      have hex_w₀ : ∃ w₀', B u w₀' ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hBu_ne (LinearMap.ext hall)
      obtain ⟨w₀', hw₀'⟩ := hex_w₀
      let w₀ : Fin (d + 1) → ℝ := (B u w₀')⁻¹ • w₀'
      have hBuw₀ : B u w₀ = 1 := by
        simp [w₀, map_smul, inv_mul_cancel₀ hw₀']
      let U : Submodule ℝ (Fin (d + 1) → ℝ) := kerPairing B u
      let U' : Submodule ℝ (Fin (d + 1) → ℝ) := kerPairing B.flip w₀
      have hU_dim : Module.finrank ℝ U = d := by
        have hker : LinearMap.ker (B u) = U := by
          ext y; simp [U]
        have hrng : LinearMap.range (B u) = ⊤ := by
          rw [Submodule.eq_top_iff']
          intro r
          refine ⟨r • w₀, ?_⟩
          simp [map_smul, hBuw₀]
        have h1 := LinearMap.finrank_range_add_finrank_ker (B u)
        rw [hrng, finrank_top, Module.finrank_self, hker,
          Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h1
        omega
      have hU'_dim : Module.finrank ℝ U' = d := by
        have hker : LinearMap.ker (B.flip w₀) = U' := by
          ext y; simp [U']
        have hrng : LinearMap.range (B.flip w₀) = ⊤ := by
          rw [Submodule.eq_top_iff']
          intro r
          refine ⟨r • u, ?_⟩
          simp [map_smul, hBuw₀]
        have h1 := LinearMap.finrank_range_add_finrank_ker (B.flip w₀)
        rw [hrng, finrank_top, Module.finrank_self, hker,
          Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h1
        omega
      let eU : (Fin d → ℝ) ≃L[ℝ] U :=
        (Module.finBasisOfFinrankEq ℝ U hU_dim).equivFun.symm.toContinuousLinearEquiv
      let eU' : (Fin d → ℝ) ≃L[ℝ] U' :=
        (Module.finBasisOfFinrankEq ℝ U' hU'_dim).equivFun.symm.toContinuousLinearEquiv
      let iU : (Fin d → ℝ) →ₗ[ℝ] (Fin (d + 1) → ℝ) := U.subtype ∘ₗ eU.toLinearMap
      let iU' : (Fin d → ℝ) →ₗ[ℝ] (Fin (d + 1) → ℝ) := U'.subtype ∘ₗ eU'.toLinearMap
      have hiU_mem : ∀ y₀ : Fin d → ℝ, B u (iU y₀) = 0 := fun y₀ ↦
        (mem_kerPairing_iff (B := B) (v := u)).mp (eU y₀).2
      have hiU'_mem : ∀ x₀ : Fin d → ℝ, B (iU' x₀) w₀ = 0 := fun x₀ ↦
        (mem_kerPairing_iff (B := B.flip) (v := w₀)).mp (eU' x₀).2
      let B_U : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) →ₗ[ℝ] ℝ := B.compl₁₂ iU' iU
      have hBU_perf : ContinuousPerfectPairing B_U := by
        have hiU_cont : Continuous iU :=
          U.subtype.continuous_of_finiteDimensional.comp eU.continuous
        have hiU'_cont : Continuous iU' :=
          U'.subtype.continuous_of_finiteDimensional.comp eU'.continuous
        have hinjL : Function.Injective B_U := by
          rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
          intro x₀ hx₀
          have hx₀' : ∀ y : Fin (d + 1) → ℝ, B (iU' x₀) y = 0 := fun y ↦ by
            let y' : U := ⟨y - B u y • w₀, by
              simp [U, map_sub, map_smul, hBuw₀]⟩
            have hy_decomp : y = B u y • w₀ + iU (eU.symm y') := by
              have h1 : iU (eU.symm y') = (y' : Fin (d + 1) → ℝ) := by
                simp [iU]
              rw [h1]
              simp [y']
            rw [hy_decomp]
            simp only [map_add, map_smul, smul_eq_mul, hiU'_mem x₀, mul_zero, zero_add]
            exact LinearMap.congr_fun hx₀ (eU.symm y')
          have h0 : iU' x₀ = 0 := hB.eq_zero_of_forall_right hx₀'
          have h0' : eU' x₀ = 0 := Subtype.ext h0
          exact eU'.injective (h0'.trans (map_zero eU').symm)
        have hinjR : Function.Injective B_U.flip := by
          rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
          intro y₀ hy₀
          have hy₀' : ∀ x : Fin (d + 1) → ℝ, B x (iU y₀) = 0 := fun x ↦ by
            let x' : U' := ⟨x - B x w₀ • u, by
              simp [U', map_sub, map_smul, hBuw₀]⟩
            have hx_decomp : x = B x w₀ • u + iU' (eU'.symm x') := by
              have h1 : iU' (eU'.symm x') = (x' : Fin (d + 1) → ℝ) := by
                simp [iU']
              rw [h1]
              simp [x']
            rw [hx_decomp]
            simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
              smul_eq_mul, hiU_mem y₀, mul_zero, zero_add]
            exact LinearMap.congr_fun hy₀ (eU'.symm x')
          have h0 : iU y₀ = 0 := hB.eq_zero_of_forall_left hy₀'
          have h0' : eU y₀ = 0 := Subtype.ext h0
          exact eU.injective (h0'.trans (map_zero eU).symm)
        have hcont_eq :
            (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ B_U p.1 p.2) =
              (fun p : (Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ) ↦ B p.1 p.2) ∘
                (fun p ↦ (iU' p.1, iU p.2)) := rfl
        refine
          { continuous_uncurry := by
              rw [hcont_eq]
              exact hB.continuous_uncurry.comp
                ((hiU'_cont.comp continuous_fst).prodMk (hiU_cont.comp continuous_snd))
            bijective_left := ⟨hinjL, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
              (by simp [Subspace.dual_finrank_eq])).mp hinjL⟩
            bijective_right := ⟨hinjR, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
              (by simp [Subspace.dual_finrank_eq])).mp hinjR⟩ }
      let H' : AddSubgroup (Fin d → ℝ) := H.comap iU'.toAddMonoidHom
      have hH'_closed : IsClosed (H' : Set (Fin d → ℝ)) :=
        hH.preimage (U'.subtype.continuous_of_finiteDimensional.comp eU'.continuous)
      have hIH := intDual_flip_intDual_eq_of_isClosed_fin d hBU_perf H' hH'_closed
      intro x hx
      let x' : U' := ⟨x - B x w₀ • u, by simp [U', map_sub, map_smul, hBuw₀]⟩
      let x₀ : Fin d → ℝ := eU'.symm x'
      have hx_decomp : x = B x w₀ • u + iU' x₀ := by
        have h1 : iU' x₀ = (x' : Fin (d + 1) → ℝ) := by simp [iU', x₀]
        rw [h1]
        simp [x']
      suffices hx₀ : x₀ ∈ H' by
        rw [hx_decomp]
        exact H.add_mem (huH (B x w₀)) hx₀
      rw [← hIH]
      intro y₀ hy₀
      have hiy_mem : iU y₀ ∈ intDual B H := fun h hh ↦ by
        let h' : U' := ⟨h - B h w₀ • u, by simp [U', map_sub, map_smul, hBuw₀]⟩
        let h₀ : Fin d → ℝ := eU'.symm h'
        have hh_decomp : h = B h w₀ • u + iU' h₀ := by
          have h1 : iU' h₀ = (h' : Fin (d + 1) → ℝ) := by simp [iU', h₀]
          rw [h1]
          simp [h']
        have hh₀H' : h₀ ∈ H' := by
          change iU' h₀ ∈ H
          have hsub : iU' h₀ = h - B h w₀ • u := by
            have h1 : iU' h₀ = (h' : Fin (d + 1) → ℝ) := by simp [iU', h₀]
            rw [h1]
          rw [hsub]
          exact H.sub_mem hh (huH (B h w₀))
        obtain ⟨z, hz⟩ := hy₀ h₀ hh₀H'
        refine ⟨z, ?_⟩
        rw [hh_decomp]
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
          smul_eq_mul, hiU_mem y₀, mul_zero, zero_add]
        exact hz
      obtain ⟨z, hz⟩ := hx (iU y₀) hiy_mem
      refine ⟨z, ?_⟩
      have hcalc : B x (iU y₀) = B_U x₀ y₀ := by
        conv_lhs => rw [hx_decomp]
        simp [B_U, map_add, map_smul, hiU_mem y₀]
      simp only [LinearMap.flip_apply, hcalc] at hz ⊢
      exact hz

/-- **Subgroup Biduality Theorem**: for any continuous perfect pairing `B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ`
between finite-dimensional Hausdorff real topological vector spaces and any additive subgroup
`G ≤ V`, the double integer dual equals the topological closure of `G`. -/
theorem intDual_flip_intDual_eq_topologicalClosure
    {V W : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    [IsTopologicalAddGroup W] [ContinuousSMul ℝ W] [T2Space W]
    {B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ} (hB : ContinuousPerfectPairing B) (G : AddSubgroup V) :
    intDual B.flip (intDual B G) = G.topologicalClosure := by
  rw [← intDual_topologicalClosure hB G]
  obtain ⟨eV, eW, heVW⟩ := hB.exists_dualBasis_continuousLinearEquiv
  let d := Module.finrank ℝ V
  let H : AddSubgroup (Fin d → ℝ) :=
    G.topologicalClosure.comap eV.toLinearEquiv.toAddMonoidHom
  have hH_closed : IsClosed (H : Set (Fin d → ℝ)) :=
    isClosed_closure.preimage eV.continuous
  have h_dual_map : ∀ φ : W, φ ∈ intDual B G.topologicalClosure ↔
      eW.symm φ ∈ intDual (dotPairing d) H := fun φ ↦ by
    refine ⟨fun hφ x hx ↦ ?_, fun hφ g hg ↦ ?_⟩
    · obtain ⟨z, hz⟩ := hφ (eV x) hx
      refine ⟨z, ?_⟩
      have h1 : B (eV x) (eW (eW.symm φ)) = dotPairing d x (eW.symm φ) := by
        rw [dotPairing_apply]; exact heVW x (eW.symm φ)
      rw [eW.apply_symm_apply] at h1
      rw [← h1]
      exact hz
    · obtain ⟨z, hz⟩ := hφ (eV.symm g) (by
        change eV (eV.symm g) ∈ G.topologicalClosure
        simpa using hg)
      refine ⟨z, ?_⟩
      have h1 : B (eV (eV.symm g)) (eW (eW.symm φ)) =
          dotPairing d (eV.symm g) (eW.symm φ) := by
        rw [dotPairing_apply]; exact heVW (eV.symm g) (eW.symm φ)
      rw [eV.apply_symm_apply, eW.apply_symm_apply] at h1
      rw [h1]
      exact hz
  have hIH := intDual_flip_intDual_eq_of_isClosed_fin d
    (continuousPerfectPairing_dotPairing d) H hH_closed
  ext v
  refine ⟨fun hv ↦ ?_, fun hv ↦ le_intDual_flip_intDual B G.topologicalClosure hv⟩
  have heVv : eV.symm v ∈ intDual (dotPairing d).flip (intDual (dotPairing d) H) := by
    intro y hy
    obtain ⟨z, hz⟩ := hv (eW y) ((h_dual_map (eW y)).mpr (by simpa using hy))
    refine ⟨z, ?_⟩
    have h1 : B (eV (eV.symm v)) (eW y) = dotPairing d (eV.symm v) y := by
      rw [dotPairing_apply]; exact heVW (eV.symm v) y
    rw [eV.apply_symm_apply] at h1
    simpa [← h1] using hz
  rw [hIH] at heVv
  change eV (eV.symm v) ∈ G.topologicalClosure at heVv
  rwa [eV.apply_symm_apply] at heVv

/-- An additive subgroup `G ≤ V` equals its double integer dual `intDual B.flip (intDual B G)`
if and only if `G` is closed in `V`. -/
theorem intDual_flip_intDual_eq_iff_isClosed
    {V W : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    [IsTopologicalAddGroup W] [ContinuousSMul ℝ W] [T2Space W]
    {B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ} (hB : ContinuousPerfectPairing B) (G : AddSubgroup V) :
    intDual B.flip (intDual B G) = G ↔ IsClosed (G : Set V) := by
  rw [intDual_flip_intDual_eq_topologicalClosure hB G]
  refine ⟨fun h ↦ h ▸ G.isClosed_topologicalClosure, fun h ↦ ?_⟩
  ext x
  change x ∈ closure (G : Set V) ↔ x ∈ G
  rw [h.closure_eq]
  rfl

end Biduality

section HyperplaneCosets

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- An additive subgroup `G ≤ V` lies inside `singletonIntDual B.flip φ` and meets
`kerPairing B.flip φ` trivially if and only if either `G = ⊥` or `G = AddSubgroup.zmultiples v`
for some `v : V` with `B v φ ∈ ℤ_{>0}`. -/
theorem le_singletonIntDual_and_disjoint_kerPairing_iff
    (B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ) (G : AddSubgroup V) (φ : W) :
    (G ≤ singletonIntDual B.flip φ ∧
      (G : Set V) ∩ (kerPairing B.flip φ : Set V) = {0}) ↔
    G = ⊥ ∨ ∃ v : V, 0 < B v φ ∧ (∃ z : ℤ, B v φ = (z : ℝ)) ∧
      G = AddSubgroup.zmultiples v := by
  classical
  refine ⟨?_, ?_⟩
  · rintro ⟨hG, hker⟩
    by_cases hGbot : G = ⊥
    · exact Or.inl hGbot
    · right
      have hex_ne : ∃ g₀ ∈ G, g₀ ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hGbot (eq_bot_iff.mpr fun x hx ↦ AddSubgroup.mem_bot.mpr (hall x hx))
      obtain ⟨g₀, hg₀G, hg₀0⟩ := hex_ne
      let P : ℕ → Prop := fun n ↦ 0 < n ∧ ∃ g ∈ G, B g φ = (n : ℝ)
      have hP_ex : ∃ n, P n := by
        obtain ⟨z₀, hz₀⟩ := mem_singletonIntDual_iff.mp (hG hg₀G)
        simp only [LinearMap.flip_apply] at hz₀
        have hz₀_ne : z₀ ≠ 0 := by
          intro h0
          have hg₀_ker : g₀ ∈ (G : Set V) ∩ (kerPairing B.flip φ : Set V) :=
            ⟨hg₀G, by simp [hz₀, h0]⟩
          rw [hker, Set.mem_singleton_iff] at hg₀_ker
          exact hg₀0 hg₀_ker
        rcases lt_trichotomy z₀ 0 with hz₀_neg | rfl | hz₀_pos
        · refine ⟨(-z₀).toNat, ?_, -g₀, G.neg_mem hg₀G, ?_⟩
          · omega
          · have hcast : ((-z₀).toNat : ℤ) = -z₀ := Int.toNat_of_nonneg (by omega)
            rw [← Int.cast_natCast, hcast, Int.cast_neg]
            simp [hz₀]
        · exact absurd rfl hz₀_ne
        · refine ⟨z₀.toNat, ?_, g₀, hg₀G, ?_⟩
          · omega
          · have hcast : (z₀.toNat : ℤ) = z₀ := Int.toNat_of_nonneg (by omega)
            rw [← Int.cast_natCast, hcast]
            exact hz₀
      let q : ℕ := Nat.find hP_ex
      have hq_spec : P q := Nat.find_spec hP_ex
      obtain ⟨hq_pos, v, hvG, hv_val⟩ := hq_spec
      refine ⟨v, by rw [hv_val]; exact Nat.cast_pos.mpr hq_pos,
        ⟨(q : ℤ), by simpa using hv_val⟩, ?_⟩
      refine le_antisymm ?_ (AddSubgroup.zmultiples_le.mpr hvG)
      intro g hgG
      obtain ⟨z, hz⟩ := mem_singletonIntDual_iff.mp (hG hgG)
      simp only [LinearMap.flip_apply] at hz
      let k : ℤ := z / (q : ℤ)
      let r : ℤ := z % (q : ℤ)
      have hzq : z = (q : ℤ) * k + r := (Int.mul_ediv_add_emod z (q : ℤ)).symm
      have hr_nonneg : 0 ≤ r := Int.emod_nonneg z (Int.natCast_ne_zero.mpr hq_pos.ne')
      have hr_lt : r < (q : ℤ) := Int.emod_lt_of_pos z (Int.natCast_pos.mpr hq_pos)
      let g' : V := g - k • v
      have hg'G : g' ∈ G := G.sub_mem hgG (G.zsmul_mem hvG k)
      have hg'_val : B g' φ = (r : ℝ) := by
        have hk_smul : B (k • v) φ = (k : ℝ) * B v φ := by
          rw [← Int.cast_smul_eq_zsmul ℝ k v, map_smul, LinearMap.smul_apply, smul_eq_mul]
        calc B g' φ = B g φ - B (k • v) φ := by simp [g']
          _ = (z : ℝ) - (k : ℝ) * (q : ℝ) := by rw [hz, hk_smul, hv_val]
          _ = (r : ℝ) := by
              have hcast : (z : ℝ) = (q : ℝ) * (k : ℝ) + (r : ℝ) := by exact_mod_cast hzq
              linarith
      have hr_zero : r = 0 := by
        by_contra hr_ne
        have hr_pos : 0 < r := lt_of_le_of_ne hr_nonneg (Ne.symm hr_ne)
        have hPr : P r.toNat := by
          refine ⟨by omega, g', hg'G, ?_⟩
          have hcast : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr_nonneg
          rw [← Int.cast_natCast, hcast]
          exact hg'_val
        have hle : q ≤ r.toNat := Nat.find_min' hP_ex hPr
        omega
      have hg'_ker : g' ∈ (G : Set V) ∩ (kerPairing B.flip φ : Set V) :=
        ⟨hg'G, by simp [hg'_val, hr_zero]⟩
      rw [hker, Set.mem_singleton_iff] at hg'_ker
      have hgk : g = k • v := sub_eq_zero.mp hg'_ker
      exact ⟨k, hgk.symm⟩
  · rintro (rfl | ⟨v, hv_pos, ⟨z, hz⟩, rfl⟩)
    · refine ⟨bot_le, ?_⟩
      ext x
      simp
    · refine ⟨?_, ?_⟩
      · intro x hx
        rw [AddSubgroup.mem_zmultiples_iff] at hx
        obtain ⟨k, rfl⟩ := hx
        rw [mem_singletonIntDual_iff]
        refine ⟨k * z, ?_⟩
        have hlin : B.flip φ (k • v) = (k : ℝ) * B v φ := by
          simp only [LinearMap.flip_apply]
          rw [← Int.cast_smul_eq_zsmul ℝ k v, map_smul, LinearMap.smul_apply, smul_eq_mul]
        rw [hlin, hz, Int.cast_mul]
      · ext x
        simp only [Set.mem_inter_iff, SetLike.mem_coe, AddSubgroup.mem_zmultiples_iff,
          mem_kerPairing_iff, LinearMap.flip_apply, Set.mem_singleton_iff]
        refine ⟨?_, fun hx ↦ ⟨⟨0, by simp [hx]⟩, by simp [hx]⟩⟩
        rintro ⟨⟨k, rfl⟩, h0⟩
        have hlin : B (k • v) φ = (k : ℝ) * B v φ := by
          rw [← Int.cast_smul_eq_zsmul ℝ k v, map_smul, LinearMap.smul_apply, smul_eq_mul]
        rw [hlin] at h0
        have hk0 : (k : ℝ) = 0 := (mul_eq_zero.mp h0).resolve_right hv_pos.ne'
        have hk0' : k = 0 := Int.cast_eq_zero.mp hk0
        simp [hk0']

/-- For `φ ≠ 0` under a continuous perfect pairing, `G ≤ singletonIntDual B.flip φ` is dense in
`singletonIntDual B.flip φ` if and only if `G` pairs onto all of `ℤ` against `φ` and
`G ∩ kerPairing B.flip φ` is dense in `kerPairing B.flip φ`. -/
theorem dense_singletonIntDual_iff
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V]
    [FiniteDimensional ℝ V] [TopologicalSpace W]
    {B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ} (hB : ContinuousPerfectPairing B)
    {φ : W} (hφ : φ ≠ 0) (G : AddSubgroup V) :
    (G ≤ singletonIntDual B.flip φ ∧
      (singletonIntDual B.flip φ : Set V) ⊆ closure (G : Set V)) ↔
    (G ≤ singletonIntDual B.flip φ ∧ ∀ z : ℤ, ∃ g ∈ G, B g φ = (z : ℝ)) ∧
      closure ((G : Set V) ∩ (kerPairing B.flip φ : Set V)) =
        (kerPairing B.flip φ : Set V) := by
  have hBφ_ne : B.flip φ ≠ 0 := fun h ↦
    hφ (hB.bijective_right.1 (h.trans (map_zero B.flip).symm))
  have hex_w₀ : ∃ w₀, B w₀ φ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hBφ_ne (LinearMap.ext hall)
  obtain ⟨w₀, hw₀⟩ := hex_w₀
  let v₀ : V := (B w₀ φ)⁻¹ • w₀
  have hv₀ : B v₀ φ = 1 := by
    simp [v₀, map_smul, inv_mul_cancel₀ hw₀]
  have hf_cont : Continuous (fun v : V ↦ B v φ) := hB.continuous_left φ
  refine ⟨?_, ?_⟩
  · rintro ⟨hG, hsub⟩
    refine ⟨⟨hG, fun z ↦ ?_⟩, ?_⟩
    · have hzv₀ : z • v₀ ∈ singletonIntDual B.flip φ := by
        rw [mem_singletonIntDual_iff]
        refine ⟨z, ?_⟩
        simp only [LinearMap.flip_apply]
        rw [← Int.cast_smul_eq_zsmul ℝ z v₀, map_smul, LinearMap.smul_apply, smul_eq_mul,
          hv₀, mul_one]
      have hopen : IsOpen ((fun v : V ↦ B v φ) ⁻¹'
          Set.Ioo ((z : ℝ) - 1 / 2) ((z : ℝ) + 1 / 2)) :=
        isOpen_Ioo.preimage hf_cont
      have hmem_open : z • v₀ ∈ (fun v : V ↦ B v φ) ⁻¹'
          Set.Ioo ((z : ℝ) - 1 / 2) ((z : ℝ) + 1 / 2) := by
        simp only [Set.mem_preimage, Set.mem_Ioo]
        have hval : B (z • v₀) φ = (z : ℝ) := by
          rw [← Int.cast_smul_eq_zsmul ℝ z v₀, map_smul, LinearMap.smul_apply, smul_eq_mul,
            hv₀, mul_one]
        rw [hval]
        constructor <;> linarith
      obtain ⟨g, hg_open, hgG⟩ := mem_closure_iff.mp (hsub hzv₀) _ hopen hmem_open
      obtain ⟨m, hm⟩ := mem_singletonIntDual_iff.mp (hG hgG)
      simp only [LinearMap.flip_apply] at hm
      simp only [Set.mem_preimage, Set.mem_Ioo, hm] at hg_open
      have hmz : m = z := by
        have h1 : (m : ℝ) < (z : ℝ) + 1 := by linarith [hg_open.2]
        have h2 : (z : ℝ) < (m : ℝ) + 1 := by linarith [hg_open.1]
        have h1' : m < z + 1 := by exact_mod_cast h1
        have h2' : z < m + 1 := by exact_mod_cast h2
        omega
      exact ⟨g, hgG, by rw [hm, hmz]⟩
    · refine le_antisymm ?_ ?_
      · have hker_closed : IsClosed (kerPairing B.flip φ : Set V) := by
          have heq : (kerPairing B.flip φ : Set V) = (fun v : V ↦ B v φ) ⁻¹' {0} := by
            ext v; simp
          rw [heq]
          exact isClosed_singleton.preimage hf_cont
        exact (closure_mono Set.inter_subset_right).trans hker_closed.closure_eq.le
      · intro w hw
        have hw_mem : w ∈ singletonIntDual B.flip φ := by
          rw [mem_singletonIntDual_iff]
          exact ⟨0, by simpa using hw⟩
        rw [mem_closure_iff]
        intro U hU hwU
        let U' : Set V := U ∩ (fun v : V ↦ B v φ) ⁻¹' Set.Ioo (-(1 / 2)) (1 / 2)
        have hU' : IsOpen U' := hU.inter (isOpen_Ioo.preimage hf_cont)
        have hwU' : w ∈ U' := ⟨hwU, by
          simp only [Set.mem_preimage, Set.mem_Ioo]
          have hw0 : B w φ = 0 := by simpa using hw
          rw [hw0]
          constructor <;> linarith⟩
        obtain ⟨g, hgU', hgG⟩ := mem_closure_iff.mp (hsub hw_mem) U' hU' hwU'
        obtain ⟨m, hm⟩ := mem_singletonIntDual_iff.mp (hG hgG)
        simp only [LinearMap.flip_apply] at hm
        have hm_int : (m : ℝ) ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) := by
          simpa [hm] using hgU'.2
        have hm0 : m = 0 := by
          have h1 : (m : ℝ) < 1 := by linarith [hm_int.2]
          have h2 : (-1 : ℝ) < (m : ℝ) := by linarith [hm_int.1]
          have h1' : m < 1 := by exact_mod_cast h1
          have h2' : (-1 : ℤ) < m := by exact_mod_cast h2
          omega
        refine ⟨g, hgU'.1, hgG, ?_⟩
        simp [hm, hm0]
  · rintro ⟨⟨hG, hsurj⟩, hdense⟩
    refine ⟨hG, fun x hx ↦ ?_⟩
    rw [SetLike.mem_coe, mem_singletonIntDual_iff] at hx
    obtain ⟨k, hk⟩ := hx
    simp only [LinearMap.flip_apply] at hk
    obtain ⟨v₁, hv₁G, hv₁⟩ := hsurj 1
    have hdiff_ker : x - k • v₁ ∈ (kerPairing B.flip φ : Set V) := by
      simp only [SetLike.mem_coe, mem_kerPairing_iff, LinearMap.flip_apply]
      have hlin : B (k • v₁) φ = (k : ℝ) * B v₁ φ := by
        rw [← Int.cast_smul_eq_zsmul ℝ k v₁, map_smul, LinearMap.smul_apply, smul_eq_mul]
      rw [map_sub, LinearMap.sub_apply, hk, hlin, hv₁]
      simp
    rw [← hdense] at hdiff_ker
    have htrans : Continuous (fun y : V ↦ k • v₁ + y) := continuous_const.add continuous_id
    have hmem_cl : k • v₁ + (x - k • v₁) ∈ closure (G : Set V) := by
      refine map_mem_closure htrans hdiff_ker fun y hy ↦ ?_
      exact G.add_mem (G.zsmul_mem hv₁G k) hy.1
    simpa using hmem_cl

end HyperplaneCosets

section IntervalStripAvoidance

/-- **Open interval avoidance on `ℝ`**: for any additive subgroup `G ≤ ℝ` and `t > 0`, `G` avoids
`(0, t)` if and only if its integer dual under multiplication meets `(0, t⁻¹]`. -/
theorem disjoint_Ioo_iff_intDual_mul (G : AddSubgroup ℝ) {t : ℝ} (ht : 0 < t) :
    Disjoint (G : Set ℝ) (Set.Ioo 0 t) ↔
    ((intDual (LinearMap.mul ℝ ℝ) G : Set ℝ) ∩ Set.Ioc 0 t⁻¹).Nonempty := by
  refine ⟨?_, ?_⟩
  · intro hdisj
    let Gbar : AddSubgroup ℝ := G.topologicalClosure
    have hdisj_bar : Disjoint (Gbar : Set ℝ) (Set.Ioo 0 t) := by
      rw [Set.disjoint_left] at hdisj ⊢
      intro x hx_bar hx_ioo
      obtain ⟨g, hg_ioo, hgG⟩ := mem_closure_iff.mp hx_bar _ isOpen_Ioo hx_ioo
      exact hdisj hgG hg_ioo
    have hdisc : ∀ x ∈ Gbar, ‖x‖ < t → x = 0 := by
      intro x hx hnorm
      rw [Real.norm_eq_abs, abs_lt] at hnorm
      rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
      · exact False.elim (Set.disjoint_left.mp hdisj_bar (Gbar.neg_mem hx)
          ⟨neg_pos.mpr hx_neg, by linarith⟩)
      · rfl
      · exact False.elim (Set.disjoint_left.mp hdisj_bar hx ⟨hx_pos, hnorm.2⟩)
    let e : ℝ ≃ₗ[ℝ] (Fin 1 → ℝ) := (LinearEquiv.funUnique (Fin 1) ℝ ℝ).symm
    let Γ : AddSubgroup (Fin 1 → ℝ) := Gbar.map e.toAddMonoidHom
    have hΓ_disc : ∃ ε > 0, ∀ g ∈ Γ, ‖g‖ < ε → g = 0 := by
      refine ⟨t, ht, ?_⟩
      rintro _ ⟨x, hx, rfl⟩ hnorm
      have hnorm_x : ‖x‖ < t :=
        lt_of_le_of_lt (norm_le_pi_norm (e.toAddMonoidHom x) 0) hnorm
      simp [hdisc x hx hnorm_x]
    obtain ⟨r, v, hv, hspan⟩ := discrete_addSubgroup_exists_linearIndependent_span Γ hΓ_disc
    have hr_le : r ≤ 1 := by
      have h1 := hv.fintype_card_le_finrank
      simpa using h1
    interval_cases r
    · refine ⟨t⁻¹, ?_, inv_pos.mpr ht, le_rfl⟩
      rw [SetLike.mem_coe, ← intDual_topologicalClosure continuousPerfectPairing_mul G]
      intro x hx
      have hex : e x ∈ (Γ : Set (Fin 1 → ℝ)) := ⟨x, hx, rfl⟩
      rw [hspan] at hex
      obtain ⟨c, hc⟩ := hex
      simp only [Finset.univ_eq_empty, Finset.sum_empty] at hc
      have hx0 : x = 0 := e.injective (hc.symm.trans (map_zero e).symm)
      exact ⟨0, by simp [hx0]⟩
    · let a : ℝ := v 0 0
      have ha_ne : a ≠ 0 := by
        intro ha0
        have hv0 : v 0 = 0 := by
          ext i
          fin_cases i
          exact ha0
        exact hv.ne_zero 0 hv0
      let g₀ : ℝ := |a|
      have hg₀_pos : 0 < g₀ := abs_pos.mpr ha_ne
      have hg₀_mem : g₀ ∈ Gbar := by
        have hv0_mem : v 0 ∈ (Γ : Set (Fin 1 → ℝ)) := by
          rw [hspan]
          refine ⟨fun _ ↦ 1, ?_⟩
          simp
        obtain ⟨x₀, hx₀, hx₀e⟩ := hv0_mem
        have hx₀a : x₀ = a := by
          have h1 := congrFun hx₀e 0
          simpa [e, a] using h1
        rw [hx₀a] at hx₀
        rcases le_total 0 a with ha_nonneg | ha_nonpos
        · simpa [g₀, abs_of_nonneg ha_nonneg] using hx₀
        · simpa [g₀, abs_of_nonpos ha_nonpos] using Gbar.neg_mem hx₀
      have htg₀ : t ≤ g₀ := by
        by_contra hlt
        push Not at hlt
        exact Set.disjoint_left.mp hdisj_bar hg₀_mem ⟨hg₀_pos, hlt⟩
      refine ⟨g₀⁻¹, ?_, inv_pos.mpr hg₀_pos, inv_anti₀ ht htg₀⟩
      rw [SetLike.mem_coe, ← intDual_topologicalClosure continuousPerfectPairing_mul G]
      intro x hx
      have hex : e x ∈ (Γ : Set (Fin 1 → ℝ)) := ⟨x, hx, rfl⟩
      rw [hspan] at hex
      obtain ⟨c, hc⟩ := hex
      have hxa : x = (c 0 : ℝ) * a := by
        have h1 := congrFun hc 0
        simpa [e, a] using h1.symm
      let z : ℤ := if 0 ≤ a then c 0 else -(c 0)
      have hxg₀ : x = (z : ℝ) * g₀ := by
        rcases le_total 0 a with ha_nonneg | ha_nonpos
        · simp [z, g₀, ha_nonneg, abs_of_nonneg ha_nonneg, hxa]
        · have hneg : ¬ (0 ≤ a) := not_le.mpr (lt_of_le_of_ne ha_nonpos ha_ne)
          simp only [z, g₀, hneg, reduceIte, abs_of_nonpos ha_nonpos, Int.cast_neg, hxa]
          ring
      refine ⟨z, ?_⟩
      simp [hxg₀, mul_assoc, mul_inv_cancel₀ hg₀_pos.ne']
  · rintro ⟨y, hy_dual, hy_pos, hy_le⟩
    rw [Set.disjoint_left]
    rintro x hxG ⟨hx_pos, hx_lt⟩
    obtain ⟨z, hz⟩ := hy_dual x hxG
    simp only [LinearMap.mul_apply'] at hz
    have hz_pos : (0 : ℝ) < (z : ℝ) := by
      rw [← hz]
      exact mul_pos hx_pos hy_pos
    have hz_int_pos : (0 : ℤ) < z := by exact_mod_cast hz_pos
    have hz_ge_one : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz_int_pos
    have hmul_lt : x * y < 1 := by
      calc x * y < t * y := mul_lt_mul_of_pos_right hx_lt hy_pos
        _ ≤ t * t⁻¹ := mul_le_mul_of_nonneg_left hy_le ht.le
        _ = 1 := mul_inv_cancel₀ ht.ne'
    linarith

/-- **Open strip avoidance on `Fin 2 → ℝ`**: for an additive subgroup `G ≤ Fin 2 → ℝ` meeting
the open first quadrant and `t > 0`, `G` avoids `(0, t) × (0, ∞)` if and only if `intDual`
contains `(y₁, 0)` for some `y₁ ∈ (0, t⁻¹]`. -/
theorem disjoint_Ioo_prod_Ioi_iff_intDual_dotPairing (G : AddSubgroup (Fin 2 → ℝ))
    (hne : ((G : Set (Fin 2 → ℝ)) ∩ { x | 0 < x 0 ∧ 0 < x 1 }).Nonempty)
    {t : ℝ} (ht : 0 < t) :
    Disjoint (G : Set (Fin 2 → ℝ)) { x | x 0 ∈ Set.Ioo 0 t ∧ 0 < x 1 } ↔
    ∃ y₁ ∈ Set.Ioc (0 : ℝ) t⁻¹, (![y₁, 0] : Fin 2 → ℝ) ∈ intDual (dotPairing 2) G := by
  refine ⟨?_, ?_⟩
  · intro hdisj
    let π₁ : (Fin 2 → ℝ) →+ ℝ :=
      { toFun := fun x ↦ x 0
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
    let H : AddSubgroup ℝ := G.map π₁
    have hH_disj : Disjoint (H : Set ℝ) (Set.Ioo 0 t) := by
      rw [Set.disjoint_left]
      rintro _ ⟨g', hg'G, rfl⟩ hg'_ioo
      have hg'_ioo' : 0 < g' 0 ∧ g' 0 < t := hg'_ioo
      have hg'1_nonpos : g' 1 ≤ 0 := by
        by_contra hpos
        push Not at hpos
        exact Set.disjoint_left.mp hdisj hg'G ⟨hg'_ioo', hpos⟩
      let S : Set ℝ := { x₁ : ℝ | ∃ x ∈ G, x 0 = x₁ ∧ 0 < x 0 ∧ 0 < x 1 }
      have hS_ne : S.Nonempty := by
        obtain ⟨x₀, hx₀G, hx₀_pos⟩ := hne
        exact ⟨x₀ 0, x₀, hx₀G, rfl, hx₀_pos⟩
      have hS_ge_t : ∀ x₁ ∈ S, t ≤ x₁ := by
        rintro _ ⟨x, hxG, rfl, hx0, hx1⟩
        by_contra hlt
        push Not at hlt
        exact Set.disjoint_left.mp hdisj hxG ⟨⟨hx0, hlt⟩, hx1⟩
      have hS_bdd : BddBelow S := ⟨t, fun _ hx ↦ hS_ge_t _ hx⟩
      set s₀ := sInf S
      have hstep : ∀ x₁ ∈ S, s₀ + g' 0 ≤ x₁ := by
        rintro _ ⟨x, hxG, rfl, hx0, hx1⟩
        have hsub_mem : x - g' ∈ G := G.sub_mem hxG hg'G
        have hsub_0 : 0 < (x - g') 0 := by
          simp only [Pi.sub_apply]
          have hxt : t ≤ x 0 := hS_ge_t (x 0) ⟨x, hxG, rfl, hx0, hx1⟩
          linarith [hg'_ioo'.2]
        have hsub_1 : 0 < (x - g') 1 := by
          simp only [Pi.sub_apply]
          linarith
        have hsub_S : (x - g') 0 ∈ S := ⟨x - g', hsub_mem, rfl, hsub_0, hsub_1⟩
        have hle := csInf_le hS_bdd hsub_S
        simp only [Pi.sub_apply] at hle
        linarith
      have hcontr : s₀ + g' 0 ≤ s₀ := le_csInf hS_ne hstep
      linarith [hg'_ioo'.1]
    obtain ⟨y₁, hy₁_dual, hy₁_ioc⟩ := (disjoint_Ioo_iff_intDual_mul H ht).mp hH_disj
    refine ⟨y₁, hy₁_ioc, fun x hxG ↦ ?_⟩
    obtain ⟨z, hz⟩ := hy₁_dual (x 0) ⟨x, hxG, rfl⟩
    simp only [LinearMap.mul_apply'] at hz
    refine ⟨z, ?_⟩
    simp [dotPairing_apply, Fin.sum_univ_two, hz]
  · rintro ⟨y₁, ⟨hy₁_pos, hy₁_le⟩, hy₁_dual⟩
    rw [Set.disjoint_left]
    rintro x hxG ⟨⟨hx0_pos, hx0_lt⟩, _⟩
    obtain ⟨z, hz⟩ := hy₁_dual x hxG
    simp only [dotPairing_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_zero, add_zero] at hz
    have hz_pos : (0 : ℝ) < (z : ℝ) := by
      rw [← hz]
      exact mul_pos hx0_pos hy₁_pos
    have hz_int_pos : (0 : ℤ) < z := by exact_mod_cast hz_pos
    have hz_ge_one : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz_int_pos
    have hmul_lt : x 0 * y₁ < 1 := by
      calc x 0 * y₁ < t * y₁ := mul_lt_mul_of_pos_right hx0_lt hy₁_pos
        _ ≤ t * t⁻¹ := mul_le_mul_of_nonneg_left hy₁_le ht.le
        _ = 1 := mul_inv_cancel₀ ht.ne'
    linarith

end IntervalStripAvoidance

end PaperLib.ConeSubgroup
