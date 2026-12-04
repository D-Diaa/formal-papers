/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.Connected.LocallyPathConnected
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Local

import PaperLib.Analysis.AnalyticOMinimality.CellDecomposition
import PaperLib.Analysis.AnalyticOMinimality.CellGeometry
import PaperLib.Analysis.AnalyticOMinimality.OMinimalStructure.Semialgebraic
import PaperLib.ModelTheory.OMinimality.Closure.CurveSelection
import PaperLib.ModelTheory.OMinimality.RealClosedField
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Components
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.LocallyConnected
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.RingLanguage

/-!
# Path-Connectedness and Local Path-Connectedness of Semialgebraic Sets

Over $\mathbb{R}$, every connected semialgebraic subset $S \subseteq \mathbb{R}^\sigma$
(`Finite σ`) is path-connected, and every semialgebraic (more generally, locally semialgebraic)
subset of $\mathbb{R}^\sigma$ is locally path-connected in the subspace topology.

The proof combines two o-minimal tools for `Real.semialgebraicOMinimalStructure`:
1. **`C⁰` cell decomposition** (`Real.OMinimalStructure.exists_cellPartition_zero`): partitions $S$
   into finitely many semialgebraic `C⁰` cells, each path-connected
   (`Real.OMinimalStructure.IsSmoothCell.isPathConnected`).
2. **Continuous definable curve selection**
   (`FirstOrder.Language.exists_continuousOn_definable_curve_selection_orderedField`): shows that
   every point of $S$ in the closure of a cell $C \subseteq S$ is joined to $C$ by a continuous
   path in $C \cup \{x_0\} \subseteq S$.

Consequently, any path-component $P$ of $S$ is a finite union of cells whose closure in $S$ stays
in $P$, and the complement $S \setminus P$ has the same property; connectedness of $S$ therefore
forces $P = S$. Combining this equivalence with the small connected semialgebraic neighborhoods of
`TauCeti.SemialgebraicAt.exists_isConnected_mem_nhdsWithin` yields local path-connectedness and the
equality of path components and connected components.

## Main declarations

- `TauCeti.IsSemialgebraic.isPathConnected_of_isConnected`: connected semialgebraic subsets of
  `σ → ℝ` (`Finite σ`) are path-connected.
- `TauCeti.IsSemialgebraic.isConnected_iff_isPathConnected`: equivalence
  `IsConnected S ↔ IsPathConnected S` for semialgebraic `S ⊆ σ → ℝ` (`Finite σ`).
- `TauCeti.IsSemialgebraic.isPathConnected_of_isConnected_homeomorph` and
  `TauCeti.IsSemialgebraic.isConnected_iff_isPathConnected_homeomorph`: homeomorphic transfer to
  arbitrary spaces `X ≃ₜ (σ → ℝ)`.
- `TauCeti.SemialgebraicAt.exists_isPathConnected_mem_nhdsWithin`,
  `TauCeti.IsLocallySemialgebraic.locallyPathConnectedSpace`, and
  `TauCeti.IsSemialgebraic.locallyPathConnectedSpace`: arbitrarily small path-connected
  semialgebraic relative open neighborhoods and `LocallyPathConnectedSpace` for locally
  semialgebraic and semialgebraic subsets.
- `TauCeti.IsLocallySemialgebraic.pathComponentIn_eq_connectedComponentIn`,
  `TauCeti.IsSemialgebraic.pathComponentIn_eq_connectedComponentIn`,
  `TauCeti.IsSemialgebraic.pathComponentIn`, and
  `TauCeti.IsSemialgebraic.finite_image_pathComponentIn`: coincidence of path and connected
  components, semialgebraicity, and finiteness of the path-component decomposition.
- `TauCeti.isSemialgebraic_realCross_fin_two`, `TauCeti.isConnected_realCross_fin_two`,
  `TauCeti.isPathConnected_realCross_fin_two`, `TauCeti.isSemialgebraic_pmOne_fin_one`,
  `TauCeti.not_isPathConnected_pmOne_fin_one`: concrete positive witness on the singular algebraic
  cross `{x : Fin 2 → ℝ | x 0 * x 1 = 0}` and sharpness witness `{x : Fin 1 → ℝ | x 0 ^ 2 = 1}`.
-/

public section

open Filter MvPolynomial Set Topology

namespace TauCeti

/-! ### Connected semialgebraic sets are path-connected -/

private lemma joinedIn_of_mem_closure_of_isPathConnected {n : ℕ} {S C : Set (Fin n → ℝ)}
    (hCS : C ⊆ S) (hC_sa : IsSemialgebraic C) (hC_pc : IsPathConnected C)
    {x₀ : Fin n → ℝ} (hx₀S : x₀ ∈ S) (hx₀cl : x₀ ∈ closure C) :
    ∀ y ∈ C, JoinedIn S x₀ y := by
  intro y hyC
  by_cases hx₀C : x₀ ∈ C
  · exact (hC_pc.joinedIn x₀ hx₀C y hyC).mono hCS
  · let instRing := FirstOrder.Ring.compatibleRingOfRing ℝ
    let instOrder := FirstOrder.Language.orderStructure ℝ
    have instOMin : (FirstOrder.Language.ring.sum FirstOrder.Language.order).IsOMinimal ℝ :=
      FirstOrder.Language.isOMinimal_real_orderedRing
    have hC_def := isSemialgebraic_iff_definable_real.mp hC_sa
    obtain ⟨δ, γ, hδ, -, hγ_cont, hγ_C, hγ_lim⟩ :=
      FirstOrder.Language.exists_continuousOn_definable_curve_selection_orderedField
        hC_def ⟨hx₀cl, hx₀C⟩
    let f : ℝ → Fin n → ℝ := fun t ↦ if t = 0 then x₀ else γ (t * (δ / 2))
    have hmem_Ioo : ∀ t ∈ Ioc (0 : ℝ) 1, t * (δ / 2) ∈ Ioo 0 δ := fun t ht ↦
      ⟨mul_pos ht.1 (half_pos hδ), by nlinarith [ht.2]⟩
    have hf_cont : ContinuousOn f (Icc (0 : ℝ) 1) := by
      intro t₀ ht₀
      rcases eq_or_lt_of_le ht₀.1 with rfl | ht₀_pos
      · change Tendsto f (𝓝[Icc (0 : ℝ) 1] 0) (𝓝 (f 0))
        rw [show f 0 = x₀ by simp [f]]
        have hsub : Icc (0 : ℝ) 1 ⊆ ({0} : Set ℝ) ∪ Ioi 0 := fun t ht ↦
          (eq_or_lt_of_le ht.1).imp (fun h ↦ h.symm) id
        refine (Tendsto.mono_left ?_ (nhdsWithin_mono (0 : ℝ) hsub))
        rw [nhdsWithin_union]
        refine Tendsto.sup ?_ ?_
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with t ht
          rw [mem_singleton_iff] at ht
          simp [f, ht]
        · have hc : Continuous (fun t : ℝ ↦ t * (δ / 2)) := continuous_id.mul continuous_const
          have hscale : Tendsto (fun t : ℝ ↦ t * (δ / 2)) (𝓝[>] 0) (𝓝[>] 0) :=
            tendsto_nhdsWithin_iff.mpr
              ⟨by simpa only [zero_mul] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds,
               by filter_upwards [self_mem_nhdsWithin] with t ht
                  exact mul_pos ht (half_pos hδ)⟩
          exact (hγ_lim.comp hscale).congr'
            (by filter_upwards [self_mem_nhdsWithin] with t ht; simp [f, ne_of_gt ht])
      · have hmaps : MapsTo (fun t : ℝ ↦ t * (δ / 2)) (Ioo 0 2) (Ioo 0 δ) := fun t ht ↦
          ⟨mul_pos ht.1 (half_pos hδ), by nlinarith [ht.2]⟩
        have hcont_g : ContinuousOn (fun t : ℝ ↦ γ (t * (δ / 2))) (Ioo 0 2) :=
          hγ_cont.comp (continuous_id.mul continuous_const).continuousOn hmaps
        have ht₀_mem : t₀ ∈ Ioo (0 : ℝ) 2 := ⟨ht₀_pos, lt_of_le_of_lt ht₀.2 one_lt_two⟩
        have hcat : ContinuousAt (fun t : ℝ ↦ γ (t * (δ / 2))) t₀ :=
          hcont_g.continuousAt (isOpen_Ioo.mem_nhds ht₀_mem)
        have hcat_f : ContinuousAt f t₀ := hcat.congr <| by
          filter_upwards [isOpen_Ioo.mem_nhds ht₀_mem] with t ht
          simp [f, ne_of_gt ht.1]
        exact hcat_f.continuousWithinAt
    have hmid_C : γ (δ / 2) ∈ C := hγ_C (δ / 2) ⟨half_pos hδ, half_lt_self hδ⟩
    have hf_S : f '' Icc (0 : ℝ) 1 ⊆ S := by
      rintro _ ⟨t, ht, rfl⟩
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · simpa [f] using hx₀S
      · simpa [f, ne_of_gt ht_pos] using hCS (hγ_C (t * (δ / 2)) (hmem_Ioo t ⟨ht_pos, ht.2⟩))
    have hjoin_mid : JoinedIn S x₀ (γ (δ / 2)) :=
      JoinedIn.ofLine hf_cont (by simp [f]) (by simp [f]) hf_S
    exact hjoin_mid.trans ((hC_pc.joinedIn (γ (δ / 2)) hmid_C y hyC).mono hCS)

private lemma isPathConnected_of_isConnected_fin {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : IsSemialgebraic S) (hconn : IsConnected S) : IsPathConnected S := by
  classical
  let D := Real.semialgebraicOMinimalStructure
  have hS_def : D.IsDefinable S := Real.OMinimalStructure.isDefinable_iff.mpr
    (Real.mem_semialgebraicOMinimalStructure_definableSets_iff.mpr hS)
  obtain ⟨𝒟, h𝒟, hcompat⟩ := Real.OMinimalStructure.exists_cellPartition_zero {S} fun A hA ↦
    (Finset.mem_singleton.mp hA) ▸ hS_def
  let 𝒞 : Finset (Set (Fin n → ℝ)) := 𝒟.filter (· ⊆ S)
  have h𝒞_cell : ∀ C ∈ 𝒞, IsSemialgebraic C ∧ IsPathConnected C ∧ C ⊆ S := by
    intro C hC
    obtain ⟨hC𝒟, hCS⟩ := Finset.mem_filter.mp hC
    obtain ⟨τ, hCcell⟩ := h𝒟.1 C hC𝒟
    exact ⟨Real.mem_semialgebraicOMinimalStructure_definableSets_iff.mp
        (Real.OMinimalStructure.isDefinable_iff.mp hCcell.isDefinable),
      hCcell.isPathConnected, hCS⟩
  have h𝒞_cov : ⋃ C ∈ 𝒞, C = S := by
    ext y
    simp only [mem_iUnion, exists_prop, Finset.mem_filter, 𝒞]
    refine ⟨fun ⟨C, ⟨_, hCS⟩, hyC⟩ ↦ hCS hyC, fun hyS ↦ ?_⟩
    have hy_univ : y ∈ ⋃ C ∈ 𝒟, C := h𝒟.2.2 ▸ mem_univ y
    obtain ⟨C, hC𝒟, hyC⟩ := mem_iUnion₂.mp hy_univ
    rcases hcompat C hC𝒟 S (Finset.mem_singleton_self S) with hCS | hdisj
    · exact ⟨C, ⟨hC𝒟, hCS⟩, hyC⟩
    · exact False.elim (Set.disjoint_left.mp hdisj hyC hyS)
  obtain ⟨x, hxS⟩ := hconn.nonempty
  let P : Set (Fin n → ℝ) := pathComponentIn S x
  have hcell_split : ∀ C ∈ 𝒞, C ⊆ P ∨ Disjoint C P := by
    intro C hC
    obtain ⟨-, hC_pc, hCS⟩ := h𝒞_cell C hC
    by_cases hne : (C ∩ P).Nonempty
    · obtain ⟨z, hzC, hzP⟩ := hne
      exact Or.inl fun y hyC ↦ hzP.trans ((hC_pc.joinedIn z hzC y hyC).mono hCS)
    · exact Or.inr (Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hne))
  let 𝒞₁ : Finset (Set (Fin n → ℝ)) := 𝒞.filter (· ⊆ P)
  let 𝒞₂ : Finset (Set (Fin n → ℝ)) := 𝒞.filter (Disjoint · P)
  have hP_cov : P = ⋃ C ∈ 𝒞₁, C := by
    refine Subset.antisymm (fun y hyP ↦ ?_) (iUnion₂_subset fun C hC ↦ (Finset.mem_filter.mp hC).2)
    have hyS : y ∈ S := pathComponentIn_subset hyP
    rw [← h𝒞_cov] at hyS
    obtain ⟨C, hC, hyC⟩ := mem_iUnion₂.mp hyS
    rcases hcell_split C hC with hCP | hdisj
    · exact mem_biUnion (Finset.mem_filter.mpr ⟨hC, hCP⟩) hyC
    · exact False.elim (Set.disjoint_left.mp hdisj hyC hyP)
  have hQ_cov : S \ P = ⋃ C ∈ 𝒞₂, C := by
    refine Subset.antisymm (fun y ⟨hyS, hyP⟩ ↦ ?_) (iUnion₂_subset fun C hC ↦ ?_)
    · rw [← h𝒞_cov] at hyS
      obtain ⟨C, hC, hyC⟩ := mem_iUnion₂.mp hyS
      rcases hcell_split C hC with hCP | hdisj
      · exact False.elim (hyP (hCP hyC))
      · exact mem_biUnion (Finset.mem_filter.mpr ⟨hC, hdisj⟩) hyC
    · obtain ⟨hC, hdisj⟩ := Finset.mem_filter.mp hC
      exact fun y hyC ↦ ⟨(h𝒞_cell C hC).2.2 hyC, Set.disjoint_left.mp hdisj hyC⟩
  have hP_cl : S ∩ closure P ⊆ P := by
    rintro y ⟨hyS, hycl⟩
    rw [hP_cov, Finset.closure_biUnion] at hycl
    obtain ⟨C, hC₁, hyclC⟩ := mem_iUnion₂.mp hycl
    obtain ⟨hC, hCP⟩ := Finset.mem_filter.mp hC₁
    obtain ⟨hC_sa, hC_pc, hCS⟩ := h𝒞_cell C hC
    obtain ⟨z, hzC⟩ := hC_pc.nonempty
    exact (hCP hzC).trans
      (joinedIn_of_mem_closure_of_isPathConnected hCS hC_sa hC_pc hyS hyclC z hzC).symm
  have hQ_cl : S ∩ closure (S \ P) ⊆ S \ P := by
    rintro y ⟨hyS, hycl⟩
    rw [hQ_cov, Finset.closure_biUnion] at hycl
    obtain ⟨C, hC₂, hyclC⟩ := mem_iUnion₂.mp hycl
    obtain ⟨hC, hdisj⟩ := Finset.mem_filter.mp hC₂
    obtain ⟨hC_sa, hC_pc, hCS⟩ := h𝒞_cell C hC
    obtain ⟨z, hzC⟩ := hC_pc.nonempty
    have hyz := joinedIn_of_mem_closure_of_isPathConnected hCS hC_sa hC_pc hyS hyclC z hzC
    exact ⟨hyS, fun hyP ↦ Set.disjoint_left.mp hdisj hzC (hyP.trans hyz)⟩
  let U : Set (Fin n → ℝ) := (closure (S \ P))ᶜ
  let V : Set (Fin n → ℝ) := (closure P)ᶜ
  have hS_sub : S ⊆ U ∪ V := fun y hyS ↦ by
    by_cases hyP : y ∈ P
    · exact Or.inl fun hycl ↦ (hQ_cl ⟨hyS, hycl⟩).2 hyP
    · exact Or.inr fun hycl ↦ hyP (hP_cl ⟨hyS, hycl⟩)
  have hxU : x ∈ U := fun hxcl ↦ (hQ_cl ⟨hxS, hxcl⟩).2 (mem_pathComponentIn_self hxS)
  have hS_sub_P : S ⊆ P := fun y hyS ↦ by
    by_contra hyP
    have hyV : y ∈ V := fun hycl ↦ hyP (hP_cl ⟨hyS, hycl⟩)
    obtain ⟨z, hzS, hzU, hzV⟩ := hconn.isPreconnected U V isClosed_closure.isOpen_compl
      isClosed_closure.isOpen_compl hS_sub ⟨x, hxS, hxU⟩ ⟨y, hyS, hyV⟩
    exact hzV (subset_closure (by_contra fun hzP ↦ hzU (subset_closure ⟨hzS, hzP⟩)))
  exact ⟨x, hxS, fun y hyS ↦ hS_sub_P hyS⟩

/-- Every connected semialgebraic subset of `σ → ℝ` (`Finite σ`) is path-connected. -/
theorem IsSemialgebraic.isPathConnected_of_isConnected {σ : Type*} [Finite σ]
    {S : Set (σ → ℝ)} (hS : IsSemialgebraic S) (hconn : IsConnected S) :
    IsPathConnected S := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin σ
  let E : (σ → ℝ) ≃ₜ (Fin n → ℝ) :=
    { toFun := fun x i ↦ x (e.symm i)
      invFun := fun y s ↦ y (e s)
      left_inv := fun x ↦ funext fun s ↦ by simp
      right_inv := fun y ↦ funext fun i ↦ by simp
      continuous_toFun := continuous_pi fun i ↦ continuous_apply (e.symm i)
      continuous_invFun := continuous_pi fun s ↦ continuous_apply (e s) }
  have hES_eq : E '' S = (fun y : Fin n → ℝ ↦ y ∘ e) ⁻¹' S := by
    ext y
    exact ⟨fun ⟨x, hx, hyx⟩ ↦ hyx ▸ by simpa [E, Function.comp_def] using hx,
      fun hy ↦ ⟨E.symm y, hy, E.apply_symm_apply y⟩⟩
  have hES_sa : IsSemialgebraic (E '' S) := hES_eq ▸ hS.preimage_comp e
  exact E.isPathConnected_image.mp
    (isPathConnected_of_isConnected_fin hES_sa (hconn.image E E.continuous.continuousOn))

/-- A semialgebraic subset of `σ → ℝ` (`Finite σ`) is connected if and only if it is
path-connected. -/
theorem IsSemialgebraic.isConnected_iff_isPathConnected {σ : Type*} [Finite σ]
    {S : Set (σ → ℝ)} (hS : IsSemialgebraic S) :
    IsConnected S ↔ IsPathConnected S :=
  ⟨hS.isPathConnected_of_isConnected, IsPathConnected.isConnected⟩

/-- Homeomorphic transfer of connected-implies-path-connected: if `e : X ≃ₜ (σ → ℝ)` maps
`T : Set X` onto a semialgebraic subset of `σ → ℝ` (`Finite σ`) and `T` is connected, then `T` is
path-connected. -/
theorem IsSemialgebraic.isPathConnected_of_isConnected_homeomorph
    {X σ : Type*} [TopologicalSpace X] [Finite σ]
    (e : X ≃ₜ (σ → ℝ)) {T : Set X} (hT : IsSemialgebraic (e '' T))
    (hconn : IsConnected T) : IsPathConnected T :=
  e.isPathConnected_image.mp
    (hT.isPathConnected_of_isConnected (hconn.image e e.continuous.continuousOn))

/-- Homeomorphic transfer of `IsConnected ↔ IsPathConnected` for sets mapped semialgebraically
along `e : X ≃ₜ (σ → ℝ)` (`Finite σ`). -/
theorem IsSemialgebraic.isConnected_iff_isPathConnected_homeomorph
    {X σ : Type*} [TopologicalSpace X] [Finite σ]
    (e : X ≃ₜ (σ → ℝ)) {T : Set X} (hT : IsSemialgebraic (e '' T)) :
    IsConnected T ↔ IsPathConnected T :=
  ⟨hT.isPathConnected_of_isConnected_homeomorph e, IsPathConnected.isConnected⟩

/-! ### Local path-connectedness and path components -/

section LocallyPathConnected

variable {σ : Type*} [Finite σ]

/-- Near a point where a set is semialgebraic, every relative neighborhood contains a
path-connected semialgebraic relative open neighborhood. -/
theorem SemialgebraicAt.exists_isPathConnected_mem_nhdsWithin {s V : Set (σ → ℝ)} {x : σ → ℝ}
    (hs : SemialgebraicAt s x) (hx : x ∈ s) (hV : V ∈ 𝓝[s] x) :
    ∃ C, C ∈ 𝓝[s] x ∧ C ⊆ s ∩ V ∧ IsPathConnected C ∧ IsSemialgebraic C ∧
      IsOpen ((Subtype.val : s → (σ → ℝ)) ⁻¹' C) := by
  obtain ⟨C, hCn, hCV, hc, hsa, hopen⟩ := hs.exists_isConnected_mem_nhdsWithin hx hV
  exact ⟨C, hCn, hCV, hsa.isPathConnected_of_isConnected hc, hsa, hopen⟩

/-- Every locally semialgebraic subset of `σ → ℝ` (`Finite σ`) is locally path-connected in its
subspace topology. -/
theorem IsLocallySemialgebraic.locallyPathConnectedSpace {s : Set (σ → ℝ)}
    (hs : IsLocallySemialgebraic s) : LocallyPathConnectedSpace s := by
  refine ⟨fun x ↦ Filter.hasBasis_self.mpr fun V hV ↦ ?_⟩
  obtain ⟨W, hW, hWV⟩ := (mem_nhds_subtype s x V).mp hV
  obtain ⟨C, hCn, hCW, hCpc, -, hCopen⟩ :=
    (hs.semialgebraicAt x).exists_isPathConnected_mem_nhdsWithin x.property
      (mem_nhdsWithin_of_mem_nhds hW)
  refine ⟨(Subtype.val : s → (σ → ℝ)) ⁻¹' C, ?_,
    hCpc.preimage_coe (hCW.trans inter_subset_left), fun y hy ↦ hWV (hCW hy).2⟩
  exact hCopen.mem_nhds (show (x : σ → ℝ) ∈ C from mem_of_mem_nhdsWithin x.property hCn)

/-- Every semialgebraic subset of `σ → ℝ` (`Finite σ`) is locally path-connected in its subspace
topology. -/
theorem IsSemialgebraic.locallyPathConnectedSpace {S : Set (σ → ℝ)} (hS : IsSemialgebraic S) :
    LocallyPathConnectedSpace S :=
  hS.isLocallySemialgebraic.locallyPathConnectedSpace

/-- In a locally semialgebraic subset of `σ → ℝ` (`Finite σ`), the path component of any point
agrees with its connected component. -/
theorem IsLocallySemialgebraic.pathComponentIn_eq_connectedComponentIn {s : Set (σ → ℝ)}
    (hs : IsLocallySemialgebraic s) (x : σ → ℝ) :
    pathComponentIn s x = _root_.connectedComponentIn s x := by
  have hloc : LocallyPathConnectedSpace s := hs.locallyPathConnectedSpace
  by_cases hx : x ∈ s
  · have himg : (Subtype.val : s → (σ → ℝ)) '' pathComponent (⟨x, hx⟩ : s) =
        pathComponentIn s x := by
      ext y
      refine ⟨?_, fun hy ↦ ⟨⟨y, hy.target_mem⟩,
        (joinedIn_iff_joined hx hy.target_mem).mp hy, rfl⟩⟩
      rintro ⟨⟨y, hy⟩, hy_pc, rfl⟩
      exact (joinedIn_iff_joined hx hy).mpr hy_pc
    rw [← himg, connectedComponentIn_eq_image hx, pathComponent_eq_connectedComponent]
  · ext y
    exact ⟨fun hy ↦ False.elim (hx hy.source_mem),
      fun hy ↦ False.elim (hx (connectedComponentIn_nonempty_iff.mp ⟨y, hy⟩))⟩

/-- In a semialgebraic subset of `σ → ℝ` (`Finite σ`), the path component of any point agrees
with its connected component. -/
theorem IsSemialgebraic.pathComponentIn_eq_connectedComponentIn {S : Set (σ → ℝ)}
    (hS : IsSemialgebraic S) (x : σ → ℝ) :
    _root_.pathComponentIn S x = _root_.connectedComponentIn S x :=
  hS.isLocallySemialgebraic.pathComponentIn_eq_connectedComponentIn x

/-- Every path component of a semialgebraic subset of `σ → ℝ` (`Finite σ`) is semialgebraic. -/
theorem IsSemialgebraic.pathComponentIn {S : Set (σ → ℝ)} (hS : IsSemialgebraic S) (x : σ → ℝ) :
    IsSemialgebraic (_root_.pathComponentIn S x) := by
  rw [hS.pathComponentIn_eq_connectedComponentIn x]
  exact hS.connectedComponentIn x

/-- A semialgebraic subset of `σ → ℝ` (`Finite σ`) has finitely many path components. -/
theorem IsSemialgebraic.finite_image_pathComponentIn {S : Set (σ → ℝ)} (hS : IsSemialgebraic S) :
    (_root_.pathComponentIn S '' S).Finite := by
  have himg : _root_.pathComponentIn S '' S = _root_.connectedComponentIn S '' S :=
    Set.image_congr fun x _ ↦ hS.pathComponentIn_eq_connectedComponentIn x
  rw [himg]
  exact hS.finite_image_connectedComponentIn

end LocallyPathConnected

/-! ### Concrete positive and sharpness witnesses -/

/-- The singular real algebraic cross `{x : Fin 2 → ℝ | x 0 * x 1 = 0}` is semialgebraic. -/
theorem isSemialgebraic_realCross_fin_two :
    IsSemialgebraic {x : Fin 2 → ℝ | x 0 * x 1 = 0} := by
  convert isSemialgebraic_eval_eq_zero ((X 0 : MvPolynomial (Fin 2) ℝ) * X 1) using 1
  ext x
  simp

/-- The singular real algebraic cross `{x : Fin 2 → ℝ | x 0 * x 1 = 0}` is connected. -/
theorem isConnected_realCross_fin_two :
    IsConnected {x : Fin 2 → ℝ | x 0 * x 1 = 0} := by
  let L₀ : Set (Fin 2 → ℝ) := range (fun t : ℝ ↦ ![0, t])
  let L₁ : Set (Fin 2 → ℝ) := range (fun t : ℝ ↦ ![t, 0])
  have hL₀_conn : IsConnected L₀ :=
    (isPathConnected_range (by fun_prop : Continuous fun t : ℝ ↦ (![0, t] : Fin 2 → ℝ))).isConnected
  have hL₁_conn : IsConnected L₁ :=
    (isPathConnected_range (by fun_prop : Continuous fun t : ℝ ↦ (![t, 0] : Fin 2 → ℝ))).isConnected
  have h0_mem : (0 : Fin 2 → ℝ) ∈ L₀ ∩ L₁ :=
    ⟨⟨0, by ext i; fin_cases i <;> simp⟩, ⟨0, by ext i; fin_cases i <;> simp⟩⟩
  have hEq : L₀ ∪ L₁ = {x : Fin 2 → ℝ | x 0 * x 1 = 0} := by
    ext x
    simp only [mem_union, mem_range, mem_ofPred_eq, mul_eq_zero, L₀, L₁]
    constructor
    · rintro (⟨t, rfl⟩ | ⟨t, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (hx0 | hx1)
      · exact Or.inl ⟨x 1, by ext i; fin_cases i <;> simp [hx0]⟩
      · exact Or.inr ⟨x 0, by ext i; fin_cases i <;> simp [hx1]⟩
  exact hEq ▸ hL₀_conn.union ⟨0, h0_mem⟩ hL₁_conn

/-- Positive witness: the singular real algebraic cross `{x : Fin 2 → ℝ | x 0 * x 1 = 0}` is
path-connected. -/
theorem isPathConnected_realCross_fin_two :
    IsPathConnected {x : Fin 2 → ℝ | x 0 * x 1 = 0} :=
  isSemialgebraic_realCross_fin_two.isPathConnected_of_isConnected isConnected_realCross_fin_two

/-- The two-point zero locus `{x : Fin 1 → ℝ | x 0 ^ 2 = 1}` is semialgebraic. -/
theorem isSemialgebraic_pmOne_fin_one :
    IsSemialgebraic {x : Fin 1 → ℝ | x 0 ^ 2 = 1} := by
  convert isSemialgebraic_eval_eq_zero ((X 0 : MvPolynomial (Fin 1) ℝ) ^ 2 - 1) using 1
  ext x
  simp [sub_eq_zero]

/-- Sharpness witness: `{x : Fin 1 → ℝ | x 0 ^ 2 = 1}` is a nonempty semialgebraic set that is
not path-connected (showing connectedness cannot be dropped in
`TauCeti.IsSemialgebraic.isPathConnected_of_isConnected`). -/
theorem not_isPathConnected_pmOne_fin_one :
    ¬ IsPathConnected {x : Fin 1 → ℝ | x 0 ^ 2 = 1} := by
  intro hpc
  have hconn := hpc.isConnected
  let U : Set (Fin 1 → ℝ) := {x | x 0 < 0}
  let V : Set (Fin 1 → ℝ) := {x | 0 < x 0}
  have hUo : IsOpen U := isOpen_lt (continuous_apply 0) continuous_const
  have hVo : IsOpen V := isOpen_lt continuous_const (continuous_apply 0)
  have hsub : {x : Fin 1 → ℝ | x 0 ^ 2 = 1} ⊆ U ∪ V := fun x hx ↦ by
    have hne : x 0 ≠ 0 := fun h0 ↦ by simp [h0] at hx
    exact lt_or_gt_of_ne hne
  have hU_ne : ({x : Fin 1 → ℝ | x 0 ^ 2 = 1} ∩ U).Nonempty :=
    ⟨![-1], by norm_num, by norm_num [U]⟩
  have hV_ne : ({x : Fin 1 → ℝ | x 0 ^ 2 = 1} ∩ V).Nonempty :=
    ⟨![1], by norm_num, by norm_num [V]⟩
  obtain ⟨z, -, hzU, hzV⟩ := hconn.isPreconnected U V hUo hVo hsub hU_ne hV_ne
  have hzU' : z 0 < 0 := hzU
  have hzV' : 0 < z 0 := hzV
  exact lt_asymm hzU' hzV'

end TauCeti
