module

public import PaperLib.AlgebraicTopology.Cohomology.AlexanderSpanierHomotopy
public import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.BoundarySphere
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Topology.LocallyConstant.Basic
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.Analysis.Normed.Module.Normalize

/-!
# Relative Alexander–Spanier Cohomology Excision, Sphere Vanishing, and Cell-Attachment Vanishing

This module develops excision, triple exactness, Euclidean sphere low-degree vanishing,
and simplex-pair vanishing for integral Alexander–Spanier cohomology under standard Lean axioms:

1. **Degree-`0` vanishing on preconnected spaces**:
   `AlgebraicTopology.subsingleton_reducedASCohomology_zero_of_preconnectedSpace`.
2. **Closed-pair excision, closed-triple vanishing, and closed-pair LES exactness**:
   - `AlgebraicTopology.relASCohomology_excision_bijective`: for a closed subset `A ⊆ Z` and a
     subset `W ⊆ Z` whose closure lies in `interior A`, restriction `(Z \ W, A \ W) → (Z, A)`
     induces an isomorphism on `RelASCohomology` in every degree `k`.
   - `AlgebraicTopology.subsingleton_relASCohomology_of_triple`: for subsets `A ⊆ B ⊆ Z`,
     vanishing of `RelASCohomology Z B k` and `RelASCohomology B {b : B | b.1 ∈ A} k` implies
     vanishing of `RelASCohomology Z A k`.
   - `AlgebraicTopology.asConnectingHom_bijective_of_subsingleton`: when `Z` has trivial
     `ReducedASCohomology Z k` and `ReducedASCohomology Z (k + 1)` and `A ⊆ Z` is closed,
     `asConnectingHom hA k : ReducedASCohomology A k →+ RelASCohomology Z A (k + 1)` is bijective.
3. **Euclidean sphere and standard simplex-pair low-degree AS cohomology vanishing**:
   - `AlgebraicTopology.subsingleton_reducedASCohomology_sphere_of_lt`:
     `Subsingleton (ReducedASCohomology (Metric.sphere (0 : EuclideanSpace ℝ (Fin (j + 1))) 1) k)`
     for every `k < j`.
   - `AlgebraicTopology.subsingleton_relASCohomology_standardSimplex_boundary_of_lt`:
     for a finite set `σ` of cardinality `j + 2` (`|Δ^{j+1}|` modulo `|∂Δ^{j+1}|`),
     `Subsingleton (RelASCohomology (StandardSimplex σ) {x | x.1.support ≠ σ} k)` whenever
     `1 ≤ k ≤ j`.

## Main declarations

- `AlgebraicTopology.subsingleton_reducedASCohomology_zero_of_preconnectedSpace`
- `AlgebraicTopology.relASCohomology_excision_bijective`
- `AlgebraicTopology.subsingleton_relASCohomology_of_triple`
- `AlgebraicTopology.asConnectingHom_bijective_of_subsingleton`
- `AlgebraicTopology.subsingleton_reducedASCohomology_sphere_of_lt`
- `AlgebraicTopology.subsingleton_relASCohomology_standardSimplex_boundary_of_lt`
-/

@[expose] public section

open Filter Set Topology Metric TauCeti TauCeti.SetLike

namespace AlgebraicTopology

universe u v w

/-! ### 1. Degree-`0` Reduced Alexander–Spanier Cohomology of Preconnected Spaces -/

section PreconnectedZero

/-- On any preconnected topological space `Z`, reduced `0`-th Alexander–Spanier cohomology
vanishes (`Subsingleton (ReducedASCohomology Z 0)`). -/
theorem subsingleton_reducedASCohomology_zero_of_preconnectedSpace (Z : Type u)
    [TopologicalSpace Z] [PreconnectedSpace Z] :
    Subsingleton (ReducedASCohomology Z 0) := by
  rcases isEmpty_or_nonempty Z with hZ | hne
  · refine ⟨fun a b ↦ ?_⟩
    obtain ⟨a', rfl⟩ := toReducedASCohomology_surjective Z 0 a
    obtain ⟨b', rfl⟩ := toReducedASCohomology_surjective Z 0 b
    obtain ⟨⟨c₁, _⟩, rfl⟩ := QuotientAddGroup.mk'_surjective (asCoboundarySubgroup Z 0) a'
    obtain ⟨⟨c₂, _⟩, rfl⟩ := QuotientAddGroup.mk'_surjective (asCoboundarySubgroup Z 0) b'
    obtain ⟨φ₁, hφ₁⟩ := QuotientAddGroup.mk'_surjective (asLocallyZeroSubgroup Z 0) c₁
    obtain ⟨φ₂, hφ₂⟩ := QuotientAddGroup.mk'_surjective (asLocallyZeroSubgroup Z 0) c₂
    have hraw : φ₁ = φ₂ := funext fun x ↦ (hZ.false (x 0)).elim
    have hc : c₁ = c₂ := hφ₁.symm.trans ((congrArg asCochainMk hraw).trans hφ₂)
    exact congrArg (toReducedASCohomology Z 0)
      (congrArg (QuotientAddGroup.mk' (asCoboundarySubgroup Z 0)) (Subtype.ext hc))
  · obtain ⟨z₀⟩ := hne
    refine subsingleton_of_forall_eq 0 fun a ↦ ?_
    obtain ⟨y, rfl⟩ := toReducedASCohomology_surjective Z 0 a
    obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective (asCoboundarySubgroup Z 0) y
    obtain ⟨φ, hcφ⟩ := QuotientAddGroup.mk'_surjective (asLocallyZeroSubgroup Z 0) c.1
    change asCochainMk φ = c.1 at hcφ
    have hcocyc : IsLocallyZeroASCochain 1 (rawASCoboundary 0 φ) := by
      have hc2 : asCoboundary Z 0 c.1 = 0 := c.2
      rw [← asCochainMk_eq_zero_iff, ← asCoboundary_asCochainMk, hcφ, hc2]
    have hc_eq : c = ⟨asCochainMk φ, mem_asCocycleSubgroup_iff.mpr (by
        rw [asCoboundary_asCochainMk, asCochainMk_eq_zero_iff]; exact hcocyc)⟩ :=
      Subtype.ext hcφ.symm
    rw [hc_eq, asCohomology_zero_eq_aug_iff φ hcocyc]
    let f : Z → ℤ := fun z ↦ φ (fun _ ↦ z)
    have hloc_const : IsLocallyConstant f := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro z
      obtain ⟨V, hVo, hzV, hVz⟩ := isLocallyZeroASCochain_iff_forall.mp hcocyc z
      filter_upwards [hVo.mem_nhds hzV] with w hw
      have h0 := hVz ![z, w] (by
        rintro _ ⟨i, rfl⟩; fin_cases i <;> assumption)
      rw [rawASCoboundary_def] at h0
      have hsum : (∑ i : Fin 2, (-1 : ℤ) ^ (i : ℕ) * φ (![z, w] ∘ i.succAbove)) =
          φ (fun _ ↦ w) - φ (fun _ ↦ z) := by
        rw [Fin.sum_univ_two, Fin.val_zero, Fin.val_one]
        have h_0 : (![z, w] ∘ (0 : Fin 2).succAbove) = fun _ : Fin 1 ↦ w :=
          funext fun i ↦ by fin_cases i; rfl
        have h_1 : (![z, w] ∘ (1 : Fin 2).succAbove) = fun _ : Fin 1 ↦ z :=
          funext fun i ↦ by fin_cases i; rfl
        rw [h_0, h_1]
        ring
      rw [hsum] at h0
      dsimp only [f]
      omega
    refine ⟨f z₀, isLocallyZeroASCochain_iff_forall.mpr fun z ↦ ⟨univ, isOpen_univ, trivial,
      fun x _ ↦ ?_⟩⟩
    have hconst := hloc_const.apply_eq_of_preconnectedSpace (x 0) z₀
    have hx : φ x = f (x 0) := congrArg φ (funext fun i ↦ by fin_cases i; rfl)
    simp only [Pi.sub_apply, constRawASCochain_apply, hx, hconst, sub_self]

end PreconnectedZero

/-! ### 2. Functoriality, Closed-Pair Excision, Triple Vanishing, and Closed-Pair LES -/

section ExcisionAndTriple

/-- Identity pair map induces the identity on `RelASCohomology`. -/
theorem relASCohomologyMap_id {Z : Type u} [TopologicalSpace Z] {A : Set Z}
    (hA : ContinuousMap.id Z '' A ⊆ A) (k : ℕ) :
    relASCohomologyMap (ContinuousMap.id Z) hA k = AddMonoidHom.id _ := by
  refine AddMonoidHom.ext fun x ↦ ?_
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk'_surjective (relASCoboundarySubgroup Z A k) x
  rw [relASCohomologyMap_mk, AddMonoidHom.id_apply]
  refine congrArg (QuotientAddGroup.mk' (relASCoboundarySubgroup Z A k))
    (Subtype.ext (Subtype.ext ?_))
  change asCochainMap (ContinuousMap.id Z) k u.1.1 = u.1.1
  rw [asCochainMap_id, AddMonoidHom.id_apply]

/-- Contravariant composition law for `relASCohomologyMap`. -/
theorem relASCohomologyMap_comp {Z₁ : Type w} {Z₂ : Type v} {Z₃ : Type u}
    [TopologicalSpace Z₁] [TopologicalSpace Z₂] [TopologicalSpace Z₃]
    {A₁ : Set Z₁} {A₂ : Set Z₂} {A₃ : Set Z₃}
    (F : C(Z₁, Z₂)) (G : C(Z₂, Z₃)) (hF : F '' A₁ ⊆ A₂) (hG : G '' A₂ ⊆ A₃) (k : ℕ) :
    relASCohomologyMap (G.comp F) (by
      rintro _ ⟨a, ha, rfl⟩; exact hG ⟨F a, hF ⟨a, ha, rfl⟩, rfl⟩) k =
      (relASCohomologyMap F hF k).comp (relASCohomologyMap G hG k) := by
  refine AddMonoidHom.ext fun x ↦ ?_
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk'_surjective (relASCoboundarySubgroup Z₃ A₃ k) x
  simp only [AddMonoidHom.comp_apply, relASCohomologyMap_mk]
  refine congrArg (QuotientAddGroup.mk' (relASCoboundarySubgroup Z₁ A₁ k))
    (Subtype.ext (Subtype.ext ?_))
  change asCochainMap (G.comp F) k u.1.1 = asCochainMap F k (asCochainMap G k u.1.1)
  rw [asCochainMap_comp, AddMonoidHom.comp_apply]

private lemma relASCohomologyMap_comp_eq_id {X₁ : Type v} {X₂ : Type u}
    [TopologicalSpace X₁] [TopologicalSpace X₂] {B₁ : Set X₁} {B₂ : Set X₂}
    (f₁ : C(X₁, X₂)) (f₂ : C(X₂, X₁)) (hf₁ : f₁ '' B₁ ⊆ B₂) (hf₂ : f₂ '' B₂ ⊆ B₁)
    (hcmp : f₂.comp f₁ = ContinuousMap.id X₁) (k : ℕ) :
    (relASCohomologyMap f₁ hf₁ k).comp (relASCohomologyMap f₂ hf₂ k) = AddMonoidHom.id _ := by
  rw [← relASCohomologyMap_comp f₁ f₂ hf₁ hf₂ k]
  have hid : ContinuousMap.id X₁ '' B₁ ⊆ B₁ := by rintro _ ⟨a, ha, rfl⟩; exact ha
  have hcongr : ∀ {g₁ g₂ : C(X₁, X₁)} (_ : g₁ = g₂) (hg₁ : g₁ '' B₁ ⊆ B₁)
      (hg₂ : g₂ '' B₁ ⊆ B₁), relASCohomologyMap g₁ hg₁ k = relASCohomologyMap g₂ hg₂ k := by
    rintro g₁ _ rfl _ _; rfl
  rw [hcongr hcmp _ hid, relASCohomologyMap_id]

/-- Homeomorphism between two topological pairs induces a bijection on `RelASCohomology`. -/
theorem relASCohomology_bijective_of_homeomorph {Z₁ : Type v} {Z₂ : Type u}
    [TopologicalSpace Z₁] [TopologicalSpace Z₂] {A₁ : Set Z₁} {A₂ : Set Z₂}
    (e : Z₁ ≃ₜ Z₂) (he : e '' A₁ = A₂) (k : ℕ) :
    let F : C(Z₁, Z₂) := ⟨e, e.continuous⟩
    have hF : F '' A₁ ⊆ A₂ := he.le
    Function.Bijective (relASCohomologyMap F hF k) := by
  intro F hF
  let G : C(Z₂, Z₁) := ⟨e.symm, e.symm.continuous⟩
  have hG : G '' A₂ ⊆ A₁ := by
    rintro _ ⟨z₂, hz₂, rfl⟩; rw [← he] at hz₂; obtain ⟨z₁, hz₁, rfl⟩ := hz₂
    change e.symm (e z₁) ∈ A₁; rwa [e.symm_apply_apply]
  have h1 := relASCohomologyMap_comp_eq_id F G hF hG (by ext x; exact e.symm_apply_apply x) k
  have h2 := relASCohomologyMap_comp_eq_id G F hG hF (by ext y; exact e.apply_symm_apply y) k
  exact ⟨fun a b hab ↦ by
      have := congrArg (relASCohomologyMap G hG k) hab
      simpa [← AddMonoidHom.comp_apply, h2] using this,
    fun y ↦ ⟨relASCohomologyMap G hG k y, by simp [← AddMonoidHom.comp_apply, h1]⟩⟩

private noncomputable def exciseExtendRaw {Z : Type u}
    (A W : Set Z) (m : ℕ) (ψ : (Fin (m + 1) → (Wᶜ : Set Z)) → ℤ) :
    (Fin (m + 1) → Z) → ℤ := by
  classical
  exact fun x ↦
    if ∀ i, x i ∈ A then 0
    else if hx : ∀ i, x i ∈ Wᶜ then ψ (fun i ↦ ⟨x i, hx i⟩)
    else 0

private lemma exciseExtendRaw_of_forall_mem_A {Z : Type u}
    (A W : Set Z) (m : ℕ) (ψ : (Fin (m + 1) → (Wᶜ : Set Z)) → ℤ)
    {x : Fin (m + 1) → Z} (hx : ∀ i, x i ∈ A) :
    exciseExtendRaw A W m ψ x = 0 := by
  classical
  dsimp only [exciseExtendRaw]
  rw [ite_eq_left_iff]
  exact fun h ↦ absurd hx h

private lemma exciseExtendRaw_of_not_A_of_Wc {Z : Type u}
    (A W : Set Z) (m : ℕ) (ψ : (Fin (m + 1) → (Wᶜ : Set Z)) → ℤ)
    {x : Fin (m + 1) → Z} (hnotA : ¬ ∀ i, x i ∈ A) (hxW : ∀ i, x i ∈ Wᶜ) :
    exciseExtendRaw A W m ψ x = ψ (fun i ↦ ⟨x i, hxW i⟩) := by
  classical
  dsimp only [exciseExtendRaw]
  split_ifs; rfl

private lemma exciseExtendRaw_locallyZero_diff {Z : Type u} [TopologicalSpace Z]
    {A W : Set Z} (hA : IsClosed A) (m : ℕ)
    {ψ : (Fin (m + 1) → (Wᶜ : Set Z)) → ℤ}
    (hψA : IsLocallyZeroASCochain m
      (fun x : Fin (m + 1) → {y : (Wᶜ : Set Z) | y.1 ∈ A} ↦ ψ (Subtype.val ∘ x))) :
    IsLocallyZeroASCochain m
      (fun x : Fin (m + 1) → (Wᶜ : Set Z) ↦ exciseExtendRaw A W m ψ (Subtype.val ∘ x) - ψ x) := by
  rw [isLocallyZeroASCochain_iff_forall] at hψA ⊢
  intro y
  by_cases hyA : y.1 ∈ A
  · obtain ⟨V, hVo, hyV, hVz⟩ := hψA ⟨y, hyA⟩
    obtain ⟨U, hUo, hU_eq⟩ := isOpen_induced_iff.mp hVo
    have hyU : y ∈ U := by rw [← hU_eq] at hyV; exact hyV
    refine ⟨U, hUo, hyU, fun x hx ↦ ?_⟩
    by_cases hallA : ∀ i, (Subtype.val ∘ x) i ∈ A
    · rw [exciseExtendRaw_of_forall_mem_A A W m ψ hallA]
      let xA : Fin (m + 1) → {z : (Wᶜ : Set Z) | z.1 ∈ A} := fun i ↦ ⟨x i, hallA i⟩
      have h0 : ψ x = 0 := hVz xA (by
        rintro _ ⟨i, rfl⟩
        rw [← hU_eq]
        exact hx ⟨i, rfl⟩)
      omega
    · have hxW : ∀ i, (Subtype.val ∘ x) i ∈ Wᶜ := fun i ↦ (x i).2
      rw [exciseExtendRaw_of_not_A_of_Wc A W m ψ hallA hxW]
      have hfn : (fun i ↦ (⟨(Subtype.val ∘ x) i, hxW i⟩ : (Wᶜ : Set Z))) = x :=
        funext fun i ↦ Subtype.ext rfl
      rw [hfn, sub_self]
  · refine ⟨Subtype.val ⁻¹' Aᶜ, hA.isOpen_compl.preimage continuous_subtype_val, hyA,
      fun x hx ↦ ?_⟩
    have hnotA : ¬ ∀ i, (Subtype.val ∘ x) i ∈ A := fun hall ↦ hx ⟨0, rfl⟩ (hall 0)
    have hxW : ∀ i, (Subtype.val ∘ x) i ∈ Wᶜ := fun i ↦ (x i).2
    rw [exciseExtendRaw_of_not_A_of_Wc A W m ψ hnotA hxW]
    have hfn : (fun i ↦ (⟨(Subtype.val ∘ x) i, hxW i⟩ : (Wᶜ : Set Z))) = x :=
      funext fun i ↦ Subtype.ext rfl
    rw [hfn, sub_self]

private lemma exciseExtendRaw_mem_rel {Z : Type u} [TopologicalSpace Z]
    (A W : Set Z) (m : ℕ) (ψ : (Fin (m + 1) → (Wᶜ : Set Z)) → ℤ) :
    asCochainMk (exciseExtendRaw A W m ψ) ∈ relASCochainSubgroup Z A m := by
  rw [mem_relASCochainSubgroup_iff]
  refine ⟨{univ}, by simp, sUnion_singleton univ, fun _ _ x _ ↦ ?_⟩
  exact exciseExtendRaw_of_forall_mem_A A W m ψ fun i ↦ (x i).2

private lemma exciseExtendRaw_locallyZero_of_locallyZero {Z : Type u} [TopologicalSpace Z]
    {A W : Set Z} (hW : closure W ⊆ interior A) (m : ℕ)
    {ψ : (Fin (m + 1) → (Wᶜ : Set Z)) → ℤ}
    (hψ : IsLocallyZeroASCochain m ψ) :
    IsLocallyZeroASCochain m (exciseExtendRaw A W m ψ) := by
  classical
  rw [isLocallyZeroASCochain_iff_forall] at hψ ⊢
  intro z
  by_cases hzW : z ∈ closure W
  · refine ⟨interior A, isOpen_interior, hW hzW, fun x hx ↦ ?_⟩
    exact exciseExtendRaw_of_forall_mem_A A W m ψ fun i ↦ interior_subset (hx ⟨i, rfl⟩)
  · have hzWc : z ∈ Wᶜ := fun hw ↦ hzW (subset_closure hw)
    obtain ⟨U, hUo, hzU, hUz⟩ := hψ ⟨z, hzWc⟩
    obtain ⟨G, hGo, hG_eq⟩ := isOpen_induced_iff.mp hUo
    have hzG : z ∈ G := by rw [← hG_eq] at hzU; exact hzU
    refine ⟨G ∩ (closure W)ᶜ, hGo.inter isClosed_closure.isOpen_compl,
      ⟨hzG, hzW⟩, fun x hx ↦ ?_⟩
    dsimp only [exciseExtendRaw]
    split_ifs with hallA hxWc
    · rfl
    · exact hUz (fun i ↦ ⟨x i, hxWc i⟩) (by
        rintro _ ⟨i, rfl⟩
        rw [← hG_eq]
        exact (hx ⟨i, rfl⟩).1)
    · rfl

private lemma exciseExtendRaw_coboundary_diff_locallyZero {Z : Type u} [TopologicalSpace Z]
    {A W : Set Z} (hA : IsClosed A) (hW : closure W ⊆ interior A) (m : ℕ)
    {ψ : (Fin (m + 1) → (Wᶜ : Set Z)) → ℤ}
    (hψA : IsLocallyZeroASCochain m
      (fun x : Fin (m + 1) → {y : (Wᶜ : Set Z) | y.1 ∈ A} ↦ ψ (Subtype.val ∘ x))) :
    IsLocallyZeroASCochain (m + 1)
      (rawASCoboundary m (exciseExtendRaw A W m ψ) -
        exciseExtendRaw A W (m + 1) (rawASCoboundary m ψ)) := by
  classical
  let ψ' : (Fin (m + 1) → (Wᶜ : Set Z)) → ℤ :=
    fun x ↦ exciseExtendRaw A W m ψ (Subtype.val ∘ x)
  have hdiff : IsLocallyZeroASCochain m (ψ' - ψ) := exciseExtendRaw_locallyZero_diff hA m hψA
  have hd_diff : IsLocallyZeroASCochain (m + 1)
      (exciseExtendRaw A W (m + 1) (rawASCoboundary m ψ') -
        exciseExtendRaw A W (m + 1) (rawASCoboundary m ψ)) := by
    have h1 := exciseExtendRaw_locallyZero_of_locallyZero hW (m + 1) hdiff.rawASCoboundary
    convert h1 using 1
    ext x
    simp only [Pi.sub_apply, exciseExtendRaw]
    split_ifs with hallA hxWc
    · ring
    · have hsub : rawASCoboundary m (ψ' - ψ) = rawASCoboundary m ψ' - rawASCoboundary m ψ :=
        map_sub (rawASCoboundaryHom (Wᶜ : Set Z) m) ψ' ψ
      exact (congrFun hsub (fun i ↦ ⟨x i, hxWc i⟩)).symm
    · ring
  suffices hmain : IsLocallyZeroASCochain (m + 1)
      (rawASCoboundary m (exciseExtendRaw A W m ψ) -
        exciseExtendRaw A W (m + 1) (rawASCoboundary m ψ')) by
    have hadd := hmain.add hd_diff
    convert hadd using 1
    ext x; simp only [Pi.add_apply, Pi.sub_apply]; ring
  rw [isLocallyZeroASCochain_iff_forall]
  intro z
  by_cases hzW : z ∈ closure W
  · refine ⟨interior A, isOpen_interior, hW hzW, fun x hx ↦ ?_⟩
    have hallA : ∀ j, x j ∈ A := fun j ↦ interior_subset (hx ⟨j, rfl⟩)
    simp only [Pi.sub_apply, exciseExtendRaw_of_forall_mem_A A W (m + 1) _ hallA, sub_zero,
      rawASCoboundary_def]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [exciseExtendRaw_of_forall_mem_A A W m ψ (x := x ∘ j.succAbove)
      (fun i ↦ hallA (j.succAbove i)), mul_zero]
  · refine ⟨(closure W)ᶜ, isClosed_closure.isOpen_compl, hzW, fun x hx ↦ ?_⟩
    have hxWc : ∀ j, x j ∈ Wᶜ := fun j hw ↦ hx ⟨j, rfl⟩ (subset_closure hw)
    simp only [Pi.sub_apply]
    by_cases hallA : ∀ j, x j ∈ A
    · rw [exciseExtendRaw_of_forall_mem_A A W (m + 1) _ hallA, sub_zero, rawASCoboundary_def]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [exciseExtendRaw_of_forall_mem_A A W m ψ (x := x ∘ j.succAbove)
        (fun i ↦ hallA (j.succAbove i)), mul_zero]
    · rw [exciseExtendRaw_of_not_A_of_Wc A W (m + 1) _ hallA hxWc,
        rawASCoboundary_def, rawASCoboundary_def, sub_eq_zero]
      exact Finset.sum_congr rfl fun _ _ ↦ rfl

private lemma exciseExtendRaw_self_locallyZero_diff {Z : Type u} [TopologicalSpace Z]
    {A W : Set Z} (hA : IsClosed A) (hW : closure W ⊆ interior A) (m : ℕ)
    {φ : (Fin (m + 1) → Z) → ℤ}
    (hφA : IsLocallyZeroASCochain m (fun x : Fin (m + 1) → A ↦ φ (Subtype.val ∘ x))) :
    IsLocallyZeroASCochain m
      (exciseExtendRaw A W m (fun x : Fin (m + 1) → (Wᶜ : Set Z) ↦ φ (Subtype.val ∘ x)) - φ) := by
  rw [isLocallyZeroASCochain_iff_forall] at hφA ⊢
  intro z
  by_cases hzA : z ∈ A
  · obtain ⟨V, hVo, hzV, hVz⟩ := hφA ⟨z, hzA⟩
    obtain ⟨U, hUo, hU_eq⟩ := isOpen_induced_iff.mp hVo
    have hzU : z ∈ U := by rw [← hU_eq] at hzV; exact hzV
    by_cases hzW : z ∈ closure W
    · refine ⟨U ∩ interior A, hUo.inter isOpen_interior,
        ⟨hzU, hW hzW⟩, fun x hx ↦ ?_⟩
      have hallA : ∀ i, x i ∈ A := fun i ↦ interior_subset (hx ⟨i, rfl⟩).2
      simp only [Pi.sub_apply, exciseExtendRaw_of_forall_mem_A A W m _ hallA]
      let xA : Fin (m + 1) → A := fun i ↦ ⟨x i, hallA i⟩
      have h0 : φ x = 0 := hVz xA (by
        rintro _ ⟨i, rfl⟩
        rw [← hU_eq]
        exact (hx ⟨i, rfl⟩).1)
      omega
    · refine ⟨U ∩ (closure W)ᶜ, hUo.inter isClosed_closure.isOpen_compl,
        ⟨hzU, hzW⟩, fun x hx ↦ ?_⟩
      simp only [Pi.sub_apply]
      have hxWc : ∀ i, x i ∈ Wᶜ := fun i hw ↦ (hx ⟨i, rfl⟩).2 (subset_closure hw)
      by_cases hallA : ∀ i, x i ∈ A
      · rw [exciseExtendRaw_of_forall_mem_A A W m _ hallA]
        let xA : Fin (m + 1) → A := fun i ↦ ⟨x i, hallA i⟩
        have h0 : φ x = 0 := hVz xA (by
          rintro _ ⟨i, rfl⟩
          rw [← hU_eq]
          exact (hx ⟨i, rfl⟩).1)
        omega
      · rw [exciseExtendRaw_of_not_A_of_Wc A W m _ hallA hxWc]
        exact sub_self (φ x)
  · have hzWc : z ∉ closure W := fun hw ↦ hzA (interior_subset (hW hw))
    refine ⟨Aᶜ ∩ (closure W)ᶜ, hA.isOpen_compl.inter isClosed_closure.isOpen_compl,
      ⟨hzA, hzWc⟩, fun x hx ↦ ?_⟩
    simp only [Pi.sub_apply]
    have hnotA : ¬ ∀ i, x i ∈ A := fun hall ↦ (hx ⟨0, rfl⟩).1 (hall 0)
    have hxWc : ∀ i, x i ∈ Wᶜ := fun i hw ↦ (hx ⟨i, rfl⟩).2 (subset_closure hw)
    rw [exciseExtendRaw_of_not_A_of_Wc A W m _ hnotA hxWc]
    exact sub_self (φ x)

private noncomputable def exciseExtendCochain {Z : Type u} [TopologicalSpace Z]
    {A W : Set Z} (hW : closure W ⊆ interior A) (m : ℕ) :
    ASCochain (Wᶜ : Set Z) m →+ RelASCochain Z A m :=
  QuotientAddGroup.lift (asLocallyZeroSubgroup (Wᶜ : Set Z) m)
    { toFun := fun ψ ↦ ⟨asCochainMk (exciseExtendRaw A W m ψ), exciseExtendRaw_mem_rel A W m ψ⟩
      map_zero' := Subtype.ext <| by
        change asCochainMk (exciseExtendRaw A W m 0) = 0
        rw [asCochainMk_eq_zero_iff]
        exact exciseExtendRaw_locallyZero_of_locallyZero hW m (isLocallyZeroASCochain_zero m)
      map_add' := fun ψ₁ ψ₂ ↦ Subtype.ext <| by
        classical
        change asCochainMk (exciseExtendRaw A W m (ψ₁ + ψ₂)) =
          asCochainMk (exciseExtendRaw A W m ψ₁) + asCochainMk (exciseExtendRaw A W m ψ₂)
        rw [← map_add]
        refine congrArg asCochainMk (funext fun x ↦ ?_)
        simp only [exciseExtendRaw, Pi.add_apply]
        split_ifs <;> ring }
    fun ψ hψ ↦ Subtype.ext <| by
      change asCochainMk (exciseExtendRaw A W m ψ) = 0
      rw [asCochainMk_eq_zero_iff]
      exact exciseExtendRaw_locallyZero_of_locallyZero hW m hψ

/-- **Closed-pair excision for Alexander–Spanier cohomology**: if `A ⊆ Z` is closed and `W ⊆ Z`
satisfies `closure W ⊆ interior A`, then the inclusion `(Z \ W, A \ W) → (Z, A)` induces an
isomorphism on `RelASCohomology` in every degree `k : ℕ`. -/
theorem relASCohomology_excision_bijective {Z : Type u} [TopologicalSpace Z]
    {A W : Set Z} (hA : IsClosed A) (hW : closure W ⊆ interior A) (k : ℕ) :
    let ι : C((Wᶜ : Set Z), Z) := ⟨Subtype.val, continuous_subtype_val⟩
    have hι : ι '' {x : (Wᶜ : Set Z) | x.1 ∈ A} ⊆ A := by rintro _ ⟨x, hx, rfl⟩; exact hx
    Function.Bijective (relASCohomologyMap ι hι k) := by
  intro ι hι
  let A' : Set (Wᶜ : Set Z) := {x : (Wᶜ : Set Z) | x.1 ∈ A}
  have hleft : ∀ (m : ℕ) (c : RelASCochain Z A m),
      exciseExtendCochain hW m (asCochainMap ι m c.1) = c := fun m c ↦ by
    obtain ⟨φ, hcφ⟩ := QuotientAddGroup.mk'_surjective (asLocallyZeroSubgroup Z m) c.1
    change asCochainMk φ = c.1 at hcφ
    have hφA : IsLocallyZeroASCochain m (fun x : Fin (m + 1) → A ↦ φ (Subtype.val ∘ x)) :=
      mem_relASCochainSubgroup_iff.mp (hcφ ▸ c.2)
    apply Subtype.ext
    rw [← hcφ, asCochainMap_asCochainMk]
    change asCochainMk (exciseExtendRaw A W m (fun x ↦ φ (ι ∘ x))) = asCochainMk φ
    rw [← sub_eq_zero, ← map_sub, asCochainMk_eq_zero_iff]
    exact exciseExtendRaw_self_locallyZero_diff hA hW m hφA
  have hright : ∀ (m : ℕ) (d : RelASCochain (Wᶜ : Set Z) A' m),
      asCochainMap ι m (exciseExtendCochain hW m d.1).1 = d.1 := fun m d ↦ by
    obtain ⟨ψ, hdψ⟩ := QuotientAddGroup.mk'_surjective (asLocallyZeroSubgroup (Wᶜ : Set Z) m) d.1
    change asCochainMk ψ = d.1 at hdψ
    have hψA : IsLocallyZeroASCochain m (fun x : Fin (m + 1) → A' ↦ ψ (Subtype.val ∘ x)) :=
      mem_relASCochainSubgroup_iff.mp (hdψ ▸ d.2)
    rw [← hdψ]
    change asCochainMap ι m (asCochainMk (exciseExtendRaw A W m ψ)) = asCochainMk ψ
    rw [asCochainMap_asCochainMk, ← sub_eq_zero, ← map_sub, asCochainMk_eq_zero_iff]
    exact exciseExtendRaw_locallyZero_diff hA m hψA
  have hcomm_d : ∀ (m : ℕ) (d : RelASCochain (Wᶜ : Set Z) A' m),
      relASCoboundary Z A m (exciseExtendCochain hW m d.1) =
        exciseExtendCochain hW (m + 1) (relASCoboundary (Wᶜ : Set Z) A' m d).1 := fun m d ↦ by
    obtain ⟨ψ, hdψ⟩ := QuotientAddGroup.mk'_surjective (asLocallyZeroSubgroup (Wᶜ : Set Z) m) d.1
    change asCochainMk ψ = d.1 at hdψ
    have hψA : IsLocallyZeroASCochain m (fun x : Fin (m + 1) → A' ↦ ψ (Subtype.val ∘ x)) :=
      mem_relASCochainSubgroup_iff.mp (hdψ ▸ d.2)
    apply Subtype.ext
    change asCoboundary Z m (exciseExtendCochain hW m d.1).1 =
      (exciseExtendCochain hW (m + 1) (asCoboundary (Wᶜ : Set Z) m d.1)).1
    rw [← hdψ, asCoboundary_asCochainMk]
    change asCoboundary Z m (asCochainMk (exciseExtendRaw A W m ψ)) =
      asCochainMk (exciseExtendRaw A W (m + 1) (rawASCoboundary m ψ))
    rw [asCoboundary_asCochainMk, ← sub_eq_zero, ← map_sub, asCochainMk_eq_zero_iff]
    exact exciseExtendRaw_coboundary_diff_locallyZero hA hW m hψA
  refine ⟨?_, ?_⟩
  · rw [← AddMonoidHom.ker_eq_bot_iff, AddSubgroup.eq_bot_iff_forall]
    intro x hx
    obtain ⟨u, rfl⟩ := QuotientAddGroup.mk'_surjective (relASCoboundarySubgroup Z A k) x
    rw [AddMonoidHom.mem_ker, relASCohomologyMap_mk] at hx
    have hx' := (QuotientAddGroup.eq_zero_iff _).mp hx
    cases k with
    | zero =>
      change _ = (0 : relASCocycleSubgroup (Wᶜ : Set Z) A' 0) at hx'
      have h0 : asCochainMap ι 0 u.1.1 = 0 := congrArg (fun v ↦ v.1.1) hx'
      have hu0 : u.1 = 0 := by rw [← hleft 0 u.1, h0, map_zero]
      exact (QuotientAddGroup.eq_zero_iff u).mpr (Subtype.ext hu0)
    | succ k =>
      rw [mem_relASCoboundarySubgroup_succ_iff] at hx'
      obtain ⟨b, hb⟩ := hx'
      refine (QuotientAddGroup.eq_zero_iff u).mpr
        ((mem_relASCoboundarySubgroup_succ_iff k).mpr ⟨exciseExtendCochain hW k b.1, ?_⟩)
      rw [hcomm_d k b, hb]
      exact hleft (k + 1) u.1
  · intro y
    obtain ⟨v, rfl⟩ := QuotientAddGroup.mk'_surjective (relASCoboundarySubgroup (Wᶜ : Set Z) A' k) y
    have hv_cocyc : relASCoboundary Z A k (exciseExtendCochain hW k v.1.1) = 0 := by
      rw [hcomm_d k v.1, show relASCoboundary (Wᶜ : Set Z) A' k v.1 = 0 from v.2]
      exact map_zero _
    refine ⟨QuotientAddGroup.mk' (relASCoboundarySubgroup Z A k)
      ⟨exciseExtendCochain hW k v.1.1, hv_cocyc⟩, ?_⟩
    rw [relASCohomologyMap_mk]
    refine congrArg (QuotientAddGroup.mk' (relASCoboundarySubgroup (Wᶜ : Set Z) A' k))
      (Subtype.ext (Subtype.ext ?_))
    exact hright k v.1

/-- **Triple vanishing for relative Alexander–Spanier cohomology**: for subsets `A ⊆ B ⊆ Z`, if
both `RelASCohomology Z B k` and `RelASCohomology B {b : B | b.1 ∈ A} k` are subsingletons, then
`RelASCohomology Z A k` is a subsingleton. -/
theorem subsingleton_relASCohomology_of_triple {Z : Type u} [TopologicalSpace Z]
    {A B : Set Z} (hAB : A ⊆ B) (k : ℕ)
    (hZB : Subsingleton (RelASCohomology Z B k))
    (hBA : Subsingleton (RelASCohomology B {b : B | b.1 ∈ A} k)) :
    Subsingleton (RelASCohomology Z A k) := by
  let ιB : C(B, Z) := ⟨Subtype.val, continuous_subtype_val⟩
  let A_B : Set B := {b : B | b.1 ∈ A}
  have hιB : ιB '' A_B ⊆ A := by rintro _ ⟨b, hb, rfl⟩; exact hb
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk'_surjective (relASCoboundarySubgroup Z A k) x
  have hres0 : relASCohomologyMap ιB hιB k
      (QuotientAddGroup.mk' (relASCoboundarySubgroup Z A k) u) = 0 := hBA.elim _ 0
  rw [relASCohomologyMap_mk] at hres0
  have hres0' := (QuotientAddGroup.eq_zero_iff _).mp hres0
  cases k with
  | zero =>
    change _ = (0 : relASCocycleSubgroup B A_B 0) at hres0'
    have hB0 : asRestrict Z B 0 u.1.1 = 0 := congrArg (fun v ↦ v.1.1) hres0'
    have hu_d0 : asCoboundary Z 0 u.1.1 = 0 := congrArg Subtype.val u.2
    let uB : relASCocycleSubgroup Z B 0 := ⟨⟨u.1.1, hB0⟩, Subtype.ext hu_d0⟩
    have huB0 : QuotientAddGroup.mk' (relASCoboundarySubgroup Z B 0) uB = 0 :=
      hZB.elim _ 0
    have huB0' := (QuotientAddGroup.eq_zero_iff uB).mp huB0
    have hu0 : u.1.1 = 0 := congrArg (fun v : relASCocycleSubgroup Z B 0 ↦ v.1.1) huB0'
    exact (QuotientAddGroup.eq_zero_iff u).mpr (Subtype.ext (Subtype.ext hu0))
  | succ k =>
    rw [mem_relASCoboundarySubgroup_succ_iff] at hres0'
    obtain ⟨b, hb⟩ := hres0'
    obtain ⟨ψ, hbψ⟩ := QuotientAddGroup.mk'_surjective (asLocallyZeroSubgroup B k) b.1
    change asCochainMk ψ = b.1 at hbψ
    have hψA : IsLocallyZeroASCochain k (fun y : Fin (k + 1) → A_B ↦ ψ (Subtype.val ∘ y)) :=
      mem_relASCochainSubgroup_iff.mp (hbψ ▸ b.2)
    let bZ_raw := zeroExtendRawCochain B k ψ
    have hbZ_relA : asCochainMk bZ_raw ∈ relASCochainSubgroup Z A k := by
      classical
      rw [mem_relASCochainSubgroup_iff]
      convert hψA.comp (f := (⟨fun a : A ↦ ⟨⟨a.1, hAB a.2⟩, a.2⟩,
        Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _⟩ : C(A, A_B)))
        using 1
      ext y
      let yB : Fin (k + 1) → B := fun i ↦ ⟨(y i).1, hAB (y i).2⟩
      have hy_eq : (Subtype.val ∘ y : Fin (k + 1) → Z) = Subtype.val ∘ yB := rfl
      change zeroExtendRawCochain B k ψ (Subtype.val ∘ y) = _
      rw [hy_eq, zeroExtendRawCochain_restrict B k ψ yB]; rfl
    let bZ : RelASCochain Z A k := ⟨asCochainMk bZ_raw, hbZ_relA⟩
    have hbZ_resB : asRestrict Z B k bZ.1 = b.1 := by
      change asRestrict Z B k (asCochainMk (zeroExtendRawCochain B k ψ)) = b.1
      rw [asRestrict_asCochainMk, ← hbψ]
      exact congrArg asCochainMk (funext fun y ↦ zeroExtendRawCochain_restrict B k ψ y)
    let u' : RelASCochain Z A (k + 1) := u.1 - relASCoboundary Z A k bZ
    have hu'_B : u'.1 ∈ relASCochainSubgroup Z B (k + 1) := by
      rw [← asRestrict_eq_zero_iff_mem]
      change asRestrict Z B (k + 1) (u.1.1 - asCoboundary Z k bZ.1) = 0
      rw [map_sub]
      change asCochainMap ιB (k + 1) u.1.1 -
        asCochainMap ιB (k + 1) (asCoboundary Z k bZ.1) = 0
      rw [← asCoboundary_asCochainMap]
      change asCochainMap ιB (k + 1) u.1.1 - asCoboundary B k (asRestrict Z B k bZ.1) = 0
      rw [hbZ_resB]
      have hb' : asCoboundary B k b.1 = asCochainMap ιB (k + 1) u.1.1 :=
        congrArg Subtype.val hb
      rw [hb', sub_self]
    have hu'_cocyc : asCoboundary Z (k + 1) u'.1 = 0 := by
      change asCoboundary Z (k + 1) (u.1.1 - asCoboundary Z k bZ.1) = 0
      rw [map_sub, show asCoboundary Z (k + 1) u.1.1 = 0 from congrArg Subtype.val u.2,
        asCoboundary_asCoboundary, sub_self]
    let uB : relASCocycleSubgroup Z B (k + 1) :=
      ⟨⟨u'.1, hu'_B⟩, Subtype.ext hu'_cocyc⟩
    have huB0 : QuotientAddGroup.mk' (relASCoboundarySubgroup Z B (k + 1)) uB = 0 :=
      hZB.elim _ 0
    obtain ⟨w, hw⟩ := (mem_relASCoboundarySubgroup_succ_iff k).mp
      ((QuotientAddGroup.eq_zero_iff uB).mp huB0)
    have hw_relA : w.1 ∈ relASCochainSubgroup Z A k := by
      have hwB : asRestrict Z B k w.1 = 0 := w.2
      rw [← asRestrict_eq_zero_iff_mem]
      have hfac : (⟨Subtype.val, continuous_subtype_val⟩ : C(A, Z)) =
          ιB.comp ⟨fun a : A ↦ ⟨a.1, hAB a.2⟩, continuous_subtype_val.subtype_mk _⟩ := rfl
      change asCochainMap ⟨Subtype.val, continuous_subtype_val⟩ k w.1 = 0
      rw [hfac, asCochainMap_comp, AddMonoidHom.comp_apply]
      change asCochainMap _ k (asRestrict Z B k w.1) = 0
      rw [hwB, map_zero]
    refine (QuotientAddGroup.eq_zero_iff u).mpr
      ((mem_relASCoboundarySubgroup_succ_iff k).mpr ⟨bZ + ⟨w.1, hw_relA⟩, ?_⟩)
    apply Subtype.ext
    change asCoboundary Z k (bZ.1 + w.1) = u.1.1
    have hw' : asCoboundary Z k w.1 = u.1.1 - asCoboundary Z k bZ.1 := congrArg Subtype.val hw
    rw [map_add, hw', add_sub_cancel]

/-- **Bijectivity of `asConnectingHom` when the ambient space is acyclic**: if `A ⊆ Z` is closed
and `ReducedASCohomology Z k` and `ReducedASCohomology Z (k + 1)` are both subsingletons, then
`asConnectingHom hA k : ReducedASCohomology A k →+ RelASCohomology Z A (k + 1)` is bijective. -/
theorem asConnectingHom_bijective_of_subsingleton {Z : Type u} [TopologicalSpace Z]
    {A : Set Z} (hA : IsClosed A) (k : ℕ)
    (hZk : Subsingleton (ReducedASCohomology Z k))
    (hZk1 : Subsingleton (ReducedASCohomology Z (k + 1))) :
    Function.Bijective (asConnectingHom hA k) := by
  refine ⟨asConnectingHom_injective_of_subsingleton hA k hZk, fun y ↦ ?_⟩
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk'_surjective (relASCoboundarySubgroup Z A (k + 1)) y
  have hu_cocycZ : u.1.1 ∈ asCocycleSubgroup Z (k + 1) := congrArg Subtype.val u.2
  have hz1 : QuotientAddGroup.mk' (asCoboundarySubgroup Z (k + 1)) ⟨u.1.1, hu_cocycZ⟩ = 0 :=
    hZk1.elim _ 0
  obtain ⟨c, hc⟩ := (mem_asCoboundarySubgroup_succ_iff k).mp
    ((QuotientAddGroup.eq_zero_iff _).mp hz1)
  let b_cochain : ASCochain A k := asRestrict Z A k c
  have hb_cocyc : b_cochain ∈ asCocycleSubgroup A k := by
    rw [mem_asCocycleSubgroup_iff]
    change asCoboundary A k (asCochainMap ⟨Subtype.val, continuous_subtype_val⟩ k c) = 0
    rw [asCoboundary_asCochainMap, hc]
    exact u.1.2
  let b : asCocycleSubgroup A k := ⟨b_cochain, hb_cocyc⟩
  refine ⟨toReducedASCohomology A k (QuotientAddGroup.mk' (asCoboundarySubgroup A k) b), ?_⟩
  rw [asConnectingHom_eq_of_restrict hA k b c rfl]
  exact congrArg (QuotientAddGroup.mk' (relASCoboundarySubgroup Z A (k + 1)))
    (Subtype.ext (Subtype.ext hc))

end ExcisionAndTriple

/-! ### 3. Relative Homotopy Invariance, Euclidean Spheres, and Standard Simplex Pairs -/

section SphereAndSimplex

private def relPrismTuple {W : Type v} {Z : Type u} {k : ℕ} (f g : W → Z)
    (p : Fin (k + 1)) (x : Fin (k + 1) → W) : Fin (k + 2) → Z :=
  fun j ↦ if h : (j : ℕ) ≤ (p : ℕ) then f (x ⟨j, lt_of_le_of_lt h p.isLt⟩)
    else g (x ⟨(j : ℕ) - 1, by omega⟩)

private lemma exists_nat_homotopy_step_dist_lt' {W : Type v} {Z : Type u} [TopologicalSpace W]
    [CompactSpace W] [PseudoMetricSpace Z] (H : C(unitInterval × W, Z)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ (s t : unitInterval) (w : W), |(s : ℝ) - (t : ℝ)| ≤ 1 / (N : ℝ) →
      dist (H (s, w)) (H (t, w)) < ε := by
  have hpt : ∀ (t₀ : unitInterval) (w₀ : W), ∃ (r : ℝ) (U : Set W),
      0 < r ∧ IsOpen U ∧ w₀ ∈ U ∧ ∀ s ∈ Metric.ball t₀ r, ∀ w ∈ U,
        dist (H (s, w)) (H (t₀, w₀)) < ε / 4 := by
    intro t₀ w₀
    obtain ⟨U₀, V₀, hU₀, hV₀, htU, hwV, hsub⟩ := isOpen_prod_iff.mp
      ((Metric.isOpen_ball (x := H (t₀, w₀)) (ε := ε / 4)).preimage H.continuous)
      t₀ w₀ (Metric.mem_ball_self (by positivity))
    obtain ⟨r, hr, hrball⟩ := Metric.isOpen_iff.mp hU₀ t₀ htU
    exact ⟨r, V₀, hr, hV₀, hwV, fun s hs w hw ↦ hsub ⟨hrball hs, hw⟩⟩
  have hslice : ∀ t₀ : unitInterval, ∃ r : ℝ, 0 < r ∧ ∀ (s : unitInterval) (w : W),
      dist s t₀ < r → dist (H (s, w)) (H (t₀, w)) < ε / 2 := by
    intro t₀
    choose r U hr hUo hwU hdist using hpt t₀
    obtain ⟨T, hTcov⟩ := isCompact_univ.elim_finite_subcover U hUo
      (fun w _ ↦ mem_iUnion.mpr ⟨w, hwU w⟩)
    by_cases hTne : T.Nonempty
    · refine ⟨T.inf' hTne r, (Finset.lt_inf'_iff hTne).mpr fun w _ ↦ hr w, fun s w hs ↦ ?_⟩
      obtain ⟨w₀, hw₀T, hww₀⟩ := mem_iUnion₂.mp (hTcov (mem_univ w))
      have hs0 : s ∈ Metric.ball t₀ (r w₀) := lt_of_lt_of_le hs (Finset.inf'_le r hw₀T)
      have h1 := hdist w₀ s hs0 w hww₀
      have h2 := hdist w₀ t₀ (Metric.mem_ball_self (hr w₀)) w hww₀
      linarith [dist_triangle_right (H (s, w)) (H (t₀, w)) (H (t₀, w₀))]
    · rw [Finset.not_nonempty_iff_eq_empty] at hTne
      refine ⟨1, one_pos, fun _ w _ ↦ ?_⟩
      exfalso; have := hTcov (mem_univ w); simp [hTne] at this
  choose rt hrt hdist_t using hslice
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun t ↦ Metric.isOpen_ball (x := t) (ε := rt t))
    (eq_univ_of_forall fun t ↦ mem_iUnion.mpr ⟨t, Metric.mem_ball_self (hrt t)⟩).symm.le
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hδ)
  refine ⟨N + 1, Nat.succ_pos N, fun s t w hst ↦ ?_⟩
  obtain ⟨t₀, ht₀⟩ := hleb s (mem_univ _)
  have hs0 : dist s t₀ < rt t₀ := ht₀ (Metric.mem_ball_self hδ)
  have hst' : dist s t ≤ 1 / ((N : ℝ) + 1) := by
    simpa [Subtype.dist_eq, Real.dist_eq] using hst
  have ht0 : dist t t₀ < rt t₀ := ht₀ (by
    rw [Metric.mem_ball, dist_comm]
    exact hst'.trans_lt (hN.trans (half_lt_self hδ)))
  linarith [dist_triangle_right (H (s, w)) (H (t, w)) (H (t₀, w)),
    hdist_t t₀ s w hs0, hdist_t t₀ t w ht0]

/-- Relative Alexander–Spanier cohomology homotopy invariance on compact pseudometric closed pairs:
if `W` is compact, `Z` is a compact pseudometric space, `A ⊆ Z` is closed, `F, G : C(W, Z)` map
`A' ⊆ W` into `A`, and `H : F.Homotopy G` satisfies `H (t, a') ∈ A` for all `t ∈ I` and `a' ∈ A'`,
then `relASCohomologyMap F hF k = relASCohomologyMap G hG k`. -/
theorem relASCohomologyMap_eq_of_rel_homotopy {W : Type v} {Z : Type u}
    [TopologicalSpace W] [CompactSpace W] [PseudoMetricSpace Z] [CompactSpace Z]
    {A' : Set W} {A : Set Z} (hA : IsClosed A) {F G : C(W, Z)} (hF : F '' A' ⊆ A)
    (hG : G '' A' ⊆ A) (H : ContinuousMap.Homotopy F G)
    (hH : ∀ (t : unitInterval) (a : A'), H (t, a.1) ∈ A) (k : ℕ) :
    relASCohomologyMap F hF k = relASCohomologyMap G hG k := by
  let _ : CompactSpace A := isCompact_iff_compactSpace.mp hA.isCompact
  let slice : unitInterval → C(W, Z) := fun t ↦ H.toContinuousMap.curry t
  have hslice_mem : ∀ t : unitInterval, slice t '' A' ⊆ A := by
    rintro t _ ⟨a, ha, rfl⟩; exact hH t ⟨a, ha⟩
  have hstep_dist : ∀ (f g : C(W, Z)) (hf : f '' A' ⊆ A) (hg : g '' A' ⊆ A)
      (u : relASCocycleSubgroup Z A k) (φ : (Fin (k + 1) → Z) → ℤ) (hcφ : asCochainMk φ = u.1.1)
      {δ : ℝ} (hδ : 0 < δ)
      (hdφ : ∀ x : Fin (k + 2) → Z, (∀ i j, dist (x i) (x j) < δ) → rawASCoboundary k φ x = 0)
      (hdA : ∀ x : Fin (k + 1) → A, (∀ i j, dist (x i) (x j) < δ) → φ (Subtype.val ∘ x) = 0)
      (hfg : ∀ w : W, dist (f w) (g w) < δ / 4),
      relASCohomologyMap f hf k (QuotientAddGroup.mk' (relASCoboundarySubgroup Z A k) u) =
        relASCohomologyMap g hg k (QuotientAddGroup.mk' (relASCoboundarySubgroup Z A k) u) := by
    intro f g hf hg u φ hcφ δ hδ hdφ hdA hfg
    have hP_loc : IsLocallyZeroASCochain k (rawASPrism k f g (rawASCoboundary k φ)) := by
      rw [isLocallyZeroASCochain_iff_forall]
      intro w₀
      let U : Set W := f ⁻¹' Metric.ball (f w₀) (δ / 4) ∩ g ⁻¹' Metric.ball (g w₀) (δ / 4)
      have hUo : IsOpen U :=
        (Metric.isOpen_ball.preimage f.continuous).inter (Metric.isOpen_ball.preimage g.continuous)
      have hw₀ : w₀ ∈ U := ⟨Metric.mem_ball_self (by positivity),
        Metric.mem_ball_self (by positivity)⟩
      refine ⟨U, hUo, hw₀, fun x hx ↦ Finset.sum_eq_zero fun p _ ↦ ?_⟩
      have h0 : rawASCoboundary k φ (relPrismTuple (⇑f) (⇑g) p x) = 0 := by
        refine hdφ _ fun i j ↦ ?_
        have hclose : ∀ r : Fin (k + 2), dist (relPrismTuple (⇑f) (⇑g) p x r) (f w₀) < δ / 2 := by
          intro r
          dsimp only [relPrismTuple]
          split_ifs with hr
          · have h1 : dist (f (x ⟨r, lt_of_le_of_lt hr p.isLt⟩)) (f w₀) < δ / 4 :=
              (hx ⟨⟨r, lt_of_le_of_lt hr p.isLt⟩, rfl⟩).1
            linarith
          · have h1 : dist (g (x ⟨(r : ℕ) - 1, by omega⟩)) (g w₀) < δ / 4 :=
              (hx ⟨⟨(r : ℕ) - 1, by omega⟩, rfl⟩).2
            linarith [dist_triangle_right (g (x ⟨(r : ℕ) - 1, by omega⟩)) (f w₀) (g w₀), hfg w₀]
        linarith [dist_triangle_right (relPrismTuple (⇑f) (⇑g) p x i)
          (relPrismTuple (⇑f) (⇑g) p x j) (f w₀), hclose i, hclose j]
      change (-1 : ℤ) ^ (p : ℕ) * rawASCoboundary k φ (relPrismTuple (⇑f) (⇑g) p x) = 0
      rw [h0, mul_zero]
    cases k with
    | zero =>
      simp only [relASCohomologyMap_mk]
      congr 1; apply Subtype.ext; apply Subtype.ext
      change asCochainMap f 0 u.1.1 = asCochainMap g 0 u.1.1
      rw [← hcφ, asCochainMap_asCochainMk, asCochainMap_asCochainMk]
      symm; rw [← sub_eq_zero, ← map_sub, asCochainMk_eq_zero_iff]
      convert hP_loc using 1
      ext z; exact (rawASPrism_zero_rawASCoboundary f g φ z).symm
    | succ k =>
      simp only [relASCohomologyMap_mk]
      symm; rw [← sub_eq_zero, ← map_sub]
      refine (QuotientAddGroup.eq_zero_iff _).mpr ((mem_relASCoboundarySubgroup_succ_iff k).mpr ?_)
      have hP_rel : asCochainMk (rawASPrism k f g φ) ∈ relASCochainSubgroup W A' k := by
        rw [mem_relASCochainSubgroup_iff, isLocallyZeroASCochain_iff_forall]
        intro a₀
        let U : Set A' := Subtype.val ⁻¹'
          (f ⁻¹' Metric.ball (f a₀.1) (δ / 4) ∩ g ⁻¹' Metric.ball (g a₀.1) (δ / 4))
        have hUo : IsOpen U := ((Metric.isOpen_ball.preimage f.continuous).inter
          (Metric.isOpen_ball.preimage g.continuous)).preimage continuous_subtype_val
        have ha₀ : a₀ ∈ U := ⟨Metric.mem_ball_self (by positivity),
          Metric.mem_ball_self (by positivity)⟩
        refine ⟨U, hUo, ha₀, fun x hx ↦ Finset.sum_eq_zero fun p _ ↦ ?_⟩
        let fA := restrictSubsetMap f hf
        let gA := restrictSubsetMap g hg
        let xA : Fin (k + 2) → A := fun r ↦
          if hr : (r : ℕ) ≤ (p : ℕ) then fA (x ⟨r, lt_of_le_of_lt hr p.isLt⟩)
          else gA (x ⟨(r : ℕ) - 1, by omega⟩)
        have htuple : relPrismTuple (⇑f) (⇑g) p (Subtype.val ∘ x) = Subtype.val ∘ xA := by
          ext r; simp only [relPrismTuple, Function.comp_apply, xA]
          split_ifs <;> rfl
        change (-1 : ℤ) ^ (p : ℕ) * φ (relPrismTuple (⇑f) (⇑g) p (Subtype.val ∘ x)) = 0
        rw [htuple, hdA xA, mul_zero]
        intro i j
        have hclose : ∀ r : Fin (k + 2), dist ((xA r : Z)) (f a₀.1) < δ / 2 := fun r ↦ by
          dsimp only [xA]
          split_ifs with hr
          · have h1 : dist (f (x ⟨r, lt_of_le_of_lt hr p.isLt⟩).1) (f a₀.1) < δ / 4 :=
              (hx ⟨⟨r, lt_of_le_of_lt hr p.isLt⟩, rfl⟩).1
            change dist (f (x ⟨r, lt_of_le_of_lt hr p.isLt⟩).1) (f a₀.1) < δ / 2
            linarith
          · have h1 : dist (g (x ⟨(r : ℕ) - 1, by omega⟩).1) (g a₀.1) < δ / 4 :=
              (hx ⟨⟨(r : ℕ) - 1, by omega⟩, rfl⟩).2
            change dist (g (x ⟨(r : ℕ) - 1, by omega⟩).1) (f a₀.1) < δ / 2
            linarith [dist_triangle_right (g (x ⟨(r : ℕ) - 1, by omega⟩).1) (f a₀.1) (g a₀.1),
              hfg a₀.1]
        simpa [Subtype.dist_eq] using lt_of_le_of_lt
          (dist_triangle_right (xA i : Z) (xA j : Z) (f a₀.1))
          (by linarith [hclose i, hclose j])
      refine ⟨⟨asCochainMk (rawASPrism k f g φ), hP_rel⟩, Subtype.ext ?_⟩
      change asCoboundary W k (asCochainMk (rawASPrism k f g φ)) =
        asCochainMap g (k + 1) u.1.1 - asCochainMap f (k + 1) u.1.1
      rw [← hcφ, asCoboundary_asCochainMk, asCochainMap_asCochainMk, asCochainMap_asCochainMk,
        ← map_sub, ← sub_eq_zero, ← map_sub, asCochainMk_eq_zero_iff]
      convert hP_loc.neg using 1
      ext z
      have hid := rawASCoboundary_rawASPrism_add k (⇑f) (⇑g) φ z
      simp only [Pi.sub_apply, Pi.neg_apply]; linarith
  refine AddMonoidHom.ext fun x ↦ ?_
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk'_surjective (relASCoboundarySubgroup Z A k) x
  obtain ⟨φ, hcφ⟩ := QuotientAddGroup.mk'_surjective (asLocallyZeroSubgroup Z k) u.1.1
  change asCochainMk φ = u.1.1 at hcφ
  have hcocyc : IsLocallyZeroASCochain (k + 1) (rawASCoboundary k φ) := by
    have hu2 : asCoboundary Z k u.1.1 = 0 := congrArg Subtype.val u.2
    rw [← asCochainMk_eq_zero_iff, ← asCoboundary_asCochainMk, hcφ, hu2]
  have hlocA : IsLocallyZeroASCochain k (fun y : Fin (k + 1) → A ↦ φ (Subtype.val ∘ y)) :=
    mem_relASCochainSubgroup_iff.mp (hcφ ▸ u.1.2)
  obtain ⟨δ₁, hδ₁, hdφ₁⟩ := isLocallyZeroASCochain_iff_exists_pos_dist_lt.mp hcocyc
  obtain ⟨δ₂, hδ₂, hdA₂⟩ := isLocallyZeroASCochain_iff_exists_pos_dist_lt.mp hlocA
  let δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hdφ : ∀ y : Fin (k + 2) → Z, (∀ i j, dist (y i) (y j) < δ) → rawASCoboundary k φ y = 0 :=
    fun y hy ↦ hdφ₁ y fun i j ↦ (hy i j).trans_le (min_le_left _ _)
  have hdA : ∀ y : Fin (k + 1) → A, (∀ i j, dist (y i) (y j) < δ) → φ (Subtype.val ∘ y) = 0 :=
    fun y hy ↦ hdA₂ y fun i j ↦ (hy i j).trans_le (min_le_right _ _)
  obtain ⟨N, hN, hHstep⟩ := exists_nat_homotopy_step_dist_lt' H.toContinuousMap
    (div_pos hδ four_pos)
  let pts : ℕ → unitInterval := fun m ↦ ⟨min (max ((m : ℝ) / (N : ℝ)) 0) 1,
    ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩⟩
  have hpts_val : ∀ m ≤ N, (pts m : ℝ) = (m : ℝ) / (N : ℝ) := fun m hm ↦ by
    have h0 : 0 ≤ (m : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg N)
    have h1 : (m : ℝ) / (N : ℝ) ≤ 1 := (div_le_one (Nat.cast_pos.mpr hN)).mpr (Nat.cast_le.mpr hm)
    simp [pts, max_eq_left h0, min_eq_left h1]
  have hind : ∀ m ≤ N,
      relASCohomologyMap (slice (pts 0)) (hslice_mem (pts 0)) k
        (QuotientAddGroup.mk' (relASCoboundarySubgroup Z A k) u) =
      relASCohomologyMap (slice (pts m)) (hslice_mem (pts m)) k
        (QuotientAddGroup.mk' (relASCoboundarySubgroup Z A k) u) := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [ih (Nat.le_of_succ_le hm)]
      refine hstep_dist (slice (pts m)) (slice (pts (m + 1))) (hslice_mem _) (hslice_mem _)
        u φ hcφ hδ hdφ hdA fun w ↦ hHstep (pts m) (pts (m + 1)) w ?_
      rw [hpts_val m (Nat.le_of_succ_le hm), hpts_val (m + 1) hm]
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      rw [show ((m : ℝ) / (N : ℝ)) - (((m + 1 : ℕ) : ℝ) / (N : ℝ)) = -(1 / (N : ℝ)) by
        push_cast; ring, abs_neg, abs_of_nonneg (one_div_nonneg.mpr hNpos.le)]
  have h0 : slice (pts 0) = F := by
    ext w; change H (pts 0, w) = F w
    rw [show pts 0 = 0 from Subtype.ext (by simp [pts]), H.apply_zero]
  have hN1 : slice (pts N) = G := by
    ext w; change H (pts N, w) = G w
    rw [show pts N = 1 from Subtype.ext (by
      have hv := hpts_val N le_rfl
      rwa [div_self (Nat.cast_ne_zero.mpr hN.ne')] at hv), H.apply_one]
  have hcongr : ∀ {f₁ f₂ : C(W, Z)} (heq : f₁ = f₂) (hf₁ : f₁ '' A' ⊆ A) (hf₂ : f₂ '' A' ⊆ A),
      relASCohomologyMap f₁ hf₁ k = relASCohomologyMap f₂ hf₂ k := by
    rintro f₁ _ rfl _ _; rfl
  calc relASCohomologyMap F hF k (QuotientAddGroup.mk' (relASCoboundarySubgroup Z A k) u)
      = relASCohomologyMap (slice (pts 0)) (hslice_mem (pts 0)) k
          (QuotientAddGroup.mk' (relASCoboundarySubgroup Z A k) u) := by
            rw [hcongr h0.symm hF (hslice_mem (pts 0))]
    _ = relASCohomologyMap (slice (pts N)) (hslice_mem (pts N)) k
          (QuotientAddGroup.mk' (relASCoboundarySubgroup Z A k) u) := hind N le_rfl
    _ = relASCohomologyMap G hG k (QuotientAddGroup.mk' (relASCoboundarySubgroup Z A k) u) := by
          rw [hcongr hN1 (hslice_mem (pts N)) hG]

/-- If `A ⊆ Z` is closed in a compact pseudometric space `Z` and is a strong deformation retract
of `Z`, then `RelASCohomology Z A k` is a subsingleton in every degree `k : ℕ`. -/
theorem subsingleton_relASCohomology_of_strong_deformation_retract {Z : Type u}
    [PseudoMetricSpace Z] [CompactSpace Z] {A : Set Z} (hA : IsClosed A)
    (r : C(Z, A))
    (H : ContinuousMap.Homotopy (ContinuousMap.id Z)
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(A, Z)).comp r))
    (hH : ∀ (t : unitInterval) (a : A), H (t, a.1) ∈ A) (k : ℕ) :
    Subsingleton (RelASCohomology Z A k) := by
  let ι : C(A, Z) := ⟨Subtype.val, continuous_subtype_val⟩
  have hidA : ContinuousMap.id Z '' A ⊆ A := by rintro _ ⟨a, ha, rfl⟩; exact ha
  have hcompA : (ι.comp r) '' A ⊆ A := by rintro _ ⟨a, _, rfl⟩; exact (r a).2
  have heq := relASCohomologyMap_eq_of_rel_homotopy hA hidA hcompA H hH k
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  have h1 : relASCohomologyMap (ContinuousMap.id Z) hidA k x = x := by
    rw [relASCohomologyMap_id]; rfl
  have h0 : relASCohomologyMap (ι.comp r) hcompA k x = 0 := by
    have hι : ι '' (univ : Set A) ⊆ A := by rintro _ ⟨a, _, rfl⟩; exact a.2
    have hr' : r '' A ⊆ (univ : Set A) := subset_univ _
    rw [relASCohomologyMap_comp r ι hr' hι k, AddMonoidHom.comp_apply]
    obtain ⟨u, rfl⟩ := QuotientAddGroup.mk'_surjective (relASCoboundarySubgroup Z A k) x
    have hu_zero : relASCohomologyMap ι hι k
        (QuotientAddGroup.mk' (relASCoboundarySubgroup Z A k) u) = 0 := by
      rw [relASCohomologyMap_mk]
      have hmem_u : (⟨asCochainMap ι k u.1.1,
          asCochainMap_mem_relASCochainSubgroup ι hι k u.1.2⟩ : RelASCochain A univ k) = 0 := by
        apply Subtype.ext
        obtain ⟨ψ, hψ⟩ := QuotientAddGroup.mk'_surjective (asLocallyZeroSubgroup A k)
          (asCochainMap ι k u.1.1)
        have hloc : IsLocallyZeroASCochain k
            (fun y : Fin (k + 1) → (univ : Set A) ↦ ψ (Subtype.val ∘ y)) :=
          mem_relASCochainSubgroup_iff.mp
            (hψ ▸ asCochainMap_mem_relASCochainSubgroup ι hι k u.1.2)
        change asCochainMap ι k u.1.1 = 0
        rw [← hψ]
        change asCochainMk ψ = 0
        rw [asCochainMk_eq_zero_iff]
        exact hloc.comp (f := ⟨fun a : A ↦ ⟨a, trivial⟩, Continuous.subtype_mk continuous_id _⟩)
      exact (QuotientAddGroup.eq_zero_iff _).mpr <| by
        cases k with
        | zero => exact Subtype.ext hmem_u
        | succ k =>
          refine (mem_relASCoboundarySubgroup_succ_iff k).mpr ⟨0, ?_⟩
          rw [map_zero]
          exact hmem_u.symm
    rw [hu_zero, map_zero]
  rw [← h1, heq, h0]

private noncomputable def northPoleUnit (j : ℕ) :
    sphere (0 : EuclideanSpace ℝ (Fin (j + 2))) 1 :=
  ⟨WithLp.toLp 2 (Fin.snoc (fun _ : Fin (j + 1) ↦ (0 : ℝ)) (1 : ℝ)), by
    rw [mem_sphere_zero_iff_norm]
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [one_pow, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
    simp [Fin.snoc_castSucc, Fin.snoc_last]⟩

private lemma northPoleUnit_last (j : ℕ) :
    (northPoleUnit j).1.ofLp (Fin.last (j + 1)) = 1 := by
  simp [northPoleUnit, Fin.snoc_last]

private lemma northPoleUnit_castSucc (j : ℕ) (i : Fin (j + 1)) :
    (northPoleUnit j).1.ofLp i.castSucc = 0 := by
  simp [northPoleUnit, Fin.snoc_castSucc]

/-- Closed spherical cap `{y ∈ S^{j+1} | c ≤ y_{last}}` (`-1 < c ≤ 1`) is contractible. -/
private lemma contractibleSpace_sphereCap {j : ℕ} {c : ℝ} (hc1 : -1 < c) (hc2 : c ≤ 1) :
    ContractibleSpace
      {y : sphere (0 : EuclideanSpace ℝ (Fin (j + 2))) 1 |
        c ≤ (y.1 : EuclideanSpace ℝ (Fin (j + 2))) (Fin.last (j + 1))} := by
  let E := EuclideanSpace ℝ (Fin (j + 2))
  let S := sphere (0 : E) 1
  let Cap := {y : S | c ≤ y.1.ofLp (Fin.last (j + 1))}
  let np : S := northPoleUnit j
  have hnp_mem : np ∈ Cap := by
    change c ≤ np.1.ofLp (Fin.last (j + 1))
    rw [northPoleUnit_last]
    exact hc2
  let g : unitInterval × Cap → E := fun z ↦
    (1 - (z.1 : ℝ)) • (z.2.1.1 : E) + (z.1 : ℝ) • (np.1 : E)
  have hg_cont : Continuous g := by
    have hc_fst : Continuous (fun z : unitInterval × Cap ↦ (z.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hc_snd : Continuous (fun z : unitInterval × Cap ↦ (z.2.1.1 : E)) :=
      continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
    exact ((continuous_const.sub hc_fst).smul hc_snd).add (hc_fst.smul continuous_const)
  have hg_last : ∀ z : unitInterval × Cap,
      (g z).ofLp (Fin.last (j + 1)) =
        (1 - (z.1 : ℝ)) * z.2.1.1.ofLp (Fin.last (j + 1)) + (z.1 : ℝ) := fun z ↦ by
    change ((1 - (z.1 : ℝ)) • z.2.1.1 + (z.1 : ℝ) • np.1).ofLp (Fin.last (j + 1)) = _
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
      northPoleUnit_last, mul_one]
  have hg_ne : ∀ z : unitInterval × Cap, g z ≠ 0 := fun z h0 ↦ by
    have hlast := hg_last z
    rw [h0] at hlast
    simp only [PiLp.zero_apply] at hlast
    have hz0 : 0 ≤ (z.1 : ℝ) := z.1.2.1
    have hz1 : (z.1 : ℝ) ≤ 1 := z.1.2.2
    have hzc : c ≤ z.2.1.1.ofLp (Fin.last (j + 1)) := z.2.2
    by_cases ht1 : (z.1 : ℝ) = 1
    · rw [ht1] at hlast; norm_num at hlast
    · have h1t_pos : 0 < 1 - (z.1 : ℝ) := sub_pos.mpr (lt_of_le_of_ne hz1 ht1)
      have heq : (1 - (z.1 : ℝ)) • (z.2.1.1 : E) = -((z.1 : ℝ) • (np.1 : E)) :=
        eq_neg_of_add_eq_zero_left h0
      have hnorm := congrArg norm heq
      rw [norm_smul, norm_neg, norm_smul, Real.norm_of_nonneg h1t_pos.le,
        Real.norm_of_nonneg hz0, norm_eq_of_mem_sphere z.2.1, norm_eq_of_mem_sphere np,
        mul_one, mul_one] at hnorm
      have ht_half : (z.1 : ℝ) = 1 / 2 := by linarith
      rw [ht_half] at hlast
      linarith
  let Hnorm : C(unitInterval × Cap, S) := TauCeti.normalizeToSphere g hg_cont hg_ne
  have hH_cap : ∀ z : unitInterval × Cap, Hnorm z ∈ Cap := fun z ↦ by
    change c ≤ ((Hnorm z : S) : E).ofLp (Fin.last (j + 1))
    rw [TauCeti.coe_normalizeToSphere_apply]
    have hnorm_le : ‖g z‖ ≤ 1 := by
      calc ‖g z‖ ≤ ‖(1 - (z.1 : ℝ)) • (z.2.1.1 : E)‖ + ‖(z.1 : ℝ) • (np.1 : E)‖ :=
            norm_add_le _ _
        _ = (1 - (z.1 : ℝ)) * 1 + (z.1 : ℝ) * 1 := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr z.1.2.2),
              Real.norm_of_nonneg z.1.2.1, norm_eq_of_mem_sphere z.2.1, norm_eq_of_mem_sphere np]
        _ = 1 := by ring
    have hnorm_pos : 0 < ‖g z‖ := norm_pos_iff.mpr (hg_ne z)
    have hlast := hg_last z
    have hzc : c ≤ z.2.1.1.ofLp (Fin.last (j + 1)) := z.2.2
    have hgz_ge : c * ‖g z‖ ≤ (g z).ofLp (Fin.last (j + 1)) := by
      by_cases hc0 : 0 ≤ c
      · calc c * ‖g z‖ ≤ c * 1 := mul_le_mul_of_nonneg_left hnorm_le hc0
          _ = c := mul_one c
          _ ≤ (1 - (z.1 : ℝ)) * c + (z.1 : ℝ) * 1 := by
              nlinarith [z.1.2.1, z.1.2.2, hc2]
          _ ≤ (1 - (z.1 : ℝ)) * z.2.1.1.ofLp (Fin.last (j + 1)) + (z.1 : ℝ) := by
              nlinarith [sub_nonneg.mpr z.1.2.2, hzc]
          _ = (g z).ofLp (Fin.last (j + 1)) := hlast.symm
      · push Not at hc0
        by_cases hL : 0 ≤ (g z).ofLp (Fin.last (j + 1))
        · exact (mul_nonpos_of_nonpos_of_nonneg hc0.le hnorm_pos.le).trans hL
        · push Not at hL
          have hyt : z.2.1.1.ofLp (Fin.last (j + 1)) < 0 := by
            by_contra hge; push Not at hge
            have : 0 ≤ (g z).ofLp (Fin.last (j + 1)) := by
              rw [hlast]; nlinarith [sub_nonneg.mpr z.1.2.2, z.1.2.1]
            linarith
          have h_negL_le : -(g z).ofLp (Fin.last (j + 1)) ≤
              (1 - (z.1 : ℝ)) * (-z.2.1.1.ofLp (Fin.last (j + 1))) := by
            rw [hlast]; linarith [z.1.2.1]
          have h_ylast_sq : z.2.1.1.ofLp (Fin.last (j + 1)) ^ 2 ≤ c ^ 2 := by
            nlinarith [hzc, hyt]
          have h_norm_sq : (1 - (z.1 : ℝ)) ^ 2 * (1 - z.2.1.1.ofLp (Fin.last (j + 1)) ^ 2) +
              (g z).ofLp (Fin.last (j + 1)) ^ 2 = ‖g z‖ ^ 2 := by
            have hy_sq := EuclideanSpace.real_norm_sq_eq z.2.1.1
            rw [Fin.sum_univ_castSucc, norm_eq_of_mem_sphere z.2.1, one_pow] at hy_sq
            have hgz_sq := EuclideanSpace.real_norm_sq_eq (g z)
            rw [Fin.sum_univ_castSucc] at hgz_sq
            have hcast : ∀ i : Fin (j + 1),
                (g z).ofLp i.castSucc = (1 - (z.1 : ℝ)) * z.2.1.1.ofLp i.castSucc := fun i ↦ by
              change ((1 - (z.1 : ℝ)) • z.2.1.1 + (z.1 : ℝ) • np.1).ofLp i.castSucc = _
              rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
                northPoleUnit_castSucc, mul_zero, add_zero]
            simp only [hcast, mul_pow, ← Finset.mul_sum] at hgz_sq
            have hsum_eq : ∑ i : Fin (j + 1), z.2.1.1.ofLp i.castSucc ^ 2 =
                1 - z.2.1.1.ofLp (Fin.last (j + 1)) ^ 2 := by linarith
            rw [hsum_eq] at hgz_sq
            linarith
          have h_sq_ineq : (-(g z).ofLp (Fin.last (j + 1))) ^ 2 ≤ (-c * ‖g z‖) ^ 2 := by
            have hL2 : (g z).ofLp (Fin.last (j + 1)) ^ 2 ≤
                (1 - (z.1 : ℝ)) ^ 2 * z.2.1.1.ofLp (Fin.last (j + 1)) ^ 2 := by
              nlinarith [h_negL_le, hL]
            have h1 : (1 - c ^ 2) * (g z).ofLp (Fin.last (j + 1)) ^ 2 ≤
                c ^ 2 * ((1 - (z.1 : ℝ)) ^ 2 * (1 - z.2.1.1.ofLp (Fin.last (j + 1)) ^ 2)) := by
              have hc_lt1 : 0 ≤ 1 - c ^ 2 := by nlinarith [hc1, hc0]
              calc (1 - c ^ 2) * (g z).ofLp (Fin.last (j + 1)) ^ 2
                  ≤ (1 - c ^ 2) * ((1 - (z.1 : ℝ)) ^ 2 * z.2.1.1.ofLp (Fin.last (j + 1)) ^ 2) :=
                    mul_le_mul_of_nonneg_left hL2 hc_lt1
                _ = (1 - (z.1 : ℝ)) ^ 2 *
                      (z.2.1.1.ofLp (Fin.last (j + 1)) ^ 2 -
                        c ^ 2 * z.2.1.1.ofLp (Fin.last (j + 1)) ^ 2) := by ring
                _ ≤ (1 - (z.1 : ℝ)) ^ 2 *
                      (c ^ 2 - c ^ 2 * z.2.1.1.ofLp (Fin.last (j + 1)) ^ 2) :=
                    mul_le_mul_of_nonneg_left (by linarith [h_ylast_sq]) (sq_nonneg _)
                _ = c ^ 2 * ((1 - (z.1 : ℝ)) ^ 2 * (1 - z.2.1.1.ofLp (Fin.last (j + 1)) ^ 2)) := by
                    ring
            nlinarith [h_norm_sq]
          have h_nonneg_rhs : 0 ≤ -c * ‖g z‖ := mul_nonneg (by linarith) hnorm_pos.le
          have h_le := (sq_le_sq₀ (by linarith) h_nonneg_rhs).mp h_sq_ineq
          linarith
    have hval : (NormedSpace.normalize (g z)).ofLp (Fin.last (j + 1)) =
        (g z).ofLp (Fin.last (j + 1)) * ‖g z‖⁻¹ := by
      rw [NormedSpace.normalize, PiLp.smul_apply, smul_eq_mul, mul_comm]
    rw [hval]
    calc c = (c * ‖g z‖) * ‖g z‖⁻¹ := by rw [mul_inv_cancel_right₀ hnorm_pos.ne']
      _ ≤ (g z).ofLp (Fin.last (j + 1)) * ‖g z‖⁻¹ :=
          mul_le_mul_of_nonneg_right hgz_ge (inv_nonneg.mpr hnorm_pos.le)
  refine (contractible_iff_id_nullhomotopic Cap).mpr ⟨⟨np, hnp_mem⟩, ⟨{
    toFun := fun z ↦ ⟨Hnorm z, hH_cap z⟩
    continuous_toFun := Hnorm.continuous.subtype_mk hH_cap
    map_zero_left := fun y ↦ Subtype.ext <| Subtype.ext <| by
      change ((Hnorm (0, y) : S) : E) = y.1.1
      rw [TauCeti.coe_normalizeToSphere_apply]
      have hg0 : g (0, y) = y.1.1 := by simp [g]
      rw [hg0, NormedSpace.normalize_eq_self_of_norm_eq_one (norm_eq_of_mem_sphere y.1)]
    map_one_left := fun y ↦ Subtype.ext <| Subtype.ext <| by
      change ((Hnorm (1, y) : S) : E) = np.1
      rw [TauCeti.coe_normalizeToSphere_apply]
      have hg1 : g (1, y) = np.1 := by simp [g]
      rw [hg1, NormedSpace.normalize_eq_self_of_norm_eq_one (norm_eq_of_mem_sphere np)] }⟩⟩

/-- Exactness at `ReducedASCohomology Z (k + 1)` when `A ⊆ Z` is nonempty and
`ReducedASCohomology A (k + 1)` is a subsingleton: if `RelASCohomology Z A (k + 1)` is also a
subsingleton, then `ReducedASCohomology Z (k + 1)` is a subsingleton. -/
theorem subsingleton_reducedASCohomology_succ_of_subsingleton_rel {Z : Type u}
    [TopologicalSpace Z] {A : Set Z} (k : ℕ)
    (hA : Subsingleton (ReducedASCohomology A (k + 1)))
    (hrel : Subsingleton (RelASCohomology Z A (k + 1))) :
    Subsingleton (ReducedASCohomology Z (k + 1)) := by
  let ι : C(A, Z) := ⟨Subtype.val, continuous_subtype_val⟩
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective (asCoboundarySubgroup Z (k + 1)) x
  have hres0 : reducedASCohomologyMap ι (k + 1)
      (QuotientAddGroup.mk' (asCoboundarySubgroup Z (k + 1)) c) = 0 := hA.elim _ 0
  change asCohomologyMap ι (k + 1) (QuotientAddGroup.mk' (asCoboundarySubgroup Z (k + 1)) c) = 0
    at hres0
  rw [asCohomologyMap_mk] at hres0
  obtain ⟨dA, hdA⟩ := (mem_asCoboundarySubgroup_succ_iff k).mp
    ((QuotientAddGroup.eq_zero_iff _).mp hres0)
  obtain ⟨dZ, hdZ⟩ := asRestrict_surjective (Z := Z) A k dA
  let c' : ASCochain Z (k + 1) := c.1 - asCoboundary Z k dZ
  have hc'_rel : c' ∈ relASCochainSubgroup Z A (k + 1) := by
    rw [← asRestrict_eq_zero_iff_mem]
    change asCochainMap ι (k + 1) (c.1 - asCoboundary Z k dZ) = 0
    rw [map_sub, ← asCoboundary_asCochainMap]
    change asCochainMap ι (k + 1) c.1 - asCoboundary A k (asRestrict Z A k dZ) = 0
    rw [hdZ, hdA, sub_self]
  have hc'_cocyc : asCoboundary Z (k + 1) c' = 0 := by
    change asCoboundary Z (k + 1) (c.1 - asCoboundary Z k dZ) = 0
    rw [map_sub, show asCoboundary Z (k + 1) c.1 = 0 from c.2,
      asCoboundary_asCoboundary, sub_self]
  let u : relASCocycleSubgroup Z A (k + 1) := ⟨⟨c', hc'_rel⟩, Subtype.ext hc'_cocyc⟩
  have hu0 : QuotientAddGroup.mk' (relASCoboundarySubgroup Z A (k + 1)) u = 0 := hrel.elim _ 0
  obtain ⟨w, hw⟩ := (mem_relASCoboundarySubgroup_succ_iff k).mp
    ((QuotientAddGroup.eq_zero_iff u).mp hu0)
  refine (QuotientAddGroup.eq_zero_iff c).mpr
    ((mem_asCoboundarySubgroup_succ_iff k).mpr ⟨dZ + w.1, ?_⟩)
  have hw' : asCoboundary Z k w.1 = c.1 - asCoboundary Z k dZ := congrArg Subtype.val hw
  rw [map_add, hw', add_sub_cancel]

/-- Homotopy equivalence between the closed equatorial band
`{y ∈ S^{j+1} | |y_{last}| ≤ 1/2}` and the lower-dimensional sphere `S^j`. -/
private noncomputable def sphereBandHomotopyEquiv (j : ℕ) :
    ContinuousMap.HomotopyEquiv
      {y : sphere (0 : EuclideanSpace ℝ (Fin (j + 2))) 1 |
        -(1 / 2 : ℝ) ≤ (y.1 : EuclideanSpace ℝ (Fin (j + 2))) (Fin.last (j + 1)) ∧
          (y.1 : EuclideanSpace ℝ (Fin (j + 2))) (Fin.last (j + 1)) ≤ 1 / 2}
      (sphere (0 : EuclideanSpace ℝ (Fin (j + 1))) 1) := by
  let E := EuclideanSpace ℝ (Fin (j + 2))
  let E₀ := EuclideanSpace ℝ (Fin (j + 1))
  let S := sphere (0 : E) 1
  let S₀ := sphere (0 : E₀) 1
  let Band := {y : S | -(1 / 2 : ℝ) ≤ (y.1 : E) (Fin.last (j + 1)) ∧
    (y.1 : E) (Fin.last (j + 1)) ≤ 1 / 2}
  let proj : Band → E₀ := fun y ↦ WithLp.toLp 2 (fun i : Fin (j + 1) ↦ y.1.1 i.castSucc)
  have hproj_cont : Continuous proj := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    exact (PiLp.continuous_apply 2 _ i.castSucc).comp
      (continuous_subtype_val.comp continuous_subtype_val)
  have hproj_ne : ∀ y : Band, proj y ≠ 0 := fun y h0 ↦ by
    have hy_sq := EuclideanSpace.real_norm_sq_eq y.1.1
    rw [Fin.sum_univ_castSucc, norm_eq_of_mem_sphere y.1, one_pow] at hy_sq
    have h0_coord : ∀ i : Fin (j + 1), y.1.1 i.castSucc = 0 := fun i ↦ by
      have := congrArg (fun v : E₀ ↦ v i) h0
      simpa [proj] using this
    simp only [h0_coord, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, zero_add] at hy_sq
    nlinarith [y.2.1, y.2.2]
  let toS₀ : C(Band, S₀) := TauCeti.normalizeToSphere proj hproj_cont hproj_ne
  let inclVec : S₀ → E := fun x ↦ WithLp.toLp 2 (Fin.snoc (x.1 : Fin (j + 1) → ℝ) (0 : ℝ))
  have hincl_cont : Continuous inclVec := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦ ?_)
    induction k using Fin.lastCases with
    | last =>
      exact (continuous_const : Continuous fun _ : S₀ ↦ (0 : ℝ)).congr fun x ↦ by
        simp [Fin.snoc_last]
    | cast i =>
      exact ((PiLp.continuous_apply 2 _ i).comp continuous_subtype_val).congr fun x ↦ by
        simp [Fin.snoc_castSucc]
  have hincl_sphere : ∀ x : S₀, inclVec x ∈ S := fun x ↦ by
    rw [mem_sphere_zero_iff_norm]
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [one_pow, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
    simp only [inclVec, Fin.snoc_castSucc, Fin.snoc_last, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    rw [← EuclideanSpace.real_norm_sq_eq x.1, norm_eq_of_mem_sphere x, one_pow]
  have hincl_band : ∀ x : S₀, (⟨inclVec x, hincl_sphere x⟩ : S) ∈ Band := fun x ↦ by
    change -(1 / 2 : ℝ) ≤ (inclVec x).ofLp (Fin.last (j + 1)) ∧
      (inclVec x).ofLp (Fin.last (j + 1)) ≤ 1 / 2
    simp [inclVec, Fin.snoc_last]
  let ofS₀ : C(S₀, Band) :=
    { toFun := fun x ↦ ⟨⟨inclVec x, hincl_sphere x⟩, hincl_band x⟩
      continuous_toFun := (hincl_cont.subtype_mk hincl_sphere).subtype_mk hincl_band }
  have hright : toS₀.comp ofS₀ = ContinuousMap.id S₀ := by
    ext1 x; apply Subtype.ext
    change ((toS₀ (ofS₀ x) : S₀) : E₀) = x.1
    rw [TauCeti.coe_normalizeToSphere_apply]
    have hpeq : proj (ofS₀ x) = x.1 := by
      ext i; simp [proj, ofS₀, inclVec, Fin.snoc_castSucc]
    rw [hpeq, NormedSpace.normalize_eq_self_of_norm_eq_one (norm_eq_of_mem_sphere x)]
  let g : unitInterval × Band → E := fun z ↦
    WithLp.toLp 2 (Fin.snoc (fun i : Fin (j + 1) ↦ z.2.1.1 i.castSucc)
      ((1 - (z.1 : ℝ)) * z.2.1.1 (Fin.last (j + 1))))
  have hg_cont : Continuous g := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦ ?_)
    induction k using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last]
      exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        ((PiLp.continuous_apply 2 _ (Fin.last (j + 1))).comp
          (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))
    | cast i =>
      simp only [Fin.snoc_castSucc]
      exact (PiLp.continuous_apply 2 _ i.castSucc).comp
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
  have hg_norm_sq : ∀ z : unitInterval × Band,
      ‖g z‖ ^ 2 = ‖proj z.2‖ ^ 2 + ((1 - (z.1 : ℝ)) * z.2.1.1 (Fin.last (j + 1))) ^ 2 := fun z ↦ by
    rw [EuclideanSpace.real_norm_sq_eq (g z), EuclideanSpace.real_norm_sq_eq (proj z.2),
      Fin.sum_univ_castSucc]
    simp [g, proj, Fin.snoc_castSucc, Fin.snoc_last]
  have hproj_sq_ge : ∀ y : Band, 3 / 4 ≤ ‖proj y‖ ^ 2 := fun y ↦ by
    have hy_sq := EuclideanSpace.real_norm_sq_eq y.1.1
    rw [Fin.sum_univ_castSucc, norm_eq_of_mem_sphere y.1, one_pow] at hy_sq
    have hp_sq := EuclideanSpace.real_norm_sq_eq (proj y)
    dsimp only [proj] at hp_sq
    nlinarith [y.2.1, y.2.2]
  have hg_ne : ∀ z : unitInterval × Band, g z ≠ 0 := fun z h0 ↦ by
    have hsq := hg_norm_sq z
    rw [h0, norm_zero] at hsq
    nlinarith [hproj_sq_ge z.2, sq_nonneg ((1 - (z.1 : ℝ)) * z.2.1.1 (Fin.last (j + 1)))]
  let Hnorm : C(unitInterval × Band, S) := TauCeti.normalizeToSphere g hg_cont hg_ne
  have hH_band : ∀ z : unitInterval × Band, Hnorm z ∈ Band := fun z ↦ by
    change -(1 / 2 : ℝ) ≤ ((Hnorm z : S) : E) (Fin.last (j + 1)) ∧
      ((Hnorm z : S) : E) (Fin.last (j + 1)) ≤ 1 / 2
    rw [TauCeti.coe_normalizeToSphere_apply]
    have hnorm_pos : 0 < ‖g z‖ := norm_pos_iff.mpr (hg_ne z)
    have hlast : (g z).ofLp (Fin.last (j + 1)) =
        (1 - (z.1 : ℝ)) * z.2.1.1.ofLp (Fin.last (j + 1)) := by
      simp [g, Fin.snoc_last]
    have hsq_bound : (g z).ofLp (Fin.last (j + 1)) ^ 2 ≤ (1 / 2 * ‖g z‖) ^ 2 := by
      have h1 : 0 ≤ 1 - (z.1 : ℝ) := sub_nonneg.mpr z.1.2.2
      have h1' : 1 - (z.1 : ℝ) ≤ 1 := by linarith [z.1.2.1]
      have h21 : -(1 / 2 : ℝ) ≤ z.2.1.1.ofLp (Fin.last (j + 1)) := z.2.2.1
      have h22 : z.2.1.1.ofLp (Fin.last (j + 1)) ≤ 1 / 2 := z.2.2.2
      have h2 : z.2.1.1.ofLp (Fin.last (j + 1)) ^ 2 ≤ 1 / 4 := by nlinarith
      have h3 : (g z).ofLp (Fin.last (j + 1)) ^ 2 ≤ 1 / 4 := by
        rw [hlast, mul_pow]
        have hsq1 : (1 - (z.1 : ℝ)) ^ 2 ≤ 1 := by nlinarith
        nlinarith [sq_nonneg (z.2.1.1.ofLp (Fin.last (j + 1)))]
      have hg_sq := hg_norm_sq z
      rw [← hlast] at hg_sq
      have hp_sq := hproj_sq_ge z.2
      have hquarter : (1 / 2 * ‖g z‖) ^ 2 = (1 / 4 : ℝ) * ‖g z‖ ^ 2 := by ring
      rw [hquarter]
      linarith
    have habs : |(g z).ofLp (Fin.last (j + 1))| ≤ 1 / 2 * ‖g z‖ :=
      (sq_le_sq.mp hsq_bound).trans_eq (abs_of_nonneg (by positivity))
    obtain ⟨hlo, hhi⟩ := abs_le.mp habs
    have hval : (NormedSpace.normalize (g z)).ofLp (Fin.last (j + 1)) =
        (g z).ofLp (Fin.last (j + 1)) * ‖g z‖⁻¹ := by
      rw [NormedSpace.normalize, PiLp.smul_apply, smul_eq_mul, mul_comm]
    rw [hval]
    refine ⟨?_, ?_⟩
    · calc -(1 / 2 : ℝ) = (-(1 / 2 : ℝ) * ‖g z‖) * ‖g z‖⁻¹ := by
            rw [mul_inv_cancel_right₀ hnorm_pos.ne']
        _ ≤ (g z).ofLp (Fin.last (j + 1)) * ‖g z‖⁻¹ :=
            mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hnorm_pos.le)
    · calc (g z).ofLp (Fin.last (j + 1)) * ‖g z‖⁻¹
          ≤ (1 / 2 * ‖g z‖) * ‖g z‖⁻¹ :=
            mul_le_mul_of_nonneg_right hhi (inv_nonneg.mpr hnorm_pos.le)
        _ = 1 / 2 := mul_inv_cancel_right₀ hnorm_pos.ne' _
  refine
    { toFun := toS₀
      invFun := ofS₀
      left_inv := ⟨({
        toFun := fun z ↦ ⟨Hnorm z, hH_band z⟩
        continuous_toFun := Hnorm.continuous.subtype_mk hH_band
        map_zero_left := fun y ↦ Subtype.ext <| Subtype.ext <| by
          change ((Hnorm (0, y) : S) : E) = y.1.1
          rw [TauCeti.coe_normalizeToSphere_apply]
          have hg0 : g (0, y) = y.1.1 := by
            ext k; induction k using Fin.lastCases with
            | last => simp [g, Fin.snoc_last]
            | cast i => simp [g, Fin.snoc_castSucc]
          rw [hg0, NormedSpace.normalize_eq_self_of_norm_eq_one (norm_eq_of_mem_sphere y.1)]
        map_one_left := fun y ↦ Subtype.ext <| Subtype.ext <| by
          change ((Hnorm (1, y) : S) : E) = ((ofS₀ (toS₀ y)).1 : E)
          rw [TauCeti.coe_normalizeToSphere_apply]
          have hg1_norm : ‖g (1, y)‖ = ‖proj y‖ := by
            refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
            simpa using hg_norm_sq (1, y)
          ext k; induction k using Fin.lastCases with
          | last =>
            rw [NormedSpace.normalize, PiLp.smul_apply, smul_eq_mul]
            change ‖g (1, y)‖⁻¹ * (g (1, y)).ofLp (Fin.last (j + 1)) =
              (inclVec (toS₀ y)).ofLp (Fin.last (j + 1))
            simp [g, inclVec, Fin.snoc_last]
          | cast i =>
            rw [NormedSpace.normalize, PiLp.smul_apply, smul_eq_mul, hg1_norm]
            change ‖proj y‖⁻¹ * (g (1, y)).ofLp i.castSucc =
              (inclVec (toS₀ y)).ofLp i.castSucc
            have h1 : (g (1, y)).ofLp i.castSucc = (proj y).ofLp i := by
              simp [g, proj, Fin.snoc_castSucc]
            have h2 : (inclVec (toS₀ y)).ofLp i.castSucc = ((toS₀ y : S₀) : E₀).ofLp i := by
              simp [inclVec, Fin.snoc_castSucc]
            rw [h1, h2, TauCeti.coe_normalizeToSphere_apply, NormedSpace.normalize,
              PiLp.smul_apply, smul_eq_mul] } : ContinuousMap.Homotopy _ _).symm⟩
      right_inv := by rw [hright] }

private lemma subsingleton_reducedASCohomology_of_homeomorph {X : Type v} {Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) (k : ℕ)
    (hY : Subsingleton (ReducedASCohomology Y k)) : Subsingleton (ReducedASCohomology X k) := by
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  let f : C(X, Y) := ⟨e, e.continuous⟩
  let g : C(Y, X) := ⟨e.symm, e.symm.continuous⟩
  have hgf : g.comp f = ContinuousMap.id X := by ext1 z; exact e.symm_apply_apply z
  have h1 : reducedASCohomologyMap (g.comp f) k x = x := by
    rw [hgf, reducedASCohomologyMap_id]; rfl
  rw [← h1, reducedASCohomologyMap_comp, AddMonoidHom.comp_apply,
    hY.elim (reducedASCohomologyMap g k x) 0, map_zero]

/-- **Low-degree vanishing of reduced Alexander–Spanier cohomology on Euclidean spheres**: for
every `j : ℕ` and every `k < j`,
`Subsingleton (ReducedASCohomology (Metric.sphere (0 : EuclideanSpace ℝ (Fin (j + 1))) 1) k)`. -/
theorem subsingleton_reducedASCohomology_sphere_of_lt (j : ℕ) :
    ∀ {k : ℕ}, k < j →
      Subsingleton (ReducedASCohomology (sphere (0 : EuclideanSpace ℝ (Fin (j + 1))) 1) k) := by
  induction j with
  | zero => intro k hk; omega
  | succ j ih =>
    intro k hk
    cases k with
    | zero =>
      have hrk : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (j + 2))) := by
        rw [← Module.finrank_eq_rank, finrank_euclideanSpace, Fintype.card_fin]
        exact_mod_cast (by omega : 1 < j + 2)
      have hconn : IsConnected (sphere (0 : EuclideanSpace ℝ (Fin (j + 2))) 1) :=
        (isPathConnected_sphere hrk 0 zero_le_one).isConnected
      let _ : PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (j + 2))) 1) :=
        Subtype.preconnectedSpace hconn.isPreconnected
      exact subsingleton_reducedASCohomology_zero_of_preconnectedSpace _
    | succ m =>
      have hmj : m < j := Nat.lt_of_succ_lt_succ hk
      have ih_m : Subsingleton
          (ReducedASCohomology (sphere (0 : EuclideanSpace ℝ (Fin (j + 1))) 1) m) := ih hmj
      let E := EuclideanSpace ℝ (Fin (j + 2))
      let S := sphere (0 : E) 1
      let lastCoord : S → ℝ := fun y ↦ (y.1 : E) (Fin.last (j + 1))
      have hlast_cont : Continuous lastCoord :=
        (PiLp.continuous_apply 2 _ (Fin.last (j + 1))).comp continuous_subtype_val
      let Cplus : Set S := {y : S | -(1 / 2 : ℝ) ≤ lastCoord y}
      let Cminus : Set S := {y : S | lastCoord y ≤ 1 / 2}
      let W : Set S := {y : S | 1 / 2 < lastCoord y}
      have hCplus_closed : IsClosed Cplus := isClosed_le continuous_const hlast_cont
      have _ : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
      have _ : CompactSpace Cplus := isCompact_iff_compactSpace.mp hCplus_closed.isCompact
      have _ : ContractibleSpace Cplus := contractibleSpace_sphereCap (by norm_num) (by norm_num)
      have hCplus_vanish : Subsingleton (ReducedASCohomology Cplus (m + 1)) :=
        subsingleton_reducedASCohomology_of_contractibleSpace (m + 1)
      have hWc : Wᶜ = Cminus := by ext y; simp [W, Cminus]
      have hW_sub : closure W ⊆ interior Cplus := by
        have h1 : closure W ⊆ {y : S | 1 / 2 ≤ lastCoord y} :=
          closure_minimal (fun y (hy : 1 / 2 < lastCoord y) ↦ hy.le)
            (isClosed_le continuous_const hlast_cont)
        have h2 : {y : S | -(1 / 2 : ℝ) < lastCoord y} ⊆ interior Cplus :=
          interior_maximal (fun y (hy : -(1 / 2 : ℝ) < lastCoord y) ↦ hy.le)
            (isOpen_lt continuous_const hlast_cont)
        intro y hy
        have hy1 : 1 / 2 ≤ lastCoord y := h1 hy
        exact h2 (by change -(1 / 2 : ℝ) < lastCoord y; linarith)
      let negS : S → S := fun y ↦ ⟨-y.1, by
        rw [mem_sphere_zero_iff_norm, norm_neg]; exact norm_eq_of_mem_sphere y⟩
      have hnegS_cont : Continuous negS := (continuous_neg.comp continuous_subtype_val).subtype_mk _
      have hneg_mem1 : ∀ y : Cminus, negS y.1 ∈ Cplus := fun y ↦ by
        have hy : y.1.1.ofLp (Fin.last (j + 1)) ≤ 1 / 2 := y.2
        change -(1 / 2 : ℝ) ≤ (-(y.1.1 : E)).ofLp (Fin.last (j + 1))
        rw [PiLp.neg_apply]; linarith
      have hneg_mem2 : ∀ y : Cplus, negS y.1 ∈ Cminus := fun y ↦ by
        have hy : -(1 / 2 : ℝ) ≤ y.1.1.ofLp (Fin.last (j + 1)) := y.2
        change (-(y.1.1 : E)).ofLp (Fin.last (j + 1)) ≤ 1 / 2
        rw [PiLp.neg_apply]; linarith
      have hneg_homeo : Cminus ≃ₜ Cplus :=
        { toFun := fun y ↦ ⟨negS y.1, hneg_mem1 y⟩
          invFun := fun y ↦ ⟨negS y.1, hneg_mem2 y⟩
          left_inv := fun y ↦ Subtype.ext (Subtype.ext (neg_neg y.1.1))
          right_inv := fun y ↦ Subtype.ext (Subtype.ext (neg_neg y.1.1))
          continuous_toFun := (hnegS_cont.comp continuous_subtype_val).subtype_mk hneg_mem1
          continuous_invFun := (hnegS_cont.comp continuous_subtype_val).subtype_mk hneg_mem2 }
      have hCminus_closed : IsClosed Cminus := isClosed_le hlast_cont continuous_const
      have _ : CompactSpace (Wᶜ : Set S) :=
        isCompact_iff_compactSpace.mp (hWc ▸ hCminus_closed.isCompact)
      have _ : ContractibleSpace (Wᶜ : Set S) := by
        let eWc : Cplus ≃ₜ (Wᶜ : Set S) := hneg_homeo.symm.trans (Homeomorph.setCongr hWc.symm)
        exact eWc.toHomotopyEquiv.symm.contractibleSpace
      let BandWc : Set (Wᶜ : Set S) := {y : (Wᶜ : Set S) | y.1 ∈ Cplus}
      have hBandWc_closed : IsClosed BandWc := hCplus_closed.preimage continuous_subtype_val
      let BandDom := {y : S | -(1 / 2 : ℝ) ≤ lastCoord y ∧ lastCoord y ≤ 1 / 2}
      have hbd1 : ∀ y : BandWc, y.1.1 ∈ BandDom := fun y ↦ ⟨y.2, not_lt.mp y.1.2⟩
      have hbd2 : ∀ y : BandDom, (⟨y.1, not_lt.mpr y.2.2⟩ : (Wᶜ : Set S)) ∈ BandWc := fun y ↦ y.2.1
      have hBand_homeo : BandWc ≃ₜ BandDom :=
        { toFun := fun y ↦ ⟨y.1.1, hbd1 y⟩
          invFun := fun y ↦ ⟨⟨y.1, not_lt.mpr y.2.2⟩, hbd2 y⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          continuous_toFun :=
            (continuous_subtype_val.comp continuous_subtype_val).subtype_mk hbd1
          continuous_invFun :=
            ((continuous_subtype_val.subtype_mk fun y ↦ not_lt.mpr y.2.2).subtype_mk hbd2) }
      have hBandDom_closed : IsClosed BandDom :=
        (isClosed_le continuous_const hlast_cont).inter (isClosed_le hlast_cont continuous_const)
      have _ : CompactSpace BandDom := isCompact_iff_compactSpace.mp hBandDom_closed.isCompact
      have _ : CompactSpace BandWc := isCompact_iff_compactSpace.mp hBandWc_closed.isCompact
      have _ : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin (j + 1))) 1) :=
        isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
      let hequiv := sphereBandHomotopyEquiv j
      have hBandDom_vanish : Subsingleton (ReducedASCohomology BandDom m) := by
        refine subsingleton_of_forall_eq 0 fun x ↦ ?_
        have hid_eq := reducedASCohomologyMap_eq_of_homotopy hequiv.left_inv.some m
        have h1 : reducedASCohomologyMap (ContinuousMap.id BandDom) m x = x := by
          rw [reducedASCohomologyMap_id]; rfl
        have h2 : reducedASCohomologyMap (hequiv.invFun.comp hequiv.toFun) m x = 0 := by
          rw [reducedASCohomologyMap_comp, AddMonoidHom.comp_apply,
            ih_m.elim (reducedASCohomologyMap hequiv.invFun m x) 0, map_zero]
        rw [← h1, ← hid_eq, h2]
      have hBandWc_vanish : Subsingleton (ReducedASCohomology BandWc m) :=
        subsingleton_reducedASCohomology_of_homeomorph hBand_homeo m hBandDom_vanish
      have _ : Subsingleton (RelASCohomology (Wᶜ : Set S) BandWc (m + 1)) := by
        have hbij := asConnectingHom_bijective_of_subsingleton hBandWc_closed m
          (subsingleton_reducedASCohomology_of_contractibleSpace m)
          (subsingleton_reducedASCohomology_of_contractibleSpace (m + 1))
        exact hbij.2.subsingleton
      have hrelS_vanish : Subsingleton (RelASCohomology S Cplus (m + 1)) :=
        (relASCohomology_excision_bijective hCplus_closed hW_sub (m + 1)).1.subsingleton
      exact subsingleton_reducedASCohomology_succ_of_subsingleton_rel m
        hCplus_vanish hrelS_vanish

/-- **Low-degree vanishing of relative Alexander–Spanier cohomology on standard simplex pairs**:
for any finite set `σ : Finset ι` with `σ.card = j + 2` (`|Δ^{j+1}|` modulo `|∂Δ^{j+1}|`) and any
degree `k` with `1 ≤ k ≤ j`,
`Subsingleton` of `RelASCohomology (StandardSimplex σ) {x | x.1.support ≠ σ} k`. -/
theorem subsingleton_relASCohomology_standardSimplex_boundary_of_lt {ι : Type u}
    {σ : Finset ι} {j : ℕ} (hcard : σ.card = j + 2) {k : ℕ} (hk1 : 1 ≤ k) (hkj : k ≤ j) :
    Subsingleton (RelASCohomology (AbstractSimplicialComplex.StandardSimplex σ)
      {x : AbstractSimplicialComplex.StandardSimplex σ | x.1.support ≠ σ} k) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  have hmj : m < j := by omega
  let Δ := AbstractSimplicialComplex.StandardSimplex σ
  let bd : Set Δ := {x : Δ | x.1.support ≠ σ}
  have hne : σ.Nonempty := Finset.card_pos.mp (by omega)
  have hclosed_bd : IsClosed bd := by
    have hcoord : ∀ w : ι, Continuous (fun x : Δ ↦ x.1 w) := fun w ↦
      (continuous_apply w).comp continuous_induced_dom
    have heq : bd = ⋃ w ∈ σ, {x : Δ | x.1 w = 0} := by
      ext x; simp only [bd, Set.mem_ofPred_eq, mem_iUnion]
      constructor
      · intro hne_supp
        obtain ⟨w, hwσ, hwn⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr
          ⟨AbstractSimplicialComplex.StandardSimplex.support_subset x, hne_supp⟩)
        exact ⟨w, hwσ, Finsupp.notMem_support_iff.mp hwn⟩
      · rintro ⟨w, hwσ, hxw⟩ heq_supp
        exact (Finsupp.mem_support_iff.mp (heq_supp.symm ▸ hwσ)) hxw
    rw [heq]
    exact σ.finite_toSet.isClosed_biUnion fun w _ ↦ isClosed_eq (hcoord w) continuous_const
  let coordRange := Set.range (fun t : Convexity.StdSimplex ℝ σ ↦ ⇑t.weights)
  let eCoord : Δ ≃ₜ coordRange := Finset.standardSimplexCoordinatesHomeomorph σ
  have hconv_range : Convex ℝ coordRange := by
    rintro _ ⟨t₁, rfl⟩ _ ⟨t₂, rfl⟩ a b ha hb hab
    refine ⟨{
      weights := Finsupp.equivFunOnFinite.symm (fun s ↦ a * t₁.weights s + b * t₂.weights s)
      nonneg := fun s ↦ by
        simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
        exact add_nonneg (mul_nonneg ha (t₁.nonneg s)) (mul_nonneg hb (t₂.nonneg s))
      total := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
        simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Finset.sum_add_distrib,
          ← Finset.mul_sum]
        rw [t₁.total_of_fintype, t₂.total_of_fintype]
        linarith }, ?_⟩
    ext s; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  obtain ⟨v₀, hv₀⟩ := hne
  have hne_range : coordRange.Nonempty :=
    ⟨_, (eCoord ⟨Finsupp.single v₀ (1 : ℝ), subset_convexHull ℝ _
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hv₀))⟩).2⟩
  have _ : ContractibleSpace coordRange := hconv_range.contractibleSpace hne_range
  have _ : CompactSpace coordRange := eCoord.compactSpace
  have hΔ_vanish : ∀ r : ℕ, Subsingleton (ReducedASCohomology Δ r) := fun r ↦
    subsingleton_reducedASCohomology_of_homeomorph eCoord r
      (subsingleton_reducedASCohomology_of_contractibleSpace r)
  have hσ_top : σ ∈ (⊤ : AbstractSimplicialComplex ι) :=
    AbstractSimplicialComplex.mem_top_iff.mpr (Finset.card_pos.mp (by omega))
  let eTop := AbstractSimplicialComplex.simplexRealizationHomeomorph
    (⊤ : AbstractSimplicialComplex ι) σ hσ_top
  have hbd_le_top : PreAbstractSimplicialComplex.simplexBoundary σ ≤
      (⊤ : AbstractSimplicialComplex ι).toPreAbstractSimplicialComplex :=
    PreAbstractSimplicialComplex.le_top _
  obtain ⟨eSph⟩ := PreAbstractSimplicialComplex.nonempty_homeomorph_simplexBoundary_sphere
    hcard hbd_le_top
  have hmem_bd_iff : ∀ x : Δ,
      (eTop x).1.1.support ∈ PreAbstractSimplicialComplex.simplexBoundary σ ↔ x ∈ bd := fun x ↦ by
    have hval : (eTop x).1.1 = x.1 :=
      AbstractSimplicialComplex.simplexRealizationHomeomorph_val _ σ hσ_top x
    rw [hval, PreAbstractSimplicialComplex.mem_simplexBoundary, Finset.ssubset_iff_subset_ne]
    refine ⟨fun h ↦ h.2.2, fun hne_s ↦
      ⟨?_, AbstractSimplicialComplex.StandardSimplex.support_subset x, hne_s⟩⟩
    rw [Finsupp.support_nonempty_iff]
    intro h0
    have hsum := AbstractSimplicialComplex.StandardSimplex.sum_eq_one x
    rw [h0] at hsum; simp at hsum
  let eBdToTop : bd ≃ₜ {y : AbstractSimplicialComplex.Realization (⊤ : AbstractSimplicialComplex ι)
      // y.1.support ∈ PreAbstractSimplicialComplex.simplexBoundary σ} :=
    { toFun := fun x ↦ ⟨(eTop x.1).1, (hmem_bd_iff x.1).mpr x.2⟩
      invFun := fun y ↦
        let ySimp : {z : AbstractSimplicialComplex.Realization (⊤ : AbstractSimplicialComplex ι) //
            z.1.support ∈ PreAbstractSimplicialComplex.simplex σ} :=
          ⟨y.1, PreAbstractSimplicialComplex.simplexBoundary_le_simplex y.2⟩
        ⟨eTop.symm ySimp, (hmem_bd_iff (eTop.symm ySimp)).mp (by
          have hy_eq : eTop (eTop.symm ySimp) = ySimp := eTop.apply_symm_apply ySimp
          rw [congrArg (fun z ↦ z.1.1.support) hy_eq]
          exact y.2)⟩
      left_inv := fun x ↦ Subtype.ext (eTop.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext <| by
        dsimp only
        exact congrArg Subtype.val (eTop.apply_symm_apply
          (⟨y.1, PreAbstractSimplicialComplex.simplexBoundary_le_simplex y.2⟩ :
            {z : AbstractSimplicialComplex.Realization (⊤ : AbstractSimplicialComplex ι) //
              z.1.support ∈ PreAbstractSimplicialComplex.simplex σ}))
      continuous_toFun := ((continuous_subtype_val.comp (eTop.continuous.comp
        continuous_subtype_val)).subtype_mk _)
      continuous_invFun := (eTop.symm.continuous.comp
        (continuous_subtype_val.subtype_mk _)).subtype_mk _ }
  let eBdSph : bd ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (j + 1))) 1 := eBdToTop.trans eSph
  have hbd_vanish : Subsingleton (ReducedASCohomology bd m) :=
    subsingleton_reducedASCohomology_of_homeomorph eBdSph m
      (subsingleton_reducedASCohomology_sphere_of_lt j hmj)
  exact (asConnectingHom_bijective_of_subsingleton hclosed_bd m (hΔ_vanish m)
    (hΔ_vanish (m + 1))).2.subsingleton

end SphereAndSimplex

end AlgebraicTopology
