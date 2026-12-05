module

public import PaperLib.GroupTheory.ArithmeticLattice.Congruence
public import PaperLib.GroupTheory.PropertyTau.Basic

import Mathlib.Algebra.Order.Chebyshev
import TauCeti.GroupTheory.FreeGroup.Linear
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection
import TauCeti.RepresentationTheory.Continuous.Invariants

/-!
# Property `(τ)` with Respect to a Subgroup Family, Unitary Induction, and Sanov's Theorem

This module develops Lubotzky's property `(τ)` with respect to a family `L : Set (Subgroup G)` of
subgroups of a discrete group `G` (Lubotzky, *Discrete Groups, Expanding Graphs and Invariant
Measures*, Birkhäuser 1994, Definition 4.3.1), proves finite-index subgroup inheritance via
finite-coset unitary induction on `ℓ²(G ⧸ H, V)`, proves Sanov's level-`4` congruence theorem
`Γ(4) ≤ sanovSubgroup` in `SL(2, ℤ)`, and deduces that `SL(2, ℤ)` fails full property `(τ)`.

## Main declarations

* `ContRepresentation.FactorsThroughFamily`: representations factoring through a finite-index
  member of `L : Set (Subgroup G)` via `G`-translates of `H`-fixed vectors (Lubotzky 1994,
  Definition 4.3.1).
* `Group.IsFamilyTauPair`, `Group.HasPropertyTauWRT`: family `(τ)`-pairs and property `(τ)` with
  respect to `L`, bridged at `Set.univ` (`Group.isFamilyTauPair_univ_iff`,
  `Group.hasPropertyTauWRT_univ_iff`), with cyclic reduction `Group.IsFamilyTauPair.norm_sq_le` and
  generating-set invariance `Group.HasPropertyTauWRT.exists_isFamilyTauPair_of_closure_eq_top`.
* `Group.IsFamilyTauPair.schreier_spectral_gap_of_fintype`,
  `Group.IsFamilyTauPair.schreier_cut_expansion_sdiff`,
  `Group.IsFamilyTauPair.schreier_cheeger_expansion`,
  `Group.IsFamilyTauPair.coset_cheeger_expansion`: Schreier $L^2$ spectral-gap and uniform Cheeger
  cut bounds on finite transitive `G`-sets and left-coset spaces `G ⧸ K` (without normality).
* `Group.IsFamilyTauPair.subgroup`, `Group.HasPropertyTauWRT.subgroup`,
  `Group.HasPropertyTau.subgroup`: finite-index subgroup inheritance via `ℓ²(G ⧸ H, V)`.
* `Matrix.SpecialLinearGroup.congruenceFamily`,
  `Matrix.SpecialLinearGroup.hasPropertyTauWRT_congruenceFamily_of_card_le_one`,
  `Matrix.SpecialLinearGroup.sanovSubgroup`, `Matrix.SpecialLinearGroup.sanovEquiv`,
  `Matrix.SpecialLinearGroup.principalCongruenceSubgroupZMod_four_le_sanovSubgroup`,
  `Matrix.SpecialLinearGroup.not_hasPropertyTau_fin_two_int`: congruence family on `SL(ι, ℤ)`,
  rank `≤ 1` base case, Sanov's free subgroup containing `Γ(4)`, and `¬ HasPropertyTau SL(2, ℤ)`.
-/

public section

open scoped InnerProductSpace Pointwise symmDiff

universe u v w

/-! ### 1. Representations factoring through a subgroup family -/

namespace ContRepresentation

section Family

variable {𝕜 G V : Type*} [Ring 𝕜] [Group G] [AddCommGroup V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [Module 𝕜 V]

/-- A continuous representation `ρ` of `G` *factors through a subgroup family* `L` (Lubotzky 1994,
Definition 4.3.1) if there exists a finite-index subgroup `H ∈ L` such that `V` is spanned over `𝕜`
by the `G`-translates of `H`-fixed vectors. -/
def FactorsThroughFamily (L : Set (Subgroup G)) (ρ : ContRepresentation 𝕜 G V) : Prop :=
  ∃ H ∈ L, H.FiniteIndex ∧
    Submodule.span 𝕜 {y : V | ∃ (g : G) (w : V), (∀ h ∈ H, ρ h w = w) ∧ y = ρ g w} = ⊤

/-- Definitional unfolding of `ContRepresentation.FactorsThroughFamily`. -/
theorem factorsThroughFamily_def (L : Set (Subgroup G)) (ρ : ContRepresentation 𝕜 G V) :
    ρ.FactorsThroughFamily L ↔
      ∃ H ∈ L, H.FiniteIndex ∧
        Submodule.span 𝕜 {y : V | ∃ (g : G) (w : V), (∀ h ∈ H, ρ h w = w) ∧ y = ρ g w} = ⊤ :=
  Iff.rfl

/-- If a finite-index member `H ∈ L` acts trivially on `V`, then `ρ` factors through `L`. -/
theorem FactorsThroughFamily.of_forall_mem_eq {L : Set (Subgroup G)} {ρ : ContRepresentation 𝕜 G V}
    {H : Subgroup G} (hHL : H ∈ L) (hH_fin : H.FiniteIndex) (htriv : ∀ h ∈ H, ∀ v : V, ρ h v = v) :
    ρ.FactorsThroughFamily L :=
  ⟨H, hHL, hH_fin, eq_top_iff.mpr fun v _ ↦
    Submodule.subset_span ⟨1, v, fun h hh ↦ htriv h hh v, by simp⟩⟩

/-- When every subgroup in `L` is normal in `G`, `ρ.FactorsThroughFamily L` is equivalent to the
existence of a normal finite-index subgroup `N ∈ L` acting trivially on `V`. -/
theorem factorsThroughFamily_iff_of_normal {L : Set (Subgroup G)} (hL : ∀ N ∈ L, N.Normal)
    (ρ : ContRepresentation 𝕜 G V) :
    ρ.FactorsThroughFamily L ↔
      ∃ N ∈ L, N.Normal ∧ N.FiniteIndex ∧ ∀ g ∈ N, ∀ v : V, ρ g v = v := by
  refine ⟨fun ⟨N, hNL, hN_fin, hspan⟩ ↦ ?_,
    fun ⟨N, hNL, _, hN_fin, htriv⟩ ↦ FactorsThroughFamily.of_forall_mem_eq hNL hN_fin htriv⟩
  have hN_norm : N.Normal := hL N hNL
  refine ⟨N, hNL, hN_norm, hN_fin, fun n hn v ↦ ?_⟩
  refine Submodule.span_induction (p := fun u _ ↦ ρ n u = u)
    (fun y hy ↦ ?_) (map_zero (ρ n))
    (fun _ _ _ _ hx hy ↦ by rw [map_add, hx, hy])
    (fun c _ _ hx ↦ by rw [map_smul, hx]) (hspan.symm ▸ Submodule.mem_top)
  obtain ⟨g, w, hw, rfl⟩ := hy
  have hconj : g⁻¹ * n * g ∈ N := by simpa using hN_norm.conj_mem n hn g⁻¹
  calc ρ n (ρ g w) = ρ (n * g) w := by
        rw [map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    _ = ρ (g * (g⁻¹ * n * g)) w := by congr 2; group
    _ = ρ g (ρ (g⁻¹ * n * g) w) := by
        rw [map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    _ = ρ g w := by rw [hw _ hconj]

/-- No continuous representation factors through the empty subgroup family. -/
@[simp]
theorem not_factorsThroughFamily_empty (ρ : ContRepresentation 𝕜 G V) :
    ¬ ρ.FactorsThroughFamily ∅ := by simp [factorsThroughFamily_def]

/-- Every representation factoring through `L` factors through a finite quotient of `G` (via the
normal core `ker (G → Perm (G ⧸ H))` of a witnessing subgroup `H ∈ L`). -/
theorem FactorsThroughFamily.factorsThroughFiniteQuotient {L : Set (Subgroup G)}
    {ρ : ContRepresentation 𝕜 G V} (hρ : ρ.FactorsThroughFamily L) :
    ρ.FactorsThroughFiniteQuotient := by
  rw [factorsThroughFiniteQuotient_def]
  obtain ⟨H, _, hH_fin, hspan⟩ := hρ
  have : H.FiniteIndex := hH_fin
  let N : Subgroup G := (MulAction.toPermHom G (G ⧸ H)).ker
  refine ⟨N, MonoidHom.normal_ker _, Subgroup.finiteIndex_ker _, fun n hn v ↦ ?_⟩
  refine Submodule.span_induction (p := fun u _ ↦ ρ n u = u)
    (fun y hy ↦ ?_) (map_zero (ρ n))
    (fun _ _ _ _ hx hy ↦ by rw [map_add, hx, hy])
    (fun c _ _ hx ↦ by rw [map_smul, hx]) (hspan.symm ▸ Submodule.mem_top)
  obtain ⟨g, w, hw, rfl⟩ := hy
  have hn_coset : QuotientGroup.mk (s := H) (n * g) = QuotientGroup.mk (s := H) g :=
    Equiv.Perm.ext_iff.mp (MonoidHom.mem_ker.mp hn) (QuotientGroup.mk (s := H) g)
  have hconj : g⁻¹ * n * g ∈ H := by
    simpa [mul_assoc] using QuotientGroup.eq.mp hn_coset.symm
  calc ρ n (ρ g w) = ρ (n * g) w := by
        rw [map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    _ = ρ (g * (g⁻¹ * n * g)) w := by congr 2; group
    _ = ρ g (ρ (g⁻¹ * n * g) w) := by
        rw [map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    _ = ρ g w := by rw [hw _ hconj]

/-- Factoring through `Set.univ` is equivalent to factoring through an arbitrary finite quotient. -/
@[simp, grind =]
theorem factorsThroughFamily_univ_iff (ρ : ContRepresentation 𝕜 G V) :
    ρ.FactorsThroughFamily Set.univ ↔ ρ.FactorsThroughFiniteQuotient :=
  ⟨FactorsThroughFamily.factorsThroughFiniteQuotient, fun hfin ↦ by
    rw [factorsThroughFiniteQuotient_def] at hfin
    obtain ⟨N, _, hN_fin, hN⟩ := hfin
    exact FactorsThroughFamily.of_forall_mem_eq (Set.mem_univ N) hN_fin hN⟩

/-- Enlarging the subgroup family preserves `ContRepresentation.FactorsThroughFamily`. -/
theorem FactorsThroughFamily.mono {L₁ L₂ : Set (Subgroup G)} {ρ : ContRepresentation 𝕜 G V}
    (hL : L₁ ⊆ L₂) (hρ : ρ.FactorsThroughFamily L₁) : ρ.FactorsThroughFamily L₂ :=
  let ⟨H, hHL, hH_fin, hspan⟩ := hρ; ⟨H, hL hHL, hH_fin, hspan⟩

/-- Cofinal refinement transfers `ContRepresentation.FactorsThroughFamily` from `L₁` to `L₂`. -/
theorem FactorsThroughFamily.of_refines {L₁ L₂ : Set (Subgroup G)} {ρ : ContRepresentation 𝕜 G V}
    (href : ∀ H₁ ∈ L₁, H₁.FiniteIndex → ∃ H₂ ∈ L₂, H₂.FiniteIndex ∧ H₂ ≤ H₁)
    (hρ : ρ.FactorsThroughFamily L₁) : ρ.FactorsThroughFamily L₂ := by
  obtain ⟨H₁, hH₁, hH₁_fin, hspan₁⟩ := hρ
  obtain ⟨H₂, hH₂, hH₂_fin, hle⟩ := href H₁ hH₁ hH₁_fin
  exact ⟨H₂, hH₂, hH₂_fin, eq_top_iff.mpr (hspan₁ ▸
    Submodule.span_mono fun _ ⟨g, w, hw, hy⟩ ↦ ⟨g, w, fun h hh ↦ hw h (hle hh), hy⟩)⟩

/-- For a family of normal subgroups, passing to a `G`-invariant submodule preserves
`ContRepresentation.FactorsThroughFamily`. -/
theorem FactorsThroughFamily.subrepresentation_of_normal {L : Set (Subgroup G)}
    (hL : ∀ N ∈ L, N.Normal) {ρ : ContRepresentation 𝕜 G V} (hρ : ρ.FactorsThroughFamily L)
    {W : Submodule 𝕜 V} (hW : ∀ g, ∀ v ∈ W, ρ g v ∈ W) :
    (ρ.subrepresentation W hW).FactorsThroughFamily L := by
  rw [factorsThroughFamily_iff_of_normal hL] at hρ ⊢
  obtain ⟨N, hNL, hN_norm, hN_fin, hN⟩ := hρ
  exact ⟨N, hNL, hN_norm, hN_fin, fun g hg v ↦
    Subtype.ext (by rw [coe_subrepresentation_apply, hN g hg v.1])⟩

/-- Every orbit of a representation factoring through a subgroup family is finite. -/
theorem FactorsThroughFamily.finite_orbit {L : Set (Subgroup G)} {ρ : ContRepresentation 𝕜 G V}
    (hρ : ρ.FactorsThroughFamily L) (v : V) : (Set.range fun g : G ↦ ρ g v).Finite :=
  hρ.factorsThroughFiniteQuotient.finite_orbit v

private theorem finiteIndex_comap_of_finiteIndex {K : Type*} [Group K] (f : K →* G)
    (H : Subgroup G) (hH : H.FiniteIndex) : (H.comap f).FiniteIndex := by
  have : H.FiniteIndex := hH
  have : Finite (G ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  let ψ : K ⧸ (H.comap f) → G ⧸ H := Quotient.map' f fun a b hab ↦ by
    rw [QuotientGroup.leftRel_apply] at hab ⊢
    simpa [map_mul, map_inv] using hab
  have hinj : Function.Injective ψ := fun x y hxy ↦
    Quotient.inductionOn₂' x y (fun a b h ↦ by
      rw [Quotient.eq'']
      have h' := Quotient.exact' h
      rw [QuotientGroup.leftRel_apply] at h' ⊢
      simpa [map_mul, map_inv] using h') hxy
  have : Finite (K ⧸ (H.comap f)) := Finite.of_injective ψ hinj
  exact Subgroup.finiteIndex_of_finite_quotient

/-- Pulling back along a surjective homomorphism `f : K →* G` maps `FactorsThroughFamily L` to
`(Subgroup.comap f) '' L` without any normality hypothesis. -/
theorem FactorsThroughFamily.restrict_comap_of_surjective {K : Type*} [Group K]
    {L : Set (Subgroup G)} {ρ : ContRepresentation 𝕜 G V} (hρ : ρ.FactorsThroughFamily L)
    {f : K →* G} (hf : Function.Surjective f) :
    (ρ.restrict f).FactorsThroughFamily ((Subgroup.comap f) '' L) := by
  obtain ⟨H, hHL, hH_fin, hspan⟩ := hρ
  refine ⟨H.comap f, ⟨H, hHL, rfl⟩, finiteIndex_comap_of_finiteIndex f H hH_fin,
    eq_top_iff.mpr (hspan ▸ Submodule.span_mono fun y ⟨g, w, hw, hy⟩ ↦ ?_)⟩
  obtain ⟨k, rfl⟩ := hf g
  exact ⟨k, w, fun m hm ↦ hw (f m) hm, hy⟩

/-- For a family of normal subgroups, pulling back along any homomorphism `f : K →* G` maps
`FactorsThroughFamily L` to `(Subgroup.comap f) '' L`. -/
theorem FactorsThroughFamily.restrict_comap_of_normal {K : Type*} [Group K]
    {L : Set (Subgroup G)} (hL : ∀ N ∈ L, N.Normal) {ρ : ContRepresentation 𝕜 G V}
    (hρ : ρ.FactorsThroughFamily L) (f : K →* G) :
    (ρ.restrict f).FactorsThroughFamily ((Subgroup.comap f) '' L) := by
  rw [factorsThroughFamily_iff_of_normal hL] at hρ
  obtain ⟨N, hNL, hN_norm, hN_fin, hN⟩ := hρ
  exact FactorsThroughFamily.of_forall_mem_eq ⟨N, hNL, rfl⟩
    (finiteIndex_comap_of_finiteIndex f N hN_fin) fun k hk v ↦ hN (f k) hk v

/-- If `f : K →* G` is surjective and `ρ.restrict f` factors through `L`, then `ρ` factors through
`(Subgroup.map f) '' L`. -/
theorem FactorsThroughFamily.of_surjective_restrict {K : Type*} [Group K] {L : Set (Subgroup K)}
    {ρ : ContRepresentation 𝕜 G V} {f : K →* G} (hf : Function.Surjective f)
    (hρ : (ρ.restrict f).FactorsThroughFamily L) :
    ρ.FactorsThroughFamily ((Subgroup.map f) '' L) := by
  obtain ⟨H, hHL, hH_fin, hspan⟩ := hρ
  have : H.FiniteIndex := hH_fin
  refine ⟨H.map f, ⟨H, hHL, rfl⟩, Subgroup.FiniteIndex.map_of_surjective H hf,
    eq_top_iff.mpr (hspan ▸ Submodule.span_mono fun _ ⟨k, w, hw, hy⟩ ↦ ?_)⟩
  exact ⟨f k, w, by rintro _ ⟨m, hm, rfl⟩; exact hw m hm, hy⟩

/-- Along a surjective `f : K →* G`, if every member of `L` has finite index in `K`, then `ρ`
factors through `(Subgroup.map f) '' L` iff `ρ.restrict f` factors through `L`. -/
theorem factorsThroughFamily_map_image_iff_of_surjective {K : Type*} [Group K]
    {L : Set (Subgroup K)} (ρ : ContRepresentation 𝕜 G V) {f : K →* G}
    (hf : Function.Surjective f) (hL : ∀ H ∈ L, H.FiniteIndex) :
    ρ.FactorsThroughFamily ((Subgroup.map f) '' L) ↔ (ρ.restrict f).FactorsThroughFamily L := by
  refine ⟨fun ⟨_, ⟨H, hHL, rfl⟩, _, hspan⟩ ↦ ?_, fun hρ ↦ hρ.of_surjective_restrict hf⟩
  refine ⟨H, hHL, hL H hHL, eq_top_iff.mpr (hspan ▸ Submodule.span_mono fun _ ⟨g, w, hw, hy⟩ ↦ ?_)⟩
  obtain ⟨k, rfl⟩ := hf g
  exact ⟨k, w, fun m hm ↦ hw (f m) (Subgroup.mem_map_of_mem f hm), hy⟩

end Family

/-- For a unitary continuous representation on a complex inner product space, passing to any
`G`-invariant subspace admitting an orthogonal projection preserves `FactorsThroughFamily`. -/
theorem FactorsThroughFamily.subrepresentation_of_isUnitary {G V : Type*} [Group G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] {L : Set (Subgroup G)}
    {ρ : ContRepresentation ℂ G V} (hunit : ρ.IsUnitary) (hρ : ρ.FactorsThroughFamily L)
    {W : Submodule ℂ V} [W.HasOrthogonalProjection] (hW : ∀ g, ∀ v ∈ W, ρ g v ∈ W) :
    (ρ.subrepresentation W hW).FactorsThroughFamily L := by
  obtain ⟨H, hHL, hH_fin, hspan⟩ := hρ
  let σ := ρ.subrepresentation W hW
  let P : V → W := fun x ↦ ⟨W.starProjection x, W.starProjection_apply_mem x⟩
  have hP_comm (g : G) (x : V) : P (ρ g x) = σ g (P x) :=
    Subtype.ext (by rw [coe_subrepresentation_apply]; exact hunit.starProjection_apply_comm hW g x)
  refine ⟨H, hHL, hH_fin, eq_top_iff.mpr fun u _ ↦ ?_⟩
  have hu : P (u : V) = u := Subtype.ext (Submodule.starProjection_eq_self_iff.mpr u.2)
  rw [← hu]
  refine Submodule.span_induction (p := fun x _ ↦ P x ∈ Submodule.span ℂ _)
    (fun y hy ↦ ?_)
    (by
      have h0 : P 0 = 0 := Subtype.ext (map_zero W.starProjection)
      rw [h0]; exact Submodule.zero_mem _)
    (fun x₁ x₂ _ _ hx₁ hx₂ ↦ by
      have hadd : P (x₁ + x₂) = P x₁ + P x₂ := Subtype.ext (map_add W.starProjection x₁ x₂)
      rw [hadd]; exact Submodule.add_mem _ hx₁ hx₂)
    (fun c x _ hx ↦ by
      have hsmul : P (c • x) = c • P x := Subtype.ext (map_smul W.starProjection c x)
      rw [hsmul]; exact Submodule.smul_mem _ c hx)
    (hspan.symm ▸ Submodule.mem_top)
  obtain ⟨g, w, hw, rfl⟩ := hy
  exact Submodule.subset_span ⟨g, P w, fun h hh ↦ by rw [← hP_comm, hw h hh], hP_comm g w⟩

/-- Transporting along a continuous linear equivalence preserves `FactorsThroughFamily`. -/
theorem FactorsThroughFamily.congr {𝕜 G V W : Type*} [NormedField 𝕜] [Group G]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    {L : Set (Subgroup G)} {ρ : ContRepresentation 𝕜 G V}
    (hρ : ρ.FactorsThroughFamily L) (e : V ≃L[𝕜] W) :
    (ContinuousLinearEquiv.congr e ρ).FactorsThroughFamily L := by
  obtain ⟨H, hHL, hH_fin, hspan⟩ := hρ
  refine ⟨H, hHL, hH_fin, eq_top_iff.mpr fun u _ ↦ ?_⟩
  rw [← e.apply_symm_apply u]
  refine Submodule.span_induction (p := fun x _ ↦ e x ∈ Submodule.span 𝕜 _)
    (fun y hy ↦ ?_)
    (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun x₁ x₂ _ _ hx₁ hx₂ ↦ by rw [map_add]; exact Submodule.add_mem _ hx₁ hx₂)
    (fun c x _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hx)
    (hspan.symm ▸ Submodule.mem_top)
  obtain ⟨g, w, hw, rfl⟩ := hy
  refine Submodule.subset_span ⟨g, e w, fun h hh ↦ ?_, ?_⟩
  · rw [ContinuousLinearEquiv.congr_apply, e.symm_apply_apply, hw h hh]
  · rw [ContinuousLinearEquiv.congr_apply, e.symm_apply_apply]

/-- For a transitive action `φ : G →* Equiv.Perm α` on a finite type `α`, if the stabilizer of some
`i₀ : α` contains a finite-index subgroup `H ∈ L`, then `ofPerm φ` factors through `L`. -/
theorem factorsThroughFamily_ofPerm_of_stabilizer {G : Type u} [Group G] {α : Type v} [Fintype α]
    {L : Set (Subgroup G)} (φ : G →* Equiv.Perm α) (htrans : ∀ i j : α, ∃ g : G, φ g i = j)
    (hstab : ∃ i₀ : α, ∃ H ∈ L, H.FiniteIndex ∧ ∀ h ∈ H, φ h i₀ = i₀) :
    (ofPerm φ).FactorsThroughFamily L := by
  classical
  obtain ⟨i₀, H, hHL, hH_fin, hfix⟩ := hstab
  let w₀ : EuclideanSpace ℂ α := EuclideanSpace.single i₀ 1
  have hw₀ : ∀ h ∈ H, ofPerm φ h w₀ = w₀ := fun h hh ↦ by
    ext k; rw [ofPerm_apply_apply]
    have heq : (φ h).symm k = i₀ ↔ k = i₀ := by rw [Equiv.symm_apply_eq, hfix h hh]
    simp [w₀, heq]
  refine ⟨H, hHL, hH_fin, eq_top_iff.mpr fun v _ ↦ ?_⟩
  have hv : v = ∑ j : α, v j • EuclideanSpace.single j (1 : ℂ) := by
    ext k; simp [Pi.single_apply]
  rw [hv]
  refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ (v j) ?_
  obtain ⟨g, hgj⟩ := htrans i₀ j
  refine Submodule.subset_span ⟨g, w₀, hw₀, ?_⟩
  ext k; rw [ofPerm_apply_apply]
  have heq : (φ g).symm k = i₀ ↔ k = j := by rw [Equiv.symm_apply_eq, hgj]
  simp [w₀, heq]

/-- If `φ.ker` contains a finite-index member of `L`, `ofPerm φ` factors through `L`. -/
theorem factorsThroughFamily_ofPerm_of_le_ker {G : Type u} [Group G] {α : Type v} [Fintype α]
    {L : Set (Subgroup G)} (φ : G →* Equiv.Perm α)
    (hker : ∃ H ∈ L, H.FiniteIndex ∧ H ≤ φ.ker) :
    (ofPerm φ).FactorsThroughFamily L := by
  obtain ⟨H, hHL, hH_fin, hle⟩ := hker
  refine FactorsThroughFamily.of_forall_mem_eq hHL hH_fin fun g hg v ↦ ?_
  ext i; rw [ofPerm_apply_apply, MonoidHom.mem_ker.mp (hle hg), inv_one, Equiv.Perm.coe_one, id]

end ContRepresentation

/-! ### 2. Family `(τ)`-pairs and `Group.HasPropertyTauWRT` -/

namespace Group

/-- A pair `(S, ε)` is a *(τ)-pair with respect to `L`* if `0 < ε` and every unitary representation
of `G` on a complex Hilbert space in universe `u` factoring through `L` satisfies
`ε ^ 2 * ‖v‖ ^ 2 ≤ ∑ s ∈ S, ‖ρ s v - v‖ ^ 2` for all `v ∈ ρ.invariantsᗮ`. -/
def IsFamilyTauPair {G : Type u} [Group G] (L : Set (Subgroup G)) (S : Finset G) (ε : ℝ) : Prop :=
  0 < ε ∧
    ∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
      (ρ : ContRepresentation ℂ G V), ρ.IsUnitary → ρ.FactorsThroughFamily L →
        ∀ v ∈ ρ.invariantsᗮ, ε ^ 2 * ‖v‖ ^ 2 ≤ ∑ s ∈ S, ‖ρ s v - v‖ ^ 2

/-- A discrete group `G` has *Lubotzky's property `(τ)` with respect to `L`* (Lubotzky 1994,
Definition 4.3.1) if there exist `S : Finset G` and `ε : ℝ` with `Group.IsFamilyTauPair L S ε`. -/
def HasPropertyTauWRT (G : Type u) [Group G] (L : Set (Subgroup G)) : Prop :=
  ∃ S : Finset G, ∃ ε : ℝ, Group.IsFamilyTauPair L S ε

/-- Definitional unfolding of `Group.HasPropertyTauWRT`. -/
theorem hasPropertyTauWRT_def (G : Type u) [Group G] (L : Set (Subgroup G)) :
    Group.HasPropertyTauWRT G L ↔ ∃ S : Finset G, ∃ ε : ℝ, Group.IsFamilyTauPair L S ε := by rfl

/-- Every group vacuously has property `(τ)` with respect to the empty subgroup family `∅`. -/
@[simp]
theorem hasPropertyTauWRT_empty (G : Type u) [Group G] : Group.HasPropertyTauWRT G ∅ :=
  ⟨∅, 1, zero_lt_one, fun _ _ _ _ ρ _ hρ ↦ absurd hρ ρ.not_factorsThroughFamily_empty⟩

section BasicAPI

variable {G : Type u} [Group G] {L L₁ L₂ : Set (Subgroup G)} {S S' : Finset G} {ε ε' : ℝ}

/-- Definitional unfolding of `Group.IsFamilyTauPair`. -/
theorem isFamilyTauPair_def (L : Set (Subgroup G)) (S : Finset G) (ε : ℝ) :
    Group.IsFamilyTauPair L S ε ↔
      0 < ε ∧
        ∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
          (ρ : ContRepresentation ℂ G V), ρ.IsUnitary → ρ.FactorsThroughFamily L →
            ∀ v ∈ ρ.invariantsᗮ, ε ^ 2 * ‖v‖ ^ 2 ≤ ∑ s ∈ S, ‖ρ s v - v‖ ^ 2 := by rfl

/-- Positivity of the constant in `Group.IsFamilyTauPair`. -/
theorem IsFamilyTauPair.pos (hτ : Group.IsFamilyTauPair L S ε) : 0 < ε := hτ.1

/-- Existence of a family `(τ)`-pair witnesses `Group.HasPropertyTauWRT`. -/
theorem IsFamilyTauPair.hasPropertyTauWRT (hτ : Group.IsFamilyTauPair L S ε) :
    Group.HasPropertyTauWRT G L := ⟨S, ε, hτ⟩

/-- A family `(τ)`-pair with respect to `Set.univ` is equivalent to an unrestricted `(τ)`-pair. -/
@[simp, grind =]
theorem isFamilyTauPair_univ_iff (S : Finset G) (ε : ℝ) :
    Group.IsFamilyTauPair (Set.univ : Set (Subgroup G)) S ε ↔ Group.IsTauPair G S ε := by
  rw [isFamilyTauPair_def, isTauPair_def]
  simp only [ContRepresentation.factorsThroughFamily_univ_iff]

variable (G) in
/-- Property `(τ)` with respect to `Set.univ` is equivalent to full property `(τ)`. -/
@[simp, grind =]
theorem hasPropertyTauWRT_univ_iff :
    Group.HasPropertyTauWRT G Set.univ ↔ Group.HasPropertyTau G := by
  rw [hasPropertyTauWRT_def, hasPropertyTau_def]; simp only [isFamilyTauPair_univ_iff]

/-- Shrinking `L`, enlarging `S`, or shrinking `ε > 0` preserves `Group.IsFamilyTauPair`. -/
theorem IsFamilyTauPair.mono (hτ : Group.IsFamilyTauPair L₂ S ε) (hL : L₁ ⊆ L₂)
    (hS : S ⊆ S') (hε' : 0 < ε') (hle : ε' ≤ ε) : Group.IsFamilyTauPair L₁ S' ε' :=
  ⟨hε', fun V _ _ _ ρ hunit hfam v hv ↦
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hε'.le hle 2) (sq_nonneg _)).trans <|
      (hτ.2 V ρ hunit (hfam.mono hL) v hv).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hS fun _ _ _ ↦ sq_nonneg _)⟩

/-- Cofinal refinement for `Group.IsFamilyTauPair`. -/
theorem IsFamilyTauPair.of_refines
    (href : ∀ H₁ ∈ L₁, H₁.FiniteIndex → ∃ H₂ ∈ L₂, H₂.FiniteIndex ∧ H₂ ≤ H₁)
    (hτ : Group.IsFamilyTauPair L₂ S ε) : Group.IsFamilyTauPair L₁ S ε :=
  ⟨hτ.1, fun V _ _ _ ρ hunit hfam v hv ↦ hτ.2 V ρ hunit (hfam.of_refines href) v hv⟩

/-- Property `(τ)` with respect to `L` is antitone in the subgroup family `L`. -/
theorem HasPropertyTauWRT.mono (hL : L₁ ⊆ L₂) (hτ : Group.HasPropertyTauWRT G L₂) :
    Group.HasPropertyTauWRT G L₁ :=
  let ⟨S, ε, hpair⟩ := hτ; ⟨S, ε, hpair.mono hL Finset.Subset.rfl hpair.pos le_rfl⟩

/-- Cofinal refinement transfers `Group.HasPropertyTauWRT` from `L₂` to `L₁`. -/
theorem HasPropertyTauWRT.of_refines
    (href : ∀ H₁ ∈ L₁, H₁.FiniteIndex → ∃ H₂ ∈ L₂, H₂.FiniteIndex ∧ H₂ ≤ H₁)
    (hτ : Group.HasPropertyTauWRT G L₂) : Group.HasPropertyTauWRT G L₁ :=
  let ⟨S, ε, hpair⟩ := hτ; ⟨S, ε, hpair.of_refines href⟩

/-- Every unrestricted `(τ)`-pair is a family `(τ)`-pair with respect to any subgroup family `L`. -/
theorem IsTauPair.isFamilyTauPair (hτ : Group.IsTauPair G S ε) (L : Set (Subgroup G)) :
    Group.IsFamilyTauPair L S ε :=
  ((isFamilyTauPair_univ_iff S ε).mpr hτ).mono (Set.subset_univ L) Finset.Subset.rfl hτ.pos le_rfl

/-- Full property `(τ)` implies property `(τ)` with respect to every subgroup family `L`. -/
theorem HasPropertyTau.hasPropertyTauWRT (hτ : Group.HasPropertyTau G) (L : Set (Subgroup G)) :
    Group.HasPropertyTauWRT G L :=
  ((hasPropertyTauWRT_univ_iff G).mpr hτ).mono (Set.subset_univ L)

variable (G) in
/-- Every finite group has property `(τ)` with respect to every subgroup family `L`. -/
theorem hasPropertyTauWRT_of_finite [Finite G] (L : Set (Subgroup G)) :
    Group.HasPropertyTauWRT G L :=
  (Group.hasPropertyTau_of_finite G).hasPropertyTauWRT L

/-- **Universe-independent family `(τ)`-pair bound** on any complex inner product space `V`. -/
theorem IsFamilyTauPair.norm_sq_le (hτ : Group.IsFamilyTauPair L S ε)
    {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ρ : ContRepresentation ℂ G V) (hunit : ρ.IsUnitary)
    (hfam : ρ.FactorsThroughFamily L) {v : V} (hv : v ∈ ρ.invariantsᗮ) :
    ε ^ 2 * ‖v‖ ^ 2 ≤ ∑ s ∈ S, ‖ρ s v - v‖ ^ 2 := by
  let W : Submodule ℂ V := Submodule.span ℂ (Set.range fun g : G ↦ ρ g v)
  have hW : ∀ g : G, ∀ u ∈ W, ρ g u ∈ W := fun g u hu ↦
    Submodule.span_induction (p := fun u _ ↦ ρ g u ∈ W)
      (fun u hu ↦ by
        obtain ⟨h, rfl⟩ := hu
        exact Submodule.subset_span ⟨g * h, by
          dsimp only; rw [map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]⟩)
      (by simp) (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact W.add_mem hx hy)
      (fun c _ _ hx ↦ by rw [map_smul]; exact W.smul_mem c hx) hu
  have : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (hfam.finite_orbit v)
  let σ : ContRepresentation ℂ G W := ρ.subrepresentation W hW
  let e : W ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ULift.{u} (Fin (Module.finrank ℂ W))) :=
    ((stdOrthonormalBasis ℂ W).reindex Equiv.ulift.symm).repr
  let τ := ContinuousLinearEquiv.congr e.toContinuousLinearEquiv σ
  let vW : W := ⟨v, Submodule.subset_span ⟨1, by simp⟩⟩
  have horth : e vW ∈ τ.invariantsᗮ := by
    rw [Submodule.mem_orthogonal]; intro y hy
    have hyW : (e.symm y : V) ∈ ρ.invariants := fun g ↦ by
      have hgy := congrArg e.symm (hy g); rw [ContinuousLinearEquiv.congr_apply] at hgy
      change e.symm (e (σ g (e.symm y))) = e.symm y at hgy; rw [e.symm_apply_apply] at hgy
      simpa [σ, ContRepresentation.coe_subrepresentation_apply] using congrArg Subtype.val hgy
    rw [← e.apply_symm_apply y, e.inner_map_map]
    exact (Submodule.mem_orthogonal _ _).mp hv (e.symm y : V) hyW
  have hdisp (g : G) : ‖τ g (e vW) - e vW‖ = ‖ρ g v - v‖ := by
    have hsub : τ g (e vW) - e vW = e (σ g vW - vW) := by
      rw [ContinuousLinearEquiv.congr_apply]
      change e (σ g (e.symm (e vW))) - e vW = e (σ g vW - vW); rw [e.symm_apply_apply, map_sub]
    rw [hsub, e.norm_map, ← Submodule.norm_coe, AddSubgroupClass.coe_sub,
      ContRepresentation.coe_subrepresentation_apply]
  have hnx : ‖e vW‖ = ‖v‖ := e.norm_map vW
  simpa only [hnx, hdisp] using hτ.2 _ τ ((hunit.subrepresentation hW).congr e)
    ((hfam.subrepresentation_of_isUnitary hunit hW).congr e.toContinuousLinearEquiv) (e vW) horth

/-- Every unitary representation factoring through `L` has spectral gap under a `(τ)`-pair. -/
theorem IsFamilyTauPair.hasSpectralGap (hτ : Group.IsFamilyTauPair L S ε)
    {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ρ : ContRepresentation ℂ G V) (hunit : ρ.IsUnitary) (hfam : ρ.FactorsThroughFamily L) :
    ρ.HasSpectralGap := by
  rw [ContRepresentation.hasSpectralGap_def]
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hτ.1
  refine ⟨S, (ε ^ 2)⁻¹, inv_pos.mpr hε2, fun v hv ↦ ?_⟩
  rw [← inv_mul_cancel_left₀ hε2.ne' (‖v‖ ^ 2)]
  exact mul_le_mul_of_nonneg_left (hτ.norm_sq_le ρ hunit hfam hv) (inv_nonneg.mpr hε2.le)

private theorem exists_word_displacement_bound_family (S : Finset G)
    {g : G} (hg : g ∈ Subgroup.closure (S : Set G)) :
    ∃ k : ℕ, ∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
      (ρ : ContRepresentation ℂ G V), ρ.IsUnitary → ∀ v : V,
        ‖ρ g v - v‖ ≤ (k : ℝ) * ∑ s ∈ S, ‖ρ s v - v‖ := by
  refine Subgroup.closure_induction (p := fun g _ ↦
    ∃ k : ℕ, ∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
      (ρ : ContRepresentation ℂ G V), ρ.IsUnitary → ∀ v : V,
        ‖ρ g v - v‖ ≤ (k : ℝ) * ∑ s ∈ S, ‖ρ s v - v‖)
    (fun s hs ↦ ⟨1, fun _ _ _ ρ _ v ↦ by
      rw [Nat.cast_one, one_mul]
      exact Finset.single_le_sum (fun t _ ↦ norm_nonneg (ρ t v - v)) hs⟩)
    ⟨0, fun _ _ _ _ _ _ ↦ by simp⟩
    (fun x y _ _ ⟨kx, hkx⟩ ⟨ky, hky⟩ ↦ ⟨kx + ky, fun V _ _ ρ hunit v ↦ by
      have htri : ‖ρ (x * y) v - v‖ ≤ ‖ρ y v - v‖ + ‖ρ x v - v‖ := by
        calc ‖ρ (x * y) v - v‖ = ‖(ρ x (ρ y v) - ρ x v) + (ρ x v - v)‖ := by
              rw [map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
                sub_add_sub_cancel]
          _ ≤ ‖ρ x (ρ y v) - ρ x v‖ + ‖ρ x v - v‖ := norm_add_le _ _
          _ = ‖ρ y v - v‖ + ‖ρ x v - v‖ := by rw [← map_sub, hunit.norm_map]
      push_cast; linarith [hkx V ρ hunit v, hky V ρ hunit v]⟩)
    (fun x _ ⟨kx, hkx⟩ ↦ ⟨kx, fun V _ _ ρ hunit v ↦ by
      have hinv : ‖ρ x⁻¹ v - v‖ = ‖ρ x v - v‖ := by
        calc ‖ρ x⁻¹ v - v‖ = ‖ρ x (ρ x⁻¹ v - v)‖ := (hunit.norm_map x _).symm
          _ = ‖v - ρ x v‖ := by
              rw [map_sub, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def,
                ← map_mul, mul_inv_cancel, map_one]; rfl
          _ = ‖ρ x v - v‖ := norm_sub_rev _ _
      rw [hinv]; exact hkx V ρ hunit v⟩) hg

/-- **Generating-set invariance of `Group.HasPropertyTauWRT`.** -/
theorem HasPropertyTauWRT.exists_isFamilyTauPair_of_closure_eq_top
    (hτ : Group.HasPropertyTauWRT G L) (hS : Subgroup.closure (S : Set G) = ⊤) :
    ∃ ε : ℝ, Group.IsFamilyTauPair L S ε := by
  classical
  obtain ⟨F, δ, hδ, hF⟩ := hτ
  choose k hk using fun g : G ↦ exists_word_displacement_bound_family S (hS ▸ Subgroup.mem_top g)
  let M : ℝ := (∑ g ∈ F, (k g : ℝ) ^ 2 * (S.card : ℝ)) + 1
  have hM_pos : 0 < M := by
    have : 0 ≤ ∑ g ∈ F, (k g : ℝ) ^ 2 * (S.card : ℝ) := Finset.sum_nonneg fun _ _ ↦ by positivity
    linarith
  let ε₀ : ℝ := δ / Real.sqrt M
  refine ⟨ε₀, div_pos hδ (Real.sqrt_pos.mpr hM_pos), fun V _ _ _ ρ hunit hfam v hv ↦ ?_⟩
  have hcs : (∑ s ∈ S, ‖ρ s v - v‖) ^ 2 ≤ (S.card : ℝ) * ∑ s ∈ S, ‖ρ s v - v‖ ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hsum_le : ∑ g ∈ F, ‖ρ g v - v‖ ^ 2 ≤
      (∑ g ∈ F, (k g : ℝ) ^ 2 * (S.card : ℝ)) * ∑ s ∈ S, ‖ρ s v - v‖ ^ 2 := by
    rw [Finset.sum_mul]; refine Finset.sum_le_sum fun g _ ↦ ?_
    calc ‖ρ g v - v‖ ^ 2 ≤ ((k g : ℝ) * ∑ s ∈ S, ‖ρ s v - v‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hk g V ρ hunit v) 2
      _ = (k g : ℝ) ^ 2 * (∑ s ∈ S, ‖ρ s v - v‖) ^ 2 := mul_pow _ _ _
      _ ≤ (k g : ℝ) ^ 2 * ((S.card : ℝ) * ∑ s ∈ S, ‖ρ s v - v‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = ((k g : ℝ) ^ 2 * (S.card : ℝ)) * ∑ s ∈ S, ‖ρ s v - v‖ ^ 2 := by ring
  have hnn : 0 ≤ ∑ s ∈ S, ‖ρ s v - v‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hbound := hF V ρ hunit hfam v hv
  have hε_sq : ε₀ ^ 2 = δ ^ 2 / M := by rw [div_pow, Real.sq_sqrt hM_pos.le]
  rw [hε_sq, div_mul_eq_mul_div, div_le_iff₀ hM_pos]; dsimp only [M] at *; nlinarith

private theorem IsFamilyTauPair.image_of_surjective_comap {K : Type v} [Group K] [DecidableEq K]
    {L_K : Set (Subgroup K)} (f : G →* K) (hf : Function.Surjective f)
    (hτ : Group.IsFamilyTauPair ((Subgroup.comap f) '' L_K) S ε) :
    Group.IsFamilyTauPair L_K (S.image f) (ε / Real.sqrt ((S.card : ℝ) + 1)) := by
  have hden_pos : 0 < (S.card : ℝ) + 1 := by positivity
  refine ⟨div_pos hτ.1 (Real.sqrt_pos.mpr hden_pos), fun V _ _ _ ρ hunit hfam v hv ↦ ?_⟩
  have hv' : v ∈ (ρ.restrict f).invariantsᗮ := by
    rw [Submodule.mem_orthogonal] at hv ⊢
    exact fun w hw ↦ hv w fun k ↦ by obtain ⟨g, rfl⟩ := hf k; exact hw g
  have hbound := hτ.norm_sq_le (ρ.restrict f) (hunit.restrict f)
    (hfam.restrict_comap_of_surjective hf) hv'
  have h1 : ∑ s ∈ S, ‖ρ (f s) v - v‖ ^ 2 ≤ ∑ _s ∈ S, ∑ t ∈ S.image f, ‖ρ t v - v‖ ^ 2 :=
    Finset.sum_le_sum fun s hs ↦ Finset.single_le_sum (f := fun t ↦ ‖ρ t v - v‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_image_of_mem f hs)
  rw [Finset.sum_const, nsmul_eq_mul] at h1
  have hnn : 0 ≤ ∑ t ∈ S.image f, ‖ρ t v - v‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [div_pow, Real.sq_sqrt hden_pos.le, div_mul_eq_mul_div, div_le_iff₀ hden_pos]
  change ε ^ 2 * ‖v‖ ^ 2 ≤ ∑ s ∈ S, ‖ρ (f s) v - v‖ ^ 2 at hbound; nlinarith

/-- Quotient permanence (image form) for `Group.IsFamilyTauPair`. -/
theorem IsFamilyTauPair.image_of_surjective {K : Type v} [Group K] [DecidableEq K]
    (hτ : Group.IsFamilyTauPair L S ε) {f : G →* K} (hf : Function.Surjective f)
    (hL : ∀ H ∈ L, H.FiniteIndex) :
    Group.IsFamilyTauPair ((Subgroup.map f) '' L) (S.image f)
      (ε / Real.sqrt ((S.card : ℝ) + 1)) := by
  refine (hτ.of_refines ?_).image_of_surjective_comap f hf
  rintro _ ⟨_, ⟨H, hHL, rfl⟩, rfl⟩ _
  exact ⟨H, hHL, hL H hHL, Subgroup.le_comap_map f H⟩

/-- **Quotient permanence of `Group.HasPropertyTauWRT` (image form).** -/
theorem HasPropertyTauWRT.of_surjective {K : Type v} [Group K]
    (hτ : Group.HasPropertyTauWRT G L) {f : G →* K}
    (hf : Function.Surjective f) (hL : ∀ H ∈ L, H.FiniteIndex) :
    Group.HasPropertyTauWRT K ((Subgroup.map f) '' L) := by
  classical obtain ⟨S, ε, hS⟩ := hτ; exact ⟨_, _, hS.image_of_surjective hf hL⟩

/-- **Quotient permanence of `Group.HasPropertyTauWRT` (preimage form).** -/
theorem HasPropertyTauWRT.of_surjective_comap {K : Type v} [Group K] {L_K : Set (Subgroup K)}
    (f : G →* K) (hf : Function.Surjective f)
    (hτ : Group.HasPropertyTauWRT G ((Subgroup.comap f) '' L_K)) :
    Group.HasPropertyTauWRT K L_K := by
  classical obtain ⟨S, ε, hS⟩ := hτ; exact ⟨_, _, hS.image_of_surjective_comap f hf⟩

end BasicAPI

end Group

/-- `Group.HasPropertyTauWRT` is invariant under group isomorphism across arbitrary universes. -/
theorem MulEquiv.hasPropertyTauWRT_iff {G : Type u} {K : Type v} [Group G] [Group K]
    (e : G ≃* K) (L : Set (Subgroup G)) :
    Group.HasPropertyTauWRT K ((Subgroup.map e.toMonoidHom) '' L) ↔
      Group.HasPropertyTauWRT G L := by
  have hcomap : (Subgroup.comap e.toMonoidHom) '' ((Subgroup.map e.toMonoidHom) '' L) = L := by
    ext N; simp only [Set.mem_image]; constructor
    · rintro ⟨_, ⟨M, hML, rfl⟩, rfl⟩
      rwa [Subgroup.comap_map_eq_self_of_injective e.injective]
    · exact fun hNL ↦ ⟨N.map e.toMonoidHom, ⟨N, hNL, rfl⟩,
        Subgroup.comap_map_eq_self_of_injective e.injective N⟩
  refine ⟨fun hK ↦ ?_, fun hG ↦
    Group.HasPropertyTauWRT.of_surjective_comap e.toMonoidHom e.surjective (hcomap.symm ▸ hG)⟩
  refine Group.HasPropertyTauWRT.of_surjective_comap e.symm.toMonoidHom e.symm.surjective
    (Group.HasPropertyTauWRT.mono ?_ hK)
  rintro _ ⟨N, hNL, rfl⟩
  refine ⟨N, hNL, SetLike.ext fun x ↦ ?_⟩
  simp only [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, Subgroup.mem_map]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ (e.symm_apply_apply y).symm ▸ hy,
    fun hx ↦ ⟨e.symm x, hx, e.apply_symm_apply x⟩⟩

/-! ### 3. Schreier $L^2$ spectral gap and uniform Cheeger cut bounds for `IsFamilyTauPair` -/

namespace Group

section Schreier

variable {G : Type u} [Group G] {L : Set (Subgroup G)} {S : Finset G} {ε : ℝ}

/-- **Schreier $L^2$ spectral gap for a subgroup family (mean-zero functions).** -/
theorem IsFamilyTauPair.schreier_spectral_gap_of_fintype (hτ : Group.IsFamilyTauPair L S ε)
    {α : Type v} [Fintype α] (φ : G →* Equiv.Perm α) (htrans : ∀ i j : α, ∃ g : G, φ g i = j)
    (hstab : ∃ i₀ : α, ∃ H ∈ L, H.FiniteIndex ∧ ∀ h ∈ H, φ h i₀ = i₀)
    (f : α → ℝ) (hsum : ∑ i : α, f i = 0) :
    ε ^ 2 * ∑ i : α, (f i) ^ 2 ≤ ∑ s ∈ S, ∑ i : α, (f (φ s i) - f i) ^ 2 := by
  have ⟨i₀, _⟩ := hstab
  let v : EuclideanSpace ℂ α := WithLp.toLp 2 (fun i : α ↦ (f i : ℂ))
  have hv_orth : v ∈ (ContRepresentation.ofPerm φ).invariantsᗮ := by
    rw [Submodule.mem_orthogonal]; intro w hw
    have hconst : ∀ i : α, w i = w i₀ := fun i ↦
      ContRepresentation.ofPerm_invariant_eq_const htrans hw i i₀
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    calc ∑ i : α, v i * star (w i) = ∑ i : α, (f i : ℂ) * star (w i₀) :=
          Finset.sum_congr rfl fun i _ ↦ by simp [v, hconst i]
      _ = ((∑ i : α, f i : ℝ) : ℂ) * star (w i₀) := by rw [← Finset.sum_mul, Complex.ofReal_sum]
      _ = 0 := by rw [hsum, Complex.ofReal_zero, zero_mul]
  have hbound := hτ.norm_sq_le (ContRepresentation.ofPerm φ)
    (ContRepresentation.isUnitary_ofPerm φ)
    (ContRepresentation.factorsThroughFamily_ofPerm_of_stabilizer φ htrans hstab) hv_orth
  have hnorm_v : ‖v‖ ^ 2 = ∑ i : α, (f i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun i _ ↦ by simp [v]
  have hnorm_disp (s : G) :
      ‖ContRepresentation.ofPerm φ s v - v‖ ^ 2 = ∑ i : α, (f (φ s i) - f i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have h1 : ∑ i : α, ‖(ContRepresentation.ofPerm φ s v - v) i‖ ^ 2 =
        ∑ i : α, (f ((φ s)⁻¹ i) - f i) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by
        change ‖ContRepresentation.ofPerm φ s v i - v i‖ ^ 2 = _
        rw [ContRepresentation.ofPerm_apply_apply]
        change ‖(f ((φ s)⁻¹ i) : ℂ) - (f i : ℂ)‖ ^ 2 = _
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [h1, ← Equiv.sum_comp (φ s)]
    exact Finset.sum_congr rfl fun i _ ↦ by
      have hinv : (φ s)⁻¹ (φ s i) = i := (φ s).symm_apply_apply i; rw [hinv]; ring
  rw [hnorm_v] at hbound; simpa only [hnorm_disp] using hbound

/-- **Schreier $L^2$ spectral gap for a subgroup family (arbitrary functions).** -/
theorem IsFamilyTauPair.schreier_spectral_gap_sub_avg_of_fintype (hτ : Group.IsFamilyTauPair L S ε)
    {α : Type v} [Fintype α] [Nonempty α] (φ : G →* Equiv.Perm α)
    (htrans : ∀ i j : α, ∃ g : G, φ g i = j)
    (hstab : ∃ i₀ : α, ∃ H ∈ L, H.FiniteIndex ∧ ∀ h ∈ H, φ h i₀ = i₀) (f : α → ℝ) :
    ε ^ 2 * ∑ x : α, (f x - (∑ y : α, f y) / (Fintype.card α : ℝ)) ^ 2 ≤
      ∑ s ∈ S, ∑ x : α, (f (φ s x) - f x) ^ 2 := by
  let μ : ℝ := (∑ y : α, f y) / (Fintype.card α : ℝ)
  have hcard_ne : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hmean : ∑ x : α, (f x - μ) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp [μ, mul_div_cancel₀ _ hcard_ne]
  simpa only [sub_sub_sub_cancel_right] using
    hτ.schreier_spectral_gap_of_fintype φ htrans hstab (fun x ↦ f x - μ) hmean

private theorem card_perm_smul_symmDiff_eq_two_sdiff {α : Type v} [DecidableEq α]
    (σ : Equiv.Perm α) (AF : Finset α) :
    ((σ • AF) ∆ AF).card = 2 * ((σ • AF) \ AF).card := by
  have h1 := Finset.card_sdiff_add_card_inter (σ • AF) AF
  have h2 := Finset.card_sdiff_add_card_inter AF (σ • AF)
  rw [Finset.card_smul_finset] at h1; rw [Finset.inter_comm AF (σ • AF)] at h2
  rw [Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]; omega

/-- **Schreier combinatorial `{0, 1}` cut expansion (symmetric difference) for a subgroup family.**
-/
theorem IsFamilyTauPair.schreier_cut_expansion_symmDiff (hτ : Group.IsFamilyTauPair L S ε)
    {α : Type v} [Finite α] [Nonempty α] (φ : G →* Equiv.Perm α)
    (htrans : ∀ i j : α, ∃ g : G, φ g i = j)
    (hstab : ∃ i₀ : α, ∃ H ∈ L, H.FiniteIndex ∧ ∀ h ∈ H, φ h i₀ = i₀) (A : Set α) :
    ε ^ 2 * ((A.ncard : ℝ) * ((Nat.card α - A.ncard : ℕ) : ℝ)) / (Nat.card α : ℝ) ≤
      ∑ s ∈ S, (((φ s '' A) ∆ A).ncard : ℝ) := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let AF : Finset α := A.toFinset
  let f : α → ℝ := fun x ↦ if x ∈ AF then 1 else 0
  have hpoinc := hτ.schreier_spectral_gap_sub_avg_of_fintype φ htrans hstab f
  have hcard_ne : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hvar : ∑ x : α, (f x - (∑ y : α, f y) / (Fintype.card α : ℝ)) ^ 2 =
      ((AF.card : ℝ) * ((Fintype.card α - AF.card : ℕ) : ℝ)) / (Fintype.card α : ℝ) := by
    have hsum_f : ∑ y : α, f y = (AF.card : ℝ) := by simp [f]
    rw [hsum_f]; let μ : ℝ := (AF.card : ℝ) / (Fintype.card α : ℝ)
    have hAF : ∑ x ∈ AF, (f x - μ) ^ 2 = (AF.card : ℝ) * (1 - μ) ^ 2 := by
      calc ∑ x ∈ AF, (f x - μ) ^ 2 = ∑ _x ∈ AF, (1 - μ) ^ 2 :=
            Finset.sum_congr rfl fun x hx ↦ by simp [f, hx]
        _ = (AF.card : ℝ) * (1 - μ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    have hAFc : ∑ x ∈ AFᶜ, (f x - μ) ^ 2 = ((Fintype.card α - AF.card : ℕ) : ℝ) * μ ^ 2 := by
      calc ∑ x ∈ AFᶜ, (f x - μ) ^ 2 = ∑ _x ∈ AFᶜ, (0 - μ) ^ 2 :=
            Finset.sum_congr rfl fun x hx ↦ by simp [f, Finset.mem_compl.mp hx]
        _ = ((Fintype.card α - AF.card : ℕ) : ℝ) * μ ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_compl]; ring
    change ∑ x : α, (f x - μ) ^ 2 = _
    rw [← Finset.sum_add_sum_compl AF, hAF, hAFc, Nat.cast_sub AF.card_le_univ]
    dsimp only [μ]; field_simp [hcard_ne]; ring
  have hdisp (s : G) : ∑ x : α, (f (φ s x) - f x) ^ 2 = (((φ s '' A) ∆ A).ncard : ℝ) := by
    let D : Finset α := ((φ s)⁻¹ • AF) ∆ AF
    have hterm (x : α) : (f (φ s x) - f x) ^ 2 = if x ∈ D then 1 else 0 := by
      have hmem : φ s x ∈ AF ↔ x ∈ (φ s)⁻¹ • AF := by
        rw [Finset.mem_inv_smul_finset_iff, Equiv.Perm.smul_def]
      by_cases hx1 : x ∈ (φ s)⁻¹ • AF <;> by_cases hx2 : x ∈ AF
      · simp [f, D, Finset.mem_symmDiff, hx1, hmem.mpr hx1, hx2]
      · simp [f, D, Finset.mem_symmDiff, hx1, hmem.mpr hx1, hx2]
      · have hx1' : φ s x ∉ AF := fun h ↦ hx1 (hmem.mp h)
        simp [f, D, Finset.mem_symmDiff, hx1, hx1', hx2]
      · have hx1' : φ s x ∉ AF := fun h ↦ hx1 (hmem.mp h)
        simp [f, D, Finset.mem_symmDiff, hx1, hx1', hx2]
    have hsum_D : ∑ x : α, (f (φ s x) - f x) ^ 2 = (D.card : ℝ) := by simp_rw [hterm]; simp
    have hcard_D : D.card = ((φ s '' A) ∆ A).ncard := by
      rw [Set.ncard_eq_toFinset_card', ← Finset.card_smul_finset (φ s) D,
        Finset.smul_finset_symmDiff, smul_inv_smul, symmDiff_comm]
      congr 1; ext x; simp [AF, Finset.mem_symmDiff, Finset.mem_smul_finset, Equiv.Perm.smul_def]
    rw [hsum_D, hcard_D]
  rw [Set.ncard_eq_toFinset_card' A, Nat.card_eq_fintype_card, mul_div_assoc]
  rw [hvar] at hpoinc; simpa only [hdisp] using hpoinc

/-- **Schreier combinatorial `{0, 1}` cut expansion (one-sided boundary) for a subgroup family.** -/
theorem IsFamilyTauPair.schreier_cut_expansion_sdiff (hτ : Group.IsFamilyTauPair L S ε)
    {α : Type v} [Finite α] [Nonempty α] (φ : G →* Equiv.Perm α)
    (htrans : ∀ i j : α, ∃ g : G, φ g i = j)
    (hstab : ∃ i₀ : α, ∃ H ∈ L, H.FiniteIndex ∧ ∀ h ∈ H, φ h i₀ = i₀) (A : Set α) :
    (ε ^ 2 / 2) * ((A.ncard : ℝ) * ((Nat.card α - A.ncard : ℕ) : ℝ)) / (Nat.card α : ℝ) ≤
      ∑ s ∈ S, (((φ s '' A) \ A).ncard : ℝ) := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  have hsymm := hτ.schreier_cut_expansion_symmDiff φ htrans hstab A
  have htwo : ∑ s ∈ S, (((φ s '' A) ∆ A).ncard : ℝ) =
      2 * ∑ s ∈ S, (((φ s '' A) \ A).ncard : ℝ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    have h1 : ((φ s '' A) ∆ A).ncard = ((φ s • A.toFinset) ∆ A.toFinset).card := by
      rw [Set.ncard_eq_toFinset_card']; congr 1; ext x
      simp [Finset.mem_symmDiff, Finset.mem_smul_finset, Equiv.Perm.smul_def]
    have h2 : ((φ s '' A) \ A).ncard = ((φ s • A.toFinset) \ A.toFinset).card := by
      rw [Set.ncard_eq_toFinset_card']; congr 1; ext x
      simp [Finset.mem_smul_finset, Equiv.Perm.smul_def]
    rw [h1, h2, card_perm_smul_symmDiff_eq_two_sdiff]; push_cast; ring
  rw [htwo] at hsymm
  have hlhs :
      (ε ^ 2 / 2) * ((A.ncard : ℝ) * ((Nat.card α - A.ncard : ℕ) : ℝ)) / (Nat.card α : ℝ) =
        (ε ^ 2 * ((A.ncard : ℝ) * ((Nat.card α - A.ncard : ℕ) : ℝ)) / (Nat.card α : ℝ)) / 2 := by
    ring
  rw [hlhs]; linarith

/-- **Schreier Cheeger edge-boundary expansion for a subgroup family.** -/
theorem IsFamilyTauPair.schreier_cheeger_expansion (hτ : Group.IsFamilyTauPair L S ε)
    {α : Type v} [Finite α] [Nonempty α] (φ : G →* Equiv.Perm α)
    (htrans : ∀ i j : α, ∃ g : G, φ g i = j)
    (hstab : ∃ i₀ : α, ∃ H ∈ L, H.FiniteIndex ∧ ∀ h ∈ H, φ h i₀ = i₀)
    {A : Set α} (hA : 2 * A.ncard ≤ Nat.card α) :
    (ε ^ 2 / 4) * (A.ncard : ℝ) ≤ ∑ s ∈ S, (((φ s '' A) \ A).ncard : ℝ) := by
  have hcut := hτ.schreier_cut_expansion_sdiff φ htrans hstab A
  have hcard_pos : (0 : ℝ) < (Nat.card α : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have hhalf : (Nat.card α : ℝ) ≤ 2 * ((Nat.card α - A.ncard : ℕ) : ℝ) := by
    exact_mod_cast (by omega : Nat.card α ≤ 2 * (Nat.card α - A.ncard))
  have hratio : (A.ncard : ℝ) / 2 ≤
      ((A.ncard : ℝ) * ((Nat.card α - A.ncard : ℕ) : ℝ)) / (Nat.card α : ℝ) := by
    rw [div_le_div_iff₀ two_pos hcard_pos]
    have : 0 ≤ (A.ncard : ℝ) := Nat.cast_nonneg _; nlinarith
  calc (ε ^ 2 / 4) * (A.ncard : ℝ) = (ε ^ 2 / 2) * ((A.ncard : ℝ) / 2) := by ring
    _ ≤ (ε ^ 2 / 2) *
          (((A.ncard : ℝ) * ((Nat.card α - A.ncard : ℕ) : ℝ)) / (Nat.card α : ℝ)) :=
      mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = (ε ^ 2 / 2) * ((A.ncard : ℝ) * ((Nat.card α - A.ncard : ℕ) : ℝ)) /
          (Nat.card α : ℝ) := (mul_div_assoc _ _ _).symm
    _ ≤ ∑ s ∈ S, (((φ s '' A) \ A).ncard : ℝ) := hcut

private theorem coset_perm_trans_and_stab {K : Subgroup G}
    (hK : ∃ H ∈ L, H.FiniteIndex ∧ H ≤ K) :
    (∀ q₁ q₂ : G ⧸ K, ∃ g : G, MulAction.toPermHom G (G ⧸ K) g q₁ = q₂) ∧
      (∃ q₀ : G ⧸ K, ∃ H ∈ L, H.FiniteIndex ∧
        ∀ h ∈ H, MulAction.toPermHom G (G ⧸ K) h q₀ = q₀) := by
  constructor
  · intro q₁ q₂; refine Quotient.inductionOn₂' q₁ q₂ fun g₁ g₂ ↦ ⟨g₂ * g₁⁻¹, ?_⟩
    change QuotientGroup.mk (s := K) ((g₂ * g₁⁻¹) * g₁) = QuotientGroup.mk (s := K) g₂
    rw [inv_mul_cancel_right]
  · obtain ⟨H, hHL, hH_fin, hHK⟩ := hK
    refine ⟨QuotientGroup.mk (s := K) 1, H, hHL, hH_fin, fun h hh ↦ ?_⟩
    change QuotientGroup.mk (s := K) (h * 1) = QuotientGroup.mk (s := K) 1
    rw [mul_one, QuotientGroup.eq, mul_one, inv_mem_iff]; exact hHK hh

private theorem toPermHom_image_eq_smul {K : Subgroup G} (s : G) (A : Set (G ⧸ K)) :
    MulAction.toPermHom G (G ⧸ K) s '' A = s • A := by ext q; simp

/-- **Left-coset one-sided cut expansion.** -/
theorem IsFamilyTauPair.coset_cut_expansion_sdiff (hτ : Group.IsFamilyTauPair L S ε)
    {K : Subgroup G} [K.FiniteIndex] (hK : ∃ H ∈ L, H.FiniteIndex ∧ H ≤ K)
    (A : Set (G ⧸ K)) :
    (ε ^ 2 / 2) * ((A.ncard : ℝ) * ((Nat.card (G ⧸ K) - A.ncard : ℕ) : ℝ)) /
      (Nat.card (G ⧸ K) : ℝ) ≤ ∑ s ∈ S, (((s • A) \ A).ncard : ℝ) := by
  obtain ⟨htrans, hstab⟩ := coset_perm_trans_and_stab hK
  simpa only [toPermHom_image_eq_smul] using
    hτ.schreier_cut_expansion_sdiff (MulAction.toPermHom G (G ⧸ K)) htrans hstab A

/-- **Left-coset symmetric-difference cut expansion.** -/
theorem IsFamilyTauPair.coset_cut_expansion_symmDiff (hτ : Group.IsFamilyTauPair L S ε)
    {K : Subgroup G} [K.FiniteIndex] (hK : ∃ H ∈ L, H.FiniteIndex ∧ H ≤ K)
    (A : Set (G ⧸ K)) :
    ε ^ 2 * ((A.ncard : ℝ) * ((Nat.card (G ⧸ K) - A.ncard : ℕ) : ℝ)) /
      (Nat.card (G ⧸ K) : ℝ) ≤ ∑ s ∈ S, (((s • A) ∆ A).ncard : ℝ) := by
  obtain ⟨htrans, hstab⟩ := coset_perm_trans_and_stab hK
  simpa only [toPermHom_image_eq_smul] using
    hτ.schreier_cut_expansion_symmDiff (MulAction.toPermHom G (G ⧸ K)) htrans hstab A

/-- **Left-coset Cheeger edge-boundary expansion.** -/
theorem IsFamilyTauPair.coset_cheeger_expansion (hτ : Group.IsFamilyTauPair L S ε)
    {K : Subgroup G} [K.FiniteIndex] (hK : ∃ H ∈ L, H.FiniteIndex ∧ H ≤ K)
    {A : Set (G ⧸ K)} (hA : 2 * A.ncard ≤ Nat.card (G ⧸ K)) :
    (ε ^ 2 / 4) * (A.ncard : ℝ) ≤ ∑ s ∈ S, (((s • A) \ A).ncard : ℝ) := by
  obtain ⟨htrans, hstab⟩ := coset_perm_trans_and_stab hK
  simpa only [toPermHom_image_eq_smul] using
    hτ.schreier_cheeger_expansion (MulAction.toPermHom G (G ⧸ K)) htrans hstab hA

end Schreier

/-! ### 4. Finite-index subgroup inheritance via finite-coset unitary induction (`Ind_H^G`) -/

section InducedSubgroup

variable {G : Type u} [Group G]

private noncomputable def cosetRep (H : Subgroup G) [DecidableEq (G ⧸ H)] (q : G ⧸ H) : G :=
  if q = QuotientGroup.mk (s := H) 1 then 1 else Quotient.out q

private theorem cosetRep_one (H : Subgroup G) [DecidableEq (G ⧸ H)] :
    cosetRep H (QuotientGroup.mk (s := H) 1) = 1 := by simp [cosetRep]

private theorem mk_cosetRep (H : Subgroup G) [DecidableEq (G ⧸ H)] (q : G ⧸ H) :
    QuotientGroup.mk (s := H) (cosetRep H q) = q := by
  dsimp only [cosetRep]; split_ifs with hq
  · exact hq.symm
  · exact QuotientGroup.out_eq' q

private noncomputable def cosetCocycle (H : Subgroup G) [DecidableEq (G ⧸ H)] (g : G)
    (q : G ⧸ H) : H :=
  ⟨(cosetRep H (g • q))⁻¹ * (g * cosetRep H q), QuotientGroup.eq.mp <| by
    have hsmul (x : G) : g • QuotientGroup.mk (s := H) x = QuotientGroup.mk (s := H) (g * x) := rfl
    rw [mk_cosetRep H (g • q), ← hsmul, mk_cosetRep H q]⟩

private theorem cosetCocycle_one (H : Subgroup G) [DecidableEq (G ⧸ H)] (q : G ⧸ H) :
    cosetCocycle H 1 q = 1 := by ext; simp [cosetCocycle]

private theorem cosetCocycle_mul (H : Subgroup G) [DecidableEq (G ⧸ H)] (g₁ g₂ : G) (q : G ⧸ H) :
    cosetCocycle H (g₁ * g₂) q = cosetCocycle H g₁ (g₂ • q) * cosetCocycle H g₂ q := by
  ext; simp only [cosetCocycle, Subgroup.coe_mul, mul_smul]; group

/-- **Quantitative finite-index subgroup inheritance of `Group.IsFamilyTauPair` via `Ind_H^G`.** -/
theorem IsFamilyTauPair.subgroup {L : Set (Subgroup G)} {S : Finset G} {ε : ℝ}
    (hτ : Group.IsFamilyTauPair L S ε) (H : Subgroup G) [H.FiniteIndex] :
    ∃ S_H : Finset H,
      Group.IsFamilyTauPair
        {M : Subgroup H | ∃ K ∈ L, K.FiniteIndex ∧ K ≤ H ∧ K.subgroupOf H ≤ M}
        S_H (ε / Real.sqrt ((S.card : ℝ) + 1)) := by
  classical
  let _ : Fintype (G ⧸ H) := Subgroup.fintypeQuotientOfFiniteIndex
  let S_H : Finset H :=
    S.biUnion fun s ↦ Finset.univ.image fun q : G ⧸ H ↦ cosetCocycle H s (s⁻¹ • q)
  have hden_pos : 0 < (S.card : ℝ) + 1 := by positivity
  refine ⟨S_H, div_pos hτ.pos (Real.sqrt_pos.mpr hden_pos), fun V _ _ _ ρ hunit hfam v hv ↦ ?_⟩
  let W := PiLp 2 fun _ : G ⧸ H ↦ V
  let indIsom (g : G) : W →ₗᵢ[ℂ] W :=
    { toFun f := WithLp.toLp 2 fun q : G ⧸ H ↦ ρ (cosetCocycle H g (g⁻¹ • q)) (f.ofLp (g⁻¹ • q))
      map_add' f₁ f₂ := by
        ext q; change ρ _ (f₁ (g⁻¹ • q) + f₂ (g⁻¹ • q)) = ρ _ (f₁ (g⁻¹ • q)) + ρ _ (f₂ (g⁻¹ • q))
        exact map_add _ _ _
      map_smul' c f := by
        ext q; change ρ _ (c • f (g⁻¹ • q)) = c • ρ _ (f (g⁻¹ • q)); exact map_smul _ _ _
      norm_map' f := by
        have hsq : ‖(WithLp.toLp 2 fun q : G ⧸ H ↦
            ρ (cosetCocycle H g (g⁻¹ • q)) (f.ofLp (g⁻¹ • q)) : W)‖ ^ 2 = ‖f‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
          exact (Finset.sum_congr rfl fun q _ ↦ by rw [hunit.norm_map]; rfl).trans
            (Equiv.sum_comp (MulAction.toPerm (g⁻¹ : G)) fun q ↦ ‖f q‖ ^ 2)
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }
  let Ind : ContRepresentation ℂ G W :=
    .ofMonoidHom
      { toFun g := (indIsom g).toContinuousLinearMap
        map_one' := ContinuousLinearMap.ext fun f ↦ by
          ext q; change ρ (cosetCocycle H 1 ((1 : G)⁻¹ • q)) (f ((1 : G)⁻¹ • q)) = f q
          simp [cosetCocycle_one]
        map_mul' g₁ g₂ := ContinuousLinearMap.ext fun f ↦ by
          ext q
          change ρ (cosetCocycle H (g₁ * g₂) ((g₁ * g₂)⁻¹ • q)) (f ((g₁ * g₂)⁻¹ • q)) =
            ρ (cosetCocycle H g₁ (g₁⁻¹ • q))
              (ρ (cosetCocycle H g₂ (g₂⁻¹ • (g₁⁻¹ • q))) (f (g₂⁻¹ • (g₁⁻¹ • q))))
          have hsmul : g₂⁻¹ • (g₁⁻¹ • q) = (g₁ * g₂)⁻¹ • q := by rw [smul_smul, mul_inv_rev]
          have hback : g₂ • ((g₁ * g₂)⁻¹ • q) = g₁⁻¹ • q := by rw [← hsmul, smul_inv_smul]
          rw [hsmul, cosetCocycle_mul H g₁ g₂ ((g₁ * g₂)⁻¹ • q), hback, map_mul,
            ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] }
  have hInd_apply (g : G) (f : W) (q : G ⧸ H) :
      Ind g f q = ρ (cosetCocycle H g (g⁻¹ • q)) (f (g⁻¹ • q)) := rfl
  have hInd_unit : Ind.IsUnitary := by
    rw [ContRepresentation.isUnitary_iff_norm_map]; exact fun g f ↦ (indIsom g).norm_map f
  have hsmul_mk (g x : G) :
      g • QuotientGroup.mk (s := H) x = QuotientGroup.mk (s := H) (g * x) := rfl
  let q₀ : G ⧸ H := QuotientGroup.mk (s := H) 1
  have hq₀_smul (h : H) : (h : G) • q₀ = q₀ := by
    change QuotientGroup.mk (s := H) ((h : G) * 1) = QuotientGroup.mk (s := H) 1
    rw [mul_one, QuotientGroup.eq, mul_one]; exact H.inv_mem h.2
  have hInd_fam : Ind.FactorsThroughFamily L := by
    obtain ⟨M, ⟨K, hKL, hK_fin, hKH, hKM⟩, _, hM_span⟩ := hfam
    refine ⟨K, hKL, hK_fin, eq_top_iff.mpr fun F _ ↦ ?_⟩
    have hF_sum : F = ∑ q : G ⧸ H, PiLp.single 2 q (F q) := by ext q'; simp
    rw [hF_sum]
    refine Submodule.sum_mem _ fun q _ ↦ ?_
    refine Submodule.span_induction (p := fun u _ ↦ PiLp.single 2 q u ∈ Submodule.span ℂ _)
      (fun y hy ↦ ?_)
      (by
        have h0 : (PiLp.single 2 q (0 : V) : W) = 0 := by ext q'; simp
        rw [h0]; exact Submodule.zero_mem _)
      (fun x₁ x₂ _ _ hx₁ hx₂ ↦ by rw [PiLp.single_add]; exact Submodule.add_mem _ hx₁ hx₂)
      (fun c x _ hx ↦ by
        have hsmul : (PiLp.single 2 q (c • x) : W) = c • PiLp.single 2 q x := by ext q'; simp
        rw [hsmul]; exact Submodule.smul_mem _ c hx)
      (hM_span.symm ▸ Submodule.mem_top)
    obtain ⟨h, w, hw, rfl⟩ := hy
    let f₀ : W := PiLp.single 2 q₀ w
    have hf₀_fix : ∀ k ∈ K, Ind k f₀ = f₀ := fun k hk ↦ by
      let kH : H := ⟨k, hKH hk⟩
      have hk_q₀ : k • q₀ = q₀ := hq₀_smul kH
      have hkinv_q₀ : k⁻¹ • q₀ = q₀ := hq₀_smul kH⁻¹
      ext q'; rw [hInd_apply]
      rcases eq_or_ne q' q₀ with rfl | hq'
      · have hcoc_k : cosetCocycle H k q₀ = kH := by
          ext; change (cosetRep H (k • q₀))⁻¹ * (k * cosetRep H q₀) = k
          rw [hk_q₀, cosetRep_one H]; group
        rw [hkinv_q₀, hcoc_k, PiLp.single_eq_same, hw kH (hKM hk)]
      · have hne : k⁻¹ • q' ≠ q₀ := fun heq ↦ hq' (by rw [← smul_inv_smul k q', heq, hk_q₀])
        simp [f₀, hne, hq']
    let g : G := cosetRep H q * (h : G)
    have hg_q₀ : g • q₀ = q := by
      dsimp only [g]; rw [mul_smul, hq₀_smul h, show cosetRep H q • q₀ = q by
        dsimp only [q₀]; rw [hsmul_mk, mul_one]; exact mk_cosetRep H q]
    refine Submodule.subset_span ⟨g, f₀, hf₀_fix, ?_⟩
    ext q'; rw [hInd_apply]
    by_cases hq' : q' = q
    · rw [hq']
      have hginv : g⁻¹ • q = q₀ := by rw [← hg_q₀, inv_smul_smul]
      have hcoc_g : cosetCocycle H g q₀ = h := by
        ext; change (cosetRep H (g • q₀))⁻¹ * (g * cosetRep H q₀) = (h : G)
        rw [hg_q₀, cosetRep_one H]; dsimp only [g]; group
      rw [hginv, hcoc_g, PiLp.single_eq_same, PiLp.single_eq_same]
    · have hne : g⁻¹ • q' ≠ q₀ := fun heq ↦ hq' (by rw [← smul_inv_smul g q', heq, hg_q₀])
      simp [f₀, hne, hq']
  have hInd_inv (f : W) (hf : f ∈ Ind.invariants) :
      f q₀ ∈ ρ.invariants ∧ ∀ q : G ⧸ H, f q = f q₀ := by
    refine ⟨fun h ↦ ?_, fun q ↦ ?_⟩
    · have hfh := congrArg (fun u : W ↦ u q₀) (hf (h : G))
      rw [hInd_apply, ← Subgroup.coe_inv, hq₀_smul h⁻¹] at hfh
      have hcoc_h : cosetCocycle H (h : G) q₀ = h := by
        ext; change (cosetRep H ((h : G) • q₀))⁻¹ * ((h : G) * cosetRep H q₀) = (h : G)
        rw [hq₀_smul h, cosetRep_one H]; group
      rwa [hcoc_h] at hfh
    · let r := cosetRep H q
      have hrq₀ : r • q₀ = q := by dsimp only [q₀]; rw [hsmul_mk, mul_one]; exact mk_cosetRep H q
      have hcoc_r : cosetCocycle H r q₀ = 1 := by
        ext; change (cosetRep H (r • q₀))⁻¹ * (r * cosetRep H q₀) = 1
        rw [hrq₀, cosetRep_one H, mul_one, inv_mul_cancel]
      have hfr := congrArg (fun u : W ↦ u q) (hf r)
      rw [hInd_apply, show r⁻¹ • q = q₀ by rw [← hrq₀, inv_smul_smul], hcoc_r, map_one,
        one_apply_eq_self] at hfr
      exact hfr.symm
  let ξ : W := WithLp.toLp 2 fun _ : G ⧸ H ↦ v
  have hξ_orth : ξ ∈ Ind.invariantsᗮ := by
    rw [Submodule.mem_orthogonal]; intro f hf; obtain ⟨hf₀, hconst⟩ := hInd_inv f hf
    have hinner₀ : ⟪f q₀, v⟫_ℂ = 0 := (Submodule.mem_orthogonal _ _).mp hv (f q₀) hf₀
    rw [PiLp.inner_apply]; exact Finset.sum_eq_zero fun q _ ↦ by
      change ⟪f q, v⟫_ℂ = 0; rw [hconst q, hinner₀]
  have hξ_norm : ‖ξ‖ ^ 2 = (Fintype.card (G ⧸ H) : ℝ) * ‖v‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; change ∑ _q : G ⧸ H, ‖v‖ ^ 2 = _
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hdisp_le (s : G) (hs : s ∈ S) :
      ‖Ind s ξ - ξ‖ ^ 2 ≤ (Fintype.card (G ⧸ H) : ℝ) * ∑ t ∈ S_H, ‖ρ t v - v‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have h1 : ∑ q : G ⧸ H, ‖(Ind s ξ - ξ) q‖ ^ 2 ≤ ∑ _q : G ⧸ H, ∑ t ∈ S_H, ‖ρ t v - v‖ ^ 2 :=
      Finset.sum_le_sum fun q _ ↦ Finset.single_le_sum (f := fun t ↦ ‖ρ t v - v‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_image_of_mem _ (Finset.mem_univ q)⟩)
    rwa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
  have h1 := Finset.sum_le_sum fun s hs ↦ hdisp_le s hs
  rw [Finset.sum_const, nsmul_eq_mul] at h1
  have : 0 ≤ ∑ t ∈ S_H, ‖ρ t v - v‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have : (0 : ℝ) < (Fintype.card (G ⧸ H) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hbound_G := hτ.2 W Ind hInd_unit hInd_fam ξ hξ_orth
  rw [hξ_norm] at hbound_G
  have hcancel : ε ^ 2 * ‖v‖ ^ 2 ≤ ((S.card : ℝ) + 1) * ∑ t ∈ S_H, ‖ρ t v - v‖ ^ 2 :=
    le_of_mul_le_mul_left (a := (Fintype.card (G ⧸ H) : ℝ)) (by nlinarith) ‹_›
  rw [div_pow, Real.sq_sqrt hden_pos.le, div_mul_eq_mul_div, div_le_iff₀ hden_pos]; linarith

/-- **Finite-index subgroup inheritance of `Group.HasPropertyTauWRT`.** -/
theorem HasPropertyTauWRT.subgroup {L : Set (Subgroup G)}
    (hG : Group.HasPropertyTauWRT G L) (H : Subgroup G) [H.FiniteIndex] :
    Group.HasPropertyTauWRT H
      {M : Subgroup H | ∃ K ∈ L, K.FiniteIndex ∧ K ≤ H ∧ K.subgroupOf H ≤ M} :=
  let ⟨_, _, hτ⟩ := hG; let ⟨S_H, hS_H⟩ := hτ.subgroup H; ⟨S_H, _, hS_H⟩

/-- **Finite-index subgroup inheritance of Lubotzky's property `(τ)`.** -/
theorem HasPropertyTau.subgroup {H : Subgroup G} [H.FiniteIndex]
    (hG : Group.HasPropertyTau G) : Group.HasPropertyTau H := by
  rw [← hasPropertyTauWRT_univ_iff] at hG ⊢
  refine (hG.subgroup H).of_refines fun M _ hM_fin ↦ ?_
  have hK_fin : (M.map H.subtype).FiniteIndex := Subgroup.finiteIndex_iff.mpr <| by
    rw [Subgroup.index_map_subtype]; exact mul_ne_zero M.index_ne_zero H.index_ne_zero
  have hKM : (M.map H.subtype).subgroupOf H ≤ M := fun h hh ↦ by
    obtain ⟨m, hm, hm_eq⟩ := hh; exact Subtype.ext hm_eq ▸ hm
  exact ⟨M, ⟨M.map H.subtype, Set.mem_univ _, hK_fin, Subgroup.map_subtype_le M, hKM⟩,
    hM_fin, le_rfl⟩

end InducedSubgroup

end Group

/-! ### 5. Congruence family on `SL(ι, ℤ)`, Sanov's congruence theorem, and `SL(2, ℤ)` sharpness -/

namespace Matrix.SpecialLinearGroup

/-- The family of integral principal congruence subgroups `Γ(N)` (`N ≠ 0`) of `SL(ι, ℤ)`. -/
def congruenceFamily (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Set (Subgroup (Matrix.SpecialLinearGroup ι ℤ)) :=
  Set.range fun N : {N : ℕ // N ≠ 0} ↦
    Matrix.SpecialLinearGroup.principalCongruenceSubgroupZMod ι N.1

section CongruenceFamilyAPI

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable (ι) in
/-- Definitional unfolding of `Matrix.SpecialLinearGroup.congruenceFamily`. -/
theorem congruenceFamily_def :
    congruenceFamily ι = Set.range fun N : {N : ℕ // N ≠ 0} ↦
      Matrix.SpecialLinearGroup.principalCongruenceSubgroupZMod ι N.1 := by rfl

/-- Membership in `Matrix.SpecialLinearGroup.congruenceFamily`. -/
@[simp, grind =]
theorem mem_congruenceFamily_iff {Γ : Subgroup (Matrix.SpecialLinearGroup ι ℤ)} :
    Γ ∈ congruenceFamily ι ↔
      ∃ N : ℕ, N ≠ 0 ∧ Matrix.SpecialLinearGroup.principalCongruenceSubgroupZMod ι N = Γ := by
  rw [congruenceFamily_def, Set.mem_range]
  exact ⟨fun ⟨⟨N, hN⟩, h⟩ ↦ ⟨N, hN, h⟩, fun ⟨N, hN, h⟩ ↦ ⟨⟨N, hN⟩, h⟩⟩

/-- Every nonzero-level principal congruence subgroup belongs to `congruenceFamily ι`. -/
theorem principalCongruenceSubgroupZMod_mem_congruenceFamily (N : ℕ) [NeZero N] :
    principalCongruenceSubgroupZMod ι N ∈ congruenceFamily ι :=
  mem_congruenceFamily_iff.mpr ⟨N, NeZero.ne N, rfl⟩

/-- Every subgroup in `congruenceFamily ι` is normal and of finite index in `SL(ι, ℤ)`. -/
theorem normal_and_finiteIndex_of_mem_congruenceFamily
    {Γ : Subgroup (Matrix.SpecialLinearGroup ι ℤ)} (hΓ : Γ ∈ congruenceFamily ι) :
    Γ.Normal ∧ Γ.FiniteIndex := by
  obtain ⟨N, hN, rfl⟩ := mem_congruenceFamily_iff.mp hΓ
  have : NeZero N := ⟨hN⟩; exact ⟨inferInstance, inferInstance⟩

variable (ι) in
/-- Property `(τ)` with respect to all congruence subgroups is equivalent to `congruenceFamily`. -/
theorem hasPropertyTauWRT_isCongruenceSubgroup_iff :
    Group.HasPropertyTauWRT (Matrix.SpecialLinearGroup ι ℤ) {Γ | IsCongruenceSubgroup Γ} ↔
      Group.HasPropertyTauWRT (Matrix.SpecialLinearGroup ι ℤ) (congruenceFamily ι) := by
  refine ⟨fun h ↦ h.mono fun Γ hΓ ↦ ?_, fun h ↦ h.of_refines fun Γ hΓ _ ↦ ?_⟩
  · obtain ⟨N, hN, rfl⟩ := mem_congruenceFamily_iff.mp hΓ
    have : NeZero N := ⟨hN⟩; exact isCongruenceSubgroup_principalCongruenceSubgroupZMod N
  · obtain ⟨N, hN, hle⟩ := isCongruenceSubgroup_iff.mp hΓ
    have : NeZero N := ⟨hN⟩
    exact ⟨principalCongruenceSubgroupZMod ι N,
      principalCongruenceSubgroupZMod_mem_congruenceFamily N, inferInstance, hle⟩

/-- **Base case `Fintype.card ι ≤ 1`:** `SL(ι, ℤ)` has property `(τ)` for `congruenceFamily ι`. -/
theorem hasPropertyTauWRT_congruenceFamily_of_card_le_one (hι : Fintype.card ι ≤ 1) :
    Group.HasPropertyTauWRT (Matrix.SpecialLinearGroup ι ℤ) (congruenceFamily ι) := by
  have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp hι
  have : Subsingleton (Matrix.SpecialLinearGroup ι ℤ) := ⟨fun g h ↦ by
    ext i j; rcases isEmpty_or_nonempty ι with hempty | hne
    · exact hempty.elim i
    · obtain ⟨i₀⟩ := hne; have : Unique ι := uniqueOfSubsingleton i₀
      have hg1 : g.1 default default = 1 := by simpa [Matrix.det_unique] using g.2
      have hh1 : h.1 default default = 1 := by simpa [Matrix.det_unique] using h.2
      rw [Subsingleton.elim i default, Subsingleton.elim j default, hg1, hh1]⟩
  exact Group.hasPropertyTauWRT_of_finite (Matrix.SpecialLinearGroup ι ℤ) (congruenceFamily ι)

end CongruenceFamilyAPI

/-- Sanov's upper transvection generator `[[1, 2], [0, 1]]` in `SL(Fin 2, ℤ)`. -/
def sanovA : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  Matrix.SpecialLinearGroup.transvection (zero_ne_one : (0 : Fin 2) ≠ 1) 2

/-- Sanov's lower transvection generator `[[1, 0], [2, 1]]` in `SL(Fin 2, ℤ)`. -/
def sanovB : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  Matrix.SpecialLinearGroup.transvection (one_ne_zero : (1 : Fin 2) ≠ 0) 2

/-- Sanov's subgroup of `SL(Fin 2, ℤ)`, generated by `sanovA` and `sanovB`. -/
def sanovSubgroup : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ) :=
  Subgroup.closure {sanovA, sanovB}

/-- Definitional unfolding of `Matrix.SpecialLinearGroup.sanovA`. -/
theorem sanovA_def :
    sanovA = Matrix.SpecialLinearGroup.transvection (zero_ne_one : (0 : Fin 2) ≠ 1) 2 := by rfl

/-- Definitional unfolding of `Matrix.SpecialLinearGroup.sanovB`. -/
theorem sanovB_def :
    sanovB = Matrix.SpecialLinearGroup.transvection (one_ne_zero : (1 : Fin 2) ≠ 0) 2 := by rfl

/-- Definitional unfolding of `Matrix.SpecialLinearGroup.sanovSubgroup`. -/
theorem sanovSubgroup_def : sanovSubgroup = Subgroup.closure {sanovA, sanovB} := by rfl

/-- `sanovA` belongs to `sanovSubgroup`. -/
theorem sanovA_mem_sanovSubgroup : sanovA ∈ sanovSubgroup := Subgroup.subset_closure (by simp)

/-- `sanovB` belongs to `sanovSubgroup`. -/
theorem sanovB_mem_sanovSubgroup : sanovB ∈ sanovSubgroup := Subgroup.subset_closure (by simp)

/-- **Sanov's freeness isomorphism** `FreeGroup (Fin 2) ≃* sanovSubgroup`. -/
noncomputable def sanovEquiv : FreeGroup (Fin 2) ≃* sanovSubgroup :=
  (MonoidHom.ofInjective (f := FreeGroup.lift ![sanovA, sanovB])
    TauCeti.injective_freeGroup_lift_transvection_two).trans
    (MulEquiv.subgroupCongr <| by
      rw [sanovSubgroup_def, FreeGroup.range_lift_eq_closure]; congr 1; ext x
      simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp at hi <;> simp [hi],
        fun hx ↦ hx.elim (fun h ↦ ⟨0, h.symm⟩) (fun h ↦ ⟨1, h.symm⟩)⟩)

/-- Evaluation of `sanovEquiv` on `FreeGroup.of 0`. -/
@[simp]
theorem coe_sanovEquiv_of_zero :
    (sanovEquiv (FreeGroup.of 0) : Matrix.SpecialLinearGroup (Fin 2) ℤ) = sanovA := by
  change FreeGroup.lift ![sanovA, sanovB] (FreeGroup.of 0) = sanovA; simp

/-- Evaluation of `sanovEquiv` on `FreeGroup.of 1`. -/
@[simp]
theorem coe_sanovEquiv_of_one :
    (sanovEquiv (FreeGroup.of 1) : Matrix.SpecialLinearGroup (Fin 2) ℤ) = sanovB := by
  change FreeGroup.lift ![sanovA, sanovB] (FreeGroup.of 1) = sanovB; simp

private theorem sanovA_zpow_coe (k : ℤ) :
    ((sanovA ^ k : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
      _root_.Matrix.transvection (0 : Fin 2) 1 (2 * k) := by
  rw [sanovA_def, Matrix.SpecialLinearGroup.transvection_zpow, zsmul_eq_mul, mul_comm]; rfl

private theorem sanovB_zpow_coe (k : ℤ) :
    ((sanovB ^ k : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
      _root_.Matrix.transvection (1 : Fin 2) 0 (2 * k) := by
  rw [sanovB_def, Matrix.SpecialLinearGroup.transvection_zpow, zsmul_eq_mul, mul_comm]; rfl

private theorem sanovA_mem_gammaTwo : sanovA ∈ principalCongruenceSubgroupZMod (Fin 2) 2 := by
  rw [mem_principalCongruenceSubgroupZMod_iff_dvd]
  intro i j; fin_cases i <;> fin_cases j <;> decide

private theorem sanovB_mem_gammaTwo : sanovB ∈ principalCongruenceSubgroupZMod (Fin 2) 2 := by
  rw [mem_principalCongruenceSubgroupZMod_iff_dvd]
  intro i j; fin_cases i <;> fin_cases j <;> decide

private theorem mem_or_neg_mem_sanovSubgroup_of_mem_gammaTwo :
    ∀ g ∈ principalCongruenceSubgroupZMod (Fin 2) 2,
      g ∈ sanovSubgroup ∨ -g ∈ sanovSubgroup := by
  suffices hmain : ∀ n : ℕ, ∀ g ∈ principalCongruenceSubgroupZMod (Fin 2) 2,
      (g 0 0).natAbs + (g 1 0).natAbs = n → g ∈ sanovSubgroup ∨ -g ∈ sanovSubgroup from
    fun g hg ↦ hmain _ g hg rfl
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro g hg hsum
    have hdvd := mem_principalCongruenceSubgroupZMod_iff_dvd.mp hg
    have ha_odd : g 0 0 % 2 = 1 := by
      obtain ⟨m, hm⟩ := hdvd 0 0; change g 0 0 - 1 = 2 * m at hm; omega
    have hb_even : 2 ∣ g 0 1 := by simpa using hdvd 0 1
    have hc_even : 2 ∣ g 1 0 := by simpa using hdvd 1 0
    by_cases hc : g 1 0 = 0
    · have hdet : g 0 0 * g 1 1 = 1 := by
        have h := g.2; rw [Matrix.det_fin_two] at h; change g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 at h
        rw [hc, mul_zero, sub_zero] at h; exact h
      obtain ⟨k, hk⟩ := hb_even
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet with ⟨h00, h11⟩ | ⟨h00, h11⟩
      · left; refine (?_ : g = sanovA ^ k) ▸ sanovSubgroup.zpow_mem sanovA_mem_sanovSubgroup k
        ext i j; rw [sanovA_zpow_coe]
        fin_cases i <;> fin_cases j <;> simp [_root_.Matrix.transvection, h00, hk, hc, h11]
      · right; refine (?_ : -g = sanovA ^ (-k)) ▸
          sanovSubgroup.zpow_mem sanovA_mem_sanovSubgroup (-k)
        ext i j; rw [coe_neg, sanovA_zpow_coe]
        fin_cases i <;> fin_cases j <;> simp [_root_.Matrix.transvection, h00, hk, hc, h11]
    · have hstep (u : Matrix.SpecialLinearGroup (Fin 2) ℤ)
          (hu2 : u ∈ principalCongruenceSubgroupZMod (Fin 2) 2) (huS : u ∈ sanovSubgroup)
          (hdec : ((u * g) 0 0).natAbs + ((u * g) 1 0).natAbs < n) :
          g ∈ sanovSubgroup ∨ -g ∈ sanovSubgroup := by
        have huinv := sanovSubgroup.inv_mem huS
        rcases ih _ hdec (u * g) ((principalCongruenceSubgroupZMod (Fin 2) 2).mul_mem hu2 hg) rfl
          with hS | hnS
        · exact Or.inl ((by simp : g = u⁻¹ * (u * g)) ▸ sanovSubgroup.mul_mem huinv hS)
        · exact Or.inr
            ((by simp [mul_neg] : -g = u⁻¹ * -(u * g)) ▸ sanovSubgroup.mul_mem huinv hnS)
      have hne : (g 0 0).natAbs ≠ (g 1 0).natAbs := by obtain ⟨m, hm⟩ := hc_even; omega
      let ε : ℤ := if (0 < g 0 0 ∧ 0 < g 1 0) ∨ (g 0 0 < 0 ∧ g 1 0 < 0) then -1 else 1
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine hstep (sanovB ^ ε)
          ((principalCongruenceSubgroupZMod (Fin 2) 2).zpow_mem sanovB_mem_gammaTwo ε)
          (sanovSubgroup.zpow_mem sanovB_mem_sanovSubgroup ε) ?_
        have h00' : (sanovB ^ ε * g) 0 0 = g 0 0 := by
          simp [coe_mul, sanovB_zpow_coe, _root_.Matrix.transvection, Matrix.mul_apply,
            Fin.sum_univ_two]
        have h10' : (sanovB ^ ε * g) 1 0 = g 1 0 + 2 * ε * g 0 0 := by
          simp [coe_mul, sanovB_zpow_coe, _root_.Matrix.transvection, Matrix.mul_apply,
            Fin.sum_univ_two]; ring
        rw [← hsum, h00', h10']; dsimp only [ε]; split_ifs <;> omega
      · refine hstep (sanovA ^ ε)
          ((principalCongruenceSubgroupZMod (Fin 2) 2).zpow_mem sanovA_mem_gammaTwo ε)
          (sanovSubgroup.zpow_mem sanovA_mem_sanovSubgroup ε) ?_
        have h00' : (sanovA ^ ε * g) 0 0 = g 0 0 + 2 * ε * g 1 0 := by
          simp [coe_mul, sanovA_zpow_coe, _root_.Matrix.transvection, Matrix.mul_apply,
            Fin.sum_univ_two]
        have h10' : (sanovA ^ ε * g) 1 0 = g 1 0 := by
          simp [coe_mul, sanovA_zpow_coe, _root_.Matrix.transvection, Matrix.mul_apply,
            Fin.sum_univ_two]
        rw [← hsum, h00', h10']; dsimp only [ε]; split_ifs <;> omega

private theorem dvd_four_diag_of_mem_sanovSubgroup {h : Matrix.SpecialLinearGroup (Fin 2) ℤ}
    (hh : h ∈ sanovSubgroup) :
    (4 : ℤ) ∣ (h 0 0 - 1) ∧ (4 : ℤ) ∣ (h 1 1 - 1) ∧ (2 : ℤ) ∣ h 0 1 ∧ (2 : ℤ) ∣ h 1 0 := by
  refine Subgroup.closure_induction
    (p := fun h _ ↦
      (4 : ℤ) ∣ (h 0 0 - 1) ∧ (4 : ℤ) ∣ (h 1 1 - 1) ∧ (2 : ℤ) ∣ h 0 1 ∧ (2 : ℤ) ∣ h 1 0)
    (fun g hg ↦ ?_) ⟨⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩⟩
    (fun x y _ _ ⟨⟨ux, hux⟩, ⟨dx, hdx⟩, ⟨bx, hbx⟩, ⟨cx, hcx⟩⟩
      ⟨⟨uy, huy⟩, ⟨dy, hdy⟩, ⟨by_, hby⟩, ⟨cy, hcy⟩⟩ ↦ ?_)
    (fun x _ ⟨hx00, hx11, hx01, hx10⟩ ↦ ?_) hh
  · rcases hg with rfl | rfl
    · exact ⟨⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩⟩
    · exact ⟨⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩⟩
  · have hx00 : x 0 0 = 1 + 4 * ux := by linarith
    have hx11 : x 1 1 = 1 + 4 * dx := by linarith
    have hy00 : y 0 0 = 1 + 4 * uy := by linarith
    have hy11 : y 1 1 = 1 + 4 * dy := by linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hx00, hy00, hbx, hcy]
      exact ⟨ux + uy + 4 * ux * uy + bx * cy, by ring⟩
    · rw [coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hx11, hy11, hcx, hby]
      exact ⟨cx * by_ + dx + dy + 4 * dx * dy, by ring⟩
    · rw [coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hx00, hy11, hbx, hby]
      exact ⟨(1 + 4 * ux) * by_ + bx * (1 + 4 * dy), by ring⟩
    · rw [coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hx11, hy00, hcx, hcy]
      exact ⟨cx * (1 + 4 * uy) + (1 + 4 * dx) * cy, by ring⟩
  · have hinv : ((x⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
        Matrix.of ![![x 1 1, -x 0 1], ![-x 1 0, x 0 0]] := by
      rw [SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    rw [hinv]; simpa using ⟨hx11, hx00, hx01, hx10⟩

/-- **Sanov's level-`4` congruence theorem:** `Γ(4) ≤ sanovSubgroup ≤ SL(Fin 2, ℤ)`. -/
theorem principalCongruenceSubgroupZMod_four_le_sanovSubgroup :
    principalCongruenceSubgroupZMod (Fin 2) 4 ≤ sanovSubgroup := by
  intro g hg
  have hg2 : g ∈ principalCongruenceSubgroupZMod (Fin 2) 2 :=
    principalCongruenceSubgroupZMod_anti_of_dvd (by decide : 2 ∣ 4) hg
  rcases mem_or_neg_mem_sanovSubgroup_of_mem_gammaTwo g hg2 with hgS | hngS
  · exact hgS
  · exfalso
    have h1 : (4 : ℤ) ∣ (g 0 0 - 1) := by
      simpa using (mem_principalCongruenceSubgroupZMod_iff_dvd.mp hg) 0 0
    have h2 : (4 : ℤ) ∣ ((-g) 0 0 - 1) := (dvd_four_diag_of_mem_sanovSubgroup hngS).1
    rw [coe_neg, Matrix.neg_apply] at h2
    obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := h2; omega

/-- `sanovSubgroup` is a congruence subgroup of `SL(Fin 2, ℤ)`. -/
theorem isCongruenceSubgroup_sanovSubgroup : IsCongruenceSubgroup sanovSubgroup :=
  isCongruenceSubgroup_iff.mpr ⟨4, by decide, principalCongruenceSubgroupZMod_four_le_sanovSubgroup⟩

/-- **Sanov's subgroup has finite index in `SL(Fin 2, ℤ)`.** -/
instance instFiniteIndexSanovSubgroup : sanovSubgroup.FiniteIndex :=
  isCongruenceSubgroup_sanovSubgroup.finiteIndex

/-- **Hypothesis-sharpness theorem:** `SL(Fin 2, ℤ)` does *not* have full property `(τ)`, because
its finite-index subgroup `sanovSubgroup ≃* FreeGroup (Fin 2)` surjects onto `Multiplicative ℤ`. -/
theorem not_hasPropertyTau_fin_two_int :
    ¬ Group.HasPropertyTau (Matrix.SpecialLinearGroup (Fin 2) ℤ) := by
  intro hτ
  have hτ_free : Group.HasPropertyTau (FreeGroup (Fin 2)) :=
    (sanovEquiv.symm.hasPropertyTau_iff).mp hτ.subgroup
  let π : FreeGroup (Fin 2) →* Multiplicative ℤ := FreeGroup.lift ![Multiplicative.ofAdd 1, 1]
  have hπ_surj : Function.Surjective π := fun z ↦
    ⟨FreeGroup.of 0 ^ Multiplicative.toAdd z, Multiplicative.toAdd.injective (by simp [π])⟩
  exact Group.not_hasPropertyTau_multiplicative_int (hτ_free.of_surjective hπ_surj)

end Matrix.SpecialLinearGroup
