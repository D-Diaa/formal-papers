module

public import PaperLib.Algebra.Tropical.BalancedFan.TransversalIntersection

import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FreeModule.PID
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Ridge Lattice Factorization, Balancing Cancellation, and Stable Pair Splitting

This module develops polyhedral cone-face equality, affine-span and intrinsic-interior openness
lemmas, integral hyperplane quotient functionals (`WeightedConeComplex.exists_int_quotient_hom`),
exact lattice-index factorization across outward ridge generators
(`PointedCone.coneLatticeIndex_eq_relIndex_mul_natAbs`), signed balancing cancellation along a
ridge (`WeightedConeComplex.ridge_pos_sum_eq_neg_sum`), and continuous linear splitting for
complementary-dimensional stable cone pairs (`WeightedConeComplex.stablePairEquiv`,
`WeightedConeComplex.stableLeft`, `WeightedConeComplex.stableRight`).

## Main declarations

- `PointedCone.eq_of_isFaceOf_of_coneDim_eq`, `PointedCone.coneSpan_sup`,
  `PointedCone.coneSpan_eq_sup_of_isOutwardRidgeGenerator`,
  `PointedCone.coeff_nonneg_of_mem_of_isOutwardRidgeGenerator`,
  `PointedCone.ker_le_of_isOutwardRidgeGenerator`,
  `PointedCone.coe_affineSpan_eq_coneSpan`,
  `PointedCone.eventually_mem_intrinsicInterior_of_mem_coneSpan`,
  `PointedCone.eventually_notMem_cone`
- `WeightedConeComplex.inf_span_singleton_eq_bot`,
  `WeightedConeComplex.sup_span_singleton_eq_top`,
  `WeightedConeComplex.exists_linearForm_ker_eq`,
  `WeightedConeComplex.exists_notMem_finset_submodule`
- `WeightedConeComplex.exists_int_quotient_hom`,
  `PointedCone.coneLatticeIndex_eq_relIndex_mul_natAbs`,
  `WeightedConeComplex.ridge_pos_sum_eq_neg_sum`
- `WeightedConeComplex.stableSpanEquiv`, `WeightedConeComplex.stablePairEquiv`,
  `WeightedConeComplex.stableLeft`, `WeightedConeComplex.stableRight`,
  `WeightedConeComplex.stableLeft_mem_coneSpan`,
  `WeightedConeComplex.stableRight_mem_coneSpan`,
  `WeightedConeComplex.stableRight_sub_stableLeft`,
  `WeightedConeComplex.stableLeft_right_eq_of_mem`,
  `WeightedConeComplex.nonempty_shifted_inter_iff_stable`,
  `WeightedConeComplex.continuous_stableLeft`,
  `WeightedConeComplex.continuous_stableRight`,
  `WeightedConeComplex.stableLeft_right_swap_neg`
-/

public section

namespace PointedCone

section ConeFaceAndOpenness

open Filter Topology

variable {n : ℕ}

/-- An extremal face `τ` of `σ` with `τ.coneDim = σ.coneDim` equals `σ`. -/
theorem eq_of_isFaceOf_of_coneDim_eq {σ τ : PointedCone ℝ (Fin n → ℝ)}
    (hface : τ.IsFaceOf σ) (hdim : τ.coneDim = σ.coneDim) : τ = σ := by
  have hspan := Submodule.eq_of_le_of_finrank_eq (PointedCone.coneSpan_mono hface.le) hdim
  calc τ = σ ⊓ PointedCone.ofSubmodule τ.coneSpan := hface.inf_coneSpan_eq.symm
    _ = σ ⊓ PointedCone.ofSubmodule σ.coneSpan := by rw [hspan]
    _ = σ := (PointedCone.IsFaceOf.refl σ).inf_coneSpan_eq

/-- The linear span of a join of two cones equals the join of their linear spans. -/
theorem coneSpan_sup {τ₁ σ₂ : PointedCone ℝ (Fin n → ℝ)} :
    (τ₁ ⊔ σ₂).coneSpan = τ₁.coneSpan ⊔ σ₂.coneSpan := by
  refine le_antisymm ?_ (sup_le (PointedCone.coneSpan_mono le_sup_left)
    (PointedCone.coneSpan_mono le_sup_right))
  rw [PointedCone.coneSpan_def, Submodule.span_le]
  rintro x hx; rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
  exact Submodule.add_mem _ (Submodule.mem_sup_left (τ₁.subset_coneSpan ha))
    (Submodule.mem_sup_right (σ₂.subset_coneSpan hb))

/-- The affine span of a pointed cone coincides with its real linear span as subsets of
$\mathbb{R}^n$. -/
theorem coe_affineSpan_eq_coneSpan (σ : PointedCone ℝ (Fin n → ℝ)) :
    (affineSpan ℝ (σ : Set (Fin n → ℝ)) : Set (Fin n → ℝ)) = (σ.coneSpan : Set (Fin n → ℝ)) := by
  ext x
  have h0 : (0 : Fin n → ℝ) ∈ affineSpan ℝ (σ : Set (Fin n → ℝ)) :=
    subset_affineSpan ℝ _ σ.zero_mem
  have hdir : (affineSpan ℝ (σ : Set (Fin n → ℝ))).direction = σ.coneSpan := by
    rw [direction_affineSpan]; refine le_antisymm ?_ ?_
    · rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨a, ha, b, hb, rfl⟩
      exact σ.coneSpan.sub_mem (σ.subset_coneSpan ha) (σ.subset_coneSpan hb)
    · rw [PointedCone.coneSpan_def, Submodule.span_le]
      exact fun a ha ↦ by simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ ha σ.zero_mem
  rw [← hdir]
  exact ⟨fun hx ↦ by simpa using AffineSubspace.vsub_mem_direction hx h0,
    fun hx ↦ by simpa using AffineSubspace.vadd_mem_of_mem_direction hx h0⟩

/-- A continuous curve staying in `τ.coneSpan` that passes through `intrinsicInterior ℝ τ` at
`t₀` stays in `intrinsicInterior ℝ τ` on a neighborhood of `t₀`. -/
theorem eventually_mem_intrinsicInterior_of_mem_coneSpan
    {τ : PointedCone ℝ (Fin n → ℝ)} {f : ℝ → (Fin n → ℝ)} (hf : Continuous f)
    (hf_span : ∀ t, f t ∈ τ.coneSpan) {t₀ : ℝ}
    (hf₀ : f t₀ ∈ intrinsicInterior ℝ (τ : Set (Fin n → ℝ))) :
    ∀ᶠ t in 𝓝 t₀, f t ∈ intrinsicInterior ℝ (τ : Set (Fin n → ℝ)) := by
  obtain ⟨y, hy, hy_eq⟩ := mem_intrinsicInterior.mp hf₀
  let g : ℝ → ↥(affineSpan ℝ (τ : Set (Fin n → ℝ))) := fun t ↦
    ⟨f t, (coe_affineSpan_eq_coneSpan τ).ge (hf_span t)⟩
  have hgt₀ : g t₀ ∈ interior (Subtype.val ⁻¹' (τ : Set (Fin n → ℝ))) := by
    rwa [show g t₀ = y from Subtype.ext hy_eq.symm]
  have hopen : IsOpen ((fun t ↦ g t) ⁻¹' interior (Subtype.val ⁻¹' (τ : Set (Fin n → ℝ)))) :=
    isOpen_interior.preimage (hf.subtype_mk _)
  exact Filter.Eventually.mono (hopen.mem_nhds hgt₀) fun t ht ↦ ⟨g t, ht, rfl⟩

/-- A continuous curve outside a finitely generated cone `σ` at `t₀` avoids `σ` on a
neighborhood of `t₀`. -/
theorem eventually_notMem_cone {σ : PointedCone ℝ (Fin n → ℝ)} (hfg : σ.FG)
    {f : ℝ → (Fin n → ℝ)} (hf : Continuous f) {t₀ : ℝ} (hf₀ : f t₀ ∉ σ) :
    ∀ᶠ t in 𝓝 t₀, f t ∉ σ :=
  ((PointedCone.FG.isClosed hfg).isOpen_compl.preimage hf).mem_nhds (x := t₀) hf₀

end ConeFaceAndOpenness

end PointedCone

namespace WeightedConeComplex

section SubmoduleWallUtils

variable {n : ℕ}

/-- A submodule `H` meets `ℝ ∙ u` trivially whenever `u ∉ H`. -/
theorem inf_span_singleton_eq_bot {H : Submodule ℝ (Fin n → ℝ)} {u : Fin n → ℝ}
    (hu : u ∉ H) : H ⊓ Submodule.span ℝ {u} = ⊥ := by
  rw [eq_bot_iff]; rintro x ⟨hxH, hxu⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hxu
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · exact absurd (by simpa [inv_smul_smul₀ hc] using H.smul_mem c⁻¹ hxH) hu

/-- A hyperplane `H₀` (`finrank H₀ + 1 = n`) and `ℝ ∙ u` (`u ∉ H₀`) span `⊤`. -/
theorem sup_span_singleton_eq_top {H₀ : Submodule ℝ (Fin n → ℝ)}
    (hH₀_dim : Module.finrank ℝ H₀ + 1 = n) {u : Fin n → ℝ} (hu : u ∉ H₀) :
    H₀ ⊔ Submodule.span ℝ {u} = ⊤ := by
  have hu_ne : u ≠ 0 := fun h0 ↦ hu (h0 ▸ H₀.zero_mem)
  have hgr := Submodule.finrank_sup_add_finrank_inf_eq H₀ (Submodule.span ℝ ({u} : Set (Fin n → ℝ)))
  rw [inf_span_singleton_eq_bot hu, finrank_bot, add_zero, finrank_span_singleton hu_ne,
    hH₀_dim] at hgr
  exact Submodule.eq_top_of_finrank_eq (hgr.trans (Module.finrank_fin_fun ℝ).symm)

/-- Existence of a linear functional with kernel equal to a hyperplane `H₀` and value `1` at a
chosen off-hyperplane vector `u₀`. -/
theorem exists_linearForm_ker_eq {H₀ : Submodule ℝ (Fin n → ℝ)}
    (hH₀_dim : Module.finrank ℝ H₀ + 1 = n) {u₀ : Fin n → ℝ} (hu₀ : u₀ ∉ H₀) :
    ∃ φ : (Fin n → ℝ) →ₗ[ℝ] ℝ, LinearMap.ker φ = H₀ ∧ φ u₀ = 1 := by
  let L : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ {u₀}
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ hu₀ (h0 ▸ H₀.zero_mem)
  have hcompl : IsCompl H₀ L := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    exact ⟨inf_span_singleton_eq_bot hu₀, sup_span_singleton_eq_top hH₀_dim hu₀⟩
  let toL : ℝ →ₗ[ℝ] L := (LinearMap.toSpanSingleton ℝ (Fin n → ℝ) u₀).codRestrict L
    fun c ↦ Submodule.mem_span_singleton.mpr ⟨c, rfl⟩
  let eL : ℝ ≃ₗ[ℝ] L := LinearEquiv.ofBijective toL
    ⟨fun _ _ h ↦ smul_left_injective ℝ hu₀_ne (congrArg Subtype.val h),
      fun ⟨_, hx⟩ ↦ let ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx; ⟨c, Subtype.ext hc⟩⟩
  let φ := eL.symm.toLinearMap.comp (L.projectionOnto H₀ hcompl.symm)
  refine ⟨φ, ?_, ?_⟩
  · ext x; simp only [LinearMap.mem_ker, φ, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_eq, map_zero, Submodule.projectionOnto_apply_eq_zero_iff]
  · have hp := L.projectionOnto_apply_of_mem_left hcompl.symm
      (Submodule.subset_span (Set.mem_singleton u₀))
    have he1 : eL 1 = ⟨u₀, Submodule.subset_span rfl⟩ := Subtype.ext (one_smul ℝ u₀)
    dsimp only [φ]; rw [LinearMap.comp_apply, hp, ← he1, LinearEquiv.coe_coe, eL.symm_apply_apply]

/-- Existence of a vector avoiding a finite family of proper subspaces of `Fin n → ℝ`. -/
theorem exists_notMem_finset_submodule (S : Finset (Submodule ℝ (Fin n → ℝ)))
    (hS : ∀ H ∈ S, Module.finrank ℝ H < n) : ∃ v : Fin n → ℝ, ∀ H ∈ S, v ∉ H := by
  obtain ⟨v, -, hv⟩ := Submodule.exists_mem_and_forall_notMem S (L := (⊤ : Submodule ℝ (Fin n → ℝ)))
    fun H hH htop ↦ absurd (by simpa [Module.finrank_fin_fun] using Submodule.finrank_mono htop)
      (not_le.mpr (hS H hH))
  exact ⟨v, hv⟩

end SubmoduleWallUtils

end WeightedConeComplex

namespace PointedCone

section OutwardRidgeSpan

variable {n : ℕ}

/-- Every element of `σ₁` decomposing as `z + c • u` with `z ∈ τ₁.coneSpan` along an outward
ridge generator `u` satisfies `0 ≤ c`. -/
theorem coeff_nonneg_of_mem_of_isOutwardRidgeGenerator {σ₁ τ₁ : PointedCone ℝ (Fin n → ℝ)}
    {u : Fin n → ℤ} (hgen : σ₁.IsOutwardRidgeGenerator τ₁ u)
    {z : Fin n → ℝ} (hz : z ∈ τ₁.coneSpan) {c : ℝ}
    (hmem : z + c • intVecToReal u ∈ σ₁) : 0 ≤ c := by
  by_contra! hc
  obtain ⟨y, hy, huy⟩ := hgen.exists_add_mem
  have h1 : (-c)⁻¹ • z - intVecToReal u ∈ σ₁ := by
    have hsm := PointedCone.smul_mem σ₁ (inv_nonneg.mpr (neg_pos.mpr hc).le) hmem
    rwa [show (-c)⁻¹ • (z + c • intVecToReal u) = (-c)⁻¹ • z - intVecToReal u by
      rw [smul_add, smul_smul, inv_neg, neg_mul, inv_mul_cancel₀ hc.ne, neg_one_smul,
        sub_eq_add_neg]] at hsm
  have hsum_τ := hgen.isFaceOf.mem_of_mem_coneSpan (σ₁.add_mem huy h1)
    ((show (intVecToReal u + y) + ((-c)⁻¹ • z - intVecToReal u) = y + (-c)⁻¹ • z by abel) ▸
      τ₁.coneSpan.add_mem hy (τ₁.coneSpan.smul_mem _ hz))
  have huy_τ := hgen.isFaceOf.mem_of_add_mem_left huy h1 hsum_τ
  exact hgen.notMem_coneSpan (by simpa using τ₁.coneSpan.sub_mem (τ₁.subset_coneSpan huy_τ) hy)

/-- The linear span of `σ₁` splits as `τ₁.coneSpan ⊔ span {intVecToReal u}` along an outward
ridge generator `u`. -/
theorem coneSpan_eq_sup_of_isOutwardRidgeGenerator {σ₁ τ₁ : PointedCone ℝ (Fin n → ℝ)}
    {u : Fin n → ℤ} (hgen : σ₁.IsOutwardRidgeGenerator τ₁ u) :
    σ₁.coneSpan = τ₁.coneSpan ⊔ Submodule.span ℝ {intVecToReal u} := by
  have hu_ne : intVecToReal u ≠ 0 := fun h0 ↦ hgen.notMem_coneSpan (h0 ▸ τ₁.coneSpan.zero_mem)
  have hle : τ₁.coneSpan ⊔ Submodule.span ℝ {intVecToReal u} ≤ σ₁.coneSpan :=
    sup_le (PointedCone.coneSpan_mono hgen.isFaceOf.le) (Submodule.span_le.mpr
      (Set.singleton_subset_iff.mpr (PointedCone.mem_coneLattice_iff.mp hgen.mem_coneLattice)))
  have hgr := Submodule.finrank_sup_add_finrank_inf_eq τ₁.coneSpan
    (Submodule.span ℝ ({intVecToReal u} : Set (Fin n → ℝ)))
  rw [WeightedConeComplex.inf_span_singleton_eq_bot hgen.notMem_coneSpan, finrank_bot, add_zero,
    finrank_span_singleton hu_ne, ← PointedCone.coneDim_def,
    hgen.coneDim_add_one, PointedCone.coneDim_def] at hgr
  exact (Submodule.eq_of_le_of_finrank_eq hle hgr).symm

/-- If a linear form `φ` vanishes on `τ₁.coneSpan` and satisfies `φ (intVecToReal u) ≠ 0`, then
`σ₁.coneSpan ∩ ker φ ≤ τ₁.coneSpan`. -/
theorem ker_le_of_isOutwardRidgeGenerator {σ₁ τ₁ : PointedCone ℝ (Fin n → ℝ)}
    {u : Fin n → ℤ} (hgen : σ₁.IsOutwardRidgeGenerator τ₁ u) {φ : (Fin n → ℝ) →ₗ[ℝ] ℝ}
    (hτ₁_ker : τ₁.coneSpan ≤ LinearMap.ker φ) (hu_φ : φ (intVecToReal u) ≠ 0) :
    ∀ x ∈ σ₁.coneSpan, φ x = 0 → x ∈ τ₁.coneSpan := by
  intro x hx hφx; rw [coneSpan_eq_sup_of_isOutwardRidgeGenerator hgen] at hx
  rcases Submodule.mem_sup.mp hx with ⟨z, hz, _, hcu, rfl⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hcu
  rw [map_add, map_smul, LinearMap.mem_ker.mp (hτ₁_ker hz), zero_add, smul_eq_mul] at hφx
  rcases mul_eq_zero.mp hφx with rfl | h0
  · simpa using hz
  · exact absurd h0 hu_φ

/-- **Ridge lattice-index factorization**: along an outward ridge generator `u` of `σ₁ ≻ τ₁` into a
hyperplane `H₀` containing `τ₁.coneSpan` and `σ₂.coneSpan`,
`σ₁.coneLatticeIndex σ₂ = relIndex (τ₁.coneLattice ⊔ σ₂.coneLattice) K_sat * |ψ u|`. -/
theorem coneLatticeIndex_eq_relIndex_mul_natAbs {σ₁ τ₁ σ₂ : PointedCone ℝ (Fin n → ℝ)}
    {u : Fin n → ℤ} (hgen : σ₁.IsOutwardRidgeGenerator τ₁ u)
    {H₀ : Submodule ℝ (Fin n → ℝ)} (hτ₁_le : τ₁.coneSpan ≤ H₀) (hσ₂_le : σ₂.coneSpan ≤ H₀)
    {ψ : (Fin n → ℤ) →+ ℤ} (hψ_surj : Function.Surjective ψ)
    (hψ_ker : ψ.ker = H₀.toAddSubgroup.comap intVecToRealAddHom) (hu_ne : ψ u ≠ 0) :
    PaperLib.PointedCone.coneLatticeIndex σ₁ σ₂ =
      (τ₁.coneLattice ⊔ σ₂.coneLattice).relIndex (H₀.toAddSubgroup.comap intVecToRealAddHom) *
        (ψ u).natAbs := by
  let K_sat : AddSubgroup (Fin n → ℤ) := H₀.toAddSubgroup.comap intVecToRealAddHom
  let K : AddSubgroup (Fin n → ℤ) := τ₁.coneLattice ⊔ σ₂.coneLattice
  let U : AddSubgroup (Fin n → ℤ) := AddSubgroup.zmultiples u
  have hK_le : K ≤ K_sat := sup_le (fun _ hz ↦ hτ₁_le (PointedCone.mem_coneLattice_iff.mp hz))
    (fun _ hz ↦ hσ₂_le (PointedCone.mem_coneLattice_iff.mp hz))
  have hsup_eq : (K ⊔ U) ⊔ K_sat = K_sat ⊔ U := by
    rw [sup_right_comm, sup_of_le_right hK_le]
  have hinf_eq : (K ⊔ U) ⊓ K_sat = K := by
    refine le_antisymm (fun z ⟨hzu, hz⟩ ↦ ?_) (le_inf le_sup_left hK_le)
    rcases AddSubgroup.mem_sup.mp hzu with ⟨k, hk, w, hw, hkw⟩
    obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hw
    have hk_ker : ψ k = 0 := by rw [← AddMonoidHom.mem_ker, hψ_ker]; exact hK_le hk
    have hz_ker : ψ z = 0 := by rw [← AddMonoidHom.mem_ker, hψ_ker]; exact hz
    have hmul : m * ψ u = 0 := by
      have h1 := congrArg ψ hkw
      rw [map_add, map_zsmul, hk_ker, zero_add, hz_ker, smul_eq_mul] at h1; exact h1
    rcases mul_eq_zero.mp hmul with rfl | hu0
    · simpa [← hkw] using hk
    · exact absurd hu0 hu_ne
  have hmap_u : U.map ψ = AddSubgroup.zmultiples (ψ u) := by
    ext m; simp only [AddSubgroup.mem_map, U, AddSubgroup.mem_zmultiples_iff]
    exact ⟨fun ⟨_, ⟨c, rfl⟩, hc⟩ ↦ ⟨c, by rw [map_zsmul, smul_eq_mul] at hc; exact hc⟩,
      fun ⟨c, hc⟩ ↦ ⟨c • u, ⟨c, rfl⟩, by rw [map_zsmul, smul_eq_mul]; exact hc⟩⟩
  have hidx_map : (K_sat ⊔ U).index = (ψ u).natAbs := by
    have hm := AddSubgroup.index_map U ψ
    rw [hmap_u, Int.index_zmultiples, hψ_ker, sup_comm U K_sat,
      ψ.range_eq_top_of_surjective hψ_surj, AddSubgroup.index_top, mul_one] at hm; exact hm.symm
  have hrel_eq : (K ⊔ U).relIndex (K_sat ⊔ U) = K.relIndex K_sat := by
    rw [← hsup_eq, AddSubgroup.relIndex_sup_left, ← AddSubgroup.inf_relIndex_right, hinf_eq]
  rw [PaperLib.PointedCone.coneLatticeIndex_def, hgen.coneLattice_eq, sup_right_comm,
    ← AddSubgroup.relIndex_mul_index (sup_le_sup_right hK_le U), hrel_eq, hidx_map]

end OutwardRidgeSpan

end PointedCone

namespace WeightedConeComplex

section LatticeAndRidgeAlgebra

variable {n : ℕ}

private noncomputable def filterPred {α : Type*} (S : Finset α) (P : α → Prop) : Finset α := by
  classical exact S.filter P

private lemma mem_filterPred {α : Type*} {S : Finset α} {P : α → Prop} {x : α} :
    x ∈ filterPred S P ↔ x ∈ S ∧ P x := by
  classical dsimp only [filterPred]; exact Finset.mem_filter

private lemma sum_natAbs_pos_eq_neg {ι : Type*} (s : Finset ι) (a : ι → ℤ)
    (hsum : ∑ i ∈ s, a i = 0) :
    (∑ i ∈ filterPred s (fun i ↦ 0 < a i), (a i).natAbs) =
      ∑ i ∈ filterPred s (fun i ↦ a i < 0), (a i).natAbs := by
  classical
  have hf1 : filterPred s (fun i ↦ 0 < a i) = s.filter (fun i ↦ 0 < a i) := by
    ext i; simp only [mem_filterPred, Finset.mem_filter]
  have hf2 : filterPred s (fun i ↦ a i < 0) = s.filter (fun i ↦ a i < 0) := by
    ext i; simp only [mem_filterPred, Finset.mem_filter]
  apply Nat.cast_injective (R := ℤ)
  rw [hf1, hf2, Nat.cast_sum, Nat.cast_sum, Finset.sum_filter, Finset.sum_filter, ← sub_eq_zero,
    ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun i _ ↦ (by split_ifs <;> omega :
      ((if 0 < a i then ((a i).natAbs : ℤ) else 0) -
        (if a i < 0 then ((a i).natAbs : ℤ) else 0)) = a i), hsum]

/-- Existence of a surjective primitive integral quotient homomorphism `ψ : (Fin n → ℤ) →+ ℤ`
whose kernel is `H₀ ∩ ℤⁿ` whenever `H₀` is spanned by a rational cone of codimension `1`. -/
theorem exists_int_quotient_hom {H₀ : Submodule ℝ (Fin n → ℝ)}
    (hH₀_dim : Module.finrank ℝ H₀ + 1 = n)
    {C : PointedCone ℝ (Fin n → ℝ)} (hC_rat : C.IsRationalCone) (hC_span : C.coneSpan = H₀) :
    ∃ (ψ : (Fin n → ℤ) →+ ℤ) (z₀ : Fin n → ℤ),
      Function.Surjective ψ ∧ ψ.ker = H₀.toAddSubgroup.comap intVecToRealAddHom ∧
      ψ z₀ = 1 ∧ intVecToReal z₀ ∉ H₀ ∧
      ∀ u : Fin n → ℤ, intVecToReal u - (ψ u : ℝ) • intVecToReal z₀ ∈ H₀ := by
  classical
  let K_sat : AddSubgroup (Fin n → ℤ) := H₀.toAddSubgroup.comap intVecToRealAddHom
  let M : Submodule ℤ (Fin n → ℤ) := K_sat.toIntSubmodule
  let Q := (Fin n → ℤ) ⧸ M
  have htf : Module.IsTorsionFree ℤ Q := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]; intro k q hkq
    induction q using Submodule.Quotient.induction_on with
    | H z =>
      rw [or_iff_not_imp_left]; intro hk
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hkq
      rw [Submodule.Quotient.mk_eq_zero]
      have hsat : intVecToReal (k • z) ∈ H₀ := hkq
      rw [intVecToReal_zsmul] at hsat; change intVecToReal z ∈ H₀
      simpa [inv_smul_smul₀ (Int.cast_ne_zero.mpr hk : (k : ℝ) ≠ 0)] using
        H₀.smul_mem (k : ℝ)⁻¹ hsat
  have : Module.Free ℤ Q := inferInstance
  have : Module.Free ℤ M := inferInstance
  have : Module.Finite ℤ Q :=
    Module.Finite.of_surjective (Submodule.mkQ M) (Submodule.mkQ_surjective M)
  have hM_le : Module.finrank ℤ M ≤ Module.finrank ℝ H₀ := by
    let bM := Module.Free.chooseBasis ℤ M
    have hli : LinearIndependent ℝ (fun j ↦ (⟨intVecToReal (bM j).1, (bM j).2⟩ : H₀)) :=
      LinearIndependent.of_comp H₀.subtype <| linearIndependent_intVecToReal_comp_iff.mpr <|
        bM.linearIndependent.map' M.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
    rw [Module.finrank_eq_card_chooseBasisIndex]; exact hli.fintype_card_le_finrank
  have hM_ge : Module.finrank ℝ H₀ ≤ Module.finrank ℤ M := by
    have hle : C.coneLattice.toIntSubmodule ≤ M := fun z hz ↦ by
      change z ∈ C.coneLattice at hz; rwa [PointedCone.mem_coneLattice_iff, hC_span] at hz
    have heq := (AddEquiv.toIntLinearEquiv (AddEquiv.refl C.coneLattice)).finrank_eq
    rw [show Module.finrank ℝ H₀ = C.coneDim by rw [← hC_span, PointedCone.coneDim_def],
      ← hC_rat.finrank_coneLattice_eq_coneDim, heq]; exact Submodule.finrank_mono hle
  let bQ := Module.Free.chooseBasis ℤ Q
  choose liftQ hliftQ using fun j ↦ Submodule.Quotient.mk_surjective M (bQ j)
  let sec : Q →ₗ[ℤ] (Fin n → ℤ) := bQ.constr ℤ liftQ
  have hsec : ∀ q : Q, Submodule.mkQ M (sec q) = q := fun q ↦
    LinearMap.congr_fun (bQ.ext fun j ↦ by
      change Submodule.mkQ M (bQ.constr ℤ liftQ (bQ j)) = bQ j
      rw [Module.Basis.constr_basis]; exact hliftQ j : (Submodule.mkQ M).comp sec = LinearMap.id) q
  let splitEquiv : (Fin n → ℤ) ≃ₗ[ℤ] M × Q :=
    { toFun x := (⟨x - sec (Submodule.mkQ M x), (Submodule.Quotient.mk_eq_zero M).mp (by
        change Submodule.mkQ M (x - sec (Submodule.mkQ M x)) = 0; rw [map_sub, hsec, sub_self])⟩,
        Submodule.mkQ M x)
      map_add' x y := Prod.ext (Subtype.ext (by simp [map_add]; abel)) (map_add _ x y)
      map_smul' r x := Prod.ext (Subtype.ext (by
        simp only [map_smul, smul_sub, RingHom.id_apply, Prod.smul_fst, Submodule.coe_smul]))
        (map_smul _ r x)
      invFun p := M.subtype p.1 + sec p.2
      left_inv x := by simp
      right_inv := fun ⟨⟨k, hk⟩, q⟩ ↦ by
        have hmk0 : Submodule.mkQ M k = 0 := (Submodule.Quotient.mk_eq_zero M).mpr hk
        exact Prod.ext (Subtype.ext (by
          change (k + sec q) - sec (Submodule.mkQ M (k + sec q)) = k
          rw [map_add, hmk0, zero_add, hsec, add_sub_cancel_right]))
          (by change Submodule.mkQ M (k + sec q) = q; rw [map_add, hmk0, zero_add, hsec]) }
  have hfr_sum : Module.finrank ℤ M + Module.finrank ℤ Q = n := by
    rw [← Module.finrank_prod, ← splitEquiv.finrank_eq, Module.finrank_fin_fun]
  obtain ⟨j₀, hj₀⟩ := Fintype.card_eq_one_iff.mp
    (by rw [← Module.finrank_eq_card_chooseBasisIndex (R := ℤ) (M := Q)]; omega)
  let z₀ : Fin n → ℤ := liftQ j₀
  let ψ : (Fin n → ℤ) →+ ℤ :=
    ((LinearMap.proj j₀).comp (bQ.equivFun.toLinearMap.comp (Submodule.mkQ M))).toAddMonoidHom
  have hψ_apply : ∀ u : Fin n → ℤ, ψ u = bQ.equivFun (Submodule.Quotient.mk u) j₀ := fun _ ↦ rfl
  have hψz₀ : ψ z₀ = 1 := by rw [hψ_apply, hliftQ j₀, Module.Basis.equivFun_self]; simp
  have hker : ψ.ker = K_sat := by
    ext u; rw [AddMonoidHom.mem_ker, hψ_apply]
    exact ⟨fun hu ↦ (Submodule.Quotient.mk_eq_zero M).mp (bQ.equivFun.injective (by
        ext j; simp [hj₀ j, hu])),
      fun hu ↦ by rw [(Submodule.Quotient.mk_eq_zero M).mpr hu, map_zero]; rfl⟩
  refine ⟨ψ, z₀, fun m ↦ ⟨m • z₀, by rw [map_zsmul, hψz₀, smul_eq_mul, mul_one]⟩, hker, hψz₀,
    fun hz₀H ↦ one_ne_zero (by rw [← hψz₀, ← AddMonoidHom.mem_ker, hker]; exact hz₀H),
    fun u ↦ ?_⟩
  have hsub_sat : u - ψ u • z₀ ∈ K_sat := hker ▸ (by
    rw [AddMonoidHom.mem_ker, map_sub, map_zsmul, hψz₀, smul_eq_mul, mul_one, sub_self])
  rw [AddSubgroup.mem_comap, Submodule.mem_toAddSubgroup, coe_intVecToRealAddHom,
    intVecToReal_sub, intVecToReal_zsmul] at hsub_sat
  exact hsub_sat

/-- **Ridge balancing sign cancellation**: along a ridge `τ₁` of a balanced rational fan `F₁`
lying inside a hyperplane `H₀ = ker φ`, the weighted positive and negative signed normal components
of incident ridge generators match. -/
theorem ridge_pos_sum_eq_neg_sum {F₁ : WeightedConeComplex n}
    (hF₁ : F₁.IsBalancedRationalFan) {τ₁ σ₁₀ : PointedCone ℝ (Fin n → ℝ)}
    (hσ₁₀ : σ₁₀ ∈ F₁.cones) (hτ₁₀ : τ₁.IsFaceOf σ₁₀) (hcd₁₀ : τ₁.coneDim + 1 = σ₁₀.coneDim)
    {H₀ : Submodule ℝ (Fin n → ℝ)} (hτ₁_le : τ₁.coneSpan ≤ H₀)
    {φ : (Fin n → ℝ) →ₗ[ℝ] ℝ} {ψ : (Fin n → ℤ) →+ ℤ} {α : ℝ} (hα_ne : α ≠ 0)
    (hψ_ker : ψ.ker = H₀.toAddSubgroup.comap intVecToRealAddHom)
    (hφ_int : ∀ u : Fin n → ℤ, φ (intVecToReal u) = α * (ψ u : ℝ))
    (ridgeGen : PointedCone ℝ (Fin n → ℝ) → (Fin n → ℤ))
    (hridgeGen : ∀ σ₁ ∈ F₁.incidentRidgeFacets τ₁, σ₁.IsOutwardRidgeGenerator τ₁ (ridgeGen σ₁)) :
    (∑ σ₁ ∈ (F₁.incidentRidgeFacets τ₁).filter
        (fun σ₁ ↦ 0 < φ (intVecToReal (ridgeGen σ₁))),
      F₁.weight σ₁ * (ψ (ridgeGen σ₁)).natAbs) =
    ∑ σ₁ ∈ (F₁.incidentRidgeFacets τ₁).filter
        (fun σ₁ ↦ φ (intVecToReal (ridgeGen σ₁)) < 0),
      F₁.weight σ₁ * (ψ (ridgeGen σ₁)).natAbs := by
  classical
  have hbal_ker : (∑ σ₁ ∈ F₁.incidentRidgeFacets τ₁, F₁.weight σ₁ • ridgeGen σ₁) ∈ ψ.ker := by
    rw [hψ_ker, AddSubgroup.mem_comap, Submodule.mem_toAddSubgroup, coe_intVecToRealAddHom]
    exact hτ₁_le (hF₁.isBalancedAtRidge ⟨σ₁₀, hσ₁₀, hτ₁₀, hcd₁₀⟩ ridgeGen hridgeGen)
  let a : PointedCone ℝ (Fin n → ℝ) → ℤ := fun σ₁ ↦ (F₁.weight σ₁ : ℤ) * ψ (ridgeGen σ₁)
  let b : PointedCone ℝ (Fin n → ℝ) → ℤ := fun σ₁ ↦ if 0 < α then a σ₁ else -a σ₁
  have hb_sum : ∑ σ₁ ∈ F₁.incidentRidgeFacets τ₁, b σ₁ = 0 := by
    have h1 := AddMonoidHom.mem_ker.mp hbal_ker; rw [map_sum] at h1
    have ha_sum : ∑ σ₁ ∈ F₁.incidentRidgeFacets τ₁, a σ₁ = 0 :=
      (Finset.sum_congr rfl fun σ₁ _ ↦ by
        dsimp only [a]; rw [map_nsmul, nsmul_eq_mul]).symm.trans h1
    by_cases hα : 0 < α <;> simp [b, hα, Finset.sum_neg_distrib, ha_sum]
  have hb_abs : ∀ σ₁, F₁.weight σ₁ * (ψ (ridgeGen σ₁)).natAbs = (b σ₁).natAbs :=
    fun σ₁ ↦ by by_cases hα : 0 < α <;> simp [b, a, hα, Int.natAbs_mul]
  have hb_sgn : ∀ σ₁ ∈ F₁.incidentRidgeFacets τ₁,
      (0 < φ (intVecToReal (ridgeGen σ₁)) ↔ 0 < b σ₁) ∧
      (φ (intVecToReal (ridgeGen σ₁)) < 0 ↔ b σ₁ < 0) := fun σ₁ hσ₁ ↦ by
    have hw : (0 : ℤ) < F₁.weight σ₁ :=
      Nat.cast_pos.mpr (hF₁.weight_pos (mem_incidentRidgeFacets_iff.mp hσ₁).1)
    rw [hφ_int]; dsimp only [b, a]
    split_ifs with hα
    · exact ⟨⟨fun h ↦ mul_pos hw ((Int.cast_pos (R := ℝ)).mp (pos_of_mul_pos_right h hα.le)),
          fun h ↦ mul_pos hα ((Int.cast_pos (R := ℝ)).mpr (pos_of_mul_pos_right h hw.le))⟩,
        ⟨fun h ↦ mul_neg_of_pos_of_neg hw
            ((Int.cast_lt_zero (R := ℝ)).mp (neg_of_mul_neg_right h hα.le)),
          fun h ↦ mul_neg_of_pos_of_neg hα
            ((Int.cast_lt_zero (R := ℝ)).mpr (neg_of_mul_neg_right h hw.le))⟩⟩
    · have hα_neg : α < 0 := lt_of_le_of_ne (not_lt.mp hα) hα_ne
      exact ⟨⟨fun h ↦ neg_pos.mpr (mul_neg_of_pos_of_neg hw
            ((Int.cast_lt_zero (R := ℝ)).mp (neg_of_mul_pos_right h hα_neg.le))),
          fun h ↦ mul_pos_of_neg_of_neg hα_neg
            ((Int.cast_lt_zero (R := ℝ)).mpr (neg_of_mul_neg_right (neg_pos.mp h) hw.le))⟩,
        ⟨fun h ↦ neg_lt_zero.mpr (mul_pos hw
            ((Int.cast_pos (R := ℝ)).mp (pos_of_mul_neg_right h hα_neg.le))),
          fun h ↦ mul_neg_of_neg_of_pos hα_neg
            ((Int.cast_pos (R := ℝ)).mpr (pos_of_mul_pos_right (neg_lt_zero.mp h) hw.le))⟩⟩
  have hcongr : ∀ (P Q : PointedCone ℝ (Fin n → ℝ) → Prop),
      (∀ σ₁ ∈ F₁.incidentRidgeFacets τ₁, P σ₁ ↔ Q σ₁) →
      (F₁.incidentRidgeFacets τ₁).filter P = filterPred (F₁.incidentRidgeFacets τ₁) Q :=
    fun P Q hPQ ↦ by
      ext σ₁; simp only [Finset.mem_filter, mem_filterPred]; exact and_congr_right (hPQ σ₁)
  simp only [hb_abs]
  rw [hcongr _ _ (fun σ₁ h ↦ (hb_sgn σ₁ h).1), hcongr _ _ (fun σ₁ h ↦ (hb_sgn σ₁ h).2),
    sum_natAbs_pos_eq_neg (F₁.incidentRidgeFacets τ₁) b hb_sum]

end LatticeAndRidgeAlgebra

section StablePairSplitting

variable {n : ℕ}

/-- Linear equivalence `(σ₁.coneSpan × σ₂.coneSpan) ≃ₗ[ℝ] (Fin n → ℝ)` given by
`(x₁, x₂) ↦ x₂ - x₁` whenever `σ₁.coneSpan` and `σ₂.coneSpan` are complementary. -/
noncomputable def stableSpanEquiv {σ₁ σ₂ : PointedCone ℝ (Fin n → ℝ)}
    (hsup : σ₁.coneSpan ⊔ σ₂.coneSpan = ⊤) (hinf : σ₁.coneSpan ⊓ σ₂.coneSpan = ⊥) :
    (↥σ₁.coneSpan × ↥σ₂.coneSpan) ≃ₗ[ℝ] (Fin n → ℝ) :=
  LinearEquiv.ofBijective
    (σ₂.coneSpan.subtype.comp (LinearMap.snd ℝ ↥σ₁.coneSpan ↥σ₂.coneSpan) -
      σ₁.coneSpan.subtype.comp (LinearMap.fst ℝ ↥σ₁.coneSpan ↥σ₂.coneSpan))
    ⟨LinearMap.ker_eq_bot.mp (by
      rw [eq_bot_iff]; rintro ⟨x₁, x₂⟩ hx
      have heq : (x₁ : Fin n → ℝ) = (x₂ : Fin n → ℝ) := (sub_eq_zero.mp hx).symm
      have h1 : (x₁ : Fin n → ℝ) ∈ σ₁.coneSpan ⊓ σ₂.coneSpan := ⟨x₁.2, heq ▸ x₂.2⟩
      have h2 : (x₂ : Fin n → ℝ) ∈ σ₁.coneSpan ⊓ σ₂.coneSpan := ⟨heq ▸ x₁.2, x₂.2⟩
      rw [hinf, Submodule.mem_bot] at h1 h2
      exact (Submodule.mem_bot ℝ).mpr (Prod.ext (Subtype.ext h1) (Subtype.ext h2))),
    fun u ↦ by
      rcases Submodule.mem_sup.mp (hsup ▸ trivial : u ∈ σ₁.coneSpan ⊔ σ₂.coneSpan) with
        ⟨y₁, hy₁, y₂, hy₂, rfl⟩
      exact ⟨(⟨-y₁, σ₁.coneSpan.neg_mem hy₁⟩, ⟨y₂, hy₂⟩),
        by change y₂ - (-y₁) = y₁ + y₂; abel⟩⟩

/-- Application formula for `stableSpanEquiv`. -/
@[simp] theorem stableSpanEquiv_apply {σ₁ σ₂ : PointedCone ℝ (Fin n → ℝ)}
    (hsup : σ₁.coneSpan ⊔ σ₂.coneSpan = ⊤) (hinf : σ₁.coneSpan ⊓ σ₂.coneSpan = ⊥)
    (x : ↥σ₁.coneSpan × ↥σ₂.coneSpan) :
    stableSpanEquiv hsup hinf x = (x.2 : Fin n → ℝ) - (x.1 : Fin n → ℝ) := (rfl)

/-- Canonical linear splitting `(σ₁.coneSpan × σ₂.coneSpan) ≃ₗ[ℝ] (Fin n → ℝ)` for a
complementary-dimensional stable cone pair `(σ₁, σ₂)`. -/
noncomputable def stablePairEquiv {σ₁ σ₂ : PointedCone ℝ (Fin n → ℝ)}
    (hst : PaperLib.PointedCone.IsStableConePair σ₁ σ₂) (hdim : σ₁.coneDim + σ₂.coneDim = n) :
    (↥σ₁.coneSpan × ↥σ₂.coneSpan) ≃ₗ[ℝ] (Fin n → ℝ) :=
  stableSpanEquiv hst.coneSpan_sup_eq_top
    (PointedCone.IsStableConePair.coneSpan_inf_eq_bot hst hdim)

/-- Application formula for `stablePairEquiv`. -/
@[simp] theorem stablePairEquiv_apply {σ₁ σ₂ : PointedCone ℝ (Fin n → ℝ)}
    (hst : PaperLib.PointedCone.IsStableConePair σ₁ σ₂) (hdim : σ₁.coneDim + σ₂.coneDim = n)
    (x : ↥σ₁.coneSpan × ↥σ₂.coneSpan) :
    stablePairEquiv hst hdim x = (x.2 : Fin n → ℝ) - (x.1 : Fin n → ℝ) := (rfl)

/-- First component `x₁ ∈ σ₁.coneSpan` of `v` under `(stablePairEquiv hst hdim).symm v`. -/
noncomputable def stableLeft {σ₁ σ₂ : PointedCone ℝ (Fin n → ℝ)}
    (hst : PaperLib.PointedCone.IsStableConePair σ₁ σ₂) (hdim : σ₁.coneDim + σ₂.coneDim = n)
    (v : Fin n → ℝ) :
    Fin n → ℝ := ((stablePairEquiv hst hdim).symm v).1

/-- Second component `x₂ ∈ σ₂.coneSpan` of `v` under `(stablePairEquiv hst hdim).symm v`. -/
noncomputable def stableRight {σ₁ σ₂ : PointedCone ℝ (Fin n → ℝ)}
    (hst : PaperLib.PointedCone.IsStableConePair σ₁ σ₂) (hdim : σ₁.coneDim + σ₂.coneDim = n)
    (v : Fin n → ℝ) :
    Fin n → ℝ := ((stablePairEquiv hst hdim).symm v).2

/-- `stableLeft hst hdim v` belongs to `σ₁.coneSpan`. -/
theorem stableLeft_mem_coneSpan {σ₁ σ₂ : PointedCone ℝ (Fin n → ℝ)}
    (hst : PaperLib.PointedCone.IsStableConePair σ₁ σ₂) (hdim : σ₁.coneDim + σ₂.coneDim = n)
    (v : Fin n → ℝ) :
    stableLeft hst hdim v ∈ σ₁.coneSpan := ((stablePairEquiv hst hdim).symm v).1.2

/-- `stableRight hst hdim v` belongs to `σ₂.coneSpan`. -/
theorem stableRight_mem_coneSpan {σ₁ σ₂ : PointedCone ℝ (Fin n → ℝ)}
    (hst : PaperLib.PointedCone.IsStableConePair σ₁ σ₂) (hdim : σ₁.coneDim + σ₂.coneDim = n)
    (v : Fin n → ℝ) :
    stableRight hst hdim v ∈ σ₂.coneSpan := ((stablePairEquiv hst hdim).symm v).2.2

/-- Difference identity `stableRight hst hdim v - stableLeft hst hdim v = v`. -/
@[simp] theorem stableRight_sub_stableLeft {σ₁ σ₂ : PointedCone ℝ (Fin n → ℝ)}
    (hst : PaperLib.PointedCone.IsStableConePair σ₁ σ₂) (hdim : σ₁.coneDim + σ₂.coneDim = n)
    (v : Fin n → ℝ) :
    stableRight hst hdim v - stableLeft hst hdim v = v :=
  (stablePairEquiv hst hdim).apply_symm_apply v

/-- Any point `p ∈ (v + σ₁) ∩ σ₂` uniquely determines `stableLeft` and `stableRight`. -/
theorem stableLeft_right_eq_of_mem {σ₁ σ₂ : PointedCone ℝ (Fin n → ℝ)}
    (hst : PaperLib.PointedCone.IsStableConePair σ₁ σ₂) (hdim : σ₁.coneDim + σ₂.coneDim = n)
    {v p : Fin n → ℝ}
    (hp₁ : p - v ∈ σ₁) (hp₂ : p ∈ σ₂) :
    stableLeft hst hdim v = p - v ∧ stableRight hst hdim v = p := by
  have he : (stablePairEquiv hst hdim).symm v =
      (⟨p - v, σ₁.subset_coneSpan hp₁⟩, ⟨p, σ₂.subset_coneSpan hp₂⟩) :=
    (stablePairEquiv hst hdim).symm_apply_eq.mpr (by change v = p - (p - v); abel)
  exact ⟨congrArg (fun z : ↥σ₁.coneSpan × ↥σ₂.coneSpan ↦ (z.1 : Fin n → ℝ)) he,
    congrArg (fun z : ↥σ₁.coneSpan × ↥σ₂.coneSpan ↦ (z.2 : Fin n → ℝ)) he⟩

/-- Nonemptiness of `(v + σ₁) ∩ σ₂` for a stable pair is equivalent to
`stableLeft ∈ σ₁ ∧ stableRight ∈ σ₂`. -/
theorem nonempty_shifted_inter_iff_stable {σ₁ σ₂ : PointedCone ℝ (Fin n → ℝ)}
    (hst : PaperLib.PointedCone.IsStableConePair σ₁ σ₂) (hdim : σ₁.coneDim + σ₂.coneDim = n)
    (v : Fin n → ℝ) :
    ((fun x ↦ v + x) '' (σ₁ : Set (Fin n → ℝ)) ∩ (σ₂ : Set (Fin n → ℝ))).Nonempty ↔
      stableLeft hst hdim v ∈ σ₁ ∧ stableRight hst hdim v ∈ σ₂ := by
  refine ⟨fun ⟨p, hp₁, hp₂⟩ ↦ ?_, fun ⟨h₁, h₂⟩ ↦ ⟨stableRight hst hdim v, ?_, h₂⟩⟩
  · rcases hp₁ with ⟨y, hy, rfl⟩
    have hpm := stableLeft_right_eq_of_mem hst hdim (v := v) (p := v + y)
      (by simpa using hy) hp₂
    exact ⟨by simpa [hpm.1] using hy, hpm.2 ▸ hp₂⟩
  · refine ⟨stableLeft hst hdim v, h₁, ?_⟩
    calc v + stableLeft hst hdim v
        = (stableRight hst hdim v - stableLeft hst hdim v) + stableLeft hst hdim v := by
            rw [stableRight_sub_stableLeft hst hdim v]
      _ = stableRight hst hdim v := sub_add_cancel _ _

/-- Continuity of `stableLeft hst hdim`. -/
theorem continuous_stableLeft {σ₁ σ₂ : PointedCone ℝ (Fin n → ℝ)}
    (hst : PaperLib.PointedCone.IsStableConePair σ₁ σ₂) (hdim : σ₁.coneDim + σ₂.coneDim = n) :
    Continuous (stableLeft hst hdim) :=
  (σ₁.coneSpan.subtype.comp ((LinearMap.fst ℝ ↥σ₁.coneSpan ↥σ₂.coneSpan).comp
    (stablePairEquiv hst hdim).symm.toLinearMap)).continuous_of_finiteDimensional

/-- Continuity of `stableRight hst hdim`. -/
theorem continuous_stableRight {σ₁ σ₂ : PointedCone ℝ (Fin n → ℝ)}
    (hst : PaperLib.PointedCone.IsStableConePair σ₁ σ₂) (hdim : σ₁.coneDim + σ₂.coneDim = n) :
    Continuous (stableRight hst hdim) :=
  (σ₂.coneSpan.subtype.comp ((LinearMap.snd ℝ ↥σ₁.coneSpan ↥σ₂.coneSpan).comp
    (stablePairEquiv hst hdim).symm.toLinearMap)).continuous_of_finiteDimensional

/-- Swapping `(σ₁, σ₂)` and negating `v` swaps `stableLeft` and `stableRight`. -/
theorem stableLeft_right_swap_neg {σ₁ σ₂ : PointedCone ℝ (Fin n → ℝ)}
    (hst : PaperLib.PointedCone.IsStableConePair σ₁ σ₂) (hdim : σ₁.coneDim + σ₂.coneDim = n)
    (v : Fin n → ℝ) :
    stableLeft hst.symm (by omega) (-v) = stableRight hst hdim v ∧
      stableRight hst.symm (by omega) (-v) = stableLeft hst hdim v := by
  have he : (stablePairEquiv hst.symm (by omega)).symm (-v) =
      (⟨stableRight hst hdim v, stableRight_mem_coneSpan hst hdim v⟩,
        ⟨stableLeft hst hdim v, stableLeft_mem_coneSpan hst hdim v⟩) :=
    (stablePairEquiv hst.symm (by omega)).symm_apply_eq.mpr
      (by change -v = stableLeft hst hdim v - stableRight hst hdim v
          nth_rw 1 [← stableRight_sub_stableLeft hst hdim v]; abel_nf)
  exact ⟨congrArg (fun z : ↥σ₂.coneSpan × ↥σ₁.coneSpan ↦ (z.1 : Fin n → ℝ)) he,
    congrArg (fun z : ↥σ₂.coneSpan × ↥σ₁.coneSpan ↦ (z.2 : Fin n → ℝ)) he⟩

end StablePairSplitting

end WeightedConeComplex
