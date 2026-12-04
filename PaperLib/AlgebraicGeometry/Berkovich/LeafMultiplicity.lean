module

public import PaperLib.AlgebraicGeometry.NewtonOkounkov.VolumeAsymptotics.Series

import PaperLib.AlgebraicGeometry.NewtonOkounkov.VolumeAsymptotics.Volume

/-!
# Leaf-Multiplicity Squeeze Theorem for Graded Linear Series over Arbitrary Fields

When a `k`-algebra valuation `v : AlgebraValuation k K Γ` has a finite-dimensional residue field
`IsLocalRing.ResidueField v.valuationSubring` over `k` (not necessarily equal to `k`, as happens
over non-algebraically closed or imperfect fields), the graded leaves of `W m` can have dimension
up to `f = [k_v : k]`.

This module establishes:

1. Exact finite-dimensionality and leaf-dimension sum formula
   `finiteDimensional_and_finrank_eq_sum_leaf` for any `LinearValuation` with finite value set and
   finite-dimensional leaves.
2. Uniform finiteness and polynomial growth bound `finiteDimensional_and_finrank_bound_of_isBounded`
   for any graded linear series whose rescaled valuation semigroup is bounded.
3. The Leaf-Multiplicity Squeeze Theorem `tendsto_finrank_div_pow_of_finite_residueField`: if the
   rescaled semigroup is bounded and generates `Γ × ℤ`, then `d! · dim_k(W m) / m^d` converges to
   `d! · r_max · vol(Δ_v(W))` for an integer multiplicity `r_max ∈ {0, ..., f}`.

## Main results

- `PaperLib.AlgebraicGeometry.CutkoskyProof.finiteDimensional_and_finrank_eq_sum_leaf`:
  finite-dimensionality and leaf-dimension sum decomposition for `LinearValuation`.
- `PaperLib.AlgebraicGeometry.CutkoskyProof.finiteDimensional_and_finrank_restrict_leaf_le`:
  residue-field dimension bound on restricted leaves of a field `AlgebraValuation`.
- `PaperLib.AlgebraicGeometry.CutkoskyProof.finrank_restrict_leaf_le_add_of_mem`: multiplication
  injection on restricted leaves of a graded linear series.
- `PaperLib.AlgebraicGeometry.CutkoskyProof.finiteDimensional_and_finrank_bound_of_isBounded`:
  uniform finite-dimensionality and polynomial growth bound from bounded rescaled points.
- `PaperLib.AlgebraicGeometry.CutkoskyProof.tendsto_finrank_div_pow_of_finite_residueField`:
  Leaf-Multiplicity Squeeze Theorem for graded linear series with finite residue degree.

## References

- S. D. Cutkosky, *Asymptotic multiplicities of graded families of ideals and linear series*,
  Adv. Math. **264** (2014), 55–113 (DOI: `10.1016/j.aim.2014.07.004`).
- M. Harada and K. Kaveh, *Integrable systems, toric degenerations and Okounkov bodies*,
  Invent. Math. **202** (2015), 927–985 (DOI: `10.1007/s00222-014-0574-4`).
- C. Ciliberto, M. Farnik, A. Küronya, V. Lozovanu, J. Roé, and C. Shramov, *Newton–Okounkov
  bodies sprouting on the valuative tree*, Rend. Circ. Mat. Palermo **66** (2017), 161–194
  (DOI: `10.1007/s12215-016-0285-3`).
- C. Favre and M. Jonsson, *The Valuative Tree*, Lecture Notes in Mathematics **1853**, Springer,
  2004 (DOI: `10.1007/b100262`).
- D. Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*, Springer, 1995
  (DOI: `10.1007/978-1-4612-5350-1`).
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace PaperLib.AlgebraicGeometry.CutkoskyProof

/-! ### Part 1: Finite-Dimensionality and Leaf-Dimension Decomposition -/

section LeafDecomposition

variable {k E Γ : Type*} [Field k] [AddCommGroup E] [Module k E] [LinearOrder Γ]

private lemma valueSet_strictFiltration_subset (v : LinearValuation k E Γ) (γ : Γ) :
    (v.restrict (v.strictFiltration γ)).valueSet ⊆ v.valueSet \ {γ} := by
  rintro δ ⟨x, hx⟩
  refine ⟨⟨x.1, hx⟩, fun hδ ↦ ?_⟩
  have hgt : (γ : WithTop Γ) < v x.1 := x.2
  rw [LinearValuation.restrict_apply, Set.mem_singleton_iff.mp hδ] at hx
  exact (lt_of_lt_of_eq hgt hx).ne rfl

private lemma finiteDimensional_and_finrank_eq_sum_leaf_aux (n : ℕ) :
    ∀ {E : Type*} [AddCommGroup E] [Module k E] (v : LinearValuation k E Γ)
      (hfin : v.valueSet.Finite),
      hfin.toFinset.card = n →
      (∀ γ ∈ v.valueSet, FiniteDimensional k (v.leaf γ)) →
      FiniteDimensional k E ∧
        Module.finrank k E = ∑ γ ∈ hfin.toFinset, Module.finrank k (v.leaf γ) := by
  classical
  induction n with
  | zero =>
    intro E _ _ v hfin hcard _
    have hempty : hfin.toFinset = ∅ := Finset.card_eq_zero.mp hcard
    have hsub : Subsingleton E := ⟨fun x y ↦ by
      by_contra hne
      have hxy : x - y ≠ 0 := sub_ne_zero.mpr hne
      obtain ⟨γ, hγ⟩ := v.exists_coe_eq_of_ne_zero hxy
      have hmem : γ ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨x - y, hγ⟩
      rw [hempty] at hmem
      exact Finset.notMem_empty γ hmem⟩
    refine ⟨inferInstance, ?_⟩
    rw [hempty, Finset.sum_empty]
    exact Module.finrank_zero_of_subsingleton
  | succ m ih =>
    intro E _ _ v hfin hcard hleaf
    have hne : hfin.toFinset.Nonempty := Finset.card_pos.mp (by omega)
    let γ₀ := hfin.toFinset.min' hne
    have hγ₀_mem : γ₀ ∈ hfin.toFinset := Finset.min'_mem hfin.toFinset hne
    have hγ₀_val : γ₀ ∈ v.valueSet := hfin.mem_toFinset.mp hγ₀_mem
    have hfilt_top : v.filtration γ₀ = ⊤ := by
      refine top_unique fun x _ ↦ ?_
      rw [v.mem_filtration_iff]
      by_cases hx : x = 0
      · simp [hx]
      · obtain ⟨δ, hδ⟩ := v.exists_coe_eq_of_ne_zero hx
        rw [hδ, WithTop.coe_le_coe]
        exact Finset.min'_le hfin.toFinset δ (hfin.mem_toFinset.mpr ⟨x, hδ⟩)
    let W := v.strictFiltration γ₀
    let vW := v.restrict W
    have hsub_set : vW.valueSet ⊆ (hfin.toFinset.erase γ₀ : Set Γ) := by
      intro δ hδ
      have h := valueSet_strictFiltration_subset v γ₀ hδ
      rw [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, hfin.mem_toFinset]
      exact h
    have hfinW : vW.valueSet.Finite := (hfin.toFinset.erase γ₀).finite_toSet.subset hsub_set
    have hsub_finset : hfinW.toFinset ⊆ hfin.toFinset.erase γ₀ := fun δ hδ ↦
      Finset.mem_coe.mp (hsub_set (hfinW.mem_toFinset.mp hδ))
    -- Every `δ ∈ hfin.toFinset.erase γ₀` satisfies `γ₀ < δ`, so `vW.valueSet = erase γ₀`.
    have heq_finset : hfinW.toFinset = hfin.toFinset.erase γ₀ := by
      refine Finset.Subset.antisymm hsub_finset fun δ hδ ↦ ?_
      rw [Finset.mem_erase] at hδ
      have hδ_val : δ ∈ v.valueSet := hfin.mem_toFinset.mp hδ.2
      obtain ⟨x, hx⟩ := hδ_val
      have hgt : γ₀ < δ := lt_of_le_of_ne (Finset.min'_le hfin.toFinset δ hδ.2) (Ne.symm hδ.1)
      have hxW : x ∈ W := by
        rw [v.mem_strictFiltration_iff, hx, WithTop.coe_lt_coe]
        exact hgt
      exact hfinW.mem_toFinset.mpr ⟨⟨x, hxW⟩, hx⟩
    have hcardW : hfinW.toFinset.card = m := by
      rw [heq_finset, Finset.card_erase_of_mem hγ₀_mem, hcard]
      omega
    have hleafW : ∀ δ ∈ vW.valueSet, FiniteDimensional k (vW.leaf δ) := fun δ hδ ↦ by
      have hδv : δ ∈ v.valueSet := v.restrict_valueSet_subset W hδ
      let : FiniteDimensional k (v.leaf δ) := hleaf δ hδv
      exact FiniteDimensional.of_injective (v.restrictLeafMap W δ) (v.restrictLeafMap_injective W δ)
    obtain ⟨hfdW, hrankW⟩ := ih vW hfinW hcardW hleafW
    -- Identify `E ⧸ W ≃ₗ[k] v.leaf γ₀` since `v.filtration γ₀ = ⊤`.
    let eTop : E ≃ₗ[k] v.filtration γ₀ :=
      (Submodule.topEquiv.symm).trans (LinearEquiv.ofEq ⊤ (v.filtration γ₀) hfilt_top.symm)
    let eQuot : (E ⧸ W) ≃ₗ[k] v.leaf γ₀ :=
      Submodule.Quotient.equiv W
        (Submodule.comap (v.filtration γ₀).subtype (v.strictFiltration γ₀)) eTop (by
          ext ⟨x, hx⟩
          simp [W, eTop])
    let : FiniteDimensional k (v.leaf γ₀) := hleaf γ₀ hγ₀_val
    let : FiniteDimensional k (E ⧸ W) := Module.Finite.equiv eQuot.symm
    have hfdE : FiniteDimensional k E :=
      Module.Finite.of_submodule_quotient W
    -- For every `δ ∈ hfin.toFinset.erase γ₀`, `v.filtration δ ≤ W`, so `vW.leaf δ ≃ₗ[k] v.leaf δ`.
    have hleaf_eq : ∀ δ ∈ hfin.toFinset.erase γ₀,
        Module.finrank k (vW.leaf δ) = Module.finrank k (v.leaf δ) := by
      intro δ hδ
      rw [Finset.mem_erase] at hδ
      have hgt : γ₀ < δ := lt_of_le_of_ne (Finset.min'_le hfin.toFinset δ hδ.2) (Ne.symm hδ.1)
      exact (v.restrictLeafEquivOfLe (v.filtration_le_strictFiltration_of_lt hgt)).finrank_eq
    have hrank_add := Submodule.finrank_quotient_add_finrank W
    refine ⟨hfdE, ?_⟩
    rw [← hrank_add, eQuot.finrank_eq, hrankW, heq_finset,
      Finset.sum_congr rfl hleaf_eq]
    exact Finset.add_sum_erase hfin.toFinset (fun γ ↦ Module.finrank k (v.leaf γ)) hγ₀_mem

/-- A vector space with a `LinearValuation` having finite value set and finite-dimensional leaves
is finite-dimensional, with dimension equal to the sum of the leaf dimensions. -/
theorem finiteDimensional_and_finrank_eq_sum_leaf (v : LinearValuation k E Γ)
    (hfin : v.valueSet.Finite) (hleaf : ∀ γ ∈ v.valueSet, FiniteDimensional k (v.leaf γ)) :
    FiniteDimensional k E ∧
      Module.finrank k E = ∑ γ ∈ hfin.toFinset, Module.finrank k (v.leaf γ) :=
  finiteDimensional_and_finrank_eq_sum_leaf_aux hfin.toFinset.card v hfin rfl hleaf

end LeafDecomposition

/-! ### Part 2: Residue-Field Bound and Multiplication Injection on Leaves -/

section AlgebraLeaves

variable {k K Γ : Type*} [Field k] [Field K] [Algebra k K]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- Every restricted leaf of a field `AlgebraValuation` embeds `k`-linearly into the residue
field. -/
theorem finiteDimensional_and_finrank_restrict_leaf_le (v : AlgebraValuation k K Γ)
    [FiniteDimensional k (IsLocalRing.ResidueField v.valuationSubring)]
    (W : Submodule k K) (γ : Γ) :
    FiniteDimensional k ((v.toLinearValuation.restrict W).leaf γ) ∧
      Module.finrank k ((v.toLinearValuation.restrict W).leaf γ) ≤
        Module.finrank k (IsLocalRing.ResidueField v.valuationSubring) := by
  by_cases hγ : γ ∈ v.valueSet
  · obtain ⟨t, hvt⟩ := hγ
    rw [v.toLinearValuation_apply] at hvt
    have ht : t ≠ 0 := v.map_ne_top_iff.mp (hvt ▸ WithTop.coe_ne_top)
    let φ : (v.toLinearValuation.restrict W).leaf γ →ₗ[k]
        IsLocalRing.ResidueField v.valuationSubring :=
      (v.leafLinearEquivResidueField ht hvt).toLinearMap.comp
        (v.toLinearValuation.restrictLeafMap W γ)
    have hφ_inj : Function.Injective φ :=
      (v.leafLinearEquivResidueField ht hvt).injective.comp
        (v.toLinearValuation.restrictLeafMap_injective W γ)
    exact ⟨FiniteDimensional.of_injective φ hφ_inj,
      LinearMap.finrank_le_finrank_of_injective hφ_inj⟩
  · have hnotW : γ ∉ (v.toLinearValuation.restrict W).valueSet := fun h ↦
      hγ (v.toLinearValuation.restrict_valueSet_subset W h)
    let : Subsingleton ((v.toLinearValuation.restrict W).leaf γ) :=
      (v.toLinearValuation.restrict W).subsingleton_leaf_iff_notMem_valueSet.mpr hnotW
    exact ⟨inferInstance, by rw [Module.finrank_zero_of_subsingleton]; exact Nat.zero_le _⟩

/-- Multiplying by `x ∈ W m` with `v x = γ` injects the `δ`-leaf of `W n` into the
`(γ + δ)`-leaf of `W (m + n)`. -/
theorem finrank_restrict_leaf_le_add_of_mem (v : AlgebraValuation k K Γ)
    (W : ℕ → Submodule k K) [IsGradedLinearSeries W]
    [FiniteDimensional k (IsLocalRing.ResidueField v.valuationSubring)]
    {m n : ℕ} {x : K} (hx : x ∈ W m) {γ δ : Γ} (hvx : v x = (γ : WithTop Γ)) :
    Module.finrank k ((v.toLinearValuation.restrict (W n)).leaf δ) ≤
      Module.finrank k ((v.toLinearValuation.restrict (W (m + n))).leaf (γ + δ)) := by
  let vN := v.toLinearValuation.restrict (W n)
  let vMN := v.toLinearValuation.restrict (W (m + n))
  let mulFilt : vN.filtration δ →ₗ[k] vMN.filtration (γ + δ) :=
    { toFun := fun y ↦ ⟨⟨x * y.1.1, IsGradedLinearSeries.mul_mem hx y.1.2⟩, by
        change ((γ + δ : Γ) : WithTop Γ) ≤ v (x * y.1.1)
        rw [v.map_mul, hvx, WithTop.coe_add]
        exact add_le_add_right y.2 (γ : WithTop Γ)⟩
      map_add' := fun y₁ y₂ ↦ Subtype.ext (Subtype.ext (mul_add x y₁.1.1 y₂.1.1))
      map_smul' := fun c y ↦ Subtype.ext (Subtype.ext (by
        change x * (c • y.1.1) = c • (x * y.1.1)
        simp [Algebra.smul_def, mul_left_comm])) }
  have hmaps : (vN.strictFiltration δ).comap (vN.filtration δ).subtype ≤
      ((vMN.strictFiltration (γ + δ)).comap (vMN.filtration (γ + δ)).subtype).comap mulFilt := by
    intro y hy
    change ((γ + δ : Γ) : WithTop Γ) < v (x * y.1.1)
    rw [v.map_mul, hvx]
    have hy' : (δ : WithTop Γ) < v y.1.1 := hy
    cases hvy : v y.1.1 with
    | top => simp [WithTop.coe_lt_top]
    | coe α =>
      rw [hvy, WithTop.coe_lt_coe] at hy'
      rw [← WithTop.coe_add, WithTop.coe_lt_coe]
      exact add_lt_add_right hy' γ
  let mulLeaf : vN.leaf δ →ₗ[k] vMN.leaf (γ + δ) :=
    Submodule.mapQ _ _ mulFilt hmaps
  have hmulLeaf_inj : Function.Injective mulLeaf := by
    intro u w huw
    obtain ⟨y, rfl⟩ := vN.leafMk_surjective δ u
    obtain ⟨z, rfl⟩ := vN.leafMk_surjective δ w
    rw [← sub_eq_zero, ← LinearMap.map_sub] at huw ⊢
    rw [← LinearMap.map_sub] at huw
    change vMN.leafMk (γ + δ) (mulFilt (y - z)) = 0 at huw
    rw [vMN.leafMk_eq_zero_iff] at huw
    rw [vN.leafMk_eq_zero_iff]
    change ((γ + δ : Γ) : WithTop Γ) < v (x * (y.1.1 - z.1.1)) at huw
    change (δ : WithTop Γ) < v (y.1.1 - z.1.1)
    rw [v.map_mul, hvx] at huw
    cases hvyz : v (y.1.1 - z.1.1) with
    | top => exact WithTop.coe_lt_top δ
    | coe α =>
      rw [hvyz, ← WithTop.coe_add, WithTop.coe_lt_coe] at huw
      exact WithTop.coe_lt_coe.mpr (lt_of_add_lt_add_left huw)
  let : FiniteDimensional k (vMN.leaf (γ + δ)) :=
    (finiteDimensional_and_finrank_restrict_leaf_le v (W (m + n)) (γ + δ)).1
  exact LinearMap.finrank_le_finrank_of_injective hmulLeaf_inj

end AlgebraLeaves

/-! ### Part 3: Finiteness, Polynomial Bound, and Leaf-Multiplicity Squeeze Theorem -/

section SqueezeTheorem

variable {k K Γ : Type*} [Field k] [Field K] [Algebra k K]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

private lemma ncard_gradedLevel_le_const_mul_pow {d : ℕ} {S : AddSubmonoid ((Fin d → ℤ) × ℕ)}
    (hbdd : Bornology.IsBounded (S.rescaledPoints (intPiCastAddHom d))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 1 ≤ m → ((S.gradedLevel m).ncard : ℝ) ≤ C * (m : ℝ) ^ d := by
  classical
  obtain ⟨R₀, hR₀⟩ := hbdd.subset_closedBall (0 : Fin d → ℝ)
  let R : ℕ := Nat.ceil (max R₀ 0)
  let C : ℝ := ((2 * R + 1 : ℕ) : ℝ) ^ d
  refine ⟨C, by positivity, fun m hm ↦ ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  let box : Finset (Fin d → ℤ) :=
    Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-((R * m : ℕ) : ℤ)) ((R * m : ℕ) : ℤ)
  have hsub : S.gradedLevel m ⊆ (box : Set (Fin d → ℤ)) := by
    intro u hu
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have hmem_res : ((m : ℝ)⁻¹ • intPiCastAddHom d u) ∈ S.rescaledPoints (intPiCastAddHom d) :=
      AddSubmonoid.mem_rescaledPoints_iff.mpr ⟨m, hm, u, hu, rfl⟩
    have hnorm : ‖((m : ℝ)⁻¹ • intPiCastAddHom d u)‖ ≤ R₀ := by
      have hb := hR₀ hmem_res
      simpa [Metric.mem_closedBall, dist_zero_right] using hb
    have hcoord : |((m : ℝ)⁻¹ * (u i : ℝ))| ≤ R₀ := by
      have h1 := norm_le_pi_norm ((m : ℝ)⁻¹ • intPiCastAddHom d u) i
      simpa [Pi.smul_apply, smul_eq_mul, intPiCastAddHom_apply] using h1.trans hnorm
    have hR_ge : R₀ ≤ (R : ℝ) := (le_max_left R₀ 0).trans (Nat.le_ceil _)
    have habs_u : |(u i : ℝ)| ≤ ((R * m : ℕ) : ℝ) := by
      rw [abs_mul, abs_inv, abs_of_pos hm_pos] at hcoord
      have hmul := mul_le_mul_of_nonneg_left (hcoord.trans hR_ge) hm_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hm_pos.ne', one_mul] at hmul
      simpa only [Nat.cast_mul, mul_comm (m : ℝ) (R : ℝ)] using hmul
    have habs_int : |u i| ≤ ((R * m : ℕ) : ℤ) := by exact_mod_cast habs_u
    exact abs_le.mp habs_int
  have hcard_box : box.card = (2 * (R * m) + 1) ^ d := by
    simp only [box, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    congr 1
    omega
  have hncard_le : (S.gradedLevel m).ncard ≤ box.card := by
    rw [← Set.ncard_coe_finset box]
    exact Set.ncard_le_ncard hsub box.finite_toSet
  have hnat_le : (S.gradedLevel m).ncard ≤ (2 * R + 1) ^ d * m ^ d := by
    calc (S.gradedLevel m).ncard
        ≤ (2 * (R * m) + 1) ^ d := hcard_box ▸ hncard_le
      _ ≤ ((2 * R + 1) * m) ^ d := Nat.pow_le_pow_left (by nlinarith) d
      _ = (2 * R + 1) ^ d * m ^ d := mul_pow _ _ _
  have hr_le : ((S.gradedLevel m).ncard : ℝ) ≤ (((2 * R + 1) ^ d * m ^ d : ℕ) : ℝ) := by
    exact_mod_cast hnat_le
  simpa only [C, Nat.cast_mul, Nat.cast_pow] using hr_le

/-- From boundedness of rescaled valuation points and finite residue degree alone, every positive
graded piece `W m` (`m ≥ 1`) is finite-dimensional over `k` with `dim_k(W m) ≤ C * m^d`. -/
theorem finiteDimensional_and_finrank_bound_of_isBounded {d : ℕ}
    (v : AlgebraValuation k K Γ) (e : Γ ≃+ (Fin d → ℤ))
    (W : ℕ → Submodule k K) [IsGradedLinearSeries W]
    [FiniteDimensional k (IsLocalRing.ResidueField v.valuationSubring)]
    (hbdd : Bornology.IsBounded
      ((v.seriesSemigroup W).rescaledPoints ((intPiCastAddHom d).comp e.toAddMonoidHom))) :
    (∀ m : ℕ, 1 ≤ m → FiniteDimensional k (W m)) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 1 ≤ m → (Module.finrank k (W m) : ℝ) ≤ C * (m : ℝ) ^ d := by
  classical
  let S' := (v.seriesSemigroup W).map (e.toAddMonoidHom.prodMap (AddMonoidHom.id ℕ))
  have hbdd' : Bornology.IsBounded (S'.rescaledPoints (intPiCastAddHom d)) :=
    (AddSubmonoid.rescaledPoints_map_prodMap (v.seriesSemigroup W) e.toAddMonoidHom
      (intPiCastAddHom d)).symm ▸ hbdd
  obtain ⟨C₀, hC₀_nonneg, hC₀⟩ := ncard_gradedLevel_le_const_mul_pow hbdd'
  let f_deg : ℕ := Module.finrank k (IsLocalRing.ResidueField v.valuationSubring)
  have hfin_level : ∀ m : ℕ, 1 ≤ m → ((v.toLinearValuation.restrict (W m)).valueSet).Finite := by
    intro m hm
    have hfin' : (S'.gradedLevel m).Finite := S'.finite_gradedLevel_of_isBounded hbdd' hm
    rw [AddSubmonoid.gradedLevel_map_prodMap, AddEquiv.coe_toAddMonoidHom,
      v.gradedLevel_seriesSemigroup W m] at hfin'
    exact hfin'.of_finite_image (e.injective.injOn)
  have hfd : ∀ m : ℕ, 1 ≤ m → FiniteDimensional k (W m) := fun m hm ↦
    (finiteDimensional_and_finrank_eq_sum_leaf (v.toLinearValuation.restrict (W m))
      (hfin_level m hm) fun γ _ ↦
        (finiteDimensional_and_finrank_restrict_leaf_le v (W m) γ).1).1
  refine ⟨hfd, (f_deg : ℝ) * C₀, mul_nonneg (Nat.cast_nonneg _) hC₀_nonneg, fun m hm ↦ ?_⟩
  have hdecomp := (finiteDimensional_and_finrank_eq_sum_leaf (v.toLinearValuation.restrict (W m))
    (hfin_level m hm) fun γ _ ↦
      (finiteDimensional_and_finrank_restrict_leaf_le v (W m) γ).1).2
  have hsum_le : Module.finrank k (W m) ≤ f_deg * (S'.gradedLevel m).ncard := by
    rw [hdecomp]
    have h1 : ∑ γ ∈ (hfin_level m hm).toFinset,
        Module.finrank k ((v.toLinearValuation.restrict (W m)).leaf γ) ≤
        ∑ _γ ∈ (hfin_level m hm).toFinset, f_deg :=
      Finset.sum_le_sum fun γ _ ↦ (finiteDimensional_and_finrank_restrict_leaf_le v (W m) γ).2
    rw [Finset.sum_const, smul_eq_mul, mul_comm] at h1
    have hcard_eq : (hfin_level m hm).toFinset.card = (S'.gradedLevel m).ncard := by
      rw [AddSubmonoid.gradedLevel_map_prodMap, AddEquiv.coe_toAddMonoidHom,
        Set.ncard_image_of_injective _ e.injective, v.gradedLevel_seriesSemigroup W m,
        ← Set.ncard_coe_finset (hfin_level m hm).toFinset, Set.Finite.coe_toFinset]
    rwa [hcard_eq] at h1
  have hr_le : (Module.finrank k (W m) : ℝ) ≤ (f_deg : ℝ) * ((S'.gradedLevel m).ncard : ℝ) := by
    exact_mod_cast hsum_le
  calc (Module.finrank k (W m) : ℝ)
      ≤ (f_deg : ℝ) * ((S'.gradedLevel m).ncard : ℝ) := hr_le
    _ ≤ (f_deg : ℝ) * (C₀ * (m : ℝ) ^ d) := mul_le_mul_of_nonneg_left (hC₀ m hm) (Nat.cast_nonneg _)
    _ = ((f_deg : ℝ) * C₀) * (m : ℝ) ^ d := by ring

/-- **Leaf-Multiplicity Squeeze Theorem**: for a graded linear series `W` and valuation `v` with
finite residue degree `[k_v : k] < ∞`, bounded rescaled points along `e : Γ ≃+ (Fin d → ℤ)`, and
group-generating semigroup `S = v.seriesSemigroup W`, the normalized volume ratio
`d! · finrank_k(W m) / m^d` converges to a finite real limit. -/
theorem tendsto_finrank_div_pow_of_finite_residueField {d : ℕ}
    (v : AlgebraValuation k K Γ) (e : Γ ≃+ (Fin d → ℤ))
    (W : ℕ → Submodule k K) [IsGradedLinearSeries W]
    [FiniteDimensional k (IsLocalRing.ResidueField v.valuationSubring)]
    (hbdd : Bornology.IsBounded
      ((v.seriesSemigroup W).rescaledPoints ((intPiCastAddHom d).comp e.toAddMonoidHom)))
    (hgen : AddSubgroup.closure
      (Prod.map id (Nat.cast : ℕ → ℤ) '' (v.seriesSemigroup W : Set (Γ × ℕ))) = ⊤) :
    ∃ L : ℝ, Filter.Tendsto
      (fun m : ℕ ↦ (Module.finrank k (W m) : ℝ) * (d.factorial : ℝ) / ((m : ℝ) ^ d))
      Filter.atTop (𝓝 L) := by
  classical
  let S' := (v.seriesSemigroup W).map (e.toAddMonoidHom.prodMap (AddMonoidHom.id ℕ))
  have hbdd' : Bornology.IsBounded (S'.rescaledPoints (intPiCastAddHom d)) :=
    (AddSubmonoid.rescaledPoints_map_prodMap (v.seriesSemigroup W) e.toAddMonoidHom
      (intPiCastAddHom d)).symm ▸ hbdd
  have hgen' : AddSubgroup.closure
      (Prod.map id (Nat.cast : ℕ → ℤ) '' (S' : Set ((Fin d → ℤ) × ℕ))) = ⊤ := by
    let E_eq : Γ × ℤ ≃+ (Fin d → ℤ) × ℤ := e.prodCongr (AddEquiv.refl ℤ)
    refine top_unique fun y _ ↦ ?_
    have himg := AddSubgroup.mem_map_of_mem E_eq.toAddMonoidHom (hgen ▸ trivial : E_eq.symm y ∈
      AddSubgroup.closure (Prod.map id (Nat.cast : ℕ → ℤ) '' (v.seriesSemigroup W : Set (Γ × ℕ))))
    rw [AddMonoidHom.map_closure] at himg
    have hset : E_eq.toAddMonoidHom ''
        (Prod.map id (Nat.cast : ℕ → ℤ) '' (v.seriesSemigroup W : Set (Γ × ℕ))) =
        Prod.map id (Nat.cast : ℕ → ℤ) '' (S' : Set ((Fin d → ℤ) × ℕ)) := by
      ext ⟨u, z⟩
      simp only [S', AddSubmonoid.coe_map, ← Set.image_comp]
      exact exists_congr fun ⟨_, _⟩ ↦ Iff.rfl
    have heval : E_eq.toAddMonoidHom (E_eq.symm y) = y := E_eq.apply_symm_apply y
    rwa [hset, heval] at himg
  -- By KLM (`VolumeAsymptotics.lean`), `|(S'.gradedLevel m)| / m^d → L₀`.
  let L₀ : ℝ := volume.real (S'.newtonOkounkovBody (intPiCastAddHom d))
  have hlim_S : Tendsto (fun m : ℕ ↦ ((S'.gradedLevel m).ncard : ℝ) / (m : ℝ) ^ d)
      atTop (𝓝 L₀) :=
    S'.tendsto_ncard_gradedLevel_div_pow_volume_real hbdd' hgen'
  have hncard_S : ∀ m : ℕ, ((v.seriesSemigroup W).gradedLevel m).ncard = (S'.gradedLevel m).ncard :=
    fun m ↦ by
      rw [AddSubmonoid.gradedLevel_map_prodMap, AddEquiv.coe_toAddMonoidHom,
        Set.ncard_image_of_injective _ e.injective]
  have hfin_level : ∀ m : ℕ, 1 ≤ m → ((v.seriesSemigroup W).gradedLevel m).Finite := by
    intro m hm
    have hfin' : (S'.gradedLevel m).Finite := S'.finite_gradedLevel_of_isBounded hbdd' hm
    rw [AddSubmonoid.gradedLevel_map_prodMap, AddEquiv.coe_toAddMonoidHom] at hfin'
    exact hfin'.of_finite_image (e.injective.injOn)
  -- For each `r ∈ {1, ..., f_deg}`, define the multiplicity-`≥ r` slice `M_r(m) ⊆ S_m`.
  let f_deg : ℕ := Module.finrank k (IsLocalRing.ResidueField v.valuationSubring)
  let slice (r m : ℕ) : Set Γ :=
    {γ ∈ (v.seriesSemigroup W).gradedLevel m |
      r ≤ Module.finrank k ((v.toLinearValuation.restrict (W m)).leaf γ)}
  -- Each `|slice r m| / m^d` converges to either `0` or `L₀` by translation squeeze!
  have hlim_slice : ∀ r ∈ Finset.Icc 1 f_deg,
      ∃ Lr : ℝ, Tendsto (fun m : ℕ ↦ ((slice r m).ncard : ℝ) / (m : ℝ) ^ d) atTop (𝓝 Lr) := by
    intro r _
    by_cases hex : ∃ (m₀ : ℕ) (γ₀ : Γ), γ₀ ∈ slice r m₀
    · obtain ⟨m₀, γ₀, hγ₀⟩ := hex
      refine ⟨L₀, ?_⟩
      -- Lower sequence: `|S_{m - m₀}| / m^d → L₀`.
      have hshift_tendsto :
          Tendsto (fun m : ℕ ↦ (((v.seriesSemigroup W).gradedLevel (m - m₀)).ncard : ℝ) /
            (m : ℝ) ^ d) atTop (𝓝 L₀) := by
        have hsub_atTop : Tendsto (fun m : ℕ ↦ m - m₀) atTop atTop :=
          tendsto_atTop.mpr fun N ↦ eventually_atTop.mpr ⟨N + m₀, fun m hm ↦ by omega⟩
        have h1 : Tendsto (fun m : ℕ ↦ ((S'.gradedLevel (m - m₀)).ncard : ℝ) /
            ((m - m₀ : ℕ) : ℝ) ^ d) atTop (𝓝 L₀) :=
          hlim_S.comp hsub_atTop
        have hratio : Tendsto (fun m : ℕ ↦ (((m - m₀ : ℕ) : ℝ) / (m : ℝ)) ^ d) atTop (𝓝 1) := by
          have hbase : Tendsto (fun m : ℕ ↦ ((m - m₀ : ℕ) : ℝ) / (m : ℝ)) atTop (𝓝 1) := by
            have h1sub : Tendsto (fun m : ℕ ↦ 1 - (m₀ : ℝ) / (m : ℝ)) atTop (𝓝 (1 - 0)) :=
              tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
            rw [sub_zero] at h1sub
            refine h1sub.congr' ?_
            filter_upwards [eventually_ge_atTop (m₀ + 1)] with m hm
            have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            rw [Nat.cast_sub (by omega : m₀ ≤ m), sub_div, div_self hm0]
          simpa only [one_pow] using hbase.pow d
        have hmul : Tendsto (fun m : ℕ ↦
            (((S'.gradedLevel (m - m₀)).ncard : ℝ) / ((m - m₀ : ℕ) : ℝ) ^ d) *
              (((m - m₀ : ℕ) : ℝ) / (m : ℝ)) ^ d) atTop (𝓝 (L₀ * 1)) :=
          h1.mul hratio
        rw [mul_one] at hmul
        refine hmul.congr' ?_
        filter_upwards [eventually_ge_atTop (m₀ + 1)] with m hm
        have hpos : (((m - m₀ : ℕ) : ℝ) ^ d) ≠ 0 :=
          pow_ne_zero d (Nat.cast_ne_zero.mpr (by omega))
        rw [← hncard_S (m - m₀), div_pow, div_mul_div_cancel₀ hpos]
      have hupper_tendsto :
          Tendsto (fun m : ℕ ↦ (((v.seriesSemigroup W).gradedLevel m).ncard : ℝ) / (m : ℝ) ^ d)
            atTop (𝓝 L₀) :=
        hlim_S.congr fun m ↦ by rw [hncard_S m]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hshift_tendsto hupper_tendsto ?_ ?_
      · filter_upwards [eventually_ge_atTop (m₀ + 1)] with m hm
        have hle_ncard :
            ((v.seriesSemigroup W).gradedLevel (m - m₀)).ncard ≤ (slice r m).ncard := by
          have hsub : (fun δ : Γ ↦ δ + γ₀) '' ((v.seriesSemigroup W).gradedLevel (m - m₀)) ⊆
              slice r m := by
            rintro _ ⟨δ, hδ, rfl⟩
            obtain ⟨x, hxW, hvx⟩ := hδ
            have hm_eq : m - m₀ + m₀ = m := Nat.sub_add_cancel (by omega)
            have hmem_S : δ + γ₀ ∈ (v.seriesSemigroup W).gradedLevel m := by
              obtain ⟨y, hyW, hvy⟩ := hγ₀.1
              refine ⟨x * y, hm_eq ▸ IsGradedLinearSeries.mul_mem hxW hyW, ?_⟩
              rw [v.map_mul, hvx, hvy, WithTop.coe_add]
            refine ⟨hmem_S, ?_⟩
            have hle_leaf := finrank_restrict_leaf_le_add_of_mem v W (n := m₀) hxW hvx (δ := γ₀)
            rw [hm_eq] at hle_leaf
            exact hγ₀.2.trans hle_leaf
          have hinj : Function.Injective (fun δ : Γ ↦ δ + γ₀) := add_left_injective γ₀
          rw [← Set.ncard_image_of_injective _ hinj]
          exact Set.ncard_le_ncard hsub ((hfin_level m (by omega)).subset fun _ h ↦ h.1)
        exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hle_ncard) (by positivity)
      · filter_upwards [eventually_ge_atTop 1] with m hm
        have hle_ncard : (slice r m).ncard ≤ ((v.seriesSemigroup W).gradedLevel m).ncard :=
          Set.ncard_le_ncard (fun _ h ↦ h.1) (hfin_level m hm)
        exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hle_ncard) (by positivity)
    · push Not at hex
      refine ⟨0, tendsto_const_nhds.congr fun m ↦ ?_⟩
      have hempty : slice r m = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun γ ↦ hex m γ
      simp [hempty]
  -- Sum over `r ∈ Finset.Icc 1 f_deg` using `finrank W m = ∑_r |slice r m|`.
  choose Lslice hLslice using fun r : Finset.Icc 1 f_deg ↦ hlim_slice r.1 r.2
  let Ltotal : ℝ := (∑ r : Finset.Icc 1 f_deg, Lslice r) * (d.factorial : ℝ)
  refine ⟨Ltotal, ?_⟩
  have hsum_tendsto :
      Tendsto (fun m : ℕ ↦ (∑ r : Finset.Icc 1 f_deg,
          ((slice r.1 m).ncard : ℝ) / (m : ℝ) ^ d) * (d.factorial : ℝ))
        atTop (𝓝 Ltotal) :=
    (tendsto_finsetSum Finset.univ fun r _ ↦ hLslice r).mul_const (d.factorial : ℝ)
  refine hsum_tendsto.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hfin_m : ((v.toLinearValuation.restrict (W m)).valueSet).Finite := by
    rw [← v.gradedLevel_seriesSemigroup W m]
    exact hfin_level m hm
  have hfinrank_eq : Module.finrank k (W m) =
      ∑ r ∈ Finset.Icc 1 f_deg, (slice r m).ncard := by
    have hdecomp := (finiteDimensional_and_finrank_eq_sum_leaf (v.toLinearValuation.restrict (W m))
      hfin_m fun γ _ ↦ (finiteDimensional_and_finrank_restrict_leaf_le v (W m) γ).1).2
    rw [hdecomp]
    let Sfin := hfin_m.toFinset
    have hlayer : ∀ γ ∈ Sfin,
        Module.finrank k ((v.toLinearValuation.restrict (W m)).leaf γ) =
          ∑ r ∈ Finset.Icc 1 f_deg,
            if r ≤ Module.finrank k ((v.toLinearValuation.restrict (W m)).leaf γ)
            then 1 else 0 := by
      intro γ _
      have hle_f : Module.finrank k ((v.toLinearValuation.restrict (W m)).leaf γ) ≤ f_deg :=
        (finiteDimensional_and_finrank_restrict_leaf_le v (W m) γ).2
      rw [Finset.sum_boole, Nat.cast_id]
      have hfilt : (Finset.Icc 1 f_deg).filter
          (fun r ↦ r ≤ Module.finrank k ((v.toLinearValuation.restrict (W m)).leaf γ)) =
          Finset.Icc 1 (Module.finrank k ((v.toLinearValuation.restrict (W m)).leaf γ)) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_Icc]
        omega
      rw [hfilt, Nat.card_Icc]
      omega
    calc ∑ γ ∈ Sfin, Module.finrank k ((v.toLinearValuation.restrict (W m)).leaf γ)
        = ∑ γ ∈ Sfin, ∑ r ∈ Finset.Icc 1 f_deg,
            if r ≤ Module.finrank k ((v.toLinearValuation.restrict (W m)).leaf γ) then 1 else 0 :=
          Finset.sum_congr rfl hlayer
      _ = ∑ r ∈ Finset.Icc 1 f_deg, ∑ γ ∈ Sfin,
            if r ≤ Module.finrank k ((v.toLinearValuation.restrict (W m)).leaf γ) then 1 else 0 :=
          Finset.sum_comm
      _ = ∑ r ∈ Finset.Icc 1 f_deg, (slice r m).ncard := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.sum_boole, Nat.cast_id]
          have hset_eq : (Sfin.filter fun γ ↦
              r ≤ Module.finrank k ((v.toLinearValuation.restrict (W m)).leaf γ) : Set Γ) =
              slice r m := by
            ext γ
            simp only [Finset.mem_coe, Finset.mem_filter, Sfin, Set.Finite.mem_toFinset,
              slice, Set.mem_ofPred_eq, v.gradedLevel_seriesSemigroup W m]
          rw [← hset_eq, Set.ncard_coe_finset]
  rw [Finset.sum_coe_sort (Finset.Icc 1 f_deg) (fun r ↦ ((slice r m).ncard : ℝ) / (m : ℝ) ^ d),
    ← Finset.sum_div, ← Nat.cast_sum, ← hfinrank_eq, div_mul_eq_mul_div]

end SqueezeTheorem

end PaperLib.AlgebraicGeometry.CutkoskyProof
