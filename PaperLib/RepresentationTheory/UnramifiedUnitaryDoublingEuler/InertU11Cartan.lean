module

public import PaperLib.RepresentationTheory.UnramifiedUnitaryDoublingEuler.SphericalMatrixCoeff

import PaperLib.RepresentationTheory.UnramifiedUnitaryDoublingEuler.InertU11Macdonald
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.DoubleCoset.Basic

/-!
# Cartan Decomposition of Inert $U(1, 1)(E/F)$

This module establishes the exact $K_2$-double-coset Cartan decomposition
$$U(J_2)(E) = \bigsqcup_{k \in \mathbb{N}} K_2 \, \mathrm{diag}(\pi_F^k, \pi_F^{-k}) \, K_2$$
for the quasi-split unitary group $U(1, 1)(E/F)$ over an unramified quadratic extension $E/F$ of
non-Archimedean local fields (valid in all residue characteristics, including $2$), proved
unconditionally from standard Lean axioms:

1. **Pairwise disjointness** (`UnitaryDoubling.inertU11_cartan_disjoint`): $K_2 g_{k_1} K_2 \cap
   K_2 g_{k_2} K_2 = \emptyset$ whenever $k_1 \ne k_2$ in $\mathbb{N}$.
2. **Cartan cover** (`UnitaryDoubling.inertU11_cartan_cover`): via the Borel Iwasawa
   decomposition $U(J_2) = B_2 K_2$, every $g \in U(J_2)$ lies in $K_2 g_k K_2$ for some
   $k \in \mathbb{N}$.
-/

public section

open Matrix ValuativeRel IsNonarchimedeanLocalField UnitarySimilitude

namespace UnitaryDoubling

private lemma fin2_cases_cartan (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> [left; right] <;> rfl

/-- Pairwise disjointness of inert $U(1, 1)(E/F)$ Cartan double cosets $K_2 g_k K_2$
($k \in \mathbb{N}$). -/
theorem inertU11_cartan_disjoint {F E : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra F E] [ValuativeExtension F E]
    [Algebra.IsQuadraticExtension F E] [TauCeti.IsUnramified F E] [StarRing E]
    (σ : E ≃ₐ[F] E) (hstar : ∀ z : E, star z = σ z)
    {π : Fˣ} (hπ : TauCeti.IsUniformizer (K := F) π) :
    Pairwise (Function.onFun Disjoint fun k : ℕ ↦ DoubleCoset.doubleCoset
      (inertU11CartanDiag σ hstar π (k : ℤ))
      (inertUnitaryCompact (canonicalInertSkewForm 2 E 1).val :
        Set (U (canonicalInertSkewForm 2 E 1).val))
      (inertUnitaryCompact (canonicalInertSkewForm 2 E 1).val)) := by
  have hdisj_lt : ∀ {k₁ k₂ : ℕ}, k₁ < k₂ →
      Disjoint (DoubleCoset.doubleCoset (inertU11CartanDiag σ hstar π (k₁ : ℤ))
          (inertUnitaryCompact (canonicalInertSkewForm 2 E 1).val :
            Set (U (canonicalInertSkewForm 2 E 1).val))
          (inertUnitaryCompact (canonicalInertSkewForm 2 E 1).val))
        (DoubleCoset.doubleCoset (inertU11CartanDiag σ hstar π (k₂ : ℤ))
          (inertUnitaryCompact (canonicalInertSkewForm 2 E 1).val :
            Set (U (canonicalInertSkewForm 2 E 1).val))
          (inertUnitaryCompact (canonicalInertSkewForm 2 E 1).val)) := by
    intro k₁ k₂ hlt
    rw [Set.disjoint_left]
    rintro x h₁ h₂
    obtain ⟨a₁, ha₁, a₂, ha₂, hx₁⟩ := DoubleCoset.mem_doubleCoset.mp h₁
    obtain ⟨b₁, hb₁, b₂, hb₂, hx₂⟩ := DoubleCoset.mem_doubleCoset.mp h₂
    let c₁ := b₁⁻¹ * a₁
    let c₂ := a₂ * b₂⁻¹
    have hc₁ : c₁ ∈ inertUnitaryCompact (canonicalInertSkewForm 2 E 1).val :=
      (inertUnitaryCompact _).mul_mem ((inertUnitaryCompact _).inv_mem hb₁) ha₁
    have hc₂ : c₂ ∈ inertUnitaryCompact (canonicalInertSkewForm 2 E 1).val :=
      (inertUnitaryCompact _).mul_mem ha₂ ((inertUnitaryCompact _).inv_mem hb₂)
    have hgk : inertU11CartanDiag σ hstar π (k₂ : ℤ) =
        c₁ * inertU11CartanDiag σ hstar π (k₁ : ℤ) * c₂ := by
      calc inertU11CartanDiag σ hstar π (k₂ : ℤ)
          = b₁⁻¹ * x * b₂⁻¹ := by rw [hx₂]; group
        _ = b₁⁻¹ * (a₁ * inertU11CartanDiag σ hstar π (k₁ : ℤ) * a₂) * b₂⁻¹ := by rw [hx₁]
        _ = c₁ * inertU11CartanDiag σ hstar π (k₁ : ℤ) * c₂ := by dsimp [c₁, c₂]; group
    have hstar_mem : ∀ z : E, z ∈ 𝒪[E] → star z ∈ 𝒪[E] := fun z hz ↦ by
      rw [hstar, Valuation.mem_integer_iff, AlgEquiv.valuation_eq]; exact hz
    have hc₁_ent := (mem_inertU11Compact_iff_entries hstar_mem).mp hc₁
    have hc₂_ent := (mem_inertU11Compact_iff_entries hstar_mem).mp hc₂
    have hπ_int : algebraMap F E (π : F) ∈ 𝒪[E] := (algebraMap_mem_integerRing_iff _).mpr <| by
      rw [TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg,
        (TauCeti.isUniformizer_def π).mp hπ, toAdd_ofAdd]; omega
    have hπ_ne : algebraMap F E (π : F) ≠ 0 := (map_ne_zero _).mpr (Units.ne_zero π)
    have he11 := congrFun (congrFun (congrArg (fun u : U _ ↦ u.1.val) hgk) 1) 1
    change (inertU11CartanDiag σ hstar π (k₂ : ℤ)).1.val 1 1 =
      (c₁.1.val * (inertU11CartanDiag σ hstar π (k₁ : ℤ)).1.val * c₂.1.val) 1 1 at he11
    rw [inertU11CartanDiag_coe, inertU11CartanDiag_coe, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two] at he11
    simp only [Matrix.diagonal_apply, ↓reduceIte, Fin.reduceEq, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_zero, add_zero, zero_add] at he11
    have hmem_E : (algebraMap F E (π : F)) ^ (k₁ : ℤ) *
        (algebraMap F E (π : F)) ^ (-(k₂ : ℤ)) ∈ 𝒪[E] := by
      have hmul : (algebraMap F E (π : F)) ^ (k₁ : ℤ) *
          (algebraMap F E (π : F)) ^ (-(k₂ : ℤ)) =
          c₁.1.val 1 0 * ((algebraMap F E (π : F)) ^ (2 * k₁)) * c₂.1.val 0 1 +
            c₁.1.val 1 1 * c₂.1.val 1 1 := by
        rw [he11]
        have hp2 : (algebraMap F E (π : F)) ^ (k₁ : ℤ) * (algebraMap F E (π : F)) ^ (k₁ : ℤ) =
            (algebraMap F E (π : F)) ^ (2 * k₁) := by
          rw [← zpow_natCast, ← zpow_add₀ hπ_ne]; congr 1; omega
        have hp0 : (algebraMap F E (π : F)) ^ (k₁ : ℤ) *
            (algebraMap F E (π : F)) ^ (-(k₁ : ℤ)) = 1 := by
          rw [← zpow_add₀ hπ_ne, add_neg_cancel, zpow_zero]
        calc (algebraMap F E (π : F)) ^ (k₁ : ℤ) *
              ((c₁.1.val 1 0 * (algebraMap F E (π : F)) ^ (k₁ : ℤ)) * c₂.1.val 0 1 +
                (c₁.1.val 1 1 * (algebraMap F E (π : F)) ^ (-(k₁ : ℤ))) * c₂.1.val 1 1)
            = c₁.1.val 1 0 * ((algebraMap F E (π : F)) ^ (k₁ : ℤ) *
                (algebraMap F E (π : F)) ^ (k₁ : ℤ)) * c₂.1.val 0 1 +
              c₁.1.val 1 1 * ((algebraMap F E (π : F)) ^ (k₁ : ℤ) *
                (algebraMap F E (π : F)) ^ (-(k₁ : ℤ))) * c₂.1.val 1 1 := by ring
          _ = c₁.1.val 1 0 * (algebraMap F E (π : F)) ^ (2 * k₁) * c₂.1.val 0 1 +
                c₁.1.val 1 1 * c₂.1.val 1 1 := by rw [hp2, hp0, mul_one]
      rw [hmul]
      exact (𝒪[E]).add_mem
        ((𝒪[E]).mul_mem ((𝒪[E]).mul_mem (hc₁_ent 1 0) ((𝒪[E]).pow_mem hπ_int _)) (hc₂_ent 0 1))
        ((𝒪[E]).mul_mem (hc₁_ent 1 1) (hc₂_ent 1 1))
    let πE : Eˣ := Units.map (algebraMap F E : F →* E) π
    have hπE : TauCeti.normalizedValuation E πE = Multiplicative.ofAdd 1 := by
      rw [TauCeti.IsUnramified.normalizedValuation_algebraMap, (TauCeti.isUniformizer_def π).mp hπ]
    have hpow_mem : ((πE ^ ((k₁ : ℤ) - (k₂ : ℤ)) : Eˣ) : E) ∈ 𝒪[E] := by
      have heq : ((πE ^ ((k₁ : ℤ) - (k₂ : ℤ)) : Eˣ) : E) =
          (algebraMap F E (π : F)) ^ (k₁ : ℤ) * (algebraMap F E (π : F)) ^ (-(k₂ : ℤ)) := by
        rw [Units.val_zpow_eq_zpow_val, Units.coe_map, MonoidHom.coe_ofClass,
          sub_eq_add_neg, zpow_add₀ hπ_ne]
      rw [heq]; exact hmem_E
    rw [TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg,
      TauCeti.normalizedValuation_zpow_of_eq_ofAdd_one hπE, toAdd_ofAdd] at hpow_mem
    omega
  intro k₁ k₂ hne
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact hdisj_lt hlt
  · exact absurd rfl hne
  · exact (hdisj_lt hgt).symm

/-- Cartan cover of $U(1, 1)(E/F)$ by double cosets $K_2 g_k K_2$ ($k \in \mathbb{N}$). -/
theorem inertU11_cartan_cover {F E : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra F E] [ValuativeExtension F E]
    [Algebra.IsQuadraticExtension F E] [TauCeti.IsUnramified F E] [StarRing E]
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ 1) (hstar : ∀ z : E, star z = σ z)
    {π : Fˣ} (hπ : TauCeti.IsUniformizer (K := F) π) :
    (⋃ k : ℕ, DoubleCoset.doubleCoset
        (inertU11CartanDiag σ hstar π (k : ℤ))
        (inertUnitaryCompact (canonicalInertSkewForm 2 E 1).val :
          Set (U (canonicalInertSkewForm 2 E 1).val))
        (inertUnitaryCompact (canonicalInertSkewForm 2 E 1).val)) = Set.univ := by
  let K₂ := inertUnitaryCompact (canonicalInertSkewForm 2 E 1).val
  have hstar_mem : ∀ z : E, z ∈ 𝒪[E] → star z ∈ 𝒪[E] := fun z hz ↦ by
    rw [hstar, Valuation.mem_integer_iff, AlgEquiv.valuation_eq]; exact hz
  have hcartan_abs : ∀ m : ℤ,
      inertU11CartanDiag σ hstar π m ∈
        DoubleCoset.doubleCoset (inertU11CartanDiag σ hstar π (m.natAbs : ℤ)) (K₂ : Set _) K₂ :=
    by
    intro m
    by_cases hm : 0 ≤ m
    · have heq : (m.natAbs : ℤ) = m := Int.natAbs_of_nonneg hm
      rw [heq]
      exact DoubleCoset.mem_doubleCoset.mpr ⟨1, K₂.one_mem, 1, K₂.one_mem, by group⟩
    · have heq : m = -((m.natAbs : ℤ)) := by omega
      let w := inertU11Weyl E
      have hw : w ∈ K₂ := inertU11Weyl_mem_compact E
      have hw_inv : (w⁻¹).1.val = !![0, (-1 : E); 1, 0] := by
        rw [inertU11_inv_val w, inertU11Weyl_coe]
        ext i j; rcases fin2_cases_cartan i with rfl | rfl <;>
          rcases fin2_cases_cartan j with rfl | rfl <;> simp [star_zero, star_one]
      have hconj : inertU11CartanDiag σ hstar π m =
          w * inertU11CartanDiag σ hstar π (m.natAbs : ℤ) * w⁻¹ := by
        apply Subtype.ext; apply Units.ext
        change (inertU11CartanDiag σ hstar π m).1.val =
          (w.1.val * (inertU11CartanDiag σ hstar π (m.natAbs : ℤ)).1.val) * (w⁻¹).1.val
        rw [inertU11CartanDiag_coe, inertU11CartanDiag_coe, inertU11Weyl_coe, hw_inv]
        conv_lhs => rw [heq]
        ext i j
        rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two,
          Matrix.mul_apply, Fin.sum_univ_two]
        rcases fin2_cases_cartan i with rfl | rfl <;>
          rcases fin2_cases_cartan j with rfl | rfl <;> simp [Matrix.of_apply]
      exact DoubleCoset.mem_doubleCoset.mpr ⟨w, hw, w⁻¹, K₂.inv_mem hw, hconj⟩
  ext g
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  obtain ⟨b, hb, k₀, hk₀, rfl⟩ := exists_inertU11_borel_iwasawa σ hσ hstar g
  let b₀ : inertU11Borel E := ⟨b, hb⟩
  let d₀ := inertU11BorelDiagHom E b₀
  let πE : Eˣ := Units.map (algebraMap F E : F →* E) π
  have hπE : TauCeti.normalizedValuation E πE = Multiplicative.ofAdd 1 := by
    rw [TauCeti.IsUnramified.normalizedValuation_algebraMap, (TauCeti.isUniformizer_def π).mp hπ]
  let r : ℤ := Multiplicative.toAdd (TauCeti.normalizedValuation E d₀)
  let uE : Eˣ := d₀ * πE ^ (-r)
  have huE_val : TauCeti.normalizedValuation E uE = 1 := by
    rw [map_mul, TauCeti.normalizedValuation_zpow_of_eq_ofAdd_one hπE,
      show TauCeti.normalizedValuation E d₀ = Multiplicative.ofAdd r from (ofAdd_toAdd _).symm,
      ← ofAdd_add, add_neg_cancel, ofAdd_zero]
  have huE_mem : (uE : E) ∈ 𝒪[E] ∧ ((uE⁻¹ : Eˣ) : E) ∈ 𝒪[E] := by
    have hv1 : valuation E (uE : E) = 1 := (TauCeti.normalizedValuation_eq_one_iff uE).mp huE_val
    exact ⟨by rw [Valuation.mem_integer_iff]; exact hv1.le,
      by rw [Valuation.mem_integer_iff, Units.val_inv_eq_inv_val, map_inv₀, hv1, inv_one]⟩
  let diagU : U (canonicalInertSkewForm 2 E 1).val :=
    { val :=
        { val := Matrix.diagonal ![((uE⁻¹ : Eˣ) : E), star (uE : E)]
          inv := Matrix.diagonal ![(uE : E), star ((uE⁻¹ : Eˣ) : E)]
          val_inv := by
            rw [Matrix.diagonal_mul_diagonal]
            ext i j; rcases fin2_cases_cartan i with rfl | rfl <;>
              rcases fin2_cases_cartan j with rfl | rfl <;> simp
          inv_val := by
            rw [Matrix.diagonal_mul_diagonal]
            ext i j; rcases fin2_cases_cartan i with rfl | rfl <;>
              rcases fin2_cases_cartan j with rfl | rfl <;> simp }
      property := by
        rw [mem_U_iff, canonicalInertSkewForm_even (by decide),
          ConjugateSelfDualBaseChange.antiDiagAltGL_val]
        have hJ : ConjugateSelfDualBaseChange.antiDiagAltMatrix E 2 = !![0, (1 : E); -1, 0] := by
          ext i j; rw [ConjugateSelfDualBaseChange.antiDiagAltMatrix_apply]
          rcases fin2_cases_cartan i with rfl | rfl <;>
            rcases fin2_cases_cartan j with rfl | rfl <;> simp
        rw [hJ]
        ext i j
        rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two,
          Matrix.mul_apply, Fin.sum_univ_two]
        rcases fin2_cases_cartan i with rfl | rfl <;> rcases fin2_cases_cartan j with rfl | rfl <;>
          simp [Matrix.conjTranspose_apply, Matrix.of_apply] }
  have hdiagU_K₂ : diagU ∈ K₂ := by
    rw [mem_inertU11Compact_iff_entries hstar_mem]
    intro i j
    rcases fin2_cases_cartan i with rfl | rfl <;> rcases fin2_cases_cartan j with rfl | rfl
    · exact huE_mem.2
    · exact (𝒪[E]).zero_mem
    · exact (𝒪[E]).zero_mem
    · exact hstar_mem _ huE_mem.1
  let b' : U (canonicalInertSkewForm 2 E 1).val := diagU * b
  have hrel := inertU11_entry_relations b'
  have hb'_entries : b'.1.val 0 0 = (algebraMap F E (π : F)) ^ r ∧
      b'.1.val 1 0 = 0 ∧ b'.1.val 1 1 = (algebraMap F E (π : F)) ^ (-r) := by
    have h00 : b.1.val 0 0 = (d₀ : E) := (inertU11BorelDiagHom_coe b₀).symm
    have h10 : b.1.val 1 0 = 0 := (mem_inertU11Borel_iff b).mp hb
    have h11 : b.1.val 1 1 = (star (d₀ : E))⁻¹ := by
      have hms := inertU11_entry_relations b
      have h1 := hms.1
      rw [h10, star_zero, mul_zero, sub_zero, h00] at h1
      have h1' := congrArg star h1
      rw [star_mul, star_star, star_one] at h1'
      exact eq_inv_of_mul_eq_one_left h1'
    have hπE_star : star (algebraMap F E (π : F)) = algebraMap F E (π : F) := by
      rw [hstar]; exact σ.commutes (π : F)
    have huE_mul_d : ((uE⁻¹ : Eˣ) : E) * (d₀ : E) = (algebraMap F E (π : F)) ^ r := by
      have hu : uE⁻¹ * d₀ = πE ^ r := by
        dsimp [uE]
        rw [_root_.mul_inv_rev, _root_.zpow_neg, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
      have hu' := congrArg Units.val hu
      simpa only [Units.val_mul, Units.val_zpow_eq_zpow_val, πE, Units.coe_map,
        MonoidHom.coe_ofClass] using hu'
    have hd_mul_uE : (uE : E) * (d₀ : E)⁻¹ = (algebraMap F E (π : F)) ^ (-r) := by
      have hu : uE * d₀⁻¹ = πE ^ (-r) := by
        dsimp [uE]
        rw [mul_comm d₀ (πE ^ (-r)), mul_inv_cancel_right]
      have hu' := congrArg Units.val hu
      simpa only [Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val, πE,
        Units.coe_map, MonoidHom.coe_ofClass] using hu'
    change (diagU.1.val * b.1.val) 0 0 = _ ∧ (diagU.1.val * b.1.val) 1 0 = 0 ∧
      (diagU.1.val * b.1.val) 1 1 = _
    simp only [diagU, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply,
      ↓reduceIte, Fin.reduceEq, Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_mul, add_zero, zero_add]
    refine ⟨?_, ?_, ?_⟩
    · rw [h00, huE_mul_d]
    · rw [h10, mul_zero]
    · rw [h11, ← star_inv₀, ← star_mul, mul_comm ((d₀ : E)⁻¹) (uE : E), hd_mul_uE,
        star_zpow₀, hπE_star]
  have hstar_01 : star (b'.1.val 0 1) = b'.1.val 0 1 := by
    have h01 := hrel.2.2.2.2
    have hπ_ne : algebraMap F E (π : F) ≠ 0 := (map_ne_zero _).mpr (Units.ne_zero π)
    have hb00_ne : b'.1.val 0 0 ≠ 0 := by
      rw [hb'_entries.1]; exact zpow_ne_zero r hπ_ne
    have hπE_star : star (algebraMap F E (π : F)) = algebraMap F E (π : F) := by
      rw [hstar]; exact σ.commutes (π : F)
    have hstar_00 : star (b'.1.val 0 0) = b'.1.val 0 0 := by
      rw [hb'_entries.1, star_zpow₀, hπE_star]
    rw [hstar_00, mul_comm (b'.1.val 0 1)] at h01
    exact mul_left_cancel₀ hb00_ne h01
  obtain ⟨z₀, hz₀⟩ := exists_eq_algebraMap_of_gal_eq σ hσ (by rwa [← hstar])
  have hfrom_b' : ∀ m : ℤ,
      b' ∈ DoubleCoset.doubleCoset (inertU11CartanDiag σ hstar π m) (K₂ : Set _) K₂ →
      ∃ k : ℕ, b * k₀ ∈
        DoubleCoset.doubleCoset (inertU11CartanDiag σ hstar π (k : ℤ)) (K₂ : Set _) K₂ := by
    intro m hm
    obtain ⟨c₁, hc₁, c₂, hc₂, hbc⟩ := DoubleCoset.mem_doubleCoset.mp hm
    obtain ⟨d₁, hd₁, d₂, hd₂, hcm⟩ := DoubleCoset.mem_doubleCoset.mp (hcartan_abs m)
    refine ⟨m.natAbs, DoubleCoset.mem_doubleCoset.mpr
      ⟨diagU⁻¹ * (c₁ * d₁), K₂.mul_mem (K₂.inv_mem hdiagU_K₂) (K₂.mul_mem hc₁ hd₁),
       (d₂ * c₂) * k₀, K₂.mul_mem (K₂.mul_mem hd₂ hc₂) hk₀, ?_⟩⟩
    calc b * k₀ = (diagU⁻¹ * b') * k₀ := by rw [inv_mul_cancel_left]
      _ = diagU⁻¹ * (c₁ * (d₁ * inertU11CartanDiag σ hstar π (m.natAbs : ℤ) * d₂) * c₂) * k₀ := by
          rw [hbc, hcm]
      _ = (diagU⁻¹ * (c₁ * d₁)) * inertU11CartanDiag σ hstar π (m.natAbs : ℤ) *
            ((d₂ * c₂) * k₀) := by group
  by_cases hz_zero : z₀ = 0
  · refine hfrom_b' r ?_
    have hbeq : b' = inertU11CartanDiag σ hstar π r := by
      apply Subtype.ext; apply Units.ext
      rw [inertU11CartanDiag_coe]
      ext i j
      rcases fin2_cases_cartan i with rfl | rfl <;> rcases fin2_cases_cartan j with rfl | rfl
      · exact hb'_entries.1
      · rw [← hz₀, hz_zero, map_zero, Matrix.diagonal_apply_ne _ (by decide)]
      · rw [hb'_entries.2.1, Matrix.diagonal_apply_ne _ (by decide)]
      · exact hb'_entries.2.2
    rw [hbeq]
    exact DoubleCoset.mem_doubleCoset.mpr ⟨1, K₂.one_mem, 1, K₂.one_mem, by group⟩
  · by_cases hL : (π : F) ^ r * z₀ ∈ 𝒪[F]
    · refine hfrom_b' r ?_
      have hu_mem : inertU11Unipotent σ hstar ((π : F) ^ r * z₀) ∈ K₂ :=
        inertU11Unipotent_mem_compact σ hstar hL
      have hbeq : b' = inertU11Unipotent σ hstar ((π : F) ^ r * z₀) *
          inertU11CartanDiag σ hstar π r := by
        apply Subtype.ext; apply Units.ext
        change b'.1.val = (inertU11Unipotent σ hstar ((π : F) ^ r * z₀)).1.val *
          (inertU11CartanDiag σ hstar π r).1.val
        rw [inertU11Unipotent_coe, inertU11CartanDiag_coe]
        ext i j
        rw [Matrix.mul_apply, Fin.sum_univ_two]
        have hπ_ne : algebraMap F E (π : F) ≠ 0 := (map_ne_zero _).mpr (Units.ne_zero π)
        rcases fin2_cases_cartan i with rfl | rfl <;> rcases fin2_cases_cartan j with rfl | rfl
        · simp [hb'_entries.1]
        · simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.diagonal_apply, ↓reduceIte, Fin.reduceEq, mul_zero, zero_add]
          rw [← hz₀, map_mul, map_zpow₀,
            mul_comm ((algebraMap F E (π : F)) ^ r) (algebraMap F E z₀),
            mul_assoc, ← zpow_add₀ hπ_ne, add_neg_cancel, zpow_zero, mul_one]
        · simp [hb'_entries.2.1]
        · simp [hb'_entries.2.2]
      exact DoubleCoset.mem_doubleCoset.mpr ⟨_, hu_mem, 1, K₂.one_mem, by rw [mul_one, hbeq]⟩
    · by_cases hR : (π : F) ^ (-r) * z₀ ∈ 𝒪[F]
      · refine hfrom_b' r ?_
        have hu_mem : inertU11Unipotent σ hstar ((π : F) ^ (-r) * z₀) ∈ K₂ :=
          inertU11Unipotent_mem_compact σ hstar hR
        have hbeq : b' = inertU11CartanDiag σ hstar π r *
            inertU11Unipotent σ hstar ((π : F) ^ (-r) * z₀) := by
          apply Subtype.ext; apply Units.ext
          change b'.1.val = (inertU11CartanDiag σ hstar π r).1.val *
            (inertU11Unipotent σ hstar ((π : F) ^ (-r) * z₀)).1.val
          rw [inertU11CartanDiag_coe, inertU11Unipotent_coe]
          ext i j
          rw [Matrix.mul_apply, Fin.sum_univ_two]
          have hπ_ne : algebraMap F E (π : F) ≠ 0 := (map_ne_zero _).mpr (Units.ne_zero π)
          rcases fin2_cases_cartan i with rfl | rfl <;> rcases fin2_cases_cartan j with rfl | rfl
          · simp [hb'_entries.1]
          · simp only [Matrix.diagonal_apply, ↓reduceIte, Fin.reduceEq, Matrix.of_apply,
              Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero]
            rw [← hz₀, map_mul, map_zpow₀, ← mul_assoc, ← zpow_add₀ hπ_ne, add_neg_cancel,
              zpow_zero, one_mul]
          · simp [hb'_entries.2.1]
          · simp [hb'_entries.2.2]
        exact DoubleCoset.mem_doubleCoset.mpr ⟨1, K₂.one_mem, _, hu_mem, by rw [one_mul, hbeq]⟩
      · have ht₁_int : (π : F) ^ (-r) * z₀⁻¹ ∈ 𝒪[F] := by
          rw [Valuation.mem_integer_iff, not_le] at hL
          rw [Valuation.mem_integer_iff]
          have hinv : ((π : F) ^ r * z₀)⁻¹ = (π : F) ^ (-r) * z₀⁻¹ := by
            rw [_root_.mul_inv_rev, mul_comm, _root_.zpow_neg]
          rw [← hinv, map_inv₀]
          exact (inv_lt_one_of_one_lt₀ hL).le
        have ht₂_int : (π : F) ^ r * z₀⁻¹ ∈ 𝒪[F] := by
          rw [Valuation.mem_integer_iff, not_le] at hR
          rw [Valuation.mem_integer_iff]
          have hinv : ((π : F) ^ (-r) * z₀)⁻¹ = (π : F) ^ r * z₀⁻¹ := by
            rw [_root_.mul_inv_rev, mul_comm, _root_.zpow_neg, inv_inv]
          rw [← hinv, map_inv₀]
          exact (inv_lt_one_of_one_lt₀ hR).le
        let zu : Fˣ := Units.mk0 z₀ hz_zero
        let v : ℤ := Multiplicative.toAdd (TauCeti.normalizedValuation F zu)
        let uz : Fˣ := zu * π ^ (-v)
        have huz_val : TauCeti.normalizedValuation F uz = 1 := by
          rw [map_mul,
            TauCeti.normalizedValuation_zpow_of_eq_ofAdd_one ((TauCeti.isUniformizer_def π).mp hπ),
            show TauCeti.normalizedValuation F zu =
              Multiplicative.ofAdd v from (ofAdd_toAdd _).symm,
            ← ofAdd_add, add_neg_cancel, ofAdd_zero]
        have huz_mem : (uz : F) ∈ 𝒪[F] ∧ ((uz⁻¹ : Fˣ) : F) ∈ 𝒪[F] := by
          have hv1 : valuation F (uz : F) = 1 :=
            (TauCeti.normalizedValuation_eq_one_iff uz).mp huz_val
          exact ⟨by rw [Valuation.mem_integer_iff]; exact hv1.le,
            by rw [Valuation.mem_integer_iff, Units.val_inv_eq_inv_val, map_inv₀, hv1, inv_one]⟩
        have hstarF : ∀ a : F, star (algebraMap F E a) = algebraMap F E a := fun a ↦ by
          rw [hstar]; exact σ.commutes a
        let diag_uz : U (canonicalInertSkewForm 2 E 1).val :=
          { val :=
              { val := Matrix.diagonal ![algebraMap F E ((uz⁻¹ : Fˣ) : F), algebraMap F E (uz : F)]
                inv := Matrix.diagonal ![algebraMap F E (uz : F), algebraMap F E ((uz⁻¹ : Fˣ) : F)]
                val_inv := by
                  rw [Matrix.diagonal_mul_diagonal]
                  ext i j; rcases fin2_cases_cartan i with rfl | rfl <;>
                    rcases fin2_cases_cartan j with rfl | rfl <;> simp
                inv_val := by
                  rw [Matrix.diagonal_mul_diagonal]
                  ext i j; rcases fin2_cases_cartan i with rfl | rfl <;>
                    rcases fin2_cases_cartan j with rfl | rfl <;> simp }
            property := by
              rw [mem_U_iff, canonicalInertSkewForm_even (by decide),
                ConjugateSelfDualBaseChange.antiDiagAltGL_val]
              have hJ : ConjugateSelfDualBaseChange.antiDiagAltMatrix E 2 = !![0, (1 : E); -1, 0] :=
                by
                ext i j; rw [ConjugateSelfDualBaseChange.antiDiagAltMatrix_apply]
                rcases fin2_cases_cartan i with rfl | rfl <;>
                  rcases fin2_cases_cartan j with rfl | rfl <;> simp
              rw [hJ]
              ext i j
              rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two,
                Matrix.mul_apply, Fin.sum_univ_two]
              rcases fin2_cases_cartan i with rfl | rfl <;>
                rcases fin2_cases_cartan j with rfl | rfl
              · simp [Matrix.conjTranspose_apply, Matrix.of_apply]
              · simp [Matrix.conjTranspose_apply, Matrix.of_apply, hstarF]
              · simp [Matrix.conjTranspose_apply, Matrix.of_apply, hstarF, mul_comm]
              · simp [Matrix.conjTranspose_apply, Matrix.of_apply] }
        have hdiag_uz_K₂ : diag_uz ∈ K₂ := by
          rw [mem_inertU11Compact_iff_entries hstar_mem]
          intro i j
          rcases fin2_cases_cartan i with rfl | rfl <;> rcases fin2_cases_cartan j with rfl | rfl
          · exact (algebraMap_mem_integerRing_iff _).mpr huz_mem.2
          · exact (𝒪[E]).zero_mem
          · exact (𝒪[E]).zero_mem
          · exact (algebraMap_mem_integerRing_iff _).mpr huz_mem.1
        let w := inertU11Weyl E
        have hw : w ∈ K₂ := inertU11Weyl_mem_compact E
        let t₁ : F := (π : F) ^ (-r) * z₀⁻¹
        let t₂ : F := (π : F) ^ r * z₀⁻¹
        let kL : U (canonicalInertSkewForm 2 E 1).val := w * inertU11Unipotent σ hstar t₁ * w⁻¹
        let kR : U (canonicalInertSkewForm 2 E 1).val := w⁻¹ * inertU11Unipotent σ hstar t₂
        have hkL : kL ∈ K₂ :=
          K₂.mul_mem (K₂.mul_mem hw (inertU11Unipotent_mem_compact σ hstar ht₁_int)) (K₂.inv_mem hw)
        have hkR : kR ∈ K₂ :=
          K₂.mul_mem (K₂.inv_mem hw) (inertU11Unipotent_mem_compact σ hstar ht₂_int)
        have hw_inv : (w⁻¹).1.val = !![0, (-1 : E); 1, 0] := by
          rw [inertU11_inv_val w, inertU11Weyl_coe]
          ext i j; rcases fin2_cases_cartan i with rfl | rfl <;>
            rcases fin2_cases_cartan j with rfl | rfl <;> simp [star_zero, star_one]
        have hkL_coe : kL.1.val = !![1, 0; -(algebraMap F E t₁), 1] := by
          change (w.1.val * (inertU11Unipotent σ hstar t₁).1.val) * (w⁻¹).1.val = _
          rw [inertU11Weyl_coe, inertU11Unipotent_coe, hw_inv]
          ext i j
          rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two,
            Matrix.mul_apply, Fin.sum_univ_two]
          rcases fin2_cases_cartan i with rfl | rfl <;>
            rcases fin2_cases_cartan j with rfl | rfl <;> simp [Matrix.of_apply]
        have hkR_coe : kR.1.val = !![0, -1; 1, algebraMap F E t₂] := by
          change (w⁻¹).1.val * (inertU11Unipotent σ hstar t₂).1.val = _
          rw [hw_inv, inertU11Unipotent_coe]
          ext i j
          rcases fin2_cases_cartan i with rfl | rfl <;>
            rcases fin2_cases_cartan j with rfl | rfl <;> simp [Matrix.of_apply]
        have hgv_eq : diag_uz * kL * b' * kR = inertU11CartanDiag σ hstar π v := by
          apply Subtype.ext; apply Units.ext
          change (diag_uz.1.val * kL.1.val * b'.1.val) * kR.1.val =
            (inertU11CartanDiag σ hstar π v).1.val
          rw [hkL_coe, hkR_coe, inertU11CartanDiag_coe]
          have hz_neE : algebraMap F E z₀ ≠ 0 := (map_ne_zero _).mpr hz_zero
          have hπ_ne : algebraMap F E (π : F) ≠ 0 := (map_ne_zero _).mpr (Units.ne_zero π)
          have h11_zero : -(algebraMap F E t₁) * b'.1.val 0 1 + b'.1.val 1 1 = 0 := by
            dsimp [t₁]
            rw [← hz₀, hb'_entries.2.2, map_mul, map_inv₀, map_zpow₀, neg_mul, mul_assoc,
              inv_mul_cancel₀ hz_neE, mul_one, neg_add_cancel]
          have h01_zero : b'.1.val 0 0 * (-1) + b'.1.val 0 1 * algebraMap F E t₂ = 0 := by
            dsimp [t₂]
            rw [← hz₀, hb'_entries.1, map_mul, map_inv₀, map_zpow₀, mul_neg_one,
              mul_comm (algebraMap F E z₀), inv_mul_cancel_right₀ hz_neE, neg_add_cancel]
          have h10_val : -(algebraMap F E t₁) * b'.1.val 0 0 + b'.1.val 1 0 =
              -(algebraMap F E z₀)⁻¹ := by
            dsimp [t₁]
            rw [hb'_entries.1, hb'_entries.2.1, add_zero, map_mul, map_inv₀, map_zpow₀,
              neg_mul, mul_comm ((algebraMap F E (π : F)) ^ (-r)), mul_assoc,
              ← zpow_add₀ hπ_ne, neg_add_cancel, zpow_zero, mul_one]
          have h00_val : algebraMap F E ((uz⁻¹ : Fˣ) : F) * b'.1.val 0 1 =
              (algebraMap F E (π : F)) ^ v := by
            rw [← hz₀, ← map_mul, ← map_zpow₀]
            congr 1
            have hu : uz⁻¹ * zu = π ^ v := by
              dsimp [uz]
              rw [_root_.mul_inv_rev, _root_.zpow_neg, inv_inv, inv_mul_cancel_right]
            have hu' := congrArg Units.val hu
            simpa only [Units.val_mul, Units.val_zpow_eq_zpow_val, zu, Units.val_mk0] using hu'
          have h11_val : algebraMap F E (uz : F) * (-( -(algebraMap F E t₁) * b'.1.val 0 0 +
              b'.1.val 1 0)) = (algebraMap F E (π : F)) ^ (-v) := by
            rw [h10_val, neg_neg, ← map_inv₀, ← map_mul, ← map_zpow₀]
            congr 1
            have hu : uz * zu⁻¹ = π ^ (-v) := by
              dsimp [uz]; rw [mul_comm zu (π ^ (-v)), mul_inv_cancel_right]
            have hu' := congrArg Units.val hu
            simpa only [Units.val_mul, Units.val_zpow_eq_zpow_val,
              Units.val_inv_eq_inv_val, zu, Units.val_mk0] using hu'
          ext i j
          rcases fin2_cases_cartan i with rfl | rfl <;>
            rcases fin2_cases_cartan j with rfl | rfl <;>
            simp only [diag_uz, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply,
              Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
              zero_add, mul_zero, mul_one, zero_ne_one, one_ne_zero, ↓reduceIte]
          · simp only [zero_mul, add_zero]
            exact h00_val
          · linear_combination (algebraMap F E ((uz⁻¹ : Fˣ) : F)) * h01_zero
          · linear_combination (algebraMap F E (uz : F)) * h11_zero
          · linear_combination h11_val +
              (algebraMap F E (uz : F) * algebraMap F E t₂) * h11_zero
        refine hfrom_b' v ?_
        have hb'_eq : b' = (diag_uz * kL)⁻¹ * inertU11CartanDiag σ hstar π v * kR⁻¹ := by
          calc b' = (diag_uz * kL)⁻¹ * (diag_uz * kL * b' * kR) * kR⁻¹ := by group
            _ = (diag_uz * kL)⁻¹ * inertU11CartanDiag σ hstar π v * kR⁻¹ := by rw [hgv_eq]
        exact DoubleCoset.mem_doubleCoset.mpr
          ⟨_, K₂.inv_mem (K₂.mul_mem hdiag_uz_K₂ hkL), _, K₂.inv_mem hkR, hb'_eq⟩

end UnitaryDoubling
