module

public import PaperLib.RingTheory.Perfectoid.TiltField
public import PaperLib.RingTheory.Valuation.TameField
public import Mathlib.Analysis.Normed.Algebra.Ultra

import PaperLib.RingTheory.Valuation.Ramification.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Dimension.LinearMap

/-!
# Functorial Isometric Tilt Homomorphisms and Ultrametric Contraction Spanning

Fix a prime `p`. This module develops the algebraic and metric infrastructure connecting finite
normed extensions of perfectoid fields with their Fontaine tilts:

1. **Valuation subring compatibility and monic residue lifting**
   (`PerfectoidField.valuationSubring_comap_algebraMap`,
   `PerfectoidField.valuationSubring_eq_algebraicExtension`,
   `PerfectoidField.exists_monic_map_eq_residue_valuationSubring`,
   `PerfectoidField.irreducible_map_subtype_of_irreducible_residue`).
2. **Functorial isometric tilt homomorphisms and ramification/inertia invariance**
   (`PerfectoidField.Tilt.mapHom`, `PerfectoidField.Tilt.mapAlgebra`,
   `PerfectoidField.Tilt.extRamificationIndex_mapAlgebra_eq`,
   `PerfectoidField.Tilt.inertiaDegree_mapAlgebra_eq`,
   `PerfectoidField.Tilt.finrank_and_henselianDefect_of_finrank_le`).
3. **Ultrametric `p`-th power and `Tilt.sharp` approximation bounds together with contraction
   spanning** (`PerfectoidField.finiteDimensional_and_finrank_le_of_contraction`,
   `PerfectoidField.exists_norm_between_perfectoid`).
-/

@[expose] public section

noncomputable section

universe u v

open Filter Topology Polynomial IsLocalRing TauCeti.Huber TauCeti.Perfectoid

namespace PerfectoidField

/-! ### 1. Valuation Subring Compatibility and Monic Residue Lifting -/

section ValuationCompatibility

/-- Along a normed algebra extension `E' / E` of ultrametric nontrivially normed fields, the
canonical valuation subring of `E'` contracts to that of `E`. -/
theorem valuationSubring_comap_algebraMap (E : Type u) (E' : Type v) [NontriviallyNormedField E]
    [IsUltrametricDist E] [NontriviallyNormedField E'] [IsUltrametricDist E']
    [NormedAlgebra E E'] :
    (valuationSubring E').comap (algebraMap E E') = valuationSubring E := by
  ext x
  rw [ValuationSubring.mem_comap, mem_valuationSubring_iff, mem_valuationSubring_iff,
    norm_algebraMap']

/-- Over a complete ultrametric nontrivially normed field `E`, the canonical valuation subring of
any algebraic normed field extension `E' / E` agrees with `(valuationSubring E).algebraicExtension`.
-/
theorem valuationSubring_eq_algebraicExtension (E : Type u) (E' : Type v)
    [NontriviallyNormedField E] [IsUltrametricDist E] [CompleteSpace E]
    [NontriviallyNormedField E'] [IsUltrametricDist E'] [NormedAlgebra E E']
    [Algebra.IsAlgebraic E E'] :
    have _instHens : HenselianLocalRing (valuationSubring E) :=
      henselianLocalRing_valuationSubring E
    valuationSubring E' = (valuationSubring E).algebraicExtension E' := by
  have _instHens : HenselianLocalRing (valuationSubring E) := henselianLocalRing_valuationSubring E
  exact ((valuationSubring E).eq_algebraicExtension_iff).mpr
    (valuationSubring_comap_algebraMap E E')

/-- Every monic polynomial over `ResidueField A` lifts to a monic polynomial over `A` of the same
`natDegree`. -/
theorem exists_monic_map_eq_residue_valuationSubring {K : Type*} [Field K] (A : ValuationSubring K)
    (g : (ResidueField A)[X]) (hg : g.Monic) :
    ∃ f : A[X], f.Monic ∧ f.map (IsLocalRing.residue A) = g ∧ f.natDegree = g.natDegree := by
  classical
  let liftRes : ResidueField A → A := fun r ↦ (IsLocalRing.residue_surjective r).choose
  have hliftRes : ∀ r, IsLocalRing.residue A (liftRes r) = r :=
    fun r ↦ (IsLocalRing.residue_surjective r).choose_spec
  let f : A[X] := ∑ i ∈ Finset.range g.natDegree, Polynomial.monomial i (liftRes (g.coeff i)) +
    Polynomial.monomial g.natDegree 1
  have hcoeff : ∀ i, f.coeff i = if i < g.natDegree then liftRes (g.coeff i)
      else if i = g.natDegree then 1 else 0 := fun i ↦ by
    dsimp only [f]
    rw [Polynomial.coeff_add, Polynomial.coeff_monomial,
      show (∑ j ∈ Finset.range g.natDegree, Polynomial.monomial j (liftRes (g.coeff j))).coeff i =
          ∑ j ∈ Finset.range g.natDegree,
            (Polynomial.monomial j (liftRes (g.coeff j))).coeff i from
        map_sum (Polynomial.lcoeff A i) _ _]
    simp only [Polynomial.coeff_monomial]
    by_cases hlt : i < g.natDegree
    · simp only [hlt, ↓reduceIte]
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji])
        (fun hi ↦ absurd (Finset.mem_range.mpr hlt) hi)]
      simp [ne_of_gt hlt]
    · simp only [hlt, ↓reduceIte]
      rw [Finset.sum_eq_zero (fun j hj ↦ by
        have hne : j ≠ i := ne_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hj) (not_lt.mp hlt))
        simp [hne]), zero_add]
      by_cases heq : i = g.natDegree
      · subst heq
        simp
      · simp [heq]
  have hdeg : f.natDegree = g.natDegree := by
    apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
      rw [hcoeff n]
      simp [not_lt.mpr hn.le, ne_of_gt hn]
    · rw [hcoeff g.natDegree]
      simp
  have hmon : f.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hcoeff g.natDegree]
    simp
  have hmap : f.map (IsLocalRing.residue A) = g := by
    ext i
    rw [Polynomial.coeff_map, hcoeff i]
    split_ifs with hlt heq
    · exact hliftRes (g.coeff i)
    · rw [map_one, heq, ← Polynomial.leadingCoeff, hg.leadingCoeff]
    · rw [map_zero]
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq))).symm
  exact ⟨f, hmon, hmap, hdeg⟩

/-- If `f : A[X]` is monic over a valuation subring `A ⊆ K` and its reduction in
`(ResidueField A)[X]` is irreducible, then `f.map A.subtype` is irreducible in `K[X]`. -/
theorem irreducible_map_subtype_of_irreducible_residue {K : Type*} [Field K]
    (A : ValuationSubring K) {f : A[X]} (hf : f.Monic)
    (hirr : Irreducible (f.map (IsLocalRing.residue A))) : Irreducible (f.map A.subtype) := by
  have hmonK : (f.map A.subtype).Monic := hf.map A.subtype
  have hdeg_pos : 0 < (f.map A.subtype).natDegree := by
    rw [hf.natDegree_map, ← hf.natDegree_map (IsLocalRing.residue A)]
    exact Polynomial.natDegree_pos_iff_degree_pos.mpr (Polynomial.degree_pos_of_irreducible hirr)
  refine ⟨fun hu ↦ by
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega, fun pPoly qPoly hpq ↦ ?_⟩
  have hp0 : pPoly ≠ 0 := fun h0 ↦ hmonK.ne_zero (by simp [hpq, h0])
  have hq0 : qPoly ≠ 0 := fun h0 ↦ hmonK.ne_zero (by simp [hpq, h0])
  have hprim : ∀ r : K[X], r ≠ 0 → ∃ (c : K) (r₀ : A[X]),
      c ≠ 0 ∧ r = Polynomial.C c * r₀.map A.subtype ∧ r₀.map (IsLocalRing.residue A) ≠ 0 :=
    fun r hr ↦ by
      obtain ⟨i, hi, himax⟩ := r.support.exists_max_image (fun j ↦ A.valuation (r.coeff j))
        (Polynomial.support_nonempty.mpr hr)
      have hc0 : r.coeff i ≠ 0 := Polynomial.mem_support_iff.mp hi
      have hvc0 : A.valuation (r.coeff i) ≠ 0 := A.valuation.ne_zero_iff.mpr hc0
      have hmem : ∀ j, (r.coeff i)⁻¹ * r.coeff j ∈ A := fun j ↦ by
        rw [← A.valuation_le_one_iff, map_mul, map_inv₀]
        by_cases hj : j ∈ r.support
        · exact (inv_mul_le_one₀ (zero_lt_iff.mpr hvc0)).mpr (himax j hj)
        · rw [Polynomial.notMem_support_iff.mp hj, map_zero, mul_zero]
          exact zero_le_one
      let r₀ : A[X] := ∑ j ∈ r.support, Polynomial.monomial j ⟨(r.coeff i)⁻¹ * r.coeff j, hmem j⟩
      have hr₀_coeff : ∀ j, ((r₀.coeff j : A) : K) = (r.coeff i)⁻¹ * r.coeff j := fun j ↦ by
        have hsum : r₀.coeff j = ∑ l ∈ r.support,
            (Polynomial.monomial l (⟨(r.coeff i)⁻¹ * r.coeff l, hmem l⟩ : A)).coeff j :=
          map_sum (Polynomial.lcoeff A j) _ _
        rw [hsum]
        simp only [Polynomial.coeff_monomial]
        by_cases hj : j ∈ r.support
        · rw [Finset.sum_eq_single j (fun l _ hlj ↦ by simp [hlj]) (fun h ↦ absurd hj h)]
          simp
        · rw [Finset.sum_eq_zero (fun l hl ↦ by
            have hlj : l ≠ j := fun h ↦ hj (h ▸ hl)
            simp [hlj]),
            Polynomial.notMem_support_iff.mp hj, mul_zero]
          rfl
      refine ⟨r.coeff i, r₀, hc0, ?_, ?_⟩
      · ext j
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_map, A.coe_subtype, hr₀_coeff j,
          ← mul_assoc, mul_inv_cancel₀ hc0, one_mul]
      · intro h0
        have hi0 := congrArg (fun s : (ResidueField A)[X] ↦ s.coeff i) h0
        rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hi0
        have heq1 : r₀.coeff i = 1 := Subtype.ext (by
          rw [hr₀_coeff i, inv_mul_cancel₀ hc0]
          rfl)
        rw [heq1, map_one] at hi0
        exact one_ne_zero hi0
  obtain ⟨cp, p₀, hcp0, hp_eq, hp₀_ne⟩ := hprim pPoly hp0
  obtain ⟨cq, q₀, hcq0, hq_eq, hq₀_ne⟩ := hprim qPoly hq0
  have hprod_eq : f.map A.subtype = Polynomial.C (cp * cq) * (p₀ * q₀).map A.subtype := by
    rw [hpq, hp_eq, hq_eq, Polynomial.map_mul, map_mul]
    ring
  have hsub_inj : Function.Injective A.subtype := Subtype.val_injective
  have hcpq_val : A.valuation (cp * cq) = 1 := by
    have hle1 : A.valuation (cp * cq) ≤ 1 := by
      by_contra hgt
      push Not at hgt
      have hinv_lt : A.valuation (cp * cq)⁻¹ < 1 := by
        rw [map_inv₀]
        exact (inv_lt_one₀ (zero_lt_one.trans hgt)).mpr hgt
      have hinvA : (cp * cq)⁻¹ ∈ A := (A.valuation_le_one_iff _).mp hinv_lt.le
      have hinvM : (⟨(cp * cq)⁻¹, hinvA⟩ : A) ∈ maximalIdeal A :=
        (A.valuation_lt_one_iff _).mpr hinv_lt
      have heqA : p₀ * q₀ = Polynomial.C ⟨(cp * cq)⁻¹, hinvA⟩ * f := by
        apply Polynomial.map_injective A.subtype hsub_inj
        rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, hprod_eq, ← mul_assoc,
          ← Polynomial.C_mul]
        change _ = Polynomial.C ((cp * cq)⁻¹ * (cp * cq)) * _
        rw [inv_mul_cancel₀ (mul_ne_zero hcp0 hcq0), map_one, one_mul, Polynomial.map_mul]
      have hbar0 : (p₀ * q₀).map (IsLocalRing.residue A) = 0 := by
        rw [heqA, Polynomial.map_mul, Polynomial.map_C,
          (IsLocalRing.residue_eq_zero_iff _).mpr hinvM, map_zero, zero_mul]
      rw [Polynomial.map_mul] at hbar0
      exact mul_ne_zero hp₀_ne hq₀_ne hbar0
    have hge1 : 1 ≤ A.valuation (cp * cq) := by
      have hmem : cp * cq ∈ A := (A.valuation_le_one_iff _).mp hle1
      have heqA : f = Polynomial.C ⟨cp * cq, hmem⟩ * (p₀ * q₀) := by
        apply Polynomial.map_injective A.subtype hsub_inj
        rw [Polynomial.map_mul, Polynomial.map_C]
        exact hprod_eq
      by_contra hlt
      push Not at hlt
      have hM : (⟨cp * cq, hmem⟩ : A) ∈ maximalIdeal A := (A.valuation_lt_one_iff _).mpr hlt
      have hfbar0 : f.map (IsLocalRing.residue A) = 0 := by
        rw [heqA, Polynomial.map_mul, Polynomial.map_C,
          (IsLocalRing.residue_eq_zero_iff _).mpr hM, map_zero, zero_mul]
      exact hirr.ne_zero hfbar0
    exact le_antisymm hle1 hge1
  have huA : cp * cq ∈ A := (A.valuation_le_one_iff _).mp hcpq_val.le
  have hu_unit : IsUnit (⟨cp * cq, huA⟩ : A) := (A.valuation_eq_one_iff _).mpr hcpq_val
  have heqA : f = Polynomial.C ⟨cp * cq, huA⟩ * (p₀ * q₀) := by
    apply Polynomial.map_injective A.subtype hsub_inj
    rw [Polynomial.map_mul, Polynomial.map_C]
    exact hprod_eq
  have hfac_res : f.map (IsLocalRing.residue A) =
      (Polynomial.C (IsLocalRing.residue A ⟨cp * cq, huA⟩) * p₀.map (IsLocalRing.residue A)) *
        q₀.map (IsLocalRing.residue A) := by
    rw [heqA, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, mul_assoc]
  have hdeg_sum : p₀.natDegree + q₀.natDegree = f.natDegree := by
    have h1 := congrArg Polynomial.natDegree hprod_eq
    rw [hf.natDegree_map, Polynomial.natDegree_C_mul (mul_ne_zero hcp0 hcq0),
      Polynomial.natDegree_map_eq_of_injective hsub_inj,
      Polynomial.natDegree_mul (fun h0 ↦ hp₀_ne (by simp [h0]))
        (fun h0 ↦ hq₀_ne (by simp [h0]))] at h1
    exact h1.symm
  have hu_res_ne : IsLocalRing.residue A ⟨cp * cq, huA⟩ ≠ 0 :=
    (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr hu_unit
  have hbar_sum : (p₀.map (IsLocalRing.residue A)).natDegree +
      (q₀.map (IsLocalRing.residue A)).natDegree = f.natDegree := by
    have h1 := congrArg Polynomial.natDegree hfac_res
    rw [hf.natDegree_map, Polynomial.natDegree_mul
      (mul_ne_zero (Polynomial.C_ne_zero.mpr hu_res_ne) hp₀_ne) hq₀_ne,
      Polynomial.natDegree_C_mul hu_res_ne] at h1
    exact h1.symm
  have hp_le : (p₀.map (IsLocalRing.residue A)).natDegree ≤ p₀.natDegree :=
    Polynomial.natDegree_map_le
  have hq_le : (q₀.map (IsLocalRing.residue A)).natDegree ≤ q₀.natDegree :=
    Polynomial.natDegree_map_le
  rcases hirr.isUnit_or_isUnit hfac_res with hup | huq
  · left
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hup
    rw [Polynomial.natDegree_C_mul hu_res_ne] at h0
    have hp0_deg : pPoly.natDegree = 0 := by
      rw [hp_eq, Polynomial.natDegree_C_mul hcp0,
        Polynomial.natDegree_map_eq_of_injective hsub_inj]
      omega
    exact Polynomial.isUnit_iff_degree_eq_zero.mpr
      ((Polynomial.degree_eq_iff_natDegree_eq hp0).mpr hp0_deg)
  · right
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit huq
    have hq0_deg : qPoly.natDegree = 0 := by
      rw [hq_eq, Polynomial.natDegree_C_mul hcq0,
        Polynomial.natDegree_map_eq_of_injective hsub_inj]
      omega
    exact Polynomial.isUnit_iff_degree_eq_zero.mpr
      ((Polynomial.degree_eq_iff_natDegree_eq hq0).mpr hq0_deg)

end ValuationCompatibility

/-! ### 2. Functoriality and Ramification/Inertia Invariance of `Tilt` -/

namespace Tilt

section Functoriality

/-- Canonical `Fact (IsTopologicallyNilpotent (p : E))` witness for a perfectoid field `E` at `p`.
-/
theorem factTopNilpotentNatCast (p : ℕ) (E : Type*)
    [NontriviallyNormedField E] [IsUltrametricDist E] [CompleteSpace E] [IsPerfectoidField p E] :
    Fact (IsTopologicallyNilpotent (p : E)) :=
  ⟨by
    change Tendsto (fun n : ℕ ↦ (p : E) ^ n) atTop (𝓝 0)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [norm_pow] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (p : E))
        (IsPerfectoidField.norm_natCast_lt_one p E)⟩

attribute [local instance] factTopNilpotentNatCast

/-- Functorial ring homomorphism `Tilt p E →+* Tilt p E'` induced by a continuous ring homomorphism
`g : E →+* E'` between perfectoid fields at `p`. -/
def mapHom (p : ℕ) [Fact p.Prime] {E : Type u} {E' : Type v}
    [NontriviallyNormedField E] [IsUltrametricDist E] [CompleteSpace E] [IsPerfectoidField p E]
    [NontriviallyNormedField E'] [IsUltrametricDist E'] [CompleteSpace E']
    [IsPerfectoidField p E'] (g : E →+* E') (hg : Continuous g) :
    Tilt p E →+* Tilt p E' :=
  have _instNilpE : Fact (IsTopologicallyNilpotent (p : E)) := factTopNilpotentNatCast p E
  have _instNilpE' : Fact (IsTopologicallyNilpotent (p : E')) := factTopNilpotentNatCast p E'
  { toFun := fun x ↦ ⟨uniformTilt.map (p := p) g hg x.val⟩
    map_one' := Tilt.ext <| by
      rw [val_one, val_one]
      exact map_one (uniformTilt.map (p := p) g hg)
    map_mul' := fun x y ↦ Tilt.ext <| by
      rw [val_mul, val_mul]
      exact map_mul (uniformTilt.map (p := p) g hg) x.val y.val
    map_zero' := Tilt.ext <| by
      rw [val_zero, val_zero]
      exact map_zero (uniformTilt.map (p := p) g hg)
    map_add' := fun x y ↦ Tilt.ext <| by
      rw [val_add, val_add]
      exact map_add (uniformTilt.map (p := p) g hg) x.val y.val }

/-- Coordinatewise action of `Tilt.mapHom`. -/
theorem coeff_mapHom (p : ℕ) [Fact p.Prime] {E : Type u} {E' : Type v}
    [NontriviallyNormedField E] [IsUltrametricDist E] [CompleteSpace E] [IsPerfectoidField p E]
    [NontriviallyNormedField E'] [IsUltrametricDist E'] [CompleteSpace E']
    [IsPerfectoidField p E'] (g : E →+* E') (hg : Continuous g) (x : Tilt p E) (n : ℕ) :
    let _instNilpE : Fact (IsTopologicallyNilpotent (p : E)) := factTopNilpotentNatCast p E
    let _instNilpE' : Fact (IsTopologicallyNilpotent (p : E')) := factTopNilpotentNatCast p E'
    uniformTilt.coeff p E' n (mapHom p g hg x).val = g (uniformTilt.coeff p E n x.val) :=
  uniformTilt.coeff_map g hg x.val n

/-- Compatibility of `Tilt.mapHom` with `Tilt.sharp`. -/
theorem sharp_mapHom (p : ℕ) [Fact p.Prime] {E : Type u} {E' : Type v}
    [NontriviallyNormedField E] [IsUltrametricDist E] [CompleteSpace E] [IsPerfectoidField p E]
    [NontriviallyNormedField E'] [IsUltrametricDist E'] [CompleteSpace E']
    [IsPerfectoidField p E'] (g : E →+* E') (hg : Continuous g) (x : Tilt p E) :
    sharp (mapHom p g hg x) = g (sharp x) := by
  rw [sharp_apply, sharp_apply]
  exact coeff_mapHom p g hg x 0

/-- Identity law for `Tilt.mapHom`. -/
theorem mapHom_id (p : ℕ) [Fact p.Prime] (E : Type u)
    [NontriviallyNormedField E] [IsUltrametricDist E] [CompleteSpace E] [IsPerfectoidField p E] :
    mapHom p (RingHom.id E) continuous_id = RingHom.id (Tilt p E) := by
  ext x n
  rw [coeff_mapHom, RingHom.id_apply, RingHom.id_apply]

/-- Composition law for `Tilt.mapHom`. -/
theorem mapHom_comp (p : ℕ) [Fact p.Prime] {E E' E'' : Type*}
    [NontriviallyNormedField E] [IsUltrametricDist E] [CompleteSpace E] [IsPerfectoidField p E]
    [NontriviallyNormedField E'] [IsUltrametricDist E'] [CompleteSpace E']
    [IsPerfectoidField p E'] [NontriviallyNormedField E''] [IsUltrametricDist E'']
    [CompleteSpace E''] [IsPerfectoidField p E'']
    (g₁ : E →+* E') (hg₁ : Continuous g₁) (g₂ : E' →+* E'') (hg₂ : Continuous g₂) :
    mapHom p (g₂.comp g₁) (hg₂.comp hg₁) = (mapHom p g₂ hg₂).comp (mapHom p g₁ hg₁) := by
  ext x n
  rw [RingHom.comp_apply, coeff_mapHom, coeff_mapHom, coeff_mapHom, RingHom.comp_apply]

/-- An isometric continuous ring homomorphism `g : E →+* E'` induces an isometric homomorphism
`Tilt.mapHom p g hg` on tilts. -/
theorem norm_mapHom_of_isometry (p : ℕ) [Fact p.Prime] {E : Type u} {E' : Type v}
    [NontriviallyNormedField E] [IsUltrametricDist E] [CompleteSpace E] [IsPerfectoidField p E]
    [NontriviallyNormedField E'] [IsUltrametricDist E'] [CompleteSpace E']
    [IsPerfectoidField p E'] (g : E →+* E') (hg : Continuous g)
    (hiso : ∀ x : E, ‖g x‖ = ‖x‖) (x : Tilt p E) :
    ‖mapHom p g hg x‖ = ‖x‖ := by
  rw [norm_eq_norm_sharp, sharp_mapHom, hiso, ← norm_eq_norm_sharp]

/-- Pullback of `valuationSubring` along an isometric `Tilt.mapHom`. -/
theorem comap_valuationSubring_mapHom_of_isometry (p : ℕ) [Fact p.Prime] {E : Type u}
    {E' : Type v} [NontriviallyNormedField E] [IsUltrametricDist E] [CompleteSpace E]
    [IsPerfectoidField p E] [NontriviallyNormedField E'] [IsUltrametricDist E']
    [CompleteSpace E'] [IsPerfectoidField p E'] (g : E →+* E') (hg : Continuous g)
    (hiso : ∀ x : E, ‖g x‖ = ‖x‖) :
    (valuationSubring (Tilt p E')).comap (mapHom p g hg) = valuationSubring (Tilt p E) := by
  ext x
  rw [ValuationSubring.mem_comap, mem_valuationSubring_iff, mem_valuationSubring_iff,
    norm_mapHom_of_isometry p g hg hiso]

/-- Canonical isometric ring homomorphism `Tilt p E →+* Tilt p E'` induced by a `NormedAlgebra E E'`
structure between perfectoid fields. -/
def mapAlgebra (p : ℕ) [Fact p.Prime] (E : Type u) (E' : Type v)
    [NontriviallyNormedField E] [IsUltrametricDist E] [CompleteSpace E] [IsPerfectoidField p E]
    [NontriviallyNormedField E'] [IsUltrametricDist E'] [CompleteSpace E']
    [IsPerfectoidField p E'] [NormedAlgebra E E'] :
    Tilt p E →+* Tilt p E' :=
  mapHom p (algebraMap E E') (continuous_algebraMap E E')

/-- Unfolding equation for `Tilt.mapAlgebra` in terms of `Tilt.mapHom`. -/
theorem mapAlgebra_def (p : ℕ) [Fact p.Prime] (E : Type u) (E' : Type v)
    [NontriviallyNormedField E] [IsUltrametricDist E] [CompleteSpace E] [IsPerfectoidField p E]
    [NontriviallyNormedField E'] [IsUltrametricDist E'] [CompleteSpace E']
    [IsPerfectoidField p E'] [NormedAlgebra E E'] :
    mapAlgebra p E E' = mapHom p (algebraMap E E') (continuous_algebraMap E E') :=
  rfl

/-- Compatibility of `Tilt.mapAlgebra` with `Tilt.sharp`. -/
theorem sharp_mapAlgebra (p : ℕ) [Fact p.Prime] (E : Type u) (E' : Type v)
    [NontriviallyNormedField E] [IsUltrametricDist E] [CompleteSpace E] [IsPerfectoidField p E]
    [NontriviallyNormedField E'] [IsUltrametricDist E'] [CompleteSpace E']
    [IsPerfectoidField p E'] [NormedAlgebra E E'] (x : Tilt p E) :
    sharp (mapAlgebra p E E' x) = algebraMap E E' (sharp x) :=
  sharp_mapHom p (algebraMap E E') (continuous_algebraMap E E') x

/-- `Tilt.mapAlgebra` is norm-preserving. -/
theorem norm_mapAlgebra (p : ℕ) [Fact p.Prime] (E : Type u) (E' : Type v)
    [NontriviallyNormedField E] [IsUltrametricDist E] [CompleteSpace E] [IsPerfectoidField p E]
    [NontriviallyNormedField E'] [IsUltrametricDist E'] [CompleteSpace E']
    [IsPerfectoidField p E'] [NormedAlgebra E E'] (x : Tilt p E) :
    ‖mapAlgebra p E E' x‖ = ‖x‖ :=
  norm_mapHom_of_isometry p (algebraMap E E') (continuous_algebraMap E E') (norm_algebraMap' E') x

/-- Pullback of `valuationSubring` along `Tilt.mapAlgebra`. -/
theorem comap_valuationSubring_mapAlgebra (p : ℕ) [Fact p.Prime] (E : Type u) (E' : Type v)
    [NontriviallyNormedField E] [IsUltrametricDist E] [CompleteSpace E] [IsPerfectoidField p E]
    [NontriviallyNormedField E'] [IsUltrametricDist E'] [CompleteSpace E']
    [IsPerfectoidField p E'] [NormedAlgebra E E'] :
    (valuationSubring (Tilt p E')).comap (mapAlgebra p E E') = valuationSubring (Tilt p E) :=
  comap_valuationSubring_mapHom_of_isometry p (algebraMap E E') (continuous_algebraMap E E')
    (norm_algebraMap' E')

/-- Composition of `Tilt.mapAlgebra` across a scalar tower `E → E' → E''`. -/
theorem mapAlgebra_comp (p : ℕ) [Fact p.Prime] (E E' E'' : Type*)
    [NontriviallyNormedField E] [IsUltrametricDist E] [CompleteSpace E] [IsPerfectoidField p E]
    [NontriviallyNormedField E'] [IsUltrametricDist E'] [CompleteSpace E']
    [IsPerfectoidField p E'] [NontriviallyNormedField E''] [IsUltrametricDist E'']
    [CompleteSpace E''] [IsPerfectoidField p E'']
    [NormedAlgebra E E'] [NormedAlgebra E' E''] [NormedAlgebra E E'']
    [IsScalarTower E E' E''] :
    (mapAlgebra p E' E'').comp (mapAlgebra p E E') = mapAlgebra p E E'' := by
  have heq : (algebraMap E' E'').comp (algebraMap E E') = algebraMap E E'' :=
    (IsScalarTower.algebraMap_eq E E' E'').symm
  dsimp only [mapAlgebra]
  rw [← mapHom_comp p (algebraMap E E') (continuous_algebraMap E E') (algebraMap E' E'')
    (continuous_algebraMap E' E'')]
  ext x n
  rw [coeff_mapHom, coeff_mapHom, heq]

/-- Preservation of `ValuationSubring.extRamificationIndex` under tilting along `Tilt.mapAlgebra`.
-/
theorem extRamificationIndex_mapAlgebra_eq (p : ℕ) [Fact p.Prime] (E : Type u) (E' : Type v)
    [NontriviallyNormedField E] [IsUltrametricDist E] [CompleteSpace E] [IsPerfectoidField p E]
    [NontriviallyNormedField E'] [IsUltrametricDist E'] [CompleteSpace E']
    [IsPerfectoidField p E'] [NormedAlgebra E E'] :
    let _instAlgTilt : Algebra (Tilt p E) (Tilt p E') := (mapAlgebra p E E').toAlgebra
    ValuationSubring.extRamificationIndex (comap_valuationSubring_mapAlgebra p E E') =
      ValuationSubring.extRamificationIndex (valuationSubring_comap_algebraMap E E') := by
  dsimp only
  let _instAlgTilt : Algebra (Tilt p E) (Tilt p E') := (mapAlgebra p E E').toAlgebra
  let hEE' := valuationSubring_comap_algebraMap E E'
  let hTilt := comap_valuationSubring_mapAlgebra p E E'
  let isoE := valueGroupOrderIso p E
  let isoE' := valueGroupOrderIso p E'
  have hcomm : ∀ u : (valuationSubring (Tilt p E)).ValueGroupˣ,
      isoE' (ValuationSubring.mapValueGroupUnits hTilt u) =
        ValuationSubring.mapValueGroupUnits hEE' (isoE u) := by
    intro u
    obtain ⟨x, hx⟩ := ValuationSubring.exists_units_valuation_eq (valuationSubring (Tilt p E)) u
    subst hx
    apply Units.ext
    have hx_ne : (valuationSubring (Tilt p E)).valuation (x : Tilt p E) ≠ 0 :=
      (valuationSubring (Tilt p E)).valuation.ne_zero_iff.mpr x.ne_zero
    have hsharp_ne : (valuationSubring E).valuation (sharp (x : Tilt p E)) ≠ 0 := by
      rw [Valuation.ne_zero_iff]
      exact fun h0 ↦ x.ne_zero (sharp_eq_zero_iff.mp h0)
    have hmap_ne :
        (valuationSubring (Tilt p E')).valuation (mapAlgebra p E E' (x : Tilt p E)) ≠ 0 :=
      (valuationSubring (Tilt p E')).valuation.ne_zero_iff.mpr
        ((map_ne_zero (mapAlgebra p E E')).mpr x.ne_zero)
    have hisoE_eq :
        isoE (Units.mk0 ((valuationSubring (Tilt p E)).valuation (x : Tilt p E)) hx_ne) =
          Units.mk0 ((valuationSubring E).valuation (sharp (x : Tilt p E))) hsharp_ne :=
      Units.ext (coe_valueGroupOrderIso_apply p E hx_ne)
    rw [ValuationSubring.mapValueGroupUnits_mk0 hTilt hx_ne, hisoE_eq,
      ValuationSubring.coe_mapValueGroupUnits_mk0 hEE' hsharp_ne]
    change (isoE' (Units.mk0
      ((valuationSubring (Tilt p E')).valuation (mapAlgebra p E E' (x : Tilt p E))) hmap_ne) :
        (valuationSubring E').ValueGroup) = _
    rw [coe_valueGroupOrderIso_apply p E' hmap_ne, sharp_mapAlgebra]
  have hsub : (ValuationSubring.mapValueGroupUnits hTilt).range =
      (ValuationSubring.mapValueGroupUnits hEE').range.comap isoE'.toMonoidHom := by
    ext v
    rw [Subgroup.mem_comap, MonoidHom.mem_range, MonoidHom.mem_range]
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨isoE u, (hcomm u).symm⟩
    · rintro ⟨w, hw⟩
      refine ⟨isoE.symm w, isoE'.injective ?_⟩
      change isoE' (ValuationSubring.mapValueGroupUnits hTilt (isoE.symm w)) = isoE' v
      rw [hcomm (isoE.symm w), isoE.apply_symm_apply]
      exact hw
  rw [ValuationSubring.extRamificationIndex_def, ValuationSubring.extRamificationIndex_def, hsub]
  exact Subgroup.index_comap_of_surjective (ValuationSubring.mapValueGroupUnits hEE').range
    isoE'.surjective

/-- Preservation of `ValuationSubring.inertiaDegree` under tilting along `Tilt.mapAlgebra`. -/
theorem inertiaDegree_mapAlgebra_eq (p : ℕ) [Fact p.Prime] (E : Type u) (E' : Type v)
    [NontriviallyNormedField E] [IsUltrametricDist E] [CompleteSpace E] [IsPerfectoidField p E]
    [NontriviallyNormedField E'] [IsUltrametricDist E'] [CompleteSpace E']
    [IsPerfectoidField p E'] [NormedAlgebra E E'] :
    let _instAlgTilt : Algebra (Tilt p E) (Tilt p E') := (mapAlgebra p E E').toAlgebra
    ValuationSubring.inertiaDegree (comap_valuationSubring_mapAlgebra p E E') =
      ValuationSubring.inertiaDegree (valuationSubring_comap_algebraMap E E') := by
  dsimp only
  let _instAlgTilt : Algebra (Tilt p E) (Tilt p E') := (mapAlgebra p E E').toAlgebra
  let hEE' := valuationSubring_comap_algebraMap E E'
  let hTilt := comap_valuationSubring_mapAlgebra p E E'
  let _instResTilt : Algebra (ResidueField (valuationSubring (Tilt p E)))
      (ResidueField (valuationSubring (Tilt p E'))) :=
    (ValuationSubring.residueFieldMap hTilt).toAlgebra
  let _instResBase : Algebra (ResidueField (valuationSubring E))
      (ResidueField (valuationSubring E')) :=
    (ValuationSubring.residueFieldMap hEE').toAlgebra
  let eE := residueFieldEquiv p E
  let eE' := residueFieldEquiv p E'
  have hcomm : (algebraMap (ResidueField (valuationSubring E))
        (ResidueField (valuationSubring E'))).comp eE.toRingHom =
      eE'.toRingHom.comp (algebraMap (ResidueField (valuationSubring (Tilt p E)))
        (ResidueField (valuationSubring (Tilt p E')))) := by
    ext r
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective r
    have hxE : sharp (x : Tilt p E) ∈ valuationSubring E := by
      rw [mem_valuationSubring_iff, ← norm_eq_norm_sharp]
      exact mem_valuationSubring_iff.mp x.2
    change ValuationSubring.residueFieldMap hEE' (eE (IsLocalRing.residue _ x)) =
      eE' (ValuationSubring.residueFieldMap hTilt (IsLocalRing.residue _ x))
    rw [residueFieldEquiv_residue p E x hxE, ValuationSubring.residueFieldMap_residue,
      ValuationSubring.residueFieldMap_residue]
    have hxE' :
        sharp ((ValuationSubring.restrictAlgebraMap hTilt x : valuationSubring (Tilt p E')) :
          Tilt p E') ∈ valuationSubring E' := by
      rw [mem_valuationSubring_iff, ← norm_eq_norm_sharp]
      exact mem_valuationSubring_iff.mp (ValuationSubring.restrictAlgebraMap hTilt x).2
    rw [residueFieldEquiv_residue p E' (ValuationSubring.restrictAlgebraMap hTilt x) hxE']
    congr 1
    apply Subtype.ext
    change algebraMap E E' (sharp (x : Tilt p E)) = sharp (mapAlgebra p E E' (x : Tilt p E))
    exact (sharp_mapAlgebra p E E' (x : Tilt p E)).symm
  exact Algebra.finrank_eq_of_equiv_equiv eE eE' hcomm

/-- If `E' / E` has Henselian defect `1` and `[Tilt p E' : Tilt p E] ≤ [E' : E]`, then the
fundamental inequality and `e`/`f` invariance force `[Tilt p E' : Tilt p E] = [E' : E]` and
Henselian defect `1` on tilts. -/
theorem finrank_and_henselianDefect_of_finrank_le (p : ℕ) [Fact p.Prime] (E : Type u)
    (E' : Type v) [NontriviallyNormedField E] [IsUltrametricDist E] [CompleteSpace E]
    [IsPerfectoidField p E] [NontriviallyNormedField E'] [IsUltrametricDist E']
    [CompleteSpace E'] [IsPerfectoidField p E'] [NormedAlgebra E E'] [FiniteDimensional E E']
    (hdef : ValuationSubring.henselianDefect (valuationSubring_comap_algebraMap E E') = 1) :
    let _instAlgTilt : Algebra (Tilt p E) (Tilt p E') := (mapAlgebra p E E').toAlgebra
    ∀ [FiniteDimensional (Tilt p E) (Tilt p E')],
      Module.finrank (Tilt p E) (Tilt p E') ≤ Module.finrank E E' →
        Module.finrank (Tilt p E) (Tilt p E') = Module.finrank E E' ∧
          ValuationSubring.henselianDefect (comap_valuationSubring_mapAlgebra p E E') = 1 := by
  dsimp only
  let _instAlgTilt : Algebra (Tilt p E) (Tilt p E') := (mapAlgebra p E E').toAlgebra
  intro _instFinTilt hle
  have _instHensE : HenselianLocalRing (valuationSubring E) := henselianLocalRing_valuationSubring E
  have _instHensTilt : HenselianLocalRing (valuationSubring (Tilt p E)) :=
    henselianLocalRing_valuationSubring (Tilt p E)
  let hEE' := valuationSubring_comap_algebraMap E E'
  let hTilt := comap_valuationSubring_mapAlgebra p E E'
  have hostE := ValuationSubring.finrank_eq_henselianDefect_mul hEE'
  rw [hdef, one_mul] at hostE
  have hef_eq : ValuationSubring.extRamificationIndex hTilt *
      ValuationSubring.inertiaDegree hTilt = Module.finrank E E' := by
    rw [extRamificationIndex_mapAlgebra_eq p E E', inertiaDegree_mapAlgebra_eq p E E', ← hostE]
  have hge : Module.finrank E E' ≤ Module.finrank (Tilt p E) (Tilt p E') := by
    rw [← hef_eq]
    exact ValuationSubring.extRamificationIndex_mul_inertiaDegree_le_finrank hTilt
  have hfin_eq : Module.finrank (Tilt p E) (Tilt p E') = Module.finrank E E' :=
    le_antisymm hle hge
  refine ⟨hfin_eq, ?_⟩
  have hostTilt := ValuationSubring.finrank_eq_henselianDefect_mul hTilt
  rw [mul_assoc, hef_eq, hfin_eq] at hostTilt
  have hpos : 0 < Module.finrank E E' := Module.finrank_pos
  exact Nat.eq_of_mul_eq_mul_right hpos (by rw [one_mul, ← hostTilt])

end Functoriality

end Tilt

/-! ### 3. Ultrametric Approximation Bounds and Contraction Spanning -/

section ContractionSpanning

attribute [local instance] Tilt.factTopNilpotentNatCast

/-- Every element of norm `≤ 1` in a perfectoid field at `p` is approximated within `‖(p : E)‖` by
a `p`-th power of norm `≤ 1`. -/
theorem exists_norm_sub_pow_le_natCast (p : ℕ) [Fact p.Prime] (E : Type*)
    [NontriviallyNormedField E] [IsUltrametricDist E] [CompleteSpace E] [IsPerfectoidField p E]
    {a : E} (ha : ‖a‖ ≤ 1) :
    ∃ b : E, ‖b‖ ≤ 1 ∧ ‖a - b ^ p‖ ≤ ‖(p : E)‖ := by
  obtain ⟨y, hy⟩ := IsPerfectoidTateRing.exists_natCast_dvd_sub_pow (p := p)
    (⟨a, mem_powerBoundedSubring.mpr (isPowerBounded_iff_norm_le_one.mpr ha)⟩ :
      powerBoundedSubring E)
  have hy_norm : ‖(y : E)‖ ≤ 1 :=
    isPowerBounded_iff_norm_le_one.mp (mem_powerBoundedSubring.mp y.2)
  have hdvd : ‖a - (y : E) ^ p‖ ≤ ‖(p : E)‖ := by
    simpa using powerBoundedSubring.dvd_iff_norm_le.mp hy
  exact ⟨(y : E), hy_norm, hdvd⟩

private theorem norm_add_pow_sub_pow_add_pow_le_natCast (p : ℕ) [hp : Fact p.Prime] {E' : Type*}
    [NormedField E'] [IsUltrametricDist E'] {y₁ y₂ : E'} (hy₁ : ‖y₁‖ ≤ 1) (hy₂ : ‖y₂‖ ≤ 1) :
    ‖(y₁ + y₂) ^ p - (y₁ ^ p + y₂ ^ p)‖ ≤ ‖(p : E')‖ := by
  have h1 : (y₁ + y₂) ^ p - (y₁ ^ p + y₂ ^ p) =
      (p : E') * ∑ j ∈ Finset.Ioo 0 p, y₁ ^ j * y₂ ^ (p - j) * ((p.choose j / p : ℕ) : E') := by
    rw [add_pow_prime_eq' hp.out]
    ring
  rw [h1, norm_mul]
  have hsum_le : ‖∑ j ∈ Finset.Ioo 0 p, y₁ ^ j * y₂ ^ (p - j) * ((p.choose j / p : ℕ) : E')‖ ≤
      1 := by
    classical
    induction (Finset.Ioo 0 p) using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, norm_zero]
      exact zero_le_one
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ih)
      rw [norm_mul, norm_mul, norm_pow, norm_pow]
      have hnat : ‖((p.choose j / p : ℕ) : E')‖ ≤ 1 :=
        (isUltrametricDist_iff_forall_norm_natCast_le_one.mp inferInstance) _
      have h12 : ‖y₁‖ ^ j * ‖y₂‖ ^ (p - j) ≤ 1 := by
        calc
          ‖y₁‖ ^ j * ‖y₂‖ ^ (p - j) ≤ 1 * 1 :=
            mul_le_mul (pow_le_one₀ (norm_nonneg _) hy₁)
              (pow_le_one₀ (norm_nonneg _) hy₂) (pow_nonneg (norm_nonneg _) _) zero_le_one
          _ = 1 := one_mul 1
      calc
        ‖y₁‖ ^ j * ‖y₂‖ ^ (p - j) * ‖((p.choose j / p : ℕ) : E')‖ ≤ 1 * 1 :=
          mul_le_mul h12 hnat (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
  calc
    ‖(p : E')‖ * ‖∑ j ∈ Finset.Ioo 0 p, y₁ ^ j * y₂ ^ (p - j) * ((p.choose j / p : ℕ) : E')‖ ≤
        ‖(p : E')‖ * 1 :=
      mul_le_mul_of_nonneg_left hsum_le (norm_nonneg _)
    _ = ‖(p : E')‖ := mul_one _

/-- If every summand `z i` (`i ∈ s`) is approximated within `‖(p : E')‖` by a `p`-th power of norm
`≤ 1`, then so is `∑ i ∈ s, z i`. -/
theorem exists_sum_pow_approx (p : ℕ) [Fact p.Prime] {E' : Type*}
    [NormedField E'] [IsUltrametricDist E'] {ι : Type*} (s : Finset ι) (z : ι → E')
    (hz : ∀ i ∈ s, ∃ y : E', ‖y‖ ≤ 1 ∧ ‖z i - y ^ p‖ ≤ ‖(p : E')‖) :
    ∃ y : E', ‖y‖ ≤ 1 ∧ ‖(∑ i ∈ s, z i) - y ^ p‖ ≤ ‖(p : E')‖ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, ?_, ?_⟩
    · rw [norm_zero]
      exact zero_le_one
    · rw [Finset.sum_empty, zero_pow (Fact.out : p.Prime).ne_zero, sub_self, norm_zero]
      exact norm_nonneg _
  | @insert a s ha ih =>
    obtain ⟨y₁, hy₁_le, hy₁_diff⟩ := hz a (Finset.mem_insert_self a s)
    obtain ⟨y₂, hy₂_le, hy₂_diff⟩ := ih (fun i hi ↦ hz i (Finset.mem_insert_of_mem hi))
    refine ⟨y₁ + y₂, (IsUltrametricDist.norm_add_le_max y₁ y₂).trans (max_le hy₁_le hy₂_le), ?_⟩
    rw [Finset.sum_insert ha]
    have hsplit : (z a + ∑ i ∈ s, z i) - (y₁ + y₂) ^ p =
        ((z a - y₁ ^ p) + ((∑ i ∈ s, z i) - y₂ ^ p)) - ((y₁ + y₂) ^ p - (y₁ ^ p + y₂ ^ p)) := by
      ring
    rw [hsplit, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hy₁_diff hy₂_diff)
    · rw [norm_neg]
      exact norm_add_pow_sub_pow_add_pow_le_natCast p hy₁_le hy₂_le

/-- Every element `a` of norm `≤ 1` in a perfectoid field `K` at `p` lifts modulo `p` to an element
`u : Tilt p K` of norm `≤ 1` satisfying `‖Tilt.sharp u - a‖ ≤ ‖(p : K)‖`. -/
theorem exists_tilt_sharp_approx (p : ℕ) [Fact p.Prime] (K : Type*)
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsPerfectoidField p K]
    {a : K} (ha : ‖a‖ ≤ 1) :
    ∃ u : Tilt p K, ‖u‖ ≤ 1 ∧ ‖Tilt.sharp u - a‖ ≤ ‖(p : K)‖ := by
  let aPB : powerBoundedSubring K :=
    ⟨a, mem_powerBoundedSubring.mpr (isPowerBounded_iff_norm_le_one.mpr ha)⟩
  have hsurj := uniformTilt.sharpQuot_surjective (p := p) (B := K)
    (Ideal.span {(p : powerBoundedSubring K)}) (Ideal.mem_span_singleton_self _)
  obtain ⟨uPB, huPB⟩ := hsurj (Ideal.Quotient.mk _ aPB)
  rw [uniformTilt.sharpQuot_apply, Ideal.Quotient.eq, Ideal.mem_span_singleton] at huPB
  have hdiff : ‖uniformTilt.coeff p K 0 uPB.1 - a‖ ≤ ‖(p : K)‖ := by
    have hle := powerBoundedSubring.dvd_iff_norm_le.mp huPB
    simpa [uniformTilt.coe_plusSharp, aPB] using hle
  have hu_le : ‖(⟨uPB.1⟩ : Tilt p K)‖ ≤ 1 := by
    rw [Tilt.norm_eq_norm_sharp, Tilt.sharp_apply]
    exact isPowerBounded_iff_norm_le_one.mp
      (mem_powerBoundedSubring.mp (uniformTilt.mem_plusSubring_iff_coeff_zero.mp uPB.2))
  refine ⟨⟨uPB.1⟩, hu_le, ?_⟩
  rw [Tilt.sharp_apply]
  exact hdiff

/-- Additivity of `Tilt.sharp` modulo `p` on elements of norm `≤ 1`. -/
theorem norm_sharp_add_sub_le_natCast (p : ℕ) [Fact p.Prime] (K : Type*)
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsPerfectoidField p K]
    {x y : Tilt p K} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖Tilt.sharp (x + y) - (Tilt.sharp x + Tilt.sharp y)‖ ≤ ‖(p : K)‖ := by
  have hxPB : uniformTilt.coeff p K 0 x.val ∈ powerBoundedSubring K := by
    rw [mem_powerBoundedSubring, isPowerBounded_iff_norm_le_one, ← Tilt.sharp_apply,
      ← Tilt.norm_eq_norm_sharp]
    exact hx
  have hyPB : uniformTilt.coeff p K 0 y.val ∈ powerBoundedSubring K := by
    rw [mem_powerBoundedSubring, isPowerBounded_iff_norm_le_one, ← Tilt.sharp_apply,
      ← Tilt.norm_eq_norm_sharp]
    exact hy
  obtain ⟨δ, hδ, heq⟩ := uniformTilt.coeff_add_sub_mem hxPB hyPB 0
  have hδ_le : ‖δ‖ ≤ 1 := isPowerBounded_iff_norm_le_one.mp (mem_powerBoundedSubring.mp hδ)
  have hrew : Tilt.sharp (x + y) - (Tilt.sharp x + Tilt.sharp y) = (p : K) * δ := by
    rw [Tilt.sharp_apply, Tilt.sharp_apply, Tilt.sharp_apply, Tilt.val_add, ← sub_sub]
    exact heq.symm
  rw [hrew, norm_mul]
  calc
    ‖(p : K)‖ * ‖δ‖ ≤ ‖(p : K)‖ * 1 := mul_le_mul_of_nonneg_left hδ_le (norm_nonneg _)
    _ = ‖(p : K)‖ := mul_one _

/-- Finite-sum additivity of `Tilt.sharp` modulo `p` on elements of norm `≤ 1`. -/
theorem norm_sharp_sum_sub_sum_sharp_le_natCast (p : ℕ) [Fact p.Prime] (K : Type*)
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsPerfectoidField p K]
    {ι : Type*} (s : Finset ι) (w : ι → Tilt p K) (hw : ∀ i ∈ s, ‖w i‖ ≤ 1) :
    ‖(∑ i ∈ s, w i)‖ ≤ 1 ∧
      ‖Tilt.sharp (∑ i ∈ s, w i) - ∑ i ∈ s, Tilt.sharp (w i)‖ ≤ ‖(p : K)‖ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simp, ?_⟩
    rw [Finset.sum_empty, Finset.sum_empty, map_zero, sub_self, norm_zero]
    exact norm_nonneg _
  | @insert a s ha ih =>
    obtain ⟨hsum_le, hsum_diff⟩ := ih (fun i hi ↦ hw i (Finset.mem_insert_of_mem hi))
    have hwa : ‖w a‖ ≤ 1 := hw a (Finset.mem_insert_self a s)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    refine ⟨(IsUltrametricDist.norm_add_le_max _ _).trans (max_le hwa hsum_le), ?_⟩
    have hadd := norm_sharp_add_sub_le_natCast p K hwa hsum_le
    have hsplit :
        Tilt.sharp (w a + ∑ i ∈ s, w i) - (Tilt.sharp (w a) + ∑ i ∈ s, Tilt.sharp (w i)) =
          (Tilt.sharp (w a + ∑ i ∈ s, w i) - (Tilt.sharp (w a) + Tilt.sharp (∑ i ∈ s, w i))) +
            (Tilt.sharp (∑ i ∈ s, w i) - ∑ i ∈ s, Tilt.sharp (w i)) := by
      ring
    rw [hsplit]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hadd hsum_diff)

/-- Ultrametric Lipschitz bound `‖x ^ k - y ^ k‖ ≤ ‖x - y‖` on the closed unit ball. -/
theorem norm_pow_sub_pow_le_of_norm_le_one {K : Type*} [NormedField K]
    [IsUltrametricDist K] {x y : K} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (k : ℕ) :
    ‖x ^ k - y ^ k‖ ≤ ‖x - y‖ := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, sub_self, norm_zero]
    exact norm_nonneg _
  | succ m ih =>
    have hsplit : x ^ (m + 1) - y ^ (m + 1) = x ^ m * (x - y) + (x ^ m - y ^ m) * y := by
      rw [pow_succ, pow_succ]
      ring
    rw [hsplit]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul, norm_pow]
      calc
        ‖x‖ ^ m * ‖x - y‖ ≤ 1 * ‖x - y‖ :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hx) (norm_nonneg _)
        _ = ‖x - y‖ := one_mul _
    · rw [norm_mul]
      calc
        ‖x ^ m - y ^ m‖ * ‖y‖ ≤ ‖x - y‖ * 1 :=
          mul_le_mul ih hy (norm_nonneg _) (norm_nonneg _)
        _ = ‖x - y‖ := mul_one _

/-- **Ultrametric contraction spanning**: if `F` is a complete ultrametric nontrivially normed field
and every element `x : F'` of norm `≤ 1` decomposes as `∑ i, c i • v i + ρ • x'` with bounded
coefficients `‖c i‖ ≤ C_bound`, `‖x'‖ ≤ 1`, and `0 < ‖ρ‖ < 1`, then `v` spans `F'` over `F` and
`Module.finrank F F' ≤ n`. -/
theorem finiteDimensional_and_finrank_le_of_contraction
    {F : Type u} {F' : Type v} [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F]
    [NontriviallyNormedField F'] [IsUltrametricDist F'] [NormedAlgebra F F']
    {n : ℕ} (v : Fin n → F') {ρ : F} (hρ_pos : 0 < ‖ρ‖) (hρ_lt : ‖ρ‖ < 1)
    {C_bound : ℝ} (hC_pos : 0 < C_bound)
    (hstep : ∀ x : F', ‖x‖ ≤ 1 →
      ∃ (c : Fin n → F) (x' : F'), (∀ i, ‖c i‖ ≤ C_bound) ∧ ‖x'‖ ≤ 1 ∧
        x = ∑ i : Fin n, c i • v i + ρ • x') :
    FiniteDimensional F F' ∧ Module.finrank F F' ≤ n := by
  have hspan_unit : ∀ x₀ : F', ‖x₀‖ ≤ 1 → ∃ d : Fin n → F, x₀ = ∑ i : Fin n, d i • v i := by
    intro x₀ hx₀
    let stepPair : {z : F' // ‖z‖ ≤ 1} → (Fin n → F) × {z : F' // ‖z‖ ≤ 1} := fun z ↦
      let h := hstep z.1 z.2
      (h.choose, ⟨h.choose_spec.choose, h.choose_spec.choose_spec.2.1⟩)
    have hpair_bound : ∀ z : {z : F' // ‖z‖ ≤ 1}, ∀ i : Fin n, ‖(stepPair z).1 i‖ ≤ C_bound :=
      fun z i ↦ (hstep z.1 z.2).choose_spec.choose_spec.1 i
    have hpair_eq : ∀ z : {z : F' // ‖z‖ ≤ 1},
        z.1 = ∑ i : Fin n, (stepPair z).1 i • v i + ρ • ((stepPair z).2).1 :=
      fun z ↦ (hstep z.1 z.2).choose_spec.choose_spec.2.2
    let remSeq : ℕ → {z : F' // ‖z‖ ≤ 1} := fun m ↦
      Nat.recOn m ⟨x₀, hx₀⟩ fun _ prev ↦ (stepPair prev).2
    let coeffSeq : ℕ → Fin n → F := fun m ↦ (stepPair (remSeq m)).1
    have htel : ∀ m : ℕ,
        x₀ = ∑ i : Fin n, (∑ k ∈ Finset.range m, ρ ^ k * coeffSeq k i) • v i +
          (ρ ^ m) • (remSeq m).1 := by
      intro m
      induction m with
      | zero =>
        simp [remSeq]
      | succ m ih =>
        have hstep_m : (remSeq m).1 =
            ∑ i : Fin n, coeffSeq m i • v i + ρ • (remSeq (m + 1)).1 :=
          hpair_eq (remSeq m)
        rw [ih, hstep_m, smul_add, Finset.smul_sum, ← add_assoc, ← Finset.sum_add_distrib]
        congr 1
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_range_succ, add_smul, smul_smul]
        · rw [smul_smul, pow_succ]
    let partSum : Fin n → ℕ → F := fun i m ↦ ∑ k ∈ Finset.range m, ρ ^ k * coeffSeq k i
    have hterm_tendsto : ∀ i : Fin n, Tendsto (fun k ↦ ‖ρ ^ k * coeffSeq k i‖) atTop (𝓝 0) := by
      intro i
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε hC_pos) hρ_lt
      refine ⟨N, fun k hk ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_mul, norm_pow]
      calc
        ‖ρ‖ ^ k * ‖coeffSeq k i‖ ≤ ‖ρ‖ ^ N * C_bound :=
          mul_le_mul (pow_le_pow_of_le_one hρ_pos.le hρ_lt.le hk) (hpair_bound (remSeq k) i)
            (norm_nonneg _) (pow_nonneg hρ_pos.le N)
        _ < (ε / C_bound) * C_bound := mul_lt_mul_of_pos_right hN hC_pos
        _ = ε := div_mul_cancel₀ ε hC_pos.ne'
    have hpart_cauchy : ∀ i : Fin n, CauchySeq (partSum i) := by
      intro i
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hterm_tendsto i) ε hε
      have hterm_lt : ∀ k ≥ N, ‖ρ ^ k * coeffSeq k i‖ < ε := by
        intro k hk
        have hd := hN k hk
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hd
      have hle_diff : ∀ m ≥ N, ∀ l ≥ m, dist (partSum i m) (partSum i l) < ε := by
        intro m hm l hml
        induction l, hml using Nat.le_induction with
        | base =>
          rw [dist_self]
          exact hε
        | succ k hmk ih =>
          rw [dist_eq_norm] at ih ⊢
          have hsucc : partSum i m - partSum i (k + 1) =
              (partSum i m - partSum i k) - ρ ^ k * coeffSeq k i := by
            dsimp only [partSum]
            rw [Finset.sum_range_succ]
            ring
          rw [hsucc, sub_eq_add_neg]
          refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ih ?_)
          rw [norm_neg]
          exact hterm_lt k (hm.trans hmk)
      refine ⟨N, fun m hm l hl ↦ ?_⟩
      rcases le_total m l with hml | hlm
      · exact hle_diff m hm l hml
      · rw [dist_comm]
        exact hle_diff l hl m hlm
    let d : Fin n → F := fun i ↦ (cauchySeq_tendsto_of_complete (hpart_cauchy i)).choose
    have hd_tendsto : ∀ i : Fin n, Tendsto (partSum i) atTop (𝓝 (d i)) :=
      fun i ↦ (cauchySeq_tendsto_of_complete (hpart_cauchy i)).choose_spec
    have hsum_tendsto : Tendsto (fun m ↦ ∑ i : Fin n, partSum i m • v i) atTop
        (𝓝 (∑ i : Fin n, d i • v i)) := by
      classical
      induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
      | empty =>
        simpa only [Finset.sum_empty] using tendsto_const_nhds
      | @insert i s hi ih =>
        simpa only [Finset.sum_insert hi] using ((hd_tendsto i).smul_const (v i)).add ih
    have hrem_tendsto : Tendsto (fun m ↦ (ρ ^ m) • (remSeq m).1) atTop (𝓝 (0 : F')) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
        (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_pos.le hρ_lt)
      rw [norm_smul, norm_pow]
      calc
        ‖ρ‖ ^ m * ‖(remSeq m).1‖ ≤ ‖ρ‖ ^ m * 1 :=
          mul_le_mul_of_nonneg_left (remSeq m).2 (pow_nonneg hρ_pos.le m)
        _ = ‖ρ‖ ^ m := mul_one _
    have hrhs_tendsto : Tendsto
        (fun m ↦ ∑ i : Fin n, partSum i m • v i + (ρ ^ m) • (remSeq m).1) atTop
        (𝓝 (∑ i : Fin n, d i • v i)) := by
      simpa only [add_zero] using hsum_tendsto.add hrem_tendsto
    have hconst : Tendsto (fun _ : ℕ ↦ x₀) atTop (𝓝 x₀) := tendsto_const_nhds
    refine ⟨d, tendsto_nhds_unique hconst (hrhs_tendsto.congr fun m ↦ (htel m).symm)⟩
  have hspan_all : ∀ y : F', ∃ d : Fin n → F, y = ∑ i : Fin n, d i • v i := by
    intro y
    rcases eq_or_ne y 0 with rfl | hy0
    · refine ⟨0, ?_⟩
      simp
    · obtain ⟨s, hs⟩ := NormedField.exists_lt_norm F ‖y‖
      have hs_pos : 0 < ‖s‖ := (norm_pos_iff.mpr hy0).trans hs
      have hs0 : s ≠ 0 := norm_pos_iff.mp hs_pos
      have hx₀_le : ‖s⁻¹ • y‖ ≤ 1 := by
        rw [norm_smul, norm_inv]
        exact inv_mul_le_one_of_le₀ hs.le hs_pos.le
      obtain ⟨d₀, hd₀⟩ := hspan_unit (s⁻¹ • y) hx₀_le
      refine ⟨fun i ↦ s * d₀ i, ?_⟩
      have hy_eq : y = s • (s⁻¹ • y) := by
        rw [smul_smul, mul_inv_cancel₀ hs0, one_smul]
      rw [hy_eq, hd₀, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul]
  let linComb : (Fin n → F) →ₗ[F] F' :=
    { toFun := fun c ↦ ∑ i : Fin n, c i • v i
      map_add' := fun c₁ c₂ ↦ by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
  have hsurj : Function.Surjective linComb := fun y ↦ by
    obtain ⟨d, hd⟩ := hspan_all y
    exact ⟨d, hd.symm⟩
  have _instFin : FiniteDimensional F F' := Module.Finite.of_surjective linComb hsurj
  let bF' := Module.finBasis F F'
  let w : Fin (Module.finrank F F') → (Fin n → F) := fun j ↦ (hsurj (bF' j)).choose
  have hw_eq : ∀ j, linComb (w j) = bF' j := fun j ↦ (hsurj (bF' j)).choose_spec
  have hw_li : LinearIndependent F w := by
    rw [Fintype.linearIndependent_iff]
    intro g hg0
    have hmap0 := congrArg linComb hg0
    rw [map_sum, map_zero] at hmap0
    have hsum_b : ∑ j : Fin (Module.finrank F F'), g j • bF' j = 0 := by
      simpa only [map_smul, hw_eq] using hmap0
    exact Fintype.linearIndependent_iff.mp bF'.linearIndependent g hsum_b
  have hcard_le := hw_li.fintype_card_le_finrank
  rw [Fintype.card_fin, Module.finrank_fin_fun] at hcard_le
  exact ⟨_instFin, hcard_le⟩

/-- In any perfectoid field `E` at `p`, the norms of nonzero elements are dense in `(0, ∞)`. -/
theorem exists_norm_between_perfectoid (p : ℕ) [Fact p.Prime] (E : Type*)
    [NontriviallyNormedField E] [IsUltrametricDist E] [CompleteSpace E] [IsPerfectoidField p E]
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ t : E, a < ‖t‖ ∧ ‖t‖ < b := by
  have hba : 1 < b / a := (one_lt_div ha).mpr hab
  obtain ⟨η, hη1, hη_lt⟩ := IsPerfectoidField.exists_one_lt_norm_lt p (K := E) hba
  have hη_pos : 0 < ‖η‖ := zero_lt_one.trans hη1
  have hlog_pos : 0 < Real.log ‖η‖ := Real.log_pos hη1
  set k : ℤ := ⌊Real.log a / Real.log ‖η‖⌋ + 1
  have hk_gt : Real.log a / Real.log ‖η‖ < (k : ℝ) := by
    dsimp only [k]
    push_cast
    exact Int.lt_floor_add_one _
  have hk_le : (k : ℝ) ≤ Real.log a / Real.log ‖η‖ + 1 := by
    dsimp only [k]
    push_cast
    linarith [Int.floor_le (Real.log a / Real.log ‖η‖)]
  have hmul_gt : Real.log a < (k : ℝ) * Real.log ‖η‖ := (div_lt_iff₀ hlog_pos).mp hk_gt
  have hmul_lt : (k : ℝ) * Real.log ‖η‖ < Real.log b := by
    have hstep1 : (k : ℝ) * Real.log ‖η‖ ≤ Real.log a + Real.log ‖η‖ := by
      have hm := mul_le_mul_of_nonneg_right hk_le hlog_pos.le
      rwa [add_mul, div_mul_cancel₀ _ hlog_pos.ne', one_mul] at hm
    have hlog_ba : Real.log ‖η‖ < Real.log b - Real.log a := by
      rw [← Real.log_div (ha.trans hab).ne' ha.ne']
      exact Real.log_lt_log hη_pos hη_lt
    linarith
  refine ⟨η ^ k, ?_, ?_⟩
  · have hexp := Real.exp_lt_exp.mpr hmul_gt
    rwa [Real.exp_log ha, ← Real.log_zpow, Real.exp_log (zpow_pos hη_pos k), ← norm_zpow] at hexp
  · have hexp := Real.exp_lt_exp.mpr hmul_lt
    rwa [Real.exp_log (ha.trans hab), ← Real.log_zpow, Real.exp_log (zpow_pos hη_pos k),
      ← norm_zpow] at hexp

end ContractionSpanning

end PerfectoidField
