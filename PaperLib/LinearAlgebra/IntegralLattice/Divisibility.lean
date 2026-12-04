module

public import PaperLib.LinearAlgebra.IntegralLattice.Primitive
public import TauCeti.LinearAlgebra.IntegralLattice.Isometry.Reflection
public import TauCeti.LinearAlgebra.IntegralLattice.RankOne.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeA.Basic

import Mathlib.LinearAlgebra.RootSystem.OfBilinear
import TauCeti.LinearAlgebra.IntegralLattice.Discriminant.Operations
import TauCeti.LinearAlgebra.IntegralLattice.Index

/-!
# Vector Divisibility and Generalized Integral Reflections

For an integral symmetric lattice `L` in a rational vector space `V` and a vector `v : L`, the
*divisibility* `L.divisibility v : ℕ` generates the principal ideal `{B(v, x) : x ∈ L} ≤ ℤ`.
It divides `L.integralNorm v`, is invariant under lattice isometries, scales by `|n|` under `n • v`,
is positive for nonzero `v` in a nondegenerate lattice, and characterizes dual-carrier membership:
`(d : ℚ)⁻¹ • (v : V) ∈ L.dualCarrier ↔ d ∣ L.divisibility v`. For non-isotropic `v : L` with
`S := Submodule.span ℤ {v}` and `T := L.integralForm.orthogonal S`, the quotient `L ⧸ (S ⊔ T)` has
cardinality `(L.integralNorm v).natAbs / L.divisibility v`, yielding
`(L.divisibility v) ^ 2 * (L.restrict T).discriminant = (L.integralNorm v).natAbs * L.discriminant`
and `(L.divisibility v : ℤ) ^ 2 * (L.restrict T).determinant = L.integralNorm v * L.determinant`.

Whenever `L.integralNorm v ≠ 0` and `L.integralNorm v ∣ 2 * (L.divisibility v : ℤ)`, the reflection
`y ↦ y - (2 * L.form v y / L.form v v) • (v : V)` defines `vectorReflection v hv0 hdiv`
of determinant `-1`, generalizing `rootReflection`, with concrete `[Nontrivial]` witnesses on
`typeARootLattice 2`.

## Main declarations

* `TauCeti.IntegralLattice.divisibility`, `TauCeti.IntegralLattice.divisibility_def`,
  `TauCeti.IntegralLattice.dvd_divisibility_iff`,
  `TauCeti.IntegralLattice.exists_integralForm_eq_divisibility`,
  `TauCeti.IntegralLattice.div_smul_mem_dualCarrier_iff`,
  `TauCeti.IntegralLattice.addOrderOf_mk_inv_divisibility_smul`,
  `TauCeti.IntegralLattice.divisibility_dvd_discriminant`,
  `TauCeti.IntegralLattice.Isometry.divisibility_map`.
* `TauCeti.IntegralLattice.isNondegenerate_restrict_span_singleton`,
  `TauCeti.IntegralLattice.restrictSpanSingletonIsometryRankOne`,
  `TauCeti.IntegralLattice.relIndex_restrictFull_eq_natCard_quotient`,
  `TauCeti.IntegralLattice.natCard_quotient_sup_orthogonal_span_singleton`,
  `TauCeti.IntegralLattice.divisibility_sq_mul_discriminant_orthogonal`,
  `TauCeti.IntegralLattice.divisibility_sq_mul_determinant_orthogonal`.
* `TauCeti.IntegralLattice.vectorReflection`, `TauCeti.IntegralLattice.vectorReflection_apply`,
  `TauCeti.IntegralLattice.vectorReflection_carrierEquiv_apply`,
  `TauCeti.IntegralLattice.det_vectorReflection`,
  `TauCeti.IntegralLattice.vectorReflection_eq_rootReflection`.
* `TauCeti.IntegralLattice.typeATwoLongVector`,
  `TauCeti.IntegralLattice.typeATwoLongVectorReflection`,
  `TauCeti.IntegralLattice.typeATwoLongVectorReflection_spec`.
-/

public section

open Module TensorProduct

namespace TauCeti.IntegralLattice

universe u v

/-! ## Vector divisibility -/

section Divisibility

variable {V : Type u} [AddCommGroup V] [Module ℚ V]

/-- The divisibility `div_L(v) : ℕ` of a lattice vector `v : L`, defined as the unique nonnegative
generator of the ideal `{B(v, x) : x ∈ L} ≤ ℤ`. -/
@[expose]
noncomputable def divisibility (L : IntegralLattice V) (v : L) : ℕ :=
  (Submodule.IsPrincipal.generator (LinearMap.range (L.integralForm v))).natAbs

/-- Definitional expansion of `TauCeti.IntegralLattice.divisibility`. -/
theorem divisibility_def (L : IntegralLattice V) (v : L) :
    L.divisibility v =
      (Submodule.IsPrincipal.generator (LinearMap.range (L.integralForm v))).natAbs := rfl

private theorem span_divisibility_eq_range (L : IntegralLattice V) (v : L) :
    Ideal.span {(L.divisibility v : ℤ)} = LinearMap.range (L.integralForm v) := by
  have hgen := Submodule.IsPrincipal.span_singleton_generator (LinearMap.range (L.integralForm v))
  rw [← hgen, divisibility_def, Ideal.span_singleton_eq_span_singleton]
  exact (Int.associated_natAbs _).symm

/-- The divisibility `L.divisibility v` divides `L.integralForm v x` for every `x : L`. -/
theorem divisibility_dvd_integralForm (L : IntegralLattice V) (v x : L) :
    (L.divisibility v : ℤ) ∣ L.integralForm v x := by
  refine Ideal.mem_span_singleton.mp ?_
  rw [span_divisibility_eq_range]; exact LinearMap.mem_range_self _ x

/-- An integer `d` divides `L.divisibility v` if and only if `d` divides `L.integralForm v x` for
every `x : L`. -/
theorem int_dvd_divisibility_iff (L : IntegralLattice V) (v : L) (d : ℤ) :
    d ∣ (L.divisibility v : ℤ) ↔ ∀ x : L, d ∣ L.integralForm v x := by
  refine ⟨fun hd x ↦ hd.trans (L.divisibility_dvd_integralForm v x), fun h ↦ ?_⟩
  have hmem : (L.divisibility v : ℤ) ∈ LinearMap.range (L.integralForm v) := by
    rw [← span_divisibility_eq_range]; exact Ideal.subset_span rfl
  obtain ⟨x, hx⟩ := hmem
  exact hx ▸ h x

/-- A natural number `d` divides `L.divisibility v` if and only if `(d : ℤ)` divides
`L.integralForm v x` for every `x : L`. -/
theorem dvd_divisibility_iff (L : IntegralLattice V) (v : L) (d : ℕ) :
    d ∣ L.divisibility v ↔ ∀ x : L, (d : ℤ) ∣ L.integralForm v x := by
  rw [← Int.natCast_dvd_natCast, L.int_dvd_divisibility_iff v (d : ℤ)]

/-- There exists a lattice vector `x : L` with `L.integralForm v x = L.divisibility v`. -/
theorem exists_integralForm_eq_divisibility (L : IntegralLattice V) (v : L) :
    ∃ x : L, L.integralForm v x = (L.divisibility v : ℤ) := by
  change (L.divisibility v : ℤ) ∈ LinearMap.range (L.integralForm v)
  rw [← span_divisibility_eq_range]; exact Ideal.subset_span rfl

/-- The zero vector has divisibility `0`. -/
@[simp, grind =]
theorem divisibility_zero (L : IntegralLattice V) : L.divisibility 0 = 0 := by
  obtain ⟨x, hx⟩ := L.exists_integralForm_eq_divisibility 0
  simp only [map_zero, LinearMap.zero_apply] at hx
  exact Int.natCast_eq_zero.mp hx.symm

/-- Scaling a vector by an integer `n` multiplies its divisibility by `|n|`. -/
@[simp, grind =]
theorem divisibility_smul (L : IntegralLattice V) (n : ℤ) (v : L) :
    L.divisibility (n • v) = n.natAbs * L.divisibility v := by
  apply Nat.dvd_antisymm
  · obtain ⟨x, hx⟩ := L.exists_integralForm_eq_divisibility v
    have h1 : (L.divisibility (n • v) : ℤ) ∣ (n.natAbs * L.divisibility v : ℕ) := by
      have hdv := L.divisibility_dvd_integralForm (n • v) x
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hx] at hdv
      rw [Nat.cast_mul]
      exact hdv.trans (mul_dvd_mul_right (Int.dvd_natAbs.mpr dvd_rfl) _)
    exact Int.natCast_dvd_natCast.mp h1
  · rw [L.dvd_divisibility_iff]; intro x
    rw [Nat.cast_mul, map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact mul_dvd_mul (Int.natAbs_dvd.mpr dvd_rfl) (L.divisibility_dvd_integralForm v x)

/-- Negating a lattice vector preserves its divisibility. -/
@[simp, grind =]
theorem divisibility_neg (L : IntegralLattice V) (v : L) :
    L.divisibility (-v) = L.divisibility v := by
  simpa only [neg_smul, one_smul, Int.natAbs_neg, Int.natAbs_one, one_mul] using
    L.divisibility_smul (-1 : ℤ) v

/-- The divisibility of `v` divides its integral norm `L.integralNorm v`. -/
theorem divisibility_dvd_integralNorm (L : IntegralLattice V) (v : L) :
    (L.divisibility v : ℤ) ∣ L.integralNorm v := by
  rw [integralNorm_apply]; exact L.divisibility_dvd_integralForm v v

/-- In a nondegenerate lattice, every nonzero vector has positive divisibility. -/
theorem divisibility_pos_of_ne_zero (L : IntegralLattice V) [L.IsNondegenerate]
    {v : L} (hv : v ≠ 0) : 0 < L.divisibility v := by
  refine Nat.pos_of_ne_zero fun h0 ↦ hv <| Subtype.ext <| L.form_nondegenerate.1 (v : V) fun y ↦ ?_
  have hzero (x : L) : L.integralForm v x = 0 := by
    have hd := L.divisibility_dvd_integralForm v x
    rwa [h0, Nat.cast_zero, zero_dvd_iff] at hd
  obtain ⟨c, hc, hcy⟩ := Submodule.IsLattice.exists_ne_zero_smul_mem ℚ L.carrier
    Submodule.IsFullLattice.span_eq_top y
  have hcy0 : (c : ℚ) * L.form (v : V) y = 0 := by
    have hcast : L.form (v : V) (c • y) = 0 := by
      have h := (L.integralForm_cast v ⟨c • y, hcy⟩).symm
      rwa [hzero ⟨c • y, hcy⟩, Int.cast_zero] at h
    rw [← Int.cast_smul_eq_zsmul ℚ, map_smul, smul_eq_mul] at hcast
    exact hcast
  exact (mul_eq_zero.mp hcy0).resolve_left (Int.cast_ne_zero.mpr hc)

/-- In a nondegenerate lattice, every nonzero vector has nonzero divisibility. -/
theorem divisibility_ne_zero_of_ne_zero (L : IntegralLattice V) [L.IsNondegenerate]
    {v : L} (hv : v ≠ 0) : L.divisibility v ≠ 0 :=
  (L.divisibility_pos_of_ne_zero hv).ne'

/-- For a nonzero natural number `d`, the rational vector `(d : ℚ)⁻¹ • (v : V)` lies in the dual
carrier `L.dualCarrier` if and only if `d ∣ L.divisibility v`. -/
theorem div_smul_mem_dualCarrier_iff (L : IntegralLattice V) (v : L) {d : ℕ} (hd : d ≠ 0) :
    ((d : ℚ)⁻¹ • (v : V)) ∈ L.dualCarrier ↔ d ∣ L.divisibility v := by
  have hdq : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  rw [L.dvd_divisibility_iff v d, dualCarrier, LinearMap.BilinForm.mem_dualSubmodule]
  refine ⟨fun hmem x ↦ ?_, fun hdvd y hy ↦ ?_⟩
  · obtain ⟨k, hk⟩ := Submodule.mem_one.mp (hmem x.1 x.2)
    refine ⟨k, Int.cast_injective (α := ℚ) ?_⟩
    rw [Int.cast_mul, Int.cast_natCast, L.integralForm_cast]
    have h1 : (d : ℚ)⁻¹ * L.form (v : V) (x : V) = (k : ℚ) := by
      simpa only [map_smul, LinearMap.smul_apply, smul_eq_mul, eq_intCast] using hk.symm
    calc L.form (v : V) (x : V) = (d : ℚ) * ((d : ℚ)⁻¹ * L.form (v : V) (x : V)) := by
          rw [← mul_assoc, mul_inv_cancel₀ hdq, one_mul]
      _ = (d : ℚ) * (k : ℚ) := by rw [h1]
  · obtain ⟨k, hk⟩ := hdvd ⟨y, hy⟩
    refine Submodule.mem_one.mpr ⟨k, ?_⟩
    rw [eq_intCast, map_smul, LinearMap.smul_apply, smul_eq_mul,
      ← L.integralForm_cast v ⟨y, hy⟩, hk]
    push_cast; field_simp [hdq]

/-- In a nondegenerate lattice, if `v : L` is nonzero and primitive, the class of
`(L.divisibility v : ℚ)⁻¹ • (v : V)` in `L.DiscriminantGroup` has additive order
`L.divisibility v`. -/
theorem addOrderOf_mk_inv_divisibility_smul (L : IntegralLattice V) [L.IsNondegenerate]
    {v : L} (hv : v ≠ 0) (hsat : (Submodule.span ℤ {v}).IsSaturated) :
    have hmem : ((L.divisibility v : ℚ)⁻¹ • (v : V)) ∈ L.dualCarrier :=
      (L.div_smul_mem_dualCarrier_iff v (L.divisibility_ne_zero_of_ne_zero hv)).mpr dvd_rfl
    addOrderOf (Submodule.Quotient.mk ⟨((L.divisibility v : ℚ)⁻¹ • (v : V)), hmem⟩ :
      L.DiscriminantGroup) = L.divisibility v := by
  set d : ℕ := L.divisibility v
  have hd0 : d ≠ 0 := L.divisibility_ne_zero_of_ne_zero hv
  have hdq : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
  rw [addOrderOf_eq_iff (Nat.pos_of_ne_zero hd0)]
  refine ⟨?_, fun m hm hpos hmx ↦ ?_⟩
  · rw [← Submodule.Quotient.mk_smul, L.discriminantGroup_mk_eq_zero_iff,
      Submodule.coe_smul_of_tower, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ hdq,
      one_smul]
    exact v.2
  · rw [← Submodule.Quotient.mk_smul, L.discriminantGroup_mk_eq_zero_iff,
      Submodule.coe_smul_of_tower, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul] at hmx
    let w : L := ⟨((m : ℚ) * (d : ℚ)⁻¹) • (v : V), hmx⟩
    have hdw : (d : ℤ) • w = (m : ℤ) • v := Subtype.ext <| by
      change (d : ℤ) • (((m : ℚ) * (d : ℚ)⁻¹) • (v : V)) = (m : ℤ) • (v : V)
      rw [← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ, smul_smul]
      push_cast; rw [show (d : ℚ) * ((m : ℚ) * (d : ℚ)⁻¹) = (m : ℚ) by field_simp [hdq]]
    have hw_mem : w ∈ Submodule.span ℤ {v} :=
      Submodule.isSaturated_iff_forall_ne_zero.mp hsat (Int.natCast_ne_zero.mpr hd0)
        (hdw ▸ Submodule.mem_span_singleton.mpr ⟨(m : ℤ), rfl⟩)
    obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp hw_mem
    have hdk_eq : (d : ℤ) * k = (m : ℤ) := by
      have h0 : ((d : ℤ) * k - (m : ℤ)) • v = 0 := by rw [sub_smul, mul_smul, hk, hdw, sub_self]
      linarith [(smul_eq_zero.mp h0).resolve_right hv]
    have hdm : d ∣ m := Int.natCast_dvd_natCast.mp ⟨k, hdk_eq.symm⟩
    exact Nat.not_lt_of_ge (Nat.le_of_dvd hpos hdm) hm

/-- In a nondegenerate lattice, the divisibility of any primitive nonzero vector divides
`L.discriminant`. -/
theorem divisibility_dvd_discriminant (L : IntegralLattice V) [L.IsNondegenerate]
    {v : L} (hv : v ≠ 0) (hsat : (Submodule.span ℤ {v}).IsSaturated) :
    L.divisibility v ∣ L.discriminant := by
  rw [← L.natCard_discriminantGroup, ← L.addOrderOf_mk_inv_divisibility_smul hv hsat]
  exact addOrderOf_dvd_natCard _

/-- Lattice isometries preserve vector divisibility. -/
@[simp]
theorem Isometry.divisibility_map {W : Type v} [AddCommGroup W] [Module ℚ W]
    {L : IntegralLattice V} {M : IntegralLattice W} (e : Isometry L M) (v : L) :
    M.divisibility (e.carrierEquiv v) = L.divisibility v := by
  apply Nat.dvd_antisymm
  · rw [L.dvd_divisibility_iff]; intro x
    have h := M.divisibility_dvd_integralForm (e.carrierEquiv v) (e.carrierEquiv x)
    rwa [e.carrierEquiv_map_integralForm] at h
  · rw [M.dvd_divisibility_iff]; intro y
    have h := L.divisibility_dvd_integralForm v (e.carrierEquiv.symm y)
    have heq : M.integralForm (e.carrierEquiv v) y = L.integralForm v (e.carrierEquiv.symm y) := by
      conv_lhs => rw [← e.carrierEquiv.apply_symm_apply y]
      exact e.carrierEquiv_map_integralForm v (e.carrierEquiv.symm y)
    rwa [heq]

end Divisibility

/-! ## Orthogonal complement index, discriminant, and determinant for a non-isotropic vector -/

section OrthogonalComplementDiscriminant

variable {V : Type u} [AddCommGroup V] [Module ℚ V]

/-- Restricting an integral lattice to the span of a non-isotropic vector yields a nondegenerate
rank-one lattice. -/
theorem isNondegenerate_restrict_span_singleton (L : IntegralLattice V)
    {v : L} (hv : L.integralNorm v ≠ 0) :
    (L.restrict (Submodule.span ℤ {v})).IsNondegenerate := by
  have := L.finiteDimensional
  rw [L.isNondegenerate_restrict_iff]
  refine LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft fun x hx ↦ ?_
  have hxspan : (x : V) ∈ Submodule.span ℚ {(v : V)} := by
    have hsp : L.ambientSpan (Submodule.span ℤ {v}) = Submodule.span ℚ {(v : V)} :=
      le_antisymm
        (Submodule.span_le.mpr <| by
          rintro _ ⟨x, hx, rfl⟩
          obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.mp hx
          exact Submodule.mem_span_singleton.mpr ⟨(k : ℚ), by simp [Int.cast_smul_eq_zsmul]⟩)
        (Submodule.span_le.mpr <| Set.singleton_subset_iff.mpr <|
          L.coe_mem_ambientSpan (Submodule.mem_span_singleton_self v))
    exact hsp ▸ x.2
  obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.mp hxspan
  have hqv : q * L.form (v : V) (v : V) = 0 := by
    have h0 := hx ⟨(v : V), L.coe_mem_ambientSpan (Submodule.mem_span_singleton_self v)⟩
    change L.form (x : V) (v : V) = 0 at h0
    rwa [← hq, map_smul, LinearMap.smul_apply, smul_eq_mul] at h0
  have hvv : L.form (v : V) (v : V) ≠ 0 := by
    rw [← L.norm_apply, ← L.integralNorm_cast]; exact Int.cast_ne_zero.mpr hv
  exact Subtype.ext (by rw [← hq, (mul_eq_zero.mp hqv).resolve_right hvv, zero_smul]; rfl)

/-- Canonical lattice isometry identifying `L.restrict (Submodule.span ℤ {v})` with
`rankOne (L.integralNorm v)` for any nonzero `v : L`. -/
noncomputable def restrictSpanSingletonIsometryRankOne (L : IntegralLattice V)
    {v : L} (hv : v ≠ 0) :
    Isometry (L.restrict (Submodule.span ℤ {v})) (rankOne (L.integralNorm v)) := by
  let S := Submodule.span ℤ {v}
  let a := L.integralNorm v
  let e1 : ℤ ≃ₗ[ℤ] S :=
    { toFun := fun k ↦ ⟨k • v, Submodule.mem_span_singleton.mpr ⟨k, rfl⟩⟩
      invFun := fun s ↦ (Submodule.mem_span_singleton.mp s.2).choose
      left_inv := fun k ↦ by
        have hspec := (Submodule.mem_span_singleton.mp
          (Submodule.mem_span_singleton.mpr ⟨k, rfl⟩ : k • v ∈ S)).choose_spec
        have h0 : ((Submodule.mem_span_singleton.mp
            (Submodule.mem_span_singleton.mpr ⟨k, rfl⟩ : k • v ∈ S)).choose - k) • v = 0 := by
          rw [sub_smul, hspec, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hv)
      right_inv := fun s ↦ Subtype.ext (Submodule.mem_span_singleton.mp s.2).choose_spec
      map_add' := fun x y ↦ Subtype.ext (add_smul x y v)
      map_smul' := fun r x ↦ Subtype.ext (by simp [mul_smul]) }
  let e2 : ℤ ≃ₗ[ℤ] rankOne a :=
    { toFun := fun k ↦ ⟨(k : ℚ), (mem_rankOne_carrier_iff a _).mpr ⟨k, rfl⟩⟩
      invFun := fun x ↦ ((mem_rankOne_carrier_iff a x.1).mp x.2).choose
      left_inv := fun k ↦ Int.cast_injective (α := ℚ)
        ((mem_rankOne_carrier_iff a (k : ℚ)).mp
          ((mem_rankOne_carrier_iff a (k : ℚ)).mpr ⟨k, rfl⟩)).choose_spec
      right_inv := fun x ↦ Subtype.ext ((mem_rankOne_carrier_iff a x.1).mp x.2).choose_spec
      map_add' := fun x y ↦ Subtype.ext (by simp)
      map_smul' := fun r x ↦ Subtype.ext (by simp) }
  let e : L.restrict S ≃ₗ[ℤ] rankOne a :=
    (L.restrictCarrierEquiv S).symm.trans (e1.symm.trans e2)
  refine Isometry.ofCarrierEquiv e fun x y ↦ ?_
  obtain ⟨s, rfl⟩ := (L.restrictCarrierEquiv S).surjective x
  obtain ⟨t, rfl⟩ := (L.restrictCarrierEquiv S).surjective y
  obtain ⟨k, rfl⟩ := e1.surjective s
  obtain ⟨l, rfl⟩ := e1.surjective t
  have he (m : ℤ) : (e (L.restrictCarrierEquiv S (e1 m)) : ℚ) = (m : ℚ) := by simp [e, e2]
  rw [integralForm_rankOne_eq _ _ (he k) (he l), L.integralForm_restrictCarrierEquiv]
  change a * k * l = L.integralForm (k • v) (l • v)
  rw [LinearMap.BilinForm.smul_left, map_smul, smul_eq_mul, ← integralNorm_apply]
  ring

/-- The relative index of `L.restrictFull (N.map L.carrier.subtype) _` in `L` equals
`Nat.card (L ⧸ N)`. -/
theorem relIndex_restrictFull_eq_natCard_quotient (L : IntegralLattice V)
    (N : Submodule ℤ L) [(N.map L.carrier.subtype).IsFullLattice ℚ] :
    (L.restrictFull (N.map L.carrier.subtype)
        (L.carrier.map_subtype_le N)).carrier.toAddSubgroup.relIndex
      L.carrier.toAddSubgroup = Nat.card (L ⧸ N) := by
  have hsub : (L.restrictFull (N.map L.carrier.subtype)
      (L.carrier.map_subtype_le N)).carrier.submoduleOf L.carrier = N := by
    rw [L.restrictFull_carrier, Submodule.submoduleOf,
      Submodule.comap_map_eq_of_injective L.carrier.injective_subtype]
  rw [AddSubgroup.relIndex, AddSubgroup.index_eq_card]
  exact (Nat.card_congr (AddSubgroup.quotientEquivOfEq
      (Submodule.toAddSubgroup_submoduleOf _ L.carrier)).symm).trans
    (Nat.card_congr (Submodule.quotEquivOfEq _ _ hsub).toEquiv)

/-- For a non-isotropic vector `v : L` in a nondegenerate lattice `L`, the quotient
`L ⧸ (ℤ ∙ v ⊔ (ℤ ∙ v)⊥)` has cardinality `|L.integralNorm v| / L.divisibility v`. -/
theorem natCard_quotient_sup_orthogonal_span_singleton (L : IntegralLattice V) [L.IsNondegenerate]
    {v : L} (hv : L.integralNorm v ≠ 0) :
    Nat.card (L ⧸ (Submodule.span ℤ {v} ⊔ L.integralForm.orthogonal (Submodule.span ℤ {v}))) =
      (L.integralNorm v).natAbs / L.divisibility v := by
  let S : Submodule ℤ L := Submodule.span ℤ {v}
  let T : Submodule ℤ L := L.integralForm.orthogonal S
  have hv0 : v ≠ 0 := fun h ↦ hv (by rw [h, integralNorm_apply]; simp)
  have hd0 : L.divisibility v ≠ 0 := L.divisibility_ne_zero_of_ne_zero hv0
  set m : ℕ := (L.integralNorm v).natAbs
  set d : ℕ := L.divisibility v
  have hdm : d ∣ m := Int.natCast_dvd_natCast.mp <|
    (L.divisibility_dvd_integralNorm v).trans (Int.dvd_natAbs.mpr dvd_rfl)
  set q : ℕ := m / d
  have hmq : m = d * q := (Nat.mul_div_cancel' hdm).symm
  have hmpos : 0 < m := Int.natAbs_pos.mpr hv
  have hq0 : q ≠ 0 := fun hq0 ↦ by rw [hq0, mul_zero] at hmq; omega
  have hdiv (x : L) : (d : ℤ) ∣ L.integralForm v x := L.divisibility_dvd_integralForm v x
  let f : L →ₗ[ℤ] ℤ :=
    { toFun := fun x ↦ L.integralForm v x / (d : ℤ)
      map_add' := fun x y ↦ by rw [map_add]; exact Int.add_ediv_of_dvd_left (hdiv x)
      map_smul' := fun r x ↦ by
        simp only [map_smul, smul_eq_mul, RingHom.id_apply]
        exact Int.mul_ediv_assoc r (hdiv x) }
  let φ : L →ₗ[ℤ] ZMod q := (Int.castAddHom (ZMod q)).toIntLinearMap.comp f
  have hφ_apply (x : L) : φ x = ((L.integralForm v x / (d : ℤ) : ℤ) : ZMod q) := rfl
  have hker : LinearMap.ker φ = S ⊔ T := by
    ext x
    rw [LinearMap.mem_ker, hφ_apply, ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · intro ⟨k, hk⟩
      have hdmz : (m : ℤ) = (d : ℤ) * (q : ℤ) := by exact_mod_cast hmq
      have hmdvd : (m : ℤ) ∣ L.integralForm v x :=
        ⟨k, by rw [← Int.mul_ediv_cancel' (hdiv x), hk, hdmz, mul_assoc]⟩
      obtain ⟨c, hc⟩ := Int.natAbs_dvd.mp hmdvd
      have hx_sub : x - c • v ∈ T := fun y hy ↦ by
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy
        rw [LinearMap.BilinForm.smul_left, map_sub, map_smul, smul_eq_mul,
          ← integralNorm_apply, hc]
        ring
      exact (add_sub_cancel (c • v) x).symm ▸
        Submodule.add_mem_sup (Submodule.mem_span_singleton.mpr ⟨c, rfl⟩) hx_sub
    · intro hx
      obtain ⟨s, hs, t, ht, rfl⟩ := Submodule.mem_sup.mp hx
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hs
      have hvt : L.integralForm v t = 0 := ht v (Submodule.mem_span_singleton_self v)
      obtain ⟨k, hk⟩ : (m : ℤ) ∣ L.integralForm v (r • v + t) := by
        rw [map_add, map_smul, smul_eq_mul, hvt, add_zero, ← integralNorm_apply]
        exact (Int.natAbs_dvd.mpr dvd_rfl).mul_left r
      have hdmz : (m : ℤ) = (d : ℤ) * (q : ℤ) := by exact_mod_cast hmq
      exact ⟨k, by
        rw [hk, hdmz, mul_assoc, Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr hd0)]⟩
  have : NeZero q := ⟨hq0⟩
  have hsurj : Function.Surjective φ := by
    obtain ⟨x₀, hx₀⟩ := L.exists_integralForm_eq_divisibility v
    have hφx₀ : φ x₀ = 1 := by
      rw [hφ_apply, hx₀, Int.ediv_self (Int.natCast_ne_zero.mpr hd0), Int.cast_one]
    exact fun z ↦ ⟨(z.val : ℤ) • x₀, by
      rw [map_smul, hφx₀, zsmul_eq_mul, mul_one, Int.cast_natCast, ZMod.natCast_zmod_val]⟩
  have e : (L ⧸ (S ⊔ T)) ≃ₗ[ℤ] ZMod q :=
    (Submodule.quotEquivOfEq (S ⊔ T) (LinearMap.ker φ) hker.symm).trans
      (LinearMap.quotKerEquivOfSurjective φ hsurj)
  rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, ZMod.card q]

/-- **Orthogonal-complement signed determinant formula for a non-isotropic vector**:
`div(v)² · det(v⊥) = v² · det(L)`. -/
theorem divisibility_sq_mul_determinant_orthogonal (L : IntegralLattice V) [L.IsNondegenerate]
    {v : L} (hv : L.integralNorm v ≠ 0) :
    ((L.divisibility v : ℤ) ^ 2) *
        (L.restrict (L.integralForm.orthogonal (Submodule.span ℤ {v}))).determinant =
      L.integralNorm v * L.determinant := by
  let S : Submodule ℤ L := Submodule.span ℤ {v}
  let T : Submodule ℤ L := L.integralForm.orthogonal S
  have hv0 : v ≠ 0 := fun h ↦ hv (by rw [h, integralNorm_apply]; simp)
  have : (L.restrict S).IsNondegenerate := L.isNondegenerate_restrict_span_singleton hv
  let M : IntegralLattice V :=
    L.restrictFull ((S ⊔ T).map L.carrier.subtype) (L.carrier.map_subtype_le _)
  have hdetM : M.determinant = L.integralNorm v * (L.restrict T).determinant := by
    rw [← (L.restrictOrthogonalSumIsometry S).determinant_eq, determinant_orthogonalSum,
      (L.restrictSpanSingletonIsometryRankOne hv0).determinant_eq, rankOne_determinant]
  have hscale := M.determinant_eq_mul_relIndex_sq L (L.restrictFull_form _ _)
    (by rw [L.restrictFull_carrier]; exact L.carrier.map_subtype_le _)
  rw [hdetM, L.relIndex_restrictFull_eq_natCard_quotient (S ⊔ T),
    L.natCard_quotient_sup_orthogonal_span_singleton hv] at hscale
  have hdm : L.divisibility v ∣ (L.integralNorm v).natAbs := Int.natCast_dvd_natCast.mp <|
    (L.divisibility_dvd_integralNorm v).trans (Int.dvd_natAbs.mpr dvd_rfl)
  have hmul : (L.divisibility v : ℤ) * (((L.integralNorm v).natAbs / L.divisibility v : ℕ) : ℤ) =
      ((L.integralNorm v).natAbs : ℤ) := by exact_mod_cast Nat.mul_div_cancel' hdm
  refine mul_left_cancel₀ hv ?_
  calc L.integralNorm v * ((L.divisibility v : ℤ) ^ 2 * (L.restrict T).determinant)
      = (L.divisibility v : ℤ) ^ 2 * (L.integralNorm v * (L.restrict T).determinant) := by ring
    _ = ((L.divisibility v : ℤ) *
          (((L.integralNorm v).natAbs / L.divisibility v : ℕ) : ℤ)) ^ 2 * L.determinant := by
        rw [hscale]; ring
    _ = L.integralNorm v * (L.integralNorm v * L.determinant) := by
        rw [hmul, Int.natAbs_sq]; ring

/-- **Orthogonal-complement discriminant formula for a non-isotropic vector**:
`div(v)² · disc(v⊥) = |v²| · disc(L)`. -/
theorem divisibility_sq_mul_discriminant_orthogonal (L : IntegralLattice V) [L.IsNondegenerate]
    {v : L} (hv : L.integralNorm v ≠ 0) :
    (L.divisibility v) ^ 2 *
        (L.restrict (L.integralForm.orthogonal (Submodule.span ℤ {v}))).discriminant =
      (L.integralNorm v).natAbs * L.discriminant := by
  have h := congrArg Int.natAbs (L.divisibility_sq_mul_determinant_orthogonal hv)
  simpa only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, discriminant_def] using h

end OrthogonalComplementDiscriminant

/-! ## Generalized integral reflections in divisible vectors -/

section VectorReflection

variable {V : Type u} [AddCommGroup V] [Module ℚ V] {L : IntegralLattice V}

private theorem isReflective_of_dvd_two_mul_divisibility (v : L)
    (hv0 : L.integralNorm v ≠ 0) (hdiv : L.integralNorm v ∣ 2 * (L.divisibility v : ℤ)) :
    LinearMap.IsReflective L.integralForm v where
  regular := by
    have h0 : L.integralForm v v ≠ 0 := by simpa only [integralNorm_apply] using hv0
    exact ⟨fun _ _ h ↦ mul_left_cancel₀ h0 h, fun _ _ h ↦ mul_right_cancel₀ h0 h⟩
  dvd_two_mul y := by
    rw [← integralNorm_apply]
    exact hdiv.trans (mul_dvd_mul_left 2 (L.divisibility_dvd_integralForm v y))

/-- Generalized integral reflection in a reflective lattice vector `v : L` satisfying
`L.integralNorm v ≠ 0` and `L.integralNorm v ∣ 2 * (L.divisibility v : ℤ)`.
It acts on `V` by `y ↦ y - (2 * L.form v y / L.form v v) • (v : V)`. -/
noncomputable def vectorReflection (v : L) (hv0 : L.integralNorm v ≠ 0)
    (hdiv : L.integralNorm v ∣ 2 * (L.divisibility v : ℤ)) : Isometry L L := by
  have hrefl := isReflective_of_dvd_two_mul_divisibility v hv0 hdiv
  refine Isometry.ofCarrierEquiv
    (Module.reflection (LinearMap.IsReflective.coroot_apply_self L.integralForm hrefl)) fun y z ↦ ?_
  simpa only [LinearEquiv.toFun_eq_coe] using
    LinearMap.IsReflective.isOrthogonal_reflection L.integralForm hrefl
      (LinearMap.BilinForm.isSymm_iff.mp L.isSymm_integralForm) y z

private theorem coroot_apply_eq_ediv (v : L) (hv0 : L.integralNorm v ≠ 0)
    (hdiv : L.integralNorm v ∣ 2 * (L.divisibility v : ℤ)) (y : L) :
    LinearMap.IsReflective.coroot L.integralForm
        (isReflective_of_dvd_two_mul_divisibility v hv0 hdiv) y =
      2 * L.integralForm v y / L.integralNorm v := by
  have h := LinearMap.IsReflective.apply_self_mul_coroot_apply L.integralForm
    (isReflective_of_dvd_two_mul_divisibility v hv0 hdiv) (y := y)
  rw [← integralNorm_apply] at h
  rw [← h, Int.mul_ediv_cancel_left _ hv0]

/-- Integral carrier action of `vectorReflection`. -/
@[simp]
theorem vectorReflection_carrierEquiv_apply (v : L) (hv0 : L.integralNorm v ≠ 0)
    (hdiv : L.integralNorm v ∣ 2 * (L.divisibility v : ℤ)) (y : L) :
    (vectorReflection v hv0 hdiv).carrierEquiv y =
      y - (2 * L.integralForm v y / L.integralNorm v) • v := by
  simp only [vectorReflection, Isometry.carrierEquiv_ofCarrierEquiv, Module.reflection_apply]
  congr 2
  exact coroot_apply_eq_ediv v hv0 hdiv y

/-- Ambient rational action of `vectorReflection`:
`vectorReflection v hv0 hdiv y = y - (2 * L.form v y / L.form v v) • (v : V)`. -/
theorem vectorReflection_apply (v : L) (hv0 : L.integralNorm v ≠ 0)
    (hdiv : L.integralNorm v ∣ 2 * (L.divisibility v : ℤ)) (y : V) :
    vectorReflection v hv0 hdiv y = y - (2 * L.form v y / L.form v v) • (v : V) := by
  have hvv : L.form (v : V) (v : V) ≠ 0 := by
    rw [← L.norm_apply, ← L.integralNorm_cast]; exact Int.cast_ne_zero.mpr hv0
  let f : Module.Dual ℚ V := (2 / L.form (v : V) (v : V)) • L.form (v : V)
  have hfv : f (v : V) = 2 := by simp only [f, LinearMap.smul_apply, smul_eq_mul]; field_simp [hvv]
  have hlin := LinearEquiv.eq_extendOfIsFullLattice (vectorReflection v hv0 hdiv).carrierEquiv
    (Module.reflection hfv) fun z ↦ by
      rw [vectorReflection_carrierEquiv_apply, Module.reflection_apply, Submodule.coe_sub,
        SetLike.val_smul, ← Int.cast_smul_eq_zsmul ℚ]
      congr 2
      have hdvd := hdiv.trans (mul_dvd_mul_left 2 (L.divisibility_dvd_integralForm v z))
      have hmul : (L.integralNorm v : ℚ) * ((2 * L.integralForm v z / L.integralNorm v : ℤ) : ℚ) =
          (2 * L.integralForm v z : ℤ) := by exact_mod_cast Int.mul_ediv_cancel' hdvd
      simp only [f, LinearMap.smul_apply, smul_eq_mul]
      push_cast at hmul
      rw [L.integralNorm_cast, L.norm_apply, L.integralForm_cast] at hmul
      have hdiv_eq : ((2 * L.integralForm v z / L.integralNorm v : ℤ) : ℚ) =
          2 * L.form (v : V) (z : V) / L.form (v : V) (v : V) :=
        eq_div_of_mul_eq hvv (by linarith)
      rw [hdiv_eq]; ring
  rw [← Isometry.ofCarrierEquiv_carrierEquiv (vectorReflection v hv0 hdiv),
    Isometry.ofCarrierEquiv_apply, ← hlin, Module.reflection_apply]
  simp only [f, LinearMap.smul_apply, smul_eq_mul]
  rw [show 2 / L.form (v : V) (v : V) * L.form (v : V) y =
      2 * L.form (v : V) y / L.form (v : V) (v : V) by ring]

/-- A generalized integral reflection negates its defining vector `v`. -/
@[simp]
theorem vectorReflection_apply_self (v : L) (hv0 : L.integralNorm v ≠ 0)
    (hdiv : L.integralNorm v ∣ 2 * (L.divisibility v : ℤ)) :
    vectorReflection v hv0 hdiv v = -(v : V) := by
  have hvv : L.form (v : V) (v : V) ≠ 0 := by
    rw [← L.norm_apply, ← L.integralNorm_cast]; exact Int.cast_ne_zero.mpr hv0
  rw [vectorReflection_apply, show 2 * L.form (v : V) (v : V) / L.form (v : V) (v : V) = 2 by
    field_simp [hvv], two_smul, sub_add_cancel_left]

/-- Every generalized integral reflection is an involution in `Isometry L L`. -/
@[simp]
theorem vectorReflection_mul_self (v : L) (hv0 : L.integralNorm v ≠ 0)
    (hdiv : L.integralNorm v ∣ 2 * (L.divisibility v : ℤ)) :
    vectorReflection v hv0 hdiv * vectorReflection v hv0 hdiv = 1 := by
  apply Isometry.carrierEquiv_injective; ext y
  simp only [Isometry.mul_def, Isometry.carrierEquiv_trans, LinearEquiv.trans_apply,
    Isometry.one_def, Isometry.carrierEquiv_refl, LinearEquiv.refl_apply, vectorReflection,
    Isometry.carrierEquiv_ofCarrierEquiv]
  exact congrArg Subtype.val
    (Module.involutive_reflection (LinearMap.IsReflective.coroot_apply_self L.integralForm
      (isReflective_of_dvd_two_mul_divisibility v hv0 hdiv)) y)

/-- A generalized integral reflection equals its own inverse. -/
@[simp]
theorem vectorReflection_inv (v : L) (hv0 : L.integralNorm v ≠ 0)
    (hdiv : L.integralNorm v ∣ 2 * (L.divisibility v : ℤ)) :
    (vectorReflection v hv0 hdiv)⁻¹ = vectorReflection v hv0 hdiv :=
  inv_eq_of_mul_eq_one_right (vectorReflection_mul_self v hv0 hdiv)

/-- Every generalized integral reflection has determinant `-1`. -/
@[simp]
theorem det_vectorReflection (v : L) (hv0 : L.integralNorm v ≠ 0)
    (hdiv : L.integralNorm v ∣ 2 * (L.divisibility v : ℤ)) :
    Isometry.det L (vectorReflection v hv0 hdiv) = -1 := by
  rw [Isometry.det_apply]
  simpa only [vectorReflection, Isometry.carrierEquiv_ofCarrierEquiv] using
    Module.det_reflection (LinearMap.IsReflective.coroot_apply_self L.integralForm
      (isReflective_of_dvd_two_mul_divisibility v hv0 hdiv))

/-- The fixed-point hyperplane of `vectorReflection v` is the orthogonal complement `v⊥`. -/
@[simp]
theorem vectorReflection_apply_eq_self_iff (v : L) (hv0 : L.integralNorm v ≠ 0)
    (hdiv : L.integralNorm v ∣ 2 * (L.divisibility v : ℤ)) (y : V) :
    vectorReflection v hv0 hdiv y = y ↔ L.form v y = 0 := by
  have hv_ne : (v : V) ≠ 0 := fun h ↦ hv0 <| Int.cast_injective (α := ℚ) <| by
    rw [L.integralNorm_cast, L.norm_apply, h, Int.cast_zero]; simp
  have hvv : L.form (v : V) (v : V) ≠ 0 := by
    rw [← L.norm_apply, ← L.integralNorm_cast]; exact Int.cast_ne_zero.mpr hv0
  rw [vectorReflection_apply, sub_eq_self, smul_eq_zero, or_iff_left hv_ne, div_eq_zero_iff,
    or_iff_left hvv, mul_eq_zero, or_iff_right (by norm_num : (2 : ℚ) ≠ 0)]

/-- Lattice isometries intertwine generalized integral reflections. -/
theorem Isometry.map_vectorReflection {W : Type v} [AddCommGroup W] [Module ℚ W]
    {M : IntegralLattice W} (e : Isometry L M) (v : L) (hv0 : L.integralNorm v ≠ 0)
    (hdiv : L.integralNorm v ∣ 2 * (L.divisibility v : ℤ)) (y : V) :
    e (vectorReflection v hv0 hdiv y) =
      vectorReflection (e.carrierEquiv v)
        (by simpa only [Isometry.integralNorm_carrierEquiv] using hv0)
        (by simpa only [Isometry.integralNorm_carrierEquiv, Isometry.divisibility_map] using hdiv)
        (e y) := by
  simp only [vectorReflection_apply, map_sub, map_smul, Isometry.coe_carrierEquiv_apply,
    Isometry.map_app]

/-- Conjugation by a lattice automorphism carries a generalized integral reflection to the
reflection in the image vector. -/
theorem Isometry.mul_vectorReflection_mul_inv (e : Isometry L L) (v : L)
    (hv0 : L.integralNorm v ≠ 0) (hdiv : L.integralNorm v ∣ 2 * (L.divisibility v : ℤ)) :
    e * vectorReflection v hv0 hdiv * e⁻¹ =
      vectorReflection (e.carrierEquiv v)
        (by simpa only [Isometry.integralNorm_carrierEquiv] using hv0)
        (by
          simpa only [Isometry.integralNorm_carrierEquiv, Isometry.divisibility_map]
            using hdiv) := by
  ext y
  simp only [Isometry.mul_apply, Isometry.inv_apply, e.map_vectorReflection v hv0 hdiv,
    Isometry.apply_symm_apply]

/-- When `L.integralNorm v = 2`, `vectorReflection` coincides with `rootReflection`. -/
theorem vectorReflection_eq_rootReflection (v : L) (hv2 : L.integralNorm v = 2)
    (hv0 : L.integralNorm v ≠ 0) (hdiv : L.integralNorm v ∣ 2 * (L.divisibility v : ℤ)) :
    vectorReflection v hv0 hdiv = rootReflection v hv2 := by
  ext y
  rw [vectorReflection_apply, rootReflection_apply]
  have hvv : L.form (v : V) (v : V) = 2 := by
    rw [← L.norm_apply, ← L.integralNorm_cast, hv2]; norm_num
  rw [hvv]; congr 2; ring

end VectorReflection


/-! ## Concrete `[Nontrivial]` witnesses on `typeARootLattice 2` -/

section ConcreteWitnesses

/-- The long vector `α₀ - α₁` in the type `A₂` root lattice `typeARootLattice 2`. -/
@[expose]
noncomputable def typeATwoLongVector : typeARootLattice 2 :=
  typeASimpleRootBasis 2 0 - typeASimpleRootBasis 2 1

/-- Definitional expansion of `typeATwoLongVector`. -/
theorem typeATwoLongVector_def :
    typeATwoLongVector = typeASimpleRootBasis 2 0 - typeASimpleRootBasis 2 1 := rfl

private theorem integralForm_typeATwo_basis (i j : Fin 2) :
    (typeARootLattice 2).integralForm (typeASimpleRootBasis 2 i) (typeASimpleRootBasis 2 j) =
      if i = j then 2 else -1 := by
  rw [← gramMatrix_apply, gramMatrix_typeASimpleRootBasis]
  fin_cases i <;> fin_cases j <;> decide

/-- The first simple root `α₀` in `typeARootLattice 2` has divisibility `1`. -/
theorem divisibility_typeA_two_simpleRoot_zero :
    (typeARootLattice 2).divisibility (typeASimpleRootBasis 2 0) = 1 := by
  apply Nat.eq_one_of_dvd_one
  have h := (typeARootLattice 2).divisibility_dvd_integralForm
    (typeASimpleRootBasis 2 0) (typeASimpleRootBasis 2 1)
  rw [integralForm_typeATwo_basis] at h
  have h1 : ((typeARootLattice 2).divisibility (typeASimpleRootBasis 2 0) : ℤ) ∣ (-1 : ℤ) := by
    have h01 : (if (0 : Fin 2) = 1 then (2 : ℤ) else -1) = -1 := by decide
    rwa [h01] at h
  exact Int.natCast_dvd_natCast.mp (dvd_neg.mp h1)

/-- The long vector `α₀ - α₁` in `typeARootLattice 2` has integral norm `6`. -/
theorem integralNorm_typeA_two_longVector :
    (typeARootLattice 2).integralNorm typeATwoLongVector = 6 := by
  rw [integralNorm_apply, typeATwoLongVector_def]
  simp only [map_sub, LinearMap.sub_apply, integralForm_typeATwo_basis]
  norm_num

/-- The long vector `α₀ - α₁` in `typeARootLattice 2` has divisibility `3`. -/
theorem divisibility_typeA_two_longVector :
    (typeARootLattice 2).divisibility typeATwoLongVector = 3 := by
  have h0 :
      (typeARootLattice 2).integralForm typeATwoLongVector (typeASimpleRootBasis 2 0) = 3 := by
    rw [typeATwoLongVector_def, map_sub, LinearMap.sub_apply,
      integralForm_typeATwo_basis, integralForm_typeATwo_basis]; norm_num
  have h1 :
      (typeARootLattice 2).integralForm typeATwoLongVector (typeASimpleRootBasis 2 1) = -3 := by
    rw [typeATwoLongVector_def, map_sub, LinearMap.sub_apply,
      integralForm_typeATwo_basis, integralForm_typeATwo_basis]; norm_num
  apply Nat.dvd_antisymm
  · have h := (typeARootLattice 2).divisibility_dvd_integralForm
      typeATwoLongVector (typeASimpleRootBasis 2 0)
    rw [h0] at h
    exact Int.natCast_dvd_natCast.mp h
  · rw [(typeARootLattice 2).dvd_divisibility_iff]; intro x
    rw [← (typeASimpleRootBasis 2).sum_repr x, Fin.sum_univ_two, map_add, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul, h0, h1]
    exact ⟨(typeASimpleRootBasis 2).repr x 0 - (typeASimpleRootBasis 2).repr x 1, by ring⟩

/-- Concrete non-root reflective witness on `typeARootLattice 2`: `α₀ - α₁` has norm `6 ∣ 2 * 3`,
giving an integral reflection of determinant `-1` in a non-root vector. -/
noncomputable def typeATwoLongVectorReflection :
    Isometry (typeARootLattice 2) (typeARootLattice 2) :=
  vectorReflection typeATwoLongVector
    (by rw [integralNorm_typeA_two_longVector]; decide)
    (by rw [integralNorm_typeA_two_longVector, divisibility_typeA_two_longVector]; decide)

/-- The concrete witness `typeATwoLongVectorReflection` lives on a `[Nontrivial]` lattice,
reflects a non-root vector of norm `6`, and has determinant `-1`. -/
theorem typeATwoLongVectorReflection_spec :
    Nontrivial (typeARootLattice 2) ∧
      (typeARootLattice 2).integralNorm typeATwoLongVector = 6 ∧
      (typeARootLattice 2).divisibility typeATwoLongVector = 3 ∧
      Isometry.det (typeARootLattice 2) typeATwoLongVectorReflection = -1 :=
  ⟨⟨0, typeASimpleRootBasis 2 0, fun h ↦ by
      have h0 := congrArg (fun v : typeARootLattice 2 ↦ (v : Fin 2 → ℚ) 0) h
      simp [coe_typeASimpleRootBasis_apply, typeASimpleRoot_apply] at h0⟩,
    integralNorm_typeA_two_longVector, divisibility_typeA_two_longVector,
    det_vectorReflection _ _ _⟩

end ConcreteWitnesses

end TauCeti.IntegralLattice
