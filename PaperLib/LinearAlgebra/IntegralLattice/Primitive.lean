module

public import PaperLib.LinearAlgebra.Submodule.Saturation
public import TauCeti.LinearAlgebra.IntegralLattice.Overlattice.Graph
public import TauCeti.LinearAlgebra.IntegralLattice.Restriction
public import TauCeti.LinearAlgebra.IntegralLattice.Unit

import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.IntegralLattice.Index

/-!
# Primitive Sublattices, Orthogonal Complements, and Unimodular Complement Duality

For an integral symmetric lattice `L` in a rational vector space `V` and a `ℤ`-submodule `S ≤ L`,
primitivity of `S` in `L` is modeled directly by `S.IsSaturated`. Writing `L.ambientSpan S ≤ V` for
the ambient `ℚ`-subspace spanned by `S`, this file identifies `S.saturation` with
`L ∩ L.ambientSpan S`, proves the four-way `List.TFAE` characterization of primitivity, and shows
unconditionally that every orthogonal complement `L.integralForm.orthogonal S` is primitive and
invariant under replacing `S` by `S.saturation`.

When `L` is nondegenerate, `L.integralForm.orthogonal S` coincides with `L ∩ V_S^⊥`, its rank adds
with `Module.finrank ℤ S` to `Module.finrank ℤ L`, and `(S^⊥)^⊥ = S.saturation`. When `L.restrict S`
is also nondegenerate, `L.restrict (L.integralForm.orthogonal S)` is nondegenerate, `S ⊓ S^⊥ = ⊥`,
`S ⊔ S^⊥` embeds as a full-rank sublattice isometric to
`(L.restrict S).orthogonalSum (L.restrict (L.integralForm.orthogonal S))`, and the signature of `L`
splits additively across `S` and `S^⊥`. When `L` is unimodular and `S ≤ L` is primitive and
nondegenerate with `T := S^⊥`, transporting `L` into `L|_S ⊥ L|_T` yields Nikulin's bilinear
discriminant anti-isometry `A_{L|_S} ≃ A_{L|_T}(-1)`, equality of discriminants and index
`Nat.card (L ⧸ (S ⊔ T)) = (L.restrict S).discriminant = (L.restrict T).discriminant`, and, when `L`
is even, the quadratic discriminant anti-isometry `(A_{L|_S}, q_{L|_S}) ≃ (A_{L|_T}, -q_{L|_T})`.

## Main declarations

* `TauCeti.IntegralLattice.ambientSpan`, `TauCeti.IntegralLattice.ambientSpan_def`,
  `TauCeti.IntegralLattice.range_restrictMap_eq_ambientSpan`,
  `TauCeti.IntegralLattice.finrank_ambientSpan_eq_finrank`: ambient `ℚ`-span of `S ≤ L` and rank.
* `TauCeti.IntegralLattice.mem_saturation_iff_mem_ambientSpan`,
  `TauCeti.IntegralLattice.saturation_eq_comap_ambientSpan`,
  `TauCeti.IntegralLattice.ambientSpan_saturation`, `TauCeti.IntegralLattice.finrank_saturation`,
  `TauCeti.IntegralLattice.instFiniteQuotientSaturation`,
  `TauCeti.IntegralLattice.isSaturated_tfae`, `TauCeti.IntegralLattice.isSaturated_orthogonal`,
  `TauCeti.IntegralLattice.orthogonal_saturation`:
  rational-intersection saturation, four-way primitivity `TFAE`, and orthogonal primitivity.
* `TauCeti.IntegralLattice.mem_orthogonal_iff_mem_form_orthogonal`,
  `TauCeti.IntegralLattice.ambientSpan_orthogonal_eq_form_orthogonal`,
  `TauCeti.IntegralLattice.finrank_add_finrank_orthogonal`,
  `TauCeti.IntegralLattice.orthogonal_orthogonal_eq_saturation`,
  `TauCeti.IntegralLattice.orthogonal_orthogonal_eq_self_iff`,
  `TauCeti.IntegralLattice.instIsNondegenerateRestrictOrthogonal`,
  `TauCeti.IntegralLattice.disjoint_orthogonal_of_restrict_nondegenerate`,
  `TauCeti.IntegralLattice.inf_orthogonal_eq_bot_of_restrict_nondegenerate`,
  `TauCeti.IntegralLattice.instIsLatticeMapSupOrthogonal`,
  `TauCeti.IntegralLattice.restrictOrthogonalSumIsometry`,
  `TauCeti.IntegralLattice.sigPos_eq_add_orthogonal`,
  `TauCeti.IntegralLattice.sigNull_eq_add_orthogonal`,
  `TauCeti.IntegralLattice.sigNeg_eq_add_orthogonal`,
  `TauCeti.IntegralLattice.signature_eq_orthogonal`: double-orthogonal saturation, nondegenerate
  orthogonal decomposition, and signature additivity.
* `TauCeti.IntegralLattice.unimodularComplementOverlattice`,
  `TauCeti.IntegralLattice.unimodularComplementBilinearIsometry`,
  `TauCeti.IntegralLattice.unimodularComplementBilinearIsometry_mk_eq_mk_iff`,
  `TauCeti.IntegralLattice.discriminant_restrict_eq_discriminant_orthogonal`,
  `TauCeti.IntegralLattice.natCard_quotient_sup_orthogonal_eq_discriminant`,
  `TauCeti.IntegralLattice.unimodularComplementQuadraticIsometry`,
  `TauCeti.IntegralLattice.unimodularComplementQuadraticIsometry_mk_eq_mk_iff`: Nikulin's unimodular
  complement discriminant anti-isometries and index formulas.
* `TauCeti.IntegralLattice.nontrivial_unitLattice_fin_two`,
  `TauCeti.IntegralLattice.isSaturated_span_unitLatticeBasis_zero`,
  `TauCeti.IntegralLattice.not_isSaturated_span_two_smul_unitLatticeBasis_zero`: `[Nontrivial]`
  positive and negative primitivity witnesses on `unitLattice (Fin 2)`.
-/

@[expose] public section

open Module TensorProduct

namespace TauCeti.IntegralLattice

universe u

variable {V : Type u} [AddCommGroup V] [Module ℚ V]

/-! ## Ambient rational span, scalar saturation, and primitive sublattices -/

section AmbientSpanAndSaturation

/-- The ambient rational subspace `V_S = span_ℚ(ι_L(S)) ≤ V` spanned by a `ℤ`-submodule `S ≤ L`
inside the ambient rational vector space `V` of `L`. -/
def ambientSpan (L : IntegralLattice V) (S : Submodule ℤ L) : Submodule ℚ V :=
  Submodule.span ℚ (S.map L.carrier.subtype : Set V)

/-- Definitional expansion of `TauCeti.IntegralLattice.ambientSpan`. -/
theorem ambientSpan_def (L : IntegralLattice V) (S : Submodule ℤ L) :
    L.ambientSpan S = Submodule.span ℚ (S.map L.carrier.subtype : Set V) :=
  rfl

/-- An ambient vector of `L` lies in `L.ambientSpan S` whenever it belongs to `S`. -/
@[simp]
theorem coe_mem_ambientSpan {L : IntegralLattice V} {S : Submodule ℤ L} {x : L} (hx : x ∈ S) :
    (x : V) ∈ L.ambientSpan S :=
  Submodule.subset_span ⟨x, hx, rfl⟩

/-- `TauCeti.IntegralLattice.ambientSpan` is monotone in the submodule `S ≤ L`. -/
theorem ambientSpan_mono (L : IntegralLattice V) {S T : Submodule ℤ L} (h : S ≤ T) :
    L.ambientSpan S ≤ L.ambientSpan T :=
  Submodule.span_mono (Submodule.map_mono h)

@[simp, grind =]
theorem ambientSpan_bot (L : IntegralLattice V) : L.ambientSpan ⊥ = ⊥ := by
  simp [ambientSpan_def]

@[simp, grind =]
theorem ambientSpan_top (L : IntegralLattice V) : L.ambientSpan ⊤ = ⊤ := by
  rw [ambientSpan_def, Submodule.map_top, Submodule.range_subtype]
  exact Submodule.IsFullLattice.span_eq_top

@[simp, grind =]
theorem ambientSpan_sup (L : IntegralLattice V) (S T : Submodule ℤ L) :
    L.ambientSpan (S ⊔ T) = L.ambientSpan S ⊔ L.ambientSpan T := by
  refine le_antisymm ?_ (sup_le (L.ambientSpan_mono le_sup_left) (L.ambientSpan_mono le_sup_right))
  rw [ambientSpan_def, Submodule.span_le]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨s, hs, t, ht, rfl⟩ := Submodule.mem_sup.mp hx
  exact Submodule.add_mem _ (Submodule.mem_sup_left (L.coe_mem_ambientSpan hs))
    (Submodule.mem_sup_right (L.coe_mem_ambientSpan ht))

@[simp, grind =]
theorem range_restrictMap_eq_ambientSpan (L : IntegralLattice V) (S : Submodule ℤ L) :
    LinearMap.range (L.restrictMap S) = L.ambientSpan S :=
  L.range_restrictMap S

/-- The `ℚ`-dimension of `L.ambientSpan S` equals the `ℤ`-rank of `S`. -/
theorem finrank_ambientSpan_eq_finrank (L : IntegralLattice V) (S : Submodule ℤ L) :
    Module.finrank ℚ (L.ambientSpan S) = Module.finrank ℤ S := by
  rw [← range_restrictMap_eq_ambientSpan,
    LinearMap.finrank_range_of_inj (L.restrictMap_injective S),
    ← (L.restrict S).finrank_carrier, (L.restrictCarrierEquiv S).finrank_eq]

/-- A lattice vector lies in the scalar saturation `S.saturation` if and only if its ambient image
in `V` lies in the rational span `L.ambientSpan S`. -/
theorem mem_saturation_iff_mem_ambientSpan (L : IntegralLattice V) (S : Submodule ℤ L) (x : L) :
    x ∈ S.saturation ↔ (x : V) ∈ L.ambientSpan S := by
  rw [Submodule.mem_saturation_iff, ← L.range_restrictMap_eq_ambientSpan]
  constructor
  · rintro ⟨c, hc, hcx⟩
    have hc0 : (c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (mem_nonZeroDivisors_iff_ne_zero.mp hc)
    refine ⟨(c : ℚ)⁻¹ ⊗ₜ[ℤ] ⟨c • x, hcx⟩, ?_⟩
    rw [restrictMap_tmul, Submodule.coe_smul_of_tower, ← Int.cast_smul_eq_zsmul ℚ,
      inv_smul_smul₀ hc0]
  · rintro ⟨z, hz⟩
    obtain ⟨c, hc, hcz⟩ := Submodule.IsLattice.exists_ne_zero_smul_mem ℚ (L.restrict S).carrier
      Submodule.IsFullLattice.span_eq_top z
    obtain ⟨s, hs⟩ := (L.mem_restrict_carrier_iff S (c • z)).mp hcz
    refine ⟨c, mem_nonZeroDivisors_of_ne_zero hc, ?_⟩
    have hmap : ((s : L) : V) = ((c • x : L) : V) := by
      calc ((s : L) : V) = L.restrictMap S (1 ⊗ₜ[ℤ] s) := by rw [restrictMap_tmul, one_smul]
        _ = ((c • x : L) : V) := by rw [hs, map_zsmul, hz, Submodule.coe_smul_of_tower]
    exact (Subtype.ext hmap : (s : L) = c • x) ▸ s.2

/-- The scalar saturation `S.saturation ≤ L` coincides with the preimage under `L.carrier.subtype`
of the ambient rational subspace `L.ambientSpan S`. -/
theorem saturation_eq_comap_ambientSpan (L : IntegralLattice V) (S : Submodule ℤ L) :
    S.saturation = ((L.ambientSpan S).restrictScalars ℤ).comap L.carrier.subtype := by
  ext x
  exact L.mem_saturation_iff_mem_ambientSpan S x

/-- Passing from `S` to its saturation `S.saturation` leaves the ambient rational span unchanged. -/
@[simp, grind =]
theorem ambientSpan_saturation (L : IntegralLattice V) (S : Submodule ℤ L) :
    L.ambientSpan S.saturation = L.ambientSpan S := by
  refine le_antisymm ?_ (L.ambientSpan_mono S.le_saturation)
  rw [ambientSpan_def, Submodule.span_le]
  rintro _ ⟨x, hx, rfl⟩
  exact (L.mem_saturation_iff_mem_ambientSpan S x).mp hx

/-- The saturation `S.saturation` in `L` has the same `ℤ`-rank as `S`. -/
theorem finrank_saturation (L : IntegralLattice V) (S : Submodule ℤ L) :
    Module.finrank ℤ S.saturation = Module.finrank ℤ S := by
  rw [← L.finrank_ambientSpan_eq_finrank S.saturation, L.ambientSpan_saturation S,
    L.finrank_ambientSpan_eq_finrank S]

/-- Every submodule `S ≤ L` has finite index inside its saturation `S.saturation`. -/
noncomputable instance instFiniteQuotientSaturation (L : IntegralLattice V) (S : Submodule ℤ L) :
    Finite (↥S.saturation ⧸ S.submoduleOf S.saturation) := by
  apply Submodule.finiteQuotientOfFreeOfRankEq
  rw [(Submodule.submoduleOfEquivOfLe S.le_saturation).finrank_eq, L.finrank_saturation S]

/-- Four-way characterization of primitive (`Submodule.IsSaturated`) sublattices `S ≤ L`:
scalar saturation, torsion-freeness of `L ⧸ S`, existence of a complementary `ℤ`-submodule in `L`,
and equality with the ambient rational subspace intersection `L ∩ span_ℚ(S)`. -/
theorem isSaturated_tfae (L : IntegralLattice V) (S : Submodule ℤ L) :
    List.TFAE [S.IsSaturated, Module.IsTorsionFree ℤ (L ⧸ S), (∃ C : Submodule ℤ L, IsCompl S C),
      ((L.ambientSpan S).restrictScalars ℤ).comap L.carrier.subtype = S] := by
  tfae_have 1 ↔ 2 := Submodule.isSaturated_iff_isTorsionFree_quotient
  tfae_have 1 ↔ 3 := Submodule.isSaturated_iff_exists_isCompl S
  tfae_have 1 ↔ 4 := by
    rw [Submodule.isSaturated_iff_saturation_eq_self, L.saturation_eq_comap_ambientSpan S]
  tfae_finish

/-- A submodule `S ≤ L` is saturated if and only if it equals the preimage of `L.ambientSpan S` in
`L`. -/
theorem isSaturated_iff_comap_ambientSpan_eq_self (L : IntegralLattice V) (S : Submodule ℤ L) :
    S.IsSaturated ↔ ((L.ambientSpan S).restrictScalars ℤ).comap L.carrier.subtype = S := by
  rw [Submodule.isSaturated_iff_saturation_eq_self, L.saturation_eq_comap_ambientSpan S]

/-- Without any nondegeneracy assumption on `L` or `S`, the integral orthogonal complement
`L.integralForm.orthogonal S ≤ L` is primitive (saturated) in `L`. -/
@[simp]
theorem isSaturated_orthogonal (L : IntegralLattice V) (S : Submodule ℤ L) :
    (L.integralForm.orthogonal S).IsSaturated := by
  rw [Submodule.isSaturated_iff_forall_ne_zero]
  intro c hc x hcx
  rw [LinearMap.BilinForm.mem_orthogonal_iff] at hcx ⊢
  intro y hy
  have h0 : c * L.integralForm y x = 0 := by
    simpa only [map_smul, smul_eq_mul] using hcx y hy
  exact (mul_eq_zero.mp h0).resolve_left hc

/-- Without any nondegeneracy assumption on `L` or `S`, the orthogonal complement of `S.saturation`
equals the orthogonal complement of `S`. -/
@[simp, grind =]
theorem orthogonal_saturation (L : IntegralLattice V) (S : Submodule ℤ L) :
    L.integralForm.orthogonal S.saturation = L.integralForm.orthogonal S := by
  refine le_antisymm (LinearMap.BilinForm.orthogonal_le S.le_saturation) ?_
  intro x hx
  rw [LinearMap.BilinForm.mem_orthogonal_iff] at hx ⊢
  intro y hy
  obtain ⟨c, hc, hcy⟩ := Submodule.mem_saturation_iff.mp hy
  have hc0 : (c : ℤ) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hc
  have h0 : (c : ℤ) * L.integralForm y x = 0 := by
    simpa only [LinearMap.BilinForm.smul_left, smul_eq_mul] using hx (c • y) hcy
  exact (mul_eq_zero.mp h0).resolve_left hc0

end AmbientSpanAndSaturation

/-! ## Positive and negative primitivity witnesses on `unitLattice (Fin 2)` -/

section Witnesses

/-- The rank-two standard unit lattice `unitLattice (Fin 2)` is a nontrivial carrier. -/
theorem nontrivial_unitLattice_fin_two : Nontrivial (unitLattice (Fin 2)) := by
  refine ⟨0, unitLatticeBasis (Fin 2) 0, fun h ↦ ?_⟩
  have h0 : (0 : Fin 2 → ℚ) 0 = (unitLatticeBasis (Fin 2) 0 : Fin 2 → ℚ) 0 :=
    congrFun (congrArg Subtype.val h) 0
  simp at h0

/-- Positive primitivity witness: the first coordinate line `ℤ ∙ e₀` in `unitLattice (Fin 2)` is
saturated. -/
theorem isSaturated_span_unitLatticeBasis_zero :
    (ℤ ∙ unitLatticeBasis (Fin 2) 0).IsSaturated := by
  rw [Submodule.isSaturated_iff_forall_ne_zero]
  intro c hc x hcx
  obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp hcx
  have h1 := congrArg (fun b : unitLattice (Fin 2) ↦ (unitLatticeBasis (Fin 2)).repr b 1) hk.symm
  simp only [map_zsmul, Module.Basis.repr_self, Finsupp.smul_single, Finsupp.smul_apply,
    smul_eq_mul, mul_one, Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)] at h1
  refine Submodule.mem_span_singleton.mpr ⟨(unitLatticeBasis (Fin 2)).repr x 0,
    (unitLatticeBasis (Fin 2)).repr.injective <| Finsupp.ext fun i ↦ ?_⟩
  fin_cases i
  · simp
  · simp [(mul_eq_zero.mp h1).resolve_left hc]

/-- Negative primitivity witness: the index-two sublattice `ℤ ∙ (2 • e₀)` in `unitLattice (Fin 2)`
is not saturated. -/
theorem not_isSaturated_span_two_smul_unitLatticeBasis_zero :
    ¬ (ℤ ∙ ((2 : ℤ) • unitLatticeBasis (Fin 2) 0)).IsSaturated := by
  intro hsat
  have hmem1 : unitLatticeBasis (Fin 2) 0 ∈
      (ℤ ∙ ((2 : ℤ) • unitLatticeBasis (Fin 2) 0)) :=
    Submodule.isSaturated_iff_forall_ne_zero.mp hsat (by decide : (2 : ℤ) ≠ 0)
      (Submodule.mem_span_singleton_self _)
  obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp hmem1
  rw [smul_smul] at hk
  have h0 := congrArg (fun b : unitLattice (Fin 2) ↦ (unitLatticeBasis (Fin 2)).repr b 0) hk
  simp only [map_zsmul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.single_eq_same] at h0
  omega

end Witnesses

/-! ## Double-orthogonal saturation and rank–signature additivity -/

section AmbientOrthogonal

/-- A lattice vector lies in the integral orthogonal complement `L.integralForm.orthogonal S` if
and only if its ambient image lies in `L.form.orthogonal (L.ambientSpan S)`. -/
theorem mem_orthogonal_iff_mem_form_orthogonal (L : IntegralLattice V) (S : Submodule ℤ L)
    (x : L) :
    x ∈ L.integralForm.orthogonal S ↔ (x : V) ∈ L.form.orthogonal (L.ambientSpan S) := by
  rw [LinearMap.BilinForm.mem_orthogonal_iff, LinearMap.BilinForm.mem_orthogonal_iff,
    ambientSpan_def]
  constructor
  · intro hx v hv
    refine (Submodule.span_le (p := LinearMap.ker (L.form.flip (x : V)))).mpr ?_ hv
    rintro _ ⟨y, hy, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.BilinForm.flip_apply,
      L.carrier.subtype_apply, ← L.integralForm_cast, hx y hy, Int.cast_zero]
  · intro hx y hy
    exact Int.cast_injective (α := ℚ) ((L.integralForm_cast y x).trans
      ((hx (y : V) (Submodule.subset_span ⟨y, hy, rfl⟩)).trans Int.cast_zero.symm))

/-- `L.integralForm.orthogonal S` equals the preimage of `L.form.orthogonal (L.ambientSpan S)`. -/
theorem orthogonal_eq_comap_form_orthogonal (L : IntegralLattice V) (S : Submodule ℤ L) :
    L.integralForm.orthogonal S =
      ((L.form.orthogonal (L.ambientSpan S)).restrictScalars ℤ).comap L.carrier.subtype := by
  ext x
  exact L.mem_orthogonal_iff_mem_form_orthogonal S x

/-- Clearing denominators identifies the ambient rational span of `L.integralForm.orthogonal S`
with the rational orthogonal complement `L.form.orthogonal (L.ambientSpan S)`. -/
@[simp, grind =]
theorem ambientSpan_orthogonal_eq_form_orthogonal (L : IntegralLattice V) (S : Submodule ℤ L) :
    L.ambientSpan (L.integralForm.orthogonal S) = L.form.orthogonal (L.ambientSpan S) := by
  refine le_antisymm ?_ ?_
  · rw [ambientSpan_def, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    exact (L.mem_orthogonal_iff_mem_form_orthogonal S x).mp hx
  · intro v hv
    obtain ⟨c, hc, hcv⟩ := Submodule.IsLattice.exists_ne_zero_smul_mem ℚ L.carrier
      Submodule.IsFullLattice.span_eq_top v
    have hc0 : (c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc
    let w : L := ⟨c • v, hcv⟩
    have hw : w ∈ L.integralForm.orthogonal S := by
      rw [L.mem_orthogonal_iff_mem_form_orthogonal]
      change c • v ∈ L.form.orthogonal (L.ambientSpan S)
      rw [← Int.cast_smul_eq_zsmul ℚ]
      exact (L.form.orthogonal (L.ambientSpan S)).smul_mem (c : ℚ) hv
    have hv_eq : (c : ℚ)⁻¹ • (w : V) = v := by
      change (c : ℚ)⁻¹ • (c • v) = v
      rw [← Int.cast_smul_eq_zsmul ℚ, inv_smul_smul₀ hc0]
    exact hv_eq ▸ (L.ambientSpan (L.integralForm.orthogonal S)).smul_mem (c : ℚ)⁻¹
      (L.coe_mem_ambientSpan hw)

/-- The restricted lattice `L.restrict S` is nondegenerate if and only if the ambient rational
bilinear form `L.form` is nondegenerate on `L.ambientSpan S`. -/
theorem isNondegenerate_restrict_iff (L : IntegralLattice V) (S : Submodule ℤ L) :
    (L.restrict S).IsNondegenerate ↔ (L.form.restrict (L.ambientSpan S)).Nondegenerate := by
  have := L.finiteDimensional
  have := (L.restrict S).finiteDimensional
  let e : ℚ ⊗[ℤ] S ≃ₗ[ℚ] L.ambientSpan S :=
    (LinearEquiv.ofInjective (L.restrictMap S) (L.restrictMap_injective S)).trans
      (LinearEquiv.ofEq _ _ (L.range_restrictMap_eq_ambientSpan S))
  have he (x : ℚ ⊗[ℤ] S) : (e x : V) = L.restrictMap S x := rfl
  constructor
  · intro h
    refine LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft fun x hx ↦ e.symm.injective ?_
    rw [map_zero]
    refine h.nondegenerate.1 (e.symm x) fun y ↦ ?_
    rw [← L.form_restrictMap S, ← he, e.apply_symm_apply, ← he]
    exact hx (e y)
  · intro h
    refine ⟨LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft fun x hx ↦ e.injective ?_⟩
    rw [map_zero]
    refine h.1 (e x) fun y ↦ ?_
    change L.form (e x : V) (y : V) = 0
    rw [← e.apply_symm_apply y, he, he, L.form_restrictMap S]
    exact hx (e.symm y)

/-- Restriction of an even integral lattice to any `ℤ`-submodule of its carrier is even. -/
theorem IsEven.restrict {L : IntegralLattice V} (hL : L.IsEven) (S : Submodule ℤ L) :
    (L.restrict S).IsEven :=
  (L.isEven_restrict_iff S).mpr fun s ↦
    (L.even_integralNorm_iff s.1).mpr (hL.exists_norm_eq_two_mul s.1)

end AmbientOrthogonal

section DoubleOrthogonal

variable (L : IntegralLattice V) [L.IsNondegenerate] (S : Submodule ℤ L)

/-- In a nondegenerate integral lattice, the `ℤ`-ranks of `S` and `L.integralForm.orthogonal S`
sum to the `ℤ`-rank of `L`. -/
theorem finrank_add_finrank_orthogonal :
    Module.finrank ℤ S + Module.finrank ℤ (L.integralForm.orthogonal S) = Module.finrank ℤ L := by
  have := L.finiteDimensional
  rw [← L.finrank_ambientSpan_eq_finrank S,
    ← L.finrank_ambientSpan_eq_finrank (L.integralForm.orthogonal S),
    L.ambientSpan_orthogonal_eq_form_orthogonal S, L.finrank_carrier]
  have horth := L.form.finrank_add_finrank_orthogonal' (L.ambientSpan S)
  rw [L.form_nondegenerate.ker_eq_bot, inf_bot_eq, finrank_bot, add_zero] at horth
  exact horth

/-- In a nondegenerate integral lattice, the double orthogonal complement of `S` equals the scalar
saturation `S.saturation`. -/
@[simp, grind =]
theorem orthogonal_orthogonal_eq_saturation :
    L.integralForm.orthogonal (L.integralForm.orthogonal S) = S.saturation := by
  have := L.finiteDimensional
  ext x
  rw [L.mem_orthogonal_iff_mem_form_orthogonal, L.ambientSpan_orthogonal_eq_form_orthogonal,
    L.form.orthogonal_orthogonal L.form_nondegenerate L.isSymm.isRefl,
    L.mem_saturation_iff_mem_ambientSpan]

/-- In a nondegenerate integral lattice, a submodule `S ≤ L` equals its double orthogonal
complement if and only if `S` is primitive (`S.IsSaturated`). -/
theorem orthogonal_orthogonal_eq_self_iff :
    L.integralForm.orthogonal (L.integralForm.orthogonal S) = S ↔ S.IsSaturated := by
  rw [L.orthogonal_orthogonal_eq_saturation S, Submodule.isSaturated_iff_saturation_eq_self]

end DoubleOrthogonal

section NondegenerateRestrict

variable (L : IntegralLattice V) (S : Submodule ℤ L) [(L.restrict S).IsNondegenerate]

/-- When `L.restrict S` is nondegenerate, `L.ambientSpan S` and
`L.ambientSpan (L.integralForm.orthogonal S)` are complementary subspaces of `V`. -/
theorem isCompl_ambientSpan_orthogonal :
    IsCompl (L.ambientSpan S) (L.ambientSpan (L.integralForm.orthogonal S)) := by
  have := L.finiteDimensional
  rw [L.ambientSpan_orthogonal_eq_form_orthogonal]
  exact L.form.isCompl_orthogonal_of_restrict_nondegenerate L.isSymm.isRefl
    ((L.isNondegenerate_restrict_iff S).mp inferInstance)

/-- A nondegenerate sublattice `S ≤ L` is disjoint from its orthogonal complement in `L`. -/
theorem disjoint_orthogonal_of_restrict_nondegenerate :
    Disjoint S (L.integralForm.orthogonal S) :=
  Submodule.disjoint_def.mpr fun x hxS hxT ↦ Subtype.ext <|
    Submodule.disjoint_def.mp (L.isCompl_ambientSpan_orthogonal S).disjoint (x : V)
      (L.coe_mem_ambientSpan hxS) (L.coe_mem_ambientSpan hxT)

/-- A nondegenerate sublattice `S ≤ L` intersects its orthogonal complement trivially. -/
@[simp]
theorem inf_orthogonal_eq_bot_of_restrict_nondegenerate :
    S ⊓ L.integralForm.orthogonal S = ⊥ :=
  (L.disjoint_orthogonal_of_restrict_nondegenerate S).eq_bot

/-- For a nondegenerate sublattice `S ≤ L`, the embedded orthogonal sum `S ⊔ S^⊥` is a full-rank
`ℤ`-lattice in the ambient rational space `V`. -/
instance instIsLatticeMapSupOrthogonal :
    ((S ⊔ L.integralForm.orthogonal S).map L.carrier.subtype).IsLattice ℚ :=
  Submodule.IsLattice.of_fg ℚ (Submodule.FG.map _ (Module.Finite.iff_fg.mp inferInstance))

/-- Full-lattice instance for `(S ⊔ S^⊥).map L.carrier.subtype` in `V`. -/
instance instIsFullLatticeMapSupOrthogonal :
    ((S ⊔ L.integralForm.orthogonal S).map L.carrier.subtype).IsFullLattice ℚ where
  toIsLattice := L.instIsLatticeMapSupOrthogonal S
  span_eq_top := by
    rw [← ambientSpan_def, L.ambientSpan_sup, (L.isCompl_ambientSpan_orthogonal S).sup_eq_top]

/-- The `ℤ`-rank of `S ⊔ L.integralForm.orthogonal S` equals `Module.finrank ℤ L` whenever
`L.restrict S` is nondegenerate. -/
theorem finrank_sup_orthogonal_eq_finrank :
    Module.finrank ℤ ↥(S ⊔ L.integralForm.orthogonal S) = Module.finrank ℤ L := by
  rw [(Submodule.equivMapOfInjective L.carrier.subtype L.carrier.injective_subtype _).finrank_eq,
    Submodule.finrank_eq_finrank ℚ ((S ⊔ L.integralForm.orthogonal S).map L.carrier.subtype)
      Submodule.IsFullLattice.span_eq_top,
    L.finrank_carrier]

/-- Every submodule `S ≤ L` with nondegenerate restriction has finite-index sum `S ⊔ S^⊥` in `L`. -/
noncomputable instance instFiniteQuotientSupOrthogonal :
    Finite (L ⧸ (S ⊔ L.integralForm.orthogonal S)) :=
  Submodule.finiteQuotientOfFreeOfRankEq _ (L.finrank_sup_orthogonal_eq_finrank S)

/-- Bijectivity of `(L.restrictMap S).coprod (L.restrictMap (L.integralForm.orthogonal S))`. -/
theorem restrictMap_coprod_bijective :
    Function.Bijective ((L.restrictMap S).coprod
      (L.restrictMap (L.integralForm.orthogonal S))) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_coprod_of_disjoint_range,
      LinearMap.ker_eq_bot.mpr (L.restrictMap_injective S),
      LinearMap.ker_eq_bot.mpr (L.restrictMap_injective _), Submodule.prod_bot]
    rw [L.range_restrictMap_eq_ambientSpan, L.range_restrictMap_eq_ambientSpan]
    exact (L.isCompl_ambientSpan_orthogonal S).disjoint
  · rw [← LinearMap.range_eq_top, LinearMap.range_coprod,
      L.range_restrictMap_eq_ambientSpan, L.range_restrictMap_eq_ambientSpan]
    exact (L.isCompl_ambientSpan_orthogonal S).sup_eq_top

/-- Canonical rational form isometry from `L|_S ⊥ L|_S^⊥` onto `(V, L.form)`. -/
noncomputable def restrictOrthogonalSumAmbientIsometry :
    ((L.restrict S).orthogonalSum (L.restrict (L.integralForm.orthogonal S))).form.IsometryEquiv
      L.form where
  toLinearEquiv := LinearEquiv.ofBijective
    ((L.restrictMap S).coprod (L.restrictMap (L.integralForm.orthogonal S)))
    (L.restrictMap_coprod_bijective S)
  map_app' p q := by
    rw [orthogonalSum_form, LinearMap.BilinForm.prod_apply]
    change L.form (L.restrictMap S p.1 + L.restrictMap (L.integralForm.orthogonal S) p.2)
        (L.restrictMap S q.1 + L.restrictMap (L.integralForm.orthogonal S) q.2) =
      (L.restrict S).form p.1 q.1 +
        (L.restrict (L.integralForm.orthogonal S)).form p.2 q.2
    have hmemS (u : ℚ ⊗[ℤ] S) : L.restrictMap S u ∈ L.ambientSpan S := by
      rw [← L.range_restrictMap_eq_ambientSpan]; exact LinearMap.mem_range_self _ u
    have hmemT (w : ℚ ⊗[ℤ] (L.integralForm.orthogonal S)) :
        L.restrictMap (L.integralForm.orthogonal S) w ∈ L.form.orthogonal (L.ambientSpan S) := by
      rw [← L.ambientSpan_orthogonal_eq_form_orthogonal, ← L.range_restrictMap_eq_ambientSpan]
      exact LinearMap.mem_range_self _ w
    have h12 : L.form (L.restrictMap S p.1)
        (L.restrictMap (L.integralForm.orthogonal S) q.2) = 0 := hmemT q.2 _ (hmemS p.1)
    have h21 : L.form (L.restrictMap (L.integralForm.orthogonal S) p.2)
        (L.restrictMap S q.1) = 0 := L.isSymm.eq _ _ ▸ hmemT p.2 _ (hmemS q.1)
    simp only [map_add, LinearMap.add_apply, h12, h21, add_zero, zero_add, L.form_restrictMap]

/-- Canonical lattice isometry from the external orthogonal sum
`(L.restrict S).orthogonalSum (L.restrict (L.integralForm.orthogonal S))` onto the full restriction
of `L` to the embedded sum `(S ⊔ L.integralForm.orthogonal S).map L.carrier.subtype`. -/
noncomputable def restrictOrthogonalSumIsometry :
    Isometry ((L.restrict S).orthogonalSum (L.restrict (L.integralForm.orthogonal S)))
      (L.restrictFull ((S ⊔ L.integralForm.orthogonal S).map L.carrier.subtype)
        (L.carrier.map_subtype_le _)) where
  toIsometryEquiv :=
    { toLinearEquiv := (L.restrictOrthogonalSumAmbientIsometry S).toLinearEquiv
      map_app' := fun p q ↦ by
        rw [restrictFull_form]
        exact (L.restrictOrthogonalSumAmbientIsometry S).map_app q p }
  map_carrier := by
    have hgoal :
        ((L.restrict S).orthogonalSum (L.restrict (L.integralForm.orthogonal S))).carrier.map
          (((L.restrictOrthogonalSumAmbientIsometry S).toLinearEquiv.restrictScalars
            ℤ).toLinearMap) =
        (S ⊔ L.integralForm.orthogonal S).map L.carrier.subtype := by
      rw [orthogonalSum_carrier, Submodule.map_sup, ← L.map_restrictMap_restrict_carrier S,
        ← L.map_restrictMap_restrict_carrier (L.integralForm.orthogonal S)]
      ext v
      simp only [Submodule.mem_map, Submodule.mem_prod, Submodule.mem_sup]
      exact ⟨fun ⟨⟨a, b⟩, ⟨ha, hb⟩, h⟩ ↦ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, h⟩,
        fun ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, h⟩ ↦ ⟨(a, b), ⟨ha, hb⟩, h⟩⟩
    exact hgoal.trans (L.restrictFull_carrier _ _).symm

@[simp]
theorem restrictOrthogonalSumIsometry_apply
    (p : (ℚ ⊗[ℤ] S) × (ℚ ⊗[ℤ] (L.integralForm.orthogonal S))) :
    L.restrictOrthogonalSumIsometry S p =
      L.restrictMap S p.1 + L.restrictMap (L.integralForm.orthogonal S) p.2 :=
  rfl

/-- Additivity of `sigPos` across a nondegenerate sublattice and its orthogonal complement. -/
theorem sigPos_eq_add_orthogonal :
    L.sigPos = (L.restrict S).sigPos + (L.restrict (L.integralForm.orthogonal S)).sigPos := by
  rw [L.sigPos_eq_of_equivalent ⟨(L.restrictOrthogonalSumAmbientIsometry S).symm⟩,
    sigPos_orthogonalSum]

/-- Additivity of `sigNull` across a nondegenerate sublattice and its orthogonal complement. -/
theorem sigNull_eq_add_orthogonal :
    L.sigNull = (L.restrict S).sigNull + (L.restrict (L.integralForm.orthogonal S)).sigNull := by
  rw [L.sigNull_eq_of_equivalent ⟨(L.restrictOrthogonalSumAmbientIsometry S).symm⟩,
    sigNull_orthogonalSum]

/-- Additivity of `sigNeg` across a nondegenerate sublattice and its orthogonal complement. -/
theorem sigNeg_eq_add_orthogonal :
    L.sigNeg = (L.restrict S).sigNeg + (L.restrict (L.integralForm.orthogonal S)).sigNeg := by
  rw [L.sigNeg_eq_of_equivalent ⟨(L.restrictOrthogonalSumAmbientIsometry S).symm⟩,
    sigNeg_orthogonalSum]

end NondegenerateRestrict

section NondegenerateBoth

variable (L : IntegralLattice V) [L.IsNondegenerate] (S : Submodule ℤ L)
  [(L.restrict S).IsNondegenerate]

/-- When both `L` and `L.restrict S` are nondegenerate, the restriction to the orthogonal complement
`L.integralForm.orthogonal S` is also nondegenerate. -/
instance instIsNondegenerateRestrictOrthogonal :
    (L.restrict (L.integralForm.orthogonal S)).IsNondegenerate := by
  have := L.finiteDimensional
  rw [L.isNondegenerate_restrict_iff, L.ambientSpan_orthogonal_eq_form_orthogonal]
  exact LinearMap.BilinForm.nondegenerate_restrict_orthogonal_of_isCompl L.isSymm.isRefl
    L.form_nondegenerate (L.ambientSpan_orthogonal_eq_form_orthogonal S ▸
      L.isCompl_ambientSpan_orthogonal S)

/-- Componentwise signature additivity across `S` and `L.integralForm.orthogonal S` in a
nondegenerate integral lattice `L`. -/
theorem signature_eq_orthogonal :
    L.signature =
      ((L.restrict S).sigPos + (L.restrict (L.integralForm.orthogonal S)).sigPos, 0,
        (L.restrict S).sigNeg + (L.restrict (L.integralForm.orthogonal S)).sigNeg) := by
  have hnull : L.sigNull = 0 := Nat.eq_zero_of_not_pos fun h ↦
    L.isDegenerate_iff_not_nondegenerate.mp (L.isDegenerate_iff_sigNull_pos.mpr h)
      L.form_nondegenerate
  rw [signature, L.sigPos_eq_add_orthogonal S, hnull, L.sigNeg_eq_add_orthogonal S]

end NondegenerateBoth

/-! ## Nikulin's unimodular orthogonal-complement discriminant anti-isometry -/

section UnimodularComplement

private theorem exists_isometry_neg_mem_iff_of_bilinear_isLagrangian
    (A B : FiniteBilinearModule) (hA : A.IsNondegenerate) (hB : B.IsNondegenerate)
    {H : AddSubgroup (A.carrier × B.carrier)}
    (hH : (A.prod B).IsLagrangian H)
    (hleft : ∀ x : A, (x, 0) ∈ H → x = 0)
    (hright : ∀ y : B, (0, y) ∈ H → y = 0) :
    ∃ e : FiniteBilinearModule.Isometry A B.neg, ∀ x y, (x, y) ∈ H ↔ e x = y := by
  let π₁ : H →+ A := (AddMonoidHom.fst A B).comp H.subtype
  let π₂ : H →+ B := (AddMonoidHom.snd A B).comp H.subtype
  have h₁ : Function.Injective π₁ := (injective_iff_map_eq_zero π₁).mpr
    fun ⟨⟨_, y⟩, hxy⟩ hx ↦ Subtype.ext (Prod.ext hx (hright y (hx ▸ hxy)))
  have h₂ : Function.Injective π₂ := (injective_iff_map_eq_zero π₂).mpr
    fun ⟨⟨x, _⟩, hxy⟩ hy ↦ Subtype.ext (Prod.ext (hleft x (hy ▸ hxy)) hy)
  have hsq : Nat.card H * Nat.card H = Nat.card A * Nat.card B := by
    rw [← pow_two, FiniteBilinearModule.IsLagrangian.card_sq _ hH
      ((A.isNondegenerate_prod B).mpr ⟨hA, hB⟩)]
    exact Nat.card_prod A B
  have hHA := Nat.card_le_card_of_injective π₁ h₁
  have hHB := Nat.card_le_card_of_injective π₂ h₂
  have hpos : 0 < Nat.card H := Nat.card_pos
  obtain ⟨e, hHe⟩ := AddSubgroup.exists_addEquiv_eq_graph
    ((Nat.bijective_iff_injective_and_card π₁).mpr ⟨h₁, by nlinarith⟩)
    ((Nat.bijective_iff_injective_and_card π₂).mpr ⟨h₂, by nlinarith⟩)
  have hpair (x y : A) : B.neg.pairing (e x) (e y) = A.pairing x y := by
    have hiso := (A.prod B).isIsotropic_def.mp hH.isIsotropic
    have hx_mem : ((x, e x) : A.carrier × B.carrier) ∈ H := hHe ▸ AddMonoidHom.mem_graph.mpr rfl
    have hy_mem : ((y, e y) : A.carrier × B.carrier) ∈ H := hHe ▸ AddMonoidHom.mem_graph.mpr rfl
    have hxy := hiso (x, e x) hx_mem (y, e y) hy_mem
    rw [A.prod_pairing B] at hxy
    exact (B.neg_pairing _ _).trans (neg_eq_iff_eq_neg.mpr (eq_neg_of_add_eq_zero_right hxy))
  exact ⟨⟨e, hpair⟩, fun x y ↦ hHe ▸ AddMonoidHom.mem_graph⟩

variable (L : IntegralLattice V) (S : Submodule ℤ L) [(L.restrict S).IsNondegenerate]

/-- The lattice `L` transported along the inverse of `L.restrictOrthogonalSumIsometry S` into the
orthogonal-sum ambient space `(ℚ ⊗[ℤ] S) × (ℚ ⊗[ℤ] (L.integralForm.orthogonal S))`, realizing `L`
as an overlattice of `(L.restrict S).orthogonalSum (L.restrict (L.integralForm.orthogonal S))`. -/
noncomputable def unimodularComplementOverlattice :
    IntegralLattice ((ℚ ⊗[ℤ] S) × (ℚ ⊗[ℤ] (L.integralForm.orthogonal S))) :=
  L.transport (L.restrictOrthogonalSumIsometry S :
    ((ℚ ⊗[ℤ] S) × (ℚ ⊗[ℤ] (L.integralForm.orthogonal S))) ≃ₗ[ℚ] V).symm

/-- Definitional expansion of `TauCeti.IntegralLattice.unimodularComplementOverlattice`. -/
theorem unimodularComplementOverlattice_def :
    L.unimodularComplementOverlattice S =
      L.transport (L.restrictOrthogonalSumIsometry S :
        ((ℚ ⊗[ℤ] S) × (ℚ ⊗[ℤ] (L.integralForm.orthogonal S))) ≃ₗ[ℚ] V).symm :=
  rfl

@[simp, grind =]
theorem mem_unimodularComplementOverlattice_carrier_iff
    (p : (ℚ ⊗[ℤ] S) × (ℚ ⊗[ℤ] (L.integralForm.orthogonal S))) :
    p ∈ (L.unimodularComplementOverlattice S).carrier ↔
      L.restrictMap S p.1 + L.restrictMap (L.integralForm.orthogonal S) p.2 ∈ L.carrier := by
  rw [unimodularComplementOverlattice_def, transport_carrier, Submodule.mem_map_equiv]
  change L.restrictOrthogonalSumIsometry S p ∈ L.carrier ↔ _
  rw [restrictOrthogonalSumIsometry_apply]

@[simp, grind =]
theorem unimodularComplementOverlattice_form :
    (L.unimodularComplementOverlattice S).form =
      ((L.restrict S).orthogonalSum (L.restrict (L.integralForm.orthogonal S))).form := by
  apply LinearMap.BilinForm.ext
  intro p q
  rw [unimodularComplementOverlattice_def, transport_form, LinearMap.BilinForm.comp_apply]
  simp only [LinearEquiv.symm_symm, LinearEquiv.coe_toLinearMap]
  change L.form (L.restrictOrthogonalSumIsometry S p) (L.restrictOrthogonalSumIsometry S q) = _
  have h := (L.restrictOrthogonalSumIsometry S).map_app p q
  rwa [L.restrictFull_form] at h

/-- The orthogonal sum `(L.restrict S) ⊥ (L.restrict S^⊥)` sits inside
`L.unimodularComplementOverlattice S`. -/
theorem orthogonalSum_carrier_le_unimodularComplementOverlattice :
    ((L.restrict S).orthogonalSum (L.restrict (L.integralForm.orthogonal S))).carrier ≤
      (L.unimodularComplementOverlattice S).carrier := by
  intro p hp
  rw [unimodularComplementOverlattice_def, transport_carrier, Submodule.mem_map_equiv]
  have hp' : L.restrictOrthogonalSumIsometry S p ∈
      (L.restrictFull ((S ⊔ L.integralForm.orthogonal S).map L.carrier.subtype)
        (L.carrier.map_subtype_le _)).carrier :=
    ((L.restrictOrthogonalSumIsometry S).apply_mem_carrier_iff p).mpr hp
  rw [L.restrictFull_carrier] at hp'
  exact L.carrier.map_subtype_le _ hp'

/-- When `L` is unimodular, `L.unimodularComplementOverlattice S` is unimodular. -/
theorem isUnimodular_unimodularComplementOverlattice {L : IntegralLattice V}
    (hL : L.IsUnimodular) (S : Submodule ℤ L) [(L.restrict S).IsNondegenerate] :
    (L.unimodularComplementOverlattice S).IsUnimodular :=
  (L.transportIsometry _).isUnimodular_iff.mp hL

/-- When `L` is even, `L.unimodularComplementOverlattice S` is even. -/
theorem isEven_unimodularComplementOverlattice {L : IntegralLattice V}
    (hLeven : L.IsEven) (S : Submodule ℤ L) [(L.restrict S).IsNondegenerate] :
    (L.unimodularComplementOverlattice S).IsEven :=
  (L.transportIsometry _).isEven_iff.mp hLeven

private theorem mem_restrict_carrier_of_restrictMap_mem_carrier {L : IntegralLattice V}
    {M : Submodule ℤ L} (hM : M.IsSaturated) {z : ℚ ⊗[ℤ] M}
    (hz : L.restrictMap M z ∈ L.carrier) : z ∈ (L.restrict M).carrier := by
  let vL : L := ⟨L.restrictMap M z, hz⟩
  have hv_span : (vL : V) ∈ L.ambientSpan M := by
    rw [← L.range_restrictMap_eq_ambientSpan]; exact LinearMap.mem_range_self _ z
  have hvM : vL ∈ M := (Submodule.isSaturated_iff_saturation_eq_self.mp hM) ▸
    (L.mem_saturation_iff_mem_ambientSpan M vL).mpr hv_span
  have hz_eq : (1 : ℚ) ⊗ₜ[ℤ] (⟨vL, hvM⟩ : M) = z :=
    L.restrictMap_injective M (by rw [restrictMap_tmul, one_smul])
  exact (L.mem_restrict_carrier_iff M z).mpr ⟨⟨vL, hvM⟩, hz_eq⟩

/-- When `S` is primitive in `L`, `L.unimodularComplementOverlattice S` intersects the first
coordinate factor in `(L.restrict S).carrier`. -/
theorem mem_unimodularComplementOverlattice_left_iff {L : IntegralLattice V}
    {S : Submodule ℤ L} (hS : S.IsSaturated) [(L.restrict S).IsNondegenerate]
    (x : ℚ ⊗[ℤ] S) :
    (x, 0) ∈ (L.unimodularComplementOverlattice S).carrier ↔ x ∈ (L.restrict S).carrier := by
  refine ⟨fun hx ↦ mem_restrict_carrier_of_restrictMap_mem_carrier hS ?_, fun hx ↦ ?_⟩
  · simpa only [mem_unimodularComplementOverlattice_carrier_iff, map_zero, add_zero] using hx
  · apply L.orthogonalSum_carrier_le_unimodularComplementOverlattice S
    rw [orthogonalSum_carrier, Submodule.mem_prod]
    exact ⟨hx, zero_mem _⟩

/-- `L.unimodularComplementOverlattice S` intersects the second coordinate factor in
`(L.restrict (L.integralForm.orthogonal S)).carrier`. -/
theorem mem_unimodularComplementOverlattice_right_iff
    (y : ℚ ⊗[ℤ] (L.integralForm.orthogonal S)) :
    (0, y) ∈ (L.unimodularComplementOverlattice S).carrier ↔
      y ∈ (L.restrict (L.integralForm.orthogonal S)).carrier := by
  refine ⟨fun hy ↦ mem_restrict_carrier_of_restrictMap_mem_carrier (L.isSaturated_orthogonal S) ?_,
    fun hy ↦ ?_⟩
  · simpa only [mem_unimodularComplementOverlattice_carrier_iff, map_zero, zero_add] using hy
  · apply L.orthogonalSum_carrier_le_unimodularComplementOverlattice S
    rw [orthogonalSum_carrier, Submodule.mem_prod]
    exact ⟨zero_mem _, hy⟩

section UnimodularDuality

variable [L.IsNondegenerate]

/-- Existence and dual-representative characterization of the bilinear discriminant anti-isometry
for a primitive nondegenerate sublattice of a unimodular lattice. -/
theorem exists_unimodularComplementBilinearIsometry
    (hL : L.IsUnimodular) (hS : S.IsSaturated) :
    ∃ θ : FiniteBilinearModule.Isometry
      (L.restrict S).discriminantBilinearModule
      (L.restrict (L.integralForm.orthogonal S)).discriminantBilinearModule.neg,
      ∀ (x : (L.restrict S).dualCarrier)
        (y : (L.restrict (L.integralForm.orthogonal S)).dualCarrier),
        θ (Submodule.Quotient.mk x) = Submodule.Quotient.mk y ↔
          L.restrictMap S x.1 + L.restrictMap (L.integralForm.orthogonal S) y.1 ∈ L.carrier := by
  set T := L.integralForm.orthogonal S
  set L_S := L.restrict S
  set L_T := L.restrict T
  set O := L_S.orthogonalSum L_T
  set N := L.unimodularComplementOverlattice S
  have hform : N.form = O.form := L.unimodularComplementOverlattice_form S
  have hle : O.carrier ≤ N.carrier := L.orthogonalSum_carrier_le_unimodularComplementOverlattice S
  have hNu : N.IsUnimodular := isUnimodular_unimodularComplementOverlattice hL S
  set P := N.toIntermediateCarrier hform hle
  have hPc : P.1 = N.carrier := N.coe_toIntermediateCarrier hform hle
  have hPi : IntermediateCarrier.IsIntegral P := N.isIntegral_toIntermediateCarrier hform hle
  have hPN : hPi.toIntegralLattice = N := N.toIntegralLattice_toIntermediateCarrier hform hle hPi
  have hlag : O.discriminantBilinearModule.IsLagrangian (O.discriminantSubgroup P) :=
    hPi.isUnimodular_toIntegralLattice_iff_isLagrangian.mp (hPN.symm ▸ hNu)
  have hlag' :=
    (FiniteBilinearModule.Isometry.isLagrangian_map_iff O.discriminantBilinearModule
      (L_S.discriminantBilinearIsometryOrthogonalSum L_T)
      (O.discriminantSubgroup P)).mpr hlag
  rw [discriminantBilinearIsometryOrthogonalSum_toAddEquiv] at hlag'
  have hmem (x : L_S.dualCarrier) (y : L_T.dualCarrier) :
      ((Submodule.Quotient.mk x, Submodule.Quotient.mk y) :
          L_S.DiscriminantGroup × L_T.DiscriminantGroup) ∈
        (O.discriminantSubgroup P).map
          (L_S.discriminantGroupOrthogonalSumEquiv L_T).toAddEquiv.toAddMonoidHom ↔
      ((x : ℚ ⊗[ℤ] S), (y : ℚ ⊗[ℤ] T)) ∈ N.carrier := by
    set z := (L_S.orthogonalSumDualCarrierEquiv L_T).symm (x, y)
    have hz : (L_S.discriminantGroupOrthogonalSumEquiv L_T).toAddEquiv.toAddMonoidHom
        (Submodule.Quotient.mk z) = (Submodule.Quotient.mk x, Submodule.Quotient.mk y) := by
      simp [z]
    rw [← hz, AddSubgroup.mem_map_iff_mem (AddEquiv.injective _),
      O.mk_mem_discriminantSubgroup_iff, coe_orthogonalSumDualCarrierEquiv_symm_apply, hPc]
  obtain ⟨θ, hθ⟩ := exists_isometry_neg_mem_iff_of_bilinear_isLagrangian
    L_S.discriminantBilinearModule L_T.discriminantBilinearModule
    L_S.isNondegenerate_discriminantBilinearModule
    L_T.isNondegenerate_discriminantBilinearModule hlag'
    (fun a ↦ Submodule.Quotient.induction_on _ a fun x ha ↦
      (L_S.discriminantGroup_mk_eq_zero_iff x).mpr
        ((mem_unimodularComplementOverlattice_left_iff hS _).mp ((hmem x 0).mp ha)))
    (fun b ↦ Submodule.Quotient.induction_on _ b fun y hb ↦
      (L_T.discriminantGroup_mk_eq_zero_iff y).mpr
        ((L.mem_unimodularComplementOverlattice_right_iff S _).mp ((hmem 0 y).mp hb)))
  exact ⟨θ, fun x y ↦
    ((hθ (Submodule.Quotient.mk x) (Submodule.Quotient.mk y)).symm.trans (hmem x y)).trans
      (L.mem_unimodularComplementOverlattice_carrier_iff S (x.1, y.1))⟩

/-- **Nikulin's Bilinear Unimodular Complement Anti-Isometry** between the discriminant bilinear
module of `L.restrict S` and the negated discriminant bilinear module of `L.restrict S^⊥`. -/
noncomputable def unimodularComplementBilinearIsometry
    (hL : L.IsUnimodular) (hS : S.IsSaturated) :
    FiniteBilinearModule.Isometry
      (L.restrict S).discriminantBilinearModule
      (L.restrict (L.integralForm.orthogonal S)).discriminantBilinearModule.neg :=
  (L.exists_unimodularComplementBilinearIsometry S hL hS).choose

/-- Characterization of `unimodularComplementBilinearIsometry` on dual-carrier representatives:
two classes `[x] ∈ A_{L|_S}` and `[y] ∈ A_{L|_T}` correspond under the anti-isometry if and only if
their ambient sum in `V` lies in `L.carrier`. -/
@[simp]
theorem unimodularComplementBilinearIsometry_mk_eq_mk_iff
    (hL : L.IsUnimodular) (hS : S.IsSaturated)
    (x : (L.restrict S).dualCarrier)
    (y : (L.restrict (L.integralForm.orthogonal S)).dualCarrier) :
    L.unimodularComplementBilinearIsometry S hL hS (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk y ↔
      L.restrictMap S x.1 + L.restrictMap (L.integralForm.orthogonal S) y.1 ∈ L.carrier :=
  (L.exists_unimodularComplementBilinearIsometry S hL hS).choose_spec x y

/-- Uniqueness of `unimodularComplementBilinearIsometry` from its ambient-sum graph condition. -/
theorem eq_unimodularComplementBilinearIsometry_of_mk_iff
    (hL : L.IsUnimodular) (hS : S.IsSaturated)
    (f : (L.restrict S).DiscriminantGroup →
      (L.restrict (L.integralForm.orthogonal S)).DiscriminantGroup)
    (hf : ∀ (x : (L.restrict S).dualCarrier)
      (y : (L.restrict (L.integralForm.orthogonal S)).dualCarrier),
      f (Submodule.Quotient.mk x) = Submodule.Quotient.mk y ↔
        L.restrictMap S x.1 + L.restrictMap (L.integralForm.orthogonal S) y.1 ∈ L.carrier) :
    f = L.unimodularComplementBilinearIsometry S hL hS := by
  funext a
  induction a using Submodule.Quotient.induction_on with
  | _ x =>
    obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (f (Submodule.Quotient.mk x))
    rw [← hy]
    exact ((L.unimodularComplementBilinearIsometry_mk_eq_mk_iff S hL hS x y).mpr
      ((hf x y).mp hy.symm)).symm

/-- A primitive nondegenerate sublattice of a unimodular lattice has the same discriminant as its
orthogonal complement. -/
theorem discriminant_restrict_eq_discriminant_orthogonal
    (hL : L.IsUnimodular) (hS : S.IsSaturated) :
    (L.restrict S).discriminant = (L.restrict (L.integralForm.orthogonal S)).discriminant := by
  rw [← (L.restrict S).natCard_discriminantGroup,
    ← (L.restrict (L.integralForm.orthogonal S)).natCard_discriminantGroup]
  exact Nat.card_congr (L.unimodularComplementBilinearIsometry S hL hS).toAddEquiv.toEquiv

/-- In a unimodular lattice `L`, the index `[L : S ⊕ S^⊥]` equals `(L.restrict S).discriminant` for
every primitive nondegenerate sublattice `S ≤ L`. -/
theorem natCard_quotient_sup_orthogonal_eq_discriminant
    (hL : L.IsUnimodular) (hS : S.IsSaturated) :
    Nat.card (L ⧸ (S ⊔ L.integralForm.orthogonal S)) = (L.restrict S).discriminant := by
  let M : IntegralLattice V :=
    L.restrictFull ((S ⊔ L.integralForm.orthogonal S).map L.carrier.subtype)
      (L.carrier.map_subtype_le _)
  have hdiscM : M.discriminant =
      (L.restrict S).discriminant * (L.restrict (L.integralForm.orthogonal S)).discriminant := by
    rw [← (L.restrictOrthogonalSumIsometry S).discriminant_eq, discriminant_orthogonalSum]
  have hLdisc : L.discriminant = 1 := L.isUnimodular_iff_discriminant_eq_one.mp hL
  have hscale := M.discriminant_eq_mul_relIndex_sq L (L.restrictFull_form _ _)
    (by rw [L.restrictFull_carrier]; exact L.carrier.map_subtype_le _)
  rw [hdiscM, L.discriminant_restrict_eq_discriminant_orthogonal S hL hS, hLdisc, one_mul,
    ← pow_two] at hscale
  have hidx_eq : M.carrier.toAddSubgroup.relIndex L.carrier.toAddSubgroup =
      (L.restrict (L.integralForm.orthogonal S)).discriminant :=
    (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp hscale.symm
  have hsub : M.carrier.submoduleOf L.carrier = S ⊔ L.integralForm.orthogonal S := by
    rw [L.restrictFull_carrier, Submodule.submoduleOf,
      Submodule.comap_map_eq_of_injective L.carrier.injective_subtype]
  have hcard : Nat.card (L ⧸ (S ⊔ L.integralForm.orthogonal S)) =
      M.carrier.toAddSubgroup.relIndex L.carrier.toAddSubgroup := by
    rw [AddSubgroup.relIndex, AddSubgroup.index_eq_card]
    exact (Nat.card_congr (Submodule.quotEquivOfEq _ _ hsub.symm).toEquiv).trans
      (Nat.card_congr (AddSubgroup.quotientEquivOfEq
        (Submodule.toAddSubgroup_submoduleOf M.carrier L.carrier)))
  rw [hcard, hidx_eq, L.discriminant_restrict_eq_discriminant_orthogonal S hL hS]

/-- Existence and gluing identification of the quadratic discriminant anti-isometry between a
primitive nondegenerate sublattice of an even unimodular lattice and its orthogonal complement. -/
theorem exists_unimodularComplementQuadraticIsometry
    (hL : L.IsUnimodular) (hLeven : L.IsEven) (hS : S.IsSaturated) :
    ∃ θ : FiniteQuadraticModule.Isometry
      ((L.restrict S).discriminantQuadraticModule (hLeven.restrict S))
      ((L.restrict (L.integralForm.orthogonal S)).discriminantQuadraticModule
        (hLeven.restrict (L.integralForm.orthogonal S))).neg,
      L.unimodularComplementOverlattice S =
        (L.restrict S).glueAlongDiscriminant (L.restrict (L.integralForm.orthogonal S))
          (hLeven.restrict S) (hLeven.restrict (L.integralForm.orthogonal S)) θ :=
  (L.restrict S).exists_eq_glueAlongDiscriminant (L.restrict (L.integralForm.orthogonal S))
    (hLeven.restrict S) (hLeven.restrict (L.integralForm.orthogonal S))
    (L.unimodularComplementOverlattice S)
    (L.unimodularComplementOverlattice_form S)
    (L.orthogonalSum_carrier_le_unimodularComplementOverlattice S)
    (isEven_unimodularComplementOverlattice hLeven S)
    (isUnimodular_unimodularComplementOverlattice hL S)
    (fun x hx ↦ (mem_unimodularComplementOverlattice_left_iff hS x).mp hx)
    (fun y hy ↦ (L.mem_unimodularComplementOverlattice_right_iff S y).mp hy)

/-- **Nikulin's Quadratic Unimodular Complement Anti-Isometry** between the discriminant quadratic
module of `L.restrict S` and the negated discriminant quadratic module of `L.restrict S^⊥`. -/
noncomputable def unimodularComplementQuadraticIsometry
    (hL : L.IsUnimodular) (hLeven : L.IsEven) (hS : S.IsSaturated) :
    FiniteQuadraticModule.Isometry
      ((L.restrict S).discriminantQuadraticModule (hLeven.restrict S))
      ((L.restrict (L.integralForm.orthogonal S)).discriminantQuadraticModule
        (hLeven.restrict (L.integralForm.orthogonal S))).neg :=
  (L.exists_unimodularComplementQuadraticIsometry S hL hLeven hS).choose

/-- `L.unimodularComplementOverlattice S` equals `glueAlongDiscriminant` along the anti-isometry. -/
theorem unimodularComplementOverlattice_eq_glueAlongDiscriminant
    (hL : L.IsUnimodular) (hLeven : L.IsEven) (hS : S.IsSaturated) :
    L.unimodularComplementOverlattice S =
      (L.restrict S).glueAlongDiscriminant (L.restrict (L.integralForm.orthogonal S))
        (hLeven.restrict S) (hLeven.restrict (L.integralForm.orthogonal S))
        (L.unimodularComplementQuadraticIsometry S hL hLeven hS) :=
  (L.exists_unimodularComplementQuadraticIsometry S hL hLeven hS).choose_spec

/-- Dual-representative characterization of `unimodularComplementQuadraticIsometry`. -/
@[simp]
theorem unimodularComplementQuadraticIsometry_mk_eq_mk_iff
    (hL : L.IsUnimodular) (hLeven : L.IsEven) (hS : S.IsSaturated)
    (x : (L.restrict S).dualCarrier)
    (y : (L.restrict (L.integralForm.orthogonal S)).dualCarrier) :
    L.unimodularComplementQuadraticIsometry S hL hLeven hS (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk y ↔
      L.restrictMap S x.1 + L.restrictMap (L.integralForm.orthogonal S) y.1 ∈ L.carrier := by
  have hmem : (x.1, y.1) ∈ (L.unimodularComplementOverlattice S).carrier ↔
      (x.1, y.1) ∈ ((L.restrict S).glueAlongDiscriminant
        (L.restrict (L.integralForm.orthogonal S))
        (hLeven.restrict S) (hLeven.restrict (L.integralForm.orthogonal S))
        (L.unimodularComplementQuadraticIsometry S hL hLeven hS)).carrier := by
    rw [L.unimodularComplementOverlattice_eq_glueAlongDiscriminant S hL hLeven hS]
  rwa [L.mem_unimodularComplementOverlattice_carrier_iff S, mem_glueAlongDiscriminant_iff,
    iff_comm] at hmem

/-- Forgetting the quadratic maps from `unimodularComplementQuadraticIsometry` recovers
`unimodularComplementBilinearIsometry`. -/
@[simp]
theorem unimodularComplementQuadraticIsometry_toFiniteBilinearModule
    (hL : L.IsUnimodular) (hLeven : L.IsEven) (hS : S.IsSaturated) :
    (L.unimodularComplementQuadraticIsometry S hL hLeven hS).toFiniteBilinearModule =
      L.unimodularComplementBilinearIsometry S hL hS := by
  apply FiniteBilinearModule.Isometry.ext
  intro a
  have ha : (L.unimodularComplementQuadraticIsometry S hL hLeven hS).toFiniteBilinearModule a =
      L.unimodularComplementQuadraticIsometry S hL hLeven hS a :=
    congrFun (congrArg DFunLike.coe
      (FiniteQuadraticModule.Isometry.toFiniteBilinearModule_toAddEquiv _)) a
  have heq := L.eq_unimodularComplementBilinearIsometry_of_mk_iff S hL hS
    (fun z ↦ L.unimodularComplementQuadraticIsometry S hL hLeven hS z)
    (fun x y ↦ L.unimodularComplementQuadraticIsometry_mk_eq_mk_iff S hL hLeven hS x y)
  exact ha.trans (congrFun heq a)

end UnimodularDuality

end UnimodularComplement

end TauCeti.IntegralLattice
