module

public import PaperLib.LinearAlgebra.IntegralLattice.Primitive
public import Mathlib.Data.ZMod.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.Examples
public import TauCeti.LinearAlgebra.IntegralLattice.Restriction

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Hyperbolic Sublattices from Isotropic Pairs and Parity Obstructions

Given an integral symmetric lattice `L` in a rational vector space `V` and vectors `l, m : L`
satisfying `L.integralNorm l = 0` and `L.integralForm l m = 1`, the span
`L.isotropicPairSpan l m = Submodule.span ℤ {l, m}` is free of rank `2` with basis
`L.isotropicPairBasis hl hlm`. Its restriction `L.restrict (L.isotropicPairSpan l m)` has Gram
determinant `-1`, hence is nondegenerate and unimodular of signature `(1, 0, 1)`, and splits
`L` orthogonally as `L = S ⊕ S^⊥` so `L.isotropicPairSpan l m` is saturated in `L`.

When `L.integralNorm m` is even, replacing `m` by `m' = m - (L.integralNorm m / 2) • l` yields
an isotropic hyperbolic basis of `L.isotropicPairSpan l m` and an explicit lattice isometry
`hyperbolicSublatticeIsometry` onto `hyperbolicPlane`, showing `(L.restrict (L.isotropicPairSpan
l m)).IsEven` and that `L.isotropicPairSpan l m` represents every even integer.

Expanding `L.integralNorm (t • l + u • m + α)` along such a pair yields a congruence-modulo-8
(and modulo-4) parity obstruction: if every odd-norm vector in `L` had norm congruent to a
constant residue `r : ZMod 8`, then shifting `α` by `t • l + u • m'` would force `2` to divide
`1`; hence `L.IsEven`. Concrete witnesses verify the nonzero shear on `hyperbolicPlane` and
show on `hyperbolicPlane.orthogonalSum (unitLattice (Fin 1))` that an odd lattice containing a
hyperbolic plane must realize distinct odd norm classes modulo `8`.

## Main declarations

* `TauCeti.IntegralLattice.isotropicPairSpan`,
  `TauCeti.IntegralLattice.isotropicPairSpan_def`,
  `TauCeti.IntegralLattice.linearIndependent_isotropicPair`,
  `TauCeti.IntegralLattice.isotropicPairBasis`,
  `TauCeti.IntegralLattice.finrank_isotropicPairSpan_eq_two`:
  rank-2 freeness and basis of an isotropic pair's span.
* `TauCeti.IntegralLattice.determinant_restrict_isotropicPairSpan`,
  `TauCeti.IntegralLattice.isNondegenerate_restrict_isotropicPairSpan`,
  `TauCeti.IntegralLattice.isUnimodular_restrict_isotropicPairSpan`,
  `TauCeti.IntegralLattice.signature_restrict_isotropicPairSpan`,
  `TauCeti.IntegralLattice.isCompl_isotropicPairSpan_orthogonal`,
  `TauCeti.IntegralLattice.isSaturated_isotropicPairSpan`:
  unimodularity, signature `(1, 0, 1)`, orthogonal splitting, and primitivity.
* `TauCeti.IntegralLattice.integralForm_sub_half_smul_eq_one`,
  `TauCeti.IntegralLattice.hyperbolicSublatticeIsometry`,
  `TauCeti.IntegralLattice.isEven_restrict_isotropicPairSpan`:
  explicit lattice isometry onto `hyperbolicPlane` when `Even (L.integralNorm m)`.
* `TauCeti.IntegralLattice.integralNorm_zsmul_add_zsmul_add`,
  `TauCeti.IntegralLattice.integralNorm_zsmul_add_zsmul_add_of_isotropic`,
  `TauCeti.IntegralLattice.integralNorm_zsmul_add`,
  `TauCeti.IntegralLattice.exists_mem_isotropicPairSpan_integralNorm_eq_of_even`,
  `TauCeti.IntegralLattice.isEven_of_forall_not_even_integralNorm_zmod_four`,
  `TauCeti.IntegralLattice.isEven_of_forall_not_even_integralNorm_zmod_eight`,
  `TauCeti.IntegralLattice.isEven_of_forall_odd_integralNorm_zmod_eight`:
  quadratic expansion, even-integer representation, and congruence-modulo-8 obstruction.
* `TauCeti.IntegralLattice.isotropicPairSpan_hyperbolicPlaneBasis`,
  `TauCeti.IntegralLattice.exists_distinct_odd_zmod_eight_hyperbolic_orthogonalSum_unit`:
  concrete base and sharpness witnesses.
-/

public section

open Module TensorProduct

namespace TauCeti.IntegralLattice

universe u

variable {V : Type u} [AddCommGroup V] [Module ℚ V]

/-! ## Span, linear independence, and basis of an isotropic pair -/

section IsotropicPairSpan

/-- The `ℤ`-submodule of `L` spanned by a pair of vectors `{l, m}`. -/
def isotropicPairSpan (L : IntegralLattice V) (l m : L) : Submodule ℤ L :=
  Submodule.span ℤ ({l, m} : Set L)

/-- Definitional expansion of `TauCeti.IntegralLattice.isotropicPairSpan`. -/
theorem isotropicPairSpan_def (L : IntegralLattice V) (l m : L) :
    L.isotropicPairSpan l m = Submodule.span ℤ ({l, m} : Set L) := by
  rfl

@[simp]
theorem left_mem_isotropicPairSpan (L : IntegralLattice V) (l m : L) :
    l ∈ L.isotropicPairSpan l m :=
  Submodule.subset_span (Set.mem_insert l {m})

@[simp]
theorem right_mem_isotropicPairSpan (L : IntegralLattice V) (l m : L) :
    m ∈ L.isotropicPairSpan l m :=
  Submodule.subset_span (Set.mem_insert_of_mem l (Set.mem_singleton m))

/-- Membership in `L.isotropicPairSpan l m` means being a `ℤ`-linear combination of `l` and `m`.
-/
theorem mem_isotropicPairSpan_iff (L : IntegralLattice V) (l m x : L) :
    x ∈ L.isotropicPairSpan l m ↔ ∃ a b : ℤ, a • l + b • m = x := by
  rw [isotropicPairSpan_def, Submodule.mem_span_pair]

/-- Swapping the two generators preserves `isotropicPairSpan`. -/
theorem isotropicPairSpan_symm (L : IntegralLattice V) (l m : L) :
    L.isotropicPairSpan l m = L.isotropicPairSpan m l := by
  rw [isotropicPairSpan_def, isotropicPairSpan_def, Set.pair_comm]

/-- Shearing `m` by an integer multiple of `l` preserves `isotropicPairSpan`. -/
theorem isotropicPairSpan_sub_zsmul_left (L : IntegralLattice V) (l m : L) (k : ℤ) :
    L.isotropicPairSpan l (m - k • l) = L.isotropicPairSpan l m := by
  refine le_antisymm ?_ ?_
  · rw [isotropicPairSpan_def, Submodule.span_le]
    rintro x (hx | hx)
    · rw [hx]
      exact L.left_mem_isotropicPairSpan l m
    · rw [hx]
      exact (L.isotropicPairSpan l m).sub_mem (L.right_mem_isotropicPairSpan l m)
        ((L.isotropicPairSpan l m).smul_mem k (L.left_mem_isotropicPairSpan l m))
  · rw [isotropicPairSpan_def, Submodule.span_le]
    rintro x (hx | hx)
    · rw [hx]
      exact L.left_mem_isotropicPairSpan l (m - k • l)
    · have hx' : x = k • l + (m - k • l) := by rw [hx]; abel
      rw [hx']
      exact (L.isotropicPairSpan l (m - k • l)).add_mem
        ((L.isotropicPairSpan l (m - k • l)).smul_mem k (L.left_mem_isotropicPairSpan l _))
        (L.right_mem_isotropicPairSpan l _)

/-- An isotropic vector `l` and a vector `m` pairing to `1` with `l` are `ℤ`-linearly
independent. -/
theorem linearIndependent_isotropicPair (L : IntegralLattice V) {l m : L}
    (hl : L.integralNorm l = 0) (hlm : L.integralForm l m = 1) :
    LinearIndependent ℤ ![l, m] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hsum : g 0 • l + g 1 • m = 0 := by
    simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using hg
  have hg1 : g 1 = 0 := by
    have hpair := congrArg (L.integralForm l) hsum
    simp only [map_add, map_zsmul, smul_eq_mul, map_zero, ← L.integralNorm_apply, hl, hlm,
      mul_zero, mul_one, zero_add] at hpair
    exact hpair
  have hsum0 : g 0 • l = 0 := by
    simpa only [hg1, zero_smul, add_zero] using hsum
  have hg0 : g 0 = 0 := by
    have hpair := congrArg (fun v ↦ L.integralForm v m) hsum0
    simp only [map_zsmul, LinearMap.smul_apply, smul_eq_mul, map_zero,
      LinearMap.zero_apply, hlm, mul_one] at hpair
    exact hpair
  fin_cases i
  · exact hg0
  · exact hg1

private theorem span_range_pair_eq_isotropicPairSpan (L : IntegralLattice V) (l m : L) :
    Submodule.span ℤ (Set.range (![l, m] : Fin 2 → L)) = L.isotropicPairSpan l m := by
  rw [isotropicPairSpan_def]
  congr 1
  ext x
  simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-- The `ℤ`-basis `(l, m)` of `L.isotropicPairSpan l m` when `L.integralNorm l = 0` and
`L.integralForm l m = 1`. -/
noncomputable def isotropicPairBasis (L : IntegralLattice V) {l m : L}
    (hl : L.integralNorm l = 0) (hlm : L.integralForm l m = 1) :
    Module.Basis (Fin 2) ℤ (L.isotropicPairSpan l m) :=
  (Module.Basis.span (L.linearIndependent_isotropicPair hl hlm)).map
    (LinearEquiv.ofEq _ _ (span_range_pair_eq_isotropicPairSpan L l m))

@[simp]
theorem coe_isotropicPairBasis (L : IntegralLattice V) {l m : L}
    (hl : L.integralNorm l = 0) (hlm : L.integralForm l m = 1) (i : Fin 2) :
    ((L.isotropicPairBasis hl hlm i : L.isotropicPairSpan l m) : L) = ![l, m] i := by
  simp only [isotropicPairBasis, Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply,
    Module.Basis.span_apply]

/-- The first vector of `L.isotropicPairBasis hl hlm` is `l`. -/
theorem coe_isotropicPairBasis_zero (L : IntegralLattice V) {l m : L}
    (hl : L.integralNorm l = 0) (hlm : L.integralForm l m = 1) :
    ((L.isotropicPairBasis hl hlm 0 : L.isotropicPairSpan l m) : L) = l := by
  simp

/-- The second vector of `L.isotropicPairBasis hl hlm` is `m`. -/
theorem coe_isotropicPairBasis_one (L : IntegralLattice V) {l m : L}
    (hl : L.integralNorm l = 0) (hlm : L.integralForm l m = 1) :
    ((L.isotropicPairBasis hl hlm 1 : L.isotropicPairSpan l m) : L) = m := by
  simp

/-- The `ℤ`-rank of `L.isotropicPairSpan l m` is `2`. -/
theorem finrank_isotropicPairSpan_eq_two (L : IntegralLattice V) {l m : L}
    (hl : L.integralNorm l = 0) (hlm : L.integralForm l m = 1) :
    Module.finrank ℤ (L.isotropicPairSpan l m) = 2 := by
  rw [Module.finrank_eq_card_basis (L.isotropicPairBasis hl hlm), Fintype.card_fin]

end IsotropicPairSpan

/-! ## Unimodularity, signature, saturation, and hyperbolic plane recognition -/

section HyperbolicRecognition

/-- The Gram matrix of the restricted lattice `L.restrict (L.isotropicPairSpan l m)` in the
basis `L.isotropicPairBasis hl hlm` is `!![0, 1; 1, L.integralNorm m]`. -/
theorem gramMatrix_restrict_isotropicPairBasis (L : IntegralLattice V) {l m : L}
    (hl : L.integralNorm l = 0) (hlm : L.integralForm l m = 1) :
    (L.restrict (L.isotropicPairSpan l m)).gramMatrix
      ((L.isotropicPairBasis hl hlm).map (L.restrictCarrierEquiv (L.isotropicPairSpan l m))) =
      !![0, 1; 1, L.integralNorm m] := by
  ext i j
  rw [gramMatrix_apply, Module.Basis.map_apply, Module.Basis.map_apply,
    L.integralForm_restrictCarrierEquiv]
  fin_cases i <;> fin_cases j
  · simp [← L.integralNorm_apply, hl]
  · simp [hlm]
  · simp [L.isSymm_integralForm.eq m l, hlm]
  · simp [← L.integralNorm_apply]

/-- The restricted lattice `L.restrict (L.isotropicPairSpan l m)` has determinant `-1`. -/
theorem determinant_restrict_isotropicPairSpan (L : IntegralLattice V) {l m : L}
    (hl : L.integralNorm l = 0) (hlm : L.integralForm l m = 1) :
    (L.restrict (L.isotropicPairSpan l m)).determinant = -1 := by
  let b := (L.isotropicPairBasis hl hlm).map (L.restrictCarrierEquiv (L.isotropicPairSpan l m))
  rw [(L.restrict (L.isotropicPairSpan l m)).determinant_eq_gramDet b, gramDet_def,
    L.gramMatrix_restrict_isotropicPairBasis hl hlm]
  simp [Matrix.det_fin_two]

/-- The restricted lattice `L.restrict (L.isotropicPairSpan l m)` has discriminant `1`. -/
theorem discriminant_restrict_isotropicPairSpan (L : IntegralLattice V) {l m : L}
    (hl : L.integralNorm l = 0) (hlm : L.integralForm l m = 1) :
    (L.restrict (L.isotropicPairSpan l m)).discriminant = 1 := by
  rw [discriminant_def, L.determinant_restrict_isotropicPairSpan hl hlm]
  rfl

/-- The restricted lattice `L.restrict (L.isotropicPairSpan l m)` is nondegenerate. -/
theorem isNondegenerate_restrict_isotropicPairSpan (L : IntegralLattice V) {l m : L}
    (hl : L.integralNorm l = 0) (hlm : L.integralForm l m = 1) :
    (L.restrict (L.isotropicPairSpan l m)).IsNondegenerate := by
  refine ⟨((L.restrict (L.isotropicPairSpan l m)).determinant_ne_zero_iff).mp ?_⟩
  rw [L.determinant_restrict_isotropicPairSpan hl hlm]
  norm_num

/-- The restricted lattice `L.restrict (L.isotropicPairSpan l m)` is unimodular. -/
theorem isUnimodular_restrict_isotropicPairSpan (L : IntegralLattice V) {l m : L}
    (hl : L.integralNorm l = 0) (hlm : L.integralForm l m = 1) :
    (L.restrict (L.isotropicPairSpan l m)).IsUnimodular :=
  (L.restrict (L.isotropicPairSpan l m)).isUnimodular_iff_discriminant_eq_one.mpr
    (L.discriminant_restrict_isotropicPairSpan hl hlm)

/-- The restricted lattice `L.restrict (L.isotropicPairSpan l m)` has signature `(1, 0, 1)`. -/
theorem signature_restrict_isotropicPairSpan (L : IntegralLattice V) {l m : L}
    (hl : L.integralNorm l = 0) (hlm : L.integralForm l m = 1) :
    (L.restrict (L.isotropicPairSpan l m)).signature = (1, 0, 1) := by
  set R := L.restrict (L.isotropicPairSpan l m)
  have hnondeg : R.IsNondegenerate := L.isNondegenerate_restrict_isotropicPairSpan hl hlm
  have hnull : R.sigNull = 0 := by
    by_contra hne
    have hpos : 0 < R.sigNull := Nat.pos_of_ne_zero hne
    have hdeg : R.IsDegenerate := R.isDegenerate_iff_sigNull_pos.mpr hpos
    exact (R.isDegenerate_iff_not_nondegenerate.mp hdeg) hnondeg.nondegenerate
  have hsum : R.sigPos + R.sigNull + R.sigNeg = 2 := by
    rw [R.signature_sum_eq_finrank, ← R.finrank_carrier]
    have hcard : Module.finrank ℤ R = Module.finrank ℤ (L.isotropicPairSpan l m) :=
      (L.restrictCarrierEquiv (L.isotropicPairSpan l m)).symm.finrank_eq
    rw [hcard, L.finrank_isotropicPairSpan_eq_two hl hlm]
  have hdet : (-1 : ℤ) ^ R.sigNeg = -1 := by
    have hd := R.determinant_eq_neg_one_pow_sigNeg_mul_discriminant
    rw [L.determinant_restrict_isotropicPairSpan hl hlm,
      L.discriminant_restrict_isotropicPairSpan hl hlm] at hd
    simpa only [Nat.cast_one, mul_one] using hd.symm
  have hneg : R.sigNeg = 1 := by
    have hle : R.sigNeg ≤ 2 := by omega
    interval_cases h : R.sigNeg
    · norm_num at hdet
    · rfl
    · norm_num at hdet
  have hpos : R.sigPos = 1 := by omega
  simp [signature, hpos, hnull, hneg]

/-- An isotropic-pair submodule splits `L` orthogonally as `S ⊕ S^⊥`. -/
theorem isCompl_isotropicPairSpan_orthogonal (L : IntegralLattice V) {l m : L}
    (hl : L.integralNorm l = 0) (hlm : L.integralForm l m = 1) :
    IsCompl (L.isotropicPairSpan l m) (L.integralForm.orthogonal (L.isotropicPairSpan l m)) := by
  set S := L.isotropicPairSpan l m
  refine ⟨?_, ?_⟩
  · rw [disjoint_iff]
    ext x
    simp only [Submodule.mem_inf, Submodule.mem_bot]
    refine ⟨fun ⟨hxS, hxO⟩ ↦ ?_, fun hx ↦ hx ▸ ⟨S.zero_mem, (L.integralForm.orthogonal S).zero_mem⟩⟩
    obtain ⟨a, b, rfl⟩ := (L.mem_isotropicPairSpan_iff l m x).mp hxS
    rw [LinearMap.BilinForm.mem_orthogonal_iff] at hxO
    have hlx : L.integralForm l (a • l + b • m) = 0 := by
      simpa only [L.isSymm_integralForm.eq] using hxO l (L.left_mem_isotropicPairSpan l m)
    have hmx : L.integralForm m (a • l + b • m) = 0 := by
      simpa only [L.isSymm_integralForm.eq] using hxO m (L.right_mem_isotropicPairSpan l m)
    have hb : b = 0 := by
      simpa only [map_add, map_zsmul, smul_eq_mul, ← L.integralNorm_apply, hl, hlm,
        mul_zero, mul_one, zero_add] using hlx
    have ha : a = 0 := by
      simpa only [hb, zero_smul, add_zero, map_zsmul, smul_eq_mul,
        L.isSymm_integralForm.eq m l, hlm, mul_one] using hmx
    simp [ha, hb]
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    let b : ℤ := L.integralForm l x
    let a : ℤ := L.integralForm m x - L.integralNorm m * b
    let s : L := a • l + b • m
    have hs : s ∈ S :=
      S.add_mem (S.smul_mem a (L.left_mem_isotropicPairSpan l m))
        (S.smul_mem b (L.right_mem_isotropicPairSpan l m))
    have ht : x - s ∈ L.integralForm.orthogonal S := by
      rw [LinearMap.BilinForm.mem_orthogonal_iff]
      intro y hyS
      obtain ⟨c, d, rfl⟩ := (L.mem_isotropicPairSpan_iff l m y).mp hyS
      have htl : L.integralForm l (x - s) = 0 := by
        simp only [s, b, map_sub, map_add, map_zsmul, smul_eq_mul,
          ← L.integralNorm_apply, hl, hlm]
        ring
      have htm : L.integralForm m (x - s) = 0 := by
        simp only [s, a, b, map_sub, map_add, map_zsmul, smul_eq_mul,
          L.isSymm_integralForm.eq m l, hlm, ← L.integralNorm_apply]
        ring
      have hl' : L.integralForm (x - s) l = 0 :=
        (L.isSymm_integralForm.eq _ _).trans htl
      have hm' : L.integralForm (x - s) m = 0 :=
        (L.isSymm_integralForm.eq _ _).trans htm
      simp only [map_add, LinearMap.add_apply, map_zsmul, LinearMap.smul_apply, smul_eq_mul,
        htl, htm, mul_zero, add_zero]
    have hx : x = s + (x - s) := by abel
    rw [hx]
    exact Submodule.add_mem_sup hs ht

/-- An isotropic-pair submodule `L.isotropicPairSpan l m` is saturated (primitive) in `L`. -/
theorem isSaturated_isotropicPairSpan (L : IntegralLattice V) {l m : L}
    (hl : L.integralNorm l = 0) (hlm : L.integralForm l m = 1) :
    (L.isotropicPairSpan l m).IsSaturated :=
  (Submodule.isSaturated_iff_exists_isCompl (L.isotropicPairSpan l m)).mpr
    ⟨L.integralForm.orthogonal (L.isotropicPairSpan l m),
      L.isCompl_isotropicPairSpan_orthogonal hl hlm⟩

/-- Pairing with `l` is invariant under shifting `m` by `(L.integralNorm m / 2) • l`. -/
theorem integralForm_sub_half_smul_eq_one (L : IntegralLattice V) {l m : L}
    (hl : L.integralNorm l = 0) (hlm : L.integralForm l m = 1) :
    L.integralForm l (m - (L.integralNorm m / 2) • l) = 1 := by
  simp only [map_sub, map_zsmul, smul_eq_mul, ← L.integralNorm_apply, hl, hlm, mul_zero, sub_zero]

/-- When `Even (L.integralNorm m)`, shifting `m` by `(L.integralNorm m / 2) • l` produces an
isotropic vector. -/
theorem integralNorm_sub_half_smul_eq_zero (L : IntegralLattice V) {l m : L}
    (hl : L.integralNorm l = 0) (hlm : L.integralForm l m = 1)
    (hm : Even (L.integralNorm m)) :
    L.integralNorm (m - (L.integralNorm m / 2) • l) = 0 := by
  rw [L.integralNorm_sub, L.integralNorm_zsmul, hl, mul_zero, add_zero,
    map_zsmul, smul_eq_mul, L.isSymm_integralForm.eq m l, hlm, mul_one]
  obtain ⟨k, hk⟩ := even_iff_two_dvd.mp hm
  rw [hk, Int.mul_ediv_cancel_left k (by decide : (2 : ℤ) ≠ 0)]
  ring

private noncomputable def hyperbolicShiftBasis (L : IntegralLattice V) {l m : L}
    (hl : L.integralNorm l = 0) (hlm : L.integralForm l m = 1) :
    Module.Basis (Fin 2) ℤ (L.restrict (L.isotropicPairSpan l m)) :=
  let m' : L := m - (L.integralNorm m / 2) • l
  let hlm' : L.integralForm l m' = 1 := L.integralForm_sub_half_smul_eq_one hl hlm
  let heq : L.isotropicPairSpan l m' = L.isotropicPairSpan l m :=
    L.isotropicPairSpan_sub_zsmul_left l m (L.integralNorm m / 2)
  ((L.isotropicPairBasis hl hlm').map (LinearEquiv.ofEq _ _ heq)).map
    (L.restrictCarrierEquiv (L.isotropicPairSpan l m))

private theorem gramMatrix_hyperbolicShiftBasis (L : IntegralLattice V) {l m : L}
    (hl : L.integralNorm l = 0) (hlm : L.integralForm l m = 1)
    (hm : Even (L.integralNorm m)) :
    (L.restrict (L.isotropicPairSpan l m)).gramMatrix (L.hyperbolicShiftBasis hl hlm) =
      hyperbolicPlane.gramMatrix hyperbolicPlaneBasis := by
  rw [gramMatrix_hyperbolicPlaneBasis]
  ext i j
  simp only [gramMatrix_apply, hyperbolicShiftBasis, Module.Basis.map_apply,
    L.integralForm_restrictCarrierEquiv, LinearEquiv.coe_ofEq_apply]
  fin_cases i <;> fin_cases j <;> simp only [coe_isotropicPairBasis]
  · change L.integralForm l l = 0
    rw [← L.integralNorm_apply, hl]
  · change L.integralForm l (m - (L.integralNorm m / 2) • l) = 1
    exact L.integralForm_sub_half_smul_eq_one hl hlm
  · change L.integralForm (m - (L.integralNorm m / 2) • l) l = 1
    rw [L.isSymm_integralForm.eq]
    exact L.integralForm_sub_half_smul_eq_one hl hlm
  · change L.integralForm (m - (L.integralNorm m / 2) • l) (m - (L.integralNorm m / 2) • l) = 0
    rw [← L.integralNorm_apply]
    exact L.integralNorm_sub_half_smul_eq_zero hl hlm hm

/-- An isotropic pair `(l, m)` with `L.integralForm l m = 1` and `Even (L.integralNorm m)`
induces an explicit lattice isometry from `L.restrict (L.isotropicPairSpan l m)` onto
`hyperbolicPlane`, sending `l` to the first standard basis vector and `m - (q(m)/2) • l` to
the second. -/
noncomputable def hyperbolicSublatticeIsometry (L : IntegralLattice V) {l m : L}
    (hl : L.integralNorm l = 0) (hlm : L.integralForm l m = 1)
    (hm : Even (L.integralNorm m)) :
    Isometry (L.restrict (L.isotropicPairSpan l m)) hyperbolicPlane :=
  Isometry.ofGramMatrixEq (L.hyperbolicShiftBasis hl hlm) hyperbolicPlaneBasis
    (L.gramMatrix_hyperbolicShiftBasis hl hlm hm)

/-- `hyperbolicSublatticeIsometry` sends `l` to the first standard coordinate vector. -/
theorem hyperbolicSublatticeIsometry_apply_left (L : IntegralLattice V) {l m : L}
    (hl : L.integralNorm l = 0) (hlm : L.integralForm l m = 1)
    (hm : Even (L.integralNorm m)) :
    L.hyperbolicSublatticeIsometry hl hlm hm
        (1 ⊗ₜ[ℤ] ⟨l, L.left_mem_isotropicPairSpan l m⟩) =
      Pi.single 0 (1 : ℚ) := by
  have hbasis := Isometry.ofGramMatrixEq_apply_basis (L.hyperbolicShiftBasis hl hlm)
    hyperbolicPlaneBasis (L.gramMatrix_hyperbolicShiftBasis hl hlm hm) 0
  have hcoe : ((L.hyperbolicShiftBasis hl hlm 0 : L.restrict (L.isotropicPairSpan l m)) :
      ℚ ⊗[ℤ] (L.isotropicPairSpan l m)) = 1 ⊗ₜ[ℤ] ⟨l, L.left_mem_isotropicPairSpan l m⟩ := by
    rw [hyperbolicShiftBasis, Module.Basis.map_apply, L.coe_restrictCarrierEquiv_apply]
    congr 1
    ext
    simp
  rw [← hcoe]
  exact hbasis.trans (coe_hyperbolicPlaneBasis 0)

/-- `hyperbolicSublatticeIsometry` sends the sheared vector `m - (L.integralNorm m / 2) • l` to
the second standard coordinate vector. -/
theorem hyperbolicSublatticeIsometry_apply_shifted_right (L : IntegralLattice V) {l m : L}
    (hl : L.integralNorm l = 0) (hlm : L.integralForm l m = 1)
    (hm : Even (L.integralNorm m)) :
    L.hyperbolicSublatticeIsometry hl hlm hm
        (1 ⊗ₜ[ℤ] ⟨m - (L.integralNorm m / 2) • l,
          (L.isotropicPairSpan l m).sub_mem (L.right_mem_isotropicPairSpan l m)
            ((L.isotropicPairSpan l m).smul_mem _ (L.left_mem_isotropicPairSpan l m))⟩) =
      Pi.single 1 (1 : ℚ) := by
  have hbasis := Isometry.ofGramMatrixEq_apply_basis (L.hyperbolicShiftBasis hl hlm)
    hyperbolicPlaneBasis (L.gramMatrix_hyperbolicShiftBasis hl hlm hm) 1
  have hcoe : ((L.hyperbolicShiftBasis hl hlm 1 : L.restrict (L.isotropicPairSpan l m)) :
      ℚ ⊗[ℤ] (L.isotropicPairSpan l m)) =
      1 ⊗ₜ[ℤ] ⟨m - (L.integralNorm m / 2) • l,
        (L.isotropicPairSpan l m).sub_mem (L.right_mem_isotropicPairSpan l m)
          ((L.isotropicPairSpan l m).smul_mem _ (L.left_mem_isotropicPairSpan l m))⟩ := by
    rw [hyperbolicShiftBasis, Module.Basis.map_apply, L.coe_restrictCarrierEquiv_apply]
    congr 1
    ext
    simp
  rw [← hcoe]
  exact hbasis.trans (coe_hyperbolicPlaneBasis 1)

/-- `hyperbolicSublatticeIsometry` sends `m` to `![(L.integralNorm m / 2 : ℤ), 1]`. -/
theorem hyperbolicSublatticeIsometry_apply_right (L : IntegralLattice V) {l m : L}
    (hl : L.integralNorm l = 0) (hlm : L.integralForm l m = 1)
    (hm : Even (L.integralNorm m)) :
    L.hyperbolicSublatticeIsometry hl hlm hm
        (1 ⊗ₜ[ℤ] ⟨m, L.right_mem_isotropicPairSpan l m⟩) =
      ((L.integralNorm m / 2 : ℤ) : ℚ) • Pi.single 0 (1 : ℚ) + Pi.single 1 (1 : ℚ) := by
  let S := L.isotropicPairSpan l m
  let lS : S := ⟨l, L.left_mem_isotropicPairSpan l m⟩
  let mS : S := ⟨m, L.right_mem_isotropicPairSpan l m⟩
  let m'S : S := ⟨m - (L.integralNorm m / 2) • l,
    S.sub_mem (L.right_mem_isotropicPairSpan l m)
      (S.smul_mem _ (L.left_mem_isotropicPairSpan l m))⟩
  have hmS : mS = (L.integralNorm m / 2) • lS + m'S := by
    ext
    simp [lS, mS, m'S]
  have hten : (1 : ℚ) ⊗ₜ[ℤ] mS =
      ((L.integralNorm m / 2 : ℤ) : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] lS) + (1 : ℚ) ⊗ₜ[ℤ] m'S := by
    rw [hmS, TensorProduct.tmul_add, TensorProduct.tmul_smul, ← Int.cast_smul_eq_zsmul ℚ]
  rw [hten, map_add, map_smul, L.hyperbolicSublatticeIsometry_apply_left hl hlm hm,
    L.hyperbolicSublatticeIsometry_apply_shifted_right hl hlm hm]

/-- When `Even (L.integralNorm m)`, the restricted lattice `L.restrict (L.isotropicPairSpan l m)`
is even. -/
theorem isEven_restrict_isotropicPairSpan (L : IntegralLattice V) {l m : L}
    (hl : L.integralNorm l = 0) (hlm : L.integralForm l m = 1)
    (hm : Even (L.integralNorm m)) :
    (L.restrict (L.isotropicPairSpan l m)).IsEven :=
  (L.hyperbolicSublatticeIsometry hl hlm hm).isEven_iff.mpr isEven_hyperbolicPlane

end HyperbolicRecognition

/-! ## Quadratic expansion, even-norm representation, and congruence obstructions -/

section QuadraticExpansionAndObstruction

/-- Quadratic expansion along an isotropic pair `(l, m)` with `L.integralNorm l = 0` and
`L.integralForm l m = 1`. -/
theorem integralNorm_zsmul_add_zsmul_add (L : IntegralLattice V) {l m : L}
    (hl : L.integralNorm l = 0) (hlm : L.integralForm l m = 1) (t u : ℤ) (α : L) :
    L.integralNorm (t • l + u • m + α) =
      2 * t * u + u ^ 2 * L.integralNorm m + 2 * t * L.integralForm l α +
        2 * u * L.integralForm m α + L.integralNorm α := by
  rw [L.integralNorm_add, L.integralNorm_add, L.integralNorm_zsmul, L.integralNorm_zsmul, hl,
    mul_zero, zero_add]
  simp only [map_add, LinearMap.add_apply, map_zsmul, LinearMap.smul_apply, smul_eq_mul,
    hlm, mul_one]
  ring

/-- Quadratic expansion along a mutually isotropic pair `(l, m)` with `L.integralNorm l = 0`,
`L.integralNorm m = 0`, and `L.integralForm l m = 1`. -/
theorem integralNorm_zsmul_add_zsmul_add_of_isotropic (L : IntegralLattice V) {l m : L}
    (hl : L.integralNorm l = 0) (hm : L.integralNorm m = 0) (hlm : L.integralForm l m = 1)
    (t u : ℤ) (α : L) :
    L.integralNorm (t • l + u • m + α) =
      2 * t * u + 2 * t * L.integralForm l α + 2 * u * L.integralForm m α + L.integralNorm α := by
  rw [L.integralNorm_zsmul_add_zsmul_add hl hlm t u α, hm]
  ring

/-- Shifting `m` by `k • l` adds `2 * k` to `L.integralNorm m`. -/
theorem integralNorm_zsmul_add (L : IntegralLattice V) {l m : L}
    (hl : L.integralNorm l = 0) (hlm : L.integralForm l m = 1) (k : ℤ) :
    L.integralNorm (k • l + m) = 2 * k + L.integralNorm m := by
  have h := L.integralNorm_zsmul_add_zsmul_add hl hlm k 1 0
  simpa only [one_smul, add_zero, one_pow, one_mul, mul_one, map_zero, mul_zero,
    integralNorm_zero] using h

/-- An isotropic pair `(l, m)` with `L.integralForm l m = 1` and `Even (L.integralNorm m)`
represents every even integer inside `L.isotropicPairSpan l m`. -/
theorem exists_mem_isotropicPairSpan_integralNorm_eq_of_even (L : IntegralLattice V) {l m : L}
    (hl : L.integralNorm l = 0) (hlm : L.integralForm l m = 1)
    (hm : Even (L.integralNorm m)) {n : ℤ} (hn : Even n) :
    ∃ x ∈ L.isotropicPairSpan l m, L.integralNorm x = n := by
  obtain ⟨c, hc⟩ := even_iff_two_dvd.mp hm
  obtain ⟨k, hk⟩ := even_iff_two_dvd.mp hn
  refine ⟨(k - c) • l + m, ?_, ?_⟩
  · exact (L.isotropicPairSpan l m).add_mem
      ((L.isotropicPairSpan l m).smul_mem (k - c) (L.left_mem_isotropicPairSpan l m))
      (L.right_mem_isotropicPairSpan l m)
  · rw [L.integralNorm_zsmul_add hl hlm, hc, hk]
    ring

/-- An isotropic pair `(l, m)` with `L.integralForm l m = 1` and `Even (L.integralNorm m)`
represents every even integer in `L`. -/
theorem exists_integralNorm_eq_of_even (L : IntegralLattice V) {l m : L}
    (hl : L.integralNorm l = 0) (hlm : L.integralForm l m = 1)
    (hm : Even (L.integralNorm m)) {n : ℤ} (hn : Even n) :
    ∃ x : L, L.integralNorm x = n :=
  let ⟨x, _, hx⟩ := L.exists_mem_isotropicPairSpan_integralNorm_eq_of_even hl hlm hm hn
  ⟨x, hx⟩

/-- Congruence-modulo-4 obstruction along an isotropic pair: if `L.integralNorm l = 0`,
`L.integralForm l m = 1`, `Even (L.integralNorm m)`, and every odd-norm vector in `L` has norm
congruent to a fixed residue `r : ZMod 4`, then `L` is even. -/
theorem isEven_of_forall_not_even_integralNorm_zmod_four (L : IntegralLattice V) {l m : L}
    (hl : L.integralNorm l = 0) (hlm : L.integralForm l m = 1)
    (hm : Even (L.integralNorm m)) (r : ZMod 4)
    (hconst : ∀ x : L, ¬ Even (L.integralNorm x) → (L.integralNorm x : ZMod 4) = r) :
    L.IsEven := by
  let m' : L := m - (L.integralNorm m / 2) • l
  have hm' : L.integralNorm m' = 0 := L.integralNorm_sub_half_smul_eq_zero hl hlm hm
  have hlm' : L.integralForm l m' = 1 := L.integralForm_sub_half_smul_eq_one hl hlm
  refine (L.isEven_iff_forall_norm).mpr fun α ↦ (L.even_integralNorm_iff α).mp ?_
  by_contra hα
  have hdvd : ∀ t u : ℤ,
      (2 : ℤ) ∣ t * u + t * L.integralForm l α + u * L.integralForm m' α := by
    intro t u
    let β : L := t • l + u • m' + α
    have hnorm : L.integralNorm β =
        2 * (t * u + t * L.integralForm l α + u * L.integralForm m' α) +
          L.integralNorm α := by
      have hexp := L.integralNorm_zsmul_add_zsmul_add_of_isotropic hl hm' hlm' t u α
      linarith
    have hβodd : ¬ Even (L.integralNorm β) := by
      rw [hnorm]
      intro hev
      have h2even : Even (2 * (t * u + t * L.integralForm l α + u * L.integralForm m' α)) :=
        even_two_mul _
      exact hα (((Int.even_add).mp hev).mp h2even)
    have hdiff : ((2 * (t * u + t * L.integralForm l α + u * L.integralForm m' α) : ℤ) :
        ZMod 4) = 0 := by
      have h1 := hconst β hβodd
      have h2 := hconst α hα
      have hcast : (L.integralNorm β : ZMod 4) - (L.integralNorm α : ZMod 4) = 0 := by
        rw [h1, h2, sub_self]
      simpa only [hnorm, Int.cast_add, add_sub_cancel_right] using hcast
    have h4 : (4 : ℤ) ∣ 2 * (t * u + t * L.integralForm l α + u * L.integralForm m' α) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp hdiff
    have h4' : (2 : ℤ) * 2 ∣ 2 * (t * u + t * L.integralForm l α + u * L.integralForm m' α) := by
      simpa using h4
    exact (mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)).mp h4'
  have h10 : (2 : ℤ) ∣ L.integralForm l α := by
    simpa only [mul_zero, add_zero, zero_add, one_mul, zero_mul] using hdvd 1 0
  have h01 : (2 : ℤ) ∣ L.integralForm m' α := by
    simpa only [zero_mul, add_zero, one_mul, zero_add] using hdvd 0 1
  have h11 : (2 : ℤ) ∣ 1 + L.integralForm l α + L.integralForm m' α := by
    simpa only [one_mul] using hdvd 1 1
  have h2dvd1 : (2 : ℤ) ∣ 1 := by
    have hsum : (2 : ℤ) ∣ L.integralForm l α + L.integralForm m' α := dvd_add h10 h01
    have hsub := dvd_sub h11 hsum
    simpa only [add_assoc, add_sub_cancel_right] using hsub
  norm_num at h2dvd1

/-- Congruence-modulo-8 obstruction along an isotropic pair: if `L.integralNorm l = 0`,
`L.integralForm l m = 1`, `Even (L.integralNorm m)`, and every odd-norm vector in `L` has norm
congruent to a fixed residue `r : ZMod 8`, then `L` is even. -/
theorem isEven_of_forall_not_even_integralNorm_zmod_eight (L : IntegralLattice V) {l m : L}
    (hl : L.integralNorm l = 0) (hlm : L.integralForm l m = 1)
    (hm : Even (L.integralNorm m)) (r : ZMod 8)
    (hconst : ∀ x : L, ¬ Even (L.integralNorm x) → (L.integralNorm x : ZMod 8) = r) :
    L.IsEven := by
  let φ : ZMod 8 →+* ZMod 4 := ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4)
  refine L.isEven_of_forall_not_even_integralNorm_zmod_four hl hlm hm (φ r) fun x hx ↦ ?_
  have h := congrArg φ (hconst x hx)
  simpa only [map_intCast] using h

/-- Odd-predicate version of the congruence-modulo-8 obstruction along an isotropic pair. -/
theorem isEven_of_forall_odd_integralNorm_zmod_eight (L : IntegralLattice V) {l m : L}
    (hl : L.integralNorm l = 0) (hlm : L.integralForm l m = 1)
    (hm : Even (L.integralNorm m)) (r : ZMod 8)
    (hconst : ∀ x : L, Odd (L.integralNorm x) → (L.integralNorm x : ZMod 8) = r) :
    L.IsEven :=
  L.isEven_of_forall_not_even_integralNorm_zmod_eight hl hlm hm r fun x hx ↦
    hconst x (Int.not_even_iff_odd.mp hx)

end QuadraticExpansionAndObstruction

/-! ## Concrete base and sharpness witnesses -/

section ConcreteWitnesses

/-- The standard basis of `hyperbolicPlane` spans the full carrier via `isotropicPairSpan`. -/
theorem isotropicPairSpan_hyperbolicPlaneBasis :
    hyperbolicPlane.isotropicPairSpan (hyperbolicPlaneBasis 0) (hyperbolicPlaneBasis 1) = ⊤ := by
  rw [isotropicPairSpan_def, eq_top_iff]
  intro x _
  have hmem : x ∈ Submodule.span ℤ (Set.range hyperbolicPlaneBasis) :=
    hyperbolicPlaneBasis.mem_span x
  refine Submodule.span_mono ?_ hmem
  rintro y ⟨i, rfl⟩
  fin_cases i
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ (Set.mem_singleton _)

/-- Sharpness witness: the odd unimodular lattice `hyperbolicPlane.orthogonalSum (unitLattice
(Fin 1))` contains an isotropic pair `(l, m)` with `integralForm l m = 1` and `Even (q(m))`,
yet realizes both `1` and `3` in `ZMod 8` as integral norms of odd-norm vectors. -/
theorem exists_distinct_odd_zmod_eight_hyperbolic_orthogonalSum_unit :
    let L := hyperbolicPlane.orthogonalSum (unitLattice (Fin 1))
    ∃ (l m x₁ x₃ : L),
      L.integralNorm l = 0 ∧ L.integralForm l m = 1 ∧ Even (L.integralNorm m) ∧
      Odd (L.integralNorm x₁) ∧ Odd (L.integralNorm x₃) ∧
      (L.integralNorm x₁ : ZMod 8) = 1 ∧ (L.integralNorm x₃ : ZMod 8) = 3 := by
  let L := hyperbolicPlane.orthogonalSum (unitLattice (Fin 1))
  let e0 : hyperbolicPlane := hyperbolicPlaneBasis 0
  let e1 : hyperbolicPlane := hyperbolicPlaneBasis 1
  let u0 : unitLattice (Fin 1) := unitLatticeBasis (Fin 1) 0
  let l : L := orthogonalSumInl hyperbolicPlane (unitLattice (Fin 1)) e0
  let m : L := orthogonalSumInl hyperbolicPlane (unitLattice (Fin 1)) e1
  let x₁ : L := orthogonalSumInr hyperbolicPlane (unitLattice (Fin 1)) u0
  let x₃ : L := orthogonalSumInl hyperbolicPlane (unitLattice (Fin 1)) (e0 + e1) +
    orthogonalSumInr hyperbolicPlane (unitLattice (Fin 1)) u0
  have h1 : L.integralNorm x₁ = 1 := by
    have hcast : (L.integralNorm x₁ : ℚ) = 1 := by
      rw [L.integralNorm_cast, L.norm_apply, orthogonalSum_form, LinearMap.BilinForm.prod_apply]
      simp [L, x₁, u0, coe_unitLatticeBasis_apply]
    exact_mod_cast hcast
  have h3 : L.integralNorm x₃ = 3 := by
    have hcast : (L.integralNorm x₃ : ℚ) = 3 := by
      rw [L.integralNorm_cast, L.norm_apply, orthogonalSum_form, LinearMap.BilinForm.prod_apply]
      simp only [L, x₃, Submodule.coe_add, Prod.fst_add, Prod.snd_add, orthogonalSumInl_apply,
        orthogonalSumInr_apply, add_zero, zero_add, e0, e1, u0, coe_hyperbolicPlaneBasis,
        coe_unitLatticeBasis_apply, hyperbolicPlane_form_apply, unitLattice_form_apply]
      norm_num
    exact_mod_cast hcast
  refine ⟨l, m, x₁, x₃, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hcast : (L.integralNorm l : ℚ) = 0 := by
      rw [L.integralNorm_cast, L.norm_apply, orthogonalSum_form, LinearMap.BilinForm.prod_apply]
      simp [L, l, e0, coe_hyperbolicPlaneBasis]
    exact_mod_cast hcast
  · have hcast : (L.integralForm l m : ℚ) = 1 := by
      rw [L.integralForm_cast, orthogonalSum_form, LinearMap.BilinForm.prod_apply]
      simp [L, l, m, e0, e1, coe_hyperbolicPlaneBasis]
    exact_mod_cast hcast
  · have h0 : L.integralNorm m = 0 := by
      have hcast : (L.integralNorm m : ℚ) = 0 := by
        rw [L.integralNorm_cast, L.norm_apply, orthogonalSum_form, LinearMap.BilinForm.prod_apply]
        simp [L, m, e1, coe_hyperbolicPlaneBasis]
      exact_mod_cast hcast
    rw [h0]
    exact ⟨0, rfl⟩
  · rw [h1]; exact ⟨0, rfl⟩
  · rw [h3]; exact ⟨1, rfl⟩
  · rw [h1]; rfl
  · rw [h3]; rfl

end ConcreteWitnesses

end TauCeti.IntegralLattice
