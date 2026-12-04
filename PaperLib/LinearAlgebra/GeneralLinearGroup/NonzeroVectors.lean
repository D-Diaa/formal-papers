module

public import PaperLib.LinearAlgebra.GeneralLinearGroup.DeterminantExact
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Basis
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.NonzeroVectors

import PaperLib.GroupTheory.SpecialLinearTwo.Subgroups

/-!
# Nonzero Vector Actions, Special Linear Transitivity, and Intermediate Subgroup Orders

This module develops the coordinate-free action of $\mathrm{GL}_R(V)$ on the set $V \setminus \{0\}$
of nonzero vectors of a left $R$-module $V$, the normal special linear subgroup
$\ker(\det_{R, V}) \trianglelefteq \mathrm{GL}_R(V)$, and exact order and point-stabilizer formulas
for subgroups $G$ with $\ker(\det_{F, V}) \le G \le \mathrm{GL}_F(V)$ in dimension two over finite
fields:

- over any semiring $R$ and left $R$-module $V$, the invariant subset `nonzeroVectors R V` of
  nonzero vectors as a `SubMulAction (GeneralLinearGroup R V) V`, unconditional faithfulness of the
  induced action (`instFaithfulSMulNonzeroVectors`), point-stabilizer membership characterization,
  and basis transport (`equivMatrixGL`, `nonzeroVectorsEquiv`, `natCard_nonzeroVectors_fin`,
  `natCard_nonzeroVectors_of_finrank_two`) to `TauCeti.nonzeroVectors`;
- over any commutative ring $R$, the normal subgroup `slSubgroup R V = (det (R := R) (M := V)).ker`
  and its identification with `(SpecialLinearGroup.toGeneralLinearGroup).range`; over any field $F$
  with `2 ≤ Module.finrank F V`, transitivity of `slSubgroup F V` (and hence of every subgroup
  containing `slSubgroup F V`) on `nonzeroVectors F V`;
- for `Module.finrank F V = 2` over a finite field $F$ and any intermediate subgroup
  `slSubgroup F V ≤ G`, exact multiplicative index and stabilizer cardinality formulas in terms of
  `Nat.card (G.map det)`, arithmetic bounds when `slSubgroup F V < G` (`3 ≤ Nat.card F` and
  `2 ≤ Nat.card (G.map det) < Nat.card F`), positive rank-two witnesses over `ZMod 5` and `ZMod 3`,
  and sharpness over `ZMod 2` (`slSubgroup_eq_top_zmod_two`).

## Main declarations

- `LinearMap.GeneralLinearGroup.nonzeroVectors`,
  `LinearMap.GeneralLinearGroup.instFaithfulSMulNonzeroVectors`,
  `LinearMap.GeneralLinearGroup.mem_stabilizer_nonzeroVectors_iff`: coordinate-free `GL_R(V)`-set of
  nonzero vectors, unconditional faithfulness, and point-stabilizer characterization.
- `LinearMap.GeneralLinearGroup.equivMatrixGL`,
  `LinearMap.GeneralLinearGroup.nonzeroVectorsEquiv`,
  `LinearMap.GeneralLinearGroup.natCard_nonzeroVectors_fin`,
  `LinearMap.GeneralLinearGroup.natCard_nonzeroVectors_of_finrank_two`: basis transport to matrix
  `GL` and `TauCeti.nonzeroVectors`, together with finite-field nonzero-vector counts.
- `LinearMap.GeneralLinearGroup.slSubgroup`,
  `LinearMap.GeneralLinearGroup.exists_smul_eq_mem_slSubgroup_of_ne_zero`,
  `LinearMap.GeneralLinearGroup.isPretransitive_slSubgroup_nonzeroVectors`,
  `LinearMap.GeneralLinearGroup.isPretransitive_nonzeroVectors_of_slSubgroup_le`: coordinate-free
  special linear normal subgroup and transitivity on nonzero vectors for `2 ≤ Module.finrank F V`.
- `LinearMap.GeneralLinearGroup.natCard_slSubgroup_fin_two`,
  `LinearMap.GeneralLinearGroup.mem_of_det_mem_map_det`,
  `LinearMap.GeneralLinearGroup.natCard_eq_natCard_slSubgroup_mul_natCard_map_det`,
  `LinearMap.GeneralLinearGroup.natCard_fin_two_of_slSubgroup_le`,
  `LinearMap.GeneralLinearGroup.natCard_stabilizer_nonzeroVectors_fin_two`: rank-two finite-field
  subgroup and point-stabilizer orders for `slSubgroup F V ≤ G`.
- `LinearMap.GeneralLinearGroup.two_le_natCard_map_det_of_slSubgroup_lt`,
  `LinearMap.GeneralLinearGroup.natCard_map_det_dvd_card_sub_one`,
  `LinearMap.GeneralLinearGroup.three_le_natCard_of_slSubgroup_lt`,
  `LinearMap.GeneralLinearGroup.natCard_map_det_lt_card_of_slSubgroup_lt`: determinant-image bounds
  for subgroups strictly containing `slSubgroup F V`.
- `LinearMap.GeneralLinearGroup.pmOneDetSubgroupZModFive`,
  `LinearMap.GeneralLinearGroup.exists_proper_intermediate_slSubgroup_zmod_five`,
  `LinearMap.GeneralLinearGroup.slSubgroup_lt_top_zmod_three`,
  `LinearMap.GeneralLinearGroup.slSubgroup_eq_top_zmod_two`: concrete rank-two witnesses over
  `ZMod 5` and `ZMod 3` and field-size sharpness over `ZMod 2`.
-/

@[expose] public section

namespace LinearMap.GeneralLinearGroup

/-! ## 1. Coordinate-Free Action on Nonzero Vectors and Basis Transport -/

section NonzeroVectorsSemiring

variable {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]

variable (R V) in
/-- The set $V \setminus \{0\}$ of nonzero vectors of a left $R$-module $V$, equipped with the
canonical left action of `GeneralLinearGroup R V`. -/
def nonzeroVectors : SubMulAction (GeneralLinearGroup R V) V where
  carrier := {v | v ≠ 0}
  smul_mem' g _ hv := (smul_ne_zero_iff_ne g).2 hv

variable (R V) in
/-- Definitional carrier of `nonzeroVectors R V` as `{v : V | v ≠ 0}`. -/
theorem nonzeroVectors_def : (nonzeroVectors R V : Set V) = {v | v ≠ 0} :=
  rfl

/-- A vector belongs to `nonzeroVectors R V` if and only if it is nonzero. -/
@[simp, grind =]
theorem mem_nonzeroVectors_iff {v : V} : v ∈ nonzeroVectors R V ↔ v ≠ 0 :=
  Iff.rfl

/-- The action of `GeneralLinearGroup R V` on `nonzeroVectors R V` is unconditionally faithful:
every linear map sends `0` to `0`, so two linear automorphisms agreeing on all nonzero vectors
coincide everywhere on `V`. -/
instance instFaithfulSMulNonzeroVectors :
    FaithfulSMul (GeneralLinearGroup R V) (nonzeroVectors R V) where
  eq_of_smul_eq_smul {g h} H := Units.ext <| LinearMap.ext fun v ↦ by
    by_cases hv : v = 0
    · rw [hv, map_zero, map_zero]
    · exact congrArg Subtype.val (H ⟨v, hv⟩)

/-- An automorphism `g` stabilizes `(⟨v, hv⟩ : nonzeroVectors R V)` iff `g • v = v`. -/
theorem mem_stabilizer_nonzeroVectors_iff {v : V} (hv : v ≠ 0) {g : GeneralLinearGroup R V} :
    g ∈ MulAction.stabilizer (GeneralLinearGroup R V) (⟨v, hv⟩ : nonzeroVectors R V) ↔
      g • v = v := by
  rw [MulAction.mem_stabilizer_iff, Subtype.ext_iff, SubMulAction.val_smul]

/-- For a subgroup `G ≤ GeneralLinearGroup R V`, `g : G` stabilizes `(⟨v, hv⟩ : nonzeroVectors R V)`
iff `(g : GeneralLinearGroup R V) • v = v`. -/
theorem mem_stabilizer_subgroup_nonzeroVectors_iff {G : Subgroup (GeneralLinearGroup R V)}
    {v : V} (hv : v ≠ 0) {g : G} :
    g ∈ MulAction.stabilizer G (⟨v, hv⟩ : nonzeroVectors R V) ↔
      (g : GeneralLinearGroup R V) • v = v := by
  rw [MulAction.mem_stabilizer_iff, Subtype.ext_iff]
  rfl

end NonzeroVectorsSemiring

section BasisTransfer

variable {R V ι : Type*} [CommRing R] [AddCommGroup V] [Module R V] [Fintype ι] [DecidableEq ι]

/-- Group isomorphism `GeneralLinearGroup R V ≃* Matrix.GeneralLinearGroup ι R` attached to a
finite $R$-basis `b` of `V`. -/
noncomputable def equivMatrixGL (b : Module.Basis ι R V) :
    GeneralLinearGroup R V ≃* Matrix.GeneralLinearGroup ι R :=
  (generalLinearEquiv R V).trans b.toGL

/-- Definitional unfolding of `equivMatrixGL b` as `(generalLinearEquiv R V).trans b.toGL`. -/
theorem equivMatrixGL_def (b : Module.Basis ι R V) :
    equivMatrixGL b = (generalLinearEquiv R V).trans b.toGL :=
  rfl

/-- The underlying matrix of `equivMatrixGL b g` is `LinearMap.toMatrix b b (g : V →ₗ[R] V)`. -/
@[simp]
theorem coe_equivMatrixGL (b : Module.Basis ι R V) (g : GeneralLinearGroup R V) :
    (equivMatrixGL b g : Matrix ι ι R) = LinearMap.toMatrix b b (g : V →ₗ[R] V) := by
  rw [equivMatrixGL_def, MulEquiv.trans_apply, b.coe_toGL]
  rfl

/-- The inverse of `equivMatrixGL b` is `Matrix.GeneralLinearGroup.toLin' b`. -/
@[simp]
theorem equivMatrixGL_symm (b : Module.Basis ι R V) :
    (equivMatrixGL b).symm = Matrix.GeneralLinearGroup.toLin' b := by
  refine MulEquiv.ext fun A ↦ (equivMatrixGL b).injective ?_
  rw [MulEquiv.apply_symm_apply]
  apply (Matrix.GeneralLinearGroup.toLin' b).injective
  rw [equivMatrixGL_def, MulEquiv.trans_apply, b.toLin'_toGL, MulEquiv.symm_apply_apply]

/-- Coordinate equivariance of `b.equivFun` with respect to `equivMatrixGL b`. -/
theorem equivFun_smul (b : Module.Basis ι R V) (g : GeneralLinearGroup R V) (v : V) :
    b.equivFun (g • v) = equivMatrixGL b g • b.equivFun v := by
  change b.equivFun ((g : V →ₗ[R] V) v) =
    Matrix.mulVec (equivMatrixGL b g : Matrix ι ι R) (b.equivFun v)
  rw [coe_equivMatrixGL]
  exact (LinearMap.toMatrix_mulVec_repr b b (g : V →ₗ[R] V) v).symm

/-- Compatibility of `Matrix.GeneralLinearGroup.det` with `det` along `equivMatrixGL b`. -/
@[simp]
theorem det_equivMatrixGL (b : Module.Basis ι R V) (g : GeneralLinearGroup R V) :
    Matrix.GeneralLinearGroup.det (equivMatrixGL b g) = det g := by
  rw [← det_toLin' b (equivMatrixGL b g), ← equivMatrixGL_symm, MulEquiv.symm_apply_apply]

/-- Equivalence `nonzeroVectors R V ≃ TauCeti.nonzeroVectors ι R` induced by a finite basis `b`. -/
noncomputable def nonzeroVectorsEquiv (b : Module.Basis ι R V) :
    nonzeroVectors R V ≃ TauCeti.nonzeroVectors ι R where
  toFun v := ⟨b.equivFun v.1, TauCeti.mem_nonzeroVectors.mpr
    (map_ne_zero_iff b.equivFun b.equivFun.injective |>.mpr v.2)⟩
  invFun w := ⟨b.equivFun.symm w.1, mem_nonzeroVectors_iff.mpr
    (map_ne_zero_iff b.equivFun.symm b.equivFun.symm.injective |>.mpr
      (TauCeti.mem_nonzeroVectors.mp w.2))⟩
  left_inv v := Subtype.ext (b.equivFun.symm_apply_apply v.1)
  right_inv w := Subtype.ext (b.equivFun.apply_symm_apply w.1)

/-- Definitional underlying coordinate vector of `nonzeroVectorsEquiv b v`. -/
theorem nonzeroVectorsEquiv_def (b : Module.Basis ι R V) (v : nonzeroVectors R V) :
    (nonzeroVectorsEquiv b v : ι → R) = b.equivFun v.1 :=
  rfl

@[simp, grind =]
theorem coe_nonzeroVectorsEquiv_apply (b : Module.Basis ι R V) (v : nonzeroVectors R V) :
    (nonzeroVectorsEquiv b v : ι → R) = b.equivFun v.1 :=
  rfl

@[simp, grind =]
theorem coe_nonzeroVectorsEquiv_symm_apply (b : Module.Basis ι R V)
    (w : TauCeti.nonzeroVectors ι R) :
    ((nonzeroVectorsEquiv b).symm w : V) = b.equivFun.symm w.1 :=
  rfl

/-- Equivariance of `nonzeroVectorsEquiv b` under `equivMatrixGL b`. -/
@[simp]
theorem nonzeroVectorsEquiv_smul (b : Module.Basis ι R V) (g : GeneralLinearGroup R V)
    (v : nonzeroVectors R V) :
    nonzeroVectorsEquiv b (g • v) = equivMatrixGL b g • nonzeroVectorsEquiv b v :=
  Subtype.ext (equivFun_smul b g v.1)

end BasisTransfer

section NonzeroVectorsCard

/-- For a vector space `V` with a finite basis `b : Module.Basis ι F V` over a finite field `F`,
there are `|F| ^ |ι| - 1` nonzero vectors in `V`. -/
theorem natCard_nonzeroVectors_fin {F V : Type*} [Field F] [Finite F] [AddCommGroup V]
    [Module F V] {ι : Type*} [Fintype ι] (b : Module.Basis ι F V) :
    Nat.card (nonzeroVectors F V) = Nat.card F ^ Fintype.card ι - 1 := by
  classical
  rw [Nat.card_congr (nonzeroVectorsEquiv b), TauCeti.natCard_nonzeroVectors,
    Nat.card_eq_fintype_card (α := ι)]

/-- A two-dimensional vector space over a finite field `F` has `|F| ^ 2 - 1` nonzero vectors. -/
theorem natCard_nonzeroVectors_of_finrank_two {F V : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] (hV : Module.finrank F V = 2) :
    Nat.card (nonzeroVectors F V) = Nat.card F ^ 2 - 1 := by
  have : Module.Finite F V := Module.finite_of_finrank_pos (by omega)
  simpa using natCard_nonzeroVectors_fin (Module.finBasisOfFinrankEq F V hV)

end NonzeroVectorsCard

/-! ## 2. Coordinate-Free Special Linear Subgroup and Intermediate Subgroups -/

section SlSubgroupGeneral

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

variable (R V) in
/-- The coordinate-free special linear subgroup $\ker(\det_{R, V}) \trianglelefteq \mathrm{GL}_R(V)$
consisting of automorphisms of determinant `1`. -/
noncomputable def slSubgroup : Subgroup (GeneralLinearGroup R V) :=
  (det (R := R) (M := V)).ker

variable (R V) in
/-- Definitional unfolding of `slSubgroup R V` as `(det (R := R) (M := V)).ker`. -/
theorem slSubgroup_def : slSubgroup R V = (det (R := R) (M := V)).ker :=
  rfl

/-- Membership criterion for `slSubgroup R V`: `g ∈ slSubgroup R V ↔ det g = 1`. -/
@[simp, grind =]
theorem mem_slSubgroup_iff {g : GeneralLinearGroup R V} :
    g ∈ slSubgroup R V ↔ det g = 1 :=
  Iff.rfl

/-- `slSubgroup R V` is a normal subgroup of `GeneralLinearGroup R V`. -/
instance slSubgroup_normal : (slSubgroup R V).Normal :=
  (det (R := R) (M := V)).normal_ker

variable (R V) in
/-- `slSubgroup R V` coincides with the image of `SpecialLinearGroup.toGeneralLinearGroup`. -/
theorem slSubgroup_eq_range_toGeneralLinearGroup :
    slSubgroup R V = (SpecialLinearGroup.toGeneralLinearGroup (R := R) (V := V)).range :=
  range_toGeneralLinearGroup.symm

/-- If `slSubgroup R V ≤ G`, membership in `G` is determined solely by membership of `det g` in
`G.map det`. -/
theorem mem_of_det_mem_map_det {G : Subgroup (GeneralLinearGroup R V)} (hG : slSubgroup R V ≤ G)
    {g : GeneralLinearGroup R V} (hg : det g ∈ G.map (det (R := R) (M := V))) :
    g ∈ G := by
  obtain ⟨k, hkG, hkdet⟩ := Subgroup.mem_map.mp hg
  have hker : k⁻¹ * g ∈ slSubgroup R V := by
    rw [mem_slSubgroup_iff, map_mul, map_inv, hkdet, inv_mul_cancel]
  simpa only [mul_inv_cancel_left] using G.mul_mem hkG (hG hker)

/-- Multiplicative order factorization `|G| = |slSubgroup R V| * |G.map det|` for any subgroup `G`
containing `slSubgroup R V`. -/
theorem natCard_eq_natCard_slSubgroup_mul_natCard_map_det {G : Subgroup (GeneralLinearGroup R V)}
    (hG : slSubgroup R V ≤ G) :
    Nat.card G = Nat.card (slSubgroup R V) * Nat.card (G.map (det (R := R) (M := V))) := by
  let φ : G →* G.map (det (R := R) (M := V)) := (det (R := R) (M := V)).subgroupMap G
  have hsurj : Function.Surjective φ := MonoidHom.subgroupMap_surjective _ _
  have hker : φ.ker = (slSubgroup R V).subgroupOf G := by
    ext x
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, mem_slSubgroup_iff, ← Subtype.val_inj]
    rfl
  have hquot : Nat.card (G ⧸ φ.ker) = Nat.card (G.map (det (R := R) (M := V))) :=
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hsurj).toEquiv
  have hsub : Nat.card φ.ker = Nat.card (slSubgroup R V) := by
    rw [hker]
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe hG).toEquiv
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker, hquot, hsub, mul_comm]

end SlSubgroupGeneral

section Transitivity

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- In any finite-dimensional vector space `V` of dimension at least `2` over a field `F`, any
nonzero vector `v` can be carried to any nonzero vector `w` by an element of `slSubgroup F V`. -/
theorem exists_smul_eq_mem_slSubgroup_of_ne_zero (hV : 2 ≤ Module.finrank F V)
    {v w : V} (hv : v ≠ 0) (hw : w ≠ 0) :
    ∃ g ∈ slSubgroup F V, g • v = w := by
  have : Module.Finite F V := Module.finite_of_finrank_pos (by omega)
  obtain ⟨e, he⟩ := Submodule.exists_linearEquiv_restrict_eq
    ((LinearEquiv.toSpanNonzeroSingleton F V v hv).symm.trans
      (LinearEquiv.toSpanNonzeroSingleton F V w hw))
  let g₀ : GeneralLinearGroup F V := ofLinearEquiv e
  have hg₀v : g₀ • v = w := by
    have h1 : (LinearEquiv.toSpanNonzeroSingleton F V v hv).symm
        ⟨v, Submodule.mem_span_singleton_self v⟩ = 1 :=
      LinearEquiv.coord_self F V v hv
    simpa [g₀, h1] using (he ⟨v, Submodule.mem_span_singleton_self v⟩).symm
  obtain ⟨W, hW⟩ := (F ∙ v).exists_isCompl
  have hfrW : 0 < Module.finrank F W := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hW
    rw [finrank_span_singleton hv] at hsum
    omega
  let bW := Module.Free.chooseBasis F W
  have hcardW : 0 < Fintype.card (Module.Free.ChooseBasisIndex F W) := by
    rwa [← Module.finrank_eq_card_chooseBasisIndex]
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp hcardW
  let sW := detSection bW i₀ (det g₀)⁻¹
  let eCompl := (F ∙ v).prodEquivOfIsCompl W hW
  let s := congrLinearEquiv eCompl (prodMap 1 sW)
  refine ⟨g₀ * s, ?_, ?_⟩
  · rw [mem_slSubgroup_iff, map_mul, det_congrLinearEquiv, det_prodMap, map_one, one_mul,
      det_detSection, mul_inv_cancel]
  · have hsv : s • v = v := by
      have hpair : eCompl.symm v = (⟨v, Submodule.mem_span_singleton_self v⟩, 0) :=
        eCompl.injective <| by
          rw [eCompl.apply_symm_apply, Submodule.coe_prodEquivOfIsCompl',
            ZeroMemClass.coe_zero, add_zero]
      change eCompl ((prodMap (1 : GeneralLinearGroup F ↥(F ∙ v)) sW).toLinearEquiv
        (eCompl.symm v)) = v
      rw [hpair]
      change eCompl (((prodMap (1 : GeneralLinearGroup F ↥(F ∙ v)) sW :
          GeneralLinearGroup F (↥(F ∙ v) × ↥W)) : Module.End F (↥(F ∙ v) × ↥W))
        (⟨v, Submodule.mem_span_singleton_self v⟩, 0)) = v
      rw [prodMap_apply, map_zero, Submodule.coe_prodEquivOfIsCompl',
        ZeroMemClass.coe_zero, add_zero]
      rfl
    rw [mul_smul, hsv, hg₀v]

/-- For `2 ≤ Module.finrank F V`, `slSubgroup F V` acts pretransitively on `nonzeroVectors F V`. -/
theorem isPretransitive_slSubgroup_nonzeroVectors (hV : 2 ≤ Module.finrank F V) :
    MulAction.IsPretransitive (slSubgroup F V) (nonzeroVectors F V) :=
  ⟨fun x y ↦
    let ⟨g, hg, hgv⟩ := exists_smul_eq_mem_slSubgroup_of_ne_zero hV x.2 y.2
    ⟨⟨g, hg⟩, Subtype.ext hgv⟩⟩

/-- For `2 ≤ Module.finrank F V`, every subgroup `G` containing `slSubgroup F V` acts
pretransitively on `nonzeroVectors F V`. -/
theorem isPretransitive_nonzeroVectors_of_slSubgroup_le (hV : 2 ≤ Module.finrank F V)
    {G : Subgroup (GeneralLinearGroup F V)} (hG : slSubgroup F V ≤ G) :
    MulAction.IsPretransitive G (nonzeroVectors F V) :=
  ⟨fun x y ↦
    let ⟨g, hg, hgv⟩ := exists_smul_eq_mem_slSubgroup_of_ne_zero hV x.2 y.2
    ⟨⟨g, hG hg⟩, Subtype.ext hgv⟩⟩

end Transitivity

section RankTwoFiniteField

variable {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]

/-- Exact cardinality of `slSubgroup F V` on a two-dimensional vector space over a finite field `F`:
`|slSubgroup F V| = |F| * (|F| ^ 2 - 1)`. -/
theorem natCard_slSubgroup_fin_two (hV : Module.finrank F V = 2) :
    Nat.card (slSubgroup F V) = Nat.card F * (Nat.card F ^ 2 - 1) := by
  have : Module.Finite F V := Module.finite_of_finrank_pos (by omega)
  let b : Module.Basis (Fin 2) F V := Module.finBasisOfFinrankEq F V hV
  let e : Matrix.SpecialLinearGroup (Fin 2) F ≃ slSubgroup F V :=
    { toFun := fun s ↦ ⟨(equivMatrixGL b).symm (Matrix.SpecialLinearGroup.toGL s), by
        rw [mem_slSubgroup_iff, ← det_equivMatrixGL b, MulEquiv.apply_symm_apply,
          Matrix.SpecialLinearGroup.coeToGL_det]⟩
      invFun := fun g ↦ ⟨(equivMatrixGL b g : Matrix (Fin 2) (Fin 2) F), by
        have hdet : Matrix.GeneralLinearGroup.det (equivMatrixGL b g) = 1 := by
          rw [det_equivMatrixGL, mem_slSubgroup_iff.mp g.2]
        exact congrArg Units.val hdet⟩
      left_inv := fun s ↦ by
        ext i j
        exact congrArg (fun M : Matrix.GeneralLinearGroup (Fin 2) F ↦
          (M : Matrix (Fin 2) (Fin 2) F) i j)
          ((equivMatrixGL b).apply_symm_apply (Matrix.SpecialLinearGroup.toGL s))
      right_inv := fun g ↦ Subtype.ext <| (equivMatrixGL b).injective <| Units.ext <| by
        rw [MulEquiv.apply_symm_apply]
        rfl }
  rw [Nat.card_congr e.symm, Matrix.SpecialLinearGroup.natCard_fin_two F]

/-- Exact cardinality of any intermediate subgroup `slSubgroup F V ≤ G` when
`Module.finrank F V = 2`: `|G| = |F| * (|F| ^ 2 - 1) * |G.map det|`. -/
theorem natCard_fin_two_of_slSubgroup_le (hV : Module.finrank F V = 2)
    {G : Subgroup (GeneralLinearGroup F V)} (hG : slSubgroup F V ≤ G) :
    Nat.card G = Nat.card F * (Nat.card F ^ 2 - 1) * Nat.card (G.map (det (R := F) (M := V))) := by
  rw [natCard_eq_natCard_slSubgroup_mul_natCard_map_det hG, natCard_slSubgroup_fin_two hV]

/-- For `Module.finrank F V = 2`, `slSubgroup F V ≤ G`, and `v ≠ 0`, the point stabilizer of `v` in
`G` has exact cardinality `|F| * |G.map det|`. -/
theorem natCard_stabilizer_nonzeroVectors_fin_two (hV : Module.finrank F V = 2)
    {G : Subgroup (GeneralLinearGroup F V)} (hG : slSubgroup F V ≤ G) {v : V} (hv : v ≠ 0) :
    Nat.card (MulAction.stabilizer G (⟨v, hv⟩ : nonzeroVectors F V)) =
      Nat.card F * Nat.card (G.map (det (R := F) (M := V))) := by
  have : Module.Finite F V := Module.finite_of_finrank_pos (by omega)
  have : Finite V := Module.finite_of_finite F
  let b : Module.Basis (Fin 2) F V := Module.finBasisOfFinrankEq F V hV
  have : Finite (GeneralLinearGroup F V) := Finite.of_equiv _ (equivMatrixGL b).symm.toEquiv
  let x : nonzeroVectors F V := ⟨v, hv⟩
  have hpre : MulAction.IsPretransitive G (nonzeroVectors F V) :=
    isPretransitive_nonzeroVectors_of_slSubgroup_le (by omega) hG
  have horb : MulAction.orbit G x = Set.univ := MulAction.orbit_eq_univ G x
  have horb_card : Nat.card (MulAction.orbit G x) = Nat.card F ^ 2 - 1 := by
    rw [horb, Nat.card_coe_set_eq, Set.ncard_univ, natCard_nonzeroVectors_of_finrank_two hV]
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite (MulAction.orbit G x)
  let _ := Fintype.ofFinite (MulAction.stabilizer G x)
  have hnat :
      Nat.card (MulAction.orbit G x) * Nat.card (MulAction.stabilizer G x) = Nat.card G := by
    have hstab := MulAction.card_orbit_mul_card_stabilizer_eq_card_group G x
    rwa [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card] at hstab
  rw [horb_card, natCard_fin_two_of_slSubgroup_le hV hG] at hnat
  have hq : 2 ≤ Nat.card F := Finite.one_lt_card
  have hq2 : 4 ≤ Nat.card F ^ 2 := by nlinarith
  have hpos : 0 < Nat.card F ^ 2 - 1 := by omega
  refine Nat.eq_of_mul_eq_mul_left hpos ?_
  calc (Nat.card F ^ 2 - 1) * Nat.card (MulAction.stabilizer G x)
      = Nat.card F * (Nat.card F ^ 2 - 1) * Nat.card (G.map (det (R := F) (M := V))) := hnat
    _ = (Nat.card F ^ 2 - 1) * (Nat.card F * Nat.card (G.map (det (R := F) (M := V)))) := by ring

/-- If `slSubgroup F V < G`, the determinant image `G.map det` has cardinality at least `2`. -/
theorem two_le_natCard_map_det_of_slSubgroup_lt {G : Subgroup (GeneralLinearGroup F V)}
    (hG : slSubgroup F V < G) :
    2 ≤ Nat.card (G.map (det (R := F) (M := V))) := by
  obtain ⟨g, hgG, hgn⟩ := IsConcreteLE.exists_of_lt hG
  rw [mem_slSubgroup_iff] at hgn
  have : Nontrivial (G.map (det (R := F) (M := V))) :=
    ⟨⟨det g, Subgroup.mem_map_of_mem _ hgG⟩, 1, fun h ↦ hgn (congrArg Subtype.val h)⟩
  exact Finite.one_lt_card

/-- For every subgroup `G ≤ GeneralLinearGroup F V` over a finite field `F`, `|G.map det|` divides
`|F| - 1`. -/
theorem natCard_map_det_dvd_card_sub_one (G : Subgroup (GeneralLinearGroup F V)) :
    Nat.card (G.map (det (R := F) (M := V))) ∣ Nat.card F - 1 := by
  let _ := Fintype.ofFinite F
  classical
  have hdvd : Nat.card (G.map (det (R := F) (M := V))) ∣ Nat.card Fˣ :=
    Subgroup.card_subgroup_dvd_card _
  rwa [Nat.card_eq_fintype_card (α := Fˣ), Fintype.card_units, ← Nat.card_eq_fintype_card] at hdvd

/-- If `slSubgroup F V < G` over a finite field `F`, then `3 ≤ Nat.card F`. -/
theorem three_le_natCard_of_slSubgroup_lt {G : Subgroup (GeneralLinearGroup F V)}
    (hG : slSubgroup F V < G) :
    3 ≤ Nat.card F := by
  have h2 := two_le_natCard_map_det_of_slSubgroup_lt hG
  have hq : 2 ≤ Nat.card F := Finite.one_lt_card
  have hle := Nat.le_of_dvd (by omega) (natCard_map_det_dvd_card_sub_one G)
  omega

/-- If `slSubgroup F V < G` over a finite field `F`, then `|G.map det| < |F|`. -/
theorem natCard_map_det_lt_card_of_slSubgroup_lt {G : Subgroup (GeneralLinearGroup F V)}
    (hG : slSubgroup F V < G) :
    Nat.card (G.map (det (R := F) (M := V))) < Nat.card F := by
  have h3 := three_le_natCard_of_slSubgroup_lt hG
  have hle := Nat.le_of_dvd (by omega) (natCard_map_det_dvd_card_sub_one G)
  omega

end RankTwoFiniteField

/-! ## 3. Concrete Rank-Two Witnesses and `ZMod 2` Sharpness -/

section ConcreteWitnesses

/-- The proper intermediate subgroup $\{g \in \mathrm{GL}_2(\mathbb{Z}/5\mathbb{Z}) \mid
\det(g)^2 = 1\}$ strictly between `slSubgroup` and `⊤` on `Fin 2 → ZMod 5`. -/
noncomputable def pmOneDetSubgroupZModFive :
    Subgroup (GeneralLinearGroup (ZMod 5) (Fin 2 → ZMod 5)) :=
  ((powMonoidHom 2 : (ZMod 5)ˣ →* (ZMod 5)ˣ).comp
    (det (R := ZMod 5) (M := Fin 2 → ZMod 5))).ker

@[simp, grind =]
theorem mem_pmOneDetSubgroupZModFive_iff
    {g : GeneralLinearGroup (ZMod 5) (Fin 2 → ZMod 5)} :
    g ∈ pmOneDetSubgroupZModFive ↔ det g ^ 2 = 1 :=
  Iff.rfl

/-- `slSubgroup (ZMod 5) (Fin 2 → ZMod 5)` is strictly contained in `pmOneDetSubgroupZModFive`. -/
theorem slSubgroup_lt_pmOneDetSubgroupZModFive :
    slSubgroup (ZMod 5) (Fin 2 → ZMod 5) < pmOneDetSubgroupZModFive := by
  refine lt_of_le_of_ne (fun g hg ↦ ?_) fun hEq ↦ ?_
  · rw [mem_pmOneDetSubgroupZModFive_iff, mem_slSubgroup_iff.mp hg, one_pow]
  · let g := detSection (Pi.basisFun (ZMod 5) (Fin 2)) 0 (-1 : (ZMod 5)ˣ)
    have hgP : g ∈ pmOneDetSubgroupZModFive := by
      rw [mem_pmOneDetSubgroupZModFive_iff, det_detSection, neg_one_sq]
    have hgS : g ∉ slSubgroup (ZMod 5) (Fin 2 → ZMod 5) := by
      rw [mem_slSubgroup_iff, det_detSection]
      intro h1
      have hv := congrArg Units.val h1
      revert hv
      decide
    exact hgS (hEq ▸ hgP)

/-- `pmOneDetSubgroupZModFive` is a proper subgroup of the general linear group on
`Fin 2 → ZMod 5`. -/
theorem pmOneDetSubgroupZModFive_lt_top :
    pmOneDetSubgroupZModFive < ⊤ := by
  rw [lt_top_iff_ne_top]
  intro htop
  let u : (ZMod 5)ˣ := ⟨2, 3, by decide, by decide⟩
  let g := detSection (Pi.basisFun (ZMod 5) (Fin 2)) 0 u
  have hg : g ∈ pmOneDetSubgroupZModFive := by rw [htop]; trivial
  rw [mem_pmOneDetSubgroupZModFive_iff, det_detSection] at hg
  have hv := congrArg Units.val hg
  rw [Units.val_pow_eq_pow_val, Units.val_one] at hv
  exact absurd hv (by decide)

/-- The determinant image of `pmOneDetSubgroupZModFive` has exact cardinality `2` (`{±1}`). -/
theorem natCard_map_det_pmOneDetSubgroupZModFive :
    Nat.card (pmOneDetSubgroupZModFive.map (det (R := ZMod 5) (M := Fin 2 → ZMod 5))) = 2 := by
  have hmem : ∀ u : (ZMod 5)ˣ,
      u ∈ pmOneDetSubgroupZModFive.map (det (R := ZMod 5) (M := Fin 2 → ZMod 5)) ↔
        u ∈ ({1, -1} : Set (ZMod 5)ˣ) := by
    intro u
    simp only [Subgroup.mem_map, mem_pmOneDetSubgroupZModFive_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨g, hg, hgu⟩ ↦ ?_, ?_⟩
    · have : Fact (Nat.Prime 5) := ⟨by decide⟩
      have hv : (u : ZMod 5) ^ 2 = 1 := by
        rw [← Units.val_pow_eq_pow_val, ← hgu, hg, Units.val_one]
      rcases sq_eq_one_iff.mp hv with h1 | hm1
      · exact Or.inl (Units.ext h1)
      · exact Or.inr (Units.ext hm1)
    · rintro (rfl | rfl)
      · exact ⟨1, by simp, map_one _⟩
      · refine ⟨detSection (Pi.basisFun (ZMod 5) (Fin 2)) 0 (-1), ?_, det_detSection _ _ _⟩
        rw [det_detSection, neg_one_sq]
  have hne : (1 : (ZMod 5)ˣ) ≠ (-1 : (ZMod 5)ˣ) := by decide
  rw [Nat.card_congr (Equiv.subtypeEquivRight hmem), Nat.card_coe_set_eq, Set.ncard_pair hne]

/-- Concrete witness on `Fin 2 → ZMod 5` exhibiting a proper intermediate subgroup
`slSubgroup < G < ⊤` with `Nat.card (ZMod 5) = 5` and `Nat.card (G.map det) = 2`. -/
theorem exists_proper_intermediate_slSubgroup_zmod_five :
    ∃ G : Subgroup (GeneralLinearGroup (ZMod 5) (Fin 2 → ZMod 5)),
      slSubgroup (ZMod 5) (Fin 2 → ZMod 5) < G ∧ G < ⊤ ∧
        Nat.card (ZMod 5) = 5 ∧
        Nat.card (G.map (det (R := ZMod 5) (M := Fin 2 → ZMod 5))) = 2 :=
  ⟨pmOneDetSubgroupZModFive, slSubgroup_lt_pmOneDetSubgroupZModFive,
    pmOneDetSubgroupZModFive_lt_top, Nat.card_zmod 5, natCard_map_det_pmOneDetSubgroupZModFive⟩

/-- On `Fin 2 → ZMod 3`, `G = ⊤` strictly contains `slSubgroup (ZMod 3) (Fin 2 → ZMod 3)`. -/
theorem slSubgroup_lt_top_zmod_three :
    slSubgroup (ZMod 3) (Fin 2 → ZMod 3) < ⊤ := by
  rw [lt_top_iff_ne_top]
  intro htop
  let g := detSection (Pi.basisFun (ZMod 3) (Fin 2)) 0 (-1 : (ZMod 3)ˣ)
  have hg : g ∈ slSubgroup (ZMod 3) (Fin 2 → ZMod 3) := by rw [htop]; trivial
  rw [mem_slSubgroup_iff, det_detSection] at hg
  have hv := congrArg Units.val hg
  revert hv
  decide

/-- On `Fin 2 → ZMod 3`, the full group `⊤` has determinant image of cardinality `2`. -/
theorem natCard_map_det_top_zmod_three :
    Nat.card ((⊤ : Subgroup (GeneralLinearGroup (ZMod 3) (Fin 2 → ZMod 3))).map
      (det (R := ZMod 3) (M := Fin 2 → ZMod 3))) = 2 := by
  have hsurj : Function.Surjective
      (det : GeneralLinearGroup (ZMod 3) (Fin 2 → ZMod 3) →* (ZMod 3)ˣ) :=
    det_surjective_of_nonempty_basis (Pi.basisFun (ZMod 3) (Fin 2))
  have hmap : (⊤ : Subgroup (GeneralLinearGroup (ZMod 3) (Fin 2 → ZMod 3))).map
      (det (R := ZMod 3) (M := Fin 2 → ZMod 3)) = ⊤ := by
    rw [← MonoidHom.range_eq_map, MonoidHom.range_eq_top]
    exact hsurj
  rw [hmap, Subgroup.card_top, Nat.card_eq_fintype_card]
  decide

/-- Sharpness over `ZMod 2`: `slSubgroup (ZMod 2) (Fin 2 → ZMod 2) = ⊤`, so no subgroup `G` can
satisfy `slSubgroup < G` when `|F| = 2`. -/
theorem slSubgroup_eq_top_zmod_two :
    slSubgroup (ZMod 2) (Fin 2 → ZMod 2) = ⊤ := by
  have : Subsingleton (ZMod 2)ˣ := Fintype.card_le_one_iff_subsingleton.mp (by decide)
  ext g
  simp only [mem_slSubgroup_iff, Subgroup.mem_top, iff_true]
  exact Subsingleton.elim _ _

end ConcreteWitnesses

end LinearMap.GeneralLinearGroup
