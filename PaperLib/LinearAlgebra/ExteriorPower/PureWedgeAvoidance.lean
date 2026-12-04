module

public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import PaperLib.LinearAlgebra.Projectivization.Subspace
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.ExteriorPower.Basic

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import PaperLib.LinearAlgebra.Projectivization.SubspaceAvoidance
import Mathlib.FieldTheory.Finiteness
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.LinearAlgebra.ExteriorPower.Basis
import TauCeti.LinearAlgebra.ExteriorPower.Square

/-!
# Pure 2-Wedges, the Plücker Plane Bijection, and Projective Pure-Wedge Avoidance

Over any field `F` and `F`-vector space `A`, this module studies the projective pure-wedge locus
`exteriorPower.pureWedgeSet F A ⊆ ℙ F (⋀[F]^2 A)` (the Plücker image of the Grassmannian
$\mathrm{Gr}(2, A)$) and proves projective subspace and surjective linear-map avoidance of
`pureWedgeSet F A` over arbitrary finite fields when `4 ≤ Module.finrank F A`.

## Main declarations

- `exteriorPower.ιMulti_two_ne_zero_iff_linearIndependent`, `exteriorPower.ιMulti_two_eq_zero_iff`,
  `exteriorPower.mem_span_pair_iff_ιMulti_three_eq_zero`,
  `exteriorPower.exists_units_smul_ιMulti_eq_iff_span_eq`,
  `exteriorPower.exists_units_smul_ιMulti_two_eq_iff_span_eq`,
  `exteriorPower.mk_ιMulti_eq_mk_ιMulti_iff_span_eq`: linear independence, `2`-plane recovery, and
  projective proportionality characterizations of pure wedges.
- `exteriorPower.pureWedgeSet`, `exteriorPower.pureWedgeSet_def`,
  `exteriorPower.mem_pureWedgeSet_iff`, `exteriorPower.mem_pureWedgeSet_iff_pair`,
  `exteriorPower.mk_ιMulti_mem_pureWedgeSet`, `exteriorPower.mk_mem_pureWedgeSet_iff`:
  projective locus of nonzero pure `2`-wedges and its membership API.
- `exteriorPower.planeEquivPureWedgeSet`, `exteriorPower.coe_planeEquivPureWedgeSet_apply_span`,
  `exteriorPower.coe_planeEquivPureWedgeSet_symm_mk`,
  `exteriorPower.coe_planeEquivPureWedgeSet_symm_mk_pair`: canonical Plücker bijection between
  `2`-dimensional subspaces of `A` and `pureWedgeSet F A`.
- `exteriorPower.natCard_pureWedgeSet`, `exteriorPower.mul_natCard_pureWedgeSet`,
  `exteriorPower.natCard_pureWedgeSet_eq_div`, `exteriorPower.natCard_pureWedgeSet_lt`:
  finite-field cardinality formulas and strict projective-space upper bound for `pureWedgeSet F A`.
- `exteriorPower.forall_apply_ιMulti_two_ne_zero_iff_eq_zero_iff`,
  `exteriorPower.forall_apply_ιMulti_two_ne_zero_iff_not_linearIndependent`,
  `exteriorPower.exists_subspace_disjoint_pureWedgeSet`,
  `exteriorPower.exists_submodule_avoiding_pureWedge`,
  `exteriorPower.exists_surjective_linearMap_avoiding_pureWedge`,
  `exteriorPower.exists_surjective_linearMap_avoiding_pureWedge_fin`,
  `exteriorPower.exists_alternatingMap_avoiding_linearIndependent`,
  `exteriorPower.exists_surjective_linearMap_avoiding_pureWedge_zmod`: projective, submodule,
  surjective linear-map, coordinate-space, alternating-map, and prime-field pure-wedge avoidance
  theorems.
- `exteriorPower.exists_ιMulti_two_eq_of_finrank_le_three`,
  `exteriorPower.pureWedgeSet_eq_univ_of_finrank_le_three`,
  `exteriorPower.pureWedgeSet_ne_univ_of_four_le_finrank`,
  `exteriorPower.pureWedgeSet_eq_univ_iff`,
  `exteriorPower.not_disjoint_pureWedgeSet_of_finrank_le_three`,
  `exteriorPower.exists_ιMulti_two_ne_zero_ker_of_not_injective_of_finrank_le_three`,
  `exteriorPower.exists_ιMulti_two_ne_zero_ker_of_finrank_lt_of_finrank_eq_three`: dimension
  sharpness at `Module.finrank F A ≤ 3` and Plücker properness for `4 ≤ Module.finrank F A`.
- `exteriorPower.natCard_pureWedgeSet_fin_four_zmod_three`,
  `exteriorPower.exists_mem_and_notMem_pureWedgeSet_fin_four_zmod_three`,
  `exteriorPower.exists_surjective_linearMap_avoiding_pureWedge_fin_four_zmod_three`:
  concrete examples on `Fin 4 → ZMod 3`.
-/

public section

namespace exteriorPower

open scoped LinearAlgebra.Projectivization

section FinTwoHelpers

private lemma range_fin2_eq_pair {A : Type*} (x y : A) :
    Set.range ![x, y] = ({x, y} : Set A) := by
  ext z
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

private lemma fin2_eq_vecCons {A : Type*} (v : Fin 2 → A) : v = ![v 0, v 1] := by
  ext i
  fin_cases i <;> rfl

end FinTwoHelpers

section PureWedgeCriterion

variable {F A : Type*} [Field F] [AddCommGroup A] [Module F A]

/-- Over any field `F`, the exterior product `ιMulti F 2 v` of a pair `v : Fin 2 → A` is nonzero
if and only if `v` is linearly independent over `F`. -/
theorem ιMulti_two_ne_zero_iff_linearIndependent (v : Fin 2 → A) :
    ιMulti F 2 v ≠ 0 ↔ LinearIndependent F v :=
  ιMulti_ne_zero_iff v

/-- Over any field `F`, the pure `2`-wedge `ιMulti F 2 ![x, y]` vanishes if and only if `x = 0` or
`y` is a scalar multiple of `x`. -/
theorem ιMulti_two_eq_zero_iff (x y : A) :
    ιMulti F 2 ![x, y] = 0 ↔ x = 0 ∨ ∃ a : F, y = a • x := by
  rw [← not_ne_iff, ιMulti_ne_zero_iff]
  have hswap : ∀ u v : A, (![u, v] : Fin 2 → A) = ![v, u] ∘ Equiv.swap 0 1 := fun u v ↦ by
    ext i
    fin_cases i <;> rfl
  constructor
  · intro hdep
    by_cases hx : x = 0
    · exact Or.inl hx
    · right
      have hdep' : ¬ LinearIndependent F ![y, x] := fun h ↦
        hdep (hswap x y ▸ h.comp _ (Equiv.swap (0 : Fin 2) 1).injective)
      rw [linearIndependent_fin2] at hdep'
      push Not at hdep'
      obtain ⟨a, ha⟩ := hdep' hx
      exact ⟨a, ha.symm⟩
  · rintro (rfl | ⟨a, rfl⟩) hli
    · exact hli.ne_zero 0 rfl
    · have hli' : LinearIndependent F ![a • x, x] :=
        hswap (a • x) x ▸ hli.comp _ (Equiv.swap (0 : Fin 2) 1).injective
      exact ((linearIndependent_fin2 (K := F) (f := ![a • x, x])).mp hli').2 a rfl

/-- Over any field `F`, if `![x, y]` is linearly independent in `A`, then a vector `z : A` lies in
the `2`-plane `Submodule.span F {x, y}` if and only if `ιMulti F 3 ![x, y, z] = 0`. -/
theorem mem_span_pair_iff_ιMulti_three_eq_zero {x y : A} (hxy : LinearIndependent F ![x, y])
    (z : A) :
    z ∈ Submodule.span F ({x, y} : Set A) ↔ ιMulti F 3 ![x, y, z] = 0 := by
  rw [← range_fin2_eq_pair,
    TauCeti.exteriorPower.mem_span_range_iff_ι_mul_ιMulti_eq_zero hxy z]
  have hmul :
      ExteriorAlgebra.ι F z * (ιMulti F 2 ![x, y] : ExteriorAlgebra F A) =
        (ιMulti F 3 ![z, x, y] : ExteriorAlgebra F A) := by
    rw [ιMulti_apply_coe, ιMulti_apply_coe, ExteriorAlgebra.ιMulti_succ_apply]
    simp only [Matrix.cons_val_zero]
    rfl
  have hcyc : ιMulti F 3 ![z, x, y] = ιMulti F 3 ![x, y, z] := by
    let σ : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) 1 * Equiv.swap 0 2
    have hcomp : (![z, x, y] : Fin 3 → A) = ![x, y, z] ∘ σ := by
      ext i
      fin_cases i <;> simp [σ, Equiv.swap_apply_def]
    have hsign : Equiv.Perm.sign σ = 1 := by
      simp only [σ, map_mul, Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1),
        Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 2)]
      decide
    rw [hcomp, AlternatingMap.map_perm, hsign, one_smul]
  rw [hmul, hcyc, ZeroMemClass.coe_eq_zero]

/-- Over any field `F`, two linearly independent `n`-tuples `v, w : Fin n → A` have proportional
pure `n`-wedges (`ιMulti F n v = (c : F) • ιMulti F n w` for some unit `c : Fˣ`) if and only if
they span the same `n`-dimensional subspace of `A`. -/
theorem exists_units_smul_ιMulti_eq_iff_span_eq {n : ℕ} {v w : Fin n → A}
    (hv : LinearIndependent F v) (hw : LinearIndependent F w) :
    (∃ c : Fˣ, ιMulti F n v = (c : F) • ιMulti F n w) ↔
      Submodule.span F (Set.range v) = Submodule.span F (Set.range w) := by
  constructor
  · rintro ⟨c, hc⟩
    ext z
    rw [TauCeti.exteriorPower.mem_span_range_iff_ι_mul_ιMulti_eq_zero hv z,
      TauCeti.exteriorPower.mem_span_range_iff_ι_mul_ιMulti_eq_zero hw z,
      hc, SetLike.val_smul, mul_smul_comm, smul_eq_zero]
    simp only [c.ne_zero, false_or]
  · intro hspan
    let W : Submodule F A := Submodule.span F (Set.range w)
    let b : Module.Basis (Fin n) F W := Module.Basis.span hw
    let v' : Fin n → W :=
      fun i ↦ ⟨v i, by dsimp only [W]; rw [← hspan]; exact Submodule.subset_span ⟨i, rfl⟩⟩
    have hmap := congr_arg (map n W.subtype) (b.exteriorPower_ιMulti_eq_det_smul v')
    have hv_eq : W.subtype ∘ v' = v := by ext i; rfl
    have hw_eq : W.subtype ∘ ⇑b = w := by
      ext i
      exact congr_arg Subtype.val (Module.Basis.span_apply hw i)
    rw [map_apply_ιMulti, map_smul, map_apply_ιMulti, hv_eq, hw_eq] at hmap
    have hdet_ne : b.det v' ≠ 0 := fun h0 ↦
      (ιMulti_ne_zero_iff v).mpr hv (by rw [h0, zero_smul] at hmap; exact hmap)
    exact ⟨Units.mk0 (b.det v') hdet_ne, hmap⟩

/-- Convenience form of `exists_units_smul_ιMulti_eq_iff_span_eq` for linearly independent pairs
`![x, y]` and `![x', y']`. -/
theorem exists_units_smul_ιMulti_two_eq_iff_span_eq {x y x' y' : A}
    (hxy : LinearIndependent F ![x, y]) (hxy' : LinearIndependent F ![x', y']) :
    (∃ c : Fˣ, ιMulti F 2 ![x, y] = (c : F) • ιMulti F 2 ![x', y']) ↔
      Submodule.span F ({x, y} : Set A) = Submodule.span F ({x', y'} : Set A) := by
  rw [← range_fin2_eq_pair x y, ← range_fin2_eq_pair x' y']
  exact exists_units_smul_ιMulti_eq_iff_span_eq hxy hxy'

/-- Over any field `F`, two nonzero pure `n`-wedges define the same point in `ℙ F (⋀[F]^n A)` if
and only if their factor tuples span the same `n`-dimensional subspace of `A`. -/
theorem mk_ιMulti_eq_mk_ιMulti_iff_span_eq {n : ℕ} {v w : Fin n → A}
    (hv : ιMulti F n v ≠ 0) (hw : ιMulti F n w ≠ 0) :
    Projectivization.mk F (ιMulti F n v) hv = Projectivization.mk F (ιMulti F n w) hw ↔
      Submodule.span F (Set.range v) = Submodule.span F (Set.range w) := by
  rw [Projectivization.mk_eq_mk_iff, ← exists_units_smul_ιMulti_eq_iff_span_eq
    ((ιMulti_ne_zero_iff v).mp hv) ((ιMulti_ne_zero_iff w).mp hw)]
  constructor <;> rintro ⟨c, hc⟩ <;> exact ⟨c, hc.symm⟩

end PureWedgeCriterion

/-! ### The Projective Pure-Wedge Locus and the Plücker Plane Bijection -/

section PureWedgeSet

variable (F A : Type*) [Field F] [AddCommGroup A] [Module F A]

/-- The projective pure-wedge locus `Gr(2, A) ⊆ ℙ F (⋀[F]^2 A)`: the set of projective points
represented by nonzero pure `2`-wedges `ιMulti F 2 v` (`v : Fin 2 → A`). -/
def pureWedgeSet : Set (ℙ F (⋀[F]^2 A)) :=
  {p | ∃ (v : Fin 2 → A) (hv : ιMulti F 2 v ≠ 0), p = Projectivization.mk F (ιMulti F 2 v) hv}

/-- Definitional unfolding of `pureWedgeSet`. -/
theorem pureWedgeSet_def :
    pureWedgeSet F A =
      {p | ∃ (v : Fin 2 → A) (hv : ιMulti F 2 v ≠ 0),
        p = Projectivization.mk F (ιMulti F 2 v) hv} := by
  rfl

variable {F A}

/-- Membership characterization of `pureWedgeSet F A`. -/
theorem mem_pureWedgeSet_iff (p : ℙ F (⋀[F]^2 A)) :
    p ∈ pureWedgeSet F A ↔
      ∃ (v : Fin 2 → A) (hv : ιMulti F 2 v ≠ 0),
        p = Projectivization.mk F (ιMulti F 2 v) hv := by
  rfl

/-- Pair-form membership characterization of `pureWedgeSet F A`. -/
theorem mem_pureWedgeSet_iff_pair (p : ℙ F (⋀[F]^2 A)) :
    p ∈ pureWedgeSet F A ↔
      ∃ (x y : A) (hxy : ιMulti F 2 ![x, y] ≠ 0),
        p = Projectivization.mk F (ιMulti F 2 ![x, y]) hxy := by
  rw [mem_pureWedgeSet_iff]
  constructor
  · rintro ⟨v, hv, rfl⟩
    have hv' : ιMulti F 2 ![v 0, v 1] ≠ 0 := by rwa [← fin2_eq_vecCons v]
    refine ⟨v 0, v 1, hv', ?_⟩
    simp only [← fin2_eq_vecCons v]
  · rintro ⟨x, y, hxy, rfl⟩
    exact ⟨![x, y], hxy, rfl⟩

/-- Every nonzero pure `2`-wedge defines a point in `pureWedgeSet F A`. -/
@[simp]
theorem mk_ιMulti_mem_pureWedgeSet (v : Fin 2 → A) (hv : ιMulti F 2 v ≠ 0) :
    Projectivization.mk F (ιMulti F 2 v) hv ∈ pureWedgeSet F A :=
  ⟨v, hv, rfl⟩

/-- A projective point `Projectivization.mk F ω hω` lies in `pureWedgeSet F A` if and only if its
representative `ω : ⋀[F]^2 A` is itself a pure `2`-wedge `ιMulti F 2 ![x, y]`. -/
theorem mk_mem_pureWedgeSet_iff {ω : ⋀[F]^2 A} (hω : ω ≠ 0) :
    Projectivization.mk F ω hω ∈ pureWedgeSet F A ↔ ∃ x y : A, ω = ιMulti F 2 ![x, y] := by
  constructor
  · intro hp
    obtain ⟨x, y, hxy, heq⟩ := (mem_pureWedgeSet_iff_pair _).mp hp
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff F _ _ hω hxy).mp heq
    exact ⟨(c : F) • x, y, by rw [← hc, Units.smul_def, ιMulti_two_smul_left]⟩
  · rintro ⟨x, y, rfl⟩
    exact mk_ιMulti_mem_pureWedgeSet ![x, y] hω

private lemma finrank_span_range_of_ιMulti_ne_zero {v : Fin 2 → A} (hv : ιMulti F 2 v ≠ 0) :
    Module.finrank F (Submodule.span F (Set.range v)) = 2 := by
  rw [finrank_span_eq_card ((ιMulti_ne_zero_iff v).mp hv), Fintype.card_fin]

private noncomputable def planeBasisVec (W : {W : Submodule F A // Module.finrank F W = 2}) :
    Fin 2 → A :=
  fun i ↦
    have : FiniteDimensional F W.1 := Module.finite_of_finrank_eq_succ W.2
    (Module.finBasisOfFinrankEq F W.1 W.2 i : A)

private lemma linearIndependent_planeBasisVec (W : {W : Submodule F A // Module.finrank F W = 2}) :
    LinearIndependent F (planeBasisVec W) := by
  have : FiniteDimensional F W.1 := Module.finite_of_finrank_eq_succ W.2
  exact (Module.finBasisOfFinrankEq F W.1 W.2).linearIndependent.map' W.1.subtype W.1.ker_subtype

private lemma span_planeBasisVec (W : {W : Submodule F A // Module.finrank F W = 2}) :
    Submodule.span F (Set.range (planeBasisVec W)) = W.1 := by
  have : FiniteDimensional F W.1 := Module.finite_of_finrank_eq_succ W.2
  let b := Module.finBasisOfFinrankEq F W.1 W.2
  change Submodule.span F (Set.range (W.1.subtype ∘ ⇑b)) = W.1
  rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]

/-- **Plücker plane bijection**: over any field `F` and `F`-vector space `A`, the set of
`2`-dimensional subspaces of `A` is in canonical bijection with the projective pure-wedge locus
`pureWedgeSet F A ⊆ ℙ F (⋀[F]^2 A)`, sending `span F {x, y}` to `[x ∧ y]`. -/
noncomputable def planeEquivPureWedgeSet :
    {W : Submodule F A // Module.finrank F W = 2} ≃ pureWedgeSet F A where
  toFun W :=
    have hv : ιMulti F 2 (planeBasisVec W) ≠ 0 :=
      (ιMulti_ne_zero_iff _).mpr (linearIndependent_planeBasisVec W)
    ⟨Projectivization.mk F (ιMulti F 2 (planeBasisVec W)) hv, mk_ιMulti_mem_pureWedgeSet _ hv⟩
  invFun p :=
    let v : Fin 2 → A := Classical.choose p.2
    have hv : ιMulti F 2 v ≠ 0 := Classical.choose (Classical.choose_spec p.2)
    ⟨Submodule.span F (Set.range v), finrank_span_range_of_ιMulti_ne_zero hv⟩
  left_inv W := by
    apply Subtype.ext
    dsimp only
    have hw : ιMulti F 2 (planeBasisVec W) ≠ 0 :=
      (ιMulti_ne_zero_iff _).mpr (linearIndependent_planeBasisVec W)
    let p : pureWedgeSet F A :=
      ⟨Projectivization.mk F (ιMulti F 2 (planeBasisVec W)) hw, mk_ιMulti_mem_pureWedgeSet _ hw⟩
    let v : Fin 2 → A := Classical.choose p.2
    have hv : ιMulti F 2 v ≠ 0 := Classical.choose (Classical.choose_spec p.2)
    have hp_eq : p.1 = Projectivization.mk F (ιMulti F 2 v) hv :=
      Classical.choose_spec (Classical.choose_spec p.2)
    exact ((mk_ιMulti_eq_mk_ιMulti_iff_span_eq hw hv).mp hp_eq).symm.trans (span_planeBasisVec W)
  right_inv p := by
    apply Subtype.ext
    dsimp only
    let v : Fin 2 → A := Classical.choose p.2
    have hv : ιMulti F 2 v ≠ 0 := Classical.choose (Classical.choose_spec p.2)
    have hp_eq : p.1 = Projectivization.mk F (ιMulti F 2 v) hv :=
      Classical.choose_spec (Classical.choose_spec p.2)
    refine Eq.trans ?_ hp_eq.symm
    rw [mk_ιMulti_eq_mk_ιMulti_iff_span_eq]
    exact span_planeBasisVec
      ⟨Submodule.span F (Set.range v), finrank_span_range_of_ιMulti_ne_zero hv⟩

/-- Evaluating `planeEquivPureWedgeSet` on the span of any tuple `v : Fin 2 → A` with nonzero pure
`2`-wedge yields `[ιMulti F 2 v]`, independent of basis choice. -/
@[simp, grind =]
theorem coe_planeEquivPureWedgeSet_apply_span {v : Fin 2 → A} (hv : ιMulti F 2 v ≠ 0)
    (hdim : Module.finrank F (Submodule.span F (Set.range v)) = 2) :
    (planeEquivPureWedgeSet ⟨Submodule.span F (Set.range v), hdim⟩ : ℙ F (⋀[F]^2 A)) =
      Projectivization.mk F (ιMulti F 2 v) hv := by
  change Projectivization.mk F (ιMulti F 2 (planeBasisVec _)) _ = _
  rw [mk_ιMulti_eq_mk_ιMulti_iff_span_eq]
  exact span_planeBasisVec ⟨Submodule.span F (Set.range v), hdim⟩

/-- Evaluating `planeEquivPureWedgeSet.symm` on `[ιMulti F 2 v]` recovers the `2`-plane
`Submodule.span F (Set.range v)`. -/
@[simp, grind =]
theorem coe_planeEquivPureWedgeSet_symm_mk (v : Fin 2 → A) (hv : ιMulti F 2 v ≠ 0) :
    (planeEquivPureWedgeSet.symm
        ⟨Projectivization.mk F (ιMulti F 2 v) hv, mk_ιMulti_mem_pureWedgeSet v hv⟩ :
        Submodule F A) =
      Submodule.span F (Set.range v) := by
  let W : {W : Submodule F A // Module.finrank F W = 2} :=
    ⟨Submodule.span F (Set.range v), finrank_span_range_of_ιMulti_ne_zero hv⟩
  have h : planeEquivPureWedgeSet W =
      ⟨Projectivization.mk F (ιMulti F 2 v) hv, mk_ιMulti_mem_pureWedgeSet v hv⟩ :=
    Subtype.ext (coe_planeEquivPureWedgeSet_apply_span hv W.2)
  exact congr_arg Subtype.val ((planeEquivPureWedgeSet.symm_apply_eq).mpr h.symm)

/-- Pair form of `coe_planeEquivPureWedgeSet_symm_mk`: the underlying subspace of
`planeEquivPureWedgeSet.symm` at `[x ∧ y]` is `Submodule.span F {x, y}`. -/
theorem coe_planeEquivPureWedgeSet_symm_mk_pair (x y : A) (hxy : ιMulti F 2 ![x, y] ≠ 0) :
    (planeEquivPureWedgeSet.symm
        ⟨Projectivization.mk F (ιMulti F 2 ![x, y]) hxy,
          mk_ιMulti_mem_pureWedgeSet ![x, y] hxy⟩ : Submodule F A) =
      Submodule.span F ({x, y} : Set A) := by
  rw [coe_planeEquivPureWedgeSet_symm_mk, range_fin2_eq_pair]

end PureWedgeSet

/-! ### Grassmannian Point Count and Projective Pure-Wedge Avoidance -/

section PointCountAndAvoidance

private lemma qBinom_two_mul_denom (q a : ℕ) :
    (q ^ 2 - 1) * (q - 1) * qBinom q a 2 = (q ^ a - 1) * (q ^ (a - 1) - 1) := by
  calc (q ^ 2 - 1) * (q - 1) * qBinom q a 2
      = qBinom q a 2 * (q ^ 2 - 1) * (q - 1) := by ring
    _ = qBinom q a 1 * (q - 1) * (q ^ (a - 1) - 1) := by
        rw [qBinom_mul_pow_sub_one q a 1]
        ring
    _ = (q ^ a - 1) * (q ^ (a - 1) - 1) := by rw [qBinom_one_right_mul_sub_one]

private lemma qBinom_two_lt_proj_card {q a : ℕ} (hq : 2 ≤ q) (ha : 2 ≤ a) :
    qBinom q a 2 < (q ^ (2 * a - 2) - 1) / (q - 1) := by
  have hdiv : (q ^ (2 * a - 2) - 1) / (q - 1) = qBinom q (2 * a - 2) 1 := by
    rw [← qBinom_one_right_mul_sub_one q (2 * a - 2), Nat.mul_div_cancel _ (by omega)]
  rw [hdiv]
  refine Nat.lt_of_mul_lt_mul_left (a := (q ^ 2 - 1) * (q - 1)) ?_
  rw [qBinom_two_mul_denom, mul_assoc, mul_comm (q - 1), qBinom_one_right_mul_sub_one]
  have h1a : 1 ≤ q ^ a := Nat.one_le_pow a q (by omega)
  have h1a1 : 1 ≤ q ^ (a - 1) := Nat.one_le_pow (a - 1) q (by omega)
  have h12a2 : 1 ≤ q ^ (2 * a - 2) := Nat.one_le_pow (2 * a - 2) q (by omega)
  have h1q2 : 1 ≤ q ^ 2 := Nat.one_le_pow 2 q (by omega)
  zify [h1a, h1a1, h12a2, h1q2]
  have hpow1 : (q : ℤ) ^ a * (q : ℤ) ^ (a - 1) = (q : ℤ) ^ (2 * a - 1) := by
    rw [← pow_add, (by omega : a + (a - 1) = 2 * a - 1)]
  have hpow2 : (q : ℤ) * (q : ℤ) ^ (2 * a - 2) = (q : ℤ) ^ (2 * a - 1) := by
    rw [← pow_succ', (by omega : (2 * a - 2) + 1 = 2 * a - 1)]
  have hqa_ge : (q : ℤ) ^ 2 ≤ (q : ℤ) ^ a := pow_le_pow_right₀ (by omega) ha
  have hq2a2_ge : (q : ℤ) ^ 2 ≤ (q : ℤ) ^ (2 * a - 2) := pow_le_pow_right₀ (by omega) (by omega)
  have hqa1_ge : (q : ℤ) ≤ (q : ℤ) ^ (a - 1) := by
    simpa only [pow_one] using pow_le_pow_right₀ (by omega : (1 : ℤ) ≤ q) (by omega : 1 ≤ a - 1)
  have hstep1 : ((q : ℤ) ^ a - 1) * ((q : ℤ) ^ (a - 1) - 1) <
      ((q : ℤ) + 1) * ((q : ℤ) ^ (2 * a - 2) - 1) := by
    nlinarith [hpow1, hpow2, hqa_ge, hq2a2_ge, hqa1_ge]
  exact lt_of_lt_of_le hstep1 (mul_le_mul_of_nonneg_right (by nlinarith) (by nlinarith))

private lemma two_mul_sub_two_le_choose_two {a : ℕ} (ha : 4 ≤ a) :
    2 * a - 2 ≤ a.choose 2 := by
  rw [Nat.choose_two_right]
  have hmul : 2 * (2 * a - 2) ≤ a * (a - 1) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ha
    rw [(by omega : 4 + k - 1 = k + 3), (by omega : 2 * (4 + k) - 2 = 2 * k + 6)]
    nlinarith
  omega

section FiniteCount

variable {F A : Type*} [Field F] [Finite F] [AddCommGroup A] [Module F A] [FiniteDimensional F A]

/-- Over a finite field `F` of cardinality `q := Nat.card F`, the projective pure-wedge locus
`pureWedgeSet F A` of a finite-dimensional `F`-vector space `A` has cardinality equal to the
Gaussian binomial coefficient `qBinom q (Module.finrank F A) 2`. -/
theorem natCard_pureWedgeSet :
    Nat.card (pureWedgeSet F A) = qBinom (Nat.card F) (Module.finrank F A) 2 := by
  rw [← Nat.card_congr (planeEquivPureWedgeSet (F := F) (A := A)),
    Submodule.natCard_finrank_eq 2]

/-- Denominator-cleared point-counting identity for `pureWedgeSet F A`, valid for every finite
dimension `Module.finrank F A` (including `0` and `1`). -/
theorem mul_natCard_pureWedgeSet :
    (Nat.card F ^ 2 - 1) * (Nat.card F - 1) * Nat.card (pureWedgeSet F A) =
      (Nat.card F ^ Module.finrank F A - 1) * (Nat.card F ^ (Module.finrank F A - 1) - 1) := by
  rw [natCard_pureWedgeSet, qBinom_two_mul_denom]

/-- Explicit closed-form Grassmannian point count for `pureWedgeSet F A` over a finite field `F`:
`#Gr(2, A) = (q^a - 1)(q^{a - 1} - 1) / ((q^2 - 1)(q - 1))`. -/
theorem natCard_pureWedgeSet_eq_div :
    Nat.card (pureWedgeSet F A) =
      (Nat.card F ^ Module.finrank F A - 1) * (Nat.card F ^ (Module.finrank F A - 1) - 1) /
        ((Nat.card F ^ 2 - 1) * (Nat.card F - 1)) := by
  have hq : 2 ≤ Nat.card F := Finite.one_lt_card
  have hq2 : 4 ≤ Nat.card F ^ 2 := by nlinarith
  have hpos : 0 < (Nat.card F ^ 2 - 1) * (Nat.card F - 1) :=
    Nat.mul_pos (by omega) (by omega)
  rw [← mul_natCard_pureWedgeSet, Nat.mul_div_cancel_left _ hpos]

/-- Strict projective-space upper bound for the projective pure-wedge locus over any finite field
`F` (including `Nat.card F = 2`): whenever `2 ≤ Module.finrank F A`,
`Nat.card (pureWedgeSet F A) < #ℙ^{2a - 3}(F) = (q ^ (2 * a - 2) - 1) / (q - 1)`. -/
theorem natCard_pureWedgeSet_lt (ha : 2 ≤ Module.finrank F A) :
    Nat.card (pureWedgeSet F A) <
      (Nat.card F ^ (2 * Module.finrank F A - 2) - 1) / (Nat.card F - 1) := by
  rw [natCard_pureWedgeSet]
  exact qBinom_two_lt_proj_card Finite.one_lt_card ha

end FiniteCount

section AvoidanceCharacterization

variable {F A B : Type*} [Field F] [AddCommGroup A] [Module F A] [AddCommGroup B] [Module F B]

/-- A linear map `c : ⋀[F]^2 A →ₗ[F] B` avoids all nonzero pure `2`-wedges if and only if
`c (ιMulti F 2 ![x, y]) = 0 ↔ ιMulti F 2 ![x, y] = 0` for all `x, y : A`. -/
theorem forall_apply_ιMulti_two_ne_zero_iff_eq_zero_iff (c : ⋀[F]^2 A →ₗ[F] B) :
    (∀ x y : A, ιMulti F 2 ![x, y] ≠ 0 → c (ιMulti F 2 ![x, y]) ≠ 0) ↔
      ∀ x y : A, c (ιMulti F 2 ![x, y]) = 0 ↔ ιMulti F 2 ![x, y] = 0 := by
  constructor
  · intro h x y
    refine ⟨fun hc ↦ by_contra fun hne ↦ h x y hne hc, fun h0 ↦ by rw [h0, map_zero]⟩
  · intro h x y hne hc
    exact hne ((h x y).mp hc)

/-- A linear map `c : ⋀[F]^2 A →ₗ[F] B` avoids all nonzero pure `2`-wedges if and only if for
every `v : Fin 2 → A`, `c (ιMulti F 2 v) = 0 ↔ ¬ LinearIndependent F v`. -/
theorem forall_apply_ιMulti_two_ne_zero_iff_not_linearIndependent (c : ⋀[F]^2 A →ₗ[F] B) :
    (∀ x y : A, ιMulti F 2 ![x, y] ≠ 0 → c (ιMulti F 2 ![x, y]) ≠ 0) ↔
      ∀ v : Fin 2 → A, c (ιMulti F 2 v) = 0 ↔ ¬ LinearIndependent F v := by
  rw [forall_apply_ιMulti_two_ne_zero_iff_eq_zero_iff]
  constructor
  · intro h v
    rw [fin2_eq_vecCons v, h (v 0) (v 1), ← not_ne_iff, ιMulti_ne_zero_iff]
  · intro h x y
    rw [h ![x, y], ← ιMulti_ne_zero_iff, not_ne_iff]

end AvoidanceCharacterization

section Avoidance

variable {F A B : Type*} [Field F] [Finite F] [AddCommGroup A] [Module F A]
  [FiniteDimensional F A]

private lemma pureWedge_avoidance_params (ha : 4 ≤ Module.finrank F A) :
    Module.finrank F (⋀[F]^2 A) = ((Module.finrank F A).choose 2 - 1) + 1 ∧
      2 * Module.finrank F A - 3 ≤ (Module.finrank F A).choose 2 - 1 ∧
      Nat.card (pureWedgeSet F A) <
        (Nat.card F ^ ((2 * Module.finrank F A - 3) + 1) - 1) / (Nat.card F - 1) := by
  have hchoose := two_mul_sub_two_le_choose_two ha
  refine ⟨by rw [exteriorPower.finrank_eq]; omega, by omega, ?_⟩
  rw [(by omega : (2 * Module.finrank F A - 3) + 1 = 2 * Module.finrank F A - 2)]
  exact natCard_pureWedgeSet_lt (by omega)

/-- **Projective pure-wedge avoidance**: over any finite field `F` and finite-dimensional
`F`-vector space `A` with `4 ≤ Module.finrank F A`, there exists a `(2 * a - 3)`-codimensional
projective subspace `L : Projectivization.Subspace F (⋀[F]^2 A)` disjoint from `pureWedgeSet F A`
(`Module.finrank F L.submodule = a.choose 2 - (2 * a - 3)`). -/
theorem exists_subspace_disjoint_pureWedgeSet (ha : 4 ≤ Module.finrank F A) :
    ∃ L : Projectivization.Subspace F (⋀[F]^2 A),
      Module.finrank F L.submodule =
        (Module.finrank F A).choose 2 - (2 * Module.finrank F A - 3) ∧
      Disjoint (L : Set (ℙ F (⋀[F]^2 A))) (pureWedgeSet F A) := by
  obtain ⟨hfin, hn, hcard⟩ := pureWedge_avoidance_params (F := F) (A := A) ha
  obtain ⟨L, hL_dim, hdisj⟩ := Projectivization.exists_subspace_disjoint_of_card_lt hfin hn hcard
  have hchoose := two_mul_sub_two_le_choose_two ha
  exact ⟨L, by omega, hdisj⟩

/-- **Linear-submodule pure-wedge avoidance**: over any finite field `F` and finite-dimensional
`F`-vector space `A` with `4 ≤ Module.finrank F A`, there exists a submodule `U ≤ ⋀[F]^2 A` of
dimension `a.choose 2 - (2 * a - 3) ≥ 1` containing no nonzero pure `2`-wedge. -/
theorem exists_submodule_avoiding_pureWedge (ha : 4 ≤ Module.finrank F A) :
    ∃ U : Submodule F (⋀[F]^2 A),
      Module.finrank F U = (Module.finrank F A).choose 2 - (2 * Module.finrank F A - 3) ∧
      ∀ x y : A, ιMulti F 2 ![x, y] ≠ 0 → ιMulti F 2 ![x, y] ∉ U := by
  obtain ⟨L, hL_dim, hdisj⟩ := exists_subspace_disjoint_pureWedgeSet (F := F) (A := A) ha
  refine ⟨L.submodule, hL_dim, fun x y hxy hmem ↦ ?_⟩
  exact Set.disjoint_left.mp hdisj
    ((Projectivization.Subspace.mem_submodule_iff L hxy).mp hmem)
    (mk_ιMulti_mem_pureWedgeSet ![x, y] hxy)

/-- **Surjective linear map avoiding pure `2`-wedges**: over any finite field `F`, for every
finite-dimensional `F`-vector space `A` of dimension `a ≥ 4` and every finite-dimensional
`F`-vector space `B` of dimension `2 * a - 3`, there exists a surjective linear map
`c : ⋀[F]^2 A →ₗ[F] B` whose kernel contains no nonzero pure `2`-wedge. -/
theorem exists_surjective_linearMap_avoiding_pureWedge [AddCommGroup B] [Module F B]
    [FiniteDimensional F B] (ha : 4 ≤ Module.finrank F A)
    (hB : Module.finrank F B = 2 * Module.finrank F A - 3) :
    ∃ c : ⋀[F]^2 A →ₗ[F] B, Function.Surjective c ∧
      ∀ x y : A, ιMulti F 2 ![x, y] ≠ 0 → c (ιMulti F 2 ![x, y]) ≠ 0 := by
  obtain ⟨hfin, hn, hcard⟩ := pureWedge_avoidance_params (F := F) (A := A) ha
  obtain ⟨c, hsurj, havoid⟩ :=
    Projectivization.exists_surjective_linearMap_ker_disjoint_of_card_lt hfin hB hn hcard
  exact ⟨c, hsurj, fun x y hxy ↦ havoid _ hxy (mk_ιMulti_mem_pureWedgeSet ![x, y] hxy)⟩

/-- Coordinate-space form of `exists_surjective_linearMap_avoiding_pureWedge`, landing directly in
`Fin (2 * Module.finrank F A - 3) → F`. -/
theorem exists_surjective_linearMap_avoiding_pureWedge_fin (ha : 4 ≤ Module.finrank F A) :
    ∃ c : ⋀[F]^2 A →ₗ[F] (Fin (2 * Module.finrank F A - 3) → F), Function.Surjective c ∧
      ∀ x y : A, ιMulti F 2 ![x, y] ≠ 0 → c (ιMulti F 2 ![x, y]) ≠ 0 :=
  exists_surjective_linearMap_avoiding_pureWedge ha (Module.finrank_fin_fun F)

/-- Alternating-map form of `exists_surjective_linearMap_avoiding_pureWedge` via
`exteriorPower.alternatingMapLinearEquiv`: over any finite field `F` (of arbitrary characteristic),
there exists an alternating bilinear map `ω : A [⋀^Fin 2]→ₗ[F] B` whose range spans `B` and which
vanishes on a pair `v : Fin 2 → A` if and only if `v` is linearly dependent. -/
theorem exists_alternatingMap_avoiding_linearIndependent [AddCommGroup B] [Module F B]
    [FiniteDimensional F B] (ha : 4 ≤ Module.finrank F A)
    (hB : Module.finrank F B = 2 * Module.finrank F A - 3) :
    ∃ ω : A [⋀^Fin 2]→ₗ[F] B,
      Submodule.span F (Set.range ω) = ⊤ ∧
      ∀ v : Fin 2 → A, ω v = 0 ↔ ¬ LinearIndependent F v := by
  obtain ⟨c, hsurj, havoid⟩ := exists_surjective_linearMap_avoiding_pureWedge ha hB
  refine ⟨(alternatingMapLinearEquiv (R := F) (M := A) (N := B) (n := 2)).symm c, ?_, ?_⟩
  · have hrange : Set.range (c.compAlternatingMap (ιMulti F 2)) =
        c '' Set.range (ιMulti F 2) := by
      ext y
      simp only [Set.mem_range, Set.mem_image, LinearMap.compAlternatingMap_apply]
      exact ⟨fun ⟨v, hv⟩ ↦ ⟨ιMulti F 2 v, ⟨v, rfl⟩, hv⟩,
        fun ⟨_, ⟨v, rfl⟩, hv⟩ ↦ ⟨v, hv⟩⟩
    change Submodule.span F (Set.range (c.compAlternatingMap (ιMulti F 2))) = ⊤
    rw [hrange, ← Submodule.map_span, ιMulti_span, Submodule.map_top,
      LinearMap.range_eq_top.mpr hsurj]
  · intro v
    exact (forall_apply_ιMulti_two_ne_zero_iff_not_linearIndependent c).mp havoid v

end Avoidance

section PrimeFieldAvoidance

variable {p : ℕ} [Fact p.Prime] {A B : Type*} [AddCommGroup A] [Module (ZMod p) A]
  [FiniteDimensional (ZMod p) A] [AddCommGroup B] [Module (ZMod p) B]
  [FiniteDimensional (ZMod p) B]

/-- Prime-field (`ZMod p`) specialization of `exists_surjective_linearMap_avoiding_pureWedge`,
valid for every prime `p` (including `p = 2`) and every finite-dimensional `(ZMod p)`-vector space
`A` of dimension `a ≥ 4`. -/
theorem exists_surjective_linearMap_avoiding_pureWedge_zmod
    (ha : 4 ≤ Module.finrank (ZMod p) A)
    (hB : Module.finrank (ZMod p) B = 2 * Module.finrank (ZMod p) A - 3) :
    ∃ c : ⋀[ZMod p]^2 A →ₗ[ZMod p] B, Function.Surjective c ∧
      ∀ x y : A, ιMulti (ZMod p) 2 ![x, y] ≠ 0 → c (ιMulti (ZMod p) 2 ![x, y]) ≠ 0 :=
  exists_surjective_linearMap_avoiding_pureWedge ha hB

end PrimeFieldAvoidance

end PointCountAndAvoidance

/-! ### Dimension Sharpness (`a ≤ 3`) and Concrete Examples -/

section SharpnessAndWitnesses

section TwoWedgeHelpers

variable {F A : Type*} [Field F] [AddCommGroup A] [Module F A]

private lemma ιMulti_two_sub_left (x x' y : A) :
    ιMulti F 2 ![x - x', y] = ιMulti F 2 ![x, y] - ιMulti F 2 ![x', y] := by
  apply Subtype.ext; simp [ExteriorAlgebra.ιMulti_apply, Matrix.vecTail, sub_mul]

private lemma ιMulti_two_self (x : A) : ιMulti F 2 ![x, x] = 0 :=
  (ιMulti F 2).map_eq_zero_of_eq ![x, x] (i := 0) (j := 1) rfl (by decide)

private lemma ofFinEmbEquiv_symm_pair {n : ℕ} {i j : Fin n} (hij : i < j) :
    ⇑(Set.powersetCard.ofFinEmbEquiv.symm
      (⟨{i, j}, Finset.card_pair hij.ne⟩ : Set.powersetCard (Fin n) 2)) = ![i, j] := by
  let s : Set.powersetCard (Fin n) 2 := ⟨{i, j}, Finset.card_pair hij.ne⟩
  have hmono : StrictMono (![i, j] : Fin 2 → Fin n) := fun a c hac ↦ by
    fin_cases a <;> fin_cases c <;> simp_all
  have hmem : ∀ k : Fin 2, (![i, j] : Fin 2 → Fin n) k ∈ s.1 := fun k ↦ by
    fin_cases k <;> simp [s]
  rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]
  exact (Finset.orderEmbOfFin_unique s.2 hmem hmono).symm

private lemma basis_exteriorPower_two_pair {n : ℕ} (b : Module.Basis (Fin n) F A)
    {i j : Fin n} (hij : i < j) :
    b.exteriorPower 2 ⟨{i, j}, Finset.card_pair hij.ne⟩ = ιMulti F 2 ![b i, b j] := by
  rw [basis_apply, ιMulti_family]
  congr 1; ext k; rw [Function.comp_apply, ofFinEmbEquiv_symm_pair hij]; fin_cases k <;> rfl

private lemma basis_exteriorPower_two_repr_ιMulti {n : ℕ} (b : Module.Basis (Fin n) F A)
    (x y : A) {i j : Fin n} (hij : i < j) :
    (b.exteriorPower 2).repr (ιMulti F 2 ![x, y]) ⟨{i, j}, Finset.card_pair hij.ne⟩ =
      b.coord i x * b.coord j y - b.coord j x * b.coord i y := by
  rw [basis_repr_apply, ιMultiDual_apply_ιMulti, ofFinEmbEquiv_symm_pair hij, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]

end TwoWedgeHelpers

section Sharpness

variable {F A B : Type*} [Field F] [AddCommGroup A] [Module F A] [FiniteDimensional F A]

/-- Over any field `F`, in any vector space `A` of dimension at most `3`, every `2`-vector
`ω : ⋀[F]^2 A` is decomposable (a pure `2`-wedge `ιMulti F 2 ![x, y]`). -/
theorem exists_ιMulti_two_eq_of_finrank_le_three (ha : Module.finrank F A ≤ 3) (ω : ⋀[F]^2 A) :
    ∃ x y : A, ω = ιMulti F 2 ![x, y] := by
  have hcases : Module.finrank F A < 2 ∨ Module.finrank F A = 2 ∨ Module.finrank F A = 3 := by
    omega
  rcases hcases with hlt | h2 | h3
  · exact ⟨0, 0, by rw [eq_zero_of_finrank_lt 2 hlt ω, ιMulti_two_self]⟩
  · let b : Module.Basis (Fin 2) F A := Module.finBasisOfFinrankEq F A h2
    obtain ⟨c, hc⟩ := b.exists_smul_ιMulti_eq ω
    exact ⟨c • b 0, b 1, by rw [← hc, ιMulti_two_smul_left, ← fin2_eq_vecCons ⇑b]⟩
  · let b : Module.Basis (Fin 3) F A := Module.finBasisOfFinrankEq F A h3
    let B := b.exteriorPower 2
    let s01 : Set.powersetCard (Fin 3) 2 := ⟨{0, 1}, Finset.card_pair (by decide)⟩
    let s02 : Set.powersetCard (Fin 3) 2 := ⟨{0, 2}, Finset.card_pair (by decide)⟩
    let s12 : Set.powersetCard (Fin 3) 2 := ⟨{1, 2}, Finset.card_pair (by decide)⟩
    have huniv : (Finset.univ : Finset (Set.powersetCard (Fin 3) 2)) = {s01, s02, s12} := by
      ext ⟨t, ht⟩
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff,
        Subtype.ext_iff]
      exact (by decide : ∀ u : Finset (Fin 3), u.card = 2 →
        u = {0, 1} ∨ u = {0, 2} ∨ u = {1, 2}) t ht
    let c01 : F := B.repr ω s01
    let c02 : F := B.repr ω s02
    let c12 : F := B.repr ω s12
    have hω : ω = c01 • ιMulti F 2 ![b 0, b 1] + c02 • ιMulti F 2 ![b 0, b 2] +
        c12 • ιMulti F 2 ![b 1, b 2] := by
      conv_lhs => rw [← B.sum_repr ω]
      have hne1 : s01 ∉ ({s02, s12} : Finset _) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, s01, s02, s12]; decide
      have hne2 : s02 ∉ ({s12} : Finset _) := by
        simp only [Finset.mem_singleton, Subtype.ext_iff, s02, s12]; decide
      rw [huniv, Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_singleton,
        basis_exteriorPower_two_pair b (by decide : (0 : Fin 3) < 1),
        basis_exteriorPower_two_pair b (by decide : (0 : Fin 3) < 2),
        basis_exteriorPower_two_pair b (by decide : (1 : Fin 3) < 2), add_assoc]
    by_cases hc01 : c01 = 0
    · refine ⟨c02 • b 0 + c12 • b 1, b 2, ?_⟩
      rw [hω, hc01, zero_smul, zero_add, ιMulti_two_add_left, ιMulti_two_smul_left,
        ιMulti_two_smul_left]
    · refine ⟨b 0 - (c12 / c01) • b 2, c01 • b 1 + c02 • b 2, ?_⟩
      rw [hω, ιMulti_two_sub_left, ιMulti_two_add_right, ιMulti_two_add_right,
        ιMulti_two_smul_right, ιMulti_two_smul_right, ιMulti_two_smul_left, ιMulti_two_smul_left,
        ιMulti_two_smul_right, ιMulti_two_smul_right, ιMulti_two_swap (b 1) (b 2),
        ιMulti_two_self, smul_zero, smul_zero, add_zero, smul_neg, smul_neg, sub_neg_eq_add,
        smul_smul, div_mul_cancel₀ c12 hc01]

/-- Over any field `F`, when `Module.finrank F A ≤ 3`, every point of `ℙ F (⋀[F]^2 A)` is a pure
`2`-wedge (`pureWedgeSet F A = Set.univ`). -/
theorem pureWedgeSet_eq_univ_of_finrank_le_three (ha : Module.finrank F A ≤ 3) :
    pureWedgeSet F A = Set.univ := by
  refine Set.eq_univ_of_forall fun p ↦ ?_
  induction p using Projectivization.ind with | h ω hω =>
  exact (mk_mem_pureWedgeSet_iff hω).mpr (exists_ιMulti_two_eq_of_finrank_le_three ha ω)

/-- Over any field `F` (of arbitrary characteristic, including characteristic `2`), when
`4 ≤ Module.finrank F A`, the Plücker locus `pureWedgeSet F A` is a proper subset of
`ℙ F (⋀[F]^2 A)`: for any basis `b`, the `2`-vector `b 0 ∧ b 1 + b 2 ∧ b 3` is nonzero and not a
pure `2`-wedge. -/
theorem pureWedgeSet_ne_univ_of_four_le_finrank (ha : 4 ≤ Module.finrank F A) :
    pureWedgeSet F A ≠ Set.univ := by
  let n := Module.finrank F A
  let b : Module.Basis (Fin n) F A := Module.finBasis F A
  let B := b.exteriorPower 2
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  let i3 : Fin n := ⟨3, by omega⟩
  have h01 : i0 < i1 := by simp [i0, i1]
  have h02 : i0 < i2 := by simp [i0, i2]
  have h03 : i0 < i3 := by simp [i0, i3]
  have h12 : i1 < i2 := by simp [i1, i2]
  have h13 : i1 < i3 := by simp [i1, i3]
  have h23 : i2 < i3 := by simp [i2, i3]
  let s01 : Set.powersetCard (Fin n) 2 := ⟨{i0, i1}, Finset.card_pair h01.ne⟩
  let s23 : Set.powersetCard (Fin n) 2 := ⟨{i2, i3}, Finset.card_pair h23.ne⟩
  let ω : ⋀[F]^2 A := B s01 + B s23
  have hpair_ne : ∀ {s t : Set.powersetCard (Fin n) 2} {k : Fin n},
      k ∈ s.1 → k ∉ t.1 → s ≠ t := fun hks hkt heq ↦ hkt (heq ▸ hks)
  have hs01_ne_s23 : s01 ≠ s23 :=
    hpair_ne (k := i0) (by simp [s01]) (by simp [s23, Fin.ext_iff, i0, i2, i3])
  have hrepr_ω : ∀ s : Set.powersetCard (Fin n) 2,
      B.repr ω s = (if s = s01 then 1 else 0) + (if s = s23 then 1 else 0) := fun s ↦ by
    simp only [ω, map_add, Module.Basis.repr_self, Finsupp.coe_add, Pi.add_apply,
      Finsupp.single_apply, eq_comm]
  have hω_ne : ω ≠ 0 := by
    intro h0
    have hcoord := congr_arg (fun z ↦ B.repr z s01) h0
    simp only [hrepr_ω s01, map_zero, Finsupp.zero_apply, ite_true, hs01_ne_s23, ite_false,
      add_zero] at hcoord
    exact one_ne_zero hcoord
  intro huniv
  obtain ⟨x, y, hxy⟩ := (mk_mem_pureWedgeSet_iff hω_ne).mp (huniv ▸ Set.mem_univ _)
  have hminor : ∀ {a c : Fin n} (hac : a < c),
      b.coord a x * b.coord c y - b.coord c x * b.coord a y =
        (if (⟨{a, c}, Finset.card_pair hac.ne⟩ : Set.powersetCard (Fin n) 2) = s01 then 1 else 0) +
        (if (⟨{a, c}, Finset.card_pair hac.ne⟩ : Set.powersetCard (Fin n) 2) = s23 then 1 else 0) :=
    fun hac ↦ by rw [← basis_exteriorPower_two_repr_ιMulti b x y hac, ← hxy, hrepr_ω]
  have hr01 : b.coord i0 x * b.coord i1 y - b.coord i1 x * b.coord i0 y = 1 := by
    have h := hminor h01
    change _ = (if s01 = s01 then 1 else 0) + (if s01 = s23 then 1 else 0) at h
    simpa only [hs01_ne_s23, ite_true, ite_false, add_zero] using h
  have hr23 : b.coord i2 x * b.coord i3 y - b.coord i3 x * b.coord i2 y = 1 := by
    have h := hminor h23
    change _ = (if s23 = s01 then 1 else 0) + (if s23 = s23 then 1 else 0) at h
    simpa only [hs01_ne_s23.symm, ite_true, ite_false, zero_add] using h
  have hr_zero : ∀ {a c : Fin n} (hac : a < c),
      (a = i0 ∨ a = i1) → (c = i2 ∨ c = i3) →
      b.coord a x * b.coord c y - b.coord c x * b.coord a y = 0 := by
    intro a c hac ha' hc'
    have h1 : (⟨{a, c}, Finset.card_pair hac.ne⟩ : Set.powersetCard (Fin n) 2) ≠ s01 :=
      hpair_ne (k := c) (by simp) (by
        rcases hc' with rfl | rfl <;> simp [s01, Fin.ext_iff, i0, i1, i2, i3])
    have h2 : (⟨{a, c}, Finset.card_pair hac.ne⟩ : Set.powersetCard (Fin n) 2) ≠ s23 :=
      hpair_ne (k := a) (by simp) (by
        rcases ha' with rfl | rfl <;> simp [s23, Fin.ext_iff, i0, i1, i2, i3])
    simpa only [h1, h2, ite_false, add_zero] using hminor hac
  have hplucker :
      (b.coord i0 x * b.coord i1 y - b.coord i1 x * b.coord i0 y) *
          (b.coord i2 x * b.coord i3 y - b.coord i3 x * b.coord i2 y) -
        (b.coord i0 x * b.coord i2 y - b.coord i2 x * b.coord i0 y) *
          (b.coord i1 x * b.coord i3 y - b.coord i3 x * b.coord i1 y) +
        (b.coord i0 x * b.coord i3 y - b.coord i3 x * b.coord i0 y) *
          (b.coord i1 x * b.coord i2 y - b.coord i2 x * b.coord i1 y) = 0 := by
    ring
  rw [hr01, hr23, hr_zero h02 (Or.inl rfl) (Or.inl rfl), hr_zero h13 (Or.inr rfl) (Or.inr rfl),
    hr_zero h03 (Or.inl rfl) (Or.inr rfl), hr_zero h12 (Or.inr rfl) (Or.inl rfl)] at hplucker
  simp only [mul_one, mul_zero, sub_zero, add_zero, one_ne_zero] at hplucker

/-- Over any field `F` and finite-dimensional `F`-vector space `A`, every projective `2`-vector is
pure (`pureWedgeSet F A = Set.univ`) if and only if `Module.finrank F A ≤ 3`. -/
theorem pureWedgeSet_eq_univ_iff :
    pureWedgeSet F A = Set.univ ↔ Module.finrank F A ≤ 3 :=
  ⟨fun h ↦ by_contra fun hgt ↦ pureWedgeSet_ne_univ_of_four_le_finrank (by omega) h,
    pureWedgeSet_eq_univ_of_finrank_le_three⟩

/-- **Dimension sharpness for projective avoidance**: when `Module.finrank F A ≤ 3`, no nonempty
projective subspace `L : Projectivization.Subspace F (⋀[F]^2 A)`
(`0 < Module.finrank F L.submodule`) is disjoint from `pureWedgeSet F A`. -/
theorem not_disjoint_pureWedgeSet_of_finrank_le_three (ha : Module.finrank F A ≤ 3)
    {L : Projectivization.Subspace F (⋀[F]^2 A)} (hL : 0 < Module.finrank F L.submodule) :
    ¬ Disjoint (L : Set (ℙ F (⋀[F]^2 A))) (pureWedgeSet F A) := by
  intro hdisj
  have hnt : Nontrivial L.submodule := Module.nontrivial_of_finrank_pos hL
  obtain ⟨⟨ω, hωL⟩, hne⟩ := exists_ne (0 : L.submodule)
  have hω : ω ≠ 0 := fun h ↦ hne (Subtype.ext h)
  have hpL : Projectivization.mk F ω hω ∈ (L : Set (ℙ F (⋀[F]^2 A))) :=
    (Projectivization.Subspace.mem_submodule_iff L hω).mp hωL
  exact Set.disjoint_left.mp hdisj hpL
    (by rw [pureWedgeSet_eq_univ_of_finrank_le_three ha]; trivial)

/-- **Dimension sharpness for linear maps**: when `Module.finrank F A ≤ 3`, every non-injective
linear map `c : ⋀[F]^2 A →ₗ[F] B` annihilates a nonzero pure `2`-wedge. -/
theorem exists_ιMulti_two_ne_zero_ker_of_not_injective_of_finrank_le_three
    [AddCommGroup B] [Module F B] (ha : Module.finrank F A ≤ 3)
    {c : ⋀[F]^2 A →ₗ[F] B} (hc : ¬ Function.Injective c) :
    ∃ x y : A, ιMulti F 2 ![x, y] ≠ 0 ∧ c (ιMulti F 2 ![x, y]) = 0 := by
  have hker : LinearMap.ker c ≠ ⊥ := fun hbot ↦ hc (LinearMap.ker_eq_bot.mp hbot)
  obtain ⟨ω, hω_ker, hω_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  obtain ⟨x, y, rfl⟩ := exists_ιMulti_two_eq_of_finrank_le_three ha ω
  exact ⟨x, y, hω_ne, hω_ker⟩

/-- At `Module.finrank F A = 3`, `Module.finrank F (⋀[F]^2 A) = 3 = 2 * 3 - 3`, and every linear
map `c : ⋀[F]^2 A →ₗ[F] B` into a space of dimension `< 3` kills a nonzero pure `2`-wedge. -/
theorem exists_ιMulti_two_ne_zero_ker_of_finrank_lt_of_finrank_eq_three
    [AddCommGroup B] [Module F B] [FiniteDimensional F B] (ha : Module.finrank F A = 3)
    (hB : Module.finrank F B < 3) (c : ⋀[F]^2 A →ₗ[F] B) :
    ∃ x y : A, ιMulti F 2 ![x, y] ≠ 0 ∧ c (ιMulti F 2 ![x, y]) = 0 := by
  refine exists_ιMulti_two_ne_zero_ker_of_not_injective_of_finrank_le_three (by omega) ?_
  intro hinj
  have hle : Module.finrank F (⋀[F]^2 A) ≤ Module.finrank F B :=
    LinearMap.finrank_le_finrank_of_injective hinj
  rw [exteriorPower.finrank_eq, ha] at hle
  have h32 : (3 : ℕ).choose 2 = 3 := by decide
  omega

end Sharpness

section Witnesses

/-- Over `ZMod 3`, the projective pure-wedge locus of `Fin 4 → ZMod 3` has cardinality `130`
(`#Gr(2, 4)(𝔽₃) = (81 - 1)(27 - 1) / (8 · 2)`). -/
theorem natCard_pureWedgeSet_fin_four_zmod_three :
    Nat.card (pureWedgeSet (ZMod 3) (Fin 4 → ZMod 3)) = 130 := by
  rw [natCard_pureWedgeSet, Nat.card_zmod, Module.finrank_fin_fun]
  decide

/-- On `Fin 4 → ZMod 3`, the projective pure-wedge locus
`pureWedgeSet (ZMod 3) (Fin 4 → ZMod 3)` is both nonempty and a proper subset of
`ℙ (ZMod 3) (⋀[ZMod 3]^2 (Fin 4 → ZMod 3))`. -/
theorem exists_mem_and_notMem_pureWedgeSet_fin_four_zmod_three :
    (∃ p : ℙ (ZMod 3) (⋀[ZMod 3]^2 (Fin 4 → ZMod 3)),
        p ∈ pureWedgeSet (ZMod 3) (Fin 4 → ZMod 3)) ∧
    (∃ p : ℙ (ZMod 3) (⋀[ZMod 3]^2 (Fin 4 → ZMod 3)),
        p ∉ pureWedgeSet (ZMod 3) (Fin 4 → ZMod 3)) := by
  constructor
  · have hcard : 0 < Nat.card (pureWedgeSet (ZMod 3) (Fin 4 → ZMod 3)) := by
      rw [natCard_pureWedgeSet_fin_four_zmod_three]; decide
    obtain ⟨⟨p, hp⟩⟩ := Nat.card_pos_iff.mp hcard
    exact ⟨p, hp⟩
  · have hne : pureWedgeSet (ZMod 3) (Fin 4 → ZMod 3) ≠ Set.univ :=
      pureWedgeSet_ne_univ_of_four_le_finrank (by rw [Module.finrank_fin_fun])
    by_contra hall
    push Not at hall
    exact hne (Set.eq_univ_of_forall hall)

/-- Over `ZMod 3` in dimension `4`, there exists a surjective linear map
`c : ⋀[ZMod 3]^2 (Fin 4 → ZMod 3) →ₗ[ZMod 3] (Fin 5 → ZMod 3)` whose `1`-dimensional kernel
contains no nonzero pure `2`-wedge. -/
theorem exists_surjective_linearMap_avoiding_pureWedge_fin_four_zmod_three :
    ∃ c : ⋀[ZMod 3]^2 (Fin 4 → ZMod 3) →ₗ[ZMod 3] (Fin 5 → ZMod 3),
      Function.Surjective c ∧
      Module.finrank (ZMod 3) (LinearMap.ker c) = 1 ∧
      ∀ x y : Fin 4 → ZMod 3,
        ιMulti (ZMod 3) 2 ![x, y] ≠ 0 → c (ιMulti (ZMod 3) 2 ![x, y]) ≠ 0 := by
  have ha : 4 ≤ Module.finrank (ZMod 3) (Fin 4 → ZMod 3) := by rw [Module.finrank_fin_fun]
  have hB : Module.finrank (ZMod 3) (Fin 5 → ZMod 3) =
      2 * Module.finrank (ZMod 3) (Fin 4 → ZMod 3) - 3 := by simp only [Module.finrank_fin_fun]
  obtain ⟨c, hsurj, havoid⟩ := exists_surjective_linearMap_avoiding_pureWedge ha hB
  have hker : Module.finrank (ZMod 3) (LinearMap.ker c) = 1 := by
    have hrk := LinearMap.finrank_range_add_finrank_ker c
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, exteriorPower.finrank_eq,
      Module.finrank_fin_fun, Module.finrank_fin_fun] at hrk
    have h42 : (4 : ℕ).choose 2 = 6 := by decide
    omega
  exact ⟨c, hsurj, hker, havoid⟩

end Witnesses

end SharpnessAndWitnesses

end exteriorPower
