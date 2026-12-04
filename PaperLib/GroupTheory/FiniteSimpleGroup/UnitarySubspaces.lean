module

public import PaperLib.Analysis.QCalculus.OmegaProductBounds
public import PaperLib.FieldTheory.Finite.QuadraticInvolution
public import PaperLib.GroupTheory.FiniteSimpleGroup.Aschbacher.Classes
public import PaperLib.GroupTheory.SingerCycle.UnitaryHermitian
public import PaperLib.LinearAlgebra.SesquilinearForm.HermitianCharacter
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Determinant

import PaperLib.LinearAlgebra.SesquilinearForm.SigmaHermitian
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Projection
import Mathlib.RingTheory.Finiteness.Cardinality

/-!
# Nondegenerate Hermitian Subspaces, Witt Transitivity, Stabilizers, and Counting

Subspace geometry and exact counting for nondegenerate Hermitian spaces $(V, \Phi)$ over a finite
field $E$ equipped with a quadratic involution $\sigma = \mathrm{star}$ of fixed field size $q$,
proved under standard Lean axioms:
- Restricted Hermitian forms `SingerCycle.hermitianRestrict`, orthogonal complements
  `SingerCycle.hermitianOrthogonal`, rank-nullity dimension formula, and nondegenerate subspace
  splitting (`IsCompl U (hermitianOrthogonal Φ U)`).
- Special unitary group `SingerCycle.specialHermitianUnitarySubgroup`, unitary determinant property,
  explicit norm-1 transvection-like scaling maps `SingerCycle.hermitianScale`, and Witt
  transitivity for `GU`, `SU`, and intermediate subgroups `SU ≤ G ≤ GU`.
- Setwise subspace stabilizer `SingerCycle.unitarySubspaceStabilizer`, product isomorphism with
  `GU(U) × GU(U⊥)`, and Kleidman--Liebeck Lemma 4.1.1(iv,v) surjectivity of restriction from
  `G ∩ stabilizer(U)` onto `GU(U)` when `dim U < dim V`.
- Exact fiber counts for unit-norm and isotropic vectors, inductive order formula for `GU(V)`
  (`q ^ (d ^ 2) * QCalculus.omegaProd d (-q)`), and count of nondegenerate `e`-subspaces
  (`q ^ (2 * e * (d - e)) * QCalculus.qBinomRatio (-q) d e`).

## Main declarations

* `SingerCycle.hermitianRestrict`, `SingerCycle.hermitianOrthogonal`,
  `SingerCycle.hermitianOrthogonal_finrank`, `SingerCycle.unitaryNondegenerateSubspaces`,
  `SingerCycle.isCompl_hermitianOrthogonal_of_separatingLeft`,
  `SingerCycle.separatingLeft_hermitianRestrict_orthogonal`.
* `SingerCycle.specialHermitianUnitarySubgroup`,
  `SingerCycle.det_mem_unitary_of_mem_hermitianUnitarySubgroup`,
  `SingerCycle.exists_mem_unitaryNondegenerateSubspaces`.
* `SingerCycle.hermitianScale`, `SingerCycle.exists_hermitianUnitary_map_eq`,
  `SingerCycle.exists_specialHermitianUnitary_map_eq`,
  `SingerCycle.exists_mem_map_eq_of_specialHermitianUnitarySubgroup_le`.
* `SingerCycle.unitarySubspaceStabilizer`, `SingerCycle.unitarySubspaceStabilizerEquivProd`,
  `SingerCycle.exists_specialHermitianUnitary_restrict_eq`,
  `SingerCycle.unitary_stabilizer_restrict_surjective`.
* `SingerCycle.natCard_unit_sphere_hermitian`,
  `SingerCycle.natCard_isotropic_vectors_hermitian`,
  `SingerCycle.natCard_hermitianUnitarySubgroup_int`,
  `SingerCycle.natCard_hermitianUnitarySubgroup`,
  `SingerCycle.natCard_unitaryNondegenerateSubspaces`.
-/

public section

namespace SingerCycle

open scoped Matrix

/-! ### 1. Restricted Forms, Orthogonal Complements, and Special Unitary Subgroups -/

section RestrictedForm

variable {E V : Type*} [Field E] [StarRing E] [AddCommGroup V] [Module E V]

/-- Restriction of a Hermitian form `Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E` to a submodule `U`. -/
def hermitianRestrict (Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E) (U : Submodule E V) :
    U →ₗ[E] U →ₛₗ[starRingEnd E] E :=
  Φ.domRestrict₁₂ U U

/-- Definitional characterization of `SingerCycle.hermitianRestrict`. -/
theorem hermitianRestrict_def (Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E) (U : Submodule E V) :
    hermitianRestrict Φ U = Φ.domRestrict₁₂ U U := by rfl

@[simp, grind =]
theorem hermitianRestrict_apply (Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E) (U : Submodule E V)
    (u v : U) : hermitianRestrict Φ U u v = Φ u.1 v.1 := by rfl

/-- Symmetry of a Hermitian form is preserved under restriction to any submodule `U`. -/
theorem isSymm_hermitianRestrict {Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E}
    (hHerm : Φ.flip.IsSymm) (U : Submodule E V) : (hermitianRestrict Φ U).flip.IsSymm :=
  ⟨fun u v ↦ hHerm.eq u.1 v.1⟩

/-- Symmetry of vanishing `Φ u v = 0 ↔ Φ v u = 0` for a Hermitian form `Φ`. -/
theorem eq_zero_comm_of_isSymm {Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E}
    (hHerm : Φ.flip.IsSymm) {u v : V} : Φ u v = 0 ↔ Φ v u = 0 := by
  have h1 := hHerm.eq u v
  have h2 := hHerm.eq v u
  simp only [LinearMap.flip_apply, starRingEnd_apply] at h1 h2
  exact ⟨fun h ↦ by rw [← h2, h, star_zero], fun h ↦ by rw [← h1, h, star_zero]⟩

/-- The orthogonal complement `{v : V | ∀ u ∈ U, Φ v u = 0}` of a submodule `U` with respect
to `Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E`. -/
def hermitianOrthogonal (Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E) (U : Submodule E V) :
    Submodule E V where
  carrier := {v | ∀ u ∈ U, Φ v u = 0}
  add_mem' {x y} hx hy u hu := by rw [map_add, LinearMap.add_apply, hx u hu, hy u hu, add_zero]
  zero_mem' u _ := by simp
  smul_mem' c x hx u hu := by rw [map_smul, LinearMap.smul_apply, hx u hu, smul_zero]

/-- Characterization unfolding `SingerCycle.hermitianOrthogonal`. -/
theorem hermitianOrthogonal_eq_orthogonalBilin (Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E)
    (U : Submodule E V) : hermitianOrthogonal Φ U = U.orthogonalBilin Φ.flip := by rfl

@[simp, grind =]
theorem mem_hermitianOrthogonal_iff {Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E}
    {U : Submodule E V} {v : V} : v ∈ hermitianOrthogonal Φ U ↔ ∀ u ∈ U, Φ v u = 0 := Iff.rfl

/-- Dimension formula `dim U⊥ = dim V - dim U` for any submodule `U` when `Φ` is left-separating
and `V` is finite-dimensional. -/
theorem hermitianOrthogonal_finrank [FiniteDimensional E V]
    {Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E} (hND : Φ.SeparatingLeft) (U : Submodule E V) :
    Module.finrank E (hermitianOrthogonal Φ U) = Module.finrank E V - Module.finrank E U := by
  classical
  let d := Module.finrank E V
  let bV : Module.Basis (Fin d) E V := Module.finBasis E V
  let R : V →ₗ[E] (Fin d → E) :=
    { toFun := fun v j ↦ Φ v (bV j)
      map_add' := fun x y ↦ funext fun j ↦ by simp
      map_smul' := fun c x ↦ funext fun j ↦ by simp }
  have hR_inj : Function.Injective R := (LinearMap.ker_eq_bot).mp <| by
    rw [eq_bot_iff]; intro v hv
    rw [Submodule.mem_bot]; apply hND v; intro w
    rw [← bV.sum_repr w, map_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [LinearMap.map_smulₛₗ, starRingEnd_apply]
    have hj := congrFun (LinearMap.mem_ker.mp hv) j
    change Φ v (bV j) = 0 at hj
    rw [hj, smul_zero]
  have hR_surj : Function.Surjective R := by
    have hfin : Module.finrank E V = Module.finrank E (Fin d → E) := by simp [d]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hR_inj
  let m := Module.finrank E U
  let bU : Module.Basis (Fin m) E U := Module.finBasis E U
  let T : V →ₗ[E] (Fin m → E) :=
    { toFun := fun v i ↦ Φ v (bU i).1
      map_add' := fun x y ↦ funext fun i ↦ by simp
      map_smul' := fun c x ↦ funext fun i ↦ by simp }
  have hker : LinearMap.ker T = hermitianOrthogonal Φ U := by
    ext v; rw [LinearMap.mem_ker, mem_hermitianOrthogonal_iff]
    constructor
    · intro hv u hu
      have hu' : (⟨u, hu⟩ : U) = ∑ i : Fin m, bU.repr ⟨u, hu⟩ i • bU i := (bU.sum_repr _).symm
      have hu_val : u = ∑ i : Fin m, bU.repr ⟨u, hu⟩ i • (bU i).1 := by
        simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using congrArg Subtype.val hu'
      rw [hu_val, map_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [LinearMap.map_smulₛₗ, starRingEnd_apply]
      have hi := congrFun hv i
      change Φ v (bU i).1 = 0 at hi
      rw [hi, smul_zero]
    · intro hv; ext i; exact hv (bU i).1 (bU i).2
  have hsurj : Function.Surjective T := fun y ↦ by
    obtain ⟨C, hUC⟩ := U.exists_isCompl
    let φ : U →ₗ[E] E := bU.constr E fun i ↦ star (y i)
    let ψ : V →ₗ[E] E := φ.comp (U.projectionOnto C hUC)
    obtain ⟨v, hv⟩ := hR_surj fun j ↦ star (ψ (bV j))
    refine ⟨v, funext fun i ↦ ?_⟩
    have hstar : ∀ w : V, Φ v w = star (ψ w) := fun w ↦ by
      rw [← bV.sum_repr w, map_sum, map_sum, star_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [LinearMap.map_smulₛₗ, starRingEnd_apply, map_smul, smul_eq_mul, star_mul']
      have hj := congrFun hv j
      change Φ v (bV j) = star (ψ (bV j)) at hj
      rw [hj, mul_comm]
    change Φ v (bU i).1 = y i
    rw [hstar (bU i).1]
    have hψ : ψ (bU i).1 = φ (bU i) := by
      simp [ψ, U.projectionOnto_apply_left hUC]
    rw [hψ, bU.constr_basis, star_star]
  have hdim := LinearMap.finrank_range_add_finrank_ker T
  rw [LinearMap.range_eq_top.mpr hsurj, hker, finrank_top, Module.finrank_fin_fun] at hdim
  have hle : m ≤ Module.finrank E V := Submodule.finrank_le U
  omega

/-- The set of `e`-dimensional nondegenerate subspaces of `(V, Φ)`. -/
def unitaryNondegenerateSubspaces (Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E) (e : ℕ) :
    Set (Submodule E V) :=
  {U | Module.finrank E U = e ∧ (hermitianRestrict Φ U).SeparatingLeft}

/-- Definitional characterization of `SingerCycle.unitaryNondegenerateSubspaces`. -/
theorem unitaryNondegenerateSubspaces_def (Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E) (e : ℕ) :
    unitaryNondegenerateSubspaces Φ e =
      {U : Submodule E V | Module.finrank E U = e ∧ (hermitianRestrict Φ U).SeparatingLeft} := by
  rfl

@[simp, grind =]
theorem mem_unitaryNondegenerateSubspaces_iff {Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E} {e : ℕ}
    {U : Submodule E V} :
    U ∈ unitaryNondegenerateSubspaces Φ e ↔
      Module.finrank E U = e ∧ (hermitianRestrict Φ U).SeparatingLeft := Iff.rfl

/-- Left-separating restriction matches `Aschbacher.IsNondegenerateSubspace`. -/
theorem separatingLeft_hermitianRestrict_iff_isNondegenerateSubspace
    {Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E} {U : Submodule E V} :
    (hermitianRestrict Φ U).SeparatingLeft ↔
      Aschbacher.IsNondegenerateSubspace (fun u v ↦ Φ u v) U := by
  constructor
  · intro h u hu hall
    exact congrArg Subtype.val (h ⟨u, hu⟩ fun v ↦ hall v.1 v.2)
  · intro h ⟨u, hu⟩ hall
    exact Subtype.ext (h u hu fun v hv ↦ hall ⟨v, hv⟩)

/-- A nondegenerate subspace `U` splits `V` as `U ⊕ U⊥`. -/
theorem isCompl_hermitianOrthogonal_of_separatingLeft [FiniteDimensional E V]
    {Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E} (hND : Φ.SeparatingLeft) {U : Submodule E V}
    (hU : (hermitianRestrict Φ U).SeparatingLeft) :
    IsCompl U (hermitianOrthogonal Φ U) := by
  have hinf : U ⊓ hermitianOrthogonal Φ U = ⊥ := by
    rw [eq_bot_iff]; intro v ⟨hvU, hvO⟩
    rw [Submodule.mem_bot]
    exact congrArg Subtype.val <| hU ⟨v, hvU⟩ fun u ↦ (mem_hermitianOrthogonal_iff.mp hvO) u.1 u.2
  have hdim : Module.finrank E U + Module.finrank E (hermitianOrthogonal Φ U) =
      Module.finrank E V := by
    rw [hermitianOrthogonal_finrank hND U]
    have hle : Module.finrank E U ≤ Module.finrank E V := Submodule.finrank_le U
    omega
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq U (hermitianOrthogonal Φ U)
  rw [hinf, finrank_bot, add_zero, hdim] at hgrass
  exact IsCompl.of_eq hinf (Submodule.eq_top_of_finrank_eq hgrass)

/-- The orthogonal complement of a nondegenerate subspace is again nondegenerate. -/
theorem separatingLeft_hermitianRestrict_orthogonal [FiniteDimensional E V]
    {Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E} (hND : Φ.SeparatingLeft) {U : Submodule E V}
    (hU : (hermitianRestrict Φ U).SeparatingLeft) :
    (hermitianRestrict Φ (hermitianOrthogonal Φ U)).SeparatingLeft := by
  intro w hw
  apply Subtype.ext; apply hND w.1; intro z
  have hcompl := isCompl_hermitianOrthogonal_of_separatingLeft hND hU
  have hz : z ∈ U ⊔ hermitianOrthogonal Φ U := hcompl.codisjoint.eq_top ▸ Submodule.mem_top
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hz
  rw [map_add, mem_hermitianOrthogonal_iff.mp w.2 u hu, zero_add]
  exact hw ⟨v, hv⟩

/-- Double orthogonal complement `(U⊥)⊥ = U` for any submodule `U` under a nondegenerate
Hermitian form. -/
theorem hermitianOrthogonal_hermitianOrthogonal [FiniteDimensional E V]
    {Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E} (hHerm : Φ.flip.IsSymm) (hND : Φ.SeparatingLeft)
    (U : Submodule E V) : hermitianOrthogonal Φ (hermitianOrthogonal Φ U) = U := by
  refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
  · intro u hu; rw [mem_hermitianOrthogonal_iff]; intro v hv
    exact (eq_zero_comm_of_isSymm hHerm).mp (hv u hu)
  · rw [hermitianOrthogonal_finrank hND, hermitianOrthogonal_finrank hND]
    have hle : Module.finrank E U ≤ Module.finrank E V := Submodule.finrank_le U
    omega

/-- The special unitary subgroup `SU(V, Φ)` of `V ≃ₗ[E] V`. -/
def specialHermitianUnitarySubgroup (Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E) :
    Subgroup (V ≃ₗ[E] V) where
  carrier := {g | g ∈ hermitianUnitarySubgroup Φ ∧ LinearEquiv.det g = 1}
  one_mem' := ⟨one_mem _, map_one _⟩
  mul_mem' {g h} hg hh := ⟨mul_mem hg.1 hh.1, by rw [map_mul, hg.2, hh.2, mul_one]⟩
  inv_mem' {g} hg := ⟨inv_mem hg.1, by rw [map_inv, hg.2, inv_one]⟩

/-- Characterization unfolding `SingerCycle.specialHermitianUnitarySubgroup`. -/
theorem specialHermitianUnitarySubgroup_def (Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E) :
    (specialHermitianUnitarySubgroup Φ : Set (V ≃ₗ[E] V)) =
      {g | g ∈ hermitianUnitarySubgroup Φ ∧ LinearEquiv.det g = 1} := by rfl

@[simp, grind =]
theorem mem_specialHermitianUnitarySubgroup_iff {Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E}
    {g : V ≃ₗ[E] V} :
    g ∈ specialHermitianUnitarySubgroup Φ ↔
      g ∈ hermitianUnitarySubgroup Φ ∧ LinearEquiv.det g = 1 := Iff.rfl

/-- Inclusion `SU(V, Φ) ≤ GU(V, Φ)`. -/
theorem specialHermitianUnitarySubgroup_le (Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E) :
    specialHermitianUnitarySubgroup Φ ≤ hermitianUnitarySubgroup Φ :=
  fun _ hg ↦ hg.1

/-- `SU(V, Φ)` is normal inside `GU(V, Φ)`. -/
theorem normal_specialHermitianUnitarySubgroup (Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E) :
    ((specialHermitianUnitarySubgroup Φ).subgroupOf (hermitianUnitarySubgroup Φ)).Normal := by
  refine ⟨fun n hn g ↦ ?_⟩
  simp only [Subgroup.mem_subgroupOf, mem_specialHermitianUnitarySubgroup_iff] at hn ⊢
  refine ⟨mul_mem (mul_mem g.2 hn.1) (inv_mem g.2), ?_⟩
  simp [map_mul, map_inv, hn.2]

/-- Every element of `GU(V, Φ)` has determinant in `unitary E`. -/
theorem det_mem_unitary_of_mem_hermitianUnitarySubgroup [Finite E]
    [FiniteField.IsQuadraticInvolution (starRingEnd E)] [FiniteDimensional E V]
    {Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E} (hHerm : Φ.flip.IsSymm) (hND : Φ.SeparatingLeft)
    {g : V ≃ₗ[E] V} (hg : g ∈ hermitianUnitarySubgroup Φ) :
    (LinearEquiv.det g : E) ∈ unitary E := by
  obtain ⟨b, hb⟩ := exists_orthonormal_basis_hermitian hHerm hND
  let M := hermitianUnitaryEquivMatrix b hb ⟨g, hg⟩
  have hdet : (M.1).det = (LinearEquiv.det g : E) := by
    rw [coe_hermitianUnitaryEquivMatrix_apply, LinearMap.det_toMatrix, LinearEquiv.coe_det]
  have h1 : M.1 * M.1ᴴ = 1 := M.2.2
  have h2 : M.1ᴴ * M.1 = 1 := M.2.1
  have hmul1 : star (M.1).det * (M.1).det = 1 := by
    rw [← Matrix.det_conjTranspose, ← Matrix.det_mul, h2, Matrix.det_one]
  have hmul2 : (M.1).det * star (M.1).det = 1 := by
    rw [← Matrix.det_conjTranspose, ← Matrix.det_mul, h1, Matrix.det_one]
  rw [← hdet]
  exact ⟨hmul1, hmul2⟩

/-- Existence of a nondegenerate subspace of every dimension `e ≤ finrank E V`. -/
theorem exists_mem_unitaryNondegenerateSubspaces [Finite E]
    [FiniteField.IsQuadraticInvolution (starRingEnd E)] [FiniteDimensional E V]
    {Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E} (hHerm : Φ.flip.IsSymm) (hND : Φ.SeparatingLeft)
    {e : ℕ} (he : e ≤ Module.finrank E V) :
    ∃ U : Submodule E V, U ∈ unitaryNondegenerateSubspaces Φ e := by
  obtain ⟨b, hb⟩ := exists_orthonormal_basis_hermitian hHerm hND
  let f : Fin e → V := fun i ↦ b (Fin.castLE he i)
  have hli : LinearIndependent E f := b.linearIndependent.comp _ (Fin.castLE_injective he)
  let U : Submodule E V := Submodule.span E (Set.range f)
  refine ⟨U, ?_, ?_⟩
  · rw [finrank_span_eq_card hli, Fintype.card_fin]
  · intro u hu
    apply Subtype.ext
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun E).mp u.2
    have hc0 : ∀ i : Fin e, c i = 0 := fun i ↦ by
      have hi := hu ⟨f i, Submodule.subset_span ⟨i, rfl⟩⟩
      rw [hermitianRestrict_apply, ← hc, map_sum, LinearMap.sum_apply] at hi
      dsimp only at hi
      have hsum : ∑ x : Fin e, Φ (c x • f x) (f i) = c i := by
        rw [Finset.sum_eq_single i]
        · simp [f, hb]
        · intro j _ hji
          have hne : Fin.castLE he j ≠ Fin.castLE he i :=
            fun h ↦ hji (Fin.castLE_injective he h)
          simp [f, hb, hne]
        · simp
      rwa [hsum] at hi
    rw [← hc]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [hc0 i, zero_smul]

end RestrictedForm

/-! ### 2. Norm-One Scaling Maps, Witt Transitivity, and Subspace Stabilizers -/

section WittTransitivity

variable {E V : Type*} [Field E] [StarRing E] [AddCommGroup V] [Module E V]

/-- Unitary scaling map `v ↦ v + ((u - 1) * Φ v w₀) • w₀` along a unit-norm vector `Φ w₀ w₀ = 1`.
It scales `w₀ ↦ u • w₀`, fixes `(E ∙ w₀)⊥` pointwise, preserves `Φ`, and has determinant `u`. -/
def hermitianScale (Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E) (hHerm : Φ.flip.IsSymm)
    {w₀ : V} (hw₀ : Φ w₀ w₀ = 1) (u : unitary E) : hermitianUnitarySubgroup Φ :=
  let toLin (z : E) : V →ₗ[E] V :=
    { toFun := fun v ↦ v + ((z - 1) * Φ v w₀) • w₀
      map_add' := fun x y ↦ by simp only [map_add, LinearMap.add_apply, mul_add, add_smul]; abel
      map_smul' := fun c x ↦ by
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, smul_add, RingHom.id_apply]
        rw [mul_left_comm, ← smul_smul] }
  have hcomp (z₁ z₂ : E) (hz : z₁ * z₂ = 1) (v : V) : toLin z₁ (toLin z₂ v) = v := by
    simp only [toLin, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul, hw₀, mul_one]
    have hcoeff :
        (z₁ - 1) * Φ v w₀ + ((z₂ - 1) * Φ v w₀ + (z₂ - 1) * Φ v w₀ * (z₁ - 1)) = 0 := by
      linear_combination (Φ v w₀) * hz
    rw [smul_add, smul_smul, add_assoc v, ← add_smul, ← add_smul, hcoeff, zero_smul, add_zero]
  ⟨{ toFun := toLin (u : E)
     invFun := toLin (star (u : E))
     left_inv := hcomp (star (u : E)) (u : E) u.2.1
     right_inv := hcomp (u : E) (star (u : E)) u.2.2
     map_add' := (toLin (u : E)).map_add'
     map_smul' := (toLin (u : E)).map_smul' },
   fun x y ↦ by
     simp only [LinearEquiv.coe_mk, toLin, LinearMap.coe_mk, AddHom.coe_mk, map_add,
       LinearMap.add_apply, map_smul, LinearMap.smul_apply, LinearMap.map_smulₛₗ,
       starRingEnd_apply, smul_eq_mul, hw₀, mul_one]
     have hy : Φ w₀ y = star (Φ y w₀) := by
       have h := hHerm.eq w₀ y
       simp only [LinearMap.flip_apply, starRingEnd_apply] at h
       exact h.symm
     rw [hy, star_mul', star_sub, star_one]
     have hu : (u : E) * star (u : E) = 1 := u.2.2
     linear_combination (Φ x w₀ * star (Φ y w₀)) * hu⟩

@[simp, grind =]
theorem hermitianScale_apply (Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E) (hHerm : Φ.flip.IsSymm)
    {w₀ : V} (hw₀ : Φ w₀ w₀ = 1) (u : unitary E) (v : V) :
    (hermitianScale Φ hHerm hw₀ u).1 v = v + (((u : E) - 1) * Φ v w₀) • w₀ := by rfl

@[grind =]
theorem hermitianScale_self (Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E) (hHerm : Φ.flip.IsSymm)
    {w₀ : V} (hw₀ : Φ w₀ w₀ = 1) (u : unitary E) :
    (hermitianScale Φ hHerm hw₀ u).1 w₀ = (u : E) • w₀ := by
  rw [hermitianScale_apply, hw₀, mul_one, sub_smul, one_smul, add_sub_cancel]

/-- `hermitianScale` fixes every vector orthogonal to `w₀`. -/
theorem hermitianScale_of_mem_orthogonal (Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E)
    (hHerm : Φ.flip.IsSymm) {w₀ : V} (hw₀ : Φ w₀ w₀ = 1) (u : unitary E)
    {v : V} (hv : v ∈ hermitianOrthogonal Φ (E ∙ w₀)) :
    (hermitianScale Φ hHerm hw₀ u).1 v = v := by
  rw [hermitianScale_apply, mem_hermitianOrthogonal_iff.mp hv w₀ (Submodule.subset_span rfl),
    mul_zero, zero_smul, add_zero]

private lemma isCompl_span_unit_vector (Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E)
    {w₀ : V} (hw₀ : Φ w₀ w₀ = 1) :
    IsCompl (E ∙ w₀) (hermitianOrthogonal Φ (E ∙ w₀)) := by
  have hinf : (E ∙ w₀) ⊓ hermitianOrthogonal Φ (E ∙ w₀) = ⊥ := by
    rw [eq_bot_iff]; intro v ⟨hv1, hv2⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv1
    have h0 := mem_hermitianOrthogonal_iff.mp hv2 w₀ (Submodule.subset_span rfl)
    rw [map_smul, LinearMap.smul_apply, hw₀, smul_eq_mul, mul_one] at h0
    simp [h0]
  have hsup : (E ∙ w₀) ⊔ hermitianOrthogonal Φ (E ∙ w₀) = ⊤ := by
    rw [eq_top_iff]; intro z _
    have hproj : z - Φ z w₀ • w₀ ∈ hermitianOrthogonal Φ (E ∙ w₀) := by
      rw [mem_hermitianOrthogonal_iff]; intro x hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
      simp [LinearMap.map_smulₛₗ, starRingEnd_apply, hw₀]
    rw [show z = Φ z w₀ • w₀ + (z - Φ z w₀ • w₀) by abel]
    exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.subset_span rfl)) hproj
  exact IsCompl.of_eq hinf hsup

/-- Determinant of `hermitianScale Φ hHerm hw₀ u` equals `u` in `E`. -/
theorem det_hermitianScale [FiniteDimensional E V]
    (Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E) (hHerm : Φ.flip.IsSymm)
    {w₀ : V} (hw₀ : Φ w₀ w₀ = 1) (u : unitary E) :
    (LinearEquiv.det (hermitianScale Φ hHerm hw₀ u).1 : E) = (u : E) := by
  let L := E ∙ w₀
  let W := hermitianOrthogonal Φ L
  have hcompl := isCompl_span_unit_vector Φ hw₀
  let e := Submodule.prodEquivOfIsCompl L W hcompl
  let sL : L ≃ₗ[E] L :=
    { toFun := fun x ↦ (u : E) • x
      invFun := fun x ↦ star (u : E) • x
      left_inv := fun x ↦ by dsimp only; rw [smul_smul, u.2.1, one_smul]
      right_inv := fun x ↦ by dsimp only; rw [smul_smul, u.2.2, one_smul]
      map_add' := fun x y ↦ smul_add _ x y
      map_smul' := fun c x ↦ by simp only [RingHom.id_apply]; rw [smul_comm] }
  let sW : W ≃ₗ[E] W := LinearEquiv.refl E W
  have hconj : ((e.symm.trans (sL.prodCongr sW)).trans e) =
      (hermitianScale Φ hHerm hw₀ u).1 := by
    ext v
    rcases hv : e.symm v with ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    have hxy : x + y = v :=
      (congrArg e hv).symm.trans (e.apply_symm_apply v)
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    have hleft : ((e.symm.trans (sL.prodCongr sW)).trans e) v = (u : E) • (c • w₀) + y := by
      change e (sL (e.symm v).1, sW (e.symm v).2) = _
      rw [hv]
      rfl
    have hright : (hermitianScale Φ hHerm hw₀ u).1 v = (u : E) • (c • w₀) + y := by
      rw [← hxy, map_add, map_smul, hermitianScale_self,
        hermitianScale_of_mem_orthogonal Φ hHerm hw₀ u hy, smul_comm]
    exact hleft.trans hright.symm
  have hdet_eq : LinearEquiv.det (hermitianScale Φ hHerm hw₀ u).1 =
      LinearEquiv.det (sL.prodCongr sW) := by
    rw [← hconj, LinearEquiv.det_conj]
  rw [hdet_eq, LinearEquiv.coe_det]
  have hprod : ((sL.prodCongr sW : L × W →ₗ[E] L × W)) =
      (sL : L →ₗ[E] L).prodMap (sW : W →ₗ[E] W) := rfl
  rw [hprod, LinearMap.det_prodMap]
  have hw0 : w₀ ≠ 0 := fun h0 ↦ by simp [h0] at hw₀
  have hfinL : Module.finrank E L = 1 := finrank_span_singleton hw0
  have hsL : (sL : L →ₗ[E] L) = (u : E) • LinearMap.id := by
    ext ⟨x, hx⟩; simp [sL]
  have hsW : (sW : W →ₗ[E] W) = LinearMap.id := by
    ext ⟨x, hx⟩; simp [sW]
  rw [hsL, hsW, LinearMap.det_smul, LinearMap.det_id, LinearMap.det_id, hfinL, pow_one, mul_one,
    mul_one]

/-- **Witt transitivity for `GU`**: any two nondegenerate subspaces of the same dimension `e`
lie in the same `hermitianUnitarySubgroup Φ`-orbit. -/
theorem exists_hermitianUnitary_map_eq [Finite E]
    [FiniteField.IsQuadraticInvolution (starRingEnd E)] [FiniteDimensional E V]
    {Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E} (hHerm : Φ.flip.IsSymm) (hND : Φ.SeparatingLeft)
    {e : ℕ} {U₁ U₂ : Submodule E V} (hU₁ : U₁ ∈ unitaryNondegenerateSubspaces Φ e)
    (hU₂ : U₂ ∈ unitaryNondegenerateSubspaces Φ e) :
    ∃ g ∈ hermitianUnitarySubgroup Φ, U₁.map (g : V →ₗ[E] V) = U₂ := by
  have hU₁_dim : Module.finrank E U₁ = e := (mem_unitaryNondegenerateSubspaces_iff.mp hU₁).1
  have hU₁_nd : (hermitianRestrict Φ U₁).SeparatingLeft :=
    (mem_unitaryNondegenerateSubspaces_iff.mp hU₁).2
  have hU₂_dim : Module.finrank E U₂ = e := (mem_unitaryNondegenerateSubspaces_iff.mp hU₂).1
  have hU₂_nd : (hermitianRestrict Φ U₂).SeparatingLeft :=
    (mem_unitaryNondegenerateSubspaces_iff.mp hU₂).2
  let W₁ := hermitianOrthogonal Φ U₁
  let W₂ := hermitianOrthogonal Φ U₂
  have hc₁ := isCompl_hermitianOrthogonal_of_separatingLeft hND hU₁_nd
  have hc₂ := isCompl_hermitianOrthogonal_of_separatingLeft hND hU₂_nd
  have hW₁ := separatingLeft_hermitianRestrict_orthogonal hND hU₁_nd
  have hW₂ := separatingLeft_hermitianRestrict_orthogonal hND hU₂_nd
  obtain ⟨bU₁', hbU₁'⟩ := exists_orthonormal_basis_hermitian (isSymm_hermitianRestrict hHerm U₁)
    hU₁_nd
  obtain ⟨bU₂', hbU₂'⟩ := exists_orthonormal_basis_hermitian (isSymm_hermitianRestrict hHerm U₂)
    hU₂_nd
  obtain ⟨bW₁', hbW₁'⟩ := exists_orthonormal_basis_hermitian (isSymm_hermitianRestrict hHerm W₁)
    hW₁
  obtain ⟨bW₂', hbW₂'⟩ := exists_orthonormal_basis_hermitian (isSymm_hermitianRestrict hHerm W₂)
    hW₂
  let k := Module.finrank E V - e
  have hdimW₁ : Module.finrank E W₁ = k := by
    rw [hermitianOrthogonal_finrank hND U₁, hU₁_dim]
  have hdimW₂ : Module.finrank E W₂ = k := by
    rw [hermitianOrthogonal_finrank hND U₂, hU₂_dim]
  let bU₁ : Module.Basis (Fin e) E U₁ := bU₁'.reindex (finCongr hU₁_dim)
  let bU₂ : Module.Basis (Fin e) E U₂ := bU₂'.reindex (finCongr hU₂_dim)
  let bW₁ : Module.Basis (Fin k) E W₁ := bW₁'.reindex (finCongr hdimW₁)
  let bW₂ : Module.Basis (Fin k) E W₂ := bW₂'.reindex (finCongr hdimW₂)
  let eU : U₁ ≃ₗ[E] U₂ := bU₁.equiv bU₂ (Equiv.refl (Fin e))
  let eW : W₁ ≃ₗ[E] W₂ := bW₁.equiv bW₂ (Equiv.refl (Fin k))
  let e₁ := Submodule.prodEquivOfIsCompl U₁ W₁ hc₁
  let e₂ := Submodule.prodEquivOfIsCompl U₂ W₂ hc₂
  let g : V ≃ₗ[E] V := (e₁.symm.trans (eU.prodCongr eW)).trans e₂
  have heU_form : ∀ u v : U₁, Φ (eU u).1 (eU v).1 = Φ u.1 v.1 := fun u v ↦ by
    rw [← bU₁.sum_repr u, ← bU₁.sum_repr v]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
      LinearMap.map_smulₛₗ, starRingEnd_apply, smul_eq_mul, Submodule.coe_sum,
      Submodule.coe_smul_of_tower]
    refine Finset.sum_congr rfl fun j _ ↦ congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
    have hi : eU (bU₁ i) = bU₂ i := by simp [eU]
    have hj : eU (bU₁ j) = bU₂ j := by simp [eU]
    rw [hi, hj]
    have hbi := hbU₁' ((finCongr hU₁_dim).symm i) ((finCongr hU₁_dim).symm j)
    have hbj := hbU₂' ((finCongr hU₂_dim).symm i) ((finCongr hU₂_dim).symm j)
    rw [hermitianRestrict_apply] at hbi hbj
    have heq1 : bU₁ i = bU₁' ((finCongr hU₁_dim).symm i) := by simp [bU₁]
    have heq2 : bU₁ j = bU₁' ((finCongr hU₁_dim).symm j) := by simp [bU₁]
    have heq3 : bU₂ i = bU₂' ((finCongr hU₂_dim).symm i) := by simp [bU₂]
    have heq4 : bU₂ j = bU₂' ((finCongr hU₂_dim).symm j) := by simp [bU₂]
    rw [heq1, heq2, heq3, heq4, hbi, hbj]
    simp
  have heW_form : ∀ u v : W₁, Φ (eW u).1 (eW v).1 = Φ u.1 v.1 := fun u v ↦ by
    rw [← bW₁.sum_repr u, ← bW₁.sum_repr v]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
      LinearMap.map_smulₛₗ, starRingEnd_apply, smul_eq_mul, Submodule.coe_sum,
      Submodule.coe_smul_of_tower]
    refine Finset.sum_congr rfl fun j _ ↦ congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
    have hi : eW (bW₁ i) = bW₂ i := by simp [eW]
    have hj : eW (bW₁ j) = bW₂ j := by simp [eW]
    rw [hi, hj]
    have hbi := hbW₁' ((finCongr hdimW₁).symm i) ((finCongr hdimW₁).symm j)
    have hbj := hbW₂' ((finCongr hdimW₂).symm i) ((finCongr hdimW₂).symm j)
    rw [hermitianRestrict_apply] at hbi hbj
    have heq1 : bW₁ i = bW₁' ((finCongr hdimW₁).symm i) := by simp [bW₁]
    have heq2 : bW₁ j = bW₁' ((finCongr hdimW₁).symm j) := by simp [bW₁]
    have heq3 : bW₂ i = bW₂' ((finCongr hdimW₂).symm i) := by simp [bW₂]
    have heq4 : bW₂ j = bW₂' ((finCongr hdimW₂).symm j) := by simp [bW₂]
    rw [heq1, heq2, heq3, heq4, hbi, hbj]
    simp
  have hg_mem : g ∈ hermitianUnitarySubgroup Φ := fun x y ↦ by
    rcases hx_eq : e₁.symm x with ⟨ux, wx⟩
    rcases hy_eq : e₁.symm y with ⟨uy, wy⟩
    have hx : x = ux.1 + wx.1 :=
      ((congrArg e₁ hx_eq).symm.trans (e₁.apply_symm_apply x)).symm
    have hy : y = uy.1 + wy.1 :=
      ((congrArg e₁ hy_eq).symm.trans (e₁.apply_symm_apply y)).symm
    have hgx : g x = (eU ux).1 + (eW wx).1 := by
      change e₂ (eU (e₁.symm x).1, eW (e₁.symm x).2) = _
      rw [hx_eq]; rfl
    have hgy : g y = (eU uy).1 + (eW wy).1 := by
      change e₂ (eU (e₁.symm y).1, eW (e₁.symm y).2) = _
      rw [hy_eq]; rfl
    have hcross1 : Φ ux.1 wy.1 = 0 :=
      (eq_zero_comm_of_isSymm hHerm).mpr (mem_hermitianOrthogonal_iff.mp wy.2 ux.1 ux.2)
    have hcross2 : Φ wx.1 uy.1 = 0 := mem_hermitianOrthogonal_iff.mp wx.2 uy.1 uy.2
    have hcross3 : Φ (eU ux).1 (eW wy).1 = 0 :=
      (eq_zero_comm_of_isSymm hHerm).mpr
        (mem_hermitianOrthogonal_iff.mp (eW wy).2 (eU ux).1 (eU ux).2)
    have hcross4 : Φ (eW wx).1 (eU uy).1 = 0 :=
      mem_hermitianOrthogonal_iff.mp (eW wx).2 (eU uy).1 (eU uy).2
    rw [hgx, hgy, hx, hy]
    simp only [map_add, LinearMap.add_apply, hcross1, hcross2, hcross3, hcross4, add_zero, zero_add]
    rw [heU_form, heW_form]
  refine ⟨g, hg_mem, Submodule.eq_of_le_of_finrank_eq ?_ ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    have hsymm : e₁.symm u = (⟨u, hu⟩, 0) :=
      Submodule.prodEquivOfIsCompl_symm_apply_left U₁ W₁ hc₁ ⟨u, hu⟩
    have hgu : g u = (eU ⟨u, hu⟩).1 := by
      change e₂ (eU (e₁.symm u).1, eW (e₁.symm u).2) = _
      rw [hsymm]; simp [e₂]
    change g u ∈ U₂
    rw [hgu]; exact (eU ⟨u, hu⟩).2
  · rw [LinearEquiv.finrank_map_eq, hU₁_dim, hU₂_dim]

/-- **Witt transitivity for `SU`**: whenever `e < finrank E V`, any two nondegenerate
`e`-subspaces lie in the same `specialHermitianUnitarySubgroup Φ`-orbit. -/
theorem exists_specialHermitianUnitary_map_eq [Finite E]
    [FiniteField.IsQuadraticInvolution (starRingEnd E)] [FiniteDimensional E V]
    {Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E} (hHerm : Φ.flip.IsSymm) (hND : Φ.SeparatingLeft)
    {e : ℕ} (he : e < Module.finrank E V) {U₁ U₂ : Submodule E V}
    (hU₁ : U₁ ∈ unitaryNondegenerateSubspaces Φ e)
    (hU₂ : U₂ ∈ unitaryNondegenerateSubspaces Φ e) :
    ∃ g ∈ specialHermitianUnitarySubgroup Φ, U₁.map (g : V →ₗ[E] V) = U₂ := by
  have hU₂_dim : Module.finrank E U₂ = e := (mem_unitaryNondegenerateSubspaces_iff.mp hU₂).1
  have hU₂_nd : (hermitianRestrict Φ U₂).SeparatingLeft :=
    (mem_unitaryNondegenerateSubspaces_iff.mp hU₂).2
  obtain ⟨g, hg_mem, hg_map⟩ := exists_hermitianUnitary_map_eq hHerm hND hU₁ hU₂
  let W₂ := hermitianOrthogonal Φ U₂
  have hW₂_pos : 0 < Module.finrank E W₂ := by
    rw [hermitianOrthogonal_finrank hND U₂, hU₂_dim]; omega
  obtain ⟨bW₂, hbW₂⟩ := exists_orthonormal_basis_hermitian (isSymm_hermitianRestrict hHerm W₂)
    (separatingLeft_hermitianRestrict_orthogonal hND hU₂_nd)
  let w₀ : V := (bW₂ ⟨0, hW₂_pos⟩).1
  have hw₀_orth : w₀ ∈ W₂ := (bW₂ ⟨0, hW₂_pos⟩).2
  have hw₀ : Φ w₀ w₀ = 1 := by
    have h1 := hbW₂ ⟨0, hW₂_pos⟩ ⟨0, hW₂_pos⟩
    simpa [w₀] using h1
  have hdet_u := det_mem_unitary_of_mem_hermitianUnitarySubgroup hHerm hND hg_mem
  let u : unitary E := (⟨(LinearEquiv.det g : E), hdet_u⟩ : unitary E)⁻¹
  let s := hermitianScale Φ hHerm hw₀ u
  have hs_fix : ∀ x ∈ U₂, s.1 x = x := fun x hx ↦ by
    apply hermitianScale_of_mem_orthogonal Φ hHerm hw₀ u
    rw [mem_hermitianOrthogonal_iff]; intro y hy
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [LinearMap.map_smulₛₗ, starRingEnd_apply, smul_eq_mul,
      (eq_zero_comm_of_isSymm hHerm).mpr (mem_hermitianOrthogonal_iff.mp hw₀_orth x hx), mul_zero]
  have hs_map : U₂.map (s.1 : V →ₗ[E] V) = U₂ := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ (LinearEquiv.finrank_map_eq s.1 U₂)
    rintro _ ⟨x, hx, rfl⟩
    change s.1 x ∈ U₂
    rwa [hs_fix x hx]
  refine ⟨s.1 * g, ⟨mul_mem s.2 hg_mem, ?_⟩, ?_⟩
  · apply Units.ext
    rw [map_mul, Units.val_mul, LinearEquiv.coe_det, ← LinearEquiv.coe_det s.1,
      det_hermitianScale]
    have hu_mul : (u : E) * (LinearEquiv.det g : E) = 1 :=
      congrArg Subtype.val (inv_mul_cancel (⟨(LinearEquiv.det g : E), hdet_u⟩ : unitary E))
    rw [hu_mul, Units.val_one]
  · change U₁.map ((s.1 : V →ₗ[E] V) ∘ₗ (g : V →ₗ[E] V)) = U₂
    rw [Submodule.map_comp, hg_map, hs_map]

/-- **Transitivity for intermediate subgroups**: any `SU(V, Φ) ≤ G` acts transitively on
`unitaryNondegenerateSubspaces Φ e`. -/
theorem exists_mem_map_eq_of_specialHermitianUnitarySubgroup_le [Finite E]
    [FiniteField.IsQuadraticInvolution (starRingEnd E)] [FiniteDimensional E V]
    {Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E} (hHerm : Φ.flip.IsSymm) (hND : Φ.SeparatingLeft)
    {G : Subgroup (V ≃ₗ[E] V)} (hSG : specialHermitianUnitarySubgroup Φ ≤ G)
    {e : ℕ} {U₁ U₂ : Submodule E V} (hU₁ : U₁ ∈ unitaryNondegenerateSubspaces Φ e)
    (hU₂ : U₂ ∈ unitaryNondegenerateSubspaces Φ e) :
    ∃ g ∈ G, U₁.map (g : V →ₗ[E] V) = U₂ := by
  have hU₁_dim : Module.finrank E U₁ = e := (mem_unitaryNondegenerateSubspaces_iff.mp hU₁).1
  have hU₂_dim : Module.finrank E U₂ = e := (mem_unitaryNondegenerateSubspaces_iff.mp hU₂).1
  by_cases he : e < Module.finrank E V
  · obtain ⟨g, hgS, hgmap⟩ := exists_specialHermitianUnitary_map_eq hHerm hND he hU₁ hU₂
    exact ⟨g, hSG hgS, hgmap⟩
  · have hle1 : Module.finrank E U₁ = Module.finrank E V := by
      have := Submodule.finrank_le U₁; omega
    have hle2 : Module.finrank E U₂ = Module.finrank E V := by
      have := Submodule.finrank_le U₂; omega
    refine ⟨1, G.one_mem, ?_⟩
    rw [Submodule.eq_top_of_finrank_eq hle1, Submodule.eq_top_of_finrank_eq hle2]
    simp

/-- The setwise stabilizer of a submodule `U` in `hermitianUnitarySubgroup Φ`. -/
def unitarySubspaceStabilizer (Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E) (U : Submodule E V) :
    Subgroup (hermitianUnitarySubgroup Φ) where
  carrier := {g | U.map (g.1 : V →ₗ[E] V) = U}
  one_mem' := Submodule.map_id U
  mul_mem' {g h} hg hh := by
    change U.map ((g.1 : V →ₗ[E] V) ∘ₗ (h.1 : V →ₗ[E] V)) = U
    rw [Submodule.map_comp, hh, hg]
  inv_mem' {g} hg := by
    have hmap := congrArg (Submodule.map (g.1.symm : V →ₗ[E] V)) hg
    change (U.map (g.1 : V →ₗ[E] V)).map (g.1.symm : V →ₗ[E] V) = _ at hmap
    rw [← Submodule.map_comp] at hmap
    have hid : (g.1.symm : V →ₗ[E] V) ∘ₗ (g.1 : V →ₗ[E] V) = LinearMap.id := by
      ext v; simp
    rw [hid, Submodule.map_id] at hmap
    exact hmap.symm

/-- Definitional characterization of `SingerCycle.unitarySubspaceStabilizer`. -/
theorem unitarySubspaceStabilizer_def (Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E) (U : Submodule E V) :
    (unitarySubspaceStabilizer Φ U : Set (hermitianUnitarySubgroup Φ)) =
      {g | U.map (g.1 : V →ₗ[E] V) = U} := by rfl

@[simp, grind =]
theorem mem_unitarySubspaceStabilizer_iff {Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E}
    {U : Submodule E V} {g : hermitianUnitarySubgroup Φ} :
    g ∈ unitarySubspaceStabilizer Φ U ↔ U.map (g.1 : V →ₗ[E] V) = U := Iff.rfl

/-- Any element of `hermitianUnitarySubgroup Φ` stabilizing `U` also stabilizes `U⊥`. -/
theorem hermitianOrthogonal_map_eq_of_mem_unitarySubspaceStabilizer
    {Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E} {U : Submodule E V}
    {g : hermitianUnitarySubgroup Φ} (hg : g ∈ unitarySubspaceStabilizer Φ U) :
    (hermitianOrthogonal Φ U).map (g.1 : V →ₗ[E] V) = hermitianOrthogonal Φ U := by
  have hle : ∀ {k : hermitianUnitarySubgroup Φ}, k ∈ unitarySubspaceStabilizer Φ U →
      (hermitianOrthogonal Φ U).map (k.1 : V →ₗ[E] V) ≤ hermitianOrthogonal Φ U := by
    intro k hk
    rintro _ ⟨w, hw, rfl⟩
    rw [mem_hermitianOrthogonal_iff]; intro u hu
    have hu' : u ∈ U.map (k.1 : V →ₗ[E] V) := (mem_unitarySubspaceStabilizer_iff.mp hk).symm ▸ hu
    obtain ⟨u₀, hu₀, hu₀_eq⟩ := Submodule.mem_map.mp hu'
    change k.1 u₀ = u at hu₀_eq
    change Φ (k.1 w) u = 0
    rw [← hu₀_eq, k.2 w u₀]
    exact mem_hermitianOrthogonal_iff.mp hw u₀ hu₀
  refine le_antisymm (hle hg) fun w hw ↦ ?_
  have hinv := hle (inv_mem hg)
  have hmem : g.1.symm w ∈ hermitianOrthogonal Φ U := hinv (Submodule.mem_map_of_mem hw)
  exact Submodule.mem_map.mpr ⟨g.1.symm w, hmem, by simp⟩

/-- Isomorphism between the setwise stabilizer of a nondegenerate subspace `U` in `GU(V, Φ)`
and `GU(U, Φ|_U) × GU(U⊥, Φ|_{U⊥})`. -/
noncomputable def unitarySubspaceStabilizerEquivProd [FiniteDimensional E V]
    {Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E} (hHerm : Φ.flip.IsSymm) (hND : Φ.SeparatingLeft)
    {U : Submodule E V} (hU : (hermitianRestrict Φ U).SeparatingLeft) :
    unitarySubspaceStabilizer Φ U ≃*
      hermitianUnitarySubgroup (hermitianRestrict Φ U) ×
        hermitianUnitarySubgroup (hermitianRestrict Φ (hermitianOrthogonal Φ U)) where
  toFun g :=
    let hUmap := mem_unitarySubspaceStabilizer_iff.mp g.2
    let hWmap := hermitianOrthogonal_map_eq_of_mem_unitarySubspaceStabilizer g.2
    let eU : U ≃ₗ[E] U :=
      g.1.1.submoduleMap U |>.trans (LinearEquiv.ofEq _ _ hUmap)
    let eW : hermitianOrthogonal Φ U ≃ₗ[E] hermitianOrthogonal Φ U :=
      g.1.1.submoduleMap (hermitianOrthogonal Φ U) |>.trans (LinearEquiv.ofEq _ _ hWmap)
    (⟨eU, fun u v ↦ g.1.2 u.1 v.1⟩, ⟨eW, fun u v ↦ g.1.2 u.1 v.1⟩)
  invFun p :=
    let hc := isCompl_hermitianOrthogonal_of_separatingLeft hND hU
    let e := Submodule.prodEquivOfIsCompl U (hermitianOrthogonal Φ U) hc
    let g : V ≃ₗ[E] V := (e.symm.trans (p.1.1.prodCongr p.2.1)).trans e
    have hg_unit : g ∈ hermitianUnitarySubgroup Φ := fun x y ↦ by
      rcases hx_eq : e.symm x with ⟨ux, wx⟩
      rcases hy_eq : e.symm y with ⟨uy, wy⟩
      have hx : x = ux.1 + wx.1 :=
        ((congrArg e hx_eq).symm.trans (e.apply_symm_apply x)).symm
      have hy : y = uy.1 + wy.1 :=
        ((congrArg e hy_eq).symm.trans (e.apply_symm_apply y)).symm
      have hgx : g x = (p.1.1 ux).1 + (p.2.1 wx).1 := by
        change e (p.1.1 (e.symm x).1, p.2.1 (e.symm x).2) = _
        rw [hx_eq]; rfl
      have hgy : g y = (p.1.1 uy).1 + (p.2.1 wy).1 := by
        change e (p.1.1 (e.symm y).1, p.2.1 (e.symm y).2) = _
        rw [hy_eq]; rfl
      have hcross1 : Φ ux.1 wy.1 = 0 :=
        (eq_zero_comm_of_isSymm hHerm).mpr (mem_hermitianOrthogonal_iff.mp wy.2 ux.1 ux.2)
      have hcross2 : Φ wx.1 uy.1 = 0 := mem_hermitianOrthogonal_iff.mp wx.2 uy.1 uy.2
      have hcross3 : Φ (p.1.1 ux).1 (p.2.1 wy).1 = 0 :=
        (eq_zero_comm_of_isSymm hHerm).mpr
          (mem_hermitianOrthogonal_iff.mp (p.2.1 wy).2 (p.1.1 ux).1 (p.1.1 ux).2)
      have hcross4 : Φ (p.2.1 wx).1 (p.1.1 uy).1 = 0 :=
        mem_hermitianOrthogonal_iff.mp (p.2.1 wx).2 (p.1.1 uy).1 (p.1.1 uy).2
      rw [hgx, hgy, hx, hy]
      simp only [map_add, LinearMap.add_apply, hcross1, hcross2, hcross3, hcross4,
        add_zero, zero_add]
      exact congrArg₂ (· + ·) (p.1.2 ux uy) (p.2.2 wx wy)
    have hg_stab : (⟨g, hg_unit⟩ : hermitianUnitarySubgroup Φ) ∈
        unitarySubspaceStabilizer Φ U := by
      rw [mem_unitarySubspaceStabilizer_iff]
      refine Submodule.eq_of_le_of_finrank_eq ?_ (LinearEquiv.finrank_map_eq g U)
      rintro _ ⟨u, hu, rfl⟩
      have hsymm : e.symm u = (⟨u, hu⟩, 0) :=
        Submodule.prodEquivOfIsCompl_symm_apply_left U (hermitianOrthogonal Φ U) hc ⟨u, hu⟩
      have hgu : g u = (p.1.1 ⟨u, hu⟩).1 := by
        change e (p.1.1 (e.symm u).1, p.2.1 (e.symm u).2) = _
        rw [hsymm]; simp [e]
      change g u ∈ U
      rw [hgu]; exact (p.1.1 ⟨u, hu⟩).2
    ⟨⟨g, hg_unit⟩, hg_stab⟩
  left_inv g := by
    ext v
    let hc := isCompl_hermitianOrthogonal_of_separatingLeft hND hU
    let e := Submodule.prodEquivOfIsCompl U (hermitianOrthogonal Φ U) hc
    have hv : (e.symm v).1.1 + (e.symm v).2.1 = v := e.apply_symm_apply v
    change g.1.1 (e.symm v).1.1 + g.1.1 (e.symm v).2.1 = g.1.1 v
    rw [← map_add, hv]
  right_inv p := by
    ext v
    · have hsymm : (U.prodEquivOfIsCompl (hermitianOrthogonal Φ U)
          (isCompl_hermitianOrthogonal_of_separatingLeft hND hU)).symm v.1 = (v, 0) :=
        Submodule.prodEquivOfIsCompl_symm_apply_left U (hermitianOrthogonal Φ U) _ v
      simp [hsymm]
    · have hsymm : (U.prodEquivOfIsCompl (hermitianOrthogonal Φ U)
          (isCompl_hermitianOrthogonal_of_separatingLeft hND hU)).symm v.1 = (0, v) :=
        Submodule.prodEquivOfIsCompl_symm_apply_right U (hermitianOrthogonal Φ U) _ v
      simp [hsymm]
  map_mul' g h := by
    ext v <;> rfl

@[simp, grind =]
theorem unitarySubspaceStabilizerEquivProd_fst_apply [FiniteDimensional E V]
    {Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E} (hHerm : Φ.flip.IsSymm) (hND : Φ.SeparatingLeft)
    {U : Submodule E V} (hU : (hermitianRestrict Φ U).SeparatingLeft)
    (g : unitarySubspaceStabilizer Φ U) (u : U) :
    ((unitarySubspaceStabilizerEquivProd hHerm hND hU g).1.1 u : V) = g.1.1 u.1 := by rfl

@[simp, grind =]
theorem unitarySubspaceStabilizerEquivProd_snd_apply [FiniteDimensional E V]
    {Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E} (hHerm : Φ.flip.IsSymm) (hND : Φ.SeparatingLeft)
    {U : Submodule E V} (hU : (hermitianRestrict Φ U).SeparatingLeft)
    (g : unitarySubspaceStabilizer Φ U) (w : hermitianOrthogonal Φ U) :
    ((unitarySubspaceStabilizerEquivProd hHerm hND hU g).2.1 w : V) = g.1.1 w.1 := by rfl

/-- Determinant of the preimage under `unitarySubspaceStabilizerEquivProd` is the product of the
component determinants. -/
theorem det_unitarySubspaceStabilizerEquivProd_symm [FiniteDimensional E V]
    {Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E} (hHerm : Φ.flip.IsSymm) (hND : Φ.SeparatingLeft)
    {U : Submodule E V} (hU : (hermitianRestrict Φ U).SeparatingLeft)
    (p : hermitianUnitarySubgroup (hermitianRestrict Φ U) ×
      hermitianUnitarySubgroup (hermitianRestrict Φ (hermitianOrthogonal Φ U))) :
    (LinearEquiv.det ((unitarySubspaceStabilizerEquivProd hHerm hND hU).symm p).1.1 : E) =
      (LinearEquiv.det p.1.1 : E) * (LinearEquiv.det p.2.1 : E) := by
  let hc := isCompl_hermitianOrthogonal_of_separatingLeft hND hU
  let e := Submodule.prodEquivOfIsCompl U (hermitianOrthogonal Φ U) hc
  have hconj : ((unitarySubspaceStabilizerEquivProd hHerm hND hU).symm p).1.1 =
      (e.symm.trans (p.1.1.prodCongr p.2.1)).trans e := rfl
  rw [hconj, LinearEquiv.det_conj, LinearEquiv.coe_det]
  have hprod : ((p.1.1.prodCongr p.2.1 :
      U × hermitianOrthogonal Φ U →ₗ[E] U × hermitianOrthogonal Φ U)) =
      (p.1.1 : U →ₗ[E] U).prodMap (p.2.1 : hermitianOrthogonal Φ U →ₗ[E] _) := rfl
  rw [hprod, LinearMap.det_prodMap, ← LinearEquiv.coe_det, ← LinearEquiv.coe_det]

/-- Any unitary automorphism `h ∈ GU(U)` lifts to `SU(V, Φ) ∩ stabilizer(U)` whenever
`dim U < dim V`. -/
theorem exists_specialHermitianUnitary_restrict_eq [Finite E]
    [FiniteField.IsQuadraticInvolution (starRingEnd E)] [FiniteDimensional E V]
    {Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E} (hHerm : Φ.flip.IsSymm) (hND : Φ.SeparatingLeft)
    {e : ℕ} (he : e < Module.finrank E V) {U : Submodule E V}
    (hU : U ∈ unitaryNondegenerateSubspaces Φ e)
    (h : hermitianUnitarySubgroup (hermitianRestrict Φ U)) :
    ∃ g : unitarySubspaceStabilizer Φ U,
      g.1.1 ∈ specialHermitianUnitarySubgroup Φ ∧
        (unitarySubspaceStabilizerEquivProd hHerm hND
          (mem_unitaryNondegenerateSubspaces_iff.mp hU).2 g).1 = h := by
  have hU_dim : Module.finrank E U = e := (mem_unitaryNondegenerateSubspaces_iff.mp hU).1
  have hU_nd : (hermitianRestrict Φ U).SeparatingLeft :=
    (mem_unitaryNondegenerateSubspaces_iff.mp hU).2
  let W := hermitianOrthogonal Φ U
  have hW_pos : 0 < Module.finrank E W := by
    rw [hermitianOrthogonal_finrank hND U, hU_dim]; omega
  have hW_nd := separatingLeft_hermitianRestrict_orthogonal hND hU_nd
  have hW_herm := isSymm_hermitianRestrict hHerm W
  obtain ⟨bW, hbW⟩ := exists_orthonormal_basis_hermitian hW_herm hW_nd
  let w₀ : W := bW ⟨0, hW_pos⟩
  have hw₀ : hermitianRestrict Φ W w₀ w₀ = 1 := by
    have h1 := hbW ⟨0, hW_pos⟩ ⟨0, hW_pos⟩
    simpa [w₀] using h1
  have hdet_h := det_mem_unitary_of_mem_hermitianUnitarySubgroup
    (isSymm_hermitianRestrict hHerm U) hU_nd h.2
  let u₀ : unitary E := (⟨(LinearEquiv.det h.1 : E), hdet_h⟩ : unitary E)⁻¹
  let s₀ := hermitianScale (hermitianRestrict Φ W) hW_herm hw₀ u₀
  let g := (unitarySubspaceStabilizerEquivProd hHerm hND hU_nd).symm (h, s₀)
  refine ⟨g, ⟨g.1.2, Units.ext ?_⟩, ?_⟩
  · change (LinearEquiv.det g.1.1 : E) = (1 : Eˣ)
    rw [det_unitarySubspaceStabilizerEquivProd_symm hHerm hND hU_nd (h, s₀), det_hermitianScale]
    have hu₀ : (LinearEquiv.det h.1 : E) * (u₀ : E) = 1 :=
      congrArg Subtype.val (mul_inv_cancel (⟨(LinearEquiv.det h.1 : E), hdet_h⟩ : unitary E))
    rw [hu₀, Units.val_one]
  · simp [g]

/-- **Kleidman--Liebeck Lemma 4.1.1(iv,v)**: for any `SU(V, Φ) ≤ G` and any nondegenerate
subspace `U` with `dim U < dim V`, restriction from `(G ∩ stabilizer(U))` onto `GU(U)` is
surjective. -/
theorem unitary_stabilizer_restrict_surjective [Finite E]
    [FiniteField.IsQuadraticInvolution (starRingEnd E)] [FiniteDimensional E V]
    {Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E} (hHerm : Φ.flip.IsSymm) (hND : Φ.SeparatingLeft)
    {G : Subgroup (V ≃ₗ[E] V)} (hSG : specialHermitianUnitarySubgroup Φ ≤ G)
    {e : ℕ} (he : e < Module.finrank E V) {U : Submodule E V}
    (hU : U ∈ unitaryNondegenerateSubspaces Φ e) :
    Function.Surjective (fun g : (G.subgroupOf (hermitianUnitarySubgroup Φ) ⊓
        unitarySubspaceStabilizer Φ U : Subgroup (hermitianUnitarySubgroup Φ)) ↦
      (unitarySubspaceStabilizerEquivProd hHerm hND
        (mem_unitaryNondegenerateSubspaces_iff.mp hU).2 ⟨g.1, g.2.2⟩).1) := fun h ↦ by
  obtain ⟨g, hgS, hg_eq⟩ := exists_specialHermitianUnitary_restrict_eq hHerm hND he hU h
  exact ⟨⟨g.1, hSG hgS, g.2⟩, hg_eq⟩

end WittTransitivity

/-! ### 3. Sphere Counts, `GU(V)` Order, and Nondegenerate Subspace Counts -/

section Counting

variable {E V : Type*} [Field E] [Finite E] [StarRing E]
  [hinv : FiniteField.IsQuadraticInvolution (starRingEnd E)]
  [AddCommGroup V] [Module E V] [FiniteDimensional E V]

omit [Finite E] hinv [FiniteDimensional E V] in
private theorem hermitian_fiber_natCard_eq {n : ℕ} {Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E}
    (b : Module.Basis (Fin n) E V) (hb : ∀ i j, Φ (b i) (b j) = if i = j then 1 else 0) (a : E) :
    Nat.card {v : V // Φ v v = a} =
      Matrix.hermitianFiberCount (starRingEnd E) (1 : Matrix (Fin n) (Fin n) E) a := by
  rw [Matrix.hermitianFiberCount_def]
  refine Nat.card_congr ?_
  have heval (v : V) : Φ v v =
      Matrix.hermitianFormEval (starRingEnd E) (1 : Matrix (Fin n) (Fin n) E) (b.equivFun v) := by
    rw [show (1 : Matrix (Fin n) (Fin n) E) = Matrix.diagonal (fun _ ↦ (1 : E)) from
      Matrix.diagonal_one.symm, Matrix.hermitianFormEval_diagonal]
    conv_lhs => rw [← b.sum_repr v]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
      LinearMap.map_smulₛₗ, starRingEnd_apply, smul_eq_mul, hb]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i (fun _ _ h ↦ by simp [h]) (by simp)]
    simp [Module.Basis.equivFun_apply, mul_comm]
  exact
    { toFun := fun ⟨v, hv⟩ ↦ ⟨b.equivFun v, by rw [← heval v]; exact hv⟩
      invFun := fun ⟨w, hw⟩ ↦
        ⟨b.equivFun.symm w, by rw [heval, b.equivFun.apply_symm_apply]; exact hw⟩
      left_inv := fun ⟨v, _⟩ ↦ Subtype.ext (b.equivFun.symm_apply_apply v)
      right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (b.equivFun.apply_symm_apply w) }

/-- Unit-sphere vector count in a nondegenerate Hermitian space of dimension `d ≥ 1`:
`#{v ∈ V | Φ v v = 1} = q ^ (d - 1) * (q ^ d - (-1) ^ d)`. -/
theorem natCard_unit_sphere_hermitian {Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E}
    (hHerm : Φ.flip.IsSymm) (hND : Φ.SeparatingLeft) (hd : 1 ≤ Module.finrank E V) :
    (Nat.card {v : V // Φ v v = 1} : ℤ) =
      (Matrix.fixedFieldCard (starRingEnd E) : ℤ) ^ (Module.finrank E V - 1) *
        ((Matrix.fixedFieldCard (starRingEnd E) : ℤ) ^ Module.finrank E V -
          (-1 : ℤ) ^ Module.finrank E V) := by
  obtain ⟨b, hb⟩ := exists_orthonormal_basis_hermitian hHerm hND
  rw [hermitian_fiber_natCard_eq b hb 1]
  have hfc := Matrix.hermitianFiberCount_of_ne_zero_int hd hinv
    (Matrix.isSigmaHermitian_one (starRingEnd E)) (a := (1 : (starRingEnd E).eqLocusField
      (RingHom.id E))) one_ne_zero
  have hrk : (1 : Matrix (Fin (Module.finrank E V)) (Fin (Module.finrank E V)) E).rank =
      Module.finrank E V := by
    rw [Matrix.rank_one, Fintype.card_fin]
  simpa [hrk, Nat.sub_sub, Nat.two_mul] using hfc

/-- Isotropic vector count in a nondegenerate Hermitian space of dimension `d ≥ 1`:
`#{v ∈ V | Φ v v = 0} = q ^ (d - 1) * (q ^ d + (-1) ^ d * (q - 1))`. -/
theorem natCard_isotropic_vectors_hermitian {Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E}
    (hHerm : Φ.flip.IsSymm) (hND : Φ.SeparatingLeft) (hd : 1 ≤ Module.finrank E V) :
    (Nat.card {v : V // Φ v v = 0} : ℤ) =
      (Matrix.fixedFieldCard (starRingEnd E) : ℤ) ^ (Module.finrank E V - 1) *
        ((Matrix.fixedFieldCard (starRingEnd E) : ℤ) ^ Module.finrank E V +
          (-1 : ℤ) ^ Module.finrank E V * ((Matrix.fixedFieldCard (starRingEnd E) : ℤ) - 1)) := by
  obtain ⟨b, hb⟩ := exists_orthonormal_basis_hermitian hHerm hND
  rw [hermitian_fiber_natCard_eq b hb 0]
  have hfc := Matrix.hermitianFiberCount_zero_int hd hinv
    (Matrix.isSigmaHermitian_one (starRingEnd E))
  have hrk : (1 : Matrix (Fin (Module.finrank E V)) (Fin (Module.finrank E V)) E).rank =
      Module.finrank E V := by
    rw [Matrix.rank_one, Fintype.card_fin]
  simpa [hrk, Nat.sub_sub, Nat.two_mul] using hfc

private lemma hermitianUnitary_transitive_unit_sphere
    {Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E} (hHerm : Φ.flip.IsSymm) (hND : Φ.SeparatingLeft)
    {v₁ v₂ : V} (hv₁ : Φ v₁ v₁ = 1) (hv₂ : Φ v₂ v₂ = 1) :
    ∃ g ∈ hermitianUnitarySubgroup Φ, g v₁ = v₂ := by
  have hsub (v : V) (hv : Φ v v = 1) : E ∙ v ∈ unitaryNondegenerateSubspaces Φ 1 := by
    have hv0 : v ≠ 0 := fun h0 ↦ by simp [h0] at hv
    refine ⟨finrank_span_singleton hv0, fun u hu ↦ Subtype.ext ?_⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp u.2
    have h0 := hu ⟨v, Submodule.subset_span rfl⟩
    rw [hermitianRestrict_apply, ← hc, map_smul, LinearMap.smul_apply, smul_eq_mul, hv, mul_one]
      at h0
    simp [← hc, h0]
  obtain ⟨g, hg, hmap⟩ := exists_hermitianUnitary_map_eq hHerm hND (hsub v₁ hv₁) (hsub v₂ hv₂)
  have hmem : g v₁ ∈ E ∙ v₂ := hmap ▸ Submodule.mem_map_of_mem (Submodule.subset_span rfl)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  have hcu : c ∈ unitary E := by
    have h1 : Φ (g v₁) (g v₁) = 1 := (hg v₁ v₁).trans hv₁
    rw [← hc] at h1
    simp only [map_smul, LinearMap.smul_apply, LinearMap.map_smulₛₗ, starRingEnd_apply,
      smul_eq_mul, hv₂, mul_one] at h1
    exact ⟨h1, by rwa [mul_comm]⟩
  let u : unitary E := ⟨c, hcu⟩
  let s := (hermitianScalarHom Φ) u⁻¹
  refine ⟨s.1 * g, mul_mem s.2 hg, ?_⟩
  change s.1 (g v₁) = v₂
  rw [← hc, hermitianScalarHom_apply, smul_smul]
  have hinv_mul : ((u⁻¹ : unitary E) : E) * c = 1 :=
    congrArg Subtype.val (inv_mul_cancel u)
  rw [hinv_mul, one_smul]

private def unitaryVectorStabilizer (Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E) (v₀ : V) :
    Subgroup (hermitianUnitarySubgroup Φ) where
  carrier := {g | g.1 v₀ = v₀}
  one_mem' := rfl
  mul_mem' {a b} ha hb := by
    change a.1 (b.1 v₀) = v₀
    rw [hb, ha]
  inv_mem' {a} ha := by
    have h := congrArg a.1.symm ha
    simpa using h.symm

private noncomputable def unitaryStabilizerUnitVectorEquiv
    {Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E} (hHerm : Φ.flip.IsSymm) (hND : Φ.SeparatingLeft)
    {v₀ : V} (hv₀ : Φ v₀ v₀ = 1) :
    unitaryVectorStabilizer Φ v₀ ≃*
      hermitianUnitarySubgroup (hermitianRestrict Φ (hermitianOrthogonal Φ (E ∙ v₀))) :=
  let L := E ∙ v₀
  let W := hermitianOrthogonal Φ L
  have hL : (hermitianRestrict Φ L).SeparatingLeft := fun u hu ↦ Subtype.ext <| by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp u.2
    have h0 := hu ⟨v₀, Submodule.subset_span rfl⟩
    rw [hermitianRestrict_apply, ← hc, map_smul, LinearMap.smul_apply, smul_eq_mul, hv₀, mul_one]
      at h0
    simp [← hc, h0]
  let equivProd := unitarySubspaceStabilizerEquivProd hHerm hND hL
  { toFun := fun g ↦
      have hg_fix : g.1.1 v₀ = v₀ := g.2
      have hstab : g.1 ∈ unitarySubspaceStabilizer Φ L := by
        rw [mem_unitarySubspaceStabilizer_iff]
        refine Submodule.eq_of_le_of_finrank_eq ?_ (LinearEquiv.finrank_map_eq g.1.1 L)
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
        change g.1.1 (c • v₀) ∈ L
        rw [map_smul, hg_fix]
        exact Submodule.smul_mem L c (Submodule.subset_span rfl)
      (equivProd ⟨g.1, hstab⟩).2
    invFun := fun h ↦
      let g := equivProd.symm (1, h)
      ⟨g.1, by
        have hv : v₀ ∈ L := Submodule.subset_span rfl
        have h1 : (equivProd g).1.1 ⟨v₀, hv⟩ = ⟨v₀, hv⟩ := by simp [g]
        exact congrArg Subtype.val h1⟩
    left_inv := fun g ↦ Subtype.ext <| Subtype.ext <| by
      have hg_fix : g.1.1 v₀ = v₀ := g.2
      have hstab : g.1 ∈ unitarySubspaceStabilizer Φ L := by
        rw [mem_unitarySubspaceStabilizer_iff]
        refine Submodule.eq_of_le_of_finrank_eq ?_ (LinearEquiv.finrank_map_eq g.1.1 L)
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨c', rfl⟩ := Submodule.mem_span_singleton.mp hx
        change g.1.1 (c' • v₀) ∈ L
        rw [map_smul, hg_fix]
        exact Submodule.smul_mem L c' (Submodule.subset_span rfl)
      have h_fst : (equivProd ⟨g.1, hstab⟩).1 = 1 := by
        ext ⟨x, hx⟩; obtain ⟨c', rfl⟩ := Submodule.mem_span_singleton.mp hx
        simp [equivProd, map_smul, hg_fix]
      have hg_eq := congrArg Subtype.val (equivProd.left_inv ⟨g.1, hstab⟩)
      change (equivProd.symm ((equivProd ⟨g.1, hstab⟩).1, (equivProd ⟨g.1, hstab⟩).2)).1 =
        g.1 at hg_eq
      rw [h_fst] at hg_eq
      exact congrArg Subtype.val hg_eq
    right_inv := fun h ↦ by
      have h_inv := equivProd.apply_symm_apply (1, h)
      exact congrArg Prod.snd h_inv
    map_mul' := fun g₁ g₂ ↦ by ext w; rfl }

/-- Exact integer formula for the order of `GU(V, Φ)`:
`|GU(V, Φ)| = ∏ i < d, q ^ i * (q ^ (i + 1) - (-1) ^ (i + 1))`. -/
theorem natCard_hermitianUnitarySubgroup_int {Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E}
    (hHerm : Φ.flip.IsSymm) (hND : Φ.SeparatingLeft) :
    (Nat.card (hermitianUnitarySubgroup Φ) : ℤ) =
      ∏ i ∈ Finset.range (Module.finrank E V),
        (Matrix.fixedFieldCard (starRingEnd E) : ℤ) ^ i *
          ((Matrix.fixedFieldCard (starRingEnd E) : ℤ) ^ (i + 1) - (-1 : ℤ) ^ (i + 1)) := by
  classical
  suffices h : ∀ (d : ℕ) (W : Type _) [AddCommGroup W] [Module E W] [FiniteDimensional E W]
      (Ψ : W →ₗ[E] W →ₛₗ[starRingEnd E] E),
      Ψ.flip.IsSymm → Ψ.SeparatingLeft → Module.finrank E W = d →
      (Nat.card (hermitianUnitarySubgroup Ψ) : ℤ) =
        ∏ i ∈ Finset.range d,
          (Matrix.fixedFieldCard (starRingEnd E) : ℤ) ^ i *
            ((Matrix.fixedFieldCard (starRingEnd E) : ℤ) ^ (i + 1) - (-1 : ℤ) ^ (i + 1)) from
    h (Module.finrank E V) V Φ hHerm hND rfl
  intro d; induction d with
  | zero =>
    intro W _ _ _ Ψ _ _ hd
    have : Subsingleton W := Module.finrank_zero_iff.mp hd
    have : Subsingleton (hermitianUnitarySubgroup Ψ) :=
      ⟨fun a b ↦ by ext x; exact Subsingleton.elim _ _⟩
    have : Nat.card (hermitianUnitarySubgroup Ψ) = 1 :=
      Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, ⟨1⟩⟩
    rw [this]; simp
  | succ d ih =>
    intro W _ _ _ Ψ hH hS hd
    have hd_pos : 0 < Module.finrank E W := by omega
    obtain ⟨b, hb⟩ := exists_orthonormal_basis_hermitian hH hS
    let v₀ : W := b ⟨0, hd_pos⟩
    have hv₀ : Ψ v₀ v₀ = 1 := by
      have h1 := hb ⟨0, hd_pos⟩ ⟨0, hd_pos⟩
      simpa [v₀] using h1
    let S := {v : W // Ψ v v = 1}
    let : MulAction (hermitianUnitarySubgroup Ψ) S :=
      { smul := fun g v ↦ ⟨g.1 v.1, (g.2 v.1 v.1).trans v.2⟩
        one_smul := fun v ↦ Subtype.ext rfl
        mul_smul := fun g₁ g₂ v ↦ Subtype.ext rfl }
    let x₀ : S := ⟨v₀, hv₀⟩
    have horbit : MulAction.orbit (hermitianUnitarySubgroup Ψ) x₀ = Set.univ := by
      rw [Set.eq_univ_iff_forall]; intro y
      obtain ⟨g, hg, hgv⟩ := hermitianUnitary_transitive_unit_sphere hH hS hv₀ y.2
      exact ⟨⟨g, hg⟩, Subtype.ext hgv⟩
    have hcard_orbit : Nat.card (MulAction.orbit (hermitianUnitarySubgroup Ψ) x₀) = Nat.card S := by
      rw [horbit]; exact Nat.card_congr (Equiv.Set.univ S)
    have hstab_eq : MulAction.stabilizer (hermitianUnitarySubgroup Ψ) x₀ =
        unitaryVectorStabilizer Ψ v₀ := by
      ext g; exact Subtype.ext_iff
    let W₀ := hermitianOrthogonal Ψ (E ∙ v₀)
    have hW₀_dim : Module.finrank E W₀ = d := by
      have hv₀0 : v₀ ≠ 0 := fun h0 ↦ by simp [h0] at hv₀
      rw [hermitianOrthogonal_finrank hS (E ∙ v₀), finrank_span_singleton hv₀0, hd]
      omega
    have hL_nd : (hermitianRestrict Ψ (E ∙ v₀)).SeparatingLeft := fun u hu ↦ Subtype.ext <| by
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp u.2
      have h0 := hu ⟨v₀, Submodule.subset_span rfl⟩
      rw [hermitianRestrict_apply, ← hc, map_smul, LinearMap.smul_apply, smul_eq_mul, hv₀, mul_one]
        at h0
      simp [← hc, h0]
    have hW₀_nd := separatingLeft_hermitianRestrict_orthogonal hS hL_nd
    have hW₀_herm := isSymm_hermitianRestrict hH W₀
    let eStab : MulAction.stabilizer (hermitianUnitarySubgroup Ψ) x₀ ≃*
        hermitianUnitarySubgroup (hermitianRestrict Ψ W₀) :=
      (MulEquiv.subgroupCongr hstab_eq).trans (unitaryStabilizerUnitVectorEquiv hH hS hv₀)
    have : Finite W := Module.finite_of_finite E
    have : Finite (W ≃ₗ[E] W) := Finite.of_injective _ LinearEquiv.coe_injective
    let := Fintype.ofFinite (hermitianUnitarySubgroup Ψ)
    let := Fintype.ofFinite (MulAction.orbit (hermitianUnitarySubgroup Ψ) x₀)
    let := Fintype.ofFinite (MulAction.stabilizer (hermitianUnitarySubgroup Ψ) x₀)
    have hcard_mul := MulAction.card_orbit_mul_card_stabilizer_eq_card_group
      (hermitianUnitarySubgroup Ψ) x₀
    simp only [← Nat.card_eq_fintype_card] at hcard_mul
    rw [hcard_orbit, Nat.card_congr eStab.toEquiv] at hcard_mul
    have hsphere := natCard_unit_sphere_hermitian hH hS (by omega : 1 ≤ Module.finrank E W)
    rw [hd, Nat.add_sub_cancel] at hsphere
    have hih := ih W₀ (hermitianRestrict Ψ W₀) hW₀_herm hW₀_nd hW₀_dim
    have hcard_cast := congrArg (Nat.cast (R := ℤ)) hcard_mul.symm
    rw [Nat.cast_mul, hsphere, hih] at hcard_cast
    rw [hcard_cast, Finset.prod_range_succ, mul_comm]

/-- Real-valued order formula for `GU(V, Φ)`:
`|GU(V, Φ)| = q ^ (d ^ 2) * QCalculus.omegaProd d (-q)`. -/
theorem natCard_hermitianUnitarySubgroup {Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E}
    (hHerm : Φ.flip.IsSymm) (hND : Φ.SeparatingLeft) :
    (Nat.card (hermitianUnitarySubgroup Φ) : ℝ) =
      (Matrix.fixedFieldCard (starRingEnd E) : ℝ) ^ (Module.finrank E V ^ 2) *
        QCalculus.omegaProd (Module.finrank E V)
          (-(Matrix.fixedFieldCard (starRingEnd E) : ℝ)) := by
  let q : ℝ := Matrix.fixedFieldCard (starRingEnd E)
  have hq_nat : 1 < Matrix.fixedFieldCard (starRingEnd E) :=
    FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField (σ := starRingEnd E)
  have hq_pos : 0 < q := by
    have : (1 : ℝ) < q := by dsimp only [q]; exact_mod_cast hq_nat
    linarith
  have hint := congrArg (Int.cast (R := ℝ)) (natCard_hermitianUnitarySubgroup_int hHerm hND)
  simp only [Int.cast_natCast, Int.cast_prod, Int.cast_mul, Int.cast_pow, Int.cast_sub,
    Int.cast_neg, Int.cast_one] at hint
  rw [hint, QCalculus.omegaProd_def]
  have hterm (i : ℕ) : q ^ i * (q ^ (i + 1) - (-1 : ℝ) ^ (i + 1)) =
      q ^ (2 * i + 1) * (1 - (-q)⁻¹ ^ (i + 1)) := by
    have hinv_eq : (-q)⁻¹ ^ (i + 1) = (-1 : ℝ) ^ (i + 1) * (q ^ (i + 1))⁻¹ := by
      rw [show (-q)⁻¹ = (-1 : ℝ) * q⁻¹ by ring, mul_pow, inv_pow]
    rw [hinv_eq]
    have hq_pow : q ^ (2 * i + 1) = q ^ i * q ^ (i + 1) := by
      rw [← pow_add]; congr 1; omega
    rw [hq_pow]
    field_simp [hq_pos.ne']
  rw [Finset.prod_congr rfl fun i _ ↦ hterm i, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_pow_eq_pow_sum]
  congr 1
  have hsum : ∀ n : ℕ, ∑ i ∈ Finset.range n, (2 * i + 1) = n ^ 2 := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  exact hsum _

/-- Count of nondegenerate `e`-dimensional subspaces of `(V, Φ)` (`[prop:pA(a)]`):
`|unitaryNondegenerateSubspaces Φ e| = q ^ (2 * e * (d - e)) * QCalculus.qBinomRatio (-q) d e`. -/
theorem natCard_unitaryNondegenerateSubspaces {Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E}
    (hHerm : Φ.flip.IsSymm) (hND : Φ.SeparatingLeft) {e : ℕ} (he : e ≤ Module.finrank E V) :
    (Nat.card (unitaryNondegenerateSubspaces Φ e) : ℝ) =
      (Matrix.fixedFieldCard (starRingEnd E) : ℝ) ^ (2 * e * (Module.finrank E V - e)) *
        QCalculus.qBinomRatio (-(Matrix.fixedFieldCard (starRingEnd E) : ℝ))
          (Module.finrank E V) e := by
  classical
  obtain ⟨U₀, hU₀⟩ := exists_mem_unitaryNondegenerateSubspaces hHerm hND he
  have hU₀_dim : Module.finrank E U₀ = e := (mem_unitaryNondegenerateSubspaces_iff.mp hU₀).1
  have hU₀_nd : (hermitianRestrict Φ U₀).SeparatingLeft :=
    (mem_unitaryNondegenerateSubspaces_iff.mp hU₀).2
  have hmap_mem (g : hermitianUnitarySubgroup Φ) (U : unitaryNondegenerateSubspaces Φ e) :
      U.1.map (g.1 : V →ₗ[E] V) ∈ unitaryNondegenerateSubspaces Φ e := by
    refine ⟨(LinearEquiv.finrank_map_eq g.1 U.1).trans
      (mem_unitaryNondegenerateSubspaces_iff.mp U.2).1, fun u hu ↦ ?_⟩
    apply Subtype.ext
    have hu' : g.1.symm u.1 ∈ U.1 := by
      obtain ⟨w, hw, hw_eq⟩ := Submodule.mem_map.mp u.2
      change g.1 w = u.1 at hw_eq
      rwa [← hw_eq, LinearEquiv.symm_apply_apply]
    have h0 := (mem_unitaryNondegenerateSubspaces_iff.mp U.2).2 ⟨g.1.symm u.1, hu'⟩ fun v ↦ by
      have hv_mem : g.1 v.1 ∈ U.1.map (g.1 : V →ₗ[E] V) := Submodule.mem_map_of_mem v.2
      have hres := hu ⟨g.1 v.1, hv_mem⟩
      rw [hermitianRestrict_apply] at hres ⊢
      have hgu : g.1 (g.1.symm u.1) = u.1 := g.1.apply_symm_apply u.1
      rw [← g.2 (g.1.symm u.1) v.1, hgu]
      exact hres
    have hval := congrArg Subtype.val h0
    simpa using (LinearEquiv.symm_apply_eq g.1).mp hval
  let : MulAction (hermitianUnitarySubgroup Φ) (unitaryNondegenerateSubspaces Φ e) :=
    { smul := fun g U ↦ ⟨U.1.map (g.1 : V →ₗ[E] V), hmap_mem g U⟩
      one_smul := fun U ↦ Subtype.ext (Submodule.map_id U.1)
      mul_smul := fun g₁ g₂ U ↦ Subtype.ext (by
        change U.1.map ((g₁.1 : V →ₗ[E] V) ∘ₗ (g₂.1 : V →ₗ[E] V)) = _
        rw [Submodule.map_comp]; rfl) }
  let x₀ : unitaryNondegenerateSubspaces Φ e := ⟨U₀, hU₀⟩
  have horbit : MulAction.orbit (hermitianUnitarySubgroup Φ) x₀ = Set.univ := by
    rw [Set.eq_univ_iff_forall]; intro U
    obtain ⟨g, hg, hmap⟩ := exists_hermitianUnitary_map_eq hHerm hND hU₀ U.2
    exact ⟨⟨g, hg⟩, Subtype.ext hmap⟩
  have hcard_orbit : Nat.card (MulAction.orbit (hermitianUnitarySubgroup Φ) x₀) =
      Nat.card (unitaryNondegenerateSubspaces Φ e) := by
    rw [horbit]; exact Nat.card_congr (Equiv.Set.univ _)
  have hstab_eq : MulAction.stabilizer (hermitianUnitarySubgroup Φ) x₀ =
      unitarySubspaceStabilizer Φ U₀ := by
    ext g; exact Subtype.ext_iff
  have : Finite V := Module.finite_of_finite E
  have : Finite (V ≃ₗ[E] V) := Finite.of_injective _ LinearEquiv.coe_injective
  let := Fintype.ofFinite (hermitianUnitarySubgroup Φ)
  let := Fintype.ofFinite (MulAction.orbit (hermitianUnitarySubgroup Φ) x₀)
  let := Fintype.ofFinite (MulAction.stabilizer (hermitianUnitarySubgroup Φ) x₀)
  have hcard_mul := MulAction.card_orbit_mul_card_stabilizer_eq_card_group
    (hermitianUnitarySubgroup Φ) x₀
  simp only [← Nat.card_eq_fintype_card] at hcard_mul
  have hequiv := unitarySubspaceStabilizerEquivProd hHerm hND hU₀_nd
  rw [hcard_orbit, hstab_eq, Nat.card_congr hequiv.toEquiv, Nat.card_prod] at hcard_mul
  have hcast := congrArg (Nat.cast (R := ℝ)) hcard_mul
  rw [Nat.cast_mul, Nat.cast_mul, natCard_hermitianUnitarySubgroup hHerm hND,
    natCard_hermitianUnitarySubgroup (isSymm_hermitianRestrict hHerm U₀) hU₀_nd,
    natCard_hermitianUnitarySubgroup (isSymm_hermitianRestrict hHerm (hermitianOrthogonal Φ U₀))
      (separatingLeft_hermitianRestrict_orthogonal hND hU₀_nd),
    hU₀_dim, hermitianOrthogonal_finrank hND U₀, hU₀_dim] at hcast
  let q : ℝ := Matrix.fixedFieldCard (starRingEnd E)
  have hq_nat : 1 < Matrix.fixedFieldCard (starRingEnd E) :=
    FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField (σ := starRingEnd E)
  have hq_gt : 1 < q := by dsimp only [q]; exact_mod_cast hq_nat
  have hq_abs : 1 < |-q| := by rw [abs_neg, abs_of_pos (by linarith)]; exact hq_gt
  have hq_ne : q ≠ 0 := by linarith
  have hw1 := QCalculus.omegaProd_ne_zero hq_abs e
  have hw2 := QCalculus.omegaProd_ne_zero hq_abs (Module.finrank E V - e)
  have hpow_exp : Module.finrank E V ^ 2 =
      2 * e * (Module.finrank E V - e) + (e ^ 2 + (Module.finrank E V - e) ^ 2) := by
    zify [he]; ring
  rw [QCalculus.qBinomRatio_def, ← mul_div_assoc]
  apply (eq_div_iff (mul_ne_zero hw1 hw2)).mpr
  have hpow_eq : q ^ (Module.finrank E V ^ 2) =
      q ^ (2 * e * (Module.finrank E V - e)) *
        (q ^ (e ^ 2) * q ^ ((Module.finrank E V - e) ^ 2)) := by
    rw [hpow_exp, pow_add, pow_add]
  have hcancel : (↑(Nat.card ↑(unitaryNondegenerateSubspaces Φ e)) : ℝ) *
        (QCalculus.omegaProd e (-q) * QCalculus.omegaProd (Module.finrank E V - e) (-q)) *
      (q ^ (e ^ 2) * q ^ ((Module.finrank E V - e) ^ 2)) =
      q ^ (2 * e * (Module.finrank E V - e)) * QCalculus.omegaProd (Module.finrank E V) (-q) *
        (q ^ (e ^ 2) * q ^ ((Module.finrank E V - e) ^ 2)) := by
    calc (↑(Nat.card ↑(unitaryNondegenerateSubspaces Φ e)) : ℝ) *
          (QCalculus.omegaProd e (-q) * QCalculus.omegaProd (Module.finrank E V - e) (-q)) *
          (q ^ (e ^ 2) * q ^ ((Module.finrank E V - e) ^ 2))
        = (↑(Nat.card ↑(unitaryNondegenerateSubspaces Φ e)) : ℝ) *
            ((q ^ (e ^ 2) * QCalculus.omegaProd e (-q)) *
              (q ^ ((Module.finrank E V - e) ^ 2) *
                QCalculus.omegaProd (Module.finrank E V - e) (-q))) := by ring
      _ = q ^ (Module.finrank E V ^ 2) * QCalculus.omegaProd (Module.finrank E V) (-q) := hcast
      _ = q ^ (2 * e * (Module.finrank E V - e)) * QCalculus.omegaProd (Module.finrank E V) (-q) *
            (q ^ (e ^ 2) * q ^ ((Module.finrank E V - e) ^ 2)) := by rw [hpow_eq]; ring
  exact mul_right_cancel₀ (mul_ne_zero (pow_ne_zero _ hq_ne) (pow_ne_zero _ hq_ne)) hcancel

end Counting

end SingerCycle
