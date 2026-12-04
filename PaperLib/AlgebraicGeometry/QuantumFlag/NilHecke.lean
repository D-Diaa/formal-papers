module

public import PaperLib.AlgebraicGeometry.QuantumFlag.ParabolicAffineWeyl
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.SkewMonoidAlgebra.Lift
public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.LinearAlgebra.RootSystem.CoweightLattice.Basis
public import TauCeti.LinearAlgebra.RootSystem.SimpleReflections
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Basic
public import TauCeti.LinearAlgebra.SymmetricAlgebra.DividedDifference
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Level-Zero Kostant–Kumar Affine Nil-Hecke Generators and Subword Localization

Let `P : RootPairing ι R M N` be a finite crystallographic root pairing over an ordered field `R`
with simple base `b : P.Base`, building on
`PaperLib.AlgebraicGeometry.QuantumFlag.ParabolicAffineWeyl`. Following Kostant–Kumar and
Peterson–Lam, this module develops the level-zero twisted group algebra, simple nil-Hecke
generators, and subword localization formula:

1. **Linear projection and coroot-lattice action**: `affineLinearProj : P.affineWeylGroup →*
   P.weylGroup` compatible with `P.coweightAct` and `P.weylPointTransEquiv`, plus the
   `P.affineWeylGroup` action on `P.corootSpan ℤ`.
2. **Admissible weight lattices and twisted group algebra**: `IsWeightLattice` on a free
   `R₀`-submodule `Λ ⊆ M` (instantiated for `P.rootSpan ℤ`, `P.flip.coweightLattice`, and `⊤`),
   level-zero `P.affineWeylGroup` actions on `S = SymmetricAlgebra R₀ Λ` and
   `K = FractionRing (SymmetricAlgebra R₀ Λ)`, and `nilHeckeActHom` on
   `AddMonoidAlgebra K (P.corootSpan ℤ)` with basepoint generator `etaZero`.
3. **Demazure divided differences, nil-Hecke generators, and subword localization**: simple
   divided-difference operators `affineDividedDifference`, generators `nilHeckeGen`, quadratic
   nilpotency `nilHeckeGen_mul_self`, reflection identity `single_affineSimpleRefl_eq`, Leibniz
   commutation `nilHeckeGen_mul_scalar`, word products `nilHeckeWordProd`, and the Kostant–Kumar
   subword localization formulas `nilHeckeWordProd_eq_sum_subword` and
   `nilHeckeWordProd_smul_etaZero`.

## Main declarations

- `RootPairing.AffineNilHecke.affineLinearProj`, `RootPairing.AffineNilHecke.IsWeightLattice`,
  `RootPairing.AffineNilHecke.nilHeckeActHom`, `RootPairing.AffineNilHecke.etaZero`.
- `RootPairing.AffineNilHecke.affineDividedDifference`, `RootPairing.AffineNilHecke.nilHeckeGen`,
  `RootPairing.AffineNilHecke.nilHeckeWordProd`, `RootPairing.AffineNilHecke.affineSubwordProd`,
  `RootPairing.AffineNilHecke.affineSubwordPrefixProd`,
  `RootPairing.AffineNilHecke.affineSubwordFactor`.
- `RootPairing.AffineNilHecke.nilHeckeGen_mul_self`,
  `RootPairing.AffineNilHecke.single_affineSimpleRefl_eq`,
  `RootPairing.AffineNilHecke.nilHeckeGen_mul_scalar`,
  `RootPairing.AffineNilHecke.nilHeckeWordProd_eq_sum_subword`,
  `RootPairing.AffineNilHecke.nilHeckeWordProd_smul_etaZero`,
  `RootPairing.AffineNilHecke.a2_isWeightLattice_witness`.
-/

public section

namespace RootPairing.AffineNilHecke

open Set CoxeterSystem TauCeti RootPairing.AffineCoxeter

/-! ### 1. Level-zero linear projection and coroot-lattice action -/

section LinearProjAndCorootAction

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (P : RootPairing ι R M N)

/-- The **level-zero linear projection** `lin : P.affineWeylGroup →* P.weylGroup` extracting the
finite Weyl component of `g = w t_λ` via `P.weylPointTransEquiv`. -/
noncomputable def affineLinearProj : P.affineWeylGroup →* P.weylGroup where
  toFun g := (P.weylPointTransEquiv.symm g).1
  map_one' := by
    rw [← (P.weylPointTransEquiv_apply (1, 0)).trans P.weylPointTrans_one_zero,
      _root_.Equiv.symm_apply_apply]
  map_mul' g₁ g₂ := by
    obtain ⟨⟨w₁, l₁⟩, rfl⟩ := P.weylPointTransEquiv.surjective g₁
    obtain ⟨⟨w₂, l₂⟩, rfl⟩ := P.weylPointTransEquiv.surjective g₂
    have hm : P.weylPointTransEquiv (w₁, l₁) * P.weylPointTransEquiv (w₂, l₂) =
        P.weylPointTransEquiv (w₁ * w₂,
          ⟨P.coweightAct w₂⁻¹ l₁.1, P.coweightAct_mem_corootSpan w₂⁻¹ l₁.2⟩ + l₂) := by
      rw [P.weylPointTransEquiv_apply, P.weylPointTransEquiv_apply, P.weylPointTransEquiv_apply,
        P.weylPointTrans_mul]
    rw [hm, _root_.Equiv.symm_apply_apply, _root_.Equiv.symm_apply_apply,
      _root_.Equiv.symm_apply_apply]

/-- Explicit decomposition formula for `affineLinearProj`. -/
theorem affineLinearProj_def (g : P.affineWeylGroup) :
    affineLinearProj P g = (P.weylPointTransEquiv.symm g).1 := (rfl)

@[simp, grind =]
theorem affineLinearProj_weylPointTrans (w : P.weylGroup) (lam : P.corootSpan ℤ) :
    affineLinearProj P (P.weylPointTrans w lam) = w := by
  rw [affineLinearProj_def, ← P.weylPointTransEquiv_apply (w, lam), _root_.Equiv.symm_apply_apply]

@[simp, grind =]
theorem affineLinearProj_weylToAffine (w : P.weylGroup) :
    affineLinearProj P (P.weylToAffine w) = w := by
  rw [← P.weylPointTrans_zero_right, affineLinearProj_weylPointTrans]

@[simp, grind =]
theorem affineLinearProj_corootTrans (lam : P.corootSpan ℤ) :
    affineLinearProj P (P.corootTrans lam) = 1 := by
  rw [show P.corootTrans lam = P.weylPointTrans 1 lam by simp [P.weylPointTrans_def],
    affineLinearProj_weylPointTrans]

@[simp, grind =]
theorem coweightAct_affineLinearProj (g : P.affineWeylGroup) :
    P.coweightAct (affineLinearProj P g) = (g : N ≃ᵃ[R] N).linear := by
  obtain ⟨⟨w, lam⟩, rfl⟩ := P.weylPointTransEquiv.surjective g
  rw [P.weylPointTransEquiv_apply, affineLinearProj_weylPointTrans]; ext x
  have hlin := AffineEquiv.apply_eq_linear_add (P.weylPointTrans w lam : N ≃ᵃ[R] N) x
  rw [P.weylPointTrans_apply, P.weylPointTrans_apply_zero] at hlin
  exact add_right_cancel hlin

/-- Characterization of `affineLinearProj P g` via the linear part of `g : N ≃ᵃ[R] N`. -/
theorem eq_affineLinearProj_iff {g : P.affineWeylGroup} {w : P.weylGroup} :
    w = affineLinearProj P g ↔ P.coweightAct w = (g : N ≃ᵃ[R] N).linear := by
  rw [← coweightAct_affineLinearProj P g]; exact P.coweightAct_injective.eq_iff.symm

@[simp, grind =]
theorem affineLinearProj_affineCoreflection (i : ι) (k : ℤ) :
    affineLinearProj P ⟨P.affineCoreflection i k, P.affineCoreflection_mem_affineWeylGroup i k⟩ =
      weylGroup.ofIdx P i := by
  symm; rw [eq_affineLinearProj_iff, P.coweightAct_ofIdx]
  exact (P.linear_affineCoreflection i (k : R)).symm

/-- The affine Weyl group preserves the integral coroot lattice `P.corootSpan ℤ ⊆ N`. -/
theorem apply_mem_corootSpan_of_mem_affineWeylGroup (g : P.affineWeylGroup)
    {x : N} (hx : x ∈ P.corootSpan ℤ) : (g : N ≃ᵃ[R] N) x ∈ P.corootSpan ℤ := by
  obtain ⟨⟨w, lam⟩, rfl⟩ := P.weylPointTransEquiv.surjective g
  rw [P.weylPointTransEquiv_apply, P.weylPointTrans_apply]
  exact add_mem (P.coweightAct_mem_corootSpan w hx) (P.coweightAct_mem_corootSpan w lam.2)

/-- Left action of `P.affineWeylGroup` on the integral coroot lattice `P.corootSpan ℤ`. -/
noncomputable instance instMulActionAffineWeylGroupCorootSpan :
    MulAction P.affineWeylGroup (P.corootSpan ℤ) where
  smul g μ := ⟨(g : N ≃ᵃ[R] N) μ.1, apply_mem_corootSpan_of_mem_affineWeylGroup P g μ.2⟩
  one_smul μ := Subtype.ext (show ((1 : P.affineWeylGroup) : N ≃ᵃ[R] N) μ.1 = μ.1 from rfl)
  mul_smul g₁ g₂ μ := Subtype.ext
    (show ((g₁ * g₂ : P.affineWeylGroup) : N ≃ᵃ[R] N) μ.1 = g₁.1 (g₂.1 μ.1) from rfl)

@[simp, grind =]
theorem coe_affineWeylGroup_smul_corootSpan (g : P.affineWeylGroup) (μ : P.corootSpan ℤ) :
    ((g • μ : P.corootSpan ℤ) : N) = (g : N ≃ᵃ[R] N) μ.1 := (rfl)

end LinearProjAndCorootAction

section AffineSimpleReflProj

variable {ι R M N : Type*} [Finite ι] [Nonempty ι] [Field R] [LinearOrder R]
  [IsStrictOrderedRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) (b : P.Base)

@[simp, grind =]
theorem affineLinearProj_affineSimpleRefl (a : Option b.support) :
    affineLinearProj P (affineSimpleRefl P b a) =
      weylGroup.ofIdx P (b.affineSimpleRootIndex a) := by
  symm; rw [eq_affineLinearProj_iff, P.coweightAct_ofIdx]
  rcases a with _ | i
  · rw [coe_affineSimpleRefl, RootPairing.Base.affineWallReflection_none,
      RootPairing.Base.affineSimpleRootIndex_none, P.linear_affineCoreflection]; ext x
    rw [P.coreflection_apply, P.coreflection_apply, P.root'_reflectionPerm_self,
      LinearMap.neg_apply, P.coroot_reflectionPerm, P.coreflection_apply_self]; module
  · rw [coe_affineSimpleRefl, RootPairing.Base.affineWallReflection_some,
      RootPairing.Base.affineSimpleRootIndex_some]; ext; rfl

@[simp, grind =]
theorem affineSimpleRefl_some_smul_zero (i : b.support) :
    affineSimpleRefl P b (some i) • (0 : P.corootSpan ℤ) = 0 := by
  apply Subtype.ext
  rw [coe_affineWeylGroup_smul_corootSpan, Submodule.coe_zero, coe_affineSimpleRefl,
    RootPairing.Base.affineWallReflection_some, LinearEquiv.coe_toAffineEquiv, map_zero]

end AffineSimpleReflProj

/-! ### 2. Admissible weight lattices, twisted group algebra, and nil-Hecke generators -/

section WeightLatticeAndNilHecke

/-- An `R₀`-submodule `Λ ⊆ M` is an **admissible weight lattice** for `P` if it contains every root
of `P` and every coroot functional takes `R₀`-integral values on `Λ`. -/
class IsWeightLattice (R₀ : Type*) {ι R M N : Type*}
    [CommRing R₀] [CommRing R] [Algebra R₀ R]
    [AddCommGroup M] [Module R M] [Module R₀ M] [IsScalarTower R₀ R M]
    [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) (Λ : Submodule R₀ M) : Prop where
  /-- Every root vector belongs to `Λ`. -/
  root_mem : ∀ i : ι, P.root i ∈ Λ
  /-- Every coroot functional takes values in `algebraMap R₀ R` on `Λ`. -/
  exists_coroot'_eq : ∀ (i : ι) (x : Λ), ∃ c : R₀, P.coroot' i x.1 = algebraMap R₀ R c

theorem isWeightLattice_iff (R₀ : Type*) {ι R M N : Type*}
    [CommRing R₀] [CommRing R] [Algebra R₀ R]
    [AddCommGroup M] [Module R M] [Module R₀ M] [IsScalarTower R₀ R M]
    [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) (Λ : Submodule R₀ M) :
    IsWeightLattice R₀ P Λ ↔
      (∀ i : ι, P.root i ∈ Λ) ∧
        ∀ (i : ι) (x : Λ), ∃ c : R₀, P.coroot' i x.1 = algebraMap R₀ R c :=
  ⟨fun h ↦ ⟨h.root_mem, h.exists_coroot'_eq⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

section WeightLatticeInstances

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (P : RootPairing ι R M N)

/-- The integral root lattice `P.rootSpan ℤ` is an admissible weight lattice. -/
instance instIsWeightLatticeRootSpan [P.IsCrystallographic] :
    IsWeightLattice ℤ P (P.rootSpan ℤ) where
  root_mem i := Submodule.subset_span (Set.mem_range_self i)
  exists_coroot'_eq i x := Submodule.span_induction
    (fun _ ⟨j, hj⟩ ↦ ⟨P.pairingIn ℤ j i, by
      rw [← hj, P.root_coroot'_eq_pairing]; exact (P.algebraMap_pairingIn ℤ j i).symm⟩)
    ⟨0, by simp⟩
    (fun _ _ _ _ ⟨cy, hcy⟩ ⟨cz, hcz⟩ ↦ ⟨cy + cz, by simp [map_add, hcy, hcz]⟩)
    (fun m _ _ ⟨cy, hcy⟩ ↦
      ⟨m * cy, by rw [map_zsmul, hcy, zsmul_eq_mul, map_mul, eq_intCast, eq_intCast]⟩) x.2

/-- The full integral weight lattice `P.flip.coweightLattice` is an admissible weight lattice. -/
instance instIsWeightLatticeWeightLattice [P.IsCrystallographic] :
    IsWeightLattice ℤ P P.flip.coweightLattice where
  root_mem i := P.flip.mem_coweightLattice.mpr fun j ↦ ⟨P.pairingIn ℤ i j, by
    change P.coroot' j (P.root i) = _; rw [P.root_coroot'_eq_pairing]
    exact (P.algebraMap_pairingIn ℤ i j).symm⟩
  exists_coroot'_eq i x := by
    obtain ⟨c, hc⟩ := P.flip.mem_coweightLattice.mp x.2 i; exact ⟨c, by rwa [eq_intCast]⟩

/-- Over `R` itself, the full weight space `⊤ : Submodule R M` is an admissible weight lattice. -/
instance instIsWeightLatticeTop : IsWeightLattice R P (⊤ : Submodule R M) where
  root_mem _ := Submodule.mem_top
  exists_coroot'_eq i x := ⟨P.coroot' i x.1, by simp⟩

end WeightLatticeInstances

section ActionsAndGenerators

variable (R₀ : Type*) {ι R M N : Type*} [CommRing R₀] [IsDomain R₀]
  [Field R] [Algebra R₀ R]
  [AddCommGroup M] [Module R M] [Module R₀ M] [IsScalarTower R₀ R M]
  [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) (Λ : Submodule R₀ M) [Module.Free R₀ Λ] [IsWeightLattice R₀ P Λ]

/-- Root `i` viewed as an element of the admissible weight lattice `Λ`. -/
def weightRoot (i : ι) : Λ := ⟨P.root i, IsWeightLattice.root_mem i⟩

omit [IsDomain R₀] [Module.Free R₀ Λ] in
/-- Explicit subtype definition of `weightRoot`. -/
theorem weightRoot_def (i : ι) :
    weightRoot R₀ P Λ i = ⟨P.root i, IsWeightLattice.root_mem i⟩ := (rfl)

omit [IsDomain R₀] [Module.Free R₀ Λ] in
@[simp, grind =]
theorem coe_weightRoot (i : ι) : (weightRoot R₀ P Λ i : M) = P.root i := (rfl)

omit [IsDomain R₀] [Module.Free R₀ Λ] in
/-- Every root vector in `Λ` is nonzero when `R` has characteristic zero. -/
theorem weightRoot_ne_zero [CharZero R] (i : ι) : weightRoot R₀ P Λ i ≠ 0 :=
  fun h ↦ P.ne_zero i (congrArg Subtype.val h)

omit [IsDomain R₀] [Module.Free R₀ Λ] in
/-- An admissible weight lattice `Λ` is invariant under the finite Weyl group `P.weylGroup`. -/
theorem weylGroup_smul_mem_weightLattice (w : P.weylGroup) (x : Λ) : w • x.1 ∈ Λ := by
  obtain ⟨u, hu⟩ := w; change u.weightEquiv x.1 ∈ Λ; revert x
  induction hu using weylGroup.induction with
  | mem i =>
    intro x; rw [Equiv.reflection_weightEquiv, P.reflection_apply]
    obtain ⟨c, hc⟩ := IsWeightLattice.exists_coroot'_eq (R₀ := R₀) (P := P) i x
    rw [hc, algebraMap_smul]
    exact sub_mem x.2 (Submodule.smul_mem Λ c (IsWeightLattice.root_mem i))
  | one => exact fun x ↦ x.2
  | mul u₁ u₂ _ _ ih₁ ih₂ => exact fun x ↦ ih₁ ⟨u₂.weightEquiv x.1, ih₂ x⟩

/-- `R₀`-linear action of `P.weylGroup` on an admissible weight lattice `Λ`. -/
noncomputable def weylWeightLatticeEquiv (w : P.weylGroup) : Λ ≃ₗ[R₀] Λ where
  toFun x := ⟨w • x.1, weylGroup_smul_mem_weightLattice R₀ P Λ w x⟩
  invFun x := ⟨w⁻¹ • x.1, weylGroup_smul_mem_weightLattice R₀ P Λ w⁻¹ x⟩
  left_inv x := Subtype.ext (inv_smul_smul w x.1)
  right_inv x := Subtype.ext (smul_inv_smul w x.1)
  map_add' x y := Subtype.ext (smul_add w x.1 y.1)
  map_smul' r x := Subtype.ext <| by
    change w • (r • x.1) = r • (w • x.1)
    rw [← algebraMap_smul R r x.1, ← algebraMap_smul R r (w • x.1)]
    exact ((w : P.Aut).weightEquiv).map_smul (algebraMap R₀ R r) x.1

omit [IsDomain R₀] [Module.Free R₀ Λ] in
@[simp, grind =]
theorem coe_weylWeightLatticeEquiv_apply (w : P.weylGroup) (x : Λ) :
    (weylWeightLatticeEquiv R₀ P Λ w x : M) = w • x.1 := (rfl)

omit [IsDomain R₀] [Module.Free R₀ Λ] in
@[simp, grind =]
theorem coe_weylWeightLatticeEquiv_symm_apply (w : P.weylGroup) (x : Λ) :
    ((weylWeightLatticeEquiv R₀ P Λ w).symm x : M) = w⁻¹ • x.1 := (rfl)

/-- Level-zero `R₀`-algebra automorphism of `SymmetricAlgebra R₀ Λ` induced by `g`. -/
noncomputable def affineSymmetricAlgEquiv (g : P.affineWeylGroup) :
    SymmetricAlgebra R₀ Λ ≃ₐ[R₀] SymmetricAlgebra R₀ Λ :=
  SymmetricAlgebra.mapEquiv R₀ (weylWeightLatticeEquiv R₀ P Λ (affineLinearProj P g))

omit [IsDomain R₀] [Module.Free R₀ Λ] in
/-- Explicit formula for `affineSymmetricAlgEquiv`. -/
theorem affineSymmetricAlgEquiv_def (g : P.affineWeylGroup) :
    affineSymmetricAlgEquiv R₀ P Λ g =
      SymmetricAlgebra.mapEquiv R₀ (weylWeightLatticeEquiv R₀ P Λ (affineLinearProj P g)) :=
  (rfl)

omit [IsDomain R₀] [Module.Free R₀ Λ] in
@[simp, grind =]
theorem affineSymmetricAlgEquiv_ι (g : P.affineWeylGroup) (x : Λ) :
    affineSymmetricAlgEquiv R₀ P Λ g (SymmetricAlgebra.ι R₀ Λ x) =
      SymmetricAlgebra.ι R₀ Λ (weylWeightLatticeEquiv R₀ P Λ (affineLinearProj P g) x) :=
  SymmetricAlgebra.mapEquiv_ι R₀ _ x

/-- Level-zero `MulSemiringAction` of `P.affineWeylGroup` on `SymmetricAlgebra R₀ Λ`. -/
noncomputable instance instMulSemiringActionAffineSymmetricAlgebra :
    MulSemiringAction P.affineWeylGroup (SymmetricAlgebra R₀ Λ) :=
  MulSemiringAction.compHom (SymmetricAlgebra R₀ Λ)
    { toFun := fun g ↦ (affineSymmetricAlgEquiv R₀ P Λ g).toRingEquiv
      map_one' := by
        ext x; change SymmetricAlgebra.mapEquiv R₀ _ x = x
        rw [SymmetricAlgebra.mapEquiv_apply, show (weylWeightLatticeEquiv R₀ P Λ
          (affineLinearProj P 1)).toLinearMap = LinearMap.id by ext; simp,
          SymmetricAlgebra.map_id, AlgHom.id_apply]
      map_mul' := fun g₁ g₂ ↦ by
        ext x; change SymmetricAlgebra.mapEquiv R₀ _ x =
          SymmetricAlgebra.mapEquiv R₀ _ (SymmetricAlgebra.mapEquiv R₀ _ x)
        have hcomp :
            (weylWeightLatticeEquiv R₀ P Λ (affineLinearProj P (g₁ * g₂))).toLinearMap =
              (weylWeightLatticeEquiv R₀ P Λ (affineLinearProj P g₁)).toLinearMap.comp
                (weylWeightLatticeEquiv R₀ P Λ (affineLinearProj P g₂)).toLinearMap := by
          ext; simp [mul_smul]
        rw [SymmetricAlgebra.mapEquiv_apply, SymmetricAlgebra.mapEquiv_apply,
          SymmetricAlgebra.mapEquiv_apply, hcomp, ← SymmetricAlgebra.map_comp_map,
          AlgHom.comp_apply] }

/-- The level-zero `P.affineWeylGroup` action on `SymmetricAlgebra R₀ Λ` commutes with `R₀`. -/
instance instSMulCommClassAffineSymmetricAlgebra :
    SMulCommClass P.affineWeylGroup R₀ (SymmetricAlgebra R₀ Λ) where
  smul_comm g r f := map_smul (affineSymmetricAlgEquiv R₀ P Λ g) r f

omit [IsDomain R₀] [Module.Free R₀ Λ] in
@[simp, grind =]
theorem affineWeylGroup_smul_ι (g : P.affineWeylGroup) (x : Λ) :
    g • SymmetricAlgebra.ι R₀ Λ x =
      SymmetricAlgebra.ι R₀ Λ (weylWeightLatticeEquiv R₀ P Λ (affineLinearProj P g) x) :=
  affineSymmetricAlgEquiv_ι R₀ P Λ g x

omit [IsDomain R₀] [Module.Free R₀ Λ] in
/-- Action of `g : P.affineWeylGroup` on `SymmetricAlgebra R₀ Λ` as `SymmetricAlgebra.map`. -/
theorem affineWeylGroup_smul_eq_map (g : P.affineWeylGroup) (f : SymmetricAlgebra R₀ Λ) :
    g • f = SymmetricAlgebra.map R₀
      (weylWeightLatticeEquiv R₀ P Λ (affineLinearProj P g)).toLinearMap f :=
  SymmetricAlgebra.mapEquiv_apply R₀ _ f

/-- Level-zero `MulSemiringAction` of `P.affineWeylGroup` on
`FractionRing (SymmetricAlgebra R₀ Λ)`. -/
noncomputable instance instMulSemiringActionAffineFractionRing :
    MulSemiringAction P.affineWeylGroup (FractionRing (SymmetricAlgebra R₀ Λ)) :=
  IsFractionRing.mulSemiringAction P.affineWeylGroup (SymmetricAlgebra R₀ Λ)
    (FractionRing (SymmetricAlgebra R₀ Λ))

/-- Compatibility between `P.affineWeylGroup` and `SymmetricAlgebra R₀ Λ` scalar actions on
`FractionRing (SymmetricAlgebra R₀ Λ)`. -/
noncomputable instance instSMulDistribClassAffineFractionRing :
    SMulDistribClass P.affineWeylGroup (SymmetricAlgebra R₀ Λ)
      (FractionRing (SymmetricAlgebra R₀ Λ)) :=
  IsFractionRing.smulDistribClass P.affineWeylGroup (SymmetricAlgebra R₀ Λ)
    (FractionRing (SymmetricAlgebra R₀ Λ))

@[simp, grind =]
theorem affineWeylGroup_smul_algebraMap_symm (g : P.affineWeylGroup)
    (f : SymmetricAlgebra R₀ Λ) :
    g • algebraMap (SymmetricAlgebra R₀ Λ) (FractionRing (SymmetricAlgebra R₀ Λ)) f =
      algebraMap (SymmetricAlgebra R₀ Λ) (FractionRing (SymmetricAlgebra R₀ Λ)) (g • f) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap
    ((affineSymmetricAlgEquiv R₀ P Λ g).toRingEquiv) f

/-- The level-zero `P.affineWeylGroup` action on `FractionRing (SymmetricAlgebra R₀ Λ)` commutes
with `R₀`. -/
instance instSMulCommClassAffineFractionRing :
    SMulCommClass P.affineWeylGroup R₀ (FractionRing (SymmetricAlgebra R₀ Λ)) where
  smul_comm g r q := by
    rw [Algebra.smul_def, Algebra.smul_def, smul_mul', IsScalarTower.algebraMap_apply R₀
      (SymmetricAlgebra R₀ Λ) (FractionRing (SymmetricAlgebra R₀ Λ)),
      affineWeylGroup_smul_algebraMap_symm,
      show g • (algebraMap R₀ (SymmetricAlgebra R₀ Λ) r) = _ from
        (affineSymmetricAlgEquiv R₀ P Λ g).commutes r]

@[grind =]
theorem affineWeylGroup_smul_inv (g : P.affineWeylGroup)
    (q : FractionRing (SymmetricAlgebra R₀ Λ)) : g • q⁻¹ = (g • q)⁻¹ :=
  map_inv₀ (MulSemiringAction.toRingHom P.affineWeylGroup
    (FractionRing (SymmetricAlgebra R₀ Λ)) g) q

@[simp, grind =]
theorem affineWeylGroup_smul_div (g : P.affineWeylGroup)
    (p q : FractionRing (SymmetricAlgebra R₀ Λ)) : g • (p / q) = (g • p) / (g • q) :=
  map_div₀ (MulSemiringAction.toRingHom P.affineWeylGroup
    (FractionRing (SymmetricAlgebra R₀ Λ)) g) p q

/-- Root `i` as a degree-`1` element of `SymmetricAlgebra R₀ Λ`. -/
noncomputable def rootSym (i : ι) : SymmetricAlgebra R₀ Λ :=
  SymmetricAlgebra.ι R₀ Λ (weightRoot R₀ P Λ i)

omit [IsDomain R₀] [Module.Free R₀ Λ] in
/-- Explicit formula for `rootSym`. -/
theorem rootSym_def (i : ι) :
    rootSym R₀ P Λ i = SymmetricAlgebra.ι R₀ Λ (weightRoot R₀ P Λ i) := (rfl)

omit [IsDomain R₀] [Module.Free R₀ Λ] in
/-- Every `rootSym` element is nonzero when `R` has characteristic zero. -/
theorem rootSym_ne_zero [CharZero R] (i : ι) : rootSym R₀ P Λ i ≠ 0 := fun h ↦
  weightRoot_ne_zero R₀ P Λ i (SymmetricAlgebra.ι_injective R₀ Λ (h.trans (map_zero _).symm))

/-- Root `i` embedded into the fraction field `FractionRing (SymmetricAlgebra R₀ Λ)`. -/
noncomputable def rootFrac (i : ι) : FractionRing (SymmetricAlgebra R₀ Λ) :=
  algebraMap (SymmetricAlgebra R₀ Λ) (FractionRing (SymmetricAlgebra R₀ Λ)) (rootSym R₀ P Λ i)

omit [IsDomain R₀] [Module.Free R₀ Λ] in
/-- Explicit formula for `rootFrac`. -/
theorem rootFrac_def (i : ι) :
    rootFrac R₀ P Λ i =
      algebraMap (SymmetricAlgebra R₀ Λ) (FractionRing (SymmetricAlgebra R₀ Λ))
        (rootSym R₀ P Λ i) := (rfl)

omit [IsDomain R₀] [Module.Free R₀ Λ] in
/-- Every `rootFrac` element is nonzero when `R` has characteristic zero. -/
theorem rootFrac_ne_zero [CharZero R] (i : ι) :
    rootFrac R₀ P Λ i ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective (SymmetricAlgebra R₀ Λ)
    (FractionRing (SymmetricAlgebra R₀ Λ)))).mpr (rootSym_ne_zero R₀ P Λ i)

/-- Every affine-Weyl translate of `rootFrac R₀ P Λ i` is nonzero when `CharZero R`. -/
theorem smul_rootFrac_ne_zero [CharZero R] (w : P.affineWeylGroup) (i : ι) :
    w • rootFrac R₀ P Λ i ≠ 0 :=
  (map_ne_zero_iff (MulSemiringAction.toRingHom P.affineWeylGroup
    (FractionRing (SymmetricAlgebra R₀ Λ)) w)
    (RingEquiv.injective (MulSemiringAction.toRingEquiv P.affineWeylGroup
      (FractionRing (SymmetricAlgebra R₀ Λ)) w))).mpr (rootFrac_ne_zero R₀ P Λ i)

omit [IsDomain R₀] [Module.Free R₀ Λ] in
@[simp, grind =]
theorem rootFrac_neg_index (i : ι) :
    rootFrac R₀ P Λ (P.reflectionPerm i i) = -rootFrac R₀ P Λ i := by
  rw [rootFrac_def, rootFrac_def, ← map_neg, rootSym_def, rootSym_def, ← map_neg]
  congr 2; apply Subtype.ext
  change P.root (P.reflectionPerm i i) = -P.root i
  rw [P.root_reflectionPerm, P.reflection_apply_self]

section HomologyModule

/-- Semilinear action of `g : P.affineWeylGroup` on `K[Q^∨]` sending
`single μ q ↦ single (g • μ) (g • q)`. -/
noncomputable def affineHomologyGroupEnd :
    P.affineWeylGroup →*
      Module.End R₀ (AddMonoidAlgebra (FractionRing (SymmetricAlgebra R₀ Λ)) (P.corootSpan ℤ)) where
  toFun g :=
    { toFun := fun h ↦ AddMonoidAlgebra.ofCoeff
        (Finsupp.mapDomain (g • ·) (Finsupp.mapRange (g • ·) (smul_zero g) h.coeff))
      map_add' := fun h₁ h₂ ↦ AddMonoidAlgebra.coeff_injective <| by
        change Finsupp.mapDomain (g • ·)
            (Finsupp.mapRange (g • ·) (smul_zero g) (h₁.coeff + h₂.coeff)) = _
        rw [Finsupp.mapRange_add (smul_add g), Finsupp.mapDomain_add]; rfl
      map_smul' := fun r h ↦ by
        rw [RingHom.id_apply]; apply AddMonoidAlgebra.coeff_injective
        change Finsupp.mapDomain (g • ·) (Finsupp.mapRange (g • ·) (smul_zero g) (r • h.coeff)) =
          r • Finsupp.mapDomain (g • ·) (Finsupp.mapRange (g • ·) (smul_zero g) h.coeff)
        rw [← Finsupp.mapDomain_smul]; congr 1; ext μ; simp [smul_comm g r] }
  map_one' := AddMonoidAlgebra.lhom_ext' fun μ ↦ LinearMap.ext fun q ↦
    AddMonoidAlgebra.coeff_injective <| by
      change Finsupp.mapDomain ((1 : P.affineWeylGroup) • ·)
        (Finsupp.mapRange ((1 : P.affineWeylGroup) • ·) (smul_zero 1)
          (AddMonoidAlgebra.single μ q).coeff) = (AddMonoidAlgebra.single μ q).coeff
      rw [AddMonoidAlgebra.coeff_single, Finsupp.mapRange_single, Finsupp.mapDomain_single,
        one_smul, one_smul]
  map_mul' g₁ g₂ := AddMonoidAlgebra.lhom_ext' fun μ ↦ LinearMap.ext fun q ↦
    AddMonoidAlgebra.coeff_injective <| by
      change Finsupp.mapDomain ((g₁ * g₂) • ·)
        (Finsupp.mapRange ((g₁ * g₂) • ·) (smul_zero _) (AddMonoidAlgebra.single μ q).coeff) =
        Finsupp.mapDomain (g₁ • ·) (Finsupp.mapRange (g₁ • ·) (smul_zero g₁)
          (Finsupp.mapDomain (g₂ • ·) (Finsupp.mapRange (g₂ • ·) (smul_zero g₂)
            (AddMonoidAlgebra.single μ q).coeff)))
      rw [AddMonoidAlgebra.coeff_single, Finsupp.mapRange_single, Finsupp.mapDomain_single,
        Finsupp.mapRange_single, Finsupp.mapDomain_single,
        Finsupp.mapRange_single, Finsupp.mapDomain_single, mul_smul, mul_smul]

@[simp, grind =]
theorem affineHomologyGroupEnd_single (g : P.affineWeylGroup) (μ : P.corootSpan ℤ)
    (q : FractionRing (SymmetricAlgebra R₀ Λ)) :
    affineHomologyGroupEnd R₀ P Λ g (AddMonoidAlgebra.single μ q) =
      AddMonoidAlgebra.single (g • μ) (g • q) := by
  apply AddMonoidAlgebra.coeff_injective
  change Finsupp.mapDomain (g • ·)
      (Finsupp.mapRange (g • ·) (smul_zero g) (AddMonoidAlgebra.single μ q).coeff) = _
  rw [AddMonoidAlgebra.coeff_single, Finsupp.mapRange_single, Finsupp.mapDomain_single,
    AddMonoidAlgebra.coeff_single]

/-- **Representation of the Kostant–Kumar twisted group algebra `Q_0` on `K[Q^∨]`**. -/
noncomputable def nilHeckeActHom :
    SkewMonoidAlgebra (FractionRing (SymmetricAlgebra R₀ Λ)) P.affineWeylGroup →ₐ[R₀]
      Module.End R₀ (AddMonoidAlgebra (FractionRing (SymmetricAlgebra R₀ Λ)) (P.corootSpan ℤ)) :=
  SkewMonoidAlgebra.liftNCAlgHom
    (Algebra.lsmul R₀ R₀
      (AddMonoidAlgebra (FractionRing (SymmetricAlgebra R₀ Λ)) (P.corootSpan ℤ)))
    (affineHomologyGroupEnd R₀ P Λ) <| AddMonoidAlgebra.lhom_ext' fun μ ↦ LinearMap.ext fun d ↦ by
      have hsmul1 : ∀ (c x : FractionRing (SymmetricAlgebra R₀ Λ)) (η : P.corootSpan ℤ),
          c • AddMonoidAlgebra.single η x = AddMonoidAlgebra.single η (c * x) := fun c x η ↦ by
        apply AddMonoidAlgebra.coeff_injective; rw [AddMonoidAlgebra.coeff_single]
        change c • Finsupp.single η x = Finsupp.single η (c * x)
        rw [Finsupp.smul_single, smul_eq_mul]
      simp only [LinearMap.comp_apply, AddMonoidAlgebra.lsingle_apply, mul_apply_eq_comp,
        Algebra.lsmul_coe, affineHomologyGroupEnd_single, hsmul1, smul_mul']

@[simp, grind =]
theorem nilHeckeActHom_single (g : P.affineWeylGroup)
    (f : FractionRing (SymmetricAlgebra R₀ Λ)) :
    nilHeckeActHom R₀ P Λ (SkewMonoidAlgebra.single g f) =
      Algebra.lsmul R₀ R₀ _ f * affineHomologyGroupEnd R₀ P Λ g := by
  simp [nilHeckeActHom, SkewMonoidAlgebra.liftNCAlgHom, SkewMonoidAlgebra.liftNCRingHom]

/-- Left `Q_0`-module structure on `K[Q^∨]` via `nilHeckeActHom`. -/
noncomputable instance instModuleSkewMonoidAlgebraHomology :
    Module (SkewMonoidAlgebra (FractionRing (SymmetricAlgebra R₀ Λ)) P.affineWeylGroup)
      (AddMonoidAlgebra (FractionRing (SymmetricAlgebra R₀ Λ)) (P.corootSpan ℤ)) :=
  Module.compHom _ (nilHeckeActHom R₀ P Λ).toRingHom

/-- Evaluation of `nilHeckeActHom` agrees with the `Q_0`-module action on `K[Q^∨]`. -/
theorem nilHeckeActHom_apply
    (X : SkewMonoidAlgebra (FractionRing (SymmetricAlgebra R₀ Λ)) P.affineWeylGroup)
    (h : AddMonoidAlgebra (FractionRing (SymmetricAlgebra R₀ Λ)) (P.corootSpan ℤ)) :
    nilHeckeActHom R₀ P Λ X h = X • h := (rfl)

/-- Scalar-tower compatibility between `R₀` and the twisted group algebra `Q_0` on `K[Q^∨]`. -/
instance instIsScalarTowerBaseSkewMonoidAlgebraHomology :
    IsScalarTower R₀ (SkewMonoidAlgebra (FractionRing (SymmetricAlgebra R₀ Λ)) P.affineWeylGroup)
      (AddMonoidAlgebra (FractionRing (SymmetricAlgebra R₀ Λ)) (P.corootSpan ℤ)) where
  smul_assoc r X h := by
    change nilHeckeActHom R₀ P Λ (r • X) h = r • nilHeckeActHom R₀ P Λ X h
    rw [map_smul, LinearMap.smul_apply]

@[simp, grind =]
theorem skewSingle_smul_homologySingle (g : P.affineWeylGroup)
    (f q : FractionRing (SymmetricAlgebra R₀ Λ)) (μ : P.corootSpan ℤ) :
    (SkewMonoidAlgebra.single g f :
        SkewMonoidAlgebra (FractionRing (SymmetricAlgebra R₀ Λ)) P.affineWeylGroup) •
      AddMonoidAlgebra.single μ q =
    AddMonoidAlgebra.single (g • μ) (f * (g • q)) := by
  rw [← nilHeckeActHom_apply, nilHeckeActHom_single, mul_apply_eq_comp,
    affineHomologyGroupEnd_single, Algebra.lsmul_coe]
  apply AddMonoidAlgebra.coeff_injective; rw [AddMonoidAlgebra.coeff_single]
  change f • Finsupp.single (g • μ) (g • q) = Finsupp.single (g • μ) (f * (g • q))
  rw [Finsupp.smul_single, smul_eq_mul]

/-- The basepoint generator `η_0 = 1 · e^0` of `K[Q^∨]`. -/
noncomputable def etaZero :
    AddMonoidAlgebra (FractionRing (SymmetricAlgebra R₀ Λ)) (P.corootSpan ℤ) :=
  AddMonoidAlgebra.single 0 1

omit [IsDomain R₀] [Algebra R₀ R] [IsScalarTower R₀ R M]
  [Module.Free R₀ Λ] [IsWeightLattice R₀ P Λ] in
/-- Explicit basis definition of `etaZero`. -/
theorem etaZero_def :
    etaZero R₀ P Λ =
      (AddMonoidAlgebra.single 0 1 :
        AddMonoidAlgebra (FractionRing (SymmetricAlgebra R₀ Λ)) (P.corootSpan ℤ)) := (rfl)

@[simp, grind =]
theorem skewSingle_smul_etaZero (g : P.affineWeylGroup)
    (f : FractionRing (SymmetricAlgebra R₀ Λ)) :
    (SkewMonoidAlgebra.single g f :
        SkewMonoidAlgebra (FractionRing (SymmetricAlgebra R₀ Λ)) P.affineWeylGroup) •
      etaZero R₀ P Λ =
    AddMonoidAlgebra.single (g • 0) f := by
  rw [etaZero_def, skewSingle_smul_homologySingle, smul_one, mul_one]

end HomologyModule

section NilHeckeGen

variable [Finite ι] [Nonempty ι] [LinearOrder R] [IsStrictOrderedRing R]
  [P.IsCrystallographic] (b : P.Base)

/-- Reflection formula for the level-zero action of `affineSimpleRefl P b a` on `rootFrac`. -/
theorem affineSimpleRefl_smul_rootFrac (a : Option b.support) (j : ι) :
    affineSimpleRefl P b a • rootFrac R₀ P Λ j =
      rootFrac R₀ P Λ j -
        (P.pairingIn ℤ j (b.affineSimpleRootIndex a) :
            FractionRing (SymmetricAlgebra R₀ Λ)) *
          rootFrac R₀ P Λ (b.affineSimpleRootIndex a) := by
  set i := b.affineSimpleRootIndex a
  have h1 : weylWeightLatticeEquiv R₀ P Λ (weylGroup.ofIdx P i) (weightRoot R₀ P Λ j) =
      weightRoot R₀ P Λ j - P.pairingIn ℤ j i • weightRoot R₀ P Λ i := by
    apply Subtype.ext
    rw [coe_weylWeightLatticeEquiv_apply, Submodule.coe_sub, AddSubgroupClass.coe_zsmul,
      coe_weightRoot, coe_weightRoot, weylGroup.ofIdx_smul, Equiv.reflection_smul,
      P.reflection_apply_root, ← P.algebraMap_pairingIn ℤ, eq_intCast, Int.cast_smul_eq_zsmul]
  rw [rootFrac_def, affineWeylGroup_smul_algebraMap_symm, rootSym_def, affineWeylGroup_smul_ι,
    affineLinearProj_affineSimpleRefl, h1, map_sub, map_zsmul, map_sub, map_zsmul,
    ← rootSym_def, ← rootSym_def, ← rootFrac_def, ← rootFrac_def, zsmul_eq_mul]

@[simp, grind =]
theorem affineSimpleRefl_smul_rootFrac_self (a : Option b.support) :
    affineSimpleRefl P b a • rootFrac R₀ P Λ (b.affineSimpleRootIndex a) =
      -rootFrac R₀ P Λ (b.affineSimpleRootIndex a) := by
  rw [affineSimpleRefl_smul_rootFrac, P.pairingIn_same]; ring

omit [IsDomain R₀] [Module.Free R₀ Λ] [P.IsCrystallographic] in
private lemma sub_weylWeightLatticeEquiv_mem_span (a : Option b.support) (m : Λ) :
    m - (weylWeightLatticeEquiv R₀ P Λ
          (affineLinearProj P (affineSimpleRefl P b a))).toLinearMap m ∈
      R₀ ∙ weightRoot R₀ P Λ (b.affineSimpleRootIndex a) := by
  obtain ⟨c, hc⟩ := IsWeightLattice.exists_coroot'_eq (R₀ := R₀) (P := P)
    (b.affineSimpleRootIndex a) m
  refine Submodule.mem_span_singleton.mpr ⟨c, Subtype.ext ?_⟩
  rw [Submodule.coe_smul, coe_weightRoot, Submodule.coe_sub, LinearEquiv.coe_coe,
    coe_weylWeightLatticeEquiv_apply, affineLinearProj_affineSimpleRefl]
  change (c • P.root (b.affineSimpleRootIndex a) : M) =
    m.1 - P.reflection (b.affineSimpleRootIndex a) m.1
  rw [P.reflection_apply, sub_sub_cancel, hc, algebraMap_smul]

/-- Integral Demazure divided-difference operator `∂_{β_a} : S →ₗ[R₀] S` attached to `a`. -/
noncomputable def affineDividedDifference (a : Option b.support) :
    SymmetricAlgebra R₀ Λ →ₗ[R₀] SymmetricAlgebra R₀ Λ :=
  SymmetricAlgebra.dividedDifference
    (weylWeightLatticeEquiv R₀ P Λ (affineLinearProj P (affineSimpleRefl P b a))).toLinearMap
    (weightRoot R₀ P Λ (b.affineSimpleRootIndex a))
    (sub_weylWeightLatticeEquiv_mem_span R₀ P Λ b a)
    (SymmetricAlgebra.isLeftRegular_ι (weightRoot_ne_zero R₀ P Λ (b.affineSimpleRootIndex a)))

omit [P.IsCrystallographic] in
@[simp, grind =]
theorem rootSym_mul_affineDividedDifference (a : Option b.support)
    (f : SymmetricAlgebra R₀ Λ) :
    rootSym R₀ P Λ (b.affineSimpleRootIndex a) * affineDividedDifference R₀ P Λ b a f =
      f - affineSimpleRefl P b a • f := by
  rw [rootSym_def, affineDividedDifference, SymmetricAlgebra.ι_mul_dividedDifference,
    ← affineWeylGroup_smul_eq_map]

omit [P.IsCrystallographic] in
theorem affineDividedDifference_eq_iff (a : Option b.support)
    {p q : SymmetricAlgebra R₀ Λ} :
    affineDividedDifference R₀ P Λ b a p = q ↔
      rootSym R₀ P Λ (b.affineSimpleRootIndex a) * q = p - affineSimpleRefl P b a • p := by
  rw [affineDividedDifference, SymmetricAlgebra.dividedDifference_eq_iff, ← rootSym_def,
    ← affineWeylGroup_smul_eq_map]

omit [P.IsCrystallographic] in
@[simp, grind =]
theorem affineDividedDifference_eq_zero_iff (a : Option b.support)
    {p : SymmetricAlgebra R₀ Λ} :
    affineDividedDifference R₀ P Λ b a p = 0 ↔ affineSimpleRefl P b a • p = p := by
  rw [affineDividedDifference, SymmetricAlgebra.dividedDifference_eq_zero_iff,
    ← affineWeylGroup_smul_eq_map]

omit [P.IsCrystallographic] in
@[simp, grind =]
theorem affineDividedDifference_algebraMap (a : Option b.support) (r : R₀) :
    affineDividedDifference R₀ P Λ b a (algebraMap R₀ (SymmetricAlgebra R₀ Λ) r) = 0 :=
  SymmetricAlgebra.dividedDifference_algebraMap r

omit [P.IsCrystallographic] in
/-- Twisted Leibniz rule for `affineDividedDifference` on `SymmetricAlgebra R₀ Λ`. -/
theorem affineDividedDifference_mul (a : Option b.support)
    (p q : SymmetricAlgebra R₀ Λ) :
    affineDividedDifference R₀ P Λ b a (p * q) =
      affineDividedDifference R₀ P Λ b a p * q +
        (affineSimpleRefl P b a • p) * affineDividedDifference R₀ P Λ b a q := by
  rw [affineDividedDifference, SymmetricAlgebra.dividedDifference_mul,
    ← affineWeylGroup_smul_eq_map]

/-- **Kostant–Kumar simple nil-Hecke generator** `A_a = β_a⁻¹ ([1] - [s_a])`. -/
noncomputable def nilHeckeGen (a : Option b.support) :
    SkewMonoidAlgebra (FractionRing (SymmetricAlgebra R₀ Λ)) P.affineWeylGroup :=
  let r := (rootFrac R₀ P Λ (b.affineSimpleRootIndex a))⁻¹
  SkewMonoidAlgebra.single 1 r - SkewMonoidAlgebra.single (affineSimpleRefl P b a) r

omit [P.IsCrystallographic] in
/-- Explicit difference formula for `nilHeckeGen`. -/
theorem nilHeckeGen_def (a : Option b.support) :
    nilHeckeGen R₀ P Λ b a =
      SkewMonoidAlgebra.single 1 (rootFrac R₀ P Λ (b.affineSimpleRootIndex a))⁻¹ -
        SkewMonoidAlgebra.single (affineSimpleRefl P b a)
          (rootFrac R₀ P Λ (b.affineSimpleRootIndex a))⁻¹ := (rfl)

omit [P.IsCrystallographic] in
/-- Action of `nilHeckeGen` on a basis element `AddMonoidAlgebra.single μ q` of `K[Q^∨]`. -/
theorem nilHeckeGen_smul_homologySingle (a : Option b.support) (μ : P.corootSpan ℤ)
    (q : FractionRing (SymmetricAlgebra R₀ Λ)) :
    nilHeckeGen R₀ P Λ b a • AddMonoidAlgebra.single μ q =
      AddMonoidAlgebra.single μ ((rootFrac R₀ P Λ (b.affineSimpleRootIndex a))⁻¹ * q) -
        AddMonoidAlgebra.single (affineSimpleRefl P b a • μ)
          ((rootFrac R₀ P Λ (b.affineSimpleRootIndex a))⁻¹ * (affineSimpleRefl P b a • q)) := by
  rw [nilHeckeGen_def, sub_smul, skewSingle_smul_homologySingle,
    skewSingle_smul_homologySingle, one_smul, one_smul]

omit [P.IsCrystallographic] in
/-- Action of `nilHeckeGen` on the basepoint class `etaZero`. -/
theorem nilHeckeGen_smul_etaZero (a : Option b.support) :
    nilHeckeGen R₀ P Λ b a • etaZero R₀ P Λ =
      AddMonoidAlgebra.single 0 (rootFrac R₀ P Λ (b.affineSimpleRootIndex a))⁻¹ -
        AddMonoidAlgebra.single (affineSimpleRefl P b a • 0)
          (rootFrac R₀ P Λ (b.affineSimpleRootIndex a))⁻¹ := by
  rw [nilHeckeGen_def, sub_smul, skewSingle_smul_etaZero, skewSingle_smul_etaZero, one_smul]

omit [P.IsCrystallographic] in
@[simp, grind =]
theorem nilHeckeGen_some_smul_etaZero (i : b.support) :
    nilHeckeGen R₀ P Λ b (some i) • etaZero R₀ P Λ = 0 := by
  rw [nilHeckeGen_smul_etaZero, affineSimpleRefl_some_smul_zero, sub_self]

/-- **Quadratic nilpotency `A_a² = 0`** of every simple nil-Hecke generator. -/
@[simp, grind =]
theorem nilHeckeGen_mul_self (a : Option b.support) :
    nilHeckeGen R₀ P Λ b a * nilHeckeGen R₀ P Λ b a = 0 := by
  rw [nilHeckeGen_def]
  set r := (rootFrac R₀ P Λ (b.affineSimpleRootIndex a))⁻¹
  have hr : affineSimpleRefl P b a • r = -r := by simp [r]
  rw [sub_mul, mul_sub, mul_sub, SkewMonoidAlgebra.single_mul_single,
    SkewMonoidAlgebra.single_mul_single, SkewMonoidAlgebra.single_mul_single,
    SkewMonoidAlgebra.single_mul_single]
  simp only [one_mul, mul_one, one_smul, affineSimpleRefl_mul_self, hr, mul_neg,
    SkewMonoidAlgebra.single_neg]
  abel

omit [P.IsCrystallographic] in
/-- **Reflection-generator relation** `[s_a] = [1] - β_a • A_a` in `Q_0`. -/
theorem single_affineSimpleRefl_eq (a : Option b.support) :
    SkewMonoidAlgebra.single (affineSimpleRefl P b a)
      (1 : FractionRing (SymmetricAlgebra R₀ Λ)) =
      1 - rootFrac R₀ P Λ (b.affineSimpleRootIndex a) • nilHeckeGen R₀ P Λ b a := by
  rw [nilHeckeGen_def, smul_sub, SkewMonoidAlgebra.smul_single, SkewMonoidAlgebra.smul_single]
  simp only [smul_eq_mul, mul_inv_cancel₀ (rootFrac_ne_zero R₀ P Λ (b.affineSimpleRootIndex a))]
  change SkewMonoidAlgebra.single (affineSimpleRefl P b a) 1 =
    SkewMonoidAlgebra.single 1 1 -
      (SkewMonoidAlgebra.single 1 1 - SkewMonoidAlgebra.single (affineSimpleRefl P b a) 1)
  abel

omit [P.IsCrystallographic] in
/-- **Leibniz commutation relation in `Q_0`** preserving `S = SymmetricAlgebra R₀ Λ`:
`A_a * [f] = [s_a(f)] * A_a + [∂_{β_a}(f)]`. -/
theorem nilHeckeGen_mul_scalar (a : Option b.support) (f : SymmetricAlgebra R₀ Λ) :
    let φ := algebraMap (SymmetricAlgebra R₀ Λ) (FractionRing (SymmetricAlgebra R₀ Λ))
    nilHeckeGen R₀ P Λ b a * SkewMonoidAlgebra.single 1 (φ f) =
      SkewMonoidAlgebra.single 1 (φ (affineSimpleRefl P b a • f)) * nilHeckeGen R₀ P Λ b a +
        SkewMonoidAlgebra.single 1 (φ (affineDividedDifference R₀ P Λ b a f)) := by
  intro φ; rw [nilHeckeGen_def]
  set β := rootFrac R₀ P Λ (b.affineSimpleRootIndex a)
  have hβ : β ≠ 0 := rootFrac_ne_zero R₀ P Λ (b.affineSimpleRootIndex a)
  have hdiv :
      φ (affineDividedDifference R₀ P Λ b a f) = β⁻¹ * (φ f - affineSimpleRefl P b a • φ f) := by
    have hm := congrArg φ (rootSym_mul_affineDividedDifference R₀ P Λ b a f)
    rw [map_mul, map_sub, ← rootFrac_def, ← affineWeylGroup_smul_algebraMap_symm] at hm
    change β * φ (affineDividedDifference R₀ P Λ b a f) = φ f - affineSimpleRefl P b a • φ f at hm
    rw [← hm, inv_mul_cancel_left₀ hβ]
  rw [← affineWeylGroup_smul_algebraMap_symm, hdiv, sub_mul, mul_sub,
    SkewMonoidAlgebra.single_mul_single, SkewMonoidAlgebra.single_mul_single,
    SkewMonoidAlgebra.single_mul_single, SkewMonoidAlgebra.single_mul_single]
  simp only [one_mul, mul_one, one_smul]
  rw [show β⁻¹ * φ f =
      affineSimpleRefl P b a • φ f * β⁻¹ + β⁻¹ * (φ f - affineSimpleRefl P b a • φ f) by ring,
    mul_comm β⁻¹ (affineSimpleRefl P b a • φ f), SkewMonoidAlgebra.single_add]; abel

/-- Ordered nil-Hecke operator product `A_ω = A_{a_1} ⋯ A_{a_r}` along `ω`. -/
noncomputable def nilHeckeWordProd (ω : List (Option b.support)) :
    SkewMonoidAlgebra (FractionRing (SymmetricAlgebra R₀ Λ)) P.affineWeylGroup :=
  (ω.map (nilHeckeGen R₀ P Λ b)).prod

omit [P.IsCrystallographic] in
/-- Explicit list-product formula for `nilHeckeWordProd`. -/
theorem nilHeckeWordProd_def (ω : List (Option b.support)) :
    nilHeckeWordProd R₀ P Λ b ω = (ω.map (nilHeckeGen R₀ P Λ b)).prod := (rfl)

omit [P.IsCrystallographic] in
@[simp, grind =]
theorem nilHeckeWordProd_nil : nilHeckeWordProd R₀ P Λ b [] = 1 := by simp [nilHeckeWordProd_def]

omit [P.IsCrystallographic] in
@[simp, grind =]
theorem nilHeckeWordProd_cons (a : Option b.support) (ω : List (Option b.support)) :
    nilHeckeWordProd R₀ P Λ b (a :: ω) =
      nilHeckeGen R₀ P Λ b a * nilHeckeWordProd R₀ P Λ b ω := by simp [nilHeckeWordProd_def]

omit [P.IsCrystallographic] in
/-- On a singleton word `[a]`, `nilHeckeWordProd` evaluates to `nilHeckeGen R₀ P Λ b a`. -/
theorem nilHeckeWordProd_singleton (a : Option b.support) :
    nilHeckeWordProd R₀ P Λ b [a] = nilHeckeGen R₀ P Λ b a := by simp [nilHeckeWordProd_def]

omit [P.IsCrystallographic] in
@[simp, grind =]
theorem nilHeckeWordProd_append (ω₁ ω₂ : List (Option b.support)) :
    nilHeckeWordProd R₀ P Λ b (ω₁ ++ ω₂) =
      nilHeckeWordProd R₀ P Λ b ω₁ * nilHeckeWordProd R₀ P Λ b ω₂ := by simp [nilHeckeWordProd_def]

section SubwordLocalization

/-- Subword product `g_ℓ(ε) = s_{a_1}^{ε_1} ⋯ s_{a_ℓ}^{ε_ℓ} ∈ P.affineWeylGroup`. -/
noncomputable def affineSubwordProd :
    (ω : List (Option b.support)) → (Fin ω.length → Bool) → P.affineWeylGroup
  | [], _ => 1
  | a :: ω, ε =>
    (if ε 0 then affineSimpleRefl P b a else 1) * affineSubwordProd ω (fun k ↦ ε k.succ)

omit [CommRing R₀] [IsDomain R₀] [Algebra R₀ R] [Module R₀ M] [IsScalarTower R₀ R M]
  [Module.Free R₀ Λ] [IsWeightLattice R₀ P Λ] [P.IsCrystallographic] in
@[simp, grind =]
theorem affineSubwordProd_nil (ε : Fin ([] : List (Option b.support)).length → Bool) :
    affineSubwordProd P b [] ε = 1 := (rfl)

omit [CommRing R₀] [IsDomain R₀] [Algebra R₀ R] [Module R₀ M] [IsScalarTower R₀ R M]
  [Module.Free R₀ Λ] [IsWeightLattice R₀ P Λ] [P.IsCrystallographic] in
@[simp, grind =]
theorem affineSubwordProd_cons (a : Option b.support) (ω : List (Option b.support))
    (ε : Fin (a :: ω).length → Bool) :
    affineSubwordProd P b (a :: ω) ε =
      (if ε 0 then affineSimpleRefl P b a else 1) * affineSubwordProd P b ω (fun k ↦ ε k.succ) :=
  (rfl)

/-- Prefix subword product `g_j(ε) = s_{a_1}^{ε_1} ⋯ s_{a_j}^{ε_j} ∈ P.affineWeylGroup`. -/
noncomputable def affineSubwordPrefixProd :
    (ω : List (Option b.support)) → (Fin ω.length → Bool) → ℕ → P.affineWeylGroup
  | [], _, _ => 1
  | _, _, 0 => 1
  | a :: ω, ε, j + 1 =>
    (if ε 0 then affineSimpleRefl P b a else 1) * affineSubwordPrefixProd ω (fun k ↦ ε k.succ) j

omit [CommRing R₀] [IsDomain R₀] [Algebra R₀ R] [Module R₀ M] [IsScalarTower R₀ R M]
  [Module.Free R₀ Λ] [IsWeightLattice R₀ P Λ] [P.IsCrystallographic] in
@[simp, grind =]
theorem affineSubwordPrefixProd_nil (ε : Fin ([] : List (Option b.support)).length → Bool)
    (j : ℕ) : affineSubwordPrefixProd P b [] ε j = 1 := (rfl)

omit [CommRing R₀] [IsDomain R₀] [Algebra R₀ R] [Module R₀ M] [IsScalarTower R₀ R M]
  [Module.Free R₀ Λ] [IsWeightLattice R₀ P Λ] [P.IsCrystallographic] in
@[simp, grind =]
theorem affineSubwordPrefixProd_zero (ω : List (Option b.support)) (ε : Fin ω.length → Bool) :
    affineSubwordPrefixProd P b ω ε 0 = 1 := by cases ω <;> rfl

omit [CommRing R₀] [IsDomain R₀] [Algebra R₀ R] [Module R₀ M] [IsScalarTower R₀ R M]
  [Module.Free R₀ Λ] [IsWeightLattice R₀ P Λ] [P.IsCrystallographic] in
@[simp, grind =]
theorem affineSubwordPrefixProd_cons_succ (a : Option b.support) (ω : List (Option b.support))
    (ε : Fin (a :: ω).length → Bool) (j : ℕ) :
    affineSubwordPrefixProd P b (a :: ω) ε (j + 1) =
      (if ε 0 then affineSimpleRefl P b a else 1) *
        affineSubwordPrefixProd P b ω (fun k ↦ ε k.succ) j := (rfl)

/-- The `k`-th rational root factor `(g_k(ε) • ((-1)^{ε_k} β_{ω[k]}))⁻¹` in the Kostant–Kumar
subword localization formula. -/
noncomputable def affineSubwordFactor (ω : List (Option b.support))
    (ε : Fin ω.length → Bool) (k : Fin ω.length) :
    FractionRing (SymmetricAlgebra R₀ Λ) :=
  (affineSubwordPrefixProd P b ω ε k.1 •
    (if ε k then -rootFrac R₀ P Λ (b.affineSimpleRootIndex ω[k])
     else rootFrac R₀ P Λ (b.affineSimpleRootIndex ω[k])))⁻¹

omit [P.IsCrystallographic] in
/-- Explicit formula for `affineSubwordFactor`. -/
theorem affineSubwordFactor_def (ω : List (Option b.support))
    (ε : Fin ω.length → Bool) (k : Fin ω.length) :
    affineSubwordFactor R₀ P Λ b ω ε k =
      (affineSubwordPrefixProd P b ω ε k.1 •
        (if ε k then -rootFrac R₀ P Λ (b.affineSimpleRootIndex ω[k])
         else rootFrac R₀ P Λ (b.affineSimpleRootIndex ω[k])))⁻¹ := (rfl)

omit [P.IsCrystallographic] in
/-- Every rational root factor `affineSubwordFactor` in a subword expansion is nonzero. -/
theorem affineSubwordFactor_ne_zero (ω : List (Option b.support))
    (ε : Fin ω.length → Bool) (k : Fin ω.length) :
    affineSubwordFactor R₀ P Λ b ω ε k ≠ 0 := by
  rw [affineSubwordFactor_def]
  apply inv_ne_zero
  cases ε k
  · simpa using smul_rootFrac_ne_zero R₀ P Λ (affineSubwordPrefixProd P b ω ε k.1)
      (b.affineSimpleRootIndex ω[k])
  · simpa [smul_neg] using smul_rootFrac_ne_zero R₀ P Λ (affineSubwordPrefixProd P b ω ε k.1)
      (b.affineSimpleRootIndex ω[k])

omit [P.IsCrystallographic] in
/-- **Subword expansion of `A_ω` in `Q_0`**. -/
theorem nilHeckeWordProd_eq_sum_subword (ω : List (Option b.support)) :
    nilHeckeWordProd R₀ P Λ b ω =
      ∑ ε : Fin ω.length → Bool,
        SkewMonoidAlgebra.single (affineSubwordProd P b ω ε)
          (∏ k : Fin ω.length, affineSubwordFactor R₀ P Λ b ω ε k) := by
  induction ω with
  | nil =>
    rw [nilHeckeWordProd_nil]
    have hU : Unique (Fin 0 → Bool) := Pi.uniqueOfIsEmpty _
    rw [Fintype.sum_unique]; simp
  | cons a ω ih =>
    rw [nilHeckeWordProd_cons, ih]
    let r := (rootFrac R₀ P Λ (b.affineSimpleRootIndex a))⁻¹
    have hgen : nilHeckeGen R₀ P Λ b a =
        ∑ e : Bool, SkewMonoidAlgebra.single
          (if e then affineSimpleRefl P b a else 1) (if e then -r else r) := by
      rw [Fintype.sum_bool, nilHeckeGen_def, sub_eq_add_neg, ← SkewMonoidAlgebra.single_neg,
        add_comm]
      simp [r]
    rw [hgen, Finset.sum_mul]; simp_rw [Finset.mul_sum, SkewMonoidAlgebra.single_mul_single]
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (ω.length + 1) ↦ Bool) _ _ ?_
    rintro ⟨e, τ⟩
    let ε : Fin (ω.length + 1) → Bool := Fin.cons e τ
    have hε0 : ε 0 = e := @Fin.cons_zero _ (fun _ ↦ Bool) e τ
    have htail : (fun k : Fin ω.length ↦ ε k.succ) = τ := funext fun k ↦ by simp [ε]
    have h0 : affineSubwordFactor R₀ P Λ b (a :: ω) ε 0 = if e then -r else r := by
      simp only [affineSubwordFactor_def, Fin.val_zero, affineSubwordPrefixProd_zero, one_smul, hε0]
      cases e <;> simp [r]
    have hsucc (j : Fin ω.length) :
        affineSubwordFactor R₀ P Λ b (a :: ω) ε j.succ =
          (if e then affineSimpleRefl P b a else 1) • affineSubwordFactor R₀ P Λ b ω τ j := by
      have hεs : ε j.succ = τ j := @Fin.cons_succ _ (fun _ ↦ Bool) e τ j
      rw [affineSubwordFactor_def, Fin.val_succ, affineSubwordPrefixProd_cons_succ, htail, hε0,
        hεs, mul_smul, ← affineWeylGroup_smul_inv]; rfl
    have hsmul_prod :
        (if e then affineSimpleRefl P b a else 1) •
            ∏ j : Fin ω.length, affineSubwordFactor R₀ P Λ b ω τ j =
          ∏ j : Fin ω.length,
            (if e then affineSimpleRefl P b a else 1) • affineSubwordFactor R₀ P Λ b ω τ j :=
      map_prod (MulSemiringAction.toRingHom P.affineWeylGroup
        (FractionRing (SymmetricAlgebra R₀ Λ)) _) _ _
    have hg : (if e then affineSimpleRefl P b a else 1) * affineSubwordProd P b ω τ =
        affineSubwordProd P b (a :: ω) ε := by
      rw [affineSubwordProd_cons, hε0, htail]
    have hf : (if e then -r else r) *
        ((if e then affineSimpleRefl P b a else 1) •
          ∏ j : Fin ω.length, affineSubwordFactor R₀ P Λ b ω τ j) =
        ∏ k : Fin (ω.length + 1), affineSubwordFactor R₀ P Λ b (a :: ω) ε k := by
      rw [Fin.prod_univ_succ, h0, hsmul_prod]
      exact congrArg _ (Finset.prod_congr rfl fun j _ ↦ (hsucc j).symm)
    change SkewMonoidAlgebra.single _ _ =
      SkewMonoidAlgebra.single (affineSubwordProd P b (a :: ω) ε)
        (∏ k : Fin (ω.length + 1), affineSubwordFactor R₀ P Λ b (a :: ω) ε k)
    rw [hg, hf]

omit [P.IsCrystallographic] in
/-- **Kostant–Kumar subword localization formula on `K[Q^∨]`**. -/
theorem nilHeckeWordProd_smul_etaZero (ω : List (Option b.support)) :
    nilHeckeWordProd R₀ P Λ b ω • etaZero R₀ P Λ =
      ∑ ε : Fin ω.length → Bool,
        AddMonoidAlgebra.single (affineSubwordProd P b ω ε • 0)
          (∏ k : Fin ω.length, affineSubwordFactor R₀ P Λ b ω ε k) := by
  rw [nilHeckeWordProd_eq_sum_subword, ← nilHeckeActHom_apply, map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun ε _ ↦ skewSingle_smul_etaZero R₀ P Λ _ _

end SubwordLocalization

end NilHeckeGen

end ActionsAndGenerators

end WeightLatticeAndNilHecke

/-! ### 3. Concrete rank-two rational witness (`A_2`) -/

section RationalA2Witness

/-- Positive and negative witnesses for `IsWeightLattice` on the rational `A_2` root system. -/
theorem a2_isWeightLattice_witness :
    let ht : (DynkinType.A 2).Valid := by decide
    let P₂ := (DynkinType.A 2).rationalRootSystem ht
    IsWeightLattice ℤ P₂ (P₂.rootSpan ℤ) ∧
      ¬IsWeightLattice ℤ P₂ (⊥ : Submodule ℤ (Fin (DynkinType.A 2).rank → ℚ)) := by
  intro ht P₂; refine ⟨inferInstance, fun h ↦ P₂.ne_zero ⟨0, by decide⟩ <| (Submodule.mem_bot ℤ).mp
    (@IsWeightLattice.root_mem ℤ _ ℚ _ _ _ _ _ _ _ _ _ _ _ P₂ ⊥ h ⟨0, by decide⟩)⟩

end RationalA2Witness

end RootPairing.AffineNilHecke
