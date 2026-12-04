module

public import PaperLib.LinearAlgebra.RootSystem.WeightLattice
public import Mathlib.RepresentationTheory.Character
public import TauCeti.LinearAlgebra.RootSystem.Coxeter.Presentation

import PaperLib.LinearAlgebra.RootSystem.ParabolicWeyl
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RingTheory.Invariant.Basic
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import TauCeti.LinearAlgebra.RootSystem.DominantCone
import TauCeti.LinearAlgebra.RootSystem.Weyl.Dihedral
import TauCeti.LinearAlgebra.RootSystem.Weyl.DominantIntegral
import TauCeti.LinearAlgebra.Trace.AlgHom
import TauCeti.RepresentationTheory.Induction.Permutation
import TauCeti.RepresentationTheory.Semisimple

/-!
# Exponential Invariants, Bourbaki's Polynomiality Theorem, and Steinberg's Basis

Develops the Weyl-group exponential algebra `AddMonoidAlgebra k P.weightLattice`, its invariant
subalgebra `P.weylExpInvariants k`, the orbit-sum `k`-basis `b.expOrbitSumBasis k`, Bourbaki's
polynomial-algebra isomorphism `b.mvPolynomialEquivWeylExpInvariants k` (with normalized-average
variant and Krull dimension corollary), Steinberg's unique decomposition and `k[Λ_W]^W`-basis
`b.steinbergBasis k`, and the exponential coinvariant regular representation theorem
`b.nonempty_equiv_expCoinvariantRep_leftRegular` (with concrete `A₂` witness).

## Main declarations

* Action and invariants: `RootPairing.weylWeightLatticeAction`, `RootPairing.coe_weylGroup_smul`,
  `RootPairing.weylWeightLatticeEquiv`, `RootPairing.weylExpAlgEquiv`, `RootPairing.weylExpRep`,
  `RootPairing.weylExpInvariants`, `RootPairing.weylExpOverInvariants`,
  `RootPairing.isIntegral_addMonoidAlgebra_weightLattice`, `RootPairing.expAugmentation`.
* Orbit sums and basis: `RootPairing.weylWeightLatticeOrbit`, `RootPairing.expOrbitSum`,
  `RootPairing.avgExpOrbitSum`, `RootPairing.avgExpOrbitSum_def`,
  `RootPairing.avgExpOrbitSum_eq_inv_card_weylGroup_smul`,
  `RootPairing.avgExpOrbitSum_eq_inv_card_smul_expOrbitSum`, `RootPairing.Base.expOrbitSumBasis`.
* Bourbaki's theorem: `RootPairing.Base.mvPolynomialEquivWeylExpInvariants`,
  `RootPairing.Base.mvPolynomialEquivWeylExpInvariantsAvg`,
  `RootPairing.Base.ringKrullDim_weylExpInvariants`.
* Steinberg's theorem: `RootPairing.Base.stabilizer_eq_parabolic_of_isDominantIntegral`,
  `RootPairing.Base.steinbergDominantWeight`, `RootPairing.Base.steinbergExpWeight`,
  `RootPairing.Base.existsUnique_steinberg_decomp`, `RootPairing.Base.steinbergBasis`,
  `RootPairing.Base.free_addMonoidAlgebra_weightLattice_over_invariants`,
  `RootPairing.Base.finite_addMonoidAlgebra_weightLattice_over_invariants`,
  `RootPairing.Base.finrank_addMonoidAlgebra_weightLattice_over_invariants`.
* Exponential coinvariants: `RootPairing.expCoinvariantIdeal`,
  `RootPairing.map_weylExpAlgEquiv_expCoinvariantIdeal`, `RootPairing.expCoinvariantRep`,
  `RootPairing.Base.expCoinvariantBasis`, `RootPairing.Base.finrank_expCoinvariant`,
  `RootPairing.Base.trace_weylExpOverInvariants_eq_zero`,
  `RootPairing.Base.trace_expCoinvariantRep`, `RootPairing.Base.character_expCoinvariantRep`,
  `RootPairing.Base.nonempty_equiv_expCoinvariantRep_leftRegular`.
* Witness: `RootPairing.exponentialInvariant_witness_A_two`.
-/

public section

open Module Submodule

namespace RootPairing

/-! ### 1. Weyl-group action on the weight lattice and its group algebra -/

section ActionAndInvariants

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N)

/-- The Weyl group `P.weylGroup` acts on `P.weightLattice` by restricting its linear action on
`M`. -/
noncomputable instance weylWeightLatticeAction :
    DistribMulAction P.weylGroup P.weightLattice where
  smul w x := ⟨w • (x : M), P.weylGroup_smul_mem_weightLattice w x.2⟩
  one_smul x := Subtype.ext (one_smul _ (x : M))
  mul_smul v w x := Subtype.ext (mul_smul v w (x : M))
  smul_zero w := Subtype.ext (smul_zero w)
  smul_add w x y := Subtype.ext (smul_add w (x : M) (y : M))
@[simp, grind =] theorem coe_weylGroup_smul (w : P.weylGroup) (x : P.weightLattice) :
    ((w • x : P.weightLattice) : M) = w • (x : M) := (rfl)

/-- The Weyl-group action on `P.weightLattice` as a homomorphism into `ℤ`-linear automorphisms. -/
noncomputable def weylWeightLatticeEquiv :
    P.weylGroup →* (P.weightLattice ≃ₗ[ℤ] P.weightLattice) where
  toFun w :=
    { toFun := fun x ↦ w • x
      invFun := fun x ↦ w⁻¹ • x
      left_inv := inv_smul_smul w
      right_inv := smul_inv_smul w
      map_add' := smul_add w
      map_smul' := fun n x ↦ by
        simp only [RingHom.id_apply]
        exact (DistribMulAction.toAddEquiv P.weightLattice w).toAddMonoidHom.map_zsmul n x }
  map_one' := LinearEquiv.ext fun x ↦ by
    change (1 : P.weylGroup) • x = x; exact one_smul P.weylGroup x
  map_mul' v w := LinearEquiv.ext fun x ↦ by
    change (v * w) • x = v • (w • x); exact mul_smul v w x
lemma weylWeightLatticeEquiv_def (w : P.weylGroup) (x : P.weightLattice) :
    P.weylWeightLatticeEquiv w x = w • x := (rfl)
@[simp, grind =] theorem weylWeightLatticeEquiv_apply (w : P.weylGroup) (x : P.weightLattice) :
    P.weylWeightLatticeEquiv w x = w • x := (rfl)
@[simp, grind =] theorem weylWeightLatticeEquiv_symm_apply (w : P.weylGroup) (x : P.weightLattice) :
    (P.weylWeightLatticeEquiv w).symm x = w⁻¹ • x := (rfl)

/-- The `k`-algebra automorphism of `AddMonoidAlgebra k P.weightLattice` induced by
`w : P.weylGroup`, sending `single x r` to `single (w • x) r`. -/
noncomputable def weylExpAlgEquiv (k : Type*) [CommSemiring k] (w : P.weylGroup) :
    AddMonoidAlgebra k P.weightLattice ≃ₐ[k] AddMonoidAlgebra k P.weightLattice :=
  AddMonoidAlgebra.domCongr k k (P.weylWeightLatticeEquiv w).toAddEquiv
lemma weylExpAlgEquiv_def (k : Type*) [CommSemiring k] (w : P.weylGroup) :
    P.weylExpAlgEquiv k w =
      AddMonoidAlgebra.domCongr k k (P.weylWeightLatticeEquiv w).toAddEquiv := (rfl)
@[simp, grind =] theorem weylExpAlgEquiv_single (k : Type*) [CommSemiring k] (w : P.weylGroup)
    (x : P.weightLattice) (r : k) :
    P.weylExpAlgEquiv k w (AddMonoidAlgebra.single x r) = AddMonoidAlgebra.single (w • x) r := by
  simp [weylExpAlgEquiv_def]
@[simp, grind =] theorem coeff_weylExpAlgEquiv (k : Type*) [CommSemiring k] (w : P.weylGroup)
    (f : AddMonoidAlgebra k P.weightLattice) (x : P.weightLattice) :
    (P.weylExpAlgEquiv k w f).coeff x = f.coeff (w⁻¹ • x) := by simp [weylExpAlgEquiv_def]
@[simp] theorem weylExpAlgEquiv_one (k : Type*) [CommSemiring k] :
    P.weylExpAlgEquiv k 1 = AlgEquiv.refl := by ext f x; simp
@[simp] theorem weylExpAlgEquiv_mul (k : Type*) [CommSemiring k] (v w : P.weylGroup)
    (f : AddMonoidAlgebra k P.weightLattice) :
    P.weylExpAlgEquiv k (v * w) f = P.weylExpAlgEquiv k v (P.weylExpAlgEquiv k w f) :=
  AddMonoidAlgebra.ext <| Finsupp.ext fun x ↦ by simp [mul_inv_rev, mul_smul]
@[simp] theorem weylExpAlgEquiv_symm (k : Type*) [CommSemiring k] (w : P.weylGroup) :
    (P.weylExpAlgEquiv k w).symm = P.weylExpAlgEquiv k w⁻¹ := by
  ext f x
  rw [weylExpAlgEquiv_def, AddMonoidAlgebra.domCongr_symm, AddMonoidAlgebra.coeff_domCongr,
    AddEquiv.symm_symm, coeff_weylExpAlgEquiv, inv_inv]
  exact congrArg f.coeff (P.weylWeightLatticeEquiv_apply w x)

/-- The Weyl-group representation on `AddMonoidAlgebra k P.weightLattice`. -/
noncomputable def weylExpRep (k : Type*) [CommSemiring k] :
    Representation k P.weylGroup (AddMonoidAlgebra k P.weightLattice) where
  toFun w := (P.weylExpAlgEquiv k w).toLinearMap
  map_one' := LinearMap.ext fun _ ↦ by simp
  map_mul' _ _ := LinearMap.ext fun _ ↦ by simp
lemma weylExpRep_def (k : Type*) [CommSemiring k] (w : P.weylGroup) :
    P.weylExpRep k w = (P.weylExpAlgEquiv k w).toLinearMap := (rfl)
@[simp, grind =] theorem weylExpRep_apply (k : Type*) [CommSemiring k] (w : P.weylGroup)
    (f : AddMonoidAlgebra k P.weightLattice) :
    P.weylExpRep k w f = P.weylExpAlgEquiv k w f := (rfl)

/-- The **Weyl-invariant subalgebra** `k[Λ_W(P)]^W` of `AddMonoidAlgebra k P.weightLattice`. -/
noncomputable def weylExpInvariants (k : Type*) [CommSemiring k] :
    Subalgebra k (AddMonoidAlgebra k P.weightLattice) where
  carrier := {f | ∀ w : P.weylGroup, P.weylExpAlgEquiv k w f = f}
  mul_mem' {f g} hf hg w := by rw [map_mul, hf w, hg w]
  one_mem' _ := map_one _
  add_mem' {f g} hf hg w := by rw [map_add, hf w, hg w]
  zero_mem' _ := map_zero _
  algebraMap_mem' r w := (P.weylExpAlgEquiv k w).commutes r
lemma weylExpInvariants_def (k : Type*) [CommSemiring k] :
    (P.weylExpInvariants k : Set (AddMonoidAlgebra k P.weightLattice)) =
      {f | ∀ w : P.weylGroup, P.weylExpAlgEquiv k w f = f} := (rfl)
@[simp, grind =] theorem mem_weylExpInvariants_iff (k : Type*) [CommSemiring k]
    {f : AddMonoidAlgebra k P.weightLattice} :
    f ∈ P.weylExpInvariants k ↔ ∀ w : P.weylGroup, P.weylExpAlgEquiv k w f = f := Iff.rfl

/-- An element of `AddMonoidAlgebra k P.weightLattice` is Weyl-invariant iff its coefficients are
constant along every Weyl orbit in `P.weightLattice`. -/
theorem mem_weylExpInvariants_iff_coeff (k : Type*) [CommSemiring k]
    {f : AddMonoidAlgebra k P.weightLattice} :
    f ∈ P.weylExpInvariants k ↔
      ∀ (w : P.weylGroup) (x : P.weightLattice), f.coeff (w • x) = f.coeff x := by
  refine ⟨fun hf w x ↦ ?_, fun hf w ↦ AddMonoidAlgebra.ext <| Finsupp.ext fun x ↦ ?_⟩
  · have h := congrArg (fun g : AddMonoidAlgebra k P.weightLattice ↦ g.coeff (w • x)) (hf w)
    simpa using h.symm
  · rw [coeff_weylExpAlgEquiv, hf w⁻¹ x]

/-- The Weyl-group action on `AddMonoidAlgebra k P.weightLattice` viewed as a representation over
the invariant subalgebra `P.weylExpInvariants k`. -/
noncomputable def weylExpOverInvariants (k : Type*) [CommSemiring k] :
    Representation (P.weylExpInvariants k) P.weylGroup (AddMonoidAlgebra k P.weightLattice) where
  toFun w :=
    { toFun := P.weylExpAlgEquiv k w
      map_add' := map_add _
      map_smul' := fun a f ↦ by
        simp only [Subalgebra.smul_def, smul_eq_mul, RingHom.id_apply, map_mul,
          (P.mem_weylExpInvariants_iff k).mp a.2 w] }
  map_one' := LinearMap.ext fun _ ↦ by simp
  map_mul' _ _ := LinearMap.ext fun _ ↦ by simp
@[simp, grind =] theorem weylExpOverInvariants_apply (k : Type*) [CommSemiring k] (w : P.weylGroup)
    (f : AddMonoidAlgebra k P.weightLattice) :
    P.weylExpOverInvariants k w f = P.weylExpAlgEquiv k w f := (rfl)
private noncomputable abbrev weylExpMulSemiringAction (k : Type*) [CommSemiring k] :
    MulSemiringAction P.weylGroup (AddMonoidAlgebra k P.weightLattice) where
  smul w f := P.weylExpAlgEquiv k w f
  one_smul f := by change P.weylExpAlgEquiv k 1 f = f; rw [P.weylExpAlgEquiv_one]; rfl
  mul_smul v w f := P.weylExpAlgEquiv_mul k v w f
  smul_zero w := map_zero _
  smul_add w := map_add _
  smul_one w := map_one _
  smul_mul w := map_mul _

/-- When `P.weylGroup` is finite, `AddMonoidAlgebra k P.weightLattice` is integral over its
Weyl-invariant subalgebra `P.weylExpInvariants k`. -/
theorem isIntegral_addMonoidAlgebra_weightLattice (k : Type*) [CommRing k] [Finite P.weylGroup] :
    Algebra.IsIntegral (P.weylExpInvariants k) (AddMonoidAlgebra k P.weightLattice) := by
  let _ := P.weylExpMulSemiringAction k
  have _ : SMulCommClass P.weylGroup k (AddMonoidAlgebra k P.weightLattice) :=
    ⟨fun w r f ↦ map_smul (P.weylExpAlgEquiv k w) r f⟩
  have hfix : P.weylExpInvariants k =
      FixedPoints.subalgebra k (AddMonoidAlgebra k P.weightLattice) P.weylGroup := rfl
  rw [hfix]; exact Algebra.IsInvariant.isIntegral _ _ P.weylGroup

/-- The **augmentation homomorphism** `ε₁ : k[Λ_W(P)]^W →ₐ[k] k` evaluating every `e^x` at `1`. -/
noncomputable def expAugmentation (k : Type*) [CommSemiring k] :
    P.weylExpInvariants k →ₐ[k] k :=
  (AddMonoidAlgebra.lift k k P.weightLattice 1).comp (P.weylExpInvariants k).val
@[simp] theorem expAugmentation_apply (k : Type*) [CommSemiring k] (a : P.weylExpInvariants k) :
    P.expAugmentation k a = a.1.coeff.sum fun _ r ↦ r := by
  change AddMonoidAlgebra.lift k k P.weightLattice 1 a.1 = _
  rw [AddMonoidAlgebra.lift_apply]; simp

/-- The **exponential coinvariant ideal** `I_ε = (ker ε) · k[Λ_W(P)]` attached to
`ε : P.weylExpInvariants k →ₐ[k] k`. -/
noncomputable def expCoinvariantIdeal {k : Type*} [CommRing k]
    (ε : P.weylExpInvariants k →ₐ[k] k) : Ideal (AddMonoidAlgebra k P.weightLattice) :=
  Ideal.map (P.weylExpInvariants k).val.toRingHom (RingHom.ker ε.toRingHom)
lemma expCoinvariantIdeal_def {k : Type*} [CommRing k] (ε : P.weylExpInvariants k →ₐ[k] k) :
    P.expCoinvariantIdeal ε =
      Ideal.map (P.weylExpInvariants k).val.toRingHom (RingHom.ker ε.toRingHom) := (rfl)

/-- Every Weyl-group automorphism `P.weylExpAlgEquiv k w` preserves `P.expCoinvariantIdeal ε`. -/
theorem map_weylExpAlgEquiv_expCoinvariantIdeal {k : Type*} [CommRing k]
    (ε : P.weylExpInvariants k →ₐ[k] k) (w : P.weylGroup) :
    (P.expCoinvariantIdeal ε).map (P.weylExpAlgEquiv k w).toRingHom =
      P.expCoinvariantIdeal ε := by
  rw [expCoinvariantIdeal_def, Ideal.map_map]; congr 1
  exact RingHom.ext fun a ↦ (P.mem_weylExpInvariants_iff k).mp a.2 w
private lemma weylExpAlgEquiv_mem_expCoinvariantIdeal {k : Type*} [CommRing k]
    (ε : P.weylExpInvariants k →ₐ[k] k) (w : P.weylGroup)
    {f : AddMonoidAlgebra k P.weightLattice} (hf : f ∈ P.expCoinvariantIdeal ε) :
    P.weylExpAlgEquiv k w f ∈ P.expCoinvariantIdeal ε := by
  rw [← P.map_weylExpAlgEquiv_expCoinvariantIdeal ε w]; exact Ideal.mem_map_of_mem _ hf

/-- The **exponential coinvariant representation** of `P.weylGroup` on
`AddMonoidAlgebra k P.weightLattice ⧸ P.expCoinvariantIdeal ε`. -/
noncomputable def expCoinvariantRep {k : Type*} [CommRing k]
    (ε : P.weylExpInvariants k →ₐ[k] k) :
    Representation k P.weylGroup
      (AddMonoidAlgebra k P.weightLattice ⧸ P.expCoinvariantIdeal ε) where
  toFun w :=
    (Ideal.Quotient.liftₐ (P.expCoinvariantIdeal ε)
      ((Ideal.Quotient.mkₐ k (P.expCoinvariantIdeal ε)).comp (P.weylExpAlgEquiv k w).toAlgHom)
      fun f hf ↦ by
        simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
        exact P.weylExpAlgEquiv_mem_expCoinvariantIdeal ε w hf).toLinearMap
  map_one' := LinearMap.ext fun q ↦ by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
    change Ideal.Quotient.mk _ (P.weylExpAlgEquiv k 1 f) = Ideal.Quotient.mk _ f; simp
  map_mul' v w := LinearMap.ext fun q ↦ by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
    change Ideal.Quotient.mk _ (P.weylExpAlgEquiv k (v * w) f) =
      Ideal.Quotient.mk _ (P.weylExpAlgEquiv k v (P.weylExpAlgEquiv k w f)); simp
@[simp] theorem expCoinvariantRep_mk {k : Type*} [CommRing k] (ε : P.weylExpInvariants k →ₐ[k] k)
    (w : P.weylGroup) (f : AddMonoidAlgebra k P.weightLattice) :
    P.expCoinvariantRep ε w (Ideal.Quotient.mk (P.expCoinvariantIdeal ε) f) =
      Ideal.Quotient.mk (P.expCoinvariantIdeal ε) (P.weylExpAlgEquiv k w f) := (rfl)
private lemma mk_smul_eq_eval_smul {k : Type*} [CommRing k]
    (ε : P.weylExpInvariants k →ₐ[k] k) (a : P.weylExpInvariants k)
    (f : AddMonoidAlgebra k P.weightLattice) :
    Ideal.Quotient.mk (P.expCoinvariantIdeal ε) (a • f) =
      ε a • Ideal.Quotient.mk (P.expCoinvariantIdeal ε) f := by
  have hmem : a - algebraMap k (P.weylExpInvariants k) (ε a) ∈ RingHom.ker ε.toRingHom := by
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, AlgHom.commutes,
      Algebra.algebraMap_self, RingHom.id_apply, sub_self]
  have hdiff : a • f - (ε a) • f ∈ P.expCoinvariantIdeal ε := by
    have hmul : a • f - (ε a) • f =
        ((P.weylExpInvariants k).val.toRingHom (a - algebraMap k (P.weylExpInvariants k) (ε a))) *
          f := by
      rw [map_sub, sub_mul, Subalgebra.smul_def, smul_eq_mul, Algebra.smul_def]
      rfl
    rw [hmul, P.expCoinvariantIdeal_def]
    exact Ideal.mul_mem_right f _ (Ideal.mem_map_of_mem _ hmem)
  rw [← Ideal.Quotient.mkₐ_eq_mk k, ← map_smul (Ideal.Quotient.mkₐ k (P.expCoinvariantIdeal ε)),
    Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq]
  exact hdiff

end ActionAndInvariants

/-! ### 2. Weyl orbit sums, normalized averages, and the orbit-sum basis -/

section OrbitSums

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N) [Finite P.weylGroup]

/-- The finite set of distinct Weyl translates of `x : P.weightLattice`. -/
noncomputable def weylWeightLatticeOrbit (x : P.weightLattice) : Finset P.weightLattice :=
  (Set.finite_range fun w : P.weylGroup ↦ w • x).toFinset
@[simp, grind =] theorem mem_weylWeightLatticeOrbit {x y : P.weightLattice} :
    y ∈ P.weylWeightLatticeOrbit x ↔ ∃ w : P.weylGroup, w • x = y := by
  simp [weylWeightLatticeOrbit]
theorem smul_mem_weylWeightLatticeOrbit (w : P.weylGroup) (x : P.weightLattice) :
    w • x ∈ P.weylWeightLatticeOrbit x := (P.mem_weylWeightLatticeOrbit).mpr ⟨w, rfl⟩
theorem self_mem_weylWeightLatticeOrbit (x : P.weightLattice) :
    x ∈ P.weylWeightLatticeOrbit x := (P.mem_weylWeightLatticeOrbit).mpr ⟨1, one_smul _ x⟩
@[simp] theorem weylWeightLatticeOrbit_smul (w : P.weylGroup) (x : P.weightLattice) :
    P.weylWeightLatticeOrbit (w • x) = P.weylWeightLatticeOrbit x := by
  ext y; simp only [mem_weylWeightLatticeOrbit]
  exact ⟨fun ⟨u, hu⟩ ↦ ⟨u * w, by rwa [mul_smul]⟩,
    fun ⟨u, hu⟩ ↦ ⟨u * w⁻¹, by rw [mul_smul, inv_smul_smul, hu]⟩⟩
theorem smul_mem_weylWeightLatticeOrbit_iff {x y : P.weightLattice} (w : P.weylGroup) :
    w • y ∈ P.weylWeightLatticeOrbit x ↔ y ∈ P.weylWeightLatticeOrbit x := by
  simp only [mem_weylWeightLatticeOrbit]
  exact ⟨fun ⟨u, hu⟩ ↦ ⟨w⁻¹ * u, by rw [mul_smul, hu, inv_smul_smul]⟩,
    fun ⟨u, hu⟩ ↦ ⟨w * u, by rw [mul_smul, hu]⟩⟩
@[simp]
theorem weylWeightLatticeOrbit_zero : P.weylWeightLatticeOrbit (0 : P.weightLattice) = {0} := by
  ext y; simp [eq_comm]

/-- The **distinct-orbit sum** `m_x = ∑_{y ∈ W • x} e^y` in `AddMonoidAlgebra k P.weightLattice`. -/
noncomputable def expOrbitSum (k : Type*) [CommSemiring k] (x : P.weightLattice) :
    AddMonoidAlgebra k P.weightLattice :=
  ∑ y ∈ P.weylWeightLatticeOrbit x, AddMonoidAlgebra.single y (1 : k)
lemma expOrbitSum_def (k : Type*) [CommSemiring k] (x : P.weightLattice) :
    P.expOrbitSum k x = ∑ y ∈ P.weylWeightLatticeOrbit x, AddMonoidAlgebra.single y (1 : k) :=
  (rfl)
@[simp] theorem coeff_expOrbitSum (k : Type*) [CommSemiring k] [DecidableEq P.weightLattice]
    (x y : P.weightLattice) :
    (P.expOrbitSum k x).coeff y = if y ∈ P.weylWeightLatticeOrbit x then 1 else 0 := by
  simp [expOrbitSum_def, AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply]
theorem coeff_expOrbitSum_of_mem (k : Type*) [CommSemiring k] {x y : P.weightLattice}
    (h : y ∈ P.weylWeightLatticeOrbit x) : (P.expOrbitSum k x).coeff y = 1 := by
  classical
  simp [h]
theorem coeff_expOrbitSum_of_notMem (k : Type*) [CommSemiring k] {x y : P.weightLattice}
    (h : y ∉ P.weylWeightLatticeOrbit x) : (P.expOrbitSum k x).coeff y = 0 := by
  classical
  simp [h]
@[simp]
theorem expOrbitSum_smul (k : Type*) [CommSemiring k] (w : P.weylGroup) (x : P.weightLattice) :
    P.expOrbitSum k (w • x) = P.expOrbitSum k x := by simp [expOrbitSum_def]
@[simp] theorem expOrbitSum_zero (k : Type*) [CommSemiring k] : P.expOrbitSum k 0 = 1 := by
  rw [expOrbitSum_def, weylWeightLatticeOrbit_zero, Finset.sum_singleton, AddMonoidAlgebra.one_def]

/-- Every distinct-orbit sum `P.expOrbitSum k x` lies in `P.weylExpInvariants k`. -/
theorem expOrbitSum_mem_weylExpInvariants (k : Type*) [CommSemiring k] (x : P.weightLattice) :
    P.expOrbitSum k x ∈ P.weylExpInvariants k := by
  classical
  rw [P.mem_weylExpInvariants_iff_coeff]
  intro w y; simp [P.smul_mem_weylWeightLatticeOrbit_iff]

/-- The **normalized Weyl orbit average** `|W|⁻¹ ∑_{w ∈ W} e^{w • x}` in
`AddMonoidAlgebra k P.weightLattice` over a field `k`. -/
noncomputable def avgExpOrbitSum (k : Type*) [Field k] (x : P.weightLattice) :
    AddMonoidAlgebra k P.weightLattice :=
  let _ := Fintype.ofFinite P.weylGroup
  (Nat.card P.weylGroup : k)⁻¹ • ∑ w : P.weylGroup, AddMonoidAlgebra.single (w • x) (1 : k)
/-- Defining sum formula for `RootPairing.avgExpOrbitSum` (using `Fintype.ofFinite P.weylGroup`). -/
lemma avgExpOrbitSum_def (k : Type*) [Field k] (x : P.weightLattice) :
    P.avgExpOrbitSum k x =
      let _ := Fintype.ofFinite P.weylGroup
      (Nat.card P.weylGroup : k)⁻¹ • ∑ w : P.weylGroup, AddMonoidAlgebra.single (w • x) (1 : k) :=
  (rfl)
end OrbitSums
section OrbitSumsFintype
variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N)
/-- Explicit Weyl-group average expansion for `RootPairing.avgExpOrbitSum` over any
`[Fintype P.weylGroup]` instance. -/
theorem avgExpOrbitSum_eq_inv_card_weylGroup_smul [Fintype P.weylGroup] (k : Type*) [Field k]
    (x : P.weightLattice) :
    P.avgExpOrbitSum k x = (Nat.card P.weylGroup : k)⁻¹ •
      ∑ w : P.weylGroup, AddMonoidAlgebra.single (w • x) (1 : k) := by
  let _ : Finite P.weylGroup := inferInstance
  rw [avgExpOrbitSum_def]
  exact congrArg (fun inst : Fintype P.weylGroup ↦
    (Nat.card P.weylGroup : k)⁻¹ • ∑ w : P.weylGroup, AddMonoidAlgebra.single (w • x) (1 : k))
    (Subsingleton.elim _ _)
end OrbitSumsFintype
section OrbitSums
variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N) [Finite P.weylGroup]
/-- **Proportionality of normalized and distinct orbit sums**:
`P.avgExpOrbitSum k x = |W • x|⁻¹ • P.expOrbitSum k x`, with nonzero scalar `|W • x|⁻¹`. -/
theorem avgExpOrbitSum_eq_inv_card_smul_expOrbitSum (k : Type*) [Field k] [CharZero k]
    (x : P.weightLattice) :
    P.avgExpOrbitSum k x = ((P.weylWeightLatticeOrbit x).card : k)⁻¹ • P.expOrbitSum k x := by
  classical
  let _ := Fintype.ofFinite P.weylGroup
  have hstab : ∀ y ∈ P.weylWeightLatticeOrbit x,
      (Finset.univ.filter fun w : P.weylGroup ↦ w • x = y).card =
        Nat.card (MulAction.stabilizer P.weylGroup x) := by
    intro y hy; obtain ⟨w₀, rfl⟩ := (P.mem_weylWeightLatticeOrbit).mp hy
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    refine Finset.card_bij (fun w _ ↦ ⟨w₀⁻¹ * w, ?_⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ mul_left_cancel (congrArg Subtype.val h)) fun s _ ↦
      ⟨w₀ * s.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [mul_smul, MulAction.mem_stabilizer_iff.mp s.2]⟩, Subtype.ext (by simp)⟩
    · have hwf : w • x = w₀ • x := by rename_i hw; exact (Finset.mem_filter.mp hw).2
      rw [MulAction.mem_stabilizer_iff, mul_smul, hwf, inv_smul_smul]
  have hW : Nat.card P.weylGroup =
      (P.weylWeightLatticeOrbit x).card * Nat.card (MulAction.stabilizer P.weylGroup x) := by
    rw [Nat.card_eq_fintype_card]
    calc Fintype.card P.weylGroup
        = ∑ y ∈ P.weylWeightLatticeOrbit x,
            (Finset.univ.filter fun w : P.weylGroup ↦ w • x = y).card := by
          rw [← Finset.card_biUnion]
          · change (Finset.univ : Finset P.weylGroup).card = _
            congr 1; ext w
            simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
            exact ⟨w • x, P.smul_mem_weylWeightLatticeOrbit w x, rfl⟩
          · intro _ _ _ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro w h₁ h₂
            rw [Finset.mem_filter] at h₁ h₂; exact hne (h₁.2.symm.trans h₂.2)
      _ = ∑ _ ∈ P.weylWeightLatticeOrbit x, Nat.card (MulAction.stabilizer P.weylGroup x) :=
          Finset.sum_congr rfl hstab
      _ = _ := by simp
  have hne : (Nat.card (MulAction.stabilizer P.weylGroup x) : k) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.card_pos (α := MulAction.stabilizer P.weylGroup x)).ne'
  refine AddMonoidAlgebra.ext <| Finsupp.ext fun y ↦ ?_
  rw [avgExpOrbitSum_def, AddMonoidAlgebra.coeff_smul_apply, AddMonoidAlgebra.coeff_smul_apply,
    AddMonoidAlgebra.coeff_sum, Finset.sum_apply', smul_eq_mul, smul_eq_mul, coeff_expOrbitSum]
  have hsum : ∑ w : P.weylGroup, (AddMonoidAlgebra.single (w • x) (1 : k)).coeff y =
      ((Finset.univ.filter fun w : P.weylGroup ↦ w • x = y).card : k) := by
    simp [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [hsum]; split_ifs with hy
  · rw [hstab y hy, hW, Nat.cast_mul, mul_inv_rev, mul_one]; field_simp [hne]
  · have hemp : Finset.univ.filter (fun w : P.weylGroup ↦ w • x = y) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun w _ hw ↦ hy ((P.mem_weylWeightLatticeOrbit).mpr ⟨w, hw⟩)
    simp [hemp]

/-- Every normalized Weyl orbit average lies in `P.weylExpInvariants k`. -/
theorem avgExpOrbitSum_mem_weylExpInvariants (k : Type*) [Field k] [CharZero k]
    (x : P.weightLattice) : P.avgExpOrbitSum k x ∈ P.weylExpInvariants k := by
  rw [P.avgExpOrbitSum_eq_inv_card_smul_expOrbitSum]
  exact Subalgebra.smul_mem _ (P.expOrbitSum_mem_weylExpInvariants k x) _
@[simp] theorem avgExpOrbitSum_smul (k : Type*) [Field k] [CharZero k] (w : P.weylGroup)
    (x : P.weightLattice) : P.avgExpOrbitSum k (w • x) = P.avgExpOrbitSum k x := by
  simp [P.avgExpOrbitSum_eq_inv_card_smul_expOrbitSum]
@[simp] theorem avgExpOrbitSum_zero (k : Type*) [Field k] [CharZero k] :
    P.avgExpOrbitSum k 0 = 1 := by simp [P.avgExpOrbitSum_eq_inv_card_smul_expOrbitSum]

end OrbitSums

namespace Base

section BaseFull

variable {ι R M N : Type*} [CommRing R] [CharZero R] [IsDomain R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} [Finite ι] [P.IsRootSystem]
  [P.IsCrystallographic] [P.IsReduced] (b : P.Base)
omit [IsDomain R] [Finite ι] [P.IsCrystallographic] [P.IsReduced] in
private lemma isDominantIntegral_weightLattice_iff {x : P.weightLattice} :
    b.IsDominantIntegral (x : M) ↔ ∀ i : b.support, 0 ≤ b.weightLatticeBasis.repr x i := by
  rw [b.isDominantIntegral_iff]; constructor
  · intro hx i; obtain ⟨n, hn⟩ := hx i.1 i.2
    rw [← b.weightLatticeBasis_repr x i] at hn
    have : b.weightLatticeBasis.repr x i = (n : ℤ) :=
      Int.cast_injective (α := R) (by simpa using hn)
    omega
  · intro hx i hi
    refine ⟨(b.weightLatticeBasis.repr x ⟨i, hi⟩).toNat, ?_⟩
    rw [← b.weightLatticeBasis_repr x ⟨i, hi⟩, ← Int.cast_natCast (R := R),
      Int.toNat_of_nonneg (hx ⟨i, hi⟩)]

/-- Every weight `y : P.weightLattice` has a unique dominant integral weight in its Weyl orbit. -/
theorem existsUnique_isDominantIntegral_mem_orbit (y : P.weightLattice) :
    have _ := P.finite_weylGroup
    ∃! lam : {x : P.weightLattice // b.IsDominantIntegral (x : M)},
      y ∈ P.weylWeightLatticeOrbit lam.1 := by
  have _ := P.finite_weylGroup
  obtain ⟨w, hw⟩ := b.exists_weylGroup_smul_isDominantIntegral y.2
  refine ⟨⟨w • y, hw⟩, (P.mem_weylWeightLatticeOrbit).mpr ⟨w⁻¹, inv_smul_smul w y⟩, ?_⟩
  rintro ⟨mu, hmu⟩ hy; obtain ⟨u, hu⟩ := (P.mem_weylWeightLatticeOrbit).mp hy
  apply Subtype.ext; apply Subtype.ext
  have hrel : (w * u) • (mu : M) = ((w • y : P.weightLattice) : M) := by
    rw [mul_smul, coe_weylGroup_smul, ← coe_weylGroup_smul, hu]
  exact (TauCeti.weylGroup_smul_eq_self_of_dominantIntegral (b := b)
    (b.isDominantIntegral_iff.mp hmu)
    (by simpa [hrel] using b.isDominantIntegral_iff.mp hw)).symm.trans hrel

/-- **The orbit-sum `k`-basis of `P.weylExpInvariants k`**: distinct-orbit sums
`P.expOrbitSum k λ` indexed by dominant integral weights form a `k`-basis of
`P.weylExpInvariants k` over every commutative semiring `k`. -/
noncomputable def expOrbitSumBasis (k : Type*) [CommSemiring k] :
    Module.Basis {x : P.weightLattice // b.IsDominantIntegral (x : M)} k
      (P.weylExpInvariants k) := by
  classical
  have _ := P.finite_weylGroup
  let Dom := {x : P.weightLattice // b.IsDominantIntegral (x : M)}
  let toFun : P.weylExpInvariants k → (Dom →₀ k) := fun f ↦
    Finsupp.onFinset
      (f.1.coeff.support.subtype fun x : P.weightLattice ↦ b.IsDominantIntegral (x : M))
      (fun lam ↦ f.1.coeff lam.1) fun lam hlam ↦ by
        rw [Finset.mem_subtype, Finsupp.mem_support_iff]; exact hlam
  let invFun : (Dom →₀ k) → P.weylExpInvariants k := fun c ↦
    ⟨c.sum fun lam r ↦ r • P.expOrbitSum k lam.1,
      Subalgebra.sum_mem _ fun lam _ ↦
        Subalgebra.smul_mem _ (P.expOrbitSum_mem_weylExpInvariants k lam.1) _⟩
  refine Module.Basis.ofRepr
    { toFun := toFun, invFun := invFun
      map_add' := fun f g ↦ Finsupp.ext fun lam ↦ by simp [toFun]
      map_smul' := fun r f ↦ Finsupp.ext fun lam ↦ by simp [toFun]
      left_inv := fun f ↦ Subtype.ext <| AddMonoidAlgebra.ext <| Finsupp.ext fun y ↦ by
        obtain ⟨lam₀, hlam₀, huniq⟩ := b.existsUnique_isDominantIntegral_mem_orbit y
        obtain ⟨w, hw⟩ := (P.mem_weylWeightLatticeOrbit).mp hlam₀
        have hfy : f.1.coeff y = f.1.coeff lam₀.1 := by
          rw [← hw, (P.mem_weylExpInvariants_iff_coeff k).mp f.2 w lam₀.1]
        have hcoeff : (invFun (toFun f)).1.coeff y =
            ∑ lam ∈ (toFun f).support, f.1.coeff lam.1 * (P.expOrbitSum k lam.1).coeff y := by
          simp only [invFun, toFun, Finsupp.sum, AddMonoidAlgebra.coeff_sum, Finset.sum_apply',
            AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, Finsupp.onFinset_apply]
        rw [hcoeff]; by_cases h0 : f.1.coeff lam₀.1 = 0
        · rw [hfy, h0]; refine Finset.sum_eq_zero fun lam _ ↦ ?_
          by_cases hm : y ∈ P.weylWeightLatticeOrbit lam.1
          · rw [huniq lam hm, h0, zero_mul]
          · rw [P.coeff_expOrbitSum_of_notMem k hm, mul_zero]
        · have hm₀ : lam₀ ∈ (toFun f).support := by simpa [toFun, Finsupp.mem_support_iff] using h0
          rw [Finset.sum_eq_single_of_mem lam₀ hm₀ fun lam _ hne ↦ mul_eq_zero_of_right _ <|
            P.coeff_expOrbitSum_of_notMem k fun hm ↦ hne (huniq lam hm),
            P.coeff_expOrbitSum_of_mem k hlam₀, mul_one, hfy]
      right_inv := fun c ↦ Finsupp.ext fun lam ↦ by
        have hcoeff : (toFun (invFun c)) lam =
            ∑ mu ∈ c.support, c mu * (P.expOrbitSum k mu.1).coeff lam.1 := by
          simp only [invFun, toFun, Finsupp.sum, AddMonoidAlgebra.coeff_sum, Finset.sum_apply',
            AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, Finsupp.onFinset_apply]
          rfl
        rw [hcoeff]
        have hnot : ∀ mu : Dom, mu ≠ lam → lam.1 ∉ P.weylWeightLatticeOrbit mu.1 :=
          fun mu hne hm ↦ by
            obtain ⟨_, _, huniq⟩ := b.existsUnique_isDominantIntegral_mem_orbit lam.1
            exact hne ((huniq mu hm).trans (huniq lam (P.self_mem_weylWeightLatticeOrbit _)).symm)
        by_cases h0 : c lam = 0
        · rw [h0]; refine Finset.sum_eq_zero fun mu hmu ↦ ?_
          rw [P.coeff_expOrbitSum_of_notMem k (hnot mu fun heq ↦
            Finsupp.mem_support_iff.mp (heq ▸ hmu) h0), mul_zero]
        · rw [Finset.sum_eq_single_of_mem lam (Finsupp.mem_support_iff.mpr h0) fun mu _ hne ↦ by
            rw [P.coeff_expOrbitSum_of_notMem k (hnot mu hne), mul_zero],
            P.coeff_expOrbitSum_of_mem k (P.self_mem_weylWeightLatticeOrbit lam.1), mul_one] }
@[simp] theorem expOrbitSumBasis_apply (k : Type*) [CommSemiring k]
    (lam : {x : P.weightLattice // b.IsDominantIntegral (x : M)}) :
    have _ := P.finite_weylGroup
    ((b.expOrbitSumBasis k lam : P.weylExpInvariants k) : AddMonoidAlgebra k P.weightLattice) =
      P.expOrbitSum k lam.1 := by
  classical
  have _ := P.finite_weylGroup
  simp [expOrbitSumBasis, Finsupp.sum_single_index]
@[simp] theorem expOrbitSumBasis_repr (k : Type*) [CommSemiring k] (f : P.weylExpInvariants k)
    (lam : {x : P.weightLattice // b.IsDominantIntegral (x : M)}) :
    (b.expOrbitSumBasis k).repr f lam = f.1.coeff lam.1 := by simp [expOrbitSumBasis]

/-! ### 3. Bourbaki's polynomial-algebra theorem for exponential invariants -/
omit [IsDomain R] [Finite ι] [P.IsCrystallographic] [P.IsReduced] in
private lemma weightLatticeBasis_repr_sum_zsmul (c : b.support → ℤ) (i : b.support) :
    b.weightLatticeBasis.repr (∑ j : b.support, c j • b.weightLatticeBasis j) i = c i := by
  classical
  rw [map_sum, Finset.sum_apply',
    Finset.sum_eq_single i (fun j _ hji ↦ by simp [Basis.repr_self, hji])
      (fun h ↦ (h (Finset.mem_univ i)).elim)]
  simp
private noncomputable def domEquivFinsupp :
    {x : P.weightLattice // b.IsDominantIntegral (x : M)} ≃ (b.support →₀ ℕ) where
  toFun lam := Finsupp.equivFunOnFinite.symm fun i ↦ (b.weightLatticeBasis.repr lam.1 i).toNat
  invFun d :=
    ⟨∑ i : b.support, (d i : ℤ) • b.weightLatticeBasis i,
      b.isDominantIntegral_weightLattice_iff.mpr fun i ↦ by
        rw [b.weightLatticeBasis_repr_sum_zsmul]; exact Int.natCast_nonneg _⟩
  left_inv lam := Subtype.ext <| b.weightLatticeBasis.repr.injective <| Finsupp.ext fun i ↦ by
    rw [b.weightLatticeBasis_repr_sum_zsmul]
    exact Int.toNat_of_nonneg (b.isDominantIntegral_weightLattice_iff.mp lam.2 i)
  right_inv d := Finsupp.ext fun i ↦ by
    change (b.weightLatticeBasis.repr (∑ j : b.support, (d j : ℤ) • b.weightLatticeBasis j) i).toNat
      = d i
    rw [b.weightLatticeBasis_repr_sum_zsmul]; simp
omit [IsDomain R] [Finite ι] [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] in
private lemma mul_cone_bounded {k : Type*} [CommSemiring k]
    {f g : AddMonoidAlgebra k P.weightLattice} {mu nu : P.weightLattice}
    (hf : ∀ y, f.coeff y ≠ 0 → (mu : M) - (y : M) ∈ TauCeti.posRootCone P b)
    (hg : ∀ z, g.coeff z ≠ 0 → (nu : M) - (z : M) ∈ TauCeti.posRootCone P b) :
    (∀ w, (f * g).coeff w ≠ 0 →
        ((mu + nu : P.weightLattice) : M) - (w : M) ∈ TauCeti.posRootCone P b) ∧
      (f * g).coeff (mu + nu) = f.coeff mu * g.coeff nu := by
  classical
  constructor
  · intro w hw; rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum] at hw
    obtain ⟨y, hy, hy_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
    rw [Finsupp.sum] at hy_ne
    obtain ⟨z, hz, hz_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy_ne
    have hyz : y + z = w := by by_contra hne; exact hz_ne (ite_eq_right fun h ↦ absurd h hne)
    have hsplit : ((mu + nu : P.weightLattice) : M) - (w : M) =
        ((mu : M) - (y : M)) + ((nu : M) - (z : M)) := by
      rw [← hyz]; simp only [Submodule.coe_add]; abel
    rw [hsplit]
    exact add_mem (hf y (Finsupp.mem_support_iff.mp hy)) (hg z (Finsupp.mem_support_iff.mp hz))
  · rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
    simp_rw [Finsupp.sum]
    rw [← Finset.sum_product']
    have huniq : ∀ p ∈ f.coeff.support ×ˢ g.coeff.support,
        p.1 + p.2 = mu + nu → p = (mu, nu) := by
      intro p hp hadd
      rw [Finset.mem_product, Finsupp.mem_support_iff, Finsupp.mem_support_iff] at hp
      have hzero : ((mu : M) - (p.1 : M)) + ((nu : M) - (p.2 : M)) = 0 := by
        have hM : (p.1 : M) + (p.2 : M) = (mu : M) + (nu : M) := by
          simpa [Submodule.coe_add] using congrArg Subtype.val hadd
        calc ((mu : M) - (p.1 : M)) + ((nu : M) - (p.2 : M))
            = ((mu : M) + (nu : M)) - ((p.1 : M) + (p.2 : M)) := by abel
          _ = 0 := by rw [hM, sub_self]
      have hp1 : p.1 = mu := Subtype.ext (sub_eq_zero.mp <|
        TauCeti.eq_zero_of_add_eq_zero_of_mem_posRootCone P b (hf p.1 hp.1) (hg p.2 hp.2)
          hzero).symm
      rw [hp1] at hadd; exact Prod.ext hp1 (add_left_cancel hadd)
    by_cases hm : (mu, nu) ∈ f.coeff.support ×ˢ g.coeff.support
    · rw [Finset.sum_eq_single_of_mem (mu, nu) hm fun p hp hne ↦
        ite_eq_right fun hadd ↦ absurd (huniq p hp hadd) hne]; simp
    · rw [Finset.sum_eq_zero fun p hp ↦ ite_eq_right fun hadd ↦ absurd (huniq p hp hadd ▸ hp) hm]
      rw [Finset.mem_product, Finsupp.mem_support_iff, Finsupp.mem_support_iff, not_and_or,
        not_not, not_not] at hm
      rcases hm with h0 | h0 <;> simp [h0]
omit [IsDomain R] [Finite ι] [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] in
private lemma pow_cone_bounded {k : Type*} [CommSemiring k]
    {f : AddMonoidAlgebra k P.weightLattice} {mu : P.weightLattice}
    (hf : ∀ y, f.coeff y ≠ 0 → (mu : M) - (y : M) ∈ TauCeti.posRootCone P b)
    (h1 : f.coeff mu = 1) (n : ℕ) :
    (∀ w, (f ^ n).coeff w ≠ 0 →
        ((n • mu : P.weightLattice) : M) - (w : M) ∈ TauCeti.posRootCone P b) ∧
      (f ^ n).coeff (n • mu) = 1 := by
  induction n with
  | zero =>
    refine ⟨fun w hw ↦ ?_, by simp⟩
    have : w = 0 := by
      by_contra hne; apply hw
      simp [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne]
    subst this; simp
  | succ n ih =>
    rw [pow_succ, succ_nsmul]; obtain ⟨hc, hl⟩ := b.mul_cone_bounded ih.1 hf
    exact ⟨hc, by rw [hl, ih.2, h1, mul_one]⟩
private lemma prod_pow_expOrbitSum_cone_bounded (k : Type*) [CommSemiring k] (d : b.support →₀ ℕ) :
    have _ := P.finite_weylGroup
    let lam := (b.domEquivFinsupp.symm d).1
    let Pd : AddMonoidAlgebra k P.weightLattice :=
      ∏ i : b.support, P.expOrbitSum k (b.weightLatticeBasis i) ^ d i
    (∀ y, Pd.coeff y ≠ 0 → (lam : M) - (y : M) ∈ TauCeti.posRootCone P b) ∧ Pd.coeff lam = 1 := by
  classical
  have _ := P.finite_weylGroup
  have hsingle : ∀ i : b.support,
      (∀ y, (P.expOrbitSum k (b.weightLatticeBasis i)).coeff y ≠ 0 →
        ((b.weightLatticeBasis i : P.weightLattice) : M) - (y : M) ∈ TauCeti.posRootCone P b) ∧
      (P.expOrbitSum k (b.weightLatticeBasis i)).coeff (b.weightLatticeBasis i) = 1 := fun i ↦ by
    refine ⟨fun y hy ↦ ?_, P.coeff_expOrbitSum_of_mem k (P.self_mem_weylWeightLatticeOrbit _)⟩
    obtain ⟨w, rfl⟩ := (P.mem_weylWeightLatticeOrbit).mp
      (by_contra fun hnot ↦ hy (P.coeff_expOrbitSum_of_notMem k hnot))
    simpa [coe_weylGroup_smul, b.coe_weightLatticeBasis] using
      TauCeti.sub_weylGroup_smul_mem_posRootCone_of_dominantIntegral (b := b)
        (b.isDominantIntegral_iff.mp (b.isDominantIntegral_fundamentalWeightBasis i)) w
  have hgen : ∀ s : Finset b.support,
      (∀ y, (∏ i ∈ s, P.expOrbitSum k (b.weightLatticeBasis i) ^ d i).coeff y ≠ 0 →
        ((∑ i ∈ s, d i • b.weightLatticeBasis i : P.weightLattice) : M) - (y : M) ∈
          TauCeti.posRootCone P b) ∧
      (∏ i ∈ s, P.expOrbitSum k (b.weightLatticeBasis i) ^ d i).coeff
        (∑ i ∈ s, d i • b.weightLatticeBasis i) = 1 := fun s ↦ by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨fun y hy ↦ ?_, by simp⟩
      have : y = 0 := by
        by_contra hne; apply hy
        simp [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne]
      subst this; simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      have ha_pow := b.pow_cone_bounded (hsingle a).1 (hsingle a).2 (d a)
      obtain ⟨hc, hl⟩ := b.mul_cone_bounded ha_pow.1 ih.1
      exact ⟨hc, by rw [hl, ha_pow.2, ih.2, mul_one]⟩
  have hlam : (b.domEquivFinsupp.symm d).1 = ∑ i : b.support, d i • b.weightLatticeBasis i := by
    simp [domEquivFinsupp, natCast_zsmul]
  simpa only [hlam] using hgen Finset.univ
private noncomputable def bourbakiHom (k : Type*) [CommRing k] :
    MvPolynomial b.support k →ₐ[k] P.weylExpInvariants k :=
  have _ := P.finite_weylGroup
  MvPolynomial.aeval fun i : b.support ↦
    ⟨P.expOrbitSum k (b.weightLatticeBasis i), P.expOrbitSum_mem_weylExpInvariants k _⟩
omit [IsDomain R] [P.IsCrystallographic] [P.IsReduced] in
private lemma coe_bourbakiHom_monomial (k : Type*) [CommRing k] (d : b.support →₀ ℕ) (r : k) :
    have _ := P.finite_weylGroup
    ((b.bourbakiHom k (MvPolynomial.monomial d r) : P.weylExpInvariants k) :
      AddMonoidAlgebra k P.weightLattice) =
      r • ∏ i : b.support, P.expOrbitSum k (b.weightLatticeBasis i) ^ d i := by
  classical
  have _ := P.finite_weylGroup
  rw [bourbakiHom, MvPolynomial.aeval_monomial,
    Finsupp.prod_of_support_subset d (Finset.subset_univ d.support) _ (fun _ _ ↦ pow_zero _),
    Subalgebra.coe_mul, Algebra.algebraMap_eq_smul_one, Subalgebra.coe_smul, Subalgebra.coe_one,
    smul_mul_assoc, one_mul]
  congr 1; simp

/-- **Bourbaki's theorem (Ch. VI, §3, Thm. 1)**: for a finite reduced crystallographic root system
`P` with base `b` over a characteristic-zero domain `R`, and any commutative ring `k`,
`P.weylExpInvariants k` is a polynomial algebra over `k` in the fundamental distinct-orbit sums
`P.expOrbitSum k (b.weightLatticeBasis i)`. -/
noncomputable def mvPolynomialEquivWeylExpInvariants (k : Type*) [CommRing k] :
    MvPolynomial b.support k ≃ₐ[k] P.weylExpInvariants k :=
  AlgEquiv.ofBijective (b.bourbakiHom k) <| by
    classical
    have _ := P.finite_weylGroup
    refine ⟨?_, ?_⟩
    · rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
      intro q hq; by_contra hq0
      obtain ⟨d₀, hd₀_mem, hd₀_max⟩ := q.support.exists_max_image
        (fun d ↦ (P.dominantWeightsBelow b ((b.domEquivFinsupp.symm d).1 : M)).card)
        (MvPolynomial.support_nonempty.mpr hq0)
      set lam₀ := b.domEquivFinsupp.symm d₀
      have hval : ((b.bourbakiHom k q : P.weylExpInvariants k) :
          AddMonoidAlgebra k P.weightLattice).coeff lam₀.1 = q.coeff d₀ := by
        conv_lhs => rw [q.as_sum, map_sum]
        rw [AddSubmonoidClass.coe_finsetSum, AddMonoidAlgebra.coeff_sum, Finset.sum_apply',
          Finset.sum_eq_single_of_mem d₀ hd₀_mem fun d hd hne' ↦ ?_, b.coe_bourbakiHom_monomial,
          AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
          (b.prod_pow_expOrbitSum_cone_bounded k d₀).2, mul_one]
        rw [b.coe_bourbakiHom_monomial, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
        by_contra hnz
        have hcone := (b.prod_pow_expOrbitSum_cone_bounded k d).1 lam₀.1 (right_ne_zero_of_mul hnz)
        have hbel : (lam₀.1 : M) ∈ P.dominantWeightsBelow b ((b.domEquivFinsupp.symm d).1 : M) :=
          P.mem_dominantWeightsBelow.mpr ⟨hcone, b.isDominantIntegral_iff.mp lam₀.2⟩
        have hneqM : (lam₀.1 : M) ≠ ((b.domEquivFinsupp.symm d).1 : M) := fun heq ↦
          hne' (b.domEquivFinsupp.symm.injective (Subtype.ext (Subtype.ext heq))).symm
        exact (Finset.card_lt_card (P.dominantWeightsBelow_ssubset_of_mem_of_ne
          (b.isDominantIntegral_iff.mp (b.domEquivFinsupp.symm d).2) hbel hneqM)).not_ge
          (hd₀_max d hd)
      exact (MvPolynomial.mem_support_iff.mp hd₀_mem) (hval.symm.trans (by rw [hq]; simp))
    · have hbasis : ∀ n : ℕ, ∀ lam : {x : P.weightLattice // b.IsDominantIntegral (x : M)},
          (P.dominantWeightsBelow b (lam.1 : M)).card = n →
          b.expOrbitSumBasis k lam ∈ (b.bourbakiHom k).range := by
        intro n; induction n using Nat.strong_induction_on with
        | _ n ih =>
          intro lam hn
          set d := b.domEquivFinsupp lam
          set g : P.weylExpInvariants k :=
            b.expOrbitSumBasis k lam - b.bourbakiHom k (MvPolynomial.monomial d 1)
          have hcoeff_g : ∀ y : P.weightLattice, g.1.coeff y =
              (P.expOrbitSum k lam.1).coeff y -
                (∏ i : b.support, P.expOrbitSum k (b.weightLatticeBasis i) ^ d i).coeff y := by
            intro y
            have h1 : (g : AddMonoidAlgebra k P.weightLattice) =
                P.expOrbitSum k lam.1 -
                  ∏ i : b.support, P.expOrbitSum k (b.weightLatticeBasis i) ^ d i := by
              rw [Subalgebra.coe_sub, b.expOrbitSumBasis_apply, b.coe_bourbakiHom_monomial,
                one_smul]
            rw [h1, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]
          have hg_mem : g ∈ (b.bourbakiHom k).range := by
            rw [← (b.expOrbitSumBasis k).linearCombination_repr g,
              Finsupp.linearCombination_apply, Finsupp.sum]
            refine Subalgebra.sum_mem _ fun mu hmu ↦ Subalgebra.smul_mem _ ?_ _
            have hcne : g.1.coeff mu.1 ≠ 0 := by
              simpa [b.expOrbitSumBasis_repr] using Finsupp.mem_support_iff.mp hmu
            have hne : mu ≠ lam := fun heq ↦ hcne <| by
              rw [heq, hcoeff_g, P.coeff_expOrbitSum_of_mem k (P.self_mem_weylWeightLatticeOrbit _)]
              have hPd1 : (∏ i : b.support,
                  P.expOrbitSum k (b.weightLatticeBasis i) ^ d i).coeff lam.1 = 1 := by
                simpa [d] using (b.prod_pow_expOrbitSum_cone_bounded k d).2
              rw [hPd1, sub_self]
            have hnot_orb : mu.1 ∉ P.weylWeightLatticeOrbit lam.1 := fun hm ↦ by
              obtain ⟨_, _, huniq⟩ := b.existsUnique_isDominantIntegral_mem_orbit mu.1
              exact hne ((huniq mu (P.self_mem_weylWeightLatticeOrbit _)).trans (huniq lam hm).symm)
            have hPd_ne : (∏ i : b.support,
                P.expOrbitSum k (b.weightLatticeBasis i) ^ d i).coeff mu.1 ≠ 0 := fun h0 ↦
              hcne <| by rw [hcoeff_g, P.coeff_expOrbitSum_of_notMem k hnot_orb, h0, sub_zero]
            have hcone : (lam.1 : M) - (mu.1 : M) ∈ TauCeti.posRootCone P b := by
              simpa [d] using (b.prod_pow_expOrbitSum_cone_bounded k d).1 mu.1 hPd_ne
            have hbel : (mu.1 : M) ∈ P.dominantWeightsBelow b (lam.1 : M) :=
              P.mem_dominantWeightsBelow.mpr ⟨hcone, b.isDominantIntegral_iff.mp mu.2⟩
            exact ih _ (hn ▸ Finset.card_lt_card (P.dominantWeightsBelow_ssubset_of_mem_of_ne
              (b.isDominantIntegral_iff.mp lam.2) hbel fun heq ↦
                hne (Subtype.ext (Subtype.ext heq)))) mu rfl
          rw [show b.expOrbitSumBasis k lam = g + b.bourbakiHom k (MvPolynomial.monomial d 1) by
            simp [g]]
          exact add_mem hg_mem ⟨MvPolynomial.monomial d 1, rfl⟩
      intro f
      change f ∈ (b.bourbakiHom k).range
      rw [← (b.expOrbitSumBasis k).linearCombination_repr f, Finsupp.linearCombination_apply,
        Finsupp.sum]
      exact Subalgebra.sum_mem _ fun lam _ ↦ Subalgebra.smul_mem _ (hbasis _ lam rfl) _
@[simp] theorem mvPolynomialEquivWeylExpInvariants_X (k : Type*) [CommRing k] (i : b.support) :
    have _ := P.finite_weylGroup
    ((b.mvPolynomialEquivWeylExpInvariants k (MvPolynomial.X i) : P.weylExpInvariants k) :
      AddMonoidAlgebra k P.weightLattice) = P.expOrbitSum k (b.weightLatticeBasis i) := by
  have _ := P.finite_weylGroup; simp [mvPolynomialEquivWeylExpInvariants, bourbakiHom]

/-- **Bourbaki's polynomial-algebra theorem (normalized averages)**: over a characteristic-zero
field `k`, `P.weylExpInvariants k` is isomorphic to `MvPolynomial b.support k` sending
`MvPolynomial.X i` to `P.avgExpOrbitSum k (b.weightLatticeBasis i)`. -/
noncomputable def mvPolynomialEquivWeylExpInvariantsAvg (k : Type*) [Field k] [CharZero k] :
    MvPolynomial b.support k ≃ₐ[k] P.weylExpInvariants k :=
  have _ := P.finite_weylGroup
  let c : b.support → k := fun i ↦ ((P.weylWeightLatticeOrbit (b.weightLatticeBasis i)).card : k)⁻¹
  have hc : ∀ i : b.support, c i ≠ 0 := fun i ↦ inv_ne_zero <|
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨_, P.self_mem_weylWeightLatticeOrbit _⟩).ne'
  (AlgEquiv.ofAlgHom
    (MvPolynomial.aeval fun i ↦ MvPolynomial.C (c i) * MvPolynomial.X i)
    (MvPolynomial.aeval fun i ↦ MvPolynomial.C (c i)⁻¹ * MvPolynomial.X i)
    (MvPolynomial.algHom_ext fun i ↦ by
      rw [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X, map_mul, MvPolynomial.aeval_X,
        MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, ← mul_assoc, ← map_mul,
        inv_mul_cancel₀ (hc i), map_one, one_mul])
    (MvPolynomial.algHom_ext fun i ↦ by
      rw [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X, map_mul, MvPolynomial.aeval_X,
        MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, ← mul_assoc, ← map_mul,
        mul_inv_cancel₀ (hc i), map_one, one_mul]))
    |>.trans (b.mvPolynomialEquivWeylExpInvariants k)
@[simp] theorem mvPolynomialEquivWeylExpInvariantsAvg_X (k : Type*) [Field k] [CharZero k]
    (i : b.support) :
    have _ := P.finite_weylGroup
    ((b.mvPolynomialEquivWeylExpInvariantsAvg k (MvPolynomial.X i) : P.weylExpInvariants k) :
      AddMonoidAlgebra k P.weightLattice) = P.avgExpOrbitSum k (b.weightLatticeBasis i) := by
  have _ := P.finite_weylGroup
  rw [mvPolynomialEquivWeylExpInvariantsAvg, AlgEquiv.trans_apply, AlgEquiv.ofAlgHom_apply,
    MvPolynomial.aeval_X, map_mul, Subalgebra.coe_mul, MvPolynomial.C_eq_algebraMap,
    AlgEquiv.commutes, mvPolynomialEquivWeylExpInvariants_X, Algebra.algebraMap_eq_smul_one,
    Subalgebra.coe_smul, Subalgebra.coe_one, smul_mul_assoc, one_mul]
  exact (P.avgExpOrbitSum_eq_inv_card_smul_expOrbitSum k (b.weightLatticeBasis i)).symm

/-- **Krull dimension of exponential invariants**: over any field `k`, the Krull dimension of
`P.weylExpInvariants k` equals the rank `Fintype.card b.support` of `P`. -/
theorem ringKrullDim_weylExpInvariants (k : Type*) [Field k] :
    ringKrullDim (P.weylExpInvariants k) = Fintype.card b.support := by
  rw [← ringKrullDim_eq_of_ringEquiv (b.mvPolynomialEquivWeylExpInvariants k).toRingEquiv,
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add, Nat.card_eq_fintype_card]

/-! ### 4. Steinberg's unique decomposition and freeness theorem -/
omit [P.IsRootSystem] in
/-- Order-free stabilizer theorem: for any dominant integral weight `x : P.weightLattice`, its
stabilizer in `P.weylGroup` equals the standard parabolic subgroup generated by the simple
reflections whose simple coroots vanish on `x`. -/
theorem stabilizer_eq_parabolic_of_isDominantIntegral {x : P.weightLattice}
    (hx : b.IsDominantIntegral (x : M)) :
    MulAction.stabilizer P.weylGroup x =
      (TauCeti.weylCoxeterSystem P b).parabolic
        {i : b.support | P.coroot' (i : ι) (x : M) = 0} := by
  have _ := P.flip_isReduced
  have hx' := b.isDominantIntegral_iff.mp hx
  set J : Set b.support := {i : b.support | P.coroot' (i : ι) (x : M) = 0}
  refine le_antisymm ?_ ((TauCeti.weylCoxeterSystem P b).parabolic_le_iff.mpr fun i hiJ ↦ ?_)
  · suffices h : ∀ n : ℕ, ∀ w : P.weylGroup, (TauCeti.inversions P b w).ncard = n →
        w • x = x → w ∈ (TauCeti.weylCoxeterSystem P b).parabolic J from
      fun w hw ↦ h _ w rfl (MulAction.mem_stabilizer_iff.mp hw)
    intro n; induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro w hn hw
      rcases eq_or_ne w 1 with rfl | hne
      · exact one_mem _
      obtain ⟨i, hi, hiw⟩ := TauCeti.exists_mem_support_mem_inversions_of_ne_one P b hne
      have hpos : P.reflectionPerm (P.weylGroupToPerm w i) (P.weylGroupToPerm w i) ∈
          TauCeti.posRoots P b :=
        (TauCeti.reflectionPerm_self_mem_posRoots_iff_mem_negRoots P b _).mpr
          ((TauCeti.mem_negRoots P b _).mpr ((TauCeti.mem_inversions P b w i).mp hiw).2)
      obtain ⟨f, -, hf⟩ := TauCeti.exists_coroot'_eq_sum_nat_of_mem_posRoots P b hpos
      choose g hg using fun j : b.support ↦ hx' j.1 j.2
      set S : ℕ := ∑ j : b.support, f j.1 * g j
      have hneg_val : P.coroot' (P.weylGroupToPerm w i) (x : M) = -(S : R) := by
        have hm : P.coroot' (P.reflectionPerm (P.weylGroupToPerm w i) (P.weylGroupToPerm w i))
            (x : M) = (S : R) := by
          rw [hf, LinearMap.sum_apply, ← Finset.sum_coe_sort b.support, Nat.cast_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by
            rw [LinearMap.smul_apply, smul_eq_mul, hg j, Nat.cast_mul]
        rw [P.coroot'_reflectionPerm_self, LinearMap.neg_apply] at hm
        exact neg_eq_iff_eq_neg.mp hm
      have hcor_eq : P.coroot' i (x : M) = P.coroot' (P.weylGroupToPerm w i) (x : M) := by
        have h1 := P.coroot'_weylGroupToPerm_smul w i (x : M)
        rw [show w • (x : M) = (x : M) from congrArg Subtype.val hw] at h1; exact h1.symm
      obtain ⟨n₀, hn₀⟩ := hx' i hi
      have hsum0 : ((n₀ + S : ℕ) : R) = 0 := by
        rw [Nat.cast_add]; linear_combination -hn₀ + hcor_eq + hneg_val
      have hiJ : (⟨i, hi⟩ : b.support) ∈ J := by
        change P.coroot' i (x : M) = 0
        rw [hn₀, show n₀ = 0 by have := Nat.cast_eq_zero.mp hsum0; omega, Nat.cast_zero]
      have hsx : weylGroup.ofIdx P i • x = x := Subtype.ext <| by
        rw [coe_weylGroup_smul, weylGroup.ofIdx_smul, Equiv.reflection_smul, P.reflection_apply,
          hiJ, zero_smul, sub_zero]
      set v := w * weylGroup.ofIdx P i
      have hv_mem := ih _ (hn ▸ TauCeti.ncard_inversions_mul_ofIdx_lt_of_mem P b w hiw) v rfl
        (by rw [mul_smul, hsx, hw])
      have hs_mem : weylGroup.ofIdx P i ∈ (TauCeti.weylCoxeterSystem P b).parabolic J := by
        rw [← TauCeti.weylCoxeterSystem_simple P b ⟨i, hi⟩]
        exact (TauCeti.weylCoxeterSystem P b).simple_mem_parabolic hiJ
      rw [show w = v * weylGroup.ofIdx P i by simp [v, mul_assoc]]; exact mul_mem hv_mem hs_mem
  · rw [MulAction.mem_stabilizer_iff]; exact Subtype.ext <| by
      rw [coe_weylGroup_smul, TauCeti.weylCoxeterSystem_simple, weylGroup.ofIdx_smul,
        Equiv.reflection_smul, P.reflection_apply, hiJ, zero_smul, sub_zero]

/-- **Steinberg's dominant weight** `ρ_v := ∑_{v⁻¹(α_i) < 0} ϖ_i` attached to `v : P.weylGroup`. -/
noncomputable def steinbergDominantWeight (v : P.weylGroup) : P.weightLattice := by
  classical
  exact ∑ i ∈ b.support.attach.filter (fun i ↦ ¬ b.IsPos (P.weylGroupToPerm v⁻¹ i.val)),
    b.weightLatticeBasis i
omit [IsDomain R] [Finite ι] [P.IsCrystallographic] [P.IsReduced] in
lemma steinbergDominantWeight_def (v : P.weylGroup)
    [DecidablePred fun i : b.support ↦ ¬ b.IsPos (P.weylGroupToPerm v⁻¹ i.val)] :
    b.steinbergDominantWeight v =
      ∑ i ∈ b.support.attach.filter (fun i ↦ ¬ b.IsPos (P.weylGroupToPerm v⁻¹ i.val)),
        b.weightLatticeBasis i := by
  unfold steinbergDominantWeight; congr 1; ext i; simp only [Finset.mem_filter]
omit [IsDomain R] [Finite ι] [P.IsCrystallographic] [P.IsReduced] in
theorem weightLatticeBasis_repr_steinbergDominantWeight_of_not_isPos {v : P.weylGroup}
    {i : b.support} (hi : ¬ b.IsPos (P.weylGroupToPerm v⁻¹ i.val)) :
    b.weightLatticeBasis.repr (b.steinbergDominantWeight v) i = 1 := by
  classical
  rw [b.steinbergDominantWeight_def, map_sum, Finset.sum_apply',
    Finset.sum_eq_single i (fun j _ hji ↦ by simp [Basis.repr_self, hji])
      (fun h ↦ (h (Finset.mem_filter.mpr ⟨Finset.mem_attach _ i, hi⟩)).elim)]
  simp
omit [IsDomain R] [Finite ι] [P.IsCrystallographic] [P.IsReduced] in
theorem weightLatticeBasis_repr_steinbergDominantWeight_of_isPos {v : P.weylGroup}
    {i : b.support} (hi : b.IsPos (P.weylGroupToPerm v⁻¹ i.val)) :
    b.weightLatticeBasis.repr (b.steinbergDominantWeight v) i = 0 := by
  classical
  rw [b.steinbergDominantWeight_def, map_sum, Finset.sum_apply']
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hne : j ≠ i := fun heq ↦ (Finset.mem_filter.mp hj).2 (heq ▸ hi)
  simp [Basis.repr_self, hne]
omit [IsDomain R] [Finite ι] [P.IsCrystallographic] [P.IsReduced] in
/-- Every Steinberg dominant weight `b.steinbergDominantWeight v` is dominant integral. -/
theorem isDominantIntegral_steinbergDominantWeight (v : P.weylGroup) :
    b.IsDominantIntegral (b.steinbergDominantWeight v : M) :=
  b.isDominantIntegral_weightLattice_iff.mpr fun i ↦ by
    by_cases hi : b.IsPos (P.weylGroupToPerm v⁻¹ i.val)
    · rw [b.weightLatticeBasis_repr_steinbergDominantWeight_of_isPos hi]
    · rw [b.weightLatticeBasis_repr_steinbergDominantWeight_of_not_isPos hi]; norm_num
omit [IsDomain R] [Finite ι] [P.IsCrystallographic] [P.IsReduced] in
@[simp] theorem steinbergDominantWeight_one : b.steinbergDominantWeight 1 = 0 :=
  b.weightLatticeBasis.repr.injective <| Finsupp.ext fun i ↦ by
    rw [map_zero, Finsupp.zero_apply]
    exact b.weightLatticeBasis_repr_steinbergDominantWeight_of_isPos
      (by simpa using b.isPos_of_mem_support i.2)

/-- **Steinberg's basis weight** `e_v := v⁻¹ • ρ_v ∈ P.weightLattice`. -/
noncomputable def steinbergExpWeight (v : P.weylGroup) : P.weightLattice :=
  v⁻¹ • b.steinbergDominantWeight v
omit [IsDomain R] [Finite ι] [P.IsCrystallographic] [P.IsReduced] in
lemma steinbergExpWeight_def (v : P.weylGroup) :
    b.steinbergExpWeight v = v⁻¹ • b.steinbergDominantWeight v := (rfl)
omit [IsDomain R] [Finite ι] [P.IsCrystallographic] [P.IsReduced] in
@[simp] theorem steinbergExpWeight_one : b.steinbergExpWeight 1 = 0 := by
  simp [steinbergExpWeight_def]
private lemma isMinimalRightCosetRep_wallSet_steinbergDominantWeight (v : P.weylGroup) :
    b.IsMinimalRightCosetRep
      {i : b.support | P.coroot' (i : ι) (b.steinbergDominantWeight v : M) = 0} v := by
  rw [b.isMinimalRightCosetRep_iff_pos]; intro i hi; rw [TauCeti.mem_posRoots]; by_contra hneg
  have h1 := b.weightLatticeBasis_repr_steinbergDominantWeight_of_not_isPos hneg
  have hcor := b.weightLatticeBasis_repr (b.steinbergDominantWeight v) i
  rw [h1, Int.cast_one] at hcor; exact one_ne_zero (hcor.trans hi)
omit [IsDomain R] [Finite ι] [P.IsCrystallographic] [P.IsReduced] in
private lemma isDominantIntegral_add_steinberg
    (lam : {x : P.weightLattice // b.IsDominantIntegral (x : M)}) (v : P.weylGroup) :
    b.IsDominantIntegral ((lam.1 + b.steinbergDominantWeight v : P.weightLattice) : M) :=
  b.isDominantIntegral_weightLattice_iff.mpr fun i ↦ by
    rw [map_add, Finsupp.add_apply]
    exact add_nonneg (b.isDominantIntegral_weightLattice_iff.mp lam.2 i)
      (b.isDominantIntegral_weightLattice_iff.mp (b.isDominantIntegral_steinbergDominantWeight v) i)

/-- **Steinberg's unique decomposition lemma**: every `μ : P.weightLattice` decomposes uniquely as
`μ = v⁻¹ • (λ + b.steinbergDominantWeight v)` with `v : P.weylGroup` and `λ` dominant integral. -/
theorem existsUnique_steinberg_decomp (μ : P.weightLattice) :
    ∃! p : P.weylGroup × {x : P.weightLattice // b.IsDominantIntegral (x : M)},
      μ = p.1⁻¹ • (p.2.1 + b.steinbergDominantWeight p.1) := by
  obtain ⟨w₀, hw₀⟩ := b.exists_weylGroup_smul_isDominantIntegral μ.2
  set x : P.weightLattice := w₀ • μ; have hx : b.IsDominantIntegral (x : M) := hw₀
  set J : Set b.support := {i : b.support | P.coroot' (i : ι) (x : M) = 0}
  obtain ⟨⟨u₀, v⟩, ⟨hu₀, hv, hw₀_eq⟩, _⟩ :=
    b.existsUnique_mem_parabolic_mul_isMinimalRightCosetRep J w₀
  have hu₀_stab : u₀ • x = x := by
    rw [← MulAction.mem_stabilizer_iff, b.stabilizer_eq_parabolic_of_isDominantIntegral hx]
    exact hu₀
  have hvμ : v • μ = x := by
    have h1 : u₀ • (v • μ) = x := by rw [← mul_smul, ← hw₀_eq]
    rw [← inv_smul_smul u₀ (v • μ), h1]
    exact MulAction.mem_stabilizer_iff.mp (inv_mem (MulAction.mem_stabilizer_iff.mpr hu₀_stab))
  set lam : P.weightLattice := x - b.steinbergDominantWeight v
  have hlam : b.IsDominantIntegral (lam : M) :=
    b.isDominantIntegral_weightLattice_iff.mpr fun i ↦ by
      rw [map_sub, Finsupp.sub_apply]
      have hx_nn := b.isDominantIntegral_weightLattice_iff.mp hx i
      by_cases hi : b.IsPos (P.weylGroupToPerm v⁻¹ i.val)
      · rw [b.weightLatticeBasis_repr_steinbergDominantWeight_of_isPos hi, sub_zero]; exact hx_nn
      · rw [b.weightLatticeBasis_repr_steinbergDominantWeight_of_not_isPos hi]
        have hne0 : b.weightLatticeBasis.repr x i ≠ 0 := fun h0 ↦
          hi ((TauCeti.mem_posRoots P b _).mp ((b.isMinimalRightCosetRep_iff_pos).mp hv i <| by
            change P.coroot' (i : ι) (x : M) = 0
            rw [← b.weightLatticeBasis_repr x i, h0, Int.cast_zero]))
        omega
  refine ⟨⟨v, ⟨lam, hlam⟩⟩, by simp [lam, ← hvμ], ?_⟩
  rintro ⟨v', ⟨lam', hlam'⟩⟩ hμ'
  have hv'μ : v' • μ = lam' + b.steinbergDominantWeight v' := by rw [hμ', smul_inv_smul]
  have hx_eq : lam' + b.steinbergDominantWeight v' = x := Subtype.ext <| by
    have hrel : (v' * v⁻¹) • (x : M) =
        ((lam' + b.steinbergDominantWeight v' : P.weightLattice) : M) := by
      rw [mul_smul, ← coe_weylGroup_smul, ← coe_weylGroup_smul, ← hvμ, inv_smul_smul, hv'μ]
    have hdom := b.isDominantIntegral_iff.mp (b.isDominantIntegral_add_steinberg ⟨lam', hlam'⟩ v')
    exact ((TauCeti.weylGroup_smul_eq_self_of_dominantIntegral (b := b)
      (b.isDominantIntegral_iff.mp hx) (by simpa [hrel] using hdom)).symm.trans hrel).symm
  have hv'_min : b.IsMinimalRightCosetRep J v' := by
    rw [b.isMinimalRightCosetRep_iff_pos]; intro i hiJ; rw [TauCeti.mem_posRoots]; by_contra hneg
    have h1 := b.weightLatticeBasis_repr_steinbergDominantWeight_of_not_isPos hneg
    have hnn := b.isDominantIntegral_weightLattice_iff.mp hlam' i
    have hxi0 : b.weightLatticeBasis.repr x i = 0 :=
      Int.cast_injective (α := R) (by rw [b.weightLatticeBasis_repr, hiJ, Int.cast_zero])
    have hadd := congrArg (fun z ↦ b.weightLatticeBasis.repr z i) hx_eq
    rw [map_add, Finsupp.add_apply, h1, hxi0] at hadd; omega
  have hu'_mem : v' * v⁻¹ ∈ (TauCeti.weylCoxeterSystem P b).parabolic J := by
    rw [← b.stabilizer_eq_parabolic_of_isDominantIntegral hx, MulAction.mem_stabilizer_iff,
      mul_smul, ← hvμ, inv_smul_smul, hv'μ, hx_eq, hvμ]
  obtain ⟨_, _, huniq⟩ := b.existsUnique_mem_parabolic_mul_isMinimalRightCosetRep J v'
  have hvv' : v' = v := congrArg Prod.snd <|
    (huniq ⟨1, v'⟩ ⟨one_mem _, hv'_min, (one_mul v').symm⟩).trans
      (huniq ⟨v' * v⁻¹, v⟩ ⟨hu'_mem, hv, (inv_mul_cancel_right v' v).symm⟩).symm
  subst hvv'
  exact Prod.ext rfl (Subtype.ext (by simp only [lam, ← hx_eq, add_sub_cancel_right]))
private noncomputable def steinbergDecomp (μ : P.weightLattice) :
    P.weylGroup × {x : P.weightLattice // b.IsDominantIntegral (x : M)} :=
  (b.existsUnique_steinberg_decomp μ).choose
private lemma steinbergDecomp_spec (μ : P.weightLattice) :
    μ = (b.steinbergDecomp μ).1⁻¹ •
      ((b.steinbergDecomp μ).2.1 + b.steinbergDominantWeight (b.steinbergDecomp μ).1) :=
  (b.existsUnique_steinberg_decomp μ).choose_spec.1
private lemma steinbergDecomp_eq (v : P.weylGroup)
    (lam : {x : P.weightLattice // b.IsDominantIntegral (x : M)}) :
    b.steinbergDecomp (v⁻¹ • (lam.1 + b.steinbergDominantWeight v)) = (v, lam) :=
  ((b.existsUnique_steinberg_decomp _).choose_spec.2 ⟨v, lam⟩ rfl).symm
private noncomputable def steinbergRank (μ : P.weightLattice) : ℕ ×ₗ ℕ :=
  let u := (b.steinbergDecomp μ).1
  let x := (b.steinbergDecomp μ).2.1 + b.steinbergDominantWeight u
  toLex ((P.dominantWeightsBelow b (x : M)).card,
    (TauCeti.posRoots P b).ncard - (TauCeti.weylCoxeterSystem P b).length u)
private lemma steinberg_mul_triangular (k : Type*) [CommSemiring k] (v : P.weylGroup)
    (lam : {x : P.weightLattice // b.IsDominantIntegral (x : M)}) :
    have _ := P.finite_weylGroup
    let f : AddMonoidAlgebra k P.weightLattice :=
      P.expOrbitSum k lam.1 * AddMonoidAlgebra.single (b.steinbergExpWeight v) (1 : k)
    let μ₀ : P.weightLattice := v⁻¹ • (lam.1 + b.steinbergDominantWeight v)
    f.coeff μ₀ = 1 ∧
      ∀ μ : P.weightLattice, f.coeff μ ≠ 0 → μ ≠ μ₀ →
        b.steinbergRank μ < b.steinbergRank μ₀ := by
  classical
  have _ := P.finite_weylGroup
  set f := P.expOrbitSum k lam.1 * AddMonoidAlgebra.single (b.steinbergExpWeight v) (1 : k)
  set μ₀ := v⁻¹ • (lam.1 + b.steinbergDominantWeight v)
  have hcoeff_f : ∀ μ : P.weightLattice,
      f.coeff μ = (P.expOrbitSum k lam.1).coeff (μ - b.steinbergExpWeight v) := fun μ ↦ by
    conv_lhs => rw [← sub_add_cancel μ (b.steinbergExpWeight v)]
    rw [AddMonoidAlgebra.coeff_mul_single_add, mul_one]
  refine ⟨?_, ?_⟩
  · rw [hcoeff_f, show μ₀ - b.steinbergExpWeight v = v⁻¹ • lam.1 by
      simp [μ₀, b.steinbergExpWeight_def, smul_add]]
    exact P.coeff_expOrbitSum_of_mem k (P.smul_mem_weylWeightLatticeOrbit v⁻¹ lam.1)
  · intro μ hμ hne; rw [hcoeff_f] at hμ
    obtain ⟨w, hw⟩ := (P.mem_weylWeightLatticeOrbit).mp
      (by_contra fun hnot ↦ hμ (P.coeff_expOrbitSum_of_notMem k hnot))
    have hμ_eq : μ = w • lam.1 + v⁻¹ • b.steinbergDominantWeight v := by
      rw [← b.steinbergExpWeight_def, hw, sub_add_cancel]
    set u := (b.steinbergDecomp μ).1; set lam' := (b.steinbergDecomp μ).2
    set x := lam'.1 + b.steinbergDominantWeight u; set x₀ := lam.1 + b.steinbergDominantWeight v
    have hx_eq : u • μ = x := by
      simpa [u, lam', x] using congrArg (u • ·) (b.steinbergDecomp_spec μ)
    have hcone1 : (lam.1 : M) - ((u * w) • lam.1 : M) ∈ TauCeti.posRootCone P b :=
      TauCeti.sub_weylGroup_smul_mem_posRootCone_of_dominantIntegral (b := b)
        (b.isDominantIntegral_iff.mp lam.2) (u * w)
    have hcone2 : (b.steinbergDominantWeight v : M) -
        ((u * v⁻¹) • b.steinbergDominantWeight v : M) ∈ TauCeti.posRootCone P b :=
      TauCeti.sub_weylGroup_smul_mem_posRootCone_of_dominantIntegral (b := b)
        (b.isDominantIntegral_iff.mp (b.isDominantIntegral_steinbergDominantWeight v)) (u * v⁻¹)
    have hdiff_eq : (x₀ : M) - (x : M) =
        ((lam.1 : M) - ((u * w) • lam.1 : M)) +
          ((b.steinbergDominantWeight v : M) - ((u * v⁻¹) • b.steinbergDominantWeight v : M)) := by
      have hx_exp : (x : M) =
          ((u * w) • lam.1 : M) + ((u * v⁻¹) • b.steinbergDominantWeight v : M) := by
        rw [← hx_eq, hμ_eq, smul_add, Submodule.coe_add, coe_weylGroup_smul, coe_weylGroup_smul,
          ← mul_smul, ← mul_smul]; simp
      rw [hx_exp]; simp only [x₀, Submodule.coe_add]; abel
    have hbel : (x : M) ∈ P.dominantWeightsBelow b (x₀ : M) :=
      P.mem_dominantWeightsBelow.mpr ⟨hdiff_eq ▸ add_mem hcone1 hcone2,
        b.isDominantIntegral_iff.mp (b.isDominantIntegral_add_steinberg lam' u)⟩
    have hrank_μ₀ : b.steinbergRank μ₀ =
        toLex ((P.dominantWeightsBelow b (x₀ : M)).card,
          (TauCeti.posRoots P b).ncard - (TauCeti.weylCoxeterSystem P b).length v) := by
      dsimp only [steinbergRank]
      rw [b.steinbergDecomp_eq v lam]
    rw [hrank_μ₀, steinbergRank]
    by_cases hxx₀ : (x : M) = (x₀ : M)
    · have hzero : ((lam.1 : M) - ((u * w) • lam.1 : M)) +
          ((b.steinbergDominantWeight v : M) -
            ((u * v⁻¹) • b.steinbergDominantWeight v : M)) = 0 := by
        rw [← hdiff_eq, hxx₀, sub_self]
      have h1 := TauCeti.eq_zero_of_add_eq_zero_of_mem_posRootCone P b hcone1 hcone2 hzero
      have h2 : (b.steinbergDominantWeight v : M) -
          ((u * v⁻¹) • b.steinbergDominantWeight v : M) = 0 := by
        rw [h1, zero_add] at hzero; exact hzero
      have hz_mem : u * v⁻¹ ∈ (TauCeti.weylCoxeterSystem P b).parabolic
          {i : b.support | P.coroot' (i : ι) (b.steinbergDominantWeight v : M) = 0} := by
        rw [← b.stabilizer_eq_parabolic_of_isDominantIntegral
          (b.isDominantIntegral_steinbergDominantWeight v), MulAction.mem_stabilizer_iff]
        exact Subtype.ext (sub_eq_zero.mp h2).symm
      have hlen_add := b.length_mul_of_isMinimalRightCosetRep hz_mem
        (b.isMinimalRightCosetRep_wallSet_steinbergDominantWeight v)
      rw [inv_mul_cancel_right] at hlen_add
      have hne_uv : u ≠ v := fun huv ↦ hne <| by
        have h1' : v • (w • lam.1) = lam.1 := Subtype.ext <| by
          simpa [huv, mul_smul] using (sub_eq_zero.mp h1).symm
        have hw_lam : w • lam.1 = v⁻¹ • lam.1 := by
          calc w • lam.1 = v⁻¹ • (v • (w • lam.1)) := (inv_smul_smul v _).symm
            _ = v⁻¹ • lam.1 := by rw [h1']
        rw [hμ_eq, hw_lam, ← smul_add]
      have hz_pos : 0 < (TauCeti.weylCoxeterSystem P b).length (u * v⁻¹) := by
        rw [TauCeti.length_weylCoxeterSystem_eq]
        exact TauCeti.ncard_inversions_pos_of_ne_one (b := b) fun hz1 ↦
          hne_uv (mul_inv_eq_one.mp hz1)
      have hlu_le : (TauCeti.weylCoxeterSystem P b).length u ≤ (TauCeti.posRoots P b).ncard := by
        rw [TauCeti.length_weylCoxeterSystem_eq]
        exact Set.ncard_le_ncard (TauCeti.inversions_subset_posRoots P b u)
          (TauCeti.posRoots_finite P b)
      change toLex ((P.dominantWeightsBelow b (x : M)).card,
          (TauCeti.posRoots P b).ncard - (TauCeti.weylCoxeterSystem P b).length u) <
        toLex ((P.dominantWeightsBelow b (x₀ : M)).card,
          (TauCeti.posRoots P b).ncard - (TauCeti.weylCoxeterSystem P b).length v)
      rw [show (P.dominantWeightsBelow b (x : M)).card =
        (P.dominantWeightsBelow b (x₀ : M)).card from congrArg Finset.card (by rw [hxx₀])]
      exact Prod.Lex.right _ (by omega)
    · exact Prod.Lex.left _ _ <| Finset.card_lt_card <|
        P.dominantWeightsBelow_ssubset_of_mem_of_ne
          (b.isDominantIntegral_iff.mp (b.isDominantIntegral_add_steinberg lam v)) hbel hxx₀

/-- **Steinberg's freeness theorem (Steinberg 1975, Theorem 2.2)**: for any finite reduced
crystallographic root system `P` with base `b` over a characteristic-zero domain `R`, and any
commutative ring `k`, the Steinberg elements `e^{v⁻¹ • ρ_v}` (`v : P.weylGroup`) form a
`P.weylExpInvariants k`-basis of `AddMonoidAlgebra k P.weightLattice`. -/
noncomputable def steinbergBasis (k : Type*) [CommRing k] :
    Module.Basis P.weylGroup (P.weylExpInvariants k) (AddMonoidAlgebra k P.weightLattice) := by
  classical
  have _ := P.finite_weylGroup; let _ := Fintype.ofFinite P.weylGroup
  refine Module.Basis.mk
    (v := fun v : P.weylGroup ↦ AddMonoidAlgebra.single (b.steinbergExpWeight v) (1 : k)) ?_ ?_
  · rw [Fintype.linearIndependent_iff]; intro c hc; by_contra hne
    let Dom := {x : P.weightLattice // b.IsDominantIntegral (x : M)}
    let T : Finset (P.weylGroup × Dom) := Finset.univ.biUnion fun v ↦
      ((b.expOrbitSumBasis k).repr (c v)).support.map
        ⟨fun lam ↦ (v, lam), fun _ _ h ↦ by simpa using h⟩
    have hT : T.Nonempty := by
      obtain ⟨v, hv⟩ : ∃ v, c v ≠ 0 := by by_contra! hall; exact hne hall
      obtain ⟨lam, hlam⟩ := Finsupp.support_nonempty_iff.mpr fun h0 ↦
        hv ((b.expOrbitSumBasis k).repr.injective (h0.trans (map_zero _).symm))
      exact ⟨(v, lam), Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v,
        Finset.mem_map.mpr ⟨lam, hlam, rfl⟩⟩⟩
    obtain ⟨⟨v₀, lam₀⟩, hp₀_mem, hp₀_max⟩ := T.exists_max_image
      (fun p ↦ b.steinbergRank (p.1⁻¹ • (p.2.1 + b.steinbergDominantWeight p.1))) hT
    set μ₀ := v₀⁻¹ • (lam₀.1 + b.steinbergDominantWeight v₀)
    have hexp : ∑ v : P.weylGroup, c v • AddMonoidAlgebra.single (b.steinbergExpWeight v) (1 : k) =
        ∑ p ∈ T, ((b.expOrbitSumBasis k).repr (c p.1) p.2) •
          (P.expOrbitSum k p.2.1 * AddMonoidAlgebra.single (b.steinbergExpWeight p.1) (1 : k)) := by
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun v _ ↦ ?_; rw [Finset.sum_map]
        conv_lhs => rw [← (b.expOrbitSumBasis k).linearCombination_repr (c v),
          Finsupp.linearCombination_apply, Finsupp.sum]
        rw [Subalgebra.smul_def, AddSubmonoidClass.coe_finsetSum, smul_eq_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun lam _ ↦ ?_
        rw [Subalgebra.coe_smul, b.expOrbitSumBasis_apply, smul_mul_assoc]; rfl
      · intro v₁ _ v₂ _ hne'; change Disjoint _ _; rw [Finset.disjoint_left]
        rintro ⟨v, lam⟩ h₁ h₂; simp only [Finset.mem_map] at h₁ h₂
        obtain ⟨_, _, h1eq⟩ := h₁; obtain ⟨_, _, h2eq⟩ := h₂
        exact hne' ((congrArg Prod.fst h1eq).trans (congrArg Prod.fst h2eq).symm)
    have hcoeff0 : (∑ p ∈ T, ((b.expOrbitSumBasis k).repr (c p.1) p.2) •
        (P.expOrbitSum k p.2.1 * AddMonoidAlgebra.single (b.steinbergExpWeight p.1) (1 : k))).coeff
          μ₀ = 0 := by rw [← hexp, hc]; simp
    rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply',
      Finset.sum_eq_single_of_mem (v₀, lam₀) hp₀_mem fun p hp hne_p ↦ ?_] at hcoeff0
    · rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
        (b.steinberg_mul_triangular k v₀ lam₀).1, mul_one] at hcoeff0
      simp only [T, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map] at hp₀_mem
      obtain ⟨v', lam', hsupp, heq⟩ := hp₀_mem
      have hv' : v' = v₀ := congrArg Prod.fst heq; have hlam' : lam' = lam₀ := congrArg Prod.snd heq
      subst hv'; subst hlam'; exact Finsupp.mem_support_iff.mp hsupp hcoeff0
    · rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]; by_contra hnz
      have hμ_ne : μ₀ ≠ p.1⁻¹ • (p.2.1 + b.steinbergDominantWeight p.1) := fun heq ↦ by
        have hd := congrArg b.steinbergDecomp heq
        rw [b.steinbergDecomp_eq v₀ lam₀, b.steinbergDecomp_eq p.1 p.2] at hd; exact hne_p hd.symm
      exact ((b.steinberg_mul_triangular k p.1 p.2).2 μ₀ (right_ne_zero_of_mul hnz) hμ_ne).not_ge
        (hp₀_max p hp)
  · rw [top_le_iff]
    set S₀ := Submodule.span (P.weylExpInvariants k)
      (Set.range fun v : P.weylGroup ↦ AddMonoidAlgebra.single (b.steinbergExpWeight v) (1 : k))
    have hsc : ∀ (y : P.weightLattice) (r : k),
        AddMonoidAlgebra.single y r =
          algebraMap k (P.weylExpInvariants k) r • AddMonoidAlgebra.single y (1 : k) := fun y r ↦ by
      rw [Subalgebra.smul_def, Algebra.algebraMap_eq_smul_one, smul_eq_mul, Subalgebra.coe_smul,
        Subalgebra.coe_one, smul_mul_assoc, one_mul, AddMonoidAlgebra.smul_single, smul_eq_mul,
        mul_one]
    have hsingle : ∀ μ : P.weightLattice, AddMonoidAlgebra.single μ (1 : k) ∈ S₀ := fun μ ↦ by
      induction hrank : b.steinbergRank μ using WellFoundedLT.induction generalizing μ with
      | ind r ih =>
        set v := (b.steinbergDecomp μ).1; set lam := (b.steinbergDecomp μ).2
        have hμ_eq := b.steinbergDecomp_spec μ
        set g := P.expOrbitSum k lam.1 * AddMonoidAlgebra.single (b.steinbergExpWeight v) (1 : k)
        have hg : g ∈ S₀ := Submodule.smul_mem S₀
          ⟨P.expOrbitSum k lam.1, P.expOrbitSum_mem_weylExpInvariants k lam.1⟩
          (Submodule.subset_span ⟨v, rfl⟩)
        set rem := g - AddMonoidAlgebra.single μ (1 : k)
        have hrem : rem ∈ S₀ := by
          have heq : rem = ∑ y ∈ rem.coeff.support,
              algebraMap k (P.weylExpInvariants k) (rem.coeff y) •
                AddMonoidAlgebra.single y (1 : k) := by
            refine AddMonoidAlgebra.ext <| Finsupp.ext fun z ↦ ?_
            rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
            have ht : ∀ y, (algebraMap k (P.weylExpInvariants k) (rem.coeff y) •
                AddMonoidAlgebra.single y (1 : k)).coeff z = if y = z then rem.coeff y else 0 :=
              fun y ↦ by rw [← hsc, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
            simp only [ht, Finset.sum_ite_eq', Finsupp.mem_support_iff, ite_not]
            split_ifs with hz <;> [exact hz; rfl]
          rw [heq]; refine Submodule.sum_mem S₀ fun y hy ↦ Submodule.smul_mem S₀ _ ?_
          have hy0 : rem.coeff y ≠ 0 := Finsupp.mem_support_iff.mp hy
          have htri := b.steinberg_mul_triangular k v lam
          have hy_ne : y ≠ μ := fun heq ↦ hy0 <| by
            subst heq
            have hg1 : g.coeff y = 1 := by have h1 := htri.1; rw [← hμ_eq] at h1; exact h1
            simp [rem, hg1]
          have hg_ne : g.coeff y ≠ 0 := fun h0 ↦ hy0 <| by
            simp [rem, h0, AddMonoidAlgebra.coeff_single, hy_ne.symm]
          have hlt : b.steinbergRank y < r := by
            rw [← hrank]; have h2 := htri.2 y hg_ne (by rwa [← hμ_eq]); rwa [← hμ_eq] at h2
          exact ih _ hlt y rfl
        rw [show AddMonoidAlgebra.single μ (1 : k) = g - rem by simp [rem]]
        exact Submodule.sub_mem S₀ hg hrem
    refine eq_top_iff.mpr fun f _ ↦ ?_
    have hmem : ∀ f : AddMonoidAlgebra k P.weightLattice, f ∈ S₀ := fun f ↦ by
      induction f using AddMonoidAlgebra.induction_linear with
      | zero => exact zero_mem S₀
      | add _ _ h₁ h₂ => exact add_mem h₁ h₂
      | single μ c => rw [hsc]; exact Submodule.smul_mem S₀ _ (hsingle μ)
    exact hmem f
@[simp] theorem steinbergBasis_apply (k : Type*) [CommRing k] (v : P.weylGroup) :
    b.steinbergBasis k v = AddMonoidAlgebra.single (b.steinbergExpWeight v) (1 : k) := by
  simp [steinbergBasis]
include b in
/-- `AddMonoidAlgebra k P.weightLattice` is a free module over `P.weylExpInvariants k`. -/
theorem free_addMonoidAlgebra_weightLattice_over_invariants (k : Type*) [CommRing k] :
    Module.Free (P.weylExpInvariants k) (AddMonoidAlgebra k P.weightLattice) :=
  Module.Free.of_basis (b.steinbergBasis k)
include b in
/-- `AddMonoidAlgebra k P.weightLattice` is a finite module over `P.weylExpInvariants k`. -/
theorem finite_addMonoidAlgebra_weightLattice_over_invariants (k : Type*) [CommRing k] :
    Module.Finite (P.weylExpInvariants k) (AddMonoidAlgebra k P.weightLattice) :=
  have _ := P.finite_weylGroup; Module.Finite.of_basis (b.steinbergBasis k)
include b in
/-- Over any nontrivial commutative ring `k`, `k[Λ_W(P)]` has rank `|W|` over `k[Λ_W(P)]^W`. -/
theorem finrank_addMonoidAlgebra_weightLattice_over_invariants (k : Type*) [CommRing k]
    [Nontrivial k] :
    Module.finrank (P.weylExpInvariants k) (AddMonoidAlgebra k P.weightLattice) =
      Nat.card P.weylGroup := by
  have _ := P.finite_weylGroup
  have _ : Nontrivial (P.weylExpInvariants k) :=
    ⟨⟨0, 1, fun h01 ↦ zero_ne_one (α := k) <| by
      simpa using congrArg (fun a : P.weylExpInvariants k ↦ a.1.coeff 0) h01⟩⟩
  exact Module.finrank_eq_nat_card_basis (b.steinbergBasis k)

/-! ### 5. Exponential coinvariant algebra and regular representation theorem -/

/-- **Explicit `k`-basis of the exponential coinvariant algebra**: the quotient images of
`b.steinbergBasis k` form a `k`-basis of `k[Λ_W(P)] ⧸ P.expCoinvariantIdeal ε`. -/
noncomputable def expCoinvariantBasis {k : Type*} [CommRing k]
    (ε : P.weylExpInvariants k →ₐ[k] k) :
    Module.Basis P.weylGroup k
      (AddMonoidAlgebra k P.weightLattice ⧸ P.expCoinvariantIdeal ε) := by
  have _ := P.finite_weylGroup; let _ := Fintype.ofFinite P.weylGroup
  have hker_all : ∀ f ∈ P.expCoinvariantIdeal ε,
      ∀ v : P.weylGroup, (b.steinbergBasis k).repr f v ∈ RingHom.ker ε.toRingHom := fun f hf ↦ by
    rw [P.expCoinvariantIdeal_def] at hf
    refine Submodule.span_induction (p := fun g _ ↦
        ∀ v : P.weylGroup, (b.steinbergBasis k).repr g v ∈ RingHom.ker ε.toRingHom) ?_
      (fun _ ↦ by simp) (fun _ _ _ _ hx hy v ↦ by
        rw [map_add, Finsupp.add_apply]; exact add_mem (hx v) (hy v)) ?_ hf
    · rintro _ ⟨a, ha, rfl⟩ v
      have hmul : (P.weylExpInvariants k).val.toRingHom a =
          a • (1 : AddMonoidAlgebra k P.weightLattice) := by simp [Subalgebra.smul_def]
      rw [hmul, map_smul, Finsupp.smul_apply, smul_eq_mul]; exact Ideal.mul_mem_right _ _ ha
    · intro s g _ hg v
      have hsplit : s • g =
          ∑ w : P.weylGroup, (b.steinbergBasis k).repr g w • (s * b.steinbergBasis k w) := by
        conv_lhs => rw [← (b.steinbergBasis k).sum_repr g]
        rw [smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun w _ ↦ by simp [Subalgebra.smul_def, mul_left_comm]
      rw [hsplit, map_sum, Finset.sum_apply']
      refine Ideal.sum_mem _ fun w _ ↦ ?_
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul]; exact Ideal.mul_mem_right _ _ (hg w)
  refine Module.Basis.mk
    (v := fun v : P.weylGroup ↦
      Ideal.Quotient.mk (P.expCoinvariantIdeal ε) (b.steinbergBasis k v)) ?_ ?_
  · rw [Fintype.linearIndependent_iff]; intro c hc v
    have hmem : ∑ w : P.weylGroup,
        algebraMap k (P.weylExpInvariants k) (c w) • b.steinbergBasis k w ∈
          P.expCoinvariantIdeal ε := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum]
      refine (Finset.sum_congr rfl fun w _ ↦ ?_).trans hc
      rw [P.mk_smul_eq_eval_smul ε, AlgHom.commutes, Algebra.algebraMap_self,
        RingHom.id_apply]
    have hv := hker_all _ hmem v; rw [map_sum, Finset.sum_apply'] at hv
    have hsum : ∑ w : P.weylGroup,
        (b.steinbergBasis k).repr (algebraMap k (P.weylExpInvariants k) (c w) •
          b.steinbergBasis k w) v = algebraMap k (P.weylExpInvariants k) (c v) := by
      rw [Finset.sum_eq_single v
        (fun w _ hne ↦ by
          rw [map_smul, Finsupp.smul_apply, Basis.repr_self, Finsupp.single_eq_of_ne hne.symm,
            smul_zero]) (fun h ↦ (h (Finset.mem_univ v)).elim)]
      rw [map_smul, Finsupp.smul_apply, Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul,
        mul_one]
    rw [hsum, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes,
      Algebra.algebraMap_self, RingHom.id_apply] at hv
    exact hv
  · intro q _; obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hrepr : Ideal.Quotient.mk (P.expCoinvariantIdeal ε) f =
        ∑ v : P.weylGroup, ε ((b.steinbergBasis k).repr f v) •
          Ideal.Quotient.mk (P.expCoinvariantIdeal ε) (b.steinbergBasis k v) := by
      conv_lhs => rw [← (b.steinbergBasis k).sum_repr f]
      rw [map_sum]; exact Finset.sum_congr rfl fun v _ ↦ P.mk_smul_eq_eval_smul ε _ _
    rw [hrepr]
    exact Submodule.sum_mem _ fun v _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, rfl⟩)
@[simp] theorem expCoinvariantBasis_apply {k : Type*} [CommRing k]
    (ε : P.weylExpInvariants k →ₐ[k] k) (v : P.weylGroup) :
    b.expCoinvariantBasis ε v =
      Ideal.Quotient.mk (P.expCoinvariantIdeal ε) (b.steinbergBasis k v) := by
  simp [expCoinvariantBasis]
@[simp] theorem expCoinvariantBasis_repr_mk {k : Type*} [CommRing k]
    (ε : P.weylExpInvariants k →ₐ[k] k) (f : AddMonoidAlgebra k P.weightLattice)
    (v : P.weylGroup) :
    (b.expCoinvariantBasis ε).repr (Ideal.Quotient.mk (P.expCoinvariantIdeal ε) f) v =
      ε ((b.steinbergBasis k).repr f v) := by
  have _ := P.finite_weylGroup; let _ := Fintype.ofFinite P.weylGroup
  have hmk : Ideal.Quotient.mk (P.expCoinvariantIdeal ε) f =
      ∑ w : P.weylGroup, ε ((b.steinbergBasis k).repr f w) • b.expCoinvariantBasis ε w := by
    conv_lhs => rw [← (b.steinbergBasis k).sum_repr f]
    rw [map_sum]; exact Finset.sum_congr rfl fun w _ ↦ by
      rw [b.expCoinvariantBasis_apply, P.mk_smul_eq_eval_smul ε]
  rw [hmk, map_sum, Finset.sum_apply', Finset.sum_eq_single v
    (fun w _ hne ↦ by
      rw [map_smul, Finsupp.smul_apply, Basis.repr_self, Finsupp.single_eq_of_ne hne.symm,
        smul_zero]) (fun h ↦ (h (Finset.mem_univ v)).elim)]
  rw [map_smul, Finsupp.smul_apply, Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]
include b in
/-- Over any nontrivial commutative ring `k`, `k[Λ_W(P)] ⧸ P.expCoinvariantIdeal ε` has `k`-rank
`|W|`. -/
theorem finrank_expCoinvariant {k : Type*} [CommRing k] [Nontrivial k]
    (ε : P.weylExpInvariants k →ₐ[k] k) :
    Module.finrank k (AddMonoidAlgebra k P.weightLattice ⧸ P.expCoinvariantIdeal ε) =
      Nat.card P.weylGroup :=
  have _ := P.finite_weylGroup; Module.finrank_eq_nat_card_basis (b.expCoinvariantBasis ε)
omit [IsDomain R] [P.IsCrystallographic] [P.IsReduced] in
include b in
/-- **Vanishing of non-identity traces over invariants**: over an integral domain `k`, every
`w ≠ 1` in `P.weylGroup` has trace zero as a `P.weylExpInvariants k`-linear endomorphism of
`AddMonoidAlgebra k P.weightLattice`. -/
theorem trace_weylExpOverInvariants_eq_zero {k : Type*} [CommRing k] [IsDomain k]
    {w : P.weylGroup} (hw : w ≠ 1) :
    LinearMap.trace (P.weylExpInvariants k) (AddMonoidAlgebra k P.weightLattice)
      (P.weylExpOverInvariants k w) = 0 := by
  have _ := P.finite_weylGroup
  have _ : UniqueSums P.weightLattice :=
    (b.weightLatticeBasis.repr.toAddEquiv).uniqueSums_iff.mpr inferInstance
  have _ : IsDomain (AddMonoidAlgebra k P.weightLattice) := inferInstance
  have _ : IsDomain (P.weylExpInvariants k) := inferInstance
  have _ : Algebra.IsIntegral (P.weylExpInvariants k) (AddMonoidAlgebra k P.weightLattice) :=
    P.isIntegral_addMonoidAlgebra_weightLattice k
  obtain ⟨i, hi⟩ : ∃ i : b.support, w • b.weightLatticeBasis i ≠ b.weightLatticeBasis i := by
    by_contra! hfix; apply hw; apply Subtype.ext; apply RootPairing.Equiv.weightHom_injective P
    apply LinearEquiv.toLinearMap_injective
    refine b.fundamentalWeightBasis.ext fun i ↦ ?_
    have hM := congrArg Subtype.val (hfix i)
    rw [coe_weylGroup_smul, b.coe_weightLatticeBasis] at hM
    exact hM
  let σ : AddMonoidAlgebra k P.weightLattice →ₐ[P.weylExpInvariants k]
      AddMonoidAlgebra k P.weightLattice :=
    { (P.weylExpAlgEquiv k w).toRingHom with
      commutes' := fun a ↦ (P.mem_weylExpInvariants_iff k).mp a.2 w }
  have hσ : σ.toLinearMap = P.weylExpOverInvariants k w := LinearMap.ext fun _ ↦ rfl
  set y : AddMonoidAlgebra k P.weightLattice :=
    AddMonoidAlgebra.single (b.weightLatticeBasis i) (1 : k)
  have hd : σ y - y ≠ 0 := fun h0 ↦ one_ne_zero (α := k) <| by
    have hc := congrArg (fun f : AddMonoidAlgebra k P.weightLattice ↦
      f.coeff (b.weightLatticeBasis i)) h0
    have hσy : σ y = AddMonoidAlgebra.single (w • b.weightLatticeBasis i) (1 : k) :=
      P.weylExpAlgEquiv_single k w (b.weightLatticeBasis i) 1
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hσy, AddMonoidAlgebra.coeff_single,
      AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hi.symm, Finsupp.single_eq_same,
      zero_sub, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, neg_eq_zero] at hc
    exact hc
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot <|
    Ideal.under_ne_bot_of_integral_mem hd (Ideal.mem_span_singleton_self _)
      (Algebra.IsIntegral.isIntegral (R := P.weylExpInvariants k) _)
  have h := σ.mul_trace_toLinearMap_eq_zero_of_mem_span ha
  rw [hσ] at h; exact (mul_eq_zero.mp h).resolve_left ha0
include b in
/-- **Trace transfer to the exponential coinvariant algebra**: the `k`-trace of `w : P.weylGroup`
on `k[Λ_W(P)] ⧸ I_ε` equals `ε` evaluated on its `k[Λ_W(P)]^W`-trace on `k[Λ_W(P)]`. -/
theorem trace_expCoinvariantRep {k : Type*} [CommRing k]
    (ε : P.weylExpInvariants k →ₐ[k] k) (w : P.weylGroup) :
    LinearMap.trace k _ (P.expCoinvariantRep ε w) =
      ε (LinearMap.trace (P.weylExpInvariants k) (AddMonoidAlgebra k P.weightLattice)
        (P.weylExpOverInvariants k w)) := by
  classical
  have _ := P.finite_weylGroup; let _ := Fintype.ofFinite P.weylGroup
  rw [LinearMap.trace_eq_matrix_trace k (b.expCoinvariantBasis ε),
    LinearMap.trace_eq_matrix_trace (P.weylExpInvariants k) (b.steinbergBasis k),
    Matrix.trace, Matrix.trace, map_sum]
  exact Finset.sum_congr rfl fun v _ ↦ by
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, b.expCoinvariantBasis_apply,
      P.expCoinvariantRep_mk, b.expCoinvariantBasis_repr_mk, P.weylExpOverInvariants_apply]
include b in
/-- **Character of the exponential coinvariant representation**: over any field `k`, the character
of `P.expCoinvariantRep ε` is `|W|` at `w = 1` and `0` for `w ≠ 1`. -/
theorem character_expCoinvariantRep {k : Type*} [Field k] [DecidableEq P.weylGroup]
    (ε : P.weylExpInvariants k →ₐ[k] k) (w : P.weylGroup) :
    (P.expCoinvariantRep ε).character w = if w = 1 then (Nat.card P.weylGroup : k) else 0 := by
  have _ := P.finite_weylGroup
  have _ : Module.Finite k (AddMonoidAlgebra k P.weightLattice ⧸ P.expCoinvariantIdeal ε) :=
    Module.Finite.of_basis (b.expCoinvariantBasis ε)
  split_ifs with hw
  · rw [hw, Representation.character, map_one, LinearMap.trace_one, b.finrank_expCoinvariant ε]
  · rw [Representation.character, b.trace_expCoinvariantRep ε w,
      b.trace_weylExpOverInvariants_eq_zero hw, map_zero]
include b in
/-- **Exponential coinvariant regular representation theorem**: over any field `k` of
characteristic zero and for any `ε : P.weylExpInvariants k →ₐ[k] k`, `P.expCoinvariantRep ε` is
equivalent to the left regular representation `Representation.leftRegular k P.weylGroup`. -/
theorem nonempty_equiv_expCoinvariantRep_leftRegular {k : Type*} [Field k] [CharZero k]
    (ε : P.weylExpInvariants k →ₐ[k] k) :
    Nonempty ((P.expCoinvariantRep ε).Equiv (Representation.leftRegular k P.weylGroup)) := by
  classical
  have _ := P.finite_weylGroup
  have _ : FiniteDimensional k (AddMonoidAlgebra k P.weightLattice ⧸ P.expCoinvariantIdeal ε) :=
    Module.Finite.of_basis (b.expCoinvariantBasis ε)
  have _ : NeZero (Nat.card P.weylGroup : k) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  refine Representation.nonempty_equiv_of_character_eq_of_isSemisimpleRepresentation _ _ <|
    funext fun w ↦ ?_
  rw [b.character_expCoinvariantRep ε w, TauCeti.char_ofMulAction]; split_ifs with hw <;> simp [hw]
end BaseFull
end Base
/-! ### 6. Concrete `A₂` non-vacuity witness -/
open TauCeti.DynkinType in
/-- **Concrete `A₂` witness for exponential invariants, Steinberg freeness, and coinvariant
regularity**: for the rational `A₂` root system over `ℚ` with its Bourbaki base and augmentation
`ε₁ : ℚ[Λ_W]^W →ₐ[ℚ] ℚ`, `|W| = 6`, `ℚ[Λ_W]^W` is a polynomial ring in `2` variables (Krull
dimension `2`), `ℚ[Λ_W]` is free of rank `6` over `ℚ[Λ_W]^W`, and the exponential coinvariant
algebra has dimension `6` and is equivalent to `Representation.leftRegular ℚ P.weylGroup`. -/
theorem exponentialInvariant_witness_A_two :
    let ht : (A 2).Valid := by decide
    let P := (A 2).rationalRootSystem ht
    let b := (A 2).rationalBase ht
    let ε := P.expAugmentation ℚ
    Nat.card P.weylGroup = 6 ∧ Nonempty (MvPolynomial b.support ℚ ≃ₐ[ℚ] P.weylExpInvariants ℚ) ∧
      ringKrullDim (P.weylExpInvariants ℚ) = 2 ∧
      Module.finrank (P.weylExpInvariants ℚ) (AddMonoidAlgebra ℚ P.weightLattice) = 6 ∧
      Module.finrank ℚ (AddMonoidAlgebra ℚ P.weightLattice ⧸ P.expCoinvariantIdeal ε) = 6 ∧
      Nonempty ((P.expCoinvariantRep ε).Equiv (Representation.leftRegular ℚ P.weylGroup)) := by
  have ht : (A 2).Valid := by decide
  let P := (A 2).rationalRootSystem ht; let b := (A 2).rationalBase ht
  let ε := P.expAugmentation ℚ
  have hcardW : Nat.card P.weylGroup = 6 :=
    TauCeti.card_weylGroup_of_hasCartanType_A_two P b (hasCartanType_rationalRootSystem (A 2) ht)
  have hcardS : Fintype.card b.support = 2 := by
    rw [Fintype.card_coe, support_rationalBase]; exact card_support_simplyConnectedBase (A 2) ht
  refine ⟨hcardW, ⟨b.mvPolynomialEquivWeylExpInvariants ℚ⟩, ?_, ?_, ?_,
    b.nonempty_equiv_expCoinvariantRep_leftRegular ε⟩
  · rw [b.ringKrullDim_weylExpInvariants ℚ, hcardS]; rfl
  · rw [b.finrank_addMonoidAlgebra_weightLattice_over_invariants ℚ, hcardW]
  · rw [b.finrank_expCoinvariant ε, hcardW]
end RootPairing
