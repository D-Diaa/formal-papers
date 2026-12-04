module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Root.Subgroup

import Mathlib.NumberTheory.Padics.PadicVal.Basic
import TauCeti.Algebra.AlgebraicGroup.Chevalley.BigCell.Weyl
import TauCeti.Algebra.Group.Hom.Rational
import TauCeti.Algebra.Lie.Sl2.Associative
import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.RootSubgroup.OrderedProduct
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.WeightDegree

/-!
# Root Operator Primitivity and Ordered-Product Injectivity

For any valid Dynkin type `t` and any Chevalley datum `D : t.ChevalleyDatum ht`, this module
proves Bézout primitivity of every integral root operator `chevalleyRootOp D γ` on `D.lattice`
over `ℤ`, using extremal `sl₂`-weight vectors, `f^(N) e^(N) v = v`, and Legendre's factorial
valuation bound `multiplicity p (N!) < N`.

As immediate consequences over every commutative ring `A`, we obtain faithfulness of base-changed
root operators (`smul_baseChange_chevalleyRootOp_eq_zero_iff`), injectivity of ordered positive
and negative root products (`list_prod_map_rootSubgroupPoints_pos_inj`,
`list_prod_map_rootSubgroupPoints_neg_inj`), and injectivity of every root subgroup
(`rootSubgroupPoints_injective`).

## Main declarations

* `AlgebraicGeometry.Parahoric.chevalleyRootOp`: the integral root operator `ρ(e_γ)` restricted
  to the admissible lattice `D.lattice`.
* `AlgebraicGeometry.Parahoric.not_prime_dvd_chevalleyRootOp`: no prime `p` divides every matrix
  entry of `chevalleyRootOp D γ` in the admissible weight basis `D.basis`.
* `AlgebraicGeometry.Parahoric.exists_bezout_chevalleyRootOp`: Bézout primitivity of
  `chevalleyRootOp D γ` supported on weight pairs `D.weight r = D.weight s + root γ`.
* `AlgebraicGeometry.Parahoric.chevalleyRootOp_ne_zero`: non-vanishing witness showing every
  integral root operator `chevalleyRootOp D γ` is nonzero.
* `AlgebraicGeometry.Parahoric.smul_baseChange_chevalleyRootOp_eq_zero_iff`: faithfulness of the
  base-changed root operator `LinearMap.baseChange A (chevalleyRootOp D γ)` over any commutative
  ring `A`.
* `AlgebraicGeometry.Parahoric.list_prod_map_rootSubgroupPoints_pos_inj` and
  `AlgebraicGeometry.Parahoric.list_prod_map_rootSubgroupPoints_neg_inj`: injectivity of ordered
  products of distinct positive or negative root-subgroup elements over any commutative ring `A`.
* `AlgebraicGeometry.Parahoric.rootSubgroupPoints_injective`: injectivity of every root-subgroup
  homomorphism `D.rootSubgroupPoints γ A`.
-/

public section

open CategoryTheory Multiplicative TensorProduct TauCeti
open TauCeti.DynkinType TauCeti.UniversalEnvelopingAlgebra

namespace AlgebraicGeometry.Parahoric

universe v

attribute [local instance high] Algebra.toModule
attribute [local instance 100] LieRing.ofAssociativeRing

variable {t : DynkinType} {ht : t.Valid}

/-- The integral root operator `ρ(e_γ)` restricted to the admissible lattice `D.lattice`. -/
noncomputable def chevalleyRootOp (D : t.ChevalleyDatum ht) (γ : Fin t.numRoots) :
    Module.End ℤ D.lattice :=
  kostantRootOperator (t.chevalleySystem ht) (t.lieBasis ht).h D.representation D.lattice
    (kostantForm_chevalleySystem_smul_mem D.representation D.lattice
      D.representation_mem_lattice D.isNilpotent_representation_rootGenerator) γ

/-- Definitional equation expressing `chevalleyRootOp D γ` as the Kostant root operator on
`D.lattice`. -/
theorem chevalleyRootOp_def (D : t.ChevalleyDatum ht) (γ : Fin t.numRoots) :
    chevalleyRootOp D γ =
      kostantRootOperator (t.chevalleySystem ht) (t.lieBasis ht).h D.representation D.lattice
        (kostantForm_chevalleySystem_smul_mem D.representation D.lattice
          D.representation_mem_lattice D.isNilpotent_representation_rootGenerator) γ := by rfl

/-- Coercing `chevalleyRootOp D γ x` into `D.carrier` agrees with the action of the pinned
Chevalley root generator `t.chevalleySystem ht γ` via `D.representation`. -/
@[simp]
theorem coe_chevalleyRootOp_apply (D : t.ChevalleyDatum ht) (γ : Fin t.numRoots)
    (x : D.lattice) :
    ((chevalleyRootOp D γ x : D.lattice) : D.carrier) =
      D.representation (_root_.UniversalEnvelopingAlgebra.ι ℚ (t.chevalleySystem ht γ))
        (x : D.carrier) := by
  rw [chevalleyRootOp_def, coe_kostantRootOperator_apply]

private theorem sl2_f_apply_dividedPower_succ_e {V : Type*} [AddCommGroup V] [Module ℚ V]
    {H E F : Module.End ℚ V} (hef : E * F - F * E = H) (hhe : H * E - E * H = 2 • E)
    {v : V} {N : ℕ} (hvH : H v = (-(N : ℚ)) • v) (hvF : F v = 0) (n : ℕ) :
    F (Associative.dividedPower (n + 1) E v) =
      (((N : ℚ) - (n : ℚ)) • Associative.dividedPower n E v) := by
  have hrel := congrArg (fun T : Module.End ℚ V => T v)
    (Sl2.f_mul_dividedPower_succ_e hef hhe n)
  simp only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.add_apply,
    hvF, map_zero, zero_sub, hvH] at hrel
  have hnat : ((n : Module.End ℚ V) v) = (n : ℚ) • v := by
    rw [← nsmul_one, LinearMap.smul_apply, one_apply_eq_self, Nat.cast_smul_eq_nsmul]
  rw [hnat] at hrel
  have hadd : (-(N : ℚ)) • v + (n : ℚ) • v = (-((N : ℚ) - (n : ℚ))) • v := by
    rw [← add_smul]; congr 1; ring
  rw [hadd, map_smul, neg_smul, neg_neg] at hrel
  exact hrel

private theorem sl2_pow_f_apply_dividedPower_e {V : Type*} [AddCommGroup V] [Module ℚ V]
    {H E F : Module.End ℚ V} (hef : E * F - F * E = H) (hhe : H * E - E * H = 2 • E)
    {v : V} {N : ℕ} (hvH : H v = (-(N : ℚ)) • v) (hvF : F v = 0) :
    ∀ k ≤ N, (F ^ k) (Associative.dividedPower N E v) =
      (k.factorial : ℚ) • Associative.dividedPower (N - k) E v := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have hle : k ≤ N := Nat.le_of_succ_le hk
    rw [pow_succ', mul_apply_eq_comp, ih hle, map_smul]
    have hsub : N - k = (N - (k + 1)) + 1 := by omega
    rw [hsub, sl2_f_apply_dividedPower_succ_e hef hhe hvH hvF, smul_smul]
    congr 1
    have hcast : (N : ℚ) - ((N - (k + 1) : ℕ) : ℚ) = (k + 1 : ℚ) := by
      exact_mod_cast (show (N : ℤ) - (N - (k + 1) : ℕ) = k + 1 by omega)
    rw [hcast, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring

private theorem sl2_dividedPower_f_apply_dividedPower_e {V : Type*} [AddCommGroup V] [Module ℚ V]
    {H E F : Module.End ℚ V} (hef : E * F - F * E = H) (hhe : H * E - E * H = 2 • E)
    {v : V} {N : ℕ} (hvH : H v = (-(N : ℚ)) • v) (hvF : F v = 0) :
    Associative.dividedPower N F (Associative.dividedPower N E v) = v := by
  rw [Associative.dividedPower_def, LinearMap.smul_apply,
    sl2_pow_f_apply_dividedPower_e hef hhe hvH hvF N le_rfl, Nat.sub_self,
    Associative.dividedPower_zero, one_apply_eq_self, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)), one_smul]

private theorem exists_weight_lt_zero (D : t.ChevalleyDatum ht) (i : Fin t.rank) :
    ∃ j : Fin D.dim, D.weight j i < 0 := by
  have hne0 : ∃ j₀ : Fin D.dim, D.weight j₀ i ≠ 0 := by
    by_contra hall
    push Not at hall
    have hzero : D.representation (_root_.UniversalEnvelopingAlgebra.ι ℚ ((t.lieBasis ht).h i)) =
        0 := by
      have hspan : Submodule.span ℚ (Set.range fun j => (D.basis j : D.carrier)) = ⊤ :=
        D.span_range_basis_eq_top
      ext x
      have hx : x ∈ Submodule.span ℚ (Set.range fun j => (D.basis j : D.carrier)) := by
        rw [hspan]; trivial
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb => by simp only [map_add, ha, hb, LinearMap.zero_apply, add_zero])
        (fun q a _ ha => by simp only [map_smul, ha, LinearMap.zero_apply, smul_zero]) hx
      rintro _ ⟨j, rfl⟩
      have hw := (isCartanWeightVector_iff _ _).1 (D.isCartanWeightVector_basis j) i
      rw [hw, hall j, Int.cast_zero, zero_smul]; rfl
    have hhi : ((t.lieBasis ht).h i : t.lieAlgebra ht) = 0 :=
      D.injective_representation_ι (by simpa using hzero)
    exact ((t.lieBasis ht).isSl2Triple_rootGenerator i).h_ne_zero hhi
  obtain ⟨j₀, hj₀⟩ := hne0
  rcases lt_or_gt_of_ne hj₀ with hlt | hgt
  · exact ⟨j₀, hlt⟩
  · let eW : D.lattice ≃ₗ[ℤ] D.lattice :=
      kostantWeylRestrict (t.lieBasis ht).rootGenerator (t.lieBasis ht).h D.representation
        D.lattice D.representation_mem_lattice (D.isNilpotent_representation_rootGenerator (.inl i))
        (D.isNilpotent_representation_rootGenerator (.inr i))
    let w : D.lattice := eW (D.basis j₀)
    have hw_ne : w ≠ 0 := fun hz =>
      D.basis.ne_zero j₀ (eW.injective (hz.trans (map_zero eW).symm))
    have hw_wt : IsCartanWeightVector (t.lieBasis ht).h D.representation
        (RootPairing.weylGroup.ofIdx (t.simplyConnectedRootDatum ht) (t.simpleIndex ht i) •
          D.weight j₀) (w : D.carrier) := by
      rw [RootPairing.weylGroup.ofIdx_smul, RootPairing.Equiv.reflection_smul,
        RootPairing.reflection_apply, t.coroot'_simpleIndex_apply ht, t.root_simpleIndex ht]
      exact IsCartanWeightVector.kostantWeylRestrict
        (t.lieBasis ht).rootGenerator (t.lieBasis ht).h D.representation D.lattice
        D.representation_mem_lattice (D.isNilpotent_representation_rootGenerator (.inl i))
        (D.isNilpotent_representation_rootGenerator (.inr i))
        (D.isSl2Triple_representation_rootGenerator i) (c := i) (α := fun j => t.cartanMatrix i j)
        (fun j => by simpa only [LieAlgebra.Basis.rootGenerator_inl, Int.cast_smul_eq_zsmul] using
          t.lie_lieBasis_h_e ht i j)
        (fun j => by simpa only [LieAlgebra.Basis.rootGenerator_inr, Int.cast_smul_eq_zsmul,
          neg_smul] using t.lie_lieBasis_h_f ht i j)
        (D.isCartanWeightVector_basis j₀)
    have hex : ∃ j : Fin D.dim, D.basis.repr w j ≠ 0 := by
      by_contra h; push Not at h
      exact hw_ne (D.basis.repr.injective (Finsupp.ext fun j => by simp [h j]))
    obtain ⟨j, hj⟩ := hex
    have hweq : D.weight j =
        RootPairing.weylGroup.ofIdx (t.simplyConnectedRootDatum ht) (t.simpleIndex ht i) •
          D.weight j₀ := by
      by_contra hne
      exact hj (repr_eq_zero_of_isCartanWeightVector (t.lieBasis ht).h D.representation
        D.lattice D.basis D.weight D.isCartanWeightVector_basis hw_wt hne)
    refine ⟨j, ?_⟩
    rw [hweq, RootPairing.weylGroup.ofIdx_smul, RootPairing.Equiv.reflection_smul,
      RootPairing.reflection_apply, t.coroot'_simpleIndex_apply ht, t.root_simpleIndex ht]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, t.cartanMatrix_apply_same]
    omega

private theorem not_prime_dvd_simpleRootOp (D : t.ChevalleyDatum ht) (i : Fin t.rank)
    (p : ℕ) (hp : p.Prime) :
    ∃ r s : Fin D.dim, ¬ (p : ℤ) ∣ LinearMap.toMatrix D.basis D.basis
      (chevalleyRootOp D (t.simpleIndex ht i)) r s := by
  obtain ⟨j₀, hj₀⟩ := exists_weight_lt_zero D i
  have hne_univ : (Finset.univ : Finset (Fin D.dim)).Nonempty := ⟨j₀, Finset.mem_univ j₀⟩
  obtain ⟨j, _, hjmin⟩ := Finset.exists_min_image Finset.univ (fun k => D.weight k i) hne_univ
  have hjneg : D.weight j i < 0 := lt_of_le_of_lt (hjmin j₀ (Finset.mem_univ j₀)) hj₀
  set N : ℕ := (-D.weight j i).toNat
  have hNpos : 0 < N := by omega
  have hNcast : (-(N : ℤ)) = D.weight j i := by omega
  let H := D.representation (_root_.UniversalEnvelopingAlgebra.ι ℚ ((t.lieBasis ht).h i))
  let E := D.representation (_root_.UniversalEnvelopingAlgebra.ι ℚ
    ((t.lieBasis ht).rootGenerator (.inl i)))
  let F := D.representation (_root_.UniversalEnvelopingAlgebra.ι ℚ
    ((t.lieBasis ht).rootGenerator (.inr i)))
  have hsl2 : IsSl2Triple H E F := D.isSl2Triple_representation_rootGenerator i
  have hef : E * F - F * E = H := by
    simpa [LieRing.of_associative_ring_bracket] using hsl2.lie_e_f
  have hhe : H * E - E * H = 2 • E := by
    simpa [LieRing.of_associative_ring_bracket] using hsl2.lie_h_e_nsmul
  have hvH : H (D.basis j : D.carrier) = (-(N : ℚ)) • (D.basis j : D.carrier) := by
    have hw := (isCartanWeightVector_iff _ _).1 (D.isCartanWeightVector_basis j) i
    simpa [H, ← hNcast] using hw
  have hvF : F (D.basis j : D.carrier) = 0 := by
    let opF : Module.End ℤ D.lattice :=
      kostantRootOperator (t.lieBasis ht).rootGenerator (t.lieBasis ht).h D.representation
        D.lattice D.representation_mem_lattice (.inr i)
    have hopF_wt : IsCartanWeightVector (t.lieBasis ht).h D.representation
        (D.weight j + 1 • t.rootGeneratorWeight ht (.inr i))
        ((opF (D.basis j) : D.lattice) : D.carrier) := by
      have h1 := IsCartanWeightVector.integralDividedPower (t.lieBasis ht).rootGenerator
        (t.lie_lieBasis_h_rootGenerator ht (.inr i)) (D.isCartanWeightVector_basis j) 1
      have hcoe : ((opF (D.basis j) : D.lattice) : D.carrier) =
          Associative.dividedPower 1 F • (D.basis j : D.carrier) := by
        rw [coe_kostantRootOperator_apply, Associative.dividedPower_one, Module.End.smul_def]
      rwa [hcoe]
    have hzero : opF (D.basis j) = 0 := by
      apply D.basis.repr.injective
      ext k
      rw [map_zero, Finsupp.zero_apply]
      apply repr_eq_zero_of_isCartanWeightVector (t.lieBasis ht).h D.representation D.lattice
        D.basis D.weight D.isCartanWeightVector_basis hopF_wt
      intro heq
      have hki := congrFun heq i
      simp only [Pi.add_apply, one_smul, t.rootGeneratorWeight_inr_eq_neg_root_simpleIndex,
        Pi.neg_apply, t.root_simpleIndex, t.cartanMatrix_apply_same] at hki
      have hmin := hjmin k (Finset.mem_univ k)
      omega
    have hcoe := congrArg Subtype.val hzero
    simpa [opF, coe_kostantRootOperator_apply, F] using hcoe
  by_contra hall
  push Not at hall
  have hEeq : t.chevalleySystem ht (t.simpleIndex ht i) =
      (t.lieBasis ht).rootGenerator (.inl i) := by
    rw [t.chevalleySystem_simpleIndex ht i, LieAlgebra.Basis.rootGenerator_inl]
  let opE : Module.End ℤ D.lattice := chevalleyRootOp D (t.simpleIndex ht i)
  have hopE_dvd : ∀ x : D.lattice, ∃ y : D.lattice, opE x = (p : ℤ) • y := by
    intro x
    refine ⟨∑ r, (∑ s, (LinearMap.toMatrix D.basis D.basis opE r s / (p : ℤ)) *
        D.basis.repr x s) • D.basis r, ?_⟩
    apply D.basis.repr.injective
    ext r
    have hmat := LinearMap.toMatrix_mulVec_repr D.basis D.basis opE x
    have hr := congrFun hmat r
    rw [Matrix.mulVec, dotProduct] at hr
    rw [← hr, map_zsmul, Finsupp.coe_smul, Pi.smul_apply, map_sum,
      ← Finsupp.applyAddHom_apply, map_sum]
    simp only [Finsupp.applyAddHom_apply, map_zsmul,
      Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← mul_assoc, Int.mul_ediv_cancel' (hall r s)]
  have hopE_pow_dvd : ∀ k : ℕ, ∀ x : D.lattice, ∃ y : D.lattice,
      (opE ^ k) x = ((p : ℤ) ^ k) • y := by
    intro k
    induction k with
    | zero => intro x; exact ⟨x, by simp⟩
    | succ k ih =>
      intro x
      obtain ⟨y, hy⟩ := ih x
      obtain ⟨z, hz⟩ := hopE_dvd y
      refine ⟨z, ?_⟩
      rw [pow_succ', mul_apply_eq_comp, hy, map_zsmul, hz, smul_smul, pow_succ']
      ring_nf
  let w : D.lattice := integralDividedPower E D.lattice N
    (fun _ hv => dividedPower_apply_mem_of_kostantForm_apply_mem (t.lieBasis ht).rootGenerator
      (t.lieBasis ht).h D.representation D.representation_mem_lattice (.inl i) N hv) (D.basis j)
  have hopE_pow_eq : (opE ^ N) (D.basis j) = (N.factorial : ℤ) • w := by
    apply Subtype.ext
    have hcoe_pow : ∀ k : ℕ, ((opE ^ k) (D.basis j) : D.carrier) =
        (E ^ k) (D.basis j : D.carrier) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]
        have h1 : (opE ((opE ^ k) (D.basis j)) : D.carrier) =
            E ((opE ^ k) (D.basis j) : D.carrier) := by
          simp [opE, coe_chevalleyRootOp_apply, hEeq, E]
        rw [h1, ih]
    rw [hcoe_pow N, AddSubgroup.coe_zsmul, coe_integralDividedPower_apply,
      Associative.dividedPower_def, Module.End.smul_def, LinearMap.smul_apply,
      ← Int.cast_smul_eq_zsmul ℚ, smul_smul, Int.cast_natCast,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)), one_smul]
  obtain ⟨z, hz⟩ := hopE_pow_dvd N (D.basis j)
  rw [hopE_pow_eq] at hz
  let : Fact p.Prime := ⟨hp⟩
  have hmult_lt : multiplicity p N.factorial < N := multiplicity_factorial_lt_of_ne_zero p hNpos.ne'
  set a : ℕ := multiplicity p N.factorial
  obtain ⟨m, hm⟩ := pow_multiplicity_dvd p N.factorial
  have hpm : ¬ p ∣ m := by
    intro ⟨c, hc⟩
    have hpow : p ^ (a + 1) ∣ N.factorial := ⟨c, by rw [hm, hc, pow_succ]; ring⟩
    have hfin : FiniteMultiplicity p N.factorial :=
      Nat.finiteMultiplicity_iff.mpr ⟨hp.ne_one, Nat.factorial_pos N⟩
    have hle : a + 1 ≤ a := hfin.le_multiplicity_of_pow_dvd hpow
    omega
  have hw_dvd : ∃ w' : D.lattice, w = (p : ℤ) • w' := by
    refine ⟨∑ r, (D.basis.repr w r / (p : ℤ)) • D.basis r, ?_⟩
    apply D.basis.repr.injective
    ext r
    have hsum_eval : D.basis.repr (∑ x, (D.basis.repr w x / (p : ℤ)) • D.basis x) r =
        ∑ x, D.basis.repr ((D.basis.repr w x / (p : ℤ)) • D.basis x) r := by
      rw [map_sum, ← Finsupp.applyAddHom_apply, map_sum]
      rfl
    rw [map_zsmul, Finsupp.coe_smul, Pi.smul_apply, hsum_eval]
    simp only [map_zsmul, Finsupp.coe_smul, Pi.smul_apply,
      Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hcoord := congrArg (fun x : D.lattice => D.basis.repr x r) hz
    simp only [map_zsmul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hcoord
    rw [hm, Nat.cast_mul, Nat.cast_pow, mul_assoc] at hcoord
    have hsplit : (p : ℤ) ^ N = (p : ℤ) ^ a * (p : ℤ) ^ (N - a) := by
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt hmult_lt)]
    rw [hsplit, mul_assoc] at hcoord
    have hp_ne : (p : ℤ) ^ a ≠ 0 := pow_ne_zero a (Nat.cast_ne_zero.mpr hp.ne_zero)
    have hcancel : (m : ℤ) * D.basis.repr w r = (p : ℤ) ^ (N - a) * D.basis.repr z r :=
      mul_left_cancel₀ hp_ne hcoord
    have hpdvd_prod : (p : ℤ) ∣ (m : ℤ) * D.basis.repr w r := by
      rw [hcancel]
      exact dvd_mul_of_dvd_left (dvd_pow_self (p : ℤ) (by omega)) _
    have hp_primeZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    rcases hp_primeZ.dvd_or_dvd hpdvd_prod with hpmZ | hpw
    · exact absurd (Int.ofNat_dvd.mp hpmZ) hpm
    · exact (Int.mul_ediv_cancel' hpw).symm
  obtain ⟨w', hw'⟩ := hw_dvd
  let fN : Module.End ℤ D.lattice := integralDividedPower F D.lattice N
    (fun _ hv => dividedPower_apply_mem_of_kostantForm_apply_mem (t.lieBasis ht).rootGenerator
      (t.lieBasis ht).h D.representation D.representation_mem_lattice (.inr i) N hv)
  have hfNw : fN w = D.basis j := by
    apply Subtype.ext
    simp only [fN, w, coe_integralDividedPower_apply, Module.End.smul_def]
    exact sl2_dividedPower_f_apply_dividedPower_e hef hhe hvH hvF
  rw [hw', map_zsmul] at hfNw
  have h1 := congrArg (fun x : D.lattice => D.basis.repr x j) hfNw
  simp only [map_zsmul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
    Module.Basis.repr_self, Finsupp.single_eq_same] at h1
  exact (Nat.prime_iff_prime_int.mp hp).not_isUnit (isUnit_iff_exists_inv.mpr ⟨_, h1⟩)

private theorem nilpotencyClass_chevalleySystem_gt_one (D : t.ChevalleyDatum ht)
    (γ : Fin t.numRoots) :
    1 < nilpotencyClass (D.representation
      (_root_.UniversalEnvelopingAlgebra.ι ℚ (t.chevalleySystem ht γ))) := by
  by_contra hle
  have hle1 : nilpotencyClass (D.representation
      (_root_.UniversalEnvelopingAlgebra.ι ℚ (t.chevalleySystem ht γ))) ≤ 1 := by omega
  have hpow : (D.representation
      (_root_.UniversalEnvelopingAlgebra.ι ℚ (t.chevalleySystem ht γ))) ^ 1 = 0 := by
    have h0 := pow_nilpotencyClass (isNilpotent_apply_ι_chevalleySystem D.representation
      D.isNilpotent_representation_rootGenerator γ)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h | h
    · rw [h, pow_zero] at h0; rw [pow_one, ← mul_one (D.representation _), h0, mul_zero]
    · rwa [h] at h0
  rw [pow_one] at hpow
  have hzero : t.chevalleySystem ht γ = 0 := D.injective_representation_ι (by simpa using hpow)
  exact (t.isSl2Triple_chevalleySystem ht γ).e_ne_zero hzero

private theorem simpleWeyl_apply_chevalleyRootOp (D : t.ChevalleyDatum ht)
    (i : Fin t.rank) (γ : Fin t.numRoots) (x : D.lattice) :
    let eW : D.lattice ≃ₗ[ℤ] D.lattice :=
      kostantWeylRestrict (t.lieBasis ht).rootGenerator (t.lieBasis ht).h D.representation
        D.lattice D.representation_mem_lattice (D.isNilpotent_representation_rootGenerator (.inl i))
        (D.isNilpotent_representation_rootGenerator (.inr i))
    eW (chevalleyRootOp D γ x) =
      (t.chevalleyWeylSign ht (t.simpleIndex ht i) γ : ℤ) •
        chevalleyRootOp D ((t.simplyConnectedRootDatum ht).reflectionPerm
          (t.simpleIndex ht i) γ) (eW x) := by
  intro eW
  let δ := (t.simplyConnectedRootDatum ht).reflectionPerm (t.simpleIndex ht i) γ
  let ε : ℤ := (t.chevalleyWeylSign ht (t.simpleIndex ht i) γ : ℤ)
  let R : CommAlgCat ℤ := CommAlgCat.of ℤ (Polynomial ℤ)
  let gW : LinearMap.GeneralLinearGroup R (R ⊗[ℤ] D.lattice) :=
    kostantWeylGL (t.lieBasis ht).rootGenerator (t.lieBasis ht).h D.representation D.lattice
      D.representation_mem_lattice (D.isNilpotent_representation_rootGenerator (.inl i))
      (D.isNilpotent_representation_rootGenerator (.inr i)) R
  have hconj := kostantWeylGL_conj_chevalleyRootSubgroup D.representation D.lattice
    D.representation_mem_lattice D.isNilpotent_representation_rootGenerator i γ R
    (Polynomial.X : R)
  have hact := congrArg (fun g : LinearMap.GeneralLinearGroup R (R ⊗[ℤ] D.lattice) =>
    g.val ((1 : R) ⊗ₜ[ℤ] (eW x))) hconj
  have heW_poly : ∀ v : D.lattice, gW.val ((1 : R) ⊗ₜ[ℤ] v) = (1 : R) ⊗ₜ[ℤ] eW v := by
    intro v
    rw [kostantWeylGL_val, kostantWeylPoints_toLinearMap]
    simp [eW, LinearMap.baseChange_tmul]
  have heW_inv : gW⁻¹.val ((1 : R) ⊗ₜ[ℤ] eW x) = (1 : R) ⊗ₜ[ℤ] x := by
    have hmul : gW⁻¹.val (gW.val ((1 : R) ⊗ₜ[ℤ] x)) = (1 : R) ⊗ₜ[ℤ] x := by
      rw [← mul_apply_eq_comp, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_apply_eq_self]
    rw [heW_poly x] at hmul
    exact hmul
  have h1 : (gW * chevalleyRootSubgroup D.representation D.lattice D.representation_mem_lattice
      D.isNilpotent_representation_rootGenerator γ R (ofAdd (Polynomial.X : R)) * gW⁻¹).val
      ((1 : R) ⊗ₜ[ℤ] eW x) =
      ∑ n ∈ Finset.range (nilpotencyClass (D.representation
          (_root_.UniversalEnvelopingAlgebra.ι ℚ (t.chevalleySystem ht γ)))),
        ((Polynomial.X : R) ^ n) ⊗ₜ[ℤ] eW (integralDividedPower
          (D.representation (_root_.UniversalEnvelopingAlgebra.ι ℚ (t.chevalleySystem ht γ)))
          D.lattice n
          (dividedPower_chevalleySystem_smul_mem D.representation D.lattice
            D.representation_mem_lattice D.isNilpotent_representation_rootGenerator γ n) x) := by
    rw [Units.val_mul, Units.val_mul, mul_apply_eq_comp, mul_apply_eq_comp, heW_inv,
      chevalleyRootSubgroup_val, toAdd_ofAdd, baseChangeExp_tmul, map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [mul_one, kostantWeylGL_val, kostantWeylPoints_toLinearMap]
    simp [eW, LinearMap.baseChange_tmul]
  have h2 : (chevalleyRootSubgroup D.representation D.lattice D.representation_mem_lattice
      D.isNilpotent_representation_rootGenerator δ R (ofAdd ((ε : R) * (Polynomial.X : R)))).val
      ((1 : R) ⊗ₜ[ℤ] eW x) =
      ∑ n ∈ Finset.range (nilpotencyClass (D.representation
          (_root_.UniversalEnvelopingAlgebra.ι ℚ (t.chevalleySystem ht δ)))),
        (((ε : R) * (Polynomial.X : R)) ^ n) ⊗ₜ[ℤ] integralDividedPower
          (D.representation (_root_.UniversalEnvelopingAlgebra.ι ℚ (t.chevalleySystem ht δ)))
          D.lattice n
          (dividedPower_chevalleySystem_smul_mem D.representation D.lattice
            D.representation_mem_lattice
            D.isNilpotent_representation_rootGenerator δ n) (eW x) := by
    rw [chevalleyRootSubgroup_val, toAdd_ofAdd, baseChangeExp_tmul]
    refine Finset.sum_congr rfl fun n _ => by rw [mul_one]
  change (gW * chevalleyRootSubgroup D.representation D.lattice D.representation_mem_lattice
      D.isNilpotent_representation_rootGenerator γ R (ofAdd (Polynomial.X : R)) * gW⁻¹).val
      ((1 : R) ⊗ₜ[ℤ] eW x) =
    (chevalleyRootSubgroup D.representation D.lattice D.representation_mem_lattice
      D.isNilpotent_representation_rootGenerator δ R (ofAdd ((ε : R) * (Polynomial.X : R)))).val
      ((1 : R) ⊗ₜ[ℤ] eW x) at hact
  rw [h1, h2] at hact
  apply D.basis.repr.injective
  ext r
  have hc := congrArg (fun z : Polynomial ℤ ⊗[ℤ] D.lattice =>
    Polynomial.lcoeff ℤ 1 ((D.basis.baseChange (Polynomial ℤ)).repr z r)) hact
  have hdp1 : ∀ (β : Fin t.numRoots) (v : D.lattice),
      integralDividedPower
        (D.representation (_root_.UniversalEnvelopingAlgebra.ι ℚ (t.chevalleySystem ht β)))
        D.lattice 1
        (dividedPower_chevalleySystem_smul_mem D.representation D.lattice
          D.representation_mem_lattice D.isNilpotent_representation_rootGenerator β 1) v =
        chevalleyRootOp D β v := by
    intro β v
    apply Subtype.ext
    rw [coe_integralDividedPower_apply, Associative.dividedPower_one, Module.End.smul_def,
      coe_chevalleyRootOp_apply]
  simp only [map_sum, ← Finsupp.applyAddHom_apply] at hc
  simp only [Finsupp.applyAddHom_apply, Module.Basis.baseChange_repr_tmul, zsmul_eq_mul,
    Polynomial.lcoeff_apply] at hc
  have hcoeffL : ∀ n ∈ Finset.range (nilpotencyClass (D.representation
      (_root_.UniversalEnvelopingAlgebra.ι ℚ (t.chevalleySystem ht γ)))),
      (((D.basis.repr (eW (integralDividedPower
        (D.representation (_root_.UniversalEnvelopingAlgebra.ι ℚ (t.chevalleySystem ht γ)))
        D.lattice n
        (dividedPower_chevalleySystem_smul_mem D.representation D.lattice
          D.representation_mem_lattice D.isNilpotent_representation_rootGenerator γ n) x)) r : ℤ) :
        Polynomial ℤ) * Polynomial.X ^ n).coeff 1 =
        if n = 1 then D.basis.repr (eW (chevalleyRootOp D γ x)) r else 0 := by
    intro n _
    rw [← Polynomial.C_eq_intCast, Polynomial.coeff_C_mul_X_pow]
    by_cases hn : n = 1
    · subst hn
      rw [hdp1]
      simp
    · have hne : 1 ≠ n := Ne.symm hn
      simp [hn, hne]
  have hcoeffR : ∀ n ∈ Finset.range (nilpotencyClass (D.representation
      (_root_.UniversalEnvelopingAlgebra.ι ℚ (t.chevalleySystem ht δ)))),
      (((D.basis.repr (integralDividedPower
        (D.representation (_root_.UniversalEnvelopingAlgebra.ι ℚ (t.chevalleySystem ht δ)))
        D.lattice n
        (dividedPower_chevalleySystem_smul_mem D.representation D.lattice
          D.representation_mem_lattice D.isNilpotent_representation_rootGenerator δ n) (eW x)) r :
        ℤ) : Polynomial ℤ) * ((ε : Polynomial ℤ) * Polynomial.X) ^ n).coeff 1 =
        if n = 1 then ε * D.basis.repr (chevalleyRootOp D δ (eW x)) r else 0 := by
    intro n _
    rw [mul_pow, ← Polynomial.C_eq_intCast, ← Polynomial.C_eq_intCast, ← map_pow, ← mul_assoc,
      ← map_mul, Polynomial.coeff_C_mul_X_pow]
    by_cases hn : n = 1
    · subst hn
      rw [hdp1]
      simp [mul_comm]
    · have hne : 1 ≠ n := Ne.symm hn
      simp [hn, hne]
  rw [Finset.sum_congr rfl hcoeffL, Finset.sum_congr rfl hcoeffR] at hc
  simp only [Finset.sum_ite_eq', Finset.mem_range, nilpotencyClass_chevalleySystem_gt_one D γ,
    nilpotencyClass_chevalleySystem_gt_one D δ, ↓reduceIte] at hc
  simpa [map_zsmul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] using hc

/-- No prime `p` divides every matrix entry of `chevalleyRootOp D γ` on `D.lattice`. -/
theorem not_prime_dvd_chevalleyRootOp (D : t.ChevalleyDatum ht) (γ : Fin t.numRoots)
    (p : ℕ) (hp : p.Prime) :
    ∃ r s : Fin D.dim, ¬ (p : ℤ) ∣ LinearMap.toMatrix D.basis D.basis
      (chevalleyRootOp D γ) r s := by
  let P_prop : Fin t.numRoots → Prop := fun β =>
    ∃ r s : Fin D.dim, ¬ (p : ℤ) ∣ LinearMap.toMatrix D.basis D.basis
      (chevalleyRootOp D β) r s
  have htrans : ∀ (i : Fin t.rank) (β : Fin t.numRoots),
      P_prop β →
      P_prop ((t.simplyConnectedRootDatum ht).reflectionPerm (t.simpleIndex ht i) β) := by
    intro i β ⟨r₀, s₀, hndvd⟩
    let δ := (t.simplyConnectedRootDatum ht).reflectionPerm (t.simpleIndex ht i) β
    let eW : D.lattice ≃ₗ[ℤ] D.lattice :=
      kostantWeylRestrict (t.lieBasis ht).rootGenerator (t.lieBasis ht).h D.representation
        D.lattice D.representation_mem_lattice (D.isNilpotent_representation_rootGenerator (.inl i))
        (D.isNilpotent_representation_rootGenerator (.inr i))
    by_contra hall
    dsimp only [P_prop] at hall
    push Not at hall
    have hδ_dvd : ∀ x : D.lattice, ∃ y : D.lattice, chevalleyRootOp D δ x = (p : ℤ) • y := by
      intro x
      refine ⟨∑ r, (∑ s, (LinearMap.toMatrix D.basis D.basis (chevalleyRootOp D δ) r s / (p : ℤ)) *
          D.basis.repr x s) • D.basis r, ?_⟩
      apply D.basis.repr.injective
      ext r
      have hmat := LinearMap.toMatrix_mulVec_repr D.basis D.basis (chevalleyRootOp D δ) x
      have hr := congrFun hmat r
      rw [Matrix.mulVec, dotProduct] at hr
      rw [← hr, map_zsmul, Finsupp.coe_smul, Pi.smul_apply, map_sum,
        ← Finsupp.applyAddHom_apply, map_sum]
      simp only [Finsupp.applyAddHom_apply, map_zsmul,
        Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← mul_assoc, Int.mul_ediv_cancel' (hall r s)]
    obtain ⟨y, hy⟩ := hδ_dvd (eW (D.basis s₀))
    have hconj := simpleWeyl_apply_chevalleyRootOp D i β (D.basis s₀)
    dsimp only at hconj
    change eW (chevalleyRootOp D β (D.basis s₀)) =
      (t.chevalleyWeylSign ht (t.simpleIndex ht i) β : ℤ) • chevalleyRootOp D δ (eW (D.basis s₀))
      at hconj
    rw [hy, smul_comm] at hconj
    have heq : chevalleyRootOp D β (D.basis s₀) =
        (p : ℤ) • eW.symm ((t.chevalleyWeylSign ht (t.simpleIndex ht i) β : ℤ) • y) := by
      apply eW.injective
      rw [map_zsmul, LinearEquiv.apply_symm_apply, hconj]
    have hentry : LinearMap.toMatrix D.basis D.basis (chevalleyRootOp D β) r₀ s₀ =
        D.basis.repr (chevalleyRootOp D β (D.basis s₀)) r₀ :=
      LinearMap.toMatrix_apply D.basis D.basis (chevalleyRootOp D β) r₀ s₀
    rw [heq, map_zsmul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hentry
    exact hndvd ⟨_, hentry⟩
  have hpos_both : ∀ β : Fin t.numRoots, (t.rationalBase ht).IsPos β →
      P_prop β ∧ P_prop ((t.simplyConnectedRootDatum ht).reflectionPerm β β) := by
    intro β hβ
    refine hβ.induction_on_reflect
      (p := fun δ => P_prop δ ∧ P_prop ((t.simplyConnectedRootDatum ht).reflectionPerm δ δ))
      ?_ ?_
    · intro k hk
      obtain ⟨j, hj⟩ := (t.simpleSupportEquiv ht).surjective ⟨k, hk⟩
      have hkeq : k = t.simpleIndex ht j := by
        have := congrArg Subtype.val hj
        simpa only [t.coe_simpleSupportEquiv ht j] using this.symm
      rw [hkeq]
      have hjP := not_prime_dvd_simpleRootOp D j p hp
      exact ⟨hjP, htrans j (t.simpleIndex ht j) hjP⟩
    · intro δ k ⟨hPδ, hPmδ⟩ hk
      obtain ⟨j, hj⟩ := (t.simpleSupportEquiv ht).surjective ⟨k, hk⟩
      have hkeq : k = t.simpleIndex ht j := by
        have := congrArg Subtype.val hj
        simpa only [t.coe_simpleSupportEquiv ht j] using this.symm
      have hperm : (t.rationalRootSystem ht).reflectionPerm k δ =
          (t.simplyConnectedRootDatum ht).reflectionPerm (t.simpleIndex ht j) δ := by
        rw [hkeq, ← t.reflectionPerm_rationalRootSystem ht]
      rw [hperm]
      refine ⟨htrans j δ hPδ, ?_⟩
      have hneg_comm : (t.simplyConnectedRootDatum ht).reflectionPerm
          ((t.simplyConnectedRootDatum ht).reflectionPerm (t.simpleIndex ht j) δ)
          ((t.simplyConnectedRootDatum ht).reflectionPerm (t.simpleIndex ht j) δ) =
          (t.simplyConnectedRootDatum ht).reflectionPerm (t.simpleIndex ht j)
            ((t.simplyConnectedRootDatum ht).reflectionPerm δ δ) := by
        apply (t.simplyConnectedRootDatum ht).root.injective
        rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self,
          RootPairing.root_reflectionPerm, RootPairing.root_reflectionPerm,
          RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self, map_neg]
      rw [hneg_comm]
      exact htrans j _ hPmδ
  by_cases hγ : (t.rationalBase ht).IsPos γ
  · exact (hpos_both γ hγ).1
  · have hmγ : (t.rationalBase ht).IsPos ((t.simplyConnectedRootDatum ht).reflectionPerm γ γ) := by
      rw [← t.reflectionPerm_rationalRootSystem ht]
      exact (isPos_reflectionPerm_self_iff_mem_negRoots (t.rationalRootSystem ht)
        (t.rationalBase ht) γ).mpr ((mem_negRoots _ _ _).mpr hγ)
    have h2 := (hpos_both _ hmγ).2
    have hinv : (t.simplyConnectedRootDatum ht).reflectionPerm
        ((t.simplyConnectedRootDatum ht).reflectionPerm γ γ)
        ((t.simplyConnectedRootDatum ht).reflectionPerm γ γ) = γ := by
      apply (t.simplyConnectedRootDatum ht).root.injective
      rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self,
        RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self, neg_neg]
    rwa [hinv] at h2

/-- **Bézout primitivity of every root operator** `chevalleyRootOp D γ`: there exist integer
coefficients `a r s` supported on weight pairs `D.weight r = D.weight s + γ` such that
`∑ r, ∑ s, a r s * (chevalleyRootOp D γ)_{r, s} = 1`. -/
theorem exists_bezout_chevalleyRootOp (D : t.ChevalleyDatum ht) (γ : Fin t.numRoots) :
    ∃ a : Fin D.dim → Fin D.dim → ℤ,
      (∀ r s, D.weight r ≠ D.weight s + (t.simplyConnectedRootDatum ht).root γ → a r s = 0) ∧
      ∑ r, ∑ s, a r s * LinearMap.toMatrix D.basis D.basis (chevalleyRootOp D γ) r s = 1 := by
  let M : Fin D.dim → Fin D.dim → ℤ := fun r s =>
    LinearMap.toMatrix D.basis D.basis (chevalleyRootOp D γ) r s
  let I : Ideal ℤ := Ideal.span (Set.range fun p : Fin D.dim × Fin D.dim => M p.1 p.2)
  have htop : I = ⊤ := by
    have hprinc : IsPrincipalIdealRing ℤ := inferInstance
    obtain ⟨d, hd⟩ := hprinc.principal I
    by_contra hne
    have hnd : ¬ IsUnit d := by
      intro hu
      apply hne
      rw [hd, Ideal.span_singleton_eq_top]
      exact hu
    have hne1 : d.natAbs ≠ 1 := fun h => hnd (Int.isUnit_iff_natAbs_eq.mpr h)
    by_cases hd0 : d = 0
    · obtain ⟨r, s, hnd2⟩ := not_prime_dvd_chevalleyRootOp D γ 2 Nat.prime_two
      have hmem : M r s ∈ I := Ideal.subset_span ⟨(r, s), rfl⟩
      rw [hd, hd0, Ideal.mem_span_singleton, zero_dvd_iff] at hmem
      exact hnd2 ⟨0, by simpa [M] using hmem⟩
    · obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne1
      obtain ⟨r, s, hndvd⟩ := not_prime_dvd_chevalleyRootOp D γ p hp
      have hmem : M r s ∈ I := Ideal.subset_span ⟨(r, s), rfl⟩
      rw [hd, Ideal.mem_span_singleton] at hmem
      have hpdvdZ : (p : ℤ) ∣ d := Int.ofNat_dvd_left.mpr hpdvd
      exact hndvd (hpdvdZ.trans hmem)
  have h1 : (1 : ℤ) ∈ I := by rw [htop]; trivial
  rw [Ideal.mem_span_range_iff_exists_fun] at h1
  obtain ⟨c, hc⟩ := h1
  let a : Fin D.dim → Fin D.dim → ℤ := fun r s =>
    if D.weight r = D.weight s + (t.simplyConnectedRootDatum ht).root γ then c (r, s) else 0
  have hMzero : ∀ r s : Fin D.dim,
      D.weight r ≠ D.weight s + (t.simplyConnectedRootDatum ht).root γ →
      LinearMap.toMatrix D.basis D.basis (chevalleyRootOp D γ) r s = 0 := by
    intro r s hne
    rw [LinearMap.toMatrix_apply]
    have hwt : IsCartanWeightVector (t.lieBasis ht).h D.representation
        (D.weight s + (t.simplyConnectedRootDatum ht).root γ)
        ((chevalleyRootOp D γ (D.basis s) : D.lattice) : D.carrier) := by
      have h1 := IsCartanWeightVector.integralDividedPower (t.chevalleySystem ht)
        (t.lie_lieBasis_h_chevalleySystem ht γ) (D.isCartanWeightVector_basis s) 1
      have hcoe : ((chevalleyRootOp D γ (D.basis s) : D.lattice) : D.carrier) =
          Associative.dividedPower 1
            (D.representation (_root_.UniversalEnvelopingAlgebra.ι ℚ (t.chevalleySystem ht γ))) •
              (D.basis s : D.carrier) := by
        rw [coe_chevalleyRootOp_apply, Associative.dividedPower_one, Module.End.smul_def]
      simpa only [one_smul, ← hcoe] using h1
    exact repr_eq_zero_of_isCartanWeightVector (t.lieBasis ht).h D.representation D.lattice
      D.basis D.weight D.isCartanWeightVector_basis hwt hne
  refine ⟨a, fun r s hne => ite_eq_right_iff.mpr (fun h => absurd h hne), ?_⟩
  rw [← hc, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  dsimp only [a, M, smul_eq_mul]
  split_ifs with h
  · rfl
  · rw [hMzero r s h, mul_zero, mul_zero]

/-- Every integral root operator `chevalleyRootOp D γ` on `D.lattice` is nonzero. -/
theorem chevalleyRootOp_ne_zero (D : t.ChevalleyDatum ht) (γ : Fin t.numRoots) :
    chevalleyRootOp D γ ≠ 0 := by
  intro h
  obtain ⟨r, s, hnd⟩ := not_prime_dvd_chevalleyRootOp D γ 2 Nat.prime_two
  rw [h, map_zero, Matrix.zero_apply] at hnd
  exact hnd (dvd_zero _)

/-- Base-changed root operators are faithful over EVERY commutative ring `A` for EVERY Chevalley
datum `D`. -/
theorem smul_baseChange_chevalleyRootOp_eq_zero_iff (D : t.ChevalleyDatum ht)
    (γ : Fin t.numRoots) (A : Type v) [CommRing A] (c : A) :
    c • LinearMap.baseChange A (chevalleyRootOp D γ) = 0 ↔ c = 0 := by
  constructor
  · intro hc
    obtain ⟨a, _, ha⟩ := exists_bezout_chevalleyRootOp D γ
    have hmat := congrArg (LinearMap.toMatrix (D.basis.baseChange A) (D.basis.baseChange A)) hc
    rw [map_smul, Module.Basis.toMatrix_baseChange_baseChange, map_zero] at hmat
    have hsum : c * (((∑ r, ∑ s, a r s *
        LinearMap.toMatrix D.basis D.basis (chevalleyRootOp D γ) r s : ℤ) : A)) = 0 := by
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun s _ => ?_
      have hrs := congrFun (congrFun hmat r) s
      simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.zero_apply, smul_eq_mul,
        eq_intCast] at hrs
      have hmul : c * ((a r s : A) *
          ((LinearMap.toMatrix D.basis D.basis (chevalleyRootOp D γ) r s : ℤ) : A)) =
          (a r s : A) * (c *
            ((LinearMap.toMatrix D.basis D.basis (chevalleyRootOp D γ) r s : ℤ) : A)) := by ring
      rw [hmul, hrs, mul_zero]
    rw [ha, Int.cast_one, mul_one] at hsum
    exact hsum
  · rintro rfl; simp

/-- Ordered products of distinct positive root elements determine their parameters for EVERY
Chevalley datum `D` and EVERY commutative ring `A`. -/
theorem list_prod_map_rootSubgroupPoints_pos_inj (D : t.ChevalleyDatum ht)
    (A : Type v) [CommRing A] {l : List (Fin t.numRoots)} (hl : l.Nodup)
    (hpos : ∀ γ ∈ l, γ ∈ posRoots (t.rationalRootSystem ht) (t.rationalBase ht))
    {u v : Fin t.numRoots → A} :
    (l.map fun γ => D.rootSubgroupPoints γ A (ofAdd (u γ))).prod =
      (l.map fun γ => D.rootSubgroupPoints γ A (ofAdd (v γ))).prod ↔
      ∀ γ ∈ l, u γ = v γ := by
  obtain ⟨n, degree, hn, hdegree⟩ := (t.weightDegree ht).exists_pos_nat_mul_eq_intCast
  have hposdegree (γ : Fin t.numRoots) (hγ : γ ∈ l) :
      0 < degree ((t.simplyConnectedRootDatum ht).root γ) := by
    have h := mul_pos (Nat.cast_pos.mpr hn : (0 : ℚ) < n)
      (t.weightDegree_root_pos ht (hpos γ hγ))
    rw [hdegree] at h
    exact_mod_cast h
  have hAll := kostantForm_chevalleySystem_smul_mem D.representation D.lattice
    D.representation_mem_lattice D.isNilpotent_representation_rootGenerator
  have hnative := list_prod_map_kostantRootSubgroupParam_inj
    (t.chevalleySystem ht) (t.lieBasis ht).h D.representation D.lattice hAll
    (isNilpotent_apply_ι_chevalleySystem D.representation
      D.isNilpotent_representation_rootGenerator)
    (b := D.basis) (wt := D.weight) (α := (t.simplyConnectedRootDatum ht).root)
    (degree := degree) A D.isCartanWeightVector_basis
    (hl.map (t.simplyConnectedRootDatum ht).root.injective)
    (fun γ _ => t.lie_lieBasis_h_chevalleySystem ht γ)
    hposdegree
    (fun γ _ c hc => (smul_baseChange_chevalleyRootOp_eq_zero_iff D γ A c).mp hc)
    (u := u) (v := v)
  simp only [kostantRootSubgroupParam_chevalleySystem D.representation D.lattice
    D.representation_mem_lattice D.isNilpotent_representation_rootGenerator] at hnative
  constructor
  · intro huv
    apply hnative.mp
    apply Units.map_injective (f := (LinearMap.toMatrixAlgEquiv
      (D.basis.baseChange A)).toMulEquiv.toMonoidHom)
      (LinearMap.toMatrixAlgEquiv (D.basis.baseChange A)).injective
    have hmat := congrArg (D.points A).subtype huv
    simpa only [map_list_prod, List.map_map, Function.comp_def, Subgroup.subtype_apply,
      ChevalleyDatum.coe_rootSubgroupPoints, MulEquiv.toMonoidHom_eq_coe] using hmat
  · intro huv
    exact congrArg List.prod (List.map_congr_left fun γ hγ => by rw [huv γ hγ])

/-- Ordered products of distinct negative root elements determine their parameters for EVERY
Chevalley datum `D` and EVERY commutative ring `A`. -/
theorem list_prod_map_rootSubgroupPoints_neg_inj (D : t.ChevalleyDatum ht)
    (A : Type v) [CommRing A] {l : List (Fin t.numRoots)} (hl : l.Nodup)
    (hneg : ∀ γ ∈ l, γ ∈ negRoots (t.rationalRootSystem ht) (t.rationalBase ht))
    {u v : Fin t.numRoots → A} :
    (l.map fun γ => D.rootSubgroupPoints γ A (ofAdd (u γ))).prod =
      (l.map fun γ => D.rootSubgroupPoints γ A (ofAdd (v γ))).prod ↔
      ∀ γ ∈ l, u γ = v γ := by
  obtain ⟨n, degree, hn, hdegree⟩ := (t.weightDegree ht).exists_pos_nat_mul_eq_intCast
  have hnegdegree (γ : Fin t.numRoots) (hγ : γ ∈ l) :
      0 < (-degree) ((t.simplyConnectedRootDatum ht).root γ) := by
    have h := mul_neg_of_pos_of_neg (Nat.cast_pos.mpr hn : (0 : ℚ) < n)
      (t.weightDegree_root_neg ht (hneg γ hγ))
    rw [hdegree] at h
    have hlt : degree ((t.simplyConnectedRootDatum ht).root γ) < 0 := by exact_mod_cast h
    simp only [AddMonoidHom.neg_apply]
    omega
  have hAll := kostantForm_chevalleySystem_smul_mem D.representation D.lattice
    D.representation_mem_lattice D.isNilpotent_representation_rootGenerator
  have hnative := list_prod_map_kostantRootSubgroupParam_inj
    (t.chevalleySystem ht) (t.lieBasis ht).h D.representation D.lattice hAll
    (isNilpotent_apply_ι_chevalleySystem D.representation
      D.isNilpotent_representation_rootGenerator)
    (b := D.basis) (wt := D.weight) (α := (t.simplyConnectedRootDatum ht).root)
    (degree := -degree) A D.isCartanWeightVector_basis
    (hl.map (t.simplyConnectedRootDatum ht).root.injective)
    (fun γ _ => t.lie_lieBasis_h_chevalleySystem ht γ)
    hnegdegree
    (fun γ _ c hc => (smul_baseChange_chevalleyRootOp_eq_zero_iff D γ A c).mp hc)
    (u := u) (v := v)
  simp only [kostantRootSubgroupParam_chevalleySystem D.representation D.lattice
    D.representation_mem_lattice D.isNilpotent_representation_rootGenerator] at hnative
  constructor
  · intro huv
    apply hnative.mp
    apply Units.map_injective (f := (LinearMap.toMatrixAlgEquiv
      (D.basis.baseChange A)).toMulEquiv.toMonoidHom)
      (LinearMap.toMatrixAlgEquiv (D.basis.baseChange A)).injective
    have hmat := congrArg (D.points A).subtype huv
    simpa only [map_list_prod, List.map_map, Function.comp_def, Subgroup.subtype_apply,
      ChevalleyDatum.coe_rootSubgroupPoints, MulEquiv.toMonoidHom_eq_coe] using hmat
  · intro huv
    exact congrArg List.prod (List.map_congr_left fun γ hγ => by rw [huv γ hγ])

/-- Every root subgroup of every Chevalley datum `D` is injective over every commutative ring. -/
theorem rootSubgroupPoints_injective (D : t.ChevalleyDatum ht) (γ : Fin t.numRoots)
    (A : Type v) [CommRing A] :
    Function.Injective (D.rootSubgroupPoints γ A) := by
  intro u v huv
  have hroot : γ ∈ posRoots (t.rationalRootSystem ht) (t.rationalBase ht) ∨
      γ ∈ negRoots (t.rationalRootSystem ht) (t.rationalBase ht) := by
    by_cases h : (t.rationalBase ht).IsPos γ
    · exact Or.inl ((mem_posRoots _ _ _).mpr h)
    · exact Or.inr ((mem_negRoots _ _ _).mpr h)
  have h1 : ([γ].map fun δ => D.rootSubgroupPoints δ A (ofAdd u.toAdd)).prod =
      ([γ].map fun δ => D.rootSubgroupPoints δ A (ofAdd v.toAdd)).prod := by
    simpa [ofAdd_toAdd] using huv
  have h2 : u.toAdd = v.toAdd := by
    rcases hroot with hp | hn
    · exact ((list_prod_map_rootSubgroupPoints_pos_inj D A (List.nodup_singleton γ)
        (fun δ hδ => by simpa [List.mem_singleton.mp hδ] using hp)).mp h1) γ
        (List.mem_singleton_self γ)
    · exact ((list_prod_map_rootSubgroupPoints_neg_inj D A (List.nodup_singleton γ)
        (fun δ hδ => by simpa [List.mem_singleton.mp hδ] using hn)).mp h1) γ
        (List.mem_singleton_self γ)
  exact Multiplicative.toAdd.injective h2

end AlgebraicGeometry.Parahoric
