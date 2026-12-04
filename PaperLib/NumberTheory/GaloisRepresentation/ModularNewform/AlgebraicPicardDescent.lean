module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.RingTheory.Valuation.ExtendToLocalization
public import TauCeti.FieldTheory.AlgebraicClosure
public import TauCeti.FieldTheory.FunctionField.ConstantExtension.Conorm
public import TauCeti.FieldTheory.FunctionField.ConstantExtension.Fibre
public import TauCeti.FieldTheory.FunctionField.ConstantExtension.FractionField
public import TauCeti.FieldTheory.FunctionField.ConstantExtension.Genus.Basic
public import TauCeti.FieldTheory.FunctionField.ConstantExtension.Parameter
public import TauCeti.FieldTheory.FunctionField.ConstantExtension.RiemannRoch
public import TauCeti.FieldTheory.FunctionField.ConstantExtension.Unramified
public import TauCeti.FieldTheory.FunctionField.Divisor.Automorphism
public import TauCeti.FieldTheory.FunctionField.Divisor.Conorm
public import TauCeti.FieldTheory.FunctionField.Divisor.Equiv
public import TauCeti.FieldTheory.FunctionField.Divisor.Principal
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Existence
public import TauCeti.FieldTheory.FunctionField.Place.OfValuationSubring
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Basic
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Conorm
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.DegreeZero
public import TauCeti.FieldTheory.FunctionField.SeparablyGenerated
public import TauCeti.FieldTheory.IsAlgClosed.Automorphism
public import TauCeti.RingTheory.TensorProduct.IsDomain

import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.RingTheory.Trace.Basic
import TauCeti.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Constant-Field Torsion Descent and Continuous Galois Action on `Pic⁰`

1. **Constant-field torsion descent** (`picZero_torsionBy_conorm_bijective_of_isAlgClosed`): for
   algebraically closed fields `k →+* K` and a function field `F / k` with a degree-one place
   `basePlace`, `conormPicZero` is injective (via `dim_divisorConorm`) and induces an isomorphism
   `Pic⁰(F)[n] ≃+ Pic⁰(FractionRing (F ⊗[k] K))[n]` whenever the latter is finite.
2. **Continuous Galois action on torsion** (`galoisActionPicZeroTorsion`,
   `isOpen_ker_galoisActionPicZeroTorsion`): for `F₀ / ℚ` with exact constants, the natural
   `Gal(ℚ̄/ℚ)`-action on `Pic⁰(FractionRing (F₀ ⊗[ℚ] ℚ̄))[n]` has open kernel in the Krull
   topology whenever `Pic⁰[n]` is finite.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer (2009),
  Chapters I and III.
* J. S. Milne, *Jacobian Varieties*, in *Arithmetic Geometry*, Springer (1986), Ch. VII.
-/

public section

open TauCeti AlgebraicGeometry Polynomial
open scoped IntermediateField TensorProduct WithZero

namespace PaperLib.GaloisRepresentation.ModularNewform.AlgebraicPicardDescent

attribute [local instance] Algebra.TensorProduct.rightAlgebra
  Algebra.TensorProduct.right_isScalarTower

/-- `FractionRing (F ⊗[k] K)` is a one-variable algebraic function field over `K`. -/
theorem isFunctionFieldConstExt {k K F : Type*} [Field k] [Field K] [Algebra k K] [Field F]
    [Algebra k F] [IsDomain (F ⊗[k] K)] (hF : IsFunctionField k F) :
    IsFunctionField K (FractionRing (F ⊗[k] K)) :=
  hF.of_isFractionRing_tensorProduct (K := K) (Q := FractionRing (F ⊗[k] K))

/-! ### 1. Automorphism-Orbit Rigidity Between Algebraically Closed Fields -/

section AutOrbitRigidity

/-- A transcendental element `c` of an algebraically closed field `K` over a field `k` can be
translated by any `a ∈ k` via a `k`-algebra automorphism of `K`. -/
theorem exists_algEquiv_apply_eq_add_algebraMap {k K : Type*} [Field k] [Field K] [Algebra k K]
    [IsAlgClosed K] {c : K} (hc : Transcendental k c) (a : k) :
    ∃ σ : K ≃ₐ[k] K, σ c = c + algebraMap k K a := by
  classical
  obtain ⟨s, hcs, hs⟩ := exists_isTranscendenceBasis_superset (s := {c})
    ((algebraicIndependent_singleton_iff ⟨c, Set.mem_singleton c⟩).2 hc)
  let i : s := ⟨c, hcs (Set.mem_singleton c)⟩
  let φ : MvPolynomial s k ≃ₐ[k] MvPolynomial s k :=
    AlgEquiv.ofAlgHom
      (MvPolynomial.aeval (Function.update MvPolynomial.X i (MvPolynomial.X i + MvPolynomial.C a)))
      (MvPolynomial.aeval (Function.update MvPolynomial.X i (MvPolynomial.X i - MvPolynomial.C a)))
      (MvPolynomial.algHom_ext fun j ↦ by by_cases hj : j = i <;> simp [hj])
      (MvPolynomial.algHom_ext fun j ↦ by by_cases hj : j = i <;> simp [hj])
  obtain ⟨τ, hτ⟩ := hs.exists_ringEquiv_apply_aeval hs φ.toRingEquiv
  refine ⟨AlgEquiv.ofRingEquiv (f := τ) fun r ↦ by simpa [φ] using hτ (MvPolynomial.C r), ?_⟩
  simpa [φ, i] using hτ (MvPolynomial.X i)

/-- **Automorphism-orbit rigidity between algebraically closed fields**: if `k` and `K` are
algebraically closed with `Algebra k K`, then every `c : K` whose `Aut(K/k)`-orbit is finite
already lies in the image of `k`. -/
theorem mem_range_of_finite_aut_orbit {k K : Type*} [Field k] [IsAlgClosed k] [Field K]
    [IsAlgClosed K] [Algebra k K] {c : K}
    (hfin : (Set.range fun σ : K ≃ₐ[k] K ↦ σ c).Finite) :
    c ∈ Set.range (algebraMap k K) := by
  by_cases halg : IsAlgebraic k c
  · obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (minpoly k c)
      (ne_of_gt (minpoly.degree_pos halg.isIntegral))
    obtain ⟨u, hu⟩ := (irreducible_X_sub_C r).associated_of_dvd
      (minpoly.irreducible halg.isIntegral) (dvd_iff_isRoot.mpr hr)
    have h0 := minpoly.aeval k c
    rw [← hu, map_mul, map_sub, aeval_X, aeval_C, mul_eq_zero] at h0
    exact h0.elim (fun hcr ↦ ⟨r, (sub_eq_zero.mp hcr).symm⟩)
      fun hu0 ↦ absurd hu0 (u.isUnit.map (aeval c)).ne_zero
  · exfalso
    have hsub : Set.range (fun a : k ↦ c + algebraMap k K a) ⊆
        Set.range (fun σ : K ≃ₐ[k] K ↦ σ c) := by
      rintro _ ⟨a, rfl⟩; exact exists_algEquiv_apply_eq_add_algebraMap halg a
    exact (Set.infinite_range_of_injective fun a₁ a₂ h ↦
      (algebraMap k K).injective (add_left_cancel h)) (hfin.subset hsub)

/-- If a group `G` acts on a finite type `X` and on a type `Y`, and the stabilizer of `x : X`
fixes `y : Y`, then the `G`-orbit of `y` is finite. -/
private theorem finite_orbit_of_stabilizer_le {G X Y : Type*} [Group G] [Finite X]
    (actX : G → X → X) (hX_one : ∀ x, actX 1 x = x)
    (hX_mul : ∀ g h x, actX (g * h) x = actX g (actX h x))
    (actY : G → Y → Y) (hY_mul : ∀ g h y, actY (g * h) y = actY g (actY h y))
    (x : X) (y : Y) (hstab : ∀ g : G, actX g x = x → actY g y = y) :
    (Set.range fun g : G ↦ actY g y).Finite := by
  classical
  have hwell : ∀ g₁ g₂ : G, actX g₁ x = actX g₂ x → actY g₁ y = actY g₂ y := fun g₁ g₂ h ↦ by
    have hy : actY (g₂⁻¹ * g₁) y = y := hstab (g₂⁻¹ * g₁) <| by
      rw [hX_mul, h, ← hX_mul, inv_mul_cancel, hX_one]
    rw [← mul_inv_cancel_left g₂ g₁, hY_mul, hy]
  refine ((Set.finite_univ.subset (Set.subset_univ (Set.range fun g : G ↦ actX g x))).image
    (fun z ↦ if hz : ∃ g : G, actX g x = z then actY hz.choose y else y)).subset ?_
  rintro _ ⟨g, rfl⟩; refine ⟨actX g x, ⟨g, rfl⟩, ?_⟩
  have hex : ∃ g' : G, actX g' x = actX g x := ⟨g, rfl⟩
  simp only [hex, ↓reduceDIte]; exact hwell hex.choose g hex.choose_spec

end AutOrbitRigidity

/-! ### 2. Place and Divisor Conorm Along Constant Extensions of Algebraically Closed Fields -/

section AlgClosedConstExt

attribute [local instance 10] Place.algebraIntegersExtension Place.isScalarTowerIntegersExtension

variable {k K F : Type*} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [Field F] [Algebra k F]

/-- The residue homomorphism `𝒪_P →ₐ[k] k` at a degree-one place `P : Place k F`. -/
noncomputable def residueToBase (hF : IsFunctionField k F) (P : Place k F) :
    P.integers →ₐ[k] k :=
  (AlgEquiv.ofBijective (Algebra.ofId k P.ResidueField)
    ⟨(algebraMap k P.ResidueField).injective,
      (Place.degree_eq_one_iff_algebraMap_surjective P).mp
        (P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF)⟩).symm.toAlgHom.comp
    { toRingHom := IsLocalRing.residue P.integers
      commutes' := fun c ↦ by
        simp [IsScalarTower.algebraMap_apply k P.integers P.ResidueField,
          IsLocalRing.ResidueField.algebraMap_eq] }

private theorem residueToBase_eq_zero_iff (hF : IsFunctionField k F) (P : Place k F)
    (x : P.integers) : residueToBase hF P x = 0 ↔ P.valuation (x : F) < 1 := by
  let e := AlgEquiv.ofBijective (Algebra.ofId k P.ResidueField)
    ⟨(algebraMap k P.ResidueField).injective,
      (Place.degree_eq_one_iff_algebraMap_surjective P).mp
        (P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF)⟩
  change e.symm (IsLocalRing.residue P.integers x) = 0 ↔ P.valuation (x : F) < 1
  rw [map_eq_zero_iff e.symm e.symm.injective, P.residue_eq_zero_iff_valuation_lt_one]

private theorem valuation_sub_residueToBase_lt_one (hF : IsFunctionField k F) (P : Place k F)
    (x : P.integers) : P.valuation ((x : F) - algebraMap k F (residueToBase hF P x)) < 1 := by
  simpa using (residueToBase_eq_zero_iff hF P
    (x - algebraMap k P.integers (residueToBase hF P x))).mp (by simp [map_sub, AlgHom.commutes])

/-- The Gauss-type `ℤᵐ⁰`-valuation on `F ⊗[k] K` induced by a place `P : Place k F` via a
`k`-basis of `K`. -/
noncomputable def tensorBasisValuation (hF : IsFunctionField k F) (P : Place k F) :
    Valuation (F ⊗[k] K) ℤᵐ⁰ :=
  let b := Module.Basis.ofVectorSpace k K; let bF := b.baseChange F
  let vfun : (F ⊗[k] K) → ℤᵐ⁰ := fun x ↦
    (bF.repr x).support.sup fun i ↦ P.valuation (bF.repr x i)
  have hv_le : ∀ x i, P.valuation (bF.repr x i) ≤ vfun x := fun x i ↦ by
    by_cases hi : i ∈ (bF.repr x).support
    · exact Finset.le_sup (f := fun j ↦ P.valuation (bF.repr x j)) hi
    · rw [Finsupp.notMem_support_iff.mp hi, map_zero]; exact zero_le
  have hv_le_iff : ∀ x (g : ℤᵐ⁰), vfun x ≤ g ↔ ∀ i, P.valuation (bF.repr x i) ≤ g := fun x g ↦
    ⟨fun h i ↦ (hv_le x i).trans h, fun h ↦ Finset.sup_le fun i _ ↦ h i⟩
  have hv_eq_zero : ∀ x, vfun x = 0 ↔ x = 0 := fun x ↦
    ⟨fun h ↦ bF.repr.injective <| Finsupp.ext fun i ↦
        (Valuation.zero_iff P.valuation).mp (le_antisymm ((hv_le x i).trans h.le) zero_le),
     by rintro rfl; simp [vfun]⟩
  have hv_smul : ∀ (f : F) (x : F ⊗[k] K), vfun (f • x) = P.valuation f * vfun x := fun f x ↦ by
    rcases eq_or_ne f 0 with rfl | _hf; · simp [vfun]
    apply le_antisymm
    · exact (hv_le_iff _ _).mpr fun i ↦ by
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul]
        exact mul_le_mul_of_nonneg_left (hv_le x i) zero_le
    · by_cases hx : x = 0; · subst hx; simp [vfun]
      have hne : (bF.repr x).support.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun he ↦
        hx (bF.repr.injective ((Finsupp.support_eq_empty.mp he).trans (map_zero _).symm))
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup _ hne (fun j ↦ P.valuation (bF.repr x j))
      rw [show vfun x = P.valuation (bF.repr x i) from hi]
      exact (by rw [map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul] :
        P.valuation f * P.valuation (bF.repr x i) = P.valuation (bF.repr (f • x) i)).trans_le
        (hv_le (f • x) i)
  have hv_tmul_one : ∀ c : K, vfun ((1 : F) ⊗ₜ[k] c) ≤ 1 := fun c ↦
    (hv_le_iff _ _).mpr fun i ↦ by
      rw [Module.Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one]
      exact P.mem_integers_iff.mp (P.algebraMap_mem_integers _)
  have hv_one : vfun 1 = 1 := by
    apply le_antisymm (hv_tmul_one 1)
    obtain ⟨i, hi⟩ : (b.repr (1 : K)).support.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun he ↦
      one_ne_zero (b.repr.injective ((Finsupp.support_eq_empty.mp he).trans (map_zero _).symm))
    have h1 : P.valuation (bF.repr (1 : F ⊗[k] K) i) = 1 := by
      change P.valuation (bF.repr ((1 : F) ⊗ₜ[k] (1 : K)) i) = 1
      rw [Module.Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one,
        P.isTrivialOn.eq_one _ (Finsupp.mem_support_iff.mp hi)]
    exact h1 ▸ hv_le 1 i
  have hv_add : ∀ x y, vfun (x + y) ≤ max (vfun x) (vfun y) := fun x y ↦
    (hv_le_iff _ _).mpr fun i ↦ by
      rw [map_add, Finsupp.add_apply]
      exact (P.valuation.map_add _ _).trans (max_le_max (hv_le x i) (hv_le y i))
  let ιInt : P.integers ⊗[k] K →ₐ[k] F ⊗[k] K :=
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom k P.integers F) (AlgHom.id k K)
  let redK : P.integers ⊗[k] K →ₐ[k] K :=
    Algebra.TensorProduct.lift ((Algebra.ofId k K).comp (residueToBase hF P)) (AlgHom.id k K)
      fun _ _ ↦ mul_comm _ _
  have hι_inj : Function.Injective ιInt := by
    let bP := b.baseChange P.integers
    have hrepr : ∀ (u : P.integers ⊗[k] K) (i : _), bF.repr (ιInt u) i = (bP.repr u i : F) := by
      intro u; induction u using TensorProduct.inductionOn with
      | tmul a c =>
        intro i; simp only [ιInt, bF, bP, Algebra.TensorProduct.map_tmul,
          IsScalarTower.toAlgHom_apply, AlgHom.id_apply, Module.Basis.baseChange_repr_tmul]
        rw [Algebra.smul_def, Algebra.smul_def, Subring.coe_mul]; rfl
      | add _ _ h₁ h₂ => intro i; simp [map_add, h₁ i, h₂ i]
    exact fun u₁ u₂ h ↦ bP.repr.injective <| Finsupp.ext fun i ↦ Subtype.ext <| by
      rw [← hrepr u₁ i, ← hrepr u₂ i, h]
  have hlift : ∀ (x : F ⊗[k] K) (hx : vfun x ≤ 1), ∃ u : P.integers ⊗[k] K, ιInt u = x ∧
      redK u = ∑ i ∈ (bF.repr x).support, algebraMap k K (residueToBase hF P
        ⟨bF.repr x i, P.mem_integers_iff.mpr ((hv_le x i).trans hx)⟩) * b i := fun x hx ↦
    ⟨∑ i ∈ (bF.repr x).support,
        (⟨bF.repr x i, P.mem_integers_iff.mpr ((hv_le x i).trans hx)⟩ : P.integers) ⊗ₜ[k] b i, by
      rw [map_sum]
      conv_rhs => rw [← bF.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        change (bF.repr x i : F) ⊗ₜ[k] b i = (bF.repr x i) • bF i
        rw [Module.Basis.baseChange_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one],
      by rw [map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ rfl⟩
  have hred_ne : ∀ (x : F ⊗[k] K), vfun x = 1 → ∀ (u : P.integers ⊗[k] K),
      ιInt u = x → redK u ≠ 0 := fun x hx u hu h0 ↦ by
    obtain ⟨u', hu', hred'⟩ := hlift x hx.le; rw [hι_inj (hu.trans hu'.symm), hred'] at h0
    have hne : (bF.repr x).support.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun he ↦
      one_ne_zero (hx.symm.trans (by simp [vfun, he]))
    obtain ⟨i, hi_mem, hi_eq⟩ := Finset.exists_mem_eq_sup _ hne (fun j ↦ P.valuation (bF.repr x j))
    exact ((residueToBase_eq_zero_iff hF P _).mp (linearIndependent_iff'.mp b.linearIndependent
      (bF.repr x).support _ (by simpa only [Algebra.smul_def] using h0) i hi_mem)).ne
      (hi_eq.symm.trans hx)
  have hv_le_one_ι : ∀ u : P.integers ⊗[k] K, vfun (ιInt u) ≤ 1 := fun u ↦ by
    induction u using TensorProduct.inductionOn with
    | tmul a c =>
      rw [show ιInt (a ⊗ₜ[k] c) = (a : F) • ((1 : F) ⊗ₜ[k] c) by
        simp [ιInt, TensorProduct.smul_tmul'], hv_smul]
      exact mul_le_one' (P.mem_integers_iff.mp a.2) (hv_tmul_one c)
    | add _ _ h₁ h₂ => rw [map_add]; exact (hv_add _ _).trans (max_le h₁ h₂)
  have hv_mul : ∀ x y, vfun (x * y) = vfun x * vfun y := fun x y ↦ by
    rcases eq_or_ne x 0 with rfl | hx; · simp [vfun]
    rcases eq_or_ne y 0 with rfl | hy; · simp [vfun]
    have hx0 := mt (hv_eq_zero x).mp hx; have hy0 := mt (hv_eq_zero y).mp hy
    obtain ⟨s, hs⟩ := P.valuation_surjective (vfun x)
    obtain ⟨t, ht⟩ := P.valuation_surjective (vfun y)
    have hs0 : s ≠ 0 := by rintro rfl; simp at hs; exact hx0 hs.symm
    have ht0 : t ≠ 0 := by rintro rfl; simp at ht; exact hy0 ht.symm
    let x' := s⁻¹ • x; let y' := t⁻¹ • y
    have hx' : vfun x' = 1 := by simp [x', hv_smul, map_inv₀, hs, inv_mul_cancel₀ hx0]
    have hy' : vfun y' = 1 := by simp [y', hv_smul, map_inv₀, ht, inv_mul_cancel₀ hy0]
    obtain ⟨u, hu, _⟩ := hlift x' hx'.le; obtain ⟨v, hv, _⟩ := hlift y' hy'.le
    have huv : ιInt (u * v) = x' * y' := by rw [map_mul, hu, hv]
    have hle1 : vfun (x' * y') ≤ 1 := huv ▸ hv_le_one_ι (u * v)
    have hmul_eq : vfun (x' * y') = 1 := by
      by_contra hne1; obtain ⟨w, hw, hredw⟩ := hlift (x' * y') hle1
      have hred0 : redK (u * v) = 0 := by
        rw [hι_inj (huv.trans hw.symm), hredw]
        exact Finset.sum_eq_zero fun i _ ↦ by
          rw [(residueToBase_eq_zero_iff hF P _).mpr
            ((hv_le _ i).trans_lt (lt_of_le_of_ne hle1 hne1)), map_zero, zero_mul]
      exact (mul_eq_zero.mp (map_mul redK u v ▸ hred0)).elim
        (hred_ne x' hx' u hu) (hred_ne y' hy' v hv)
    have hxy : x * y = (s * t) • (x' * y') := by
      simp only [x', y', Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
      rw [show (s * t) * (t⁻¹ * s⁻¹) = 1 by field_simp [hs0, ht0], one_smul]
    rw [hxy, hv_smul, hmul_eq, mul_one, map_mul, hs, ht]
  { toFun := vfun, map_zero' := (hv_eq_zero 0).mpr rfl, map_one' := hv_one,
    map_mul' := hv_mul, map_add_le_max' := hv_add }

theorem tensorBasisValuation_eq_zero_iff (hF : IsFunctionField k F) (P : Place k F)
    (x : F ⊗[k] K) : tensorBasisValuation (K := K) hF P x = 0 ↔ x = 0 := by
  classical
  change ((Module.Basis.ofVectorSpace k K).baseChange F |>.repr x).support.sup _ = 0 ↔ x = 0
  refine ⟨fun h ↦ ((Module.Basis.ofVectorSpace k K).baseChange F).repr.injective <|
      Finsupp.ext fun i ↦ (Valuation.zero_iff P.valuation).mp (le_antisymm ?_ zero_le),
    by rintro rfl; simp⟩
  by_cases hmem : i ∈ (((Module.Basis.ofVectorSpace k K).baseChange F).repr x).support
  · exact (Finset.le_sup hmem).trans h.le
  · rw [Finsupp.notMem_support_iff.mp hmem, map_zero]

theorem tensorBasisValuation_tmul (hF : IsFunctionField k F) (P : Place k F)
    (f : F) {c : K} (hc : c ≠ 0) :
    tensorBasisValuation (K := K) hF P (f ⊗ₜ[k] c) = P.valuation f := by
  let b := Module.Basis.ofVectorSpace k K; let bF := b.baseChange F
  rcases eq_or_ne f 0 with rfl | hf0; · simp
  apply le_antisymm
  · exact Finset.sup_le fun i _ ↦ by
      rw [Module.Basis.baseChange_repr_tmul, Algebra.smul_def, map_mul]
      exact (mul_le_mul_of_nonneg_right (P.mem_integers_iff.mp (P.algebraMap_mem_integers _))
        zero_le).trans (by rw [one_mul])
  · obtain ⟨i, hi⟩ : (b.repr c).support.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h ↦
      hc (b.repr.injective ((Finsupp.support_eq_empty.mp h).trans (map_zero _).symm))
    have hi' : i ∈ (bF.repr (f ⊗ₜ[k] c)).support := by
      rw [Finsupp.mem_support_iff, Module.Basis.baseChange_repr_tmul, Algebra.smul_def]
      exact mul_ne_zero ((_root_.map_ne_zero _).mpr (Finsupp.mem_support_iff.mp hi)) hf0
    exact (by rw [Module.Basis.baseChange_repr_tmul, Algebra.smul_def, map_mul,
      P.isTrivialOn.eq_one _ (Finsupp.mem_support_iff.mp hi), one_mul] :
      P.valuation f = P.valuation (bF.repr (f ⊗ₜ[k] c) i)).trans_le
      (Finset.le_sup (f := fun j ↦ P.valuation (bF.repr (f ⊗ₜ[k] c) j)) hi')

theorem tensorBasisValuation_nonZeroDivisors_le (hF : IsFunctionField k F) (P : Place k F) :
    nonZeroDivisors (F ⊗[k] K) ≤ (tensorBasisValuation (K := K) hF P).supp.primeCompl :=
  fun x hx hmem ↦ nonZeroDivisors.ne_zero hx <|
    (tensorBasisValuation_eq_zero_iff hF P x).mp ((Valuation.mem_supp_iff _ x).mp hmem)

/-- The canonical extension `placeConorm hF P` of a place `P : Place k F` to the constant-field
extension `FractionRing (F ⊗[k] K) / K`, where `k` is algebraically closed. -/
noncomputable def placeConorm (hF : IsFunctionField k F) (P : Place k F) :
    Place K (FractionRing (F ⊗[k] K)) where
  valuation := (tensorBasisValuation (K := K) hF P).extendToLocalization
    (tensorBasisValuation_nonZeroDivisors_le hF P) _
  valuation_surjective := fun g ↦ by
    obtain ⟨f, hf⟩ := P.valuation_surjective g
    refine ⟨algebraMap F (FractionRing (F ⊗[k] K)) f, ?_⟩
    rw [IsScalarTower.algebraMap_apply F (F ⊗[k] K) (FractionRing (F ⊗[k] K))]
    exact (Valuation.extendToLocalization_apply_map_apply _
      (tensorBasisValuation_nonZeroDivisors_le hF P) _ (f ⊗ₜ[k] (1 : K))).trans
      ((tensorBasisValuation_tmul hF P f one_ne_zero).trans hf)
  isTrivialOn := ⟨fun c hc ↦ by
    rw [IsScalarTower.algebraMap_apply K (F ⊗[k] K) (FractionRing (F ⊗[k] K))]
    exact (Valuation.extendToLocalization_apply_map_apply _
      (tensorBasisValuation_nonZeroDivisors_le hF P) _ ((1 : F) ⊗ₜ[k] c)).trans
      ((tensorBasisValuation_tmul hF P 1 hc).trans (map_one _))⟩

private theorem placeConorm_valuation_algebraMap_tensor (hF : IsFunctionField k F) (P : Place k F)
    (x : F ⊗[k] K) :
    (placeConorm (K := K) hF P).valuation (algebraMap (F ⊗[k] K) (FractionRing (F ⊗[k] K)) x) =
      tensorBasisValuation (K := K) hF P x :=
  Valuation.extendToLocalization_apply_map_apply _
    (tensorBasisValuation_nonZeroDivisors_le hF P) _ x

@[simp]
theorem placeConorm_valuation_algebraMap (hF : IsFunctionField k F) (P : Place k F) (f : F) :
    (placeConorm (K := K) hF P).valuation (algebraMap F (FractionRing (F ⊗[k] K)) f) =
      P.valuation f := by
  rw [IsScalarTower.algebraMap_apply F (F ⊗[k] K) (FractionRing (F ⊗[k] K))]
  exact (placeConorm_valuation_algebraMap_tensor hF P (f ⊗ₜ[k] (1 : K))).trans
    (tensorBasisValuation_tmul hF P f one_ne_zero)

@[simp]
theorem placeConorm_ord_algebraMap (hF : IsFunctionField k F) (P : Place k F) (f : F) :
    (placeConorm (K := K) hF P).ord (algebraMap F (FractionRing (F ⊗[k] K)) f) = P.ord f := by
  simp only [Place.ord_def, placeConorm_valuation_algebraMap]

theorem placeConorm_injective (hF : IsFunctionField k F) :
    Function.Injective (placeConorm (K := K) hF) := fun P₁ P₂ h ↦
  Place.ext <| Valuation.ext fun f ↦ by
    have := congrArg (fun Q : Place K (FractionRing (F ⊗[k] K)) ↦
      Q.valuation (algebraMap F _ f)) h
    simpa only [placeConorm_valuation_algebraMap] using this

/-- **Uniqueness of place extension**: any place `Q` of `FractionRing (F ⊗[k] K) / K` that is
nontrivial on `F` equals `placeConorm hF P` for a unique `P : Place k F`. -/
theorem exists_placeConorm_eq_of_not_trivialOn_base (hF : IsFunctionField k F)
    (Q : Place K (FractionRing (F ⊗[k] K)))
    (hQ : ∃ f : F, f ≠ 0 ∧ Q.valuation (algebraMap F (FractionRing (F ⊗[k] K)) f) ≠ 1) :
    ∃ P : Place k F, placeConorm (K := K) hF P = Q := by
  let F_K := FractionRing (F ⊗[k] K)
  let V : ValuationSubring F := Q.integers.comap (algebraMap F F_K)
  have hkV : ∀ c : k, algebraMap k F c ∈ V := fun c ↦ by
    change algebraMap F F_K (algebraMap k F c) ∈ Q.integers
    rw [← IsScalarTower.algebraMap_apply k F F_K, IsScalarTower.algebraMap_apply k K F_K]
    exact Q.algebraMap_mem_integers _
  have hinv1 : ∀ {a : ℤᵐ⁰}, a ≠ 0 → a⁻¹ ≤ 1 → 1 ≤ a := fun {a} ha h ↦ by
    have := mul_le_mul_of_nonneg_right h (zero_le (a := a))
    rwa [inv_mul_cancel₀ ha, one_mul] at this
  have hVtop : V ≠ ⊤ := fun htop ↦ by
    obtain ⟨f, hf0, hfv⟩ := hQ
    have hle : Q.valuation (algebraMap F F_K f) ≤ 1 :=
      Q.mem_integers_iff.mp (show f ∈ V by rw [htop]; trivial)
    have hge : (Q.valuation (algebraMap F F_K f))⁻¹ ≤ 1 := by
      simpa only [map_inv₀] using Q.mem_integers_iff.mp (show f⁻¹ ∈ V by rw [htop]; trivial)
    exact hfv (le_antisymm hle
      (hinv1 ((Valuation.ne_zero_iff Q.valuation).mpr ((_root_.map_ne_zero _).mpr hf0)) hge))
  let P : Place k F := Place.ofValuationSubring hF hkV hVtop
  have hPint : P.integers = V := Place.integers_ofValuationSubring hF hkV hVtop
  refine ⟨P, ?_⟩
  have hlt_Q : ∀ f : F, P.valuation f < 1 → Q.valuation (algebraMap F F_K f) < 1 := fun f hf ↦ by
    rcases eq_or_ne f 0 with rfl | hf0; · simp
    refine lt_of_le_of_ne ?_ fun heq ↦ ?_
    · exact Q.mem_integers_iff.mp (show f ∈ V from hPint ▸ P.mem_integers_iff.mpr hf.le)
    have hinv_val : (P.valuation f)⁻¹ ≤ 1 := by
      simpa only [map_inv₀] using P.mem_integers_iff.mp <| show f⁻¹ ∈ P.integers from
        hPint.symm ▸ Q.mem_integers_iff.mpr (by rw [map_inv₀, map_inv₀, heq, inv_one])
    exact not_lt_of_ge (hinv1 ((Valuation.ne_zero_iff P.valuation).mpr hf0) hinv_val) hf
  have hval_unit : ∀ x : F ⊗[k] K, tensorBasisValuation (K := K) hF P x = 1 →
      Q.valuation (algebraMap (F ⊗[k] K) F_K x) = 1 := fun x hx ↦ by
    let b := Module.Basis.ofVectorSpace k K; let bF := b.baseChange F
    have hcoord_le : ∀ i, P.valuation (bF.repr x i) ≤ 1 := fun i ↦ by
      by_cases hi : i ∈ (bF.repr x).support
      · exact (Finset.le_sup (f := fun j ↦ P.valuation (bF.repr x j)) hi).trans hx.le
      · rw [Finsupp.notMem_support_iff.mp hi, map_zero]; exact zero_le
    let res : _ → k := fun i ↦
      residueToBase hF P ⟨bF.repr x i, P.mem_integers_iff.mpr (hcoord_le i)⟩
    let cK : K := (bF.repr x).sum fun i _ ↦ algebraMap k K (res i) * b i
    have hcK_ne : cK ≠ 0 := fun h0 ↦ by
      have hlin : ∑ i ∈ (bF.repr x).support, res i • b i = 0 := by
        simpa only [cK, Finsupp.sum, Algebra.smul_def] using h0
      have hne : (bF.repr x).support.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun he ↦
        one_ne_zero (hx.symm.trans (by change (bF.repr x).support.sup _ = 0; simp [he]))
      obtain ⟨i, hi_mem, hi_eq⟩ :=
        Finset.exists_mem_eq_sup _ hne (fun j ↦ P.valuation (bF.repr x j))
      exact ((residueToBase_eq_zero_iff hF P _).mp
        (linearIndependent_iff'.mp b.linearIndependent (bF.repr x).support res hlin i hi_mem)).ne
        (hi_eq.symm.trans hx)
    have hdecomp : algebraMap (F ⊗[k] K) F_K x = algebraMap K F_K cK +
        ∑ i ∈ (bF.repr x).support,
          algebraMap F F_K (bF.repr x i - algebraMap k F (res i)) * algebraMap K F_K (b i) := by
      have hxsum : x = ∑ i ∈ (bF.repr x).support, bF.repr x i ⊗ₜ[k] b i := by
        conv_lhs => rw [← bF.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [Module.Basis.baseChange_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      conv_lhs => rw [hxsum]
      rw [map_sum, show cK = ∑ i ∈ (bF.repr x).support, algebraMap k K (res i) * b i from rfl,
        map_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [show algebraMap (F ⊗[k] K) F_K (bF.repr x i ⊗ₜ[k] b i) =
            algebraMap F F_K (bF.repr x i) * algebraMap K F_K (b i) by
              rw [show bF.repr x i ⊗ₜ[k] b i = (bF.repr x i ⊗ₜ[k] (1 : K)) * ((1 : F) ⊗ₜ[k] b i)
                by simp, map_mul]; rfl,
          map_sub, sub_mul, map_mul, ← IsScalarTower.algebraMap_apply k K F_K,
          IsScalarTower.algebraMap_apply k F F_K]; ring
    have hrest_lt : Q.valuation (∑ i ∈ (bF.repr x).support,
        algebraMap F F_K (bF.repr x i - algebraMap k F (res i)) * algebraMap K F_K (b i)) < 1 :=
      Q.valuation.map_sum_lt one_ne_zero fun i _ ↦ by
        rw [map_mul]
        have h1 := hlt_Q _ (valuation_sub_residueToBase_lt_one hF P
          ⟨bF.repr x i, P.mem_integers_iff.mpr (hcoord_le i)⟩)
        exact (mul_le_mul_of_nonneg_left (Q.mem_integers_iff.mp (Q.algebraMap_mem_integers (b i)))
          zero_le).trans_lt (by rwa [mul_one])
    have hconst : Q.valuation (algebraMap K F_K cK) = 1 := Q.isTrivialOn.eq_one cK hcK_ne
    rw [hdecomp, Valuation.map_add_eq_of_lt_left Q.valuation (hconst.symm ▸ hrest_lt), hconst]
  obtain ⟨t, ht⟩ := P.exists_isUniformizer
  have ht_ord : P.ord t = 1 := (Place.isUniformizer_iff_ord_eq_one P).mp ht
  have ht_ne : t ≠ 0 := by rintro rfl; simp at ht_ord
  have hQt_pos : 0 < Q.ord (algebraMap F F_K t) :=
    (Q.valuation_lt_one_iff_ord_pos ((_root_.map_ne_zero _).mpr ht_ne)).mp
      (hlt_Q t ((P.valuation_lt_one_iff_ord_pos ht_ne).mpr (by omega)))
  have hord_tensor : ∀ x : F ⊗[k] K, x ≠ 0 → Q.ord (algebraMap (F ⊗[k] K) F_K x) =
      Q.ord (algebraMap F F_K t) *
        (placeConorm (K := K) hF P).ord (algebraMap (F ⊗[k] K) F_K x) := fun x hx ↦ by
    let m : ℤ := (placeConorm (K := K) hF P).ord (algebraMap (F ⊗[k] K) F_K x)
    have hx' : algebraMap (F ⊗[k] K) F_K x ≠ 0 := by
      simpa using (IsFractionRing.injective (F ⊗[k] K) F_K).ne hx
    have hunit : tensorBasisValuation (K := K) hF P ((t ^ (-m)) • x) = 1 := by
      rw [Algebra.smul_def, map_mul, show algebraMap F (F ⊗[k] K) (t ^ (-m)) =
          (t ^ (-m)) ⊗ₜ[k] (1 : K) from rfl, tensorBasisValuation_tmul hF P _ one_ne_zero,
        zpow_neg, map_inv₀, Place.valuation_eq_exp_neg_ord P (zpow_ne_zero m ht_ne),
        P.ord_zpow t m, ht_ord, mul_one, ← placeConorm_valuation_algebraMap_tensor,
        Place.valuation_eq_exp_neg_ord _ hx', inv_mul_cancel₀ WithZero.exp_ne_zero]
    have hQunit : Q.ord (algebraMap (F ⊗[k] K) F_K ((t ^ (-m)) • x)) = 0 := by
      rw [Place.ord_def, hval_unit _ hunit]; simp
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply F (F ⊗[k] K) F_K,
      Q.ord_mul ((_root_.map_ne_zero _).mpr (zpow_ne_zero (-m) ht_ne)) hx',
      map_zpow₀, Q.ord_zpow _ (-m)] at hQunit
    linarith
  have hord_all : ∀ z : F_K,
      Q.ord z = Q.ord (algebraMap F F_K t) * (placeConorm (K := K) hF P).ord z := fun z ↦ by
    rcases eq_or_ne z 0 with rfl | hz; · simp
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := F ⊗[k] K) z
    have ha0 : a ≠ 0 := by rintro rfl; simp at hz
    have hinj := IsFractionRing.injective (F ⊗[k] K) F_K
    have ha' : algebraMap (F ⊗[k] K) F_K a ≠ 0 := by simpa using hinj.ne ha0
    have hb' : algebraMap (F ⊗[k] K) F_K b ≠ 0 := by
      simpa using hinj.ne (nonZeroDivisors.ne_zero hb)
    rw [Q.ord_div ha' hb', (placeConorm (K := K) hF P).ord_div ha' hb',
      hord_tensor a ha0, hord_tensor b (nonZeroDivisors.ne_zero hb), mul_sub]
  have hQt_one : Q.ord (algebraMap F F_K t) = 1 := by
    obtain ⟨w, hw⟩ := Q.exists_isUniformizer
    have hle1 : Q.ord (algebraMap F F_K t) ≤ 1 := Int.le_of_dvd zero_lt_one
      ⟨(placeConorm (K := K) hF P).ord w, by
        rw [← hord_all w, (Place.isUniformizer_iff_ord_eq_one Q).mp hw]⟩
    omega
  refine Place.ext (Valuation.ext fun z ↦ ?_); rcases eq_or_ne z 0 with rfl | hz; · simp
  rw [Place.valuation_eq_exp_neg_ord _ hz, Place.valuation_eq_exp_neg_ord Q hz,
    hord_all z, hQt_one, one_mul]

/-- The divisor conorm `Divisor k F →+ Divisor K (FractionRing (F ⊗[k] K))` sending each place
`P` to `placeConorm hF P`. -/
noncomputable def divisorConorm (hF : IsFunctionField k F) :
    Divisor k F →+ Divisor K (FractionRing (F ⊗[k] K)) :=
  Finsupp.mapDomain.addMonoidHom (placeConorm (K := K) hF)

@[simp]
theorem coeff_divisorConorm_placeConorm (hF : IsFunctionField k F) (D : Divisor k F)
    (P : Place k F) :
    (divisorConorm (K := K) hF D).coeff (placeConorm (K := K) hF P) = D.coeff P :=
  Finsupp.mapDomain_apply_of_injective (placeConorm_injective (K := K) hF) D P

theorem coeff_divisorConorm_of_notMem_range (hF : IsFunctionField k F) (D : Divisor k F)
    {Q : Place K (FractionRing (F ⊗[k] K))} (hQ : Q ∉ Set.range (placeConorm (K := K) hF)) :
    (divisorConorm (K := K) hF D).coeff Q = 0 :=
  Finsupp.mapDomain_of_notMem_range D Q hQ

@[simp]
theorem divisorConorm_ofPoint (hF : IsFunctionField k F) (P : Place k F) :
    divisorConorm (K := K) hF (WeilDivisor.ofPoint P) =
      WeilDivisor.ofPoint (placeConorm (K := K) hF P) := WeilDivisor.ext fun Q ↦ by
  by_cases hQ : Q ∈ Set.range (placeConorm (K := K) hF)
  · obtain ⟨P', rfl⟩ := hQ; rw [coeff_divisorConorm_placeConorm]
    by_cases h : P' = P
    · subst h; rw [WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_self]
    · rw [WeilDivisor.coeff_ofPoint_of_ne h,
        WeilDivisor.coeff_ofPoint_of_ne fun heq ↦ h (placeConorm_injective hF heq)]
  · rw [coeff_divisorConorm_of_notMem_range hF _ hQ,
      WeilDivisor.coeff_ofPoint_of_ne fun heq ↦ hQ ⟨P, heq.symm⟩]

theorem degree_divisorConorm [IsAlgClosed K] (hF : IsFunctionField k F) (D : Divisor k F) :
    Divisor.degree (divisorConorm (K := K) hF D) = Divisor.degree D := by
  have hF_K : IsFunctionField K (FractionRing (F ⊗[k] K)) := isFunctionFieldConstExt (K := K) hF
  rw [Divisor.degree_apply, Divisor.degree_apply, divisorConorm,
    Finsupp.mapDomain.addMonoidHom_apply,
    Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_mul])]
  exact Finsupp.sum_congr fun P _ ↦ by
    rw [P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF,
      (placeConorm (K := K) hF P).degree_eq_one_of_isAlgClosed_of_isFunctionField hF_K]

theorem divisorConorm_principal (hF : IsFunctionField k F) (z : Fˣ) :
    divisorConorm (K := K) hF (Divisor.principal hF z) =
      Divisor.principal (isFunctionFieldConstExt (K := K) hF)
        (Units.map (algebraMap F (FractionRing (F ⊗[k] K))).toMonoidHom z) :=
  WeilDivisor.ext fun Q ↦ by
  rw [Divisor.coeff_principal, Units.coe_map]
  change (divisorConorm (K := K) hF (Divisor.principal hF z)).coeff Q =
    Q.ord (algebraMap F (FractionRing (F ⊗[k] K)) z)
  by_cases hQ : Q ∈ Set.range (placeConorm (K := K) hF)
  · obtain ⟨P, rfl⟩ := hQ
    rw [coeff_divisorConorm_placeConorm, Divisor.coeff_principal, placeConorm_ord_algebraMap]
  · rw [coeff_divisorConorm_of_notMem_range hF _ hQ]
    have htriv : Q.valuation (algebraMap F (FractionRing (F ⊗[k] K)) z) = 1 := by
      by_contra hne; exact hQ (exists_placeConorm_eq_of_not_trivialOn_base hF Q ⟨z, z.ne_zero, hne⟩)
    simp [Place.ord_def, htriv]

omit [IsAlgClosed k] in
private theorem ratFunc_mem_subring [IsAlgClosed K] {F_K : Type*} [Field F_K]
    [Algebra k F_K] [Algebra K F_K] [Algebra F F_K] [IsScalarTower k F F_K] [IsScalarTower k K F_K]
    {R : Subring F_K} (hRK : ∀ a : K, algebraMap K F_K a ∈ R)
    (hRF : ∀ f : F, algebraMap F F_K f ∈ R) {x : F} {CK : IntermediateField K F_K}
    (eRat : RatFunc K ≃ₐ[K] CK) (heRat_X : (eRat RatFunc.X : F_K) = algebraMap F F_K x) (r : CK)
    (hroots : ∀ α : K, (eRat.symm r).denom.IsRoot α → α ∈ Set.range (algebraMap k K)) :
    (r : F_K) ∈ R := by
  let rRat : RatFunc K := eRat.symm r
  have heRat_C : ∀ a : K, (eRat (algebraMap K[X] (RatFunc K) (C a)) : F_K) = algebraMap K F_K a :=
    fun a ↦ by
      change (eRat (algebraMap K (RatFunc K) a) : F_K) = algebraMap K F_K a
      rw [AlgEquiv.commutes]; rfl
  have hprod_k : ∀ s : Multiset K, (∀ α ∈ s, α ∈ Set.range (algebraMap k K)) →
      ∃ q₀ : k[X], q₀.Monic ∧ (s.map (X - C ·)).prod = q₀.map (algebraMap k K) := fun s ↦ by
    induction s using Multiset.induction_on with
    | empty => exact fun _ ↦ ⟨1, monic_one, by simp⟩
    | cons α s ih =>
      intro hrm
      obtain ⟨q₁, hq₁m, hq₁⟩ := ih fun β hβ ↦ hrm β (Multiset.mem_cons_of_mem hβ)
      obtain ⟨a, rfl⟩ := hrm α (Multiset.mem_cons_self α s)
      exact ⟨(X - C a) * q₁, (monic_X_sub_C a).mul hq₁m, by
        simp [Multiset.map_cons, Multiset.prod_cons, Polynomial.map_mul, Polynomial.map_sub, hq₁]⟩
  have hmap_k : ∀ p : k[X], (eRat (algebraMap K[X] (RatFunc K) (p.map (algebraMap k K))) : F_K) =
      algebraMap F F_K (aeval x p) := fun p ↦ by
    induction p using Polynomial.induction_on' with
    | add _ _ hp hq =>
      rw [Polynomial.map_add, map_add, map_add, IntermediateField.coe_add, map_add, map_add, hp, hq]
    | monomial n a =>
      rw [Polynomial.map_monomial, ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, map_mul,
        map_mul, IntermediateField.coe_mul, map_pow, map_pow, IntermediateField.coe_pow,
        RatFunc.algebraMap_X, heRat_X, heRat_C, map_mul, aeval_C, map_pow, aeval_X, map_mul,
        map_pow, ← IsScalarTower.algebraMap_apply k K F_K, IsScalarTower.algebraMap_apply k F F_K]
  obtain ⟨q₀, _, hq₀⟩ := hprod_k rRat.denom.roots fun α hα ↦
    hroots α ((mem_roots (RatFunc.denom_ne_zero rRat)).mp hα)
  have hden_eq : rRat.denom = C rRat.denom.leadingCoeff * q₀.map (algebraMap k K) :=
    hq₀ ▸ (IsAlgClosed.splits rRat.denom).eq_prod_roots
  have hnum_mem : (eRat (algebraMap K[X] (RatFunc K) rRat.num) : F_K) ∈ R := by
    induction rRat.num using Polynomial.induction_on' with
    | add _ _ h₁ h₂ => rw [map_add, map_add, IntermediateField.coe_add]; exact add_mem h₁ h₂
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_mul, IntermediateField.coe_mul, map_pow, map_pow,
        IntermediateField.coe_pow, RatFunc.algebraMap_X, heRat_X, heRat_C]
      exact mul_mem (hRK a) (pow_mem (hRF x) n)
  have hden_inv_mem : ((eRat (algebraMap K[X] (RatFunc K) rRat.denom) : F_K))⁻¹ ∈ R := by
    rw [hden_eq, map_mul, map_mul, IntermediateField.coe_mul, heRat_C, hmap_k, mul_inv,
      ← map_inv₀, ← map_inv₀]
    exact mul_mem (hRK rRat.denom.leadingCoeff⁻¹) (hRF (aeval x q₀)⁻¹)
  have h1 : r = eRat (algebraMap K[X] (RatFunc K) rRat.num /
      algebraMap K[X] (RatFunc K) rRat.denom) := by
    rw [RatFunc.num_div_denom, AlgEquiv.apply_symm_apply]
  rw [h1, map_div₀, IntermediateField.coe_div, div_eq_mul_inv]; exact mul_mem hnum_mem hden_inv_mem

private theorem mem_subring_of_integers_outside_range [IsAlgClosed K] (hF : IsFunctionField k F)
    {F_K : Type*} [Field F_K] [Algebra k F_K] [Algebra K F_K] [Algebra F F_K]
    [IsScalarTower k F F_K] [IsScalarTower k K F_K] (hF_K : IsFunctionField K F_K)
    (hLD_base : (IsScalarTower.toAlgHom k K F_K).fieldRange.LinearDisjoint F)
    (hcomp_top : constantCompositum F K F_K = ⊤) (R : Subring F_K)
    (hRK : ∀ a : K, algebraMap K F_K a ∈ R) (hRF : ∀ f : F, algebraMap F F_K f ∈ R)
    (pMap : Place k F → Place K F_K)
    (hpMap : ∀ (P : Place k F) (f : F), (pMap P).valuation (algebraMap F F_K f) = P.valuation f)
    (hnot_range : ∀ (Q : Place K F_K), Q ∉ Set.range pMap →
      ∀ f : F, f ≠ 0 → Q.valuation (algebraMap F F_K f) = 1)
    {z : F_K} (hz : ∀ Q : Place K F_K, Q ∉ Set.range pMap → z ∈ Q.integers) : z ∈ R := by
  classical
  obtain ⟨x, hx, hsep⟩ := hF.exists_transcendental_and_isSeparable_adjoin_of_perfectField
  let : Algebra.IsSeparable k⟮x⟯ F := hsep
  let : FiniteDimensional k⟮x⟯ F := hF.finiteDimensional_adjoin hx
  let C := k⟮x⟯; let CK := IntermediateField.adjoin K (Set.range (algebraMap C F_K))
  have hCK_eq : CK = K⟮algebraMap F F_K x⟯ := by
    change IntermediateField.adjoin K (Set.range (algebraMap k⟮x⟯ F_K)) = K⟮algebraMap F F_K x⟯
    rw [TauCeti.IntermediateField.range_algebraMap_adjoin_simple,
      IntermediateField.adjoin_adjoin_right]
  have hxK : Transcendental K (algebraMap F F_K x) := hLD_base.transcendental_algebraMap hx
  let eRat : RatFunc K ≃ₐ[K] CK :=
    (RatFunc.algEquivOfTranscendental _ hxK).trans (IntermediateField.equivOfEq hCK_eq.symm)
  have heRat_X : (eRat RatFunc.X : F_K) = algebraMap F F_K x := by simp [eRat]
  let u := Module.finBasis C F; let uDual := u.traceDual
  let uK := constantExtensionBasisOfLinearDisjoint hLD_base hcomp_top C u
  have huK_apply : ∀ i, uK i = algebraMap F F_K (u i) :=
    constantExtensionBasisOfLinearDisjoint_apply hLD_base hcomp_top C u
  let : FiniteDimensional CK F_K := Module.Finite.of_basis uK
  have htrace_eq : ∀ f : F, (Algebra.trace CK F_K (algebraMap F F_K f) : F_K) =
      algebraMap F F_K (Algebra.trace C F f) := fun f ↦ by
    let φC : C →+* CK :=
      (algebraMap C F_K).codRestrict CK fun c ↦ IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩
    have hmat : Algebra.leftMulMatrix uK (algebraMap F F_K f) =
        (Algebra.leftMulMatrix u f).map φC := by
      ext i j; simp only [Algebra.leftMulMatrix_eq_repr_mul, Matrix.map_apply]
      have hrepr : uK.repr (algebraMap F F_K f * uK j) =
          (u.repr (f * u j)).mapRange φC (map_zero _) := by
        apply uK.repr.symm.injective
        rw [LinearEquiv.symm_apply_apply, Module.Basis.repr_symm_apply,
          Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by simp), huK_apply j,
          ← map_mul]
        conv_lhs => rw [← u.linearCombination_repr (f * u j), Finsupp.linearCombination_apply,
          map_finsuppSum]
        exact Finsupp.sum_congr fun l _ ↦ by
          rw [huK_apply l, Algebra.smul_def, Algebra.smul_def, map_mul]; rfl
      rw [hrepr, Finsupp.mapRange_apply]
    rw [Algebra.trace_eq_matrix_trace uK, Algebra.trace_eq_matrix_trace u, hmat]
    simp only [Matrix.trace, Matrix.diag, Matrix.map_apply, IntermediateField.coe_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (IsScalarTower.algebraMap_apply C F F_K _).symm
  have hcoord_trace : ∀ i, uK.repr z i = Algebra.trace CK F_K (z * algebraMap F F_K (uDual i)) := by
    intro i; apply Subtype.ext
    have hsum : Algebra.trace CK F_K (z * algebraMap F F_K (uDual i)) =
        ∑ j, uK.repr z j * Algebra.trace CK F_K (algebraMap F F_K (u j * uDual i)) := by
      conv_lhs => rw [← uK.sum_repr z, Finset.sum_mul, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [Algebra.smul_mul_assoc, LinearMap.map_smul, smul_eq_mul, huK_apply j, ← map_mul]
    rw [hsum, IntermediateField.coe_sum, Finset.sum_eq_single i]
    · rw [IntermediateField.coe_mul, htrace_eq, u.trace_mul_traceDual i i]; simp
    · intro j _ hji
      rw [IntermediateField.coe_mul, htrace_eq, u.trace_mul_traceDual j i]; simp [hji]
    · exact fun hi ↦ absurd (Finset.mem_univ i) hi
  have hcoord_mem : ∀ i, (uK.repr z i : F_K) ∈ R := fun i ↦ by
    refine ratFunc_mem_subring (k := k) hRK hRF eRat heRat_X (uK.repr z i) fun α hα ↦ ?_
    by_contra hα_not
    let P_rat := Place.adicOfIrreducible (irreducible_X_sub_C α); let P_CK := P_rat.map eRat
    have hP_CK_r : uK.repr z i ∉ P_CK.integers := by
      rw [Place.mem_integers_map_iff, Place.mem_integers_iff_ord_nonneg, not_le,
        Place.ord_adicOfIrreducible_neg_iff (irreducible_X_sub_C α)]
      exact dvd_iff_isRoot.mpr hα
    have hQ_int : ∀ Q : Place K F_K, Q.restrict K CK = P_CK →
        z * algebraMap F F_K (uDual i) ∈ Q.integers := fun Q hQ_res ↦ by
      have hQ_not_range : Q ∉ Set.range pMap := by
        rintro ⟨P, rfl⟩; let w : CK := eRat (RatFunc.X - RatFunc.C α)
        have hw_val : (w : F_K) = algebraMap F F_K x - algebraMap K F_K α := by
          change (eRat (RatFunc.X - algebraMap K (RatFunc K) α) : F_K) = _
          rw [map_sub, AddSubgroupClass.coe_sub, heRat_X, AlgEquiv.commutes]; rfl
        have hw_ne : w ≠ 0 := fun h0 ↦ by
          have h1 : RatFunc.X - RatFunc.C α = 0 := eRat.injective (h0.trans (map_zero _).symm)
          rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub] at h1
          exact X_sub_C_ne_zero α (IsFractionRing.injective K[X] (RatFunc K)
            (h1.trans (map_zero _).symm))
        have hQ_ord : 0 < (pMap P).ord (w : F_K) := by
          change 0 < (pMap P).ord (algebraMap CK F_K w)
          rw [Place.ord_algebraMap_restrict K CK (pMap P) w, hQ_res]
          refine mul_pos (Nat.cast_pos.mpr (Place.ramificationIdx_pos CK _)) ?_
          change 0 < (P_rat.map eRat).ord (eRat _)
          rw [Place.ord_map_apply, Place.ord_adicOfIrreducible_X_sub_C_self α]; exact zero_lt_one
        have hQ_lt : (pMap P).valuation (algebraMap F F_K x - algebraMap K F_K α) < 1 :=
          hw_val ▸ ((pMap P).valuation_lt_one_iff_ord_pos
            (fun h0 ↦ hw_ne (Subtype.ext h0))).mpr hQ_ord
        by_cases hxle : P.valuation x ≤ 1
        · let c := residueToBase hF P ⟨x, P.mem_integers_iff.mpr hxle⟩
          have hxc : (pMap P).valuation
              (algebraMap F F_K x - algebraMap K F_K (algebraMap k K c)) < 1 := by
            have h1 := valuation_sub_residueToBase_lt_one hF P ⟨x, P.mem_integers_iff.mpr hxle⟩
            rw [← hpMap P] at h1
            simpa only [map_sub, ← IsScalarTower.algebraMap_apply k F F_K,
              IsScalarTower.algebraMap_apply k K F_K] using h1
          have h1 := (pMap P).isTrivialOn.eq_one (α - algebraMap k K c)
            (sub_ne_zero.mpr fun h ↦ hα_not ⟨c, h.symm⟩)
          rw [show algebraMap K F_K (α - algebraMap k K c) =
              (algebraMap F F_K x - algebraMap K F_K (algebraMap k K c)) -
                (algebraMap F F_K x - algebraMap K F_K α) by rw [map_sub]; ring] at h1
          exact (Valuation.map_sub_lt _ hxc hQ_lt).ne h1
        · push Not at hxle
          have hx_gt : (pMap P).valuation (algebraMap K F_K α) <
              (pMap P).valuation (algebraMap F F_K x) :=
            ((pMap P).mem_integers_iff.mp ((pMap P).algebraMap_mem_integers α)).trans_lt
              (by rwa [hpMap P])
          rw [Valuation.map_sub_eq_of_lt_left _ hx_gt, hpMap P] at hQ_lt; exact lt_asymm hxle hQ_lt
      refine mul_mem (hz Q hQ_not_range) ?_
      rcases eq_or_ne (uDual i) 0 with h0 | h0; · simp [h0]
      exact Q.mem_integers_iff.mpr (le_of_eq (hnot_range Q hQ_not_range (uDual i) h0))
    have hint := (Place.isIntegral_iff_forall_restrict_eq_mem_integers hF_K P_CK).mpr hQ_int
    have htr_int : IsIntegral P_CK.integers (uK.repr z i) :=
      hcoord_trace i ▸ Algebra.isIntegral_trace (R := P_CK.integers) (L := CK) (F := F_K) hint
    exact hP_CK_r (IsIntegrallyClosed.isIntegral_iff.mp htr_int |> fun ⟨a, ha⟩ ↦ ha ▸ a.2)
  rw [← uK.sum_repr z]
  exact sum_mem fun i _ ↦ by
    rw [Algebra.smul_def, huK_apply i]; exact mul_mem (hcoord_mem i) (hRF _)

/-- **Riemann–Roch space base change along an algebraically closed constant extension**:
`L(Con D) = K · L(D)`. -/
theorem riemannRochSpace_divisorConorm_eq_span [IsAlgClosed K] (hF : IsFunctionField k F)
    (D : Divisor k F) :
    riemannRochSpace (divisorConorm (K := K) hF D) =
      Submodule.span K (algebraMap F (FractionRing (F ⊗[k] K)) '' riemannRochSpace D) := by
  classical
  let F_K := FractionRing (F ⊗[k] K)
  have hLD_sub : ∀ f ∈ riemannRochSpace D,
      algebraMap F F_K f ∈ riemannRochSpace (divisorConorm (K := K) hF D) := fun f hf ↦ by
    rcases eq_or_ne f 0 with rfl | hf0; · simp
    rw [mem_riemannRochSpace_iff_neg_le_ord ((_root_.map_ne_zero _).mpr hf0)]; intro Q
    by_cases hQ : Q ∈ Set.range (placeConorm (K := K) hF)
    · obtain ⟨P, rfl⟩ := hQ; rw [coeff_divisorConorm_placeConorm, placeConorm_ord_algebraMap]
      exact (mem_riemannRochSpace_iff_neg_le_ord hf0).mp hf P
    · rw [coeff_divisorConorm_of_notMem_range hF D hQ, neg_zero]
      have htriv : Q.valuation (algebraMap F F_K f) = 1 := by
        by_contra hne; exact hQ (exists_placeConorm_eq_of_not_trivialOn_base hF Q ⟨f, hf0, hne⟩)
      simp [Place.ord_def, htriv]
  refine le_antisymm (fun z hz ↦ ?_) (Submodule.span_le.mpr fun _ ⟨f, hf, hEq⟩ ↦ hEq ▸ hLD_sub f hf)
  have hz_mem : z ∈ (algebraMap (F ⊗[k] K) F_K).range :=
    mem_subring_of_integers_outside_range hF (isFunctionFieldConstExt (K := K) hF)
      (linearDisjoint_of_isFractionRing_tensorProduct (k := k) (F := F) (K := K) (Q := F_K))
      (by rw [constantCompositum_def]
          exact adjoin_range_right_eq_top_of_isFractionRing_tensorProduct (k := k))
      (algebraMap (F ⊗[k] K) F_K).range
      (fun a ↦ RingHom.mem_range.mpr
        ⟨(1 : F) ⊗ₜ[k] a, (IsScalarTower.algebraMap_apply K (F ⊗[k] K) F_K a).symm⟩)
      (fun f ↦ RingHom.mem_range.mpr
        ⟨f ⊗ₜ[k] (1 : K), (IsScalarTower.algebraMap_apply F (F ⊗[k] K) F_K f).symm⟩)
      (placeConorm (K := K) hF) (placeConorm_valuation_algebraMap (K := K) hF)
      (fun Q hQ f hf0 ↦ by
        by_contra hne; exact hQ (exists_placeConorm_eq_of_not_trivialOn_base hF Q ⟨f, hf0, hne⟩))
      (fun Q hQ ↦ by
        rcases eq_or_ne z 0 with rfl | hz0; · exact zero_mem _
        rw [Place.mem_integers_iff_ord_nonneg]
        have hle := (mem_riemannRochSpace_iff_neg_le_ord hz0).mp hz Q
        rwa [coeff_divisorConorm_of_notMem_range hF D hQ, neg_zero] at hle)
  obtain ⟨w, rfl⟩ := hz_mem
  let b := Module.Basis.ofVectorSpace k K; let bF := b.baseChange F
  have hw_sum : w = (bF.repr w).sum fun i f ↦ f ⊗ₜ[k] b i := by
    conv_lhs => rw [← bF.linearCombination_repr w, Finsupp.linearCombination_apply]
    exact Finsupp.sum_congr fun i _ ↦ by
      rw [Module.Basis.baseChange_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hcoeff_mem : ∀ i, bF.repr w i ∈ riemannRochSpace D := fun i ↦ by
    rcases eq_or_ne (bF.repr w i) 0 with h0 | h0; · rw [h0]; exact zero_mem _
    rw [mem_riemannRochSpace_iff_neg_le_ord h0]; intro P
    have hval_le : P.valuation (bF.repr w i) ≤
        (placeConorm (K := K) hF P).valuation (algebraMap (F ⊗[k] K) F_K w) := by
      rw [placeConorm_valuation_algebraMap_tensor]
      by_cases hi : i ∈ (bF.repr w).support
      · exact Finset.le_sup (f := fun j ↦ P.valuation (bF.repr w j)) hi
      · rw [Finsupp.notMem_support_iff.mp hi, map_zero]; exact zero_le
    have hw0 : algebraMap (F ⊗[k] K) F_K w ≠ 0 := fun hw0' ↦ by
      rw [hw0', map_zero] at hval_le
      exact (Valuation.ne_zero_iff P.valuation).mpr h0 (le_antisymm hval_le zero_le)
    have hzP := (mem_riemannRochSpace_iff_neg_le_ord hw0).mp hz (placeConorm hF P)
    rw [coeff_divisorConorm_placeConorm] at hzP
    rw [Place.valuation_eq_exp_neg_ord P h0, Place.valuation_eq_exp_neg_ord _ hw0] at hval_le
    have := WithZero.exp_le_exp.mp hval_le; omega
  rw [hw_sum, Finsupp.sum, map_sum]
  exact sum_mem fun i _ ↦ by
    rw [show algebraMap (F ⊗[k] K) F_K (bF.repr w i ⊗ₜ[k] b i) =
      b i • algebraMap F F_K (bF.repr w i) by
        rw [Algebra.smul_def, show bF.repr w i ⊗ₜ[k] b i =
          ((1 : F) ⊗ₜ[k] b i) * (bF.repr w i ⊗ₜ[k] (1 : K)) by simp, map_mul]; rfl]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨bF.repr w i, hcoeff_mem i, rfl⟩)

/-- **Riemann–Roch dimension preservation along an extension of algebraically closed fields**:
`ℓ(Con D) = ℓ(D)`. -/
theorem dim_divisorConorm [IsAlgClosed K] (hF : IsFunctionField k F) (D : Divisor k F) :
    Divisor.dim (divisorConorm (K := K) hF D) = Divisor.dim D := by
  have hLD := linearDisjoint_of_isFractionRing_tensorProduct (k := k) (F := F) (K := K)
    (Q := FractionRing (F ⊗[k] K))
  rw [Divisor.dim_def, riemannRochSpace_divisorConorm_eq_span,
    finrank_span_image_riemannRochSpace_of_linearDisjoint hF hLD D]

/-- The divisor class group conorm `Cl(F) →+ Cl(FractionRing (F ⊗[k] K))`. -/
noncomputable def conormClassGroup (hF : IsFunctionField k F) :
    (Place.orderSystem hF).ClassGroup →+
      (Place.orderSystem (isFunctionFieldConstExt (K := K) hF)).ClassGroup :=
  WeilDivisor.OrderSystem.ClassGroup.lift (Place.orderSystem hF)
    ((Place.orderSystem (isFunctionFieldConstExt (K := K) hF)).divisorClass.comp
      (divisorConorm (K := K) hF)) fun z ↦ by
    rw [AddMonoidHom.coe_comp, Function.comp_apply, Divisor.principalDivisor_eq,
      divisorConorm_principal]
    exact (Divisor.divisorClass_eq_zero_iff _).mpr ⟨_, rfl⟩

@[simp]
theorem conormClassGroup_divisorClass (hF : IsFunctionField k F) (D : Divisor k F) :
    conormClassGroup (K := K) hF ((Place.orderSystem hF).divisorClass D) =
      (Place.orderSystem (isFunctionFieldConstExt (K := K) hF)).divisorClass
        (divisorConorm (K := K) hF D) :=
  WeilDivisor.OrderSystem.ClassGroup.lift_divisorClass _ _ _ D

/-- The degree-zero Picard group conorm `Pic⁰(F) →+ Pic⁰(FractionRing (F ⊗[k] K))`. -/
noncomputable def conormPicZero [IsAlgClosed K] (hF : IsFunctionField k F) :
    (Divisor.degreeClass hF).ker →+
      (Divisor.degreeClass (isFunctionFieldConstExt (K := K) hF)).ker :=
  AddMonoidHom.codRestrict
    ((conormClassGroup (K := K) hF).comp (Divisor.degreeClass hF).ker.subtype) _ fun ⟨c, hc⟩ ↦ by
    obtain ⟨D, rfl⟩ := (Place.orderSystem hF).divisorClass_surjective c
    rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass] at hc
    rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, AddSubgroup.coe_subtype,
      conormClassGroup_divisorClass, Divisor.degreeClass_divisorClass, degree_divisorConorm, hc]

@[simp]
theorem coe_conormPicZero_apply [IsAlgClosed K] (hF : IsFunctionField k F)
    (c : (Divisor.degreeClass hF).ker) :
    (conormPicZero (K := K) hF c : (Place.orderSystem _).ClassGroup) =
      conormClassGroup (K := K) hF c := by
  rw [conormPicZero]; rfl

/-- **Injectivity of `Pic⁰(F) →+ Pic⁰(FractionRing (F ⊗[k] K))`** for any extension of
algebraically closed fields `k →+* K`. -/
theorem conormPicZero_injective [IsAlgClosed K] (hF : IsFunctionField k F) :
    Function.Injective (conormPicZero (K := K) hF) := by
  rw [injective_iff_map_eq_zero]; rintro ⟨c, hc⟩ hmap
  obtain ⟨D, rfl⟩ := (Place.orderSystem hF).divisorClass_surjective c
  have hDdeg : Divisor.degree D = 0 := by
    rwa [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass] at hc
  obtain ⟨w, hw⟩ := (Divisor.divisorClass_eq_zero_iff _).mp <| show
      (Place.orderSystem _).divisorClass (divisorConorm (K := K) hF D) = 0 by
    simpa [coe_conormPicZero_apply, conormClassGroup_divisorClass] using congrArg Subtype.val hmap
  have hdim_con := (Divisor.one_le_dim_iff_exists_principal_eq_of_degree_eq_zero _
    (by rw [degree_divisorConorm, hDdeg])).mpr ⟨w, hw⟩
  rw [dim_divisorConorm] at hdim_con
  obtain ⟨z, hz⟩ :=
    (Divisor.one_le_dim_iff_exists_principal_eq_of_degree_eq_zero hF hDdeg).mp hdim_con
  exact Subtype.ext ((Divisor.divisorClass_eq_zero_iff hF).mpr ⟨z, hz⟩)

end AlgClosedConstExt

/-! ### 3. Unique Minimal-Pole Effective Representative -/

section MinimalPole

/-- **Unique minimal-pole effective representative**: for an algebraically closed field `K`, a
function field `F / K`, a place `Q₀`, and any nonzero class `c ∈ Pic⁰(F)`, there exist a unique
minimal `d₀ ≥ 1` and a unique effective divisor `E ≥ 0` with `[E - d₀ • Q₀] = c`. -/
theorem existsUnique_effective_of_minimal_pole {K F : Type*} [Field K] [IsAlgClosed K] [Field F]
    [Algebra K F] (hF : IsFunctionField K F) (Q₀ : Place K F)
    {c : (Divisor.degreeClass hF).ker} (hc : c ≠ 0) :
    ∃ d₀ : ℕ, 1 ≤ d₀ ∧
      (∀ d < d₀, ∀ D : Divisor K F, (Place.orderSystem hF).divisorClass D = c →
        Divisor.dim (D + (d : ℕ) • WeilDivisor.ofPoint Q₀) = 0) ∧
      ∃! E : Divisor K F, 0 ≤ E ∧
        (Place.orderSystem hF).divisorClass (E - (d₀ : ℕ) • WeilDivisor.ofPoint Q₀) = c := by
  classical
  have hQ₀ : Q₀.degree = 1 := Q₀.degree_eq_one_of_isAlgClosed_of_isFunctionField hF
  obtain ⟨D₀, hD₀⟩ := (Place.orderSystem hF).divisorClass_surjective c.1
  have hD₀_deg : Divisor.degree D₀ = 0 := by
    have := c.2; rwa [AddMonoidHom.mem_ker, ← hD₀, Divisor.degreeClass_divisorClass] at this
  have hdim_eq : ∀ (D : Divisor K F), (Place.orderSystem hF).divisorClass D = c →
      ∀ d : ℕ, Divisor.dim (D + d • WeilDivisor.ofPoint Q₀) =
        Divisor.dim (D₀ + d • WeilDivisor.ofPoint Q₀) := fun D hD d ↦
    Divisor.dim_eq_of_linearlyEquivalent hF <| by
      simpa [AlgebraicGeometry.WeilDivisor.OrderSystem.linearlyEquivalent_iff] using
        (Place.orderSystem hF).divisorClass_eq_iff.mp (hD.trans hD₀.symm)
  have hex : ∃ d : ℕ, 1 ≤ Divisor.dim (D₀ + d • WeilDivisor.ofPoint Q₀) := ⟨genus K F, by
    have hR := Divisor.degree_add_one_sub_dim_le_genus hF (D₀ + genus K F • WeilDivisor.ofPoint Q₀)
    rw [Divisor.degree_add, hD₀_deg, zero_add, map_nsmul, Divisor.degree_ofPoint, hQ₀,
      nsmul_eq_mul, Nat.cast_one, mul_one] at hR; omega⟩
  let d₀ := Nat.find hex
  have hd₀_spec : 1 ≤ Divisor.dim (D₀ + d₀ • WeilDivisor.ofPoint Q₀) := Nat.find_spec hex
  have hd₀_min : ∀ d < d₀, Divisor.dim (D₀ + d • WeilDivisor.ofPoint Q₀) = 0 := fun d hd ↦ by
    have := Nat.find_min hex hd; omega
  have hd₀_pos : 1 ≤ d₀ := by
    by_contra h0; have hd0 : d₀ = 0 := by omega
    rw [hd0, zero_smul, add_zero] at hd₀_spec
    obtain ⟨z, hz⟩ :=
      (Divisor.one_le_dim_iff_exists_principal_eq_of_degree_eq_zero hF hD₀_deg).mp hd₀_spec
    exact hc (Subtype.ext (hD₀.symm.trans ((Divisor.divisorClass_eq_zero_iff hF).mpr ⟨z, hz⟩)))
  have hd₀_dim_one : Divisor.dim (D₀ + d₀ • WeilDivisor.ofPoint Q₀) = 1 := by
    have hle : D₀ + (d₀ - 1) • WeilDivisor.ofPoint Q₀ ≤ D₀ + d₀ • WeilDivisor.ofPoint Q₀ := by
      conv_rhs => rw [show d₀ = (d₀ - 1) + 1 by omega, add_nsmul, one_nsmul, ← add_assoc]
      exact le_add_of_nonneg_right (WeilDivisor.ofPoint_nonneg Q₀)
    have hstep := Divisor.dim_le_dim_add_degree_sub hF hle
    have hdeg_sub : Divisor.degree (D₀ + d₀ • WeilDivisor.ofPoint Q₀) -
        Divisor.degree (D₀ + (d₀ - 1) • WeilDivisor.ofPoint Q₀) = 1 := by
      simp only [Divisor.degree_add, hD₀_deg, zero_add, map_nsmul, Divisor.degree_ofPoint, hQ₀,
        nsmul_eq_mul, Nat.cast_one, mul_one]; omega
    rw [hd₀_min (d₀ - 1) (by omega), hdeg_sub, Nat.cast_zero, zero_add] at hstep; omega
  refine ⟨d₀, hd₀_pos, fun d hd D hD ↦ (hdim_eq D hD d).trans (hd₀_min d hd), ?_⟩
  obtain ⟨z, hz_mem, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot <|
    (Divisor.one_le_dim_iff_riemannRochSpace_ne_bot hF _).mp hd₀_spec
  let u : Fˣ := Units.mk0 z hz0
  let E : Divisor K F := Divisor.principal hF u + (D₀ + d₀ • WeilDivisor.ofPoint Q₀)
  refine ⟨E, ⟨WeilDivisor.le_iff.mpr fun P ↦ by
      rw [WeilDivisor.coeff_zero, WeilDivisor.coeff_add, Divisor.coeff_principal, Units.val_mk0]
      have := (mem_riemannRochSpace_iff_neg_le_ord hz0).mp hz_mem P; omega,
    by rw [show E - d₀ • WeilDivisor.ofPoint Q₀ = Divisor.principal hF u + D₀ by
        simp only [E]; abel,
      map_add, (Divisor.divisorClass_eq_zero_iff hF).mpr ⟨u, rfl⟩, zero_add, hD₀]⟩,
    fun E' ⟨hE'_nonneg, hE'_class⟩ ↦ ?_⟩
  obtain ⟨v, hv⟩ := (Divisor.divisorClass_eq_zero_iff hF).mp <| show
      (Place.orderSystem hF).divisorClass (E' - (D₀ + d₀ • WeilDivisor.ofPoint Q₀)) = 0 by
    rw [show E' - (D₀ + d₀ • WeilDivisor.ofPoint Q₀) = (E' - d₀ • WeilDivisor.ofPoint Q₀) - D₀
      by abel, map_sub, hE'_class, hD₀, sub_self]
  have hv_mem : (v : F) ∈ riemannRochSpace (D₀ + d₀ • WeilDivisor.ofPoint Q₀) := by
    rw [mem_riemannRochSpace_iff_neg_le_ord v.ne_zero]; intro P
    have hP := WeilDivisor.coeff_le_coeff hE'_nonneg P
    have hvP := congrArg (fun A : Divisor K F ↦ A.coeff P) hv
    rw [Divisor.coeff_principal, WeilDivisor.coeff_sub] at hvP; rw [WeilDivisor.coeff_zero] at hP
    omega
  have hspan : Submodule.span K
      {(⟨z, hz_mem⟩ : riemannRochSpace (D₀ + d₀ • WeilDivisor.ofPoint Q₀))} = ⊤ := by
    let := finiteDimensional_riemannRochSpace hF (D₀ + d₀ • WeilDivisor.ofPoint Q₀)
    exact Submodule.eq_top_of_finrank_eq <| by
      rw [finrank_span_singleton (Subtype.coe_ne_coe.mp hz0), ← Divisor.dim_def, hd₀_dim_one]
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hspan ▸ Submodule.mem_top :
    (⟨(v : F), hv_mem⟩ : riemannRochSpace (D₀ + d₀ • WeilDivisor.ofPoint Q₀)) ∈ _)
  have ha_eq : (v : F) = algebraMap K F a * z := by
    simpa [Algebra.smul_def] using (congrArg Subtype.val ha).symm
  have ha0 : a ≠ 0 := by rintro rfl; rw [map_zero, zero_mul] at ha_eq; exact v.ne_zero ha_eq
  have hdiv_eq : Divisor.principal hF v = Divisor.principal hF u := WeilDivisor.ext fun P ↦ by
    rw [Divisor.coeff_principal, Divisor.coeff_principal, ha_eq, Units.val_mk0,
      P.ord_mul ((_root_.map_ne_zero _).mpr ha0) hz0,
      show P.ord (algebraMap K F a) = 0 by simp [Place.ord_def, P.isTrivialOn.eq_one a ha0],
      zero_add]
  exact (sub_add_cancel E' (D₀ + d₀ • WeilDivisor.ofPoint Q₀)).symm.trans (by rw [← hv, hdiv_eq])

end MinimalPole

/-! ### 4. Automorphism Action on `FractionRing (F ⊗[k] K)` and Torsion Descent -/

section TorsionDescent

variable {k K F : Type*} [Field k] [Field K] [Algebra k K] [Field F] [Algebra k F]

/-- Lift a `k`-algebra automorphism `σ : K ≃ₐ[k] K` to an `F`-algebra automorphism `id ⊗ σ` of
`FractionRing (F ⊗[k] K)`. -/
noncomputable def autConstExt (σ : K ≃ₐ[k] K) :
    FractionRing (F ⊗[k] K) ≃ₐ[F] FractionRing (F ⊗[k] K) :=
  let eT : (F ⊗[k] K) ≃ₐ[F] (F ⊗[k] K) := Algebra.TensorProduct.congr AlgEquiv.refl σ
  AlgEquiv.ofRingEquiv (f := IsFractionRing.ringEquivOfRingEquiv eT.toRingEquiv) fun f ↦ by
    rw [IsScalarTower.algebraMap_apply F (F ⊗[k] K) (FractionRing (F ⊗[k] K)),
      IsFractionRing.ringEquivOfRingEquiv_algebraMap]; simp [eT]

@[simp]
theorem autConstExt_algebraMap_const (σ : K ≃ₐ[k] K) (c : K) :
    autConstExt (F := F) σ (algebraMap K (FractionRing (F ⊗[k] K)) c) =
      algebraMap K (FractionRing (F ⊗[k] K)) (σ c) := by
  let F_K := FractionRing (F ⊗[k] K)
  rw [IsScalarTower.algebraMap_apply K (F ⊗[k] K) F_K,
    IsScalarTower.algebraMap_apply K (F ⊗[k] K) F_K]
  exact IsFractionRing.ringEquivOfRingEquiv_algebraMap (K := F_K) (L := F_K)
    (Algebra.TensorProduct.congr (AlgEquiv.refl : F ≃ₐ[F] F) σ).toRingEquiv ((1 : F) ⊗ₜ[k] c)

@[simp]
theorem autConstExt_one : autConstExt (k := k) (K := K) (F := F) 1 = 1 :=
  AlgEquiv.ext fun z ↦ by
    let F_K := FractionRing (F ⊗[k] K)
    let e1 := (Algebra.TensorProduct.congr (AlgEquiv.refl : F ≃ₐ[F] F) (1 : K ≃ₐ[k] K)).toRingEquiv
    have h1 : e1 = RingEquiv.refl (F ⊗[k] K) := by
      ext x; induction x using TensorProduct.inductionOn with
      | tmul _ _ => rfl | add _ _ hx hy => simp [map_add, hx, hy]
    change IsFractionRing.ringEquivOfRingEquiv (K := F_K) (L := F_K) e1 z = z
    rw [h1, IsFractionRing.ringEquivOfRingEquiv_refl (A := F ⊗[k] K) (K := F_K)]; rfl

@[simp]
theorem autConstExt_mul (σ τ : K ≃ₐ[k] K) :
    autConstExt (F := F) (σ * τ) = autConstExt (F := F) σ * autConstExt (F := F) τ :=
  AlgEquiv.ext fun z ↦ by
    let F_K := FractionRing (F ⊗[k] K)
    let eσ := (Algebra.TensorProduct.congr (AlgEquiv.refl : F ≃ₐ[F] F) σ).toRingEquiv
    let eτ := (Algebra.TensorProduct.congr (AlgEquiv.refl : F ≃ₐ[F] F) τ).toRingEquiv
    let eστ := (Algebra.TensorProduct.congr (AlgEquiv.refl : F ≃ₐ[F] F) (σ * τ)).toRingEquiv
    have hmul : eστ = eτ.trans eσ := by
      ext x; induction x using TensorProduct.inductionOn with
      | tmul _ _ => rfl | add _ _ hx hy => simp [map_add, hx, hy]
    change IsFractionRing.ringEquivOfRingEquiv (K := F_K) (L := F_K) eστ z =
      IsFractionRing.ringEquivOfRingEquiv (K := F_K) (L := F_K) eσ
        (IsFractionRing.ringEquivOfRingEquiv (K := F_K) (L := F_K) eτ z)
    rw [hmul, IsFractionRing.ringEquivOfRingEquiv_comp (A := F ⊗[k] K) (B := F ⊗[k] K)
      (C := F ⊗[k] K) F_K F_K F_K eτ eσ]; rfl

variable [IsDomain (F ⊗[k] K)]

/-- The semilinear action of `Aut(K/k)` on places of `FractionRing (F ⊗[k] K) / K`. -/
noncomputable def autPlace (σ : K ≃ₐ[k] K) :
    Place K (FractionRing (F ⊗[k] K)) ≃ Place K (FractionRing (F ⊗[k] K)) :=
  Place.equivOfRingEquiv σ.toRingEquiv (autConstExt (F := F) σ).toRingEquiv
    (autConstExt_algebraMap_const (F := F) σ)

theorem autPlace_one (Q : Place K (FractionRing (F ⊗[k] K))) :
    autPlace (k := k) (F := F) 1 Q = Q :=
  Place.ext <| Valuation.ext fun z ↦ by
    rw [autPlace, Place.valuation_equivOfRingEquiv]
    change Q.valuation ((autConstExt (F := F) (1 : K ≃ₐ[k] K)).symm z) = Q.valuation z
    rw [autConstExt_one]; rfl

theorem autPlace_mul (σ τ : K ≃ₐ[k] K) (Q : Place K (FractionRing (F ⊗[k] K))) :
    autPlace (F := F) (σ * τ) Q = autPlace (F := F) σ (autPlace (F := F) τ Q) :=
  Place.ext <| Valuation.ext fun z ↦ by
    simp only [autPlace, Place.valuation_equivOfRingEquiv]
    change Q.valuation ((autConstExt (F := F) (σ * τ)).symm z) =
      Q.valuation ((autConstExt (F := F) τ).symm ((autConstExt (F := F) σ).symm z))
    rw [autConstExt_mul]; rfl

/-- The single-automorphism equivalence on `Pic⁰(FractionRing (F ⊗[k] K))`. -/
noncomputable def autPicZeroEquiv (hF : IsFunctionField k F) (σ : K ≃ₐ[k] K) :
    AddAut (Divisor.degreeClass (isFunctionFieldConstExt (K := K) hF)).ker :=
  Divisor.degreeZeroClassGroupEquivOfRingEquiv σ.toRingEquiv
    (autConstExt (F := F) σ).toRingEquiv (autConstExt_algebraMap_const (F := F) σ)
    (isFunctionFieldConstExt (K := K) hF) (isFunctionFieldConstExt (K := K) hF)

theorem autPicZeroEquiv_one (hF : IsFunctionField k F) :
    autPicZeroEquiv (K := K) hF 1 = 0 := AddEquiv.ext fun ⟨c, _⟩ ↦ by
  obtain ⟨D, rfl⟩ :=
    (Place.orderSystem (isFunctionFieldConstExt (K := K) hF)).divisorClass_surjective c
  apply Subtype.ext
  rw [autPicZeroEquiv, Divisor.coe_degreeZeroClassGroupEquivOfRingEquiv_apply,
    Divisor.classGroupEquivOfRingEquiv_divisorClass]
  change (Place.orderSystem _).divisorClass (Finsupp.domCongr (autPlace (F := F) 1) D) = _
  congr 1; exact Finsupp.ext fun Q ↦ by
    rw [Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply,
      (autPlace (k := k) (F := F) 1).symm_apply_eq.mpr (autPlace_one Q).symm]

theorem autPicZeroEquiv_mul (hF : IsFunctionField k F) (σ τ : K ≃ₐ[k] K) :
    autPicZeroEquiv (K := K) hF (σ * τ) =
      autPicZeroEquiv (K := K) hF σ + autPicZeroEquiv (K := K) hF τ := AddEquiv.ext fun ⟨c, _⟩ ↦ by
  obtain ⟨D, rfl⟩ :=
    (Place.orderSystem (isFunctionFieldConstExt (K := K) hF)).divisorClass_surjective c
  apply Subtype.ext; rw [AddAut.add_apply]
  simp only [autPicZeroEquiv, Divisor.coe_degreeZeroClassGroupEquivOfRingEquiv_apply,
    Divisor.classGroupEquivOfRingEquiv_divisorClass]
  congr 1; exact Finsupp.ext fun Q ↦ by
    simp only [Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]
    change D ((autPlace (k := k) (F := F) (σ * τ)).symm Q) =
      D ((autPlace (k := k) (F := F) τ).symm ((autPlace (k := k) (F := F) σ).symm Q))
    exact congrArg (D : Place K _ → ℤ) <| (autPlace (k := k) (F := F) (σ * τ)).injective <| by
      rw [Equiv.apply_symm_apply, autPlace_mul, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The restricted action of `Aut(K/k)` on the `n`-torsion subgroup `Pic⁰(F_K)[n]`. -/
noncomputable def autPicZeroTorsion (hF : IsFunctionField k F) (n : ℕ) :
    (K ≃ₐ[k] K) →* Multiplicative (AddAut
      (AddSubgroup.torsionBy
        (Divisor.degreeClass (isFunctionFieldConstExt (K := K) hF)).ker (n : ℤ))) where
  toFun σ := Multiplicative.ofAdd
    { toFun := fun ⟨c, hc⟩ ↦ ⟨autPicZeroEquiv (K := K) hF σ c, by
        rw [AddSubgroup.torsionBy.nsmul_iff] at hc ⊢; rw [← map_nsmul, hc, map_zero]⟩
      invFun := fun ⟨c, hc⟩ ↦ ⟨(autPicZeroEquiv (K := K) hF σ).symm c, by
        rw [AddSubgroup.torsionBy.nsmul_iff] at hc ⊢; rw [← map_nsmul, hc, map_zero]⟩
      left_inv := fun ⟨c, _⟩ ↦ Subtype.ext ((autPicZeroEquiv (K := K) hF σ).symm_apply_apply c)
      right_inv := fun ⟨c, _⟩ ↦ Subtype.ext ((autPicZeroEquiv (K := K) hF σ).apply_symm_apply c)
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
  map_one' := congrArg Multiplicative.ofAdd <| AddEquiv.ext fun ⟨c, _⟩ ↦
    Subtype.ext <| congrArg (fun f : AddAut _ ↦ f c) (autPicZeroEquiv_one (K := K) hF)
  map_mul' σ τ := congrArg Multiplicative.ofAdd <| AddEquiv.ext fun ⟨c, _⟩ ↦
    Subtype.ext <| congrArg (fun f : AddAut _ ↦ f c) (autPicZeroEquiv_mul (K := K) hF σ τ)

end TorsionDescent

section AlgClosedTorsionDescent

variable {k K F : Type*} [Field k] [IsAlgClosed k] [Field K] [IsAlgClosed K] [Algebra k K]
  [Field F] [Algebra k F]

omit [IsAlgClosed K] in
/-- Every `σ : K ≃ₐ[k] K` fixes `placeConorm hF P`. -/
theorem autPlace_placeConorm (hF : IsFunctionField k F) (σ : K ≃ₐ[k] K) (P : Place k F) :
    autPlace (F := F) σ (placeConorm (K := K) hF P) = placeConorm (K := K) hF P := by
  obtain ⟨t, ht⟩ := P.exists_isUniformizer
  have ht1 : P.ord t = 1 := (Place.isUniformizer_iff_ord_eq_one P).mp ht
  have ht0 : t ≠ 0 := by rintro rfl; simp at ht1
  obtain ⟨P', hP'⟩ := exists_placeConorm_eq_of_not_trivialOn_base hF
    (autPlace (F := F) σ (placeConorm (K := K) hF P)) ⟨t, ht0, by
      rw [autPlace, Place.valuation_equivOfRingEquiv]
      change (placeConorm (K := K) hF P).valuation
        ((autConstExt (F := F) σ).symm (algebraMap F _ t)) ≠ 1
      rw [AlgEquiv.commutes, placeConorm_valuation_algebraMap]
      exact ((P.valuation_lt_one_iff_ord_pos ht0).mpr (by omega)).ne⟩
  suffices hPP' : P' = P by rw [← hP', hPP']
  refine Place.ext (Valuation.ext fun f ↦ ?_)
  have h1 := congrArg (fun Q : Place K (FractionRing (F ⊗[k] K)) ↦
    Q.valuation (algebraMap F _ f)) hP'
  simp only [placeConorm_valuation_algebraMap, autPlace, Place.valuation_equivOfRingEquiv] at h1
  rw [h1]; change (placeConorm (K := K) hF P).valuation
    ((autConstExt (F := F) σ).symm (algebraMap F _ f)) = P.valuation f
  rw [AlgEquiv.commutes, placeConorm_valuation_algebraMap]

private theorem place_mem_range_of_finite_autPlace_orbit (hF : IsFunctionField k F)
    {Q : Place K (FractionRing (F ⊗[k] K))}
    (hQ_orbit : (Set.range fun σ : K ≃ₐ[k] K ↦ autPlace (F := F) σ Q).Finite) :
    Q ∈ Set.range (placeConorm (K := K) hF) := by
  classical
  let F_K := FractionRing (F ⊗[k] K)
  have hF_K : IsFunctionField K F_K := isFunctionFieldConstExt (K := K) hF
  have hres_mem : ∀ x : F, algebraMap F F_K x ∈ Q.integers →
      ∃ a : k, Q.valuation (algebraMap F F_K x - algebraMap K F_K (algebraMap k K a)) < 1 := by
    intro x hx
    let r : K := residueToBase hF_K Q ⟨algebraMap F F_K x, hx⟩
    have hr_lt := valuation_sub_residueToBase_lt_one hF_K Q ⟨algebraMap F F_K x, hx⟩
    have hr_orb : (Set.range fun σ : K ≃ₐ[k] K ↦ σ r).Finite :=
      (hQ_orbit.image (fun R ↦ if hR : algebraMap F F_K x ∈ R.integers then
          residueToBase hF_K R ⟨algebraMap F F_K x, hR⟩ else 0)).subset <| by
        rintro _ ⟨σ, rfl⟩; refine ⟨autPlace (F := F) σ Q, ⟨σ, rfl⟩, ?_⟩
        have hxσ : algebraMap F F_K x ∈ (autPlace (F := F) σ Q).integers := by
          rw [Place.mem_integers_iff, autPlace, Place.valuation_equivOfRingEquiv]
          change Q.valuation ((autConstExt (F := F) σ).symm (algebraMap F F_K x)) ≤ 1
          rw [AlgEquiv.commutes]; exact Q.mem_integers_iff.mp hx
        simp only [hxσ, ↓reduceDIte]
        let s := residueToBase hF_K (autPlace (F := F) σ Q) ⟨algebraMap F F_K x, hxσ⟩
        have hs_lt := valuation_sub_residueToBase_lt_one hF_K (autPlace (F := F) σ Q)
          ⟨algebraMap F F_K x, hxσ⟩
        have hσr_lt : (autPlace (F := F) σ Q).valuation
            (algebraMap F F_K x - algebraMap K F_K (σ r)) < 1 := by
          rw [autPlace, Place.valuation_equivOfRingEquiv]
          change Q.valuation ((autConstExt (F := F) σ).symm
            (algebraMap F F_K x - algebraMap K F_K (σ r))) < 1
          rw [map_sub, AlgEquiv.commutes, (autConstExt (F := F) σ).injective (by
            rw [AlgEquiv.apply_symm_apply, autConstExt_algebraMap_const] :
              autConstExt (F := F) σ ((autConstExt (F := F) σ).symm (algebraMap K F_K (σ r))) =
              autConstExt (F := F) σ (algebraMap K F_K r))]
          exact hr_lt
        by_contra hne
        have h1 := (autPlace (F := F) σ Q).isTrivialOn.eq_one (σ r - s)
          (sub_ne_zero.mpr (Ne.symm hne))
        rw [show algebraMap K F_K (σ r - s) = (algebraMap F F_K x - algebraMap K F_K s) -
            (algebraMap F F_K x - algebraMap K F_K (σ r)) by rw [map_sub]; ring] at h1
        exact (Valuation.map_sub_lt _ hs_lt hσr_lt).ne h1
    obtain ⟨a, ha⟩ := mem_range_of_finite_aut_orbit hr_orb
    exact ⟨a, ha ▸ hr_lt⟩
  refine exists_placeConorm_eq_of_not_trivialOn_base hF Q ?_
  obtain ⟨t, ht⟩ := hF.exists_transcendental; by_contra hall; push Not at hall
  obtain ⟨a, ha⟩ := hres_mem t (Q.mem_integers_iff.mpr (hall t ht.ne_zero).le)
  have h1 := hall (t - algebraMap k F a) fun h0 ↦ ht (sub_eq_zero.mp h0 ▸ isAlgebraic_algebraMap a)
  rw [map_sub, ← IsScalarTower.algebraMap_apply k F F_K,
    IsScalarTower.algebraMap_apply k K F_K] at h1
  exact ha.ne h1

/-- Restricted conorm homomorphism on `n`-torsion:
`Pic⁰(F)[n] →+ Pic⁰(FractionRing (F ⊗[k] K))[n]`. -/
noncomputable def conormPicZeroTorsion (hF : IsFunctionField k F) (n : ℕ) :
    AddSubgroup.torsionBy (Divisor.degreeClass hF).ker (n : ℤ) →+
      AddSubgroup.torsionBy
        (Divisor.degreeClass (isFunctionFieldConstExt (K := K) hF)).ker (n : ℤ) :=
  AddMonoidHom.codRestrict
    ((conormPicZero (K := K) hF).comp
      (AddSubgroup.torsionBy (Divisor.degreeClass hF).ker (n : ℤ)).subtype) _ fun ⟨_, hc⟩ ↦ by
    rw [AddSubgroup.torsionBy.nsmul_iff] at hc ⊢
    rw [AddMonoidHom.comp_apply, AddSubgroup.coe_subtype, ← map_nsmul, hc, map_zero]

omit [IsAlgClosed k] in
private theorem exists_effective_finite_orbit {F_K : Type*} [Field F_K] [Algebra K F_K]
    (hF_K : IsFunctionField K F_K) (Q₀ : Place K F_K) (n : ℕ)
    [Finite (AddSubgroup.torsionBy (Divisor.degreeClass hF_K).ker (n : ℤ))]
    (ePlace : (K ≃ₐ[k] K) → Place K F_K ≃ Place K F_K)
    (hePlace_mul : ∀ σ τ Q, ePlace (σ * τ) Q = ePlace σ (ePlace τ Q))
    (hePlace_Q₀ : ∀ σ, ePlace σ Q₀ = Q₀)
    (actPic : (K ≃ₐ[k] K) → (Divisor.degreeClass hF_K).ker →+ (Divisor.degreeClass hF_K).ker)
    (hact_one : ∀ x, actPic 1 x = x) (hact_mul : ∀ σ τ x, actPic (σ * τ) x = actPic σ (actPic τ x))
    (hact_class : ∀ σ (c : (Divisor.degreeClass hF_K).ker) (D : Divisor K F_K),
      (Place.orderSystem hF_K).divisorClass D = c.1 →
      (actPic σ c : (Place.orderSystem hF_K).ClassGroup) =
        (Place.orderSystem hF_K).divisorClass (Finsupp.domCongr (ePlace σ) D))
    {c : (Divisor.degreeClass hF_K).ker}
    (hc_tor : c ∈ AddSubgroup.torsionBy (Divisor.degreeClass hF_K).ker (n : ℤ)) (hc0 : c ≠ 0) :
    ∃ (d₀ : ℕ) (E : Divisor K F_K),
      (Place.orderSystem hF_K).divisorClass (E - d₀ • WeilDivisor.ofPoint Q₀) = c.1 ∧
      ∀ Q ∈ E.support, (Set.range fun σ : K ≃ₐ[k] K ↦ ePlace σ Q).Finite := by
  classical
  obtain ⟨d₀, _, _, E, ⟨hE_nonneg, hE_class⟩, hE_uniq⟩ :=
    existsUnique_effective_of_minimal_pole hF_K Q₀ hc0
  have hE_fixed : ∀ σ : K ≃ₐ[k] K, actPic σ c = c →
      Finsupp.domCongr (ePlace σ) E = E := fun σ hσc ↦ by
    apply hE_uniq
    refine ⟨WeilDivisor.le_iff.mpr fun Q ↦ by
      rw [WeilDivisor.coeff_zero, WeilDivisor.coeff, Finsupp.domCongr_apply,
        Finsupp.equivMapDomain_apply]; exact WeilDivisor.coeff_le_coeff hE_nonneg _, ?_⟩
    have hQ₀_fix : Finsupp.domCongr (ePlace σ) (WeilDivisor.ofPoint Q₀) =
        WeilDivisor.ofPoint Q₀ := WeilDivisor.ext fun R ↦ by
      change (WeilDivisor.ofPoint Q₀).coeff ((ePlace σ).symm R) = (WeilDivisor.ofPoint Q₀).coeff R
      by_cases hR : R = Q₀
      · subst hR; rw [(ePlace σ).symm_apply_eq.mpr (hePlace_Q₀ σ).symm]
      · rw [WeilDivisor.coeff_ofPoint_of_ne (fun h ↦
            hR (((ePlace σ).symm_apply_eq.mp h).trans (hePlace_Q₀ σ))),
          WeilDivisor.coeff_ofPoint_of_ne hR]
    have hcl := (hact_class σ c (E - d₀ • WeilDivisor.ofPoint Q₀) hE_class).symm.trans
      (congrArg Subtype.val hσc)
    rwa [map_sub, map_nsmul, hQ₀_fix] at hcl
  have hE_orb : (Set.range fun σ : K ≃ₐ[k] K ↦ Finsupp.domCongr (ePlace σ) E).Finite :=
    finite_orbit_of_stabilizer_le
      (actX := fun (σ : K ≃ₐ[k] K)
          (x : AddSubgroup.torsionBy (Divisor.degreeClass hF_K).ker (n : ℤ)) ↦
        ⟨actPic σ x.1, by
          rw [AddSubgroup.torsionBy.nsmul_iff, ← map_nsmul,
            AddSubgroup.torsionBy.nsmul_iff.mp x.2, map_zero]⟩)
      (fun x ↦ Subtype.ext (hact_one x.1)) (fun σ τ x ↦ Subtype.ext (hact_mul σ τ x.1))
      (fun σ D ↦ Finsupp.domCongr (ePlace σ) D)
      (fun σ τ D ↦ Finsupp.ext fun R ↦ congrArg (D : Place K F_K → ℤ) <|
        (ePlace (σ * τ)).injective <| by
          rw [Equiv.apply_symm_apply, hePlace_mul, Equiv.apply_symm_apply, Equiv.apply_symm_apply])
      ⟨c, hc_tor⟩ E fun σ hσ ↦ hE_fixed σ (congrArg Subtype.val hσ)
  refine ⟨d₀, E, hE_class, fun Q hQ ↦ (hE_orb.biUnion fun D _ ↦ D.support.finite_toSet).subset ?_⟩
  rintro _ ⟨σ, rfl⟩; refine Set.mem_biUnion ⟨σ, rfl⟩ ?_
  rw [Finset.mem_coe, Finsupp.mem_support_iff]
  change (Finsupp.domCongr (ePlace σ) E) (ePlace σ Q) ≠ 0
  rw [Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply]
  exact Finsupp.mem_support_iff.mp hQ

/-- **Constant-field torsion descent between algebraically closed fields**: for an extension
`k →+* K` of algebraically closed fields, a function field `F / k` admitting a degree-1 place
`basePlace`, and `n ≥ 1` such that `Pic⁰(FractionRing (F ⊗[k] K))[n]` is finite, the conorm map
`Pic⁰(F)[n] →+ Pic⁰(FractionRing (F ⊗[k] K))[n]` is bijective. -/
theorem picZero_torsionBy_conorm_bijective_of_isAlgClosed (hF : IsFunctionField k F)
    (_hex : IsIntegrallyClosedIn k F) (basePlace : Place k F) (_hbasePlace : basePlace.degree = 1)
    {n : ℕ} (_hn : 1 ≤ n)
    [Finite (AddSubgroup.torsionBy
      (Divisor.degreeClass (isFunctionFieldConstExt (K := K) hF)).ker (n : ℤ))] :
    Function.Bijective (conormPicZeroTorsion (K := K) hF n) := by
  classical
  let F_K := FractionRing (F ⊗[k] K)
  have hF_K : IsFunctionField K F_K := isFunctionFieldConstExt (K := K) hF
  refine ⟨fun a b h ↦ Subtype.ext (conormPicZero_injective (K := K) hF (congrArg Subtype.val h)),
    ?_⟩
  rintro ⟨c, hc_tor⟩
  by_cases hc0 : c = 0; · exact ⟨0, Subtype.ext (by simp [conormPicZeroTorsion, hc0])⟩
  let Q₀ : Place K F_K := placeConorm hF basePlace
  obtain ⟨d₀, E, hE_class, hE_orb⟩ := exists_effective_finite_orbit (k := k) hF_K Q₀ n
    (autPlace (F := F)) (autPlace_mul (F := F)) (fun σ ↦ autPlace_placeConorm hF σ basePlace)
    (fun σ ↦ (autPicZeroEquiv (K := K) hF σ).toAddMonoidHom)
    (fun x ↦ congrArg (fun f : AddAut _ ↦ f x) (autPicZeroEquiv_one hF))
    (fun σ τ x ↦ by
      change autPicZeroEquiv (K := K) hF (σ * τ) x = _
      rw [autPicZeroEquiv_mul, AddAut.add_apply]; rfl)
    (fun σ c' D hD ↦ by
      change ((autPicZeroEquiv (K := K) hF σ c').1 : (Place.orderSystem _).ClassGroup) = _
      rw [autPicZeroEquiv, Divisor.coe_degreeZeroClassGroupEquivOfRingEquiv_apply, ← hD,
        Divisor.classGroupEquivOfRingEquiv_divisorClass]; rfl)
    hc_tor hc0
  have hQ_range : ∀ Q ∈ E.support, Q ∈ Set.range (placeConorm (K := K) hF) := fun Q hQ ↦
    place_mem_range_of_finite_autPlace_orbit hF (hE_orb Q hQ)
  let E₀ : Divisor k F := E.comapDomain (placeConorm (K := K) hF)
    (placeConorm_injective (K := K) hF).injOn
  have hE₀_con : divisorConorm (K := K) hF E₀ = E := WeilDivisor.ext fun Q ↦ by
    by_cases hQr : Q ∈ Set.range (placeConorm (K := K) hF)
    · obtain ⟨P, rfl⟩ := hQr; rw [coeff_divisorConorm_placeConorm]
      exact E.comapDomain_apply (placeConorm (K := K) hF)
        (placeConorm_injective (K := K) hF).injOn P
    · rw [coeff_divisorConorm_of_notMem_range hF E₀ hQr]
      by_contra hne; exact hQr (hQ_range Q (Finsupp.mem_support_iff.mpr (Ne.symm hne)))
  let D_base : Divisor k F := E₀ - d₀ • WeilDivisor.ofPoint basePlace
  have hD_base_con : divisorConorm (K := K) hF D_base = E - d₀ • WeilDivisor.ofPoint Q₀ := by
    simp only [D_base, map_sub, map_nsmul, hE₀_con, divisorConorm_ofPoint, Q₀]
  let c₀ : (Divisor.degreeClass hF).ker := ⟨(Place.orderSystem hF).divisorClass D_base, by
    rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass,
      ← degree_divisorConorm (K := K) hF D_base, hD_base_con,
      ← Divisor.degreeClass_divisorClass hF_K, hE_class]; exact c.2⟩
  have hc₀_map : conormPicZero (K := K) hF c₀ = c := Subtype.ext <| by
    rw [coe_conormPicZero_apply, conormClassGroup_divisorClass, hD_base_con, hE_class]
  exact ⟨⟨c₀, by
    rw [AddSubgroup.torsionBy.nsmul_iff]
    exact conormPicZero_injective (K := K) hF <| by
      rw [map_nsmul, map_zero, hc₀_map]; exact AddSubgroup.torsionBy.nsmul_iff.mp hc_tor⟩,
    Subtype.ext hc₀_map⟩

/-- The additive group isomorphism `Pic⁰(F)[n] ≃+ Pic⁰(FractionRing (F ⊗[k] K))[n]` for an
extension of algebraically closed fields `k →+* K`. -/
noncomputable def picZeroTorsionConormEquiv (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (basePlace : Place k F) (hbasePlace : basePlace.degree = 1)
    {n : ℕ} (hn : 1 ≤ n)
    [Finite (AddSubgroup.torsionBy
      (Divisor.degreeClass (isFunctionFieldConstExt (K := K) hF)).ker (n : ℤ))] :
    AddSubgroup.torsionBy (Divisor.degreeClass hF).ker (n : ℤ) ≃+
      AddSubgroup.torsionBy
        (Divisor.degreeClass (isFunctionFieldConstExt (K := K) hF)).ker (n : ℤ) :=
  AddEquiv.ofBijective (conormPicZeroTorsion (K := K) hF n)
    (picZero_torsionBy_conorm_bijective_of_isAlgClosed hF hex basePlace hbasePlace hn)

end AlgClosedTorsionDescent

/-! ### 5. Continuous Galois Action on `Pic⁰(F₀ ⊗_ℚ ℚ̄)[n]` -/

section GaloisAction

/-- The Galois action `Gal(ℚ̄/ℚ) →* Multiplicative (AddAut (Pic⁰(FractionRing (F₀ ⊗[ℚ] ℚ̄))[n]))`
for a function field `F₀ / ℚ` with exact constants. -/
noncomputable def galoisActionPicZeroTorsion {F₀ : Type*} [Field F₀] [Algebra ℚ F₀]
    (hF₀ : IsFunctionField ℚ F₀) (hex₀ : IsIntegrallyClosedIn ℚ F₀) (n : ℕ) :
    let := isDomain_tensorProduct_of_isIntegrallyClosedIn hex₀ (AlgebraicClosure ℚ)
    (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* Multiplicative (AddAut
      (AddSubgroup.torsionBy
        (Divisor.degreeClass (isFunctionFieldConstExt (K := AlgebraicClosure ℚ) hF₀)).ker
          (n : ℤ))) :=
  let := isDomain_tensorProduct_of_isIntegrallyClosedIn hex₀ (AlgebraicClosure ℚ)
  autPicZeroTorsion (k := ℚ) (K := AlgebraicClosure ℚ) hF₀ n

private theorem finiteDimensional_finset_sup {k K α : Type*} [Field k] [Field K] [Algebra k K]
    (s : Finset α) (f : α → IntermediateField k K) (hf : ∀ a ∈ s, FiniteDimensional k (f a)) :
    FiniteDimensional k (s.sup f : IntermediateField k K) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sup_empty]; infer_instance
  | insert a s _ ih =>
    rw [Finset.sup_insert]; have := hf a (Finset.mem_insert_self a s)
    have := ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    exact IntermediateField.finiteDimensional_sup (f a) (s.sup f)

private theorem exists_fixingSubgroup_autPlace {k K F₀ : Type*} [Field k] [Field K] [Algebra k K]
    [Algebra.IsAlgebraic k K] [Field F₀] [Algebra k F₀] [IsDomain (F₀ ⊗[k] K)]
    (hF₀ : IsFunctionField k F₀) (Q : Place K (FractionRing (F₀ ⊗[k] K))) :
    ∃ L : IntermediateField k K, FiniteDimensional k L ∧
      ∀ σ ∈ L.fixingSubgroup, autPlace (F := F₀) σ Q = Q := by
  classical
  let F_K := FractionRing (F₀ ⊗[k] K)
  have hcomp : constantCompositum F₀ K F_K = ⊤ := by
    rw [constantCompositum_def]
    exact adjoin_range_right_eq_top_of_isFractionRing_tensorProduct (k := k)
  have : Algebra.IsAlgebraic F₀ F_K := isAlgebraic_of_constantCompositum_eq_top (k := k) hcomp
  have hres_aut : ∀ σ : K ≃ₐ[k] K, (autPlace (F := F₀) σ Q).restrict k F₀ = Q.restrict k F₀ :=
    fun σ ↦ (Place.restrict_eq_iff_integers_le k F₀ _ _).mpr fun x hx ↦ by
      rw [Place.mem_integers_iff, autPlace, Place.valuation_equivOfRingEquiv]
      change Q.valuation ((autConstExt (F := F₀) σ).symm (algebraMap F₀ _ x)) ≤ 1
      rw [AlgEquiv.commutes]
      exact Q.mem_integers_iff.mp ((Place.mem_integers_restrict_iff k F₀ Q x).mp hx)
  have hfib_fin :=
    Place.finite_setOf_restrict_eq_of_constantCompositum_eq_top hF₀ hcomp (Q.restrict k F₀)
  let S := hfib_fin.toFinset.erase Q
  have hsep : ∀ Q' : Place K F_K, ∃ z : F_K, Q' ≠ Q → z ∈ Q.integers ∧ z ∉ Q'.integers :=
    fun Q' ↦ if h : Q' = Q then ⟨0, fun hne ↦ (hne h).elim⟩ else
      let ⟨z, h₁, h₂⟩ := Place.exists_mem_integers_notMem_integers (Ne.symm h)
      ⟨z, fun _ ↦ ⟨h₁, h₂⟩⟩
  choose z hz using hsep
  obtain ⟨L, hL_fin, hzL⟩ :=
    exists_finiteDimensional_constantSubfield_of_finset_subset_constantCompositum
      (k := k) (F := F₀) (S.image z) (fun _ _ ↦ hcomp ▸ IntermediateField.mem_top)
  refine ⟨L, hL_fin, fun σ hσ ↦ ?_⟩
  let eqIF : IntermediateField F₀ F_K :=
    { carrier := {y | autConstExt (F := F₀) σ y = y}
      mul_mem' := fun ha hb ↦ by rw [Set.mem_ofPred_eq] at ha hb ⊢; rw [map_mul, ha, hb]
      one_mem' := map_one _
      add_mem' := fun ha hb ↦ by rw [Set.mem_ofPred_eq] at ha hb ⊢; rw [map_add, ha, hb]
      zero_mem' := map_zero _
      inv_mem' := fun _ ha ↦ by rw [Set.mem_ofPred_eq] at ha ⊢; rw [map_inv₀, ha]
      algebraMap_mem' := fun f ↦ (autConstExt (F := F₀) σ).commutes f }
  have hfix_comp : constantCompositum F₀ L F_K ≤ eqIF := by
    rw [constantCompositum_def, IntermediateField.adjoin_le_iff]; rintro _ ⟨a, rfl⟩
    change autConstExt (F := F₀) σ (algebraMap L _ a) = algebraMap L _ a
    rw [IsScalarTower.algebraMap_apply L K _, autConstExt_algebraMap_const]
    exact congrArg (algebraMap K _) ((IntermediateField.mem_fixingSubgroup_iff L σ).mp hσ a a.2)
  by_contra hne
  have hmemS : autPlace (F := F₀) σ Q ∈ S :=
    Finset.mem_erase.mpr ⟨hne, hfib_fin.mem_toFinset.mpr (hres_aut σ)⟩
  have hz_pair := hz (autPlace (F := F₀) σ Q) hne
  refine hz_pair.2 ?_
  rw [Place.mem_integers_iff, autPlace, Place.valuation_equivOfRingEquiv]
  change Q.valuation ((autConstExt (F := F₀) σ).symm (z (autPlace (F := F₀) σ Q))) ≤ 1
  have hinv : (autConstExt (F := F₀) σ).symm (z (autPlace (F := F₀) σ Q)) =
      z (autPlace (F := F₀) σ Q) := (autConstExt (F := F₀) σ).injective <| by
    rw [AlgEquiv.apply_symm_apply, hfix_comp (hzL _ (Finset.mem_image_of_mem z hmemS))]
  rw [hinv]; exact Q.mem_integers_iff.mp hz_pair.1

private theorem isOpen_ker_of_place_open {k K F_K : Type*} [Field k] [Field K] [Algebra k K]
    [Field F_K] [Algebra K F_K] (hF_K : IsFunctionField K F_K) (n : ℕ)
    [Finite (AddSubgroup.torsionBy (Divisor.degreeClass hF_K).ker (n : ℤ))]
    (φ : (K ≃ₐ[k] K) →* Multiplicative (AddAut
      (AddSubgroup.torsionBy (Divisor.degreeClass hF_K).ker (n : ℤ))))
    (ePlace : (K ≃ₐ[k] K) → Place K F_K ≃ Place K F_K)
    (hφ : ∀ (σ : K ≃ₐ[k] K) (c : (Divisor.degreeClass hF_K).ker) (hc) (D : Divisor K F_K),
      (Place.orderSystem hF_K).divisorClass D = c.1 →
      ((Multiplicative.toAdd (φ σ) ⟨c, hc⟩).1 : (Place.orderSystem hF_K).ClassGroup) =
        (Place.orderSystem hF_K).divisorClass (Finsupp.domCongr (ePlace σ) D))
    (hplace_open : ∀ Q : Place K F_K, ∃ L : IntermediateField k K, FiniteDimensional k L ∧
      ∀ σ ∈ L.fixingSubgroup, ePlace σ Q = Q) :
    IsOpen φ.ker.carrier := by
  classical
  have hclass_open : ∀ c : AddSubgroup.torsionBy (Divisor.degreeClass hF_K).ker (n : ℤ),
      ∃ L : IntermediateField k K, FiniteDimensional k L ∧
        ∀ σ ∈ L.fixingSubgroup, Multiplicative.toAdd (φ σ) c = c := by
    rintro ⟨c, hc⟩; obtain ⟨D, hD⟩ := (Place.orderSystem hF_K).divisorClass_surjective c.1
    choose LQ hLQ_fin hLQ_fix using hplace_open
    refine ⟨D.support.sup LQ, finiteDimensional_finset_sup D.support LQ fun Q _ ↦ hLQ_fin Q,
      fun σ hσ ↦ ?_⟩
    have hfixD : Finsupp.domCongr (ePlace σ) D = D := Finsupp.ext fun R ↦ by
      have hfixQ : ∀ Q ∈ D.support, ePlace σ Q = Q := fun Q hQ ↦
        hLQ_fix Q σ (IntermediateField.fixingSubgroup_antitone (Finset.le_sup hQ) hσ)
      rw [Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]
      by_cases hR : R ∈ D.support
      · rw [(ePlace σ).symm_apply_eq.mpr (hfixQ R hR).symm]
      · have hinv : (ePlace σ).symm R ∉ D.support := fun hm ↦ by
          have h1 := hfixQ _ hm; rw [Equiv.apply_symm_apply] at h1; exact hR (h1 ▸ hm)
        rw [Finsupp.notMem_support_iff.mp hR, Finsupp.notMem_support_iff.mp hinv]
    apply Subtype.ext; apply Subtype.ext; rw [hφ σ c hc D hD, hfixD, hD]
  let : Fintype (AddSubgroup.torsionBy (Divisor.degreeClass hF_K).ker (n : ℤ)) := Fintype.ofFinite _
  choose Lc hLc_fin hLc_fix using hclass_open
  have : FiniteDimensional k (Finset.univ.sup Lc : IntermediateField k K) :=
    finiteDimensional_finset_sup Finset.univ Lc fun c _ ↦ hLc_fin c
  exact Subgroup.isOpen_mono (fun σ hσ ↦ by
    rw [MonoidHom.mem_ker]; apply Multiplicative.toAdd.injective; apply AddEquiv.ext; intro c
    exact hLc_fix c σ
      (IntermediateField.fixingSubgroup_antitone (Finset.le_sup (Finset.mem_univ c)) hσ))
    (Finset.univ.sup Lc : IntermediateField k K).fixingSubgroup_isOpen

/-- **Openness of the kernel of the Galois action on torsion**: when `F₀ / ℚ` has exact constants
and `Pic⁰(FractionRing (F₀ ⊗[ℚ] AlgebraicClosure ℚ))[n]` is finite, the kernel of
`galoisActionPicZeroTorsion` is open in the Krull topology on `Gal(AlgebraicClosure ℚ / ℚ)`. -/
theorem isOpen_ker_galoisActionPicZeroTorsion {F₀ : Type*} [Field F₀] [Algebra ℚ F₀]
    (hF₀ : IsFunctionField ℚ F₀) (hex₀ : IsIntegrallyClosedIn ℚ F₀) (_basePlace : Place ℚ F₀)
    (_hbasePlace : _basePlace.degree = 1) (n : ℕ)
    (hfin : let := isDomain_tensorProduct_of_isIntegrallyClosedIn hex₀ (AlgebraicClosure ℚ)
      Finite (AddSubgroup.torsionBy
        (Divisor.degreeClass (isFunctionFieldConstExt (K := AlgebraicClosure ℚ) hF₀)).ker
          (n : ℤ))) :
    let := isDomain_tensorProduct_of_isIntegrallyClosedIn hex₀ (AlgebraicClosure ℚ)
    IsOpen (galoisActionPicZeroTorsion hF₀ hex₀ n).ker.carrier := by
  let := isDomain_tensorProduct_of_isIntegrallyClosedIn hex₀ (AlgebraicClosure ℚ)
  let := hfin
  exact isOpen_ker_of_place_open (isFunctionFieldConstExt (K := AlgebraicClosure ℚ) hF₀) n
    (galoisActionPicZeroTorsion hF₀ hex₀ n) (autPlace (F := F₀))
    (fun σ c _ D hD ↦ by
      change ((autPicZeroEquiv (K := AlgebraicClosure ℚ) hF₀ σ c).1 :
        (Place.orderSystem _).ClassGroup) = _
      rw [autPicZeroEquiv, Divisor.coe_degreeZeroClassGroupEquivOfRingEquiv_apply, ← hD,
        Divisor.classGroupEquivOfRingEquiv_divisorClass]; rfl)
    (exists_fixingSubgroup_autPlace (k := ℚ) (K := AlgebraicClosure ℚ) hF₀)

end GaloisAction

end PaperLib.GaloisRepresentation.ModularNewform.AlgebraicPicardDescent
