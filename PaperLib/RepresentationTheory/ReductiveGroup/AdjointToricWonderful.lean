module

public import PaperLib.RepresentationTheory.ReductiveGroup.FlagSphericalWonderful
public import Mathlib.RingTheory.Spectrum.Prime.Topology
import TauCeti.RingTheory.Spectrum.Prime.Topology

/-!
# General-Rank Split Adjoint Toric Wonderful Realization

This module constructs the rank-`r` split adjoint toric wonderful model `T_ad ↷ k^r` over an
arbitrary field `k` under standard Lean axioms, establishing:

* the root-lattice character isomorphism `Hom(Multiplicative (ℤΦ), kˣ) ≃* (Δ → kˣ)` evaluated on
  the simple-root `ℤ`-basis;
* the wonderful `T_ad`-stratification of `k^r` by coordinate hyperplanes `D_i = {x | x_i = 0}`
  with `2^r` orbits, open torus orbit `X_∅^∘ ≃ T_ad`, and Zariski-open dense principal open set
  `D(∏ i, X_i) ⊆ Spec k[X₀, ..., X_{r-1}]`;
* simple normal crossings of the boundary divisors: linear independence of coordinate
  differentials `dx_i`, surjectivity of the normal restriction `k^r → k^I`, exact tangent
  intersection dimension `r - |I|`, and smooth closed-stratum coordinate rings
  `k[X₀, ..., X_{r-1}] / (X_i : i ∈ I) ≃ₐ[k] k[X_j : j ∉ I]`;
* the canonical cone-orbit bijection between the `2^r` cones of `adjointWonderfulColoredFan b`
  and the `2^r` orbits of `T_ad ↷ k^r`.

## Main declarations

* `SphericalVariety.adjointTorusSimpleRootEquiv`,
  `SphericalVariety.adjointTorusSimpleRootEquiv_apply`,
  `SphericalVariety.adjointToricBoundaryDivisor`,
  `SphericalVariety.adjointToricBoundaryDivisor_def`,
  `SphericalVariety.mem_adjointToricBoundaryDivisor_iff`,
  `SphericalVariety.instIsWonderfulStratificationAdjointToric`,
  `SphericalVariety.natCard_adjointToric_orbits`,
  `SphericalVariety.adjointToricOpenOrbitEquiv`,
  `SphericalVariety.coe_adjointToricOpenOrbitEquiv_apply`,
  `SphericalVariety.coe_adjointToricOpenOrbitEquiv_smul`,
  `SphericalVariety.isOpen_and_dense_adjointToricOpenOrbit_primeSpectrum`,
  `SphericalVariety.linearIndependent_adjointToricDivisorDifferentials`,
  `SphericalVariety.surjective_adjointToricNormalRestriction`,
  `SphericalVariety.finrank_adjointToricClosedStratum_tangent`,
  `SphericalVariety.adjointToricClosedStratumCoordRingEquiv`,
  `SphericalVariety.adjointWonderfulConeOrbitEquiv`,
  `SphericalVariety.adjointWonderfulConeOrbitEquiv_apply`.
-/

public section

open scoped TensorProduct

namespace SphericalVariety

section AdjointToricRealization

/-- Canonical group isomorphism `Hom(Multiplicative (ℤΦ), kˣ) ≃* (Δ → kˣ)` sending a character
of the root lattice to its values on the simple-root `ℤ`-basis `b.toWeightBasisInt`. -/
@[expose] noncomputable def adjointTorusSimpleRootEquiv {ι M N : Type*}
    [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N} (b : P.Base)
    (k : Type*) [Field k] : (Multiplicative (P.rootSpan ℤ) →* kˣ) ≃* (b.support → kˣ) where
  toFun χ i := χ (Multiplicative.ofAdd (b.toWeightBasisInt i))
  invFun t :=
    { toFun := fun x ↦ (b.toWeightBasisInt.repr (Multiplicative.toAdd x)).prod fun i c ↦ t i ^ c
      map_one' := by simp
      map_mul' := fun x y ↦ by
        change (b.toWeightBasisInt.repr (Multiplicative.toAdd x + Multiplicative.toAdd y)).prod
            (fun i c ↦ t i ^ c) = _
        rw [map_add, Finsupp.prod_add_index' (fun _ ↦ zpow_zero _) (fun _ _ _ ↦ zpow_add _ _ _)] }
  left_inv χ := MonoidHom.ext fun x ↦ by
    have hsum : (b.toWeightBasisInt.repr (Multiplicative.toAdd x)).sum
          (fun i c ↦ c • b.toWeightBasisInt i) = Multiplicative.toAdd x := by
      simpa [Finsupp.linearCombination_apply] using
        b.toWeightBasisInt.linearCombination_repr (Multiplicative.toAdd x)
    calc ((b.toWeightBasisInt.repr (Multiplicative.toAdd x)).prod fun i c ↦
          χ (Multiplicative.ofAdd (b.toWeightBasisInt i)) ^ c)
        = (b.toWeightBasisInt.repr (Multiplicative.toAdd x)).prod fun i c ↦
            χ (Multiplicative.ofAdd (c • b.toWeightBasisInt i)) :=
          Finsupp.prod_congr fun i _ ↦ by rw [ofAdd_zsmul, map_zpow]
      _ = χ (Multiplicative.ofAdd ((b.toWeightBasisInt.repr (Multiplicative.toAdd x)).sum
            fun i c ↦ c • b.toWeightBasisInt i)) := by
          simp only [Finsupp.sum, Finsupp.prod, _root_.ofAdd_sum, map_prod]
      _ = χ x := by rw [hsum, ofAdd_toAdd]
  right_inv t := funext fun i ↦ by
    change (b.toWeightBasisInt.repr (b.toWeightBasisInt i)).prod (fun j c ↦ t j ^ c) = t i; simp
  map_mul' _ _ := rfl

/-- Evaluates `adjointTorusSimpleRootEquiv b k χ` on a simple root `i : b.support`. -/
@[simp, grind =] theorem adjointTorusSimpleRootEquiv_apply {ι M N : Type*}
    [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N} (b : P.Base)
    (k : Type*) [Field k] (χ : Multiplicative (P.rootSpan ℤ) →* kˣ) (i : b.support) :
    adjointTorusSimpleRootEquiv b k χ i = χ (Multiplicative.ofAdd (b.toWeightBasisInt i)) := rfl

/-- Coordinate hyperplane boundary divisors `D_i = {x ∈ k^r | x_i = 0}` (`i : Fin r`) for the
rank-`r` split adjoint toric wonderful model `(Fin r → kˣ) ↷ (Fin r → k)`. -/
@[expose] def adjointToricBoundaryDivisor (k : Type*) [Field k] (r : ℕ) :
    Fin r → Set (Fin r → k) := fun i ↦ {x | x i = 0}

/-- Unfolds `SphericalVariety.adjointToricBoundaryDivisor`. -/
theorem adjointToricBoundaryDivisor_def (k : Type*) [Field k] (r : ℕ) :
    adjointToricBoundaryDivisor k r = fun i ↦ {x | x i = 0} := rfl

/-- Pointwise membership `x ∈ adjointToricBoundaryDivisor k r i ↔ x i = 0`. -/
@[simp, grind =] theorem mem_adjointToricBoundaryDivisor_iff {k : Type*} [Field k] {r : ℕ}
    {i : Fin r} {x : Fin r → k} : x ∈ adjointToricBoundaryDivisor k r i ↔ x i = 0 := Iff.rfl

/-- **Rank-`r` wonderful orbit-stratification instance** on `(Fin r → k)` under the split rank-`r`
adjoint torus `Fin r → kˣ` (via `Pi.mulAction'`) with coordinate boundary divisors `D_i`. -/
instance instIsWonderfulStratificationAdjointToric (k : Type*) [Field k] (r : ℕ) :
    MulAction.IsWonderfulStratification (Fin r → kˣ) (adjointToricBoundaryDivisor k r) where
  smul_mem_divisor t i x hx := by rw [mem_adjointToricBoundaryDivisor_iff] at hx ⊢; simp [hx]
  openStratum_nonempty I := by
    classical
    exact ⟨fun i ↦ if i ∈ I then 0 else 1, MulAction.mem_openStratum_iff.mpr fun i ↦ by simp⟩
  openStratum_transitive I x y hx hy := by
    classical
    have hx' := MulAction.mem_openStratum_iff.mp hx
    have hy' := MulAction.mem_openStratum_iff.mp hy
    refine ⟨fun i ↦ if hi : i ∈ I then 1 else
      Units.mk0 (y i * (x i)⁻¹) (mul_ne_zero (fun h ↦ hi ((hy' i).mp h))
        (inv_ne_zero fun h ↦ hi ((hx' i).mp h))), funext fun i ↦ ?_⟩
    change (if hi : i ∈ I then (1 : kˣ) else
      Units.mk0 (y i * (x i)⁻¹) (mul_ne_zero (fun h ↦ hi ((hy' i).mp h))
        (inv_ne_zero fun h ↦ hi ((hx' i).mp h)))) • x i = y i
    split_ifs with hi
    · rw [one_smul, (hx' i).mpr hi, (hy' i).mpr hi]
    · have hxi : x i ≠ 0 := fun h ↦ hi ((hx' i).mp h)
      simp [Units.smul_def, mul_assoc, inv_mul_cancel₀ hxi]

/-- **Exact `2^r` orbit-counting formula** for the rank-`r` split adjoint toric realization. -/
theorem natCard_adjointToric_orbits (k : Type*) [Field k] (r : ℕ) :
    Nat.card (MulAction.orbitRel.Quotient (Fin r → kˣ) (Fin r → k)) = 2 ^ r := by
  simpa using MulAction.natCard_wonderfulOrbits (Fin r → kˣ) (adjointToricBoundaryDivisor k r)

/-- **Open-orbit bijection `T_ad ≃ X_∅^∘`** identifying the split rank-`r` adjoint torus
`Fin r → kˣ` with the open stratum `{x : Fin r → k | ∀ i, x i ≠ 0}`. -/
@[expose] def adjointToricOpenOrbitEquiv (k : Type*) [Field k] (r : ℕ) :
    (Fin r → kˣ) ≃ MulAction.openStratum (adjointToricBoundaryDivisor k r) ∅ where
  toFun t := ⟨fun i ↦ (t i : k), MulAction.mem_openStratum_iff.mpr fun i ↦ by simp [(t i).ne_zero]⟩
  invFun x i := Units.mk0 (x.1 i) (by simpa using (MulAction.mem_openStratum_iff.mp x.2 i).not)
  left_inv t := by ext i; simp
  right_inv x := by ext i; simp

/-- Evaluates `(adjointToricOpenOrbitEquiv k r t : Fin r → k) i` as `(t i : k)`. -/
@[simp, grind =] theorem coe_adjointToricOpenOrbitEquiv_apply (k : Type*) [Field k] (r : ℕ)
    (t : Fin r → kˣ) (i : Fin r) :
    (adjointToricOpenOrbitEquiv k r t : Fin r → k) i = (t i : k) := rfl

/-- Equivariance of `adjointToricOpenOrbitEquiv k r` under the split torus `Fin r → kˣ`. -/
theorem coe_adjointToricOpenOrbitEquiv_smul (k : Type*) [Field k] (r : ℕ) (t₁ t₂ : Fin r → kˣ) :
    (adjointToricOpenOrbitEquiv k r (t₁ • t₂) : Fin r → k) =
      t₁ • (adjointToricOpenOrbitEquiv k r t₂ : Fin r → k) :=
  funext fun i ↦ by simp [Units.smul_def]

/-- **Scheme-theoretic Zariski openness and density of the open torus orbit**
`D(∏ i, X_i) ⊆ Spec k[X₀, ..., X_{r-1}]` over every field `k` (finite or infinite). -/
theorem isOpen_and_dense_adjointToricOpenOrbit_primeSpectrum (k : Type*) [Field k] (r : ℕ) :
    IsOpen ((PrimeSpectrum.basicOpen
        (∏ i : Fin r, (MvPolynomial.X i : MvPolynomial (Fin r) k)) :
        TopologicalSpace.Opens (PrimeSpectrum (MvPolynomial (Fin r) k))) :
      Set (PrimeSpectrum (MvPolynomial (Fin r) k))) ∧
    Dense ((PrimeSpectrum.basicOpen
        (∏ i : Fin r, (MvPolynomial.X i : MvPolynomial (Fin r) k)) :
        TopologicalSpace.Opens (PrimeSpectrum (MvPolynomial (Fin r) k))) :
      Set (PrimeSpectrum (MvPolynomial (Fin r) k))) :=
  ⟨PrimeSpectrum.isOpen_basicOpen,
   PrimeSpectrum.dense_basicOpen_of_mem_nonZeroDivisors <|
     mem_nonZeroDivisors_of_ne_zero <|
       Finset.prod_ne_zero_iff.mpr fun i _ ↦ MvPolynomial.X_ne_zero i⟩

/-- **Simple normal crossings (linear independence of divisor differentials)**: for any
`I : Finset (Fin r)`, the coordinate differentials `dx_i` (`i ∈ I`) are `k`-linearly independent
in `Module.Dual k (Fin r → k)`. -/
theorem linearIndependent_adjointToricDivisorDifferentials (k : Type*) [Field k] {r : ℕ}
    (I : Finset (Fin r)) :
    LinearIndependent k (fun i : I ↦ (LinearMap.proj i.1 : Module.Dual k (Fin r → k))) := by
  rw [linearIndependent_iff']; intro s g hg i hi
  have hval := congrArg (fun f : Module.Dual k (Fin r → k) ↦ f (Pi.single i.1 (1 : k))) hg
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, LinearMap.zero_apply,
    smul_eq_mul] at hval
  rw [Finset.sum_eq_single i] at hval
  · simpa using hval
  · intro j _ hji; simp [Pi.single_eq_of_ne (fun h ↦ hji (Subtype.ext h))]
  · intro hni; exact (hni hi).elim

/-- **Transversality (surjectivity of the normal restriction)** `(Fin r → k) →ₗ[k] (I → k)` along
any boundary-divisor intersection indexed by `I : Finset (Fin r)`. -/
theorem surjective_adjointToricNormalRestriction (k : Type*) [Field k] {r : ℕ}
    (I : Finset (Fin r)) :
    Function.Surjective
      (LinearMap.pi fun i : I ↦ LinearMap.proj (R := k) (φ := fun _ : Fin r ↦ k) i.1) := by
  classical
  intro v; refine ⟨fun j ↦ if hj : j ∈ I then v ⟨j, hj⟩ else 0, funext fun ⟨i, hi⟩ ↦ by simp [hi]⟩

/-- **Exact codimension `|I|` of the tangent intersection** of boundary divisors indexed by
`I : Finset (Fin r)`. -/
theorem finrank_adjointToricClosedStratum_tangent (k : Type*) [Field k] {r : ℕ}
    (I : Finset (Fin r)) :
    Module.finrank k
      (⨅ i ∈ I, LinearMap.ker (LinearMap.proj (R := k) (φ := fun _ : Fin r ↦ k) i) :
        Submodule k (Fin r → k)) = r - I.card := by
  let f : (Fin r → k) →ₗ[k] (I → k) :=
    LinearMap.pi fun i : I ↦ LinearMap.proj (R := k) (φ := fun _ : Fin r ↦ k) i.1
  have hker : LinearMap.ker f =
      ⨅ i ∈ I, LinearMap.ker (LinearMap.proj (R := k) (φ := fun _ : Fin r ↦ k) i) := by
    ext x; simp only [f, LinearMap.mem_ker, Submodule.mem_iInf, LinearMap.proj_apply]
    exact ⟨fun h i hi ↦ congrFun h ⟨i, hi⟩, fun h ↦ funext fun ⟨i, hi⟩ ↦ h i hi⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.mpr (surjective_adjointToricNormalRestriction k I), _root_.finrank_top,
    hker, Module.finrank_pi, Module.finrank_pi, Fintype.card_coe, Fintype.card_fin] at hrn
  omega

/-- **Smooth coordinate ring of every closed stratum `X_I`**:
`k[X₀, ..., X_{r-1}] / (X_i : i ∈ I) ≃ₐ[k] k[X_j : j ∉ I]`. -/
noncomputable def adjointToricClosedStratumCoordRingEquiv (k : Type*) [Field k] {r : ℕ}
    (I : Finset (Fin r)) :
    (MvPolynomial (Fin r) k ⧸
        Ideal.span ((fun i : Fin r ↦ (MvPolynomial.X i : MvPolynomial (Fin r) k)) ''
          (I : Set (Fin r)))) ≃ₐ[k]
      MvPolynomial {j : Fin r // j ∉ I} k := by
  classical
  let J : Ideal (MvPolynomial (Fin r) k) :=
    Ideal.span ((fun i : Fin r ↦ (MvPolynomial.X i : MvPolynomial (Fin r) k)) '' (I : Set (Fin r)))
  let fwd : MvPolynomial (Fin r) k →ₐ[k] MvPolynomial {j : Fin r // j ∉ I} k :=
    MvPolynomial.aeval fun i : Fin r ↦
      if hi : i ∈ I then (0 : MvPolynomial {j : Fin r // j ∉ I} k) else MvPolynomial.X ⟨i, hi⟩
  have hfwd : ∀ a ∈ J, fwd a = 0 := by
    have hle : J ≤ RingHom.ker fwd.toRingHom := by
      rw [Ideal.span_le]; rintro _ ⟨i, hi, rfl⟩; rw [Finset.mem_coe] at hi; simp [fwd, hi]
    exact fun a ha ↦ hle ha
  let toHom := Ideal.Quotient.liftₐ J fwd hfwd
  let invHom :=
    (Ideal.Quotient.mkₐ k J).comp (MvPolynomial.rename (R := k) (Subtype.val : {j // j ∉ I} → _))
  refine AlgEquiv.ofAlgHom toHom invHom ?_ ?_
  · apply MvPolynomial.algHom_ext; intro ⟨j, hj⟩
    change toHom ((Ideal.Quotient.mkₐ k J) (MvPolynomial.rename Subtype.val
      (MvPolynomial.X ⟨j, hj⟩))) = MvPolynomial.X ⟨j, hj⟩
    rw [MvPolynomial.rename_X, Ideal.Quotient.mkₐ_eq_mk]
    change fwd (MvPolynomial.X j) = MvPolynomial.X ⟨j, hj⟩; simp [fwd, hj]
  · refine AlgHom.toRingHom_injective (Ideal.Quotient.ringHom_ext ?_)
    have hcomp : ((invHom.comp toHom).comp (Ideal.Quotient.mkₐ k J)) =
        (AlgHom.id k (MvPolynomial (Fin r) k ⧸ J)).comp (Ideal.Quotient.mkₐ k J) := by
      apply MvPolynomial.algHom_ext; intro i
      change invHom (fwd (MvPolynomial.X i)) = Ideal.Quotient.mk J (MvPolynomial.X i)
      by_cases hi : i ∈ I
      · simp only [fwd, MvPolynomial.aeval_X, hi, ↓reduceDIte, map_zero]
        exact (Ideal.Quotient.eq_zero_iff_mem.mpr
          (Ideal.subset_span (Set.mem_image_of_mem _ (Finset.mem_coe.mpr hi)))).symm
      · simp [invHom, fwd, hi]
    exact congrArg AlgHom.toRingHom hcomp

private noncomputable def localAdjointFaceCone {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} (b : P.Base) [Finite ι] (J : Finset b.support) :
    PointedCone ℚ (Module.Dual ℚ (ℚ ⊗[ℤ] P.rootSpan ℤ)) :=
  PointedCone.hull ℚ (adjointNegCoweightBasis b '' (J : Set b.support))

private theorem mem_localAdjointFaceCone_iff {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} (b : P.Base) [Finite ι] (J : Finset b.support)
    (v : Module.Dual ℚ (ℚ ⊗[ℤ] P.rootSpan ℤ)) :
    v ∈ localAdjointFaceCone b J ↔
      (∀ i : b.support, 0 ≤ (adjointNegCoweightBasis b).repr v i) ∧
      (∀ i : b.support, i ∉ J → (adjointNegCoweightBasis b).repr v i = 0) := by
  classical
  let _ : Fintype b.support := Fintype.ofFinite b.support
  let C : PointedCone ℚ (Module.Dual ℚ (ℚ ⊗[ℤ] P.rootSpan ℤ)) :=
    { carrier := {w | (∀ i, 0 ≤ (adjointNegCoweightBasis b).repr w i) ∧
        (∀ i, i ∉ J → (adjointNegCoweightBasis b).repr w i = 0)}
      zero_mem' := by simp
      add_mem' := fun {x y} hx hy ↦ ⟨fun i ↦ by
          rw [map_add, Finsupp.coe_add, Pi.add_apply]; exact add_nonneg (hx.1 i) (hy.1 i),
        fun i hi ↦ by rw [map_add, Finsupp.coe_add, Pi.add_apply, hx.2 i hi, hy.2 i hi, add_zero]⟩
      smul_mem' := fun c x hx ↦ ⟨fun i ↦ by
          rw [← Nonneg.coe_smul, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
          exact mul_nonneg c.2 (hx.1 i),
        fun i hi ↦ by
          rw [← Nonneg.coe_smul, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
            hx.2 i hi, mul_zero]⟩ }
  have hC : localAdjointFaceCone b J = C := by
    apply le_antisymm
    · rw [localAdjointFaceCone, Submodule.span_le]
      rintro _ ⟨i, hiJ, rfl⟩
      refine ⟨fun j ↦ ?_, fun j hj ↦ ?_⟩
      · simp only [Module.Basis.repr_self, Finsupp.single_apply]; split_ifs <;> norm_num
      · have hij : i ≠ j := fun h ↦ hj (h ▸ hiJ)
        simp [Module.Basis.repr_self, hij]
    · intro w hw
      have hw_sum : w = ∑ i ∈ J, ((adjointNegCoweightBasis b).repr w i) •
          adjointNegCoweightBasis b i := by
        conv_lhs => rw [← (adjointNegCoweightBasis b).sum_repr w]
        symm
        refine Finset.sum_subset (Finset.subset_univ J) fun i _ hi ↦ by rw [hw.2 i hi, zero_smul]
      rw [hw_sum]
      exact Submodule.sum_mem _ fun i hi ↦
        PointedCone.smul_mem _ (hw.1 i) (PointedCone.subset_hull ⟨i, hi, rfl⟩)
  rw [hC]; rfl

private theorem isFaceOf_localAdjointFaceCone {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} (b : P.Base) [Finite ι] (J : Finset b.support) :
    (localAdjointFaceCone b J).IsFaceOf
      (lunaVustValuationCone (P.rootSpan ℤ) (adjointSimpleRootSet b)) where
  le v hv := by
    rw [mem_localAdjointFaceCone_iff] at hv
    rw [adjointValuationCone_eq_hull_neg_dualBasis, ← (adjointNegCoweightBasis b).sum_repr v]
    refine Submodule.sum_mem _ fun i _ ↦
      PointedCone.smul_mem _ (hv.1 i) (PointedCone.subset_hull ⟨i, rfl⟩)
  mem_of_smul_add_mem {x y a} hx hy ha hxy := by
    rw [adjointValuationCone_eq_hull_neg_dualBasis] at hx hy
    have hx' : x ∈ localAdjointFaceCone b Finset.univ := by
      rw [localAdjointFaceCone, Finset.coe_univ, Set.image_univ]; exact hx
    have hy' : y ∈ localAdjointFaceCone b Finset.univ := by
      rw [localAdjointFaceCone, Finset.coe_univ, Set.image_univ]; exact hy
    rw [mem_localAdjointFaceCone_iff] at hx' hy' hxy ⊢
    refine ⟨hx'.1, fun i hi ↦ ?_⟩
    have hsum := hxy.2 i hi
    simp only [map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul] at hsum
    have hmul0 : a * (adjointNegCoweightBasis b).repr x i = 0 := by
      linarith [mul_nonneg ha.le (hx'.1 i), hy'.1 i]
    exact (mul_eq_zero.mp hmul0).resolve_left ha.ne'

private theorem localAdjointFaceCone_injective {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} (b : P.Base) [Finite ι] :
    Function.Injective (localAdjointFaceCone b) := by
  classical
  intro J₁ J₂ hJ
  ext i
  have hmem : ∀ J : Finset b.support,
      adjointNegCoweightBasis b i ∈ localAdjointFaceCone b J ↔ i ∈ J := fun J ↦ by
    rw [mem_localAdjointFaceCone_iff]
    refine ⟨fun ⟨_, hzero⟩ ↦ by_contra fun hi ↦ by have h0 := hzero i hi; simp at h0,
      fun hi ↦ ⟨fun j ↦ by simp only [Module.Basis.repr_self, Finsupp.single_apply]; split_ifs <;>
        norm_num,
        fun j hj ↦ by have hij : i ≠ j := fun h ↦ hj (h ▸ hi); simp [Module.Basis.repr_self, hij]⟩⟩
  rw [← hmem J₁, ← hmem J₂, hJ]

private theorem adjointColoredFace_injective {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} (b : P.Base) [Finite ι] :
    Function.Injective (adjointColoredFace b) := by
  classical
  let _ : Fintype b.support := Fintype.ofFinite b.support
  have hsub : Finset.univ.image (localAdjointFaceCone b) ⊆
      Finset.univ.image (fun J : Finset b.support ↦ (adjointColoredFace b J).cone) := by
    intro C hC
    obtain ⟨J, -, rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨c, hc, hcone⟩ :=
      (((ColoredFan.isWonderful_def _).mp (isWonderful_adjointWonderfulColoredFan b)).2.2.2.2.2
        (localAdjointFaceCone b J)).mp (isFaceOf_localAdjointFaceCone b J)
    rw [cones_adjointWonderfulColoredFan] at hc
    obtain ⟨J', rfl⟩ := hc
    exact Finset.mem_image.mpr ⟨J', Finset.mem_univ J', hcone⟩
  have hcard_le : (Finset.univ : Finset (Finset b.support)).card ≤
      (Finset.univ.image (fun J : Finset b.support ↦ (adjointColoredFace b J).cone)).card := by
    rw [← Finset.card_image_of_injective _ (localAdjointFaceCone_injective b)]
    exact Finset.card_le_card hsub
  have hinj_on : Set.InjOn (fun J : Finset b.support ↦ (adjointColoredFace b J).cone)
      (Finset.univ : Finset (Finset b.support)) :=
    Finset.card_image_iff.mp (le_antisymm (Finset.card_image_le) hcard_le)
  intro J₁ J₂ hJ
  exact hinj_on (Finset.mem_univ J₁) (Finset.mem_univ J₂) (congrArg ColoredCone.cone hJ)

/-- **Cone-orbit bijection** between the `2^r` cones of the adjoint wonderful colored fan
`adjointWonderfulColoredFan b` and the `2^r` orbits of the rank-`r` split adjoint toric
realization, sending `adjointColoredFace b J` to the wonderful orbit indexed by `e ⁻¹' J`. -/
noncomputable def adjointWonderfulConeOrbitEquiv {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} (b : P.Base) [Finite ι] (k : Type*) [Field k] {r : ℕ}
    (e : Fin r ≃ b.support) :
    (adjointWonderfulColoredFan b).cones ≃
      MulAction.orbitRel.Quotient (Fin r → kˣ) (Fin r → k) := by
  classical
  let _ : Fintype b.support := Fintype.ofFinite b.support
  exact ((Equiv.subtypeEquivRight fun _ ↦ by rw [cones_adjointWonderfulColoredFan]).trans
    ((Equiv.ofInjective (adjointColoredFace b) (adjointColoredFace_injective b)).symm.trans
      { toFun := fun J ↦ e ⁻¹' (J : Set b.support)
        invFun := fun S ↦ Set.toFinset (e.symm ⁻¹' S)
        left_inv := fun J ↦ by ext i; simp
        right_inv := fun S ↦ by ext j; simp })).trans
    (MulAction.wonderfulOrbitEquiv (Fin r → kˣ) (adjointToricBoundaryDivisor k r))

/-- Evaluates `adjointWonderfulConeOrbitEquiv b k e` on each face cone `adjointColoredFace b J`. -/
@[simp, grind =] theorem adjointWonderfulConeOrbitEquiv_apply {ι M N : Type*}
    [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N} (b : P.Base) [Finite ι]
    (k : Type*) [Field k] {r : ℕ} (e : Fin r ≃ b.support) (J : Finset b.support) :
    adjointWonderfulConeOrbitEquiv b k e
        ⟨adjointColoredFace b J, (cones_adjointWonderfulColoredFan b).symm ▸ ⟨J, rfl⟩⟩ =
      MulAction.wonderfulOrbitEquiv (Fin r → kˣ) (adjointToricBoundaryDivisor k r)
        (e ⁻¹' (J : Set b.support)) := by
  rw [adjointWonderfulConeOrbitEquiv, Equiv.trans_apply, Equiv.trans_apply,
    Equiv.subtypeEquivRight_apply, Equiv.trans_apply, Equiv.ofInjective_symm_apply]
  rfl

end AdjointToricRealization

end SphericalVariety
