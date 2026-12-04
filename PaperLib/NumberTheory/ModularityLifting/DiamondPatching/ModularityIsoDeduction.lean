module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Nakayama
public import Mathlib.RingTheory.Nilpotent.Defs
public import Mathlib.RingTheory.Nilpotent.Lemmas

/-!
# Deduction of $R = \mathbb{T}$, Multiplicity One, and $R[1/p] \xrightarrow{\sim} \mathbb{T}[1/p]$

This module formalizes the commutative-algebraic deduction of modularity lifting isomorphisms and
Hecke freeness from patched deformation modules, spanning both the smooth Taylor--Wiles--Diamond
regime and the framed Kisin--Thorne regime:

1. **Smooth Taylor--Wiles--Diamond integral $R_\emptyset \xrightarrow{\sim} \mathbb{T}$ and
   Multiplicity One**: Given a surjective algebra structure `S_inf →+* R_inf` acting compatibly on
   a nontrivial module `M_inf` that is free over `S_inf`, `ι_injective_of_free_patched` proves
   injectivity of `algebraMap S_inf R_inf`, `patchedRingEquiv` constructs `S_inf ≃+* R_inf`, and
   `free_patched_of_surjective` deduces `Module.Free R_inf M_inf`. Specializing modulo a proper
   augmentation ideal `J : Ideal R_inf` yields an explicit basis `coinvariantsBasis` of
   `M_inf ⧸ (J • ⊤)` over `R_inf ⧸ J`, establishing freeness, nontriviality, faithfulness
   (`annihilator_coinvariants_eq_bot_of_patched`), the integral deformation-to-Hecke ring
   isomorphism `integralDeformationHeckeEquiv`, and Diamond's Multiplicity One theorem
   `free_hecke_coinvariants_of_patched`.
2. **Nakayama nonvanishing, the Cayley--Hamilton adjugate trick, and framed nilradical bounds**:
   Dropping surjectivity of `S_inf →+* R_inf` and freeness of `M_inf` over `R_inf`, assuming only
   that `M_inf` is finitely generated and faithful (`Module.annihilator R_inf M_inf = ⊥`),
   `nontrivial_coinvariants_of_le_jacobson` establishes nonvanishing modulo ideals in the Jacobson
   radical via Nakayama's lemma, and `pow_mem_ideal_of_smul_top_le_of_annihilator_eq_bot` uses the
   classical adjugate identity `Matrix.adjugate_mul` to prove that every scalar multiplying `M_inf`
   into `J • ⊤` has a positive power in `J`. Consequently, `annihilator_coinvariants_le_nilradical`
   and `ker_deformationHecke_le_nilradical` bound the kernel of any deformation-to-Hecke surjection
   by the nilradical, yielding the canonical reduced isomorphism `reducedDeformationHeckeEquiv`.
3. **Inverting $p$ and the generic-fiber isomorphism $R_\emptyset[1/p] \simeq \mathbb{T}[1/p]$**:
   For any surjective homomorphism `φ : R_base →+* HeckeT` with nilpotent kernel and any residual
   characteristic element `p : R_base`, `awayMap_surjective` and `ker_awayMap_le_nilradical` show
   that the induced localized map `awayMap φ p` is surjective with nilpotent kernel. Whenever
   `Localization.Away p` is reduced, `genericFiberLocalizationEquiv` and its end-to-end patched
   specialization `patchedGenericFiberLocalizationEquiv` establish the generic-fiber isomorphism
   `Localization.Away p ≃+* Localization.Away (φ p)`.
4. **Concrete unconditional realizations and sharpness counterexample**:
   - Smooth polynomial patching over `ℤ[X]` modulo `(X)`, realizing integral `R = 𝕋` and Hecke
     freeness (`smoothPolyDiamondEquiv`, `smoothPolyDiamond_bijective_and_free`).
   - The `3`-torsion nilpotent quotient `ℤ[X] ⧸ (3X, X²) →+* ℤ`, which fails to be injective
     integrally (`not_injective_torsionNilpotentHeckeHom`) yet becomes an isomorphism after
     inverting `3` (`torsionNilpotentGenericFiberEquiv`).
   - The branched quadratic cover `ℚ[Y] →+* ℚ[X]` (`Y ↦ X²`) at `J = (X²)`, where `M_inf = ℚ[X]`
     is free of rank `2` over `ℚ[Y]` and faithful of rank `1` over the domain `ℚ[X]`, yet
     `ℚ[X] ⧸ (X²)` fails to be reduced even after inverting any prime `p ∈ ℕ`, proving sharpness
     of the generic-fiber reducedness hypothesis (`branchedDoubleCover_counterexample`).

## Main declarations

- `NumberTheory.ModularityLifting.ModularityIsoDeduction.ι_injective_of_free_patched`
- `NumberTheory.ModularityLifting.ModularityIsoDeduction.patchedRingEquiv`
- `NumberTheory.ModularityLifting.ModularityIsoDeduction.free_patched_of_surjective`
- `NumberTheory.ModularityLifting.ModularityIsoDeduction.coinvariantsBasis`
- `NumberTheory.ModularityLifting.ModularityIsoDeduction.integralDeformationHeckeEquiv`
- `NumberTheory.ModularityLifting.ModularityIsoDeduction.free_hecke_coinvariants_of_patched`
- `NumberTheory.ModularityLifting.ModularityIsoDeduction.nontrivial_coinvariants_of_le_jacobson`
- `NumberTheory.ModularityLifting.ModularityIsoDeduction.isNilpotent_quotient_mk_of_smul_mem`
- `NumberTheory.ModularityLifting.ModularityIsoDeduction.annihilator_coinvariants_le_nilradical`
- `NumberTheory.ModularityLifting.ModularityIsoDeduction.ker_deformationHecke_le_nilradical`
- `NumberTheory.ModularityLifting.ModularityIsoDeduction.reducedDeformationHeckeEquiv`
- `NumberTheory.ModularityLifting.ModularityIsoDeduction.awayMap`
- `NumberTheory.ModularityLifting.ModularityIsoDeduction.awayMap_surjective`
- `NumberTheory.ModularityLifting.ModularityIsoDeduction.ker_awayMap_le_nilradical`
- `NumberTheory.ModularityLifting.ModularityIsoDeduction.genericFiberLocalizationEquiv`
- `NumberTheory.ModularityLifting.ModularityIsoDeduction.patchedGenericFiberLocalizationEquiv`
- `NumberTheory.ModularityLifting.ModularityIsoDeduction.torsionNilpotentGenericFiberEquiv`
- `NumberTheory.ModularityLifting.ModularityIsoDeduction.branchedDoubleCover_counterexample`

`\label{sec:modularity-iso-deduction}`, developing the algebraic deduction in F. Diamond,
Invent. Math. 128 (1997), 379--391, A. Wiles, Ann. of Math. (2) 141 (1995), 443--551,
R. Taylor and A. Wiles, Ann. of Math. (2) 141 (1995), 553--572, and J. Thorne,
J. Inst. Math. Jussieu 11 (2012), 855--920:
- `\label{thm:modularity-iso-patched-ring}`:
  `ι_injective_of_free_patched`, `bijective_algebraMap_of_free_patched`, `patchedRingEquiv`,
  `patchedRingEquiv_apply`, `patchedRingEquiv_symm_apply_algebraMap`,
  `free_patched_of_surjective`, `annihilator_patched_eq_bot`.
- `\label{lem:modularity-iso-coinvariants-basis}`:
  `Coinvariants`, `coinvariantsLinearEquivFinsupp`, `coinvariantsLinearEquivFinsupp_mk_apply`,
  `coinvariantsBasis`, `coinvariantsBasis_apply`,
  `free_coinvariants_of_free`, `nontrivial_coinvariants_of_free`,
  `nontrivial_coinvariants_of_free_of_ne_top`, `annihilator_coinvariants_eq_bot_of_free`,
  `free_coinvariants_of_patched`, `nontrivial_coinvariants_of_patched`,
  `annihilator_coinvariants_eq_bot_of_patched`.
- `\label{thm:modularity-iso-multiplicity-one}`:
  `annihilator_eq_bot_of_free_nontrivial`, `bijective_of_free_nontrivial_of_ker_le_annihilator`,
  `bijective_deformationHecke_of_patched`, `integralDeformationHeckeEquiv`,
  `integralDeformationHeckeEquiv_apply`, `integralDeformationHeckeEquiv_symm_apply_map`,
  `ker_algebraMap_le_annihilator`, `free_hecke_of_free_base`,
  `free_hecke_coinvariants_of_patched`.
- `\label{lem:modularity-iso-nakayama}`:
  `smul_top_ne_top_of_le_jacobson`, `nontrivial_coinvariants_of_le_jacobson`.
- `\label{thm:modularity-iso-cayley-hamilton}`:
  `pow_mem_ideal_of_smul_top_le_of_annihilator_eq_bot`, `isNilpotent_quotient_mk_of_smul_mem`.
- `\label{cor:modularity-iso-nilradical-bound}`:
  `annihilator_coinvariants_le_nilradical`, `ker_deformationHecke_le_nilradical`,
  `comap_nilradical_eq_of_ker_le_nilradical`, `quotientNilradicalEquivOfSurjective`,
  `quotientNilradicalEquivOfSurjective_mk`, `reducedDeformationHeckeEquiv`,
  `reducedDeformationHeckeEquiv_mk`, `bijective_deformationHecke_of_isReduced`,
  `reducedBaseDeformationHeckeEquiv`, `reducedBaseDeformationHeckeEquiv_apply`.
- `\label{thm:modularity-iso-generic-fiber}`:
  `awayMap`, `awayMap_algebraMap`, `awayMap_surjective`, `isNilpotent_of_mem_ker_awayMap`,
  `ker_awayMap_le_nilradical`, `awayMap_injective_of_isReduced`,
  `awayMap_bijective_of_isReduced`, `genericFiberLocalizationEquiv`,
  `genericFiberLocalizationEquiv_apply`, `genericFiberLocalizationEquiv_algebraMap`,
  `isReduced_hecke_genericFiber`, `patchedGenericFiber_bijective`,
  `patchedGenericFiberLocalizationEquiv`, `patchedGenericFiberLocalizationEquiv_algebraMap`.
- `\label{ex:modularity-iso-smooth-poly}`:
  `smoothPolyAugIdeal`, `smoothPolyAugIdeal_ne_top`, `smoothPolyHeckeHom`,
  `smoothPolyHeckeHom_mk`, `surjective_smoothPolyHeckeHom`,
  `ker_smoothPolyHeckeHom_le_annihilator`, `smoothPolyDiamondEquiv`,
  `smoothPolyDiamond_bijective_and_free`.
- `\label{ex:modularity-iso-torsion-nilpotent}`:
  `torsionNilpotentIdeal`, `TorsionNilpotentQuotient`, `torsionNilpotentGen`,
  `torsionNilpotentGen_ne_zero`, `torsionNilpotentGen_sq`,
  `not_isReduced_torsionNilpotentQuotient`, `torsionNilpotentHeckeHom`,
  `torsionNilpotentHeckeHom_mk`, `surjective_torsionNilpotentHeckeHom`,
  `not_injective_torsionNilpotentHeckeHom`, `ker_torsionNilpotentHeckeHom_le_nilradical`,
  `isReduced_away_three_torsionNilpotentQuotient`, `torsionNilpotentGenericFiberEquiv`,
  `torsionNilpotent_not_injective_yet_away_bijective`.
- `\label{prop:modularity-iso-branched-counterexample}`:
  `branchedCoverRingHom`, `instAlgebraMvPolyBranched`, `not_surjective_branchedCoverRingHom`,
  `free_branchedDoubleCover`, `exists_basis_fin_two_branchedDoubleCover`, `branchedAugIdeal`,
  `BranchedSpecialFiber`, `branchedSpecialGen`, `branchedSpecialGen_ne_zero`,
  `branchedSpecialGen_sq`, `not_isReduced_branchedSpecialFiber`, `branchedHeckeHom`,
  `branchedHeckeHom_mk`, `branchedDoubleCover_counterexample`.
-/

@[expose] public section

namespace NumberTheory.ModularityLifting.ModularityIsoDeduction

/-! ### 1. Smooth Taylor--Wiles--Diamond Integral $R = \mathbb{T}$ and Multiplicity One -/

section SmoothPatched

variable {S_inf R_inf M_inf : Type*}
variable [CommRing S_inf] [CommRing R_inf] [Algebra S_inf R_inf]
variable [AddCommGroup M_inf] [Module S_inf M_inf] [Module R_inf M_inf]
variable [IsScalarTower S_inf R_inf M_inf]

/-- If a nontrivial `R_inf`-module `M_inf` is free as an `S_inf`-module under a compatible scalar
tower, then the structure morphism `algebraMap S_inf R_inf` is injective. -/
theorem ι_injective_of_free_patched [Module.Free S_inf M_inf] [Nontrivial M_inf] :
    Function.Injective (algebraMap S_inf R_inf) := by
  rw [injective_iff_map_eq_zero]
  intro s hs
  apply eq_of_smul_eq_smul (α := M_inf)
  intro m
  rw [zero_smul, ← algebraMap_smul R_inf s m, hs, zero_smul]

/-- Under freeness and nontriviality of `M_inf` over `S_inf`, any surjective structure homomorphism
`algebraMap S_inf R_inf` is bijective. -/
theorem bijective_algebraMap_of_free_patched [Module.Free S_inf M_inf] [Nontrivial M_inf]
    (h_surj : Function.Surjective (algebraMap S_inf R_inf)) :
    Function.Bijective (algebraMap S_inf R_inf) :=
  ⟨ι_injective_of_free_patched (M_inf := M_inf), h_surj⟩

/-- The patched ring isomorphism `S_inf ≃+* R_inf` deduced from surjectivity of
`algebraMap S_inf R_inf` and freeness of a nontrivial patched module `M_inf` over `S_inf`. -/
noncomputable def patchedRingEquiv [Module.Free S_inf M_inf] [Nontrivial M_inf]
    (h_surj : Function.Surjective (algebraMap S_inf R_inf)) :
    S_inf ≃+* R_inf :=
  RingEquiv.ofBijective (algebraMap S_inf R_inf)
    (bijective_algebraMap_of_free_patched (M_inf := M_inf) h_surj)

@[simp]
theorem patchedRingEquiv_apply [Module.Free S_inf M_inf] [Nontrivial M_inf]
    (h_surj : Function.Surjective (algebraMap S_inf R_inf)) (s : S_inf) :
    patchedRingEquiv (M_inf := M_inf) h_surj s = algebraMap S_inf R_inf s :=
  rfl

@[simp]
theorem patchedRingEquiv_symm_apply_algebraMap [Module.Free S_inf M_inf] [Nontrivial M_inf]
    (h_surj : Function.Surjective (algebraMap S_inf R_inf)) (s : S_inf) :
    (patchedRingEquiv (M_inf := M_inf) h_surj).symm (algebraMap S_inf R_inf s) = s := by
  apply (patchedRingEquiv (M_inf := M_inf) h_surj).injective
  simp

/-- If `algebraMap S_inf R_inf` is surjective and the nontrivial patched module `M_inf` is free over
`S_inf`, then `M_inf` is free over `R_inf`. -/
theorem free_patched_of_surjective [Module.Free S_inf M_inf] [Nontrivial M_inf]
    (h_surj : Function.Surjective (algebraMap S_inf R_inf)) :
    Module.Free R_inf M_inf := by
  let eRing : S_inf ≃+* R_inf := patchedRingEquiv (M_inf := M_inf) h_surj
  have _ : RingHomInvPair (eRing : S_inf →+* R_inf) (eRing.symm : R_inf →+* S_inf) :=
    RingHomInvPair.of_ringEquiv eRing
  have _ : RingHomInvPair (eRing.symm : R_inf →+* S_inf) (eRing : S_inf →+* R_inf) :=
    RingHomInvPair.of_ringEquiv_symm eRing
  let eMod : M_inf ≃ₛₗ[(eRing : S_inf →+* R_inf)] M_inf :=
    { toFun := id
      invFun := id
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun s m ↦ (algebraMap_smul R_inf s m).symm }
  exact Module.Free.of_equiv eMod

/-- Under the smooth patching hypotheses, `M_inf` is a faithful `R_inf`-module. -/
theorem annihilator_patched_eq_bot [Module.Free S_inf M_inf] [Nontrivial M_inf]
    (h_surj : Function.Surjective (algebraMap S_inf R_inf)) :
    Module.annihilator R_inf M_inf = ⊥ := by
  have _ : Module.Free R_inf M_inf := free_patched_of_surjective (M_inf := M_inf) h_surj
  rw [Submodule.eq_bot_iff]
  intro r hr
  rw [Module.mem_annihilator] at hr
  apply eq_of_smul_eq_smul (α := M_inf)
  intro m
  rw [hr m, zero_smul]

end SmoothPatched

/-- Specialized coinvariant module `M_inf ⧸ (J • ⊤)` modulo an ideal `J : Ideal R_inf`. -/
abbrev Coinvariants {R_inf : Type*} [CommRing R_inf] (J : Ideal R_inf) (M_inf : Type*)
    [AddCommGroup M_inf] [Module R_inf M_inf] : Type _ :=
  M_inf ⧸ (J • (⊤ : Submodule R_inf M_inf))

section CoinvariantsBasis

variable {ι R_inf M_inf : Type*} [CommRing R_inf] [AddCommGroup M_inf] [Module R_inf M_inf]

/-- An `R_inf`-basis of `M_inf` induces a canonical `(R_inf ⧸ J)`-linear equivalence between the
coinvariant quotient `M_inf ⧸ (J • ⊤)` and finitely supported functions `ι →₀ (R_inf ⧸ J)`. -/
noncomputable def coinvariantsLinearEquivFinsupp (b : Module.Basis ι R_inf M_inf)
    (J : Ideal R_inf) :
    (M_inf ⧸ (J • (⊤ : Submodule R_inf M_inf))) ≃ₗ[R_inf ⧸ J] (ι →₀ (R_inf ⧸ J)) := by
  let toQuot : M_inf →ₗ[R_inf] (ι →₀ (R_inf ⧸ J)) :=
    (Finsupp.mapRange.linearMap (Ideal.Quotient.mkₐ R_inf J).toLinearMap).comp b.repr.toLinearMap
  have hle : J • (⊤ : Submodule R_inf M_inf) ≤ LinearMap.ker toQuot := by
    rw [Submodule.smul_le]
    intro r hr m _
    rw [LinearMap.mem_ker, map_smul]
    ext i
    simp only [toQuot, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      Finsupp.smul_apply, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply,
      AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk, Finsupp.coe_zero, Pi.zero_apply]
    change Ideal.Quotient.mk J r * Ideal.Quotient.mk J (b.repr m i) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr, zero_mul]
  have hker_le : LinearMap.ker toQuot ≤ J • (⊤ : Submodule R_inf M_inf) := by
    intro m hm
    rw [LinearMap.mem_ker] at hm
    have hcoeff : ∀ i : ι, b.repr m i ∈ J := by
      intro i
      have hi : toQuot m i = 0 := by
        rw [hm]
        rfl
      simp only [toQuot, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
        Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply, AlgHom.toLinearMap_apply,
        Ideal.Quotient.mkₐ_eq_mk] at hi
      exact Ideal.Quotient.eq_zero_iff_mem.mp hi
    rw [← b.linearCombination_repr m, Finsupp.linearCombination_apply, Finsupp.sum]
    refine Submodule.sum_mem (J • (⊤ : Submodule R_inf M_inf)) ?_
    intro i _
    exact Submodule.smul_mem_smul (hcoeff i) Submodule.mem_top
  let fQ : (M_inf ⧸ (J • (⊤ : Submodule R_inf M_inf))) →ₗ[R_inf] (ι →₀ (R_inf ⧸ J)) :=
    Submodule.liftQ (J • (⊤ : Submodule R_inf M_inf)) toQuot hle
  have hfQ_inj : Function.Injective fQ := by
    rw [← LinearMap.ker_eq_bot]
    exact Submodule.ker_liftQ_eq_bot _ _ _ hker_le
  have hfQ_surj : Function.Surjective fQ := by
    intro y
    obtain ⟨x, rfl⟩ :=
      Finsupp.mapRange_surjective (Ideal.Quotient.mk J) (map_zero _) Ideal.Quotient.mk_surjective y
    refine ⟨Submodule.Quotient.mk (b.repr.symm x), ?_⟩
    simp [fQ, toQuot]
  let fQ_bar : (M_inf ⧸ (J • (⊤ : Submodule R_inf M_inf))) →ₗ[R_inf ⧸ J] (ι →₀ (R_inf ⧸ J)) :=
    { toFun := fQ
      map_add' := fQ.map_add
      map_smul' := fun c x ↦ by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
        obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        exact fQ.map_smul r (Submodule.Quotient.mk m) }
  exact LinearEquiv.ofBijective fQ_bar ⟨hfQ_inj, hfQ_surj⟩

@[simp]
theorem coinvariantsLinearEquivFinsupp_mk_apply (b : Module.Basis ι R_inf M_inf) (J : Ideal R_inf)
    (m : M_inf) (j : ι) :
    coinvariantsLinearEquivFinsupp b J
        (Submodule.Quotient.mk (p := J • (⊤ : Submodule R_inf M_inf)) m) j =
      Ideal.Quotient.mk J (b.repr m j) :=
  rfl

/-- Specialization of an `R_inf`-basis `b` of `M_inf` modulo an ideal `J`, yielding a basis of
`M_inf ⧸ (J • ⊤)` over `R_inf ⧸ J`. -/
noncomputable def coinvariantsBasis (b : Module.Basis ι R_inf M_inf) (J : Ideal R_inf) :
    Module.Basis ι (R_inf ⧸ J) (M_inf ⧸ (J • (⊤ : Submodule R_inf M_inf))) :=
  Module.Basis.ofRepr (coinvariantsLinearEquivFinsupp b J)

@[simp]
theorem coinvariantsBasis_apply (b : Module.Basis ι R_inf M_inf) (J : Ideal R_inf) (i : ι) :
    coinvariantsBasis b J i =
      Submodule.Quotient.mk (p := J • (⊤ : Submodule R_inf M_inf)) (b i) := by
  apply (coinvariantsBasis b J).repr.injective
  rw [Module.Basis.repr_self]
  ext j
  classical
  change (Finsupp.single i (1 : R_inf ⧸ J)) j =
    coinvariantsLinearEquivFinsupp b J
      (Submodule.Quotient.mk (p := J • (⊤ : Submodule R_inf M_inf)) (b i)) j
  rw [coinvariantsLinearEquivFinsupp_mk_apply]
  simp [Finsupp.single_apply]

/-- If `M_inf` is a free `R_inf`-module, then `M_inf ⧸ (J • ⊤)` is a free `(R_inf ⧸ J)`-module for
every ideal `J` of `R_inf`. -/
theorem free_coinvariants_of_free [Module.Free R_inf M_inf] (J : Ideal R_inf) :
    Module.Free (R_inf ⧸ J) (M_inf ⧸ (J • (⊤ : Submodule R_inf M_inf))) :=
  Module.Free.of_basis (coinvariantsBasis (Module.Free.chooseBasis R_inf M_inf) J)

/-- If `M_inf` is a nontrivial free `R_inf`-module and `R_inf ⧸ J` is nontrivial, then the
coinvariant module `M_inf ⧸ (J • ⊤)` is nontrivial. -/
theorem nontrivial_coinvariants_of_free [Module.Free R_inf M_inf] [Nontrivial M_inf]
    (J : Ideal R_inf) [Nontrivial (R_inf ⧸ J)] :
    Nontrivial (M_inf ⧸ (J • (⊤ : Submodule R_inf M_inf))) := by
  let b := coinvariantsBasis (Module.Free.chooseBasis R_inf M_inf) J
  have hne : Nonempty (Module.Free.ChooseBasisIndex R_inf M_inf) := inferInstance
  obtain ⟨i⟩ := hne
  refine ⟨⟨b i, 0, ?_⟩⟩
  intro h0
  have hrepr := congr_arg (fun x ↦ b.repr x i) h0
  simp [Module.Basis.repr_self] at hrepr

/-- Variant of `nontrivial_coinvariants_of_free` stated in terms of `J ≠ ⊤`. -/
theorem nontrivial_coinvariants_of_free_of_ne_top [Module.Free R_inf M_inf] [Nontrivial M_inf]
    {J : Ideal R_inf} (hJ : J ≠ ⊤) :
    Nontrivial (M_inf ⧸ (J • (⊤ : Submodule R_inf M_inf))) := by
  have _ : Nontrivial (R_inf ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hJ
  exact nontrivial_coinvariants_of_free J

/-- If `H_base` is a nontrivial free `R_base`-module, then `R_base` acts faithfully on `H_base`. -/
theorem annihilator_eq_bot_of_free_nontrivial {R_base H_base : Type*} [CommRing R_base]
    [AddCommGroup H_base] [Module R_base H_base] [Module.Free R_base H_base]
    [Nontrivial H_base] :
    Module.annihilator R_base H_base = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro r hr
  rw [Module.mem_annihilator] at hr
  apply eq_of_smul_eq_smul (α := H_base)
  intro h
  rw [hr h, zero_smul]

/-- Under freeness and nontriviality of `M_inf` over `R_inf` and nontriviality of `R_inf ⧸ J`, the
coinvariant module `M_inf ⧸ (J • ⊤)` has trivial `(R_inf ⧸ J)`-annihilator. -/
theorem annihilator_coinvariants_eq_bot_of_free [Module.Free R_inf M_inf] [Nontrivial M_inf]
    (J : Ideal R_inf) [Nontrivial (R_inf ⧸ J)] :
    Module.annihilator (R_inf ⧸ J) (M_inf ⧸ (J • (⊤ : Submodule R_inf M_inf))) = ⊥ := by
  have _ : Module.Free (R_inf ⧸ J) (M_inf ⧸ (J • (⊤ : Submodule R_inf M_inf))) :=
    free_coinvariants_of_free J
  have _ : Nontrivial (M_inf ⧸ (J • (⊤ : Submodule R_inf M_inf))) :=
    nontrivial_coinvariants_of_free J
  exact annihilator_eq_bot_of_free_nontrivial

end CoinvariantsBasis

section IntegralModularityAndMultiplicityOne

variable {S_inf R_inf M_inf R_base H_base HeckeT : Type*}

/-- Any surjective ring homomorphism `φ : R_base →+* HeckeT` whose kernel annihilates a nontrivial
free `R_base`-module `H_base` is bijective. -/
theorem bijective_of_free_nontrivial_of_ker_le_annihilator [CommRing R_base] [CommRing HeckeT]
    [AddCommGroup H_base] [Module R_base H_base] [Module.Free R_base H_base] [Nontrivial H_base]
    (φ : R_base →+* HeckeT) (hφ : Function.Surjective φ)
    (h_ker : RingHom.ker φ ≤ Module.annihilator R_base H_base) :
    Function.Bijective φ := by
  refine ⟨?_, hφ⟩
  rw [RingHom.injective_iff_ker_eq_bot, ← le_bot_iff]
  exact h_ker.trans (annihilator_eq_bot_of_free_nontrivial (R_base := R_base) (H_base := H_base)).le

/-- Whenever `R_base` acts on `H_base` through `algebraMap R_base HeckeT` in a scalar tower, the
kernel of `algebraMap R_base HeckeT` is contained in `Module.annihilator R_base H_base`. -/
theorem ker_algebraMap_le_annihilator [CommRing R_base] [CommRing HeckeT] [Algebra R_base HeckeT]
    [AddCommGroup H_base] [Module R_base H_base] [Module HeckeT H_base]
    [IsScalarTower R_base HeckeT H_base] :
    RingHom.ker (algebraMap R_base HeckeT) ≤ Module.annihilator R_base H_base := by
  intro r hr
  rw [RingHom.mem_ker] at hr
  rw [Module.mem_annihilator]
  intro h
  rw [← algebraMap_smul HeckeT r h, hr, zero_smul]

/-- If `H_base` is a nontrivial free `R_base`-module on which `R_base` acts through a surjective
structure map `algebraMap R_base HeckeT`, then `H_base` is free as a `HeckeT`-module. -/
theorem free_hecke_of_free_base [CommRing R_base] [CommRing HeckeT] [Algebra R_base HeckeT]
    [AddCommGroup H_base] [Module R_base H_base] [Module HeckeT H_base]
    [IsScalarTower R_base HeckeT H_base] [Module.Free R_base H_base] [Nontrivial H_base]
    (hφ : Function.Surjective (algebraMap R_base HeckeT)) :
    Module.Free HeckeT H_base := by
  have h_bij : Function.Bijective (algebraMap R_base HeckeT) :=
    bijective_of_free_nontrivial_of_ker_le_annihilator (H_base := H_base)
      (algebraMap R_base HeckeT) hφ ker_algebraMap_le_annihilator
  let eRing : R_base ≃+* HeckeT := RingEquiv.ofBijective (algebraMap R_base HeckeT) h_bij
  have _ : RingHomInvPair (eRing : R_base →+* HeckeT) (eRing.symm : HeckeT →+* R_base) :=
    RingHomInvPair.of_ringEquiv eRing
  have _ : RingHomInvPair (eRing.symm : HeckeT →+* R_base) (eRing : R_base →+* HeckeT) :=
    RingHomInvPair.of_ringEquiv_symm eRing
  let eMod : H_base ≃ₛₗ[(eRing : R_base →+* HeckeT)] H_base :=
    { toFun := id
      invFun := id
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r h ↦ (algebraMap_smul HeckeT r h).symm }
  exact Module.Free.of_equiv eMod

variable [CommRing S_inf] [CommRing R_inf] [Algebra S_inf R_inf]
variable [AddCommGroup M_inf] [Module S_inf M_inf] [Module R_inf M_inf]
variable [IsScalarTower S_inf R_inf M_inf]

/-- End-to-end specialization of freeness from a smooth patched module `M_inf` over `S_inf` to the
augmentation quotient `M_inf ⧸ (J • ⊤)` over `R_inf ⧸ J`. -/
theorem free_coinvariants_of_patched [Module.Free S_inf M_inf] [Nontrivial M_inf]
    (h_surj : Function.Surjective (algebraMap S_inf R_inf)) (J : Ideal R_inf) :
    Module.Free (R_inf ⧸ J) (M_inf ⧸ (J • (⊤ : Submodule R_inf M_inf))) := by
  have _ : Module.Free R_inf M_inf := free_patched_of_surjective (M_inf := M_inf) h_surj
  exact free_coinvariants_of_free J

/-- End-to-end nontriviality of the coinvariant module `M_inf ⧸ (J • ⊤)` in the smooth patched
setting when `R_inf ⧸ J` is nontrivial. -/
theorem nontrivial_coinvariants_of_patched [Module.Free S_inf M_inf] [Nontrivial M_inf]
    (h_surj : Function.Surjective (algebraMap S_inf R_inf)) (J : Ideal R_inf)
    [Nontrivial (R_inf ⧸ J)] :
    Nontrivial (M_inf ⧸ (J • (⊤ : Submodule R_inf M_inf))) := by
  have _ : Module.Free R_inf M_inf := free_patched_of_surjective (M_inf := M_inf) h_surj
  exact nontrivial_coinvariants_of_free J

/-- End-to-end faithfulness (`annihilator = ⊥`) of the coinvariant module `M_inf ⧸ (J • ⊤)` over
`R_inf ⧸ J` in the smooth patched setting. -/
theorem annihilator_coinvariants_eq_bot_of_patched [Module.Free S_inf M_inf] [Nontrivial M_inf]
    (h_surj : Function.Surjective (algebraMap S_inf R_inf)) (J : Ideal R_inf)
    [Nontrivial (R_inf ⧸ J)] :
    Module.annihilator (R_inf ⧸ J) (M_inf ⧸ (J • (⊤ : Submodule R_inf M_inf))) = ⊥ := by
  have _ : Module.Free R_inf M_inf := free_patched_of_surjective (M_inf := M_inf) h_surj
  exact annihilator_coinvariants_eq_bot_of_free J

/-- Bijectivity of the integral deformation-to-Hecke homomorphism `φ : (R_inf ⧸ J) →+* HeckeT`
deduced from smooth Taylor--Wiles--Diamond patching. -/
theorem bijective_deformationHecke_of_patched [CommRing HeckeT] [Module.Free S_inf M_inf]
    [Nontrivial M_inf] (h_surj : Function.Surjective (algebraMap S_inf R_inf)) (J : Ideal R_inf)
    [Nontrivial (R_inf ⧸ J)] (φ : (R_inf ⧸ J) →+* HeckeT) (hφ : Function.Surjective φ)
    (h_ker : RingHom.ker φ ≤
      Module.annihilator (R_inf ⧸ J) (M_inf ⧸ (J • (⊤ : Submodule R_inf M_inf)))) :
    Function.Bijective φ := by
  have _ : Module.Free (R_inf ⧸ J) (M_inf ⧸ (J • (⊤ : Submodule R_inf M_inf))) :=
    free_coinvariants_of_patched (M_inf := M_inf) h_surj J
  have _ : Nontrivial (M_inf ⧸ (J • (⊤ : Submodule R_inf M_inf))) :=
    nontrivial_coinvariants_of_patched (M_inf := M_inf) h_surj J
  exact bijective_of_free_nontrivial_of_ker_le_annihilator φ hφ h_ker

/-- The integral $R = \mathbb{T}$ ring isomorphism `(R_inf ⧸ J) ≃+* HeckeT` deduced from smooth
patching of `M_inf` over `S_inf`. -/
noncomputable def integralDeformationHeckeEquiv [CommRing HeckeT] [Module.Free S_inf M_inf]
    [Nontrivial M_inf] (h_surj : Function.Surjective (algebraMap S_inf R_inf)) (J : Ideal R_inf)
    [Nontrivial (R_inf ⧸ J)] (φ : (R_inf ⧸ J) →+* HeckeT) (hφ : Function.Surjective φ)
    (h_ker : RingHom.ker φ ≤
      Module.annihilator (R_inf ⧸ J) (M_inf ⧸ (J • (⊤ : Submodule R_inf M_inf)))) :
    (R_inf ⧸ J) ≃+* HeckeT :=
  RingEquiv.ofBijective φ (bijective_deformationHecke_of_patched h_surj J φ hφ h_ker)

@[simp]
theorem integralDeformationHeckeEquiv_apply [CommRing HeckeT] [Module.Free S_inf M_inf]
    [Nontrivial M_inf] (h_surj : Function.Surjective (algebraMap S_inf R_inf)) (J : Ideal R_inf)
    [Nontrivial (R_inf ⧸ J)] (φ : (R_inf ⧸ J) →+* HeckeT) (hφ : Function.Surjective φ)
    (h_ker : RingHom.ker φ ≤
      Module.annihilator (R_inf ⧸ J) (M_inf ⧸ (J • (⊤ : Submodule R_inf M_inf))))
    (r : R_inf ⧸ J) :
    integralDeformationHeckeEquiv h_surj J φ hφ h_ker r = φ r :=
  rfl

@[simp]
theorem integralDeformationHeckeEquiv_symm_apply_map [CommRing HeckeT] [Module.Free S_inf M_inf]
    [Nontrivial M_inf] (h_surj : Function.Surjective (algebraMap S_inf R_inf)) (J : Ideal R_inf)
    [Nontrivial (R_inf ⧸ J)] (φ : (R_inf ⧸ J) →+* HeckeT) (hφ : Function.Surjective φ)
    (h_ker : RingHom.ker φ ≤
      Module.annihilator (R_inf ⧸ J) (M_inf ⧸ (J • (⊤ : Submodule R_inf M_inf))))
    (r : R_inf ⧸ J) :
    (integralDeformationHeckeEquiv h_surj J φ hφ h_ker).symm (φ r) = r := by
  apply (integralDeformationHeckeEquiv h_surj J φ hφ h_ker).injective
  simp

/-- Diamond's Multiplicity One theorem in the smooth patched setting: when `R_inf ⧸ J` acts on the
coinvariant module `Coinvariants J M_inf = M_inf ⧸ (J • ⊤)` through a surjective algebra map to
`HeckeT`, the coinvariant module is free over `HeckeT`. -/
theorem free_hecke_coinvariants_of_patched (J : Ideal R_inf) [CommRing HeckeT]
    [Algebra (R_inf ⧸ J) HeckeT] [Module HeckeT (Coinvariants J M_inf)]
    [IsScalarTower (R_inf ⧸ J) HeckeT (Coinvariants J M_inf)]
    [Module.Free S_inf M_inf] [Nontrivial M_inf]
    (h_surj : Function.Surjective (algebraMap S_inf R_inf))
    [Nontrivial (R_inf ⧸ J)] (hφ : Function.Surjective (algebraMap (R_inf ⧸ J) HeckeT)) :
    Module.Free HeckeT (Coinvariants J M_inf) := by
  have _ : Module.Free (R_inf ⧸ J) (Coinvariants J M_inf) :=
    free_coinvariants_of_patched (M_inf := M_inf) h_surj J
  have _ : Nontrivial (Coinvariants J M_inf) :=
    nontrivial_coinvariants_of_patched (M_inf := M_inf) h_surj J
  exact free_hecke_of_free_base (R_base := R_inf ⧸ J) (H_base := Coinvariants J M_inf) hφ

end IntegralModularityAndMultiplicityOne

/-! ### 2. Nakayama Nonvanishing, Cayley--Hamilton Adjugate Trick, and Framed Nilradical Bounds -/

section FramedCayleyHamilton

variable {R_inf M_inf R_base HeckeT : Type*}
variable [CommRing R_inf] [AddCommGroup M_inf] [Module R_inf M_inf]

/-- By Nakayama's lemma, for a nontrivial finitely generated `R_inf`-module `M_inf` and an ideal `J`
contained in `Ring.jacobson R_inf`, `J • ⊤` is strictly smaller than `⊤`. -/
theorem smul_top_ne_top_of_le_jacobson [Module.Finite R_inf M_inf] [Nontrivial M_inf]
    {J : Ideal R_inf} (hJ : J ≤ Ring.jacobson R_inf) :
    J • (⊤ : Submodule R_inf M_inf) ≠ ⊤ := by
  intro h_eq
  have h_top_bot : (⊤ : Submodule R_inf M_inf) = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson J ⊤ Module.Finite.fg_top h_eq.symm.le hJ
  exact top_ne_bot h_top_bot

/-- By Nakayama's lemma, the coinvariant quotient `M_inf ⧸ (J • ⊤)` of a nontrivial finitely
generated `R_inf`-module `M_inf` is nontrivial whenever `J ≤ Ring.jacobson R_inf`. -/
theorem nontrivial_coinvariants_of_le_jacobson [Module.Finite R_inf M_inf] [Nontrivial M_inf]
    {J : Ideal R_inf} (hJ : J ≤ Ring.jacobson R_inf) :
    Nontrivial (M_inf ⧸ (J • (⊤ : Submodule R_inf M_inf))) :=
  Submodule.Quotient.nontrivial_iff.mpr (smul_top_ne_top_of_le_jacobson hJ)

/-- Cayley--Hamilton quotient annihilator theorem via the adjugate matrix identity: if `M_inf` is a
finitely generated faithful `R_inf`-module (`Module.annihilator R_inf M_inf = ⊥`) and `r : R_inf`
multiplies every element of `M_inf` into `J • ⊤`, then `r ^ k ∈ J` for some positive integer `k`. -/
theorem pow_mem_ideal_of_smul_top_le_of_annihilator_eq_bot [Module.Finite R_inf M_inf]
    (h_faith : Module.annihilator R_inf M_inf = ⊥) {J : Ideal R_inf} {r : R_inf}
    (hr : ∀ m : M_inf, r • m ∈ J • (⊤ : Submodule R_inf M_inf)) :
    ∃ k : ℕ, 1 ≤ k ∧ r ^ k ∈ J := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R_inf) (M := M_inf)
  let ι := Option { x : M_inf // x ∈ s }
  let v : ι → M_inf := fun i ↦ Option.elim i 0 Subtype.val
  have hv_span : Submodule.span R_inf (Set.range v) = ⊤ := by
    rw [eq_top_iff, ← hs]
    refine Submodule.span_mono ?_
    intro x hx
    exact ⟨some ⟨x, hx⟩, rfl⟩
  have hex : ∀ i : ι, ∃ B_row : ι → R_inf, (∀ j : ι, B_row j ∈ J) ∧
      (∑ j : ι, B_row j • v j) = r • v i := by
    intro i
    have hmem : r • v i ∈ J • Submodule.span R_inf (Set.range v) := by
      rw [hv_span]
      exact hr (v i)
    rw [Submodule.mem_ideal_smul_span_iff_exists_sum] at hmem
    obtain ⟨c, hcJ, hcsum⟩ := hmem
    refine ⟨fun j ↦ c j, hcJ, ?_⟩
    have hfin := Finsupp.sum_fintype c (fun j a ↦ a • v j) (fun j ↦ zero_smul R_inf (v j))
    exact hfin.symm.trans hcsum
  choose B hBJ hBv using hex
  let A : Matrix ι ι R_inf := Matrix.diagonal (fun _ : ι ↦ r) - Matrix.of B
  have hAv : ∀ i : ι, (∑ j : ι, A i j • v j) = 0 := by
    intro i
    simp only [A, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.of_apply, sub_smul,
      Finset.sum_sub_distrib, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hBv i, sub_self]
  have hdet_v : ∀ k : ι, A.det • v k = 0 := by
    intro k
    have hzero : (∑ i : ι, (Matrix.adjugate A k i) • (∑ j : ι, A i j • v j)) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro i _
      rw [hAv i, smul_zero]
    have hlhs : (∑ i : ι, (Matrix.adjugate A k i) • (∑ j : ι, A i j • v j)) = A.det • v k := by
      calc
        (∑ i : ι, (Matrix.adjugate A k i) • (∑ j : ι, A i j • v j))
            = ∑ i : ι, ∑ j : ι, (Matrix.adjugate A k i * A i j) • v j := by
              refine Finset.sum_congr rfl ?_
              intro i _
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl ?_
              intro j _
              rw [smul_smul]
        _ = ∑ j : ι, (∑ i : ι, Matrix.adjugate A k i * A i j) • v j := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl ?_
              intro j _
              rw [Finset.sum_smul]
        _ = ∑ j : ι, ((Matrix.adjugate A * A) k j) • v j := rfl
        _ = ∑ j : ι, ((A.det • (1 : Matrix ι ι R_inf)) k j) • v j := by
              rw [Matrix.adjugate_mul]
        _ = A.det • v k := by
              simp [Matrix.one_apply, ite_smul]
    rw [← hlhs, hzero]
  have hdet_ann : A.det ∈ Module.annihilator R_inf M_inf := by
    rw [Module.mem_annihilator]
    intro m
    have hm : m ∈ Submodule.span R_inf (Set.range v) := by
      rw [hv_span]
      exact Submodule.mem_top
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hm
    · rintro _ ⟨k, rfl⟩
      exact hdet_v k
    · exact smul_zero A.det
    · intro x y _ _ hx hy
      rw [smul_add, hx, hy, add_zero]
    · intro c x _ hx
      rw [smul_comm, hx, smul_zero]
  have hdet_eq_zero : A.det = 0 := by
    rw [h_faith, Submodule.mem_bot] at hdet_ann
    exact hdet_ann
  let q : R_inf →+* R_inf ⧸ J := Ideal.Quotient.mk J
  have hmap : q.mapMatrix A = Matrix.diagonal (fun _ : ι ↦ q r) := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, A, Matrix.sub_apply,
      Matrix.diagonal_apply, Matrix.of_apply, map_sub]
    have hBij : q (B i j) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hBJ i j)
    rw [hBij, sub_zero]
    split_ifs
    · rfl
    · exact map_zero q
  have hq_pow : (q r) ^ Fintype.card ι = 0 := by
    have hq_det : (q.mapMatrix A).det = 0 := by
      rw [← RingHom.map_det, hdet_eq_zero, map_zero]
    rw [hmap, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ] at hq_det
    exact hq_det
  refine ⟨Fintype.card ι, Fintype.card_pos, ?_⟩
  rw [← map_pow] at hq_pow
  exact Ideal.Quotient.eq_zero_iff_mem.mp hq_pow

/-- Corollary of `pow_mem_ideal_of_smul_top_le_of_annihilator_eq_bot`: any `r : R_inf` multiplying
`M_inf` into `J • ⊤` maps to a nilpotent element in `R_inf ⧸ J`. -/
theorem isNilpotent_quotient_mk_of_smul_mem [Module.Finite R_inf M_inf]
    (h_faith : Module.annihilator R_inf M_inf = ⊥) {J : Ideal R_inf} {r : R_inf}
    (hr : ∀ m : M_inf, r • m ∈ J • (⊤ : Submodule R_inf M_inf)) :
    IsNilpotent (Ideal.Quotient.mk J r) := by
  obtain ⟨k, _, hk⟩ := pow_mem_ideal_of_smul_top_le_of_annihilator_eq_bot h_faith hr
  refine ⟨k, ?_⟩
  rw [← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hk

/-- If `M_inf` is a finitely generated faithful `R_inf`-module, then the `(R_inf ⧸ J)`-annihilator
of `M_inf ⧸ (J • ⊤)` is contained in `nilradical (R_inf ⧸ J)` for every ideal `J` of `R_inf`. -/
theorem annihilator_coinvariants_le_nilradical [Module.Finite R_inf M_inf]
    (h_faith : Module.annihilator R_inf M_inf = ⊥) (J : Ideal R_inf) :
    Module.annihilator (R_inf ⧸ J) (M_inf ⧸ (J • (⊤ : Submodule R_inf M_inf))) ≤
      nilradical (R_inf ⧸ J) := by
  intro x hx
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Module.mem_annihilator] at hx
  rw [mem_nilradical]
  refine isNilpotent_quotient_mk_of_smul_mem h_faith ?_
  intro m
  have hm := hx (Submodule.Quotient.mk (p := J • (⊤ : Submodule R_inf M_inf)) m)
  rw [Module.Quotient.mk_smul_mk, Submodule.Quotient.mk_eq_zero] at hm
  exact hm

/-- In framed patching (`M_inf` finitely generated and faithful over `R_inf`), any homomorphism
`φ : (R_inf ⧸ J) →+* HeckeT` whose kernel annihilates `M_inf ⧸ (J • ⊤)` has nilpotent kernel. -/
theorem ker_deformationHecke_le_nilradical [CommRing HeckeT] [Module.Finite R_inf M_inf]
    (h_faith : Module.annihilator R_inf M_inf = ⊥) (J : Ideal R_inf)
    (φ : (R_inf ⧸ J) →+* HeckeT)
    (h_ker : RingHom.ker φ ≤
      Module.annihilator (R_inf ⧸ J) (M_inf ⧸ (J • (⊤ : Submodule R_inf M_inf)))) :
    RingHom.ker φ ≤ nilradical (R_inf ⧸ J) :=
  h_ker.trans (annihilator_coinvariants_le_nilradical h_faith J)

/-- If `φ : R_base →+* HeckeT` has nilpotent kernel, then the preimage of `nilradical HeckeT` under
`φ` equals `nilradical R_base`. -/
theorem comap_nilradical_eq_of_ker_le_nilradical [CommRing R_base] [CommRing HeckeT]
    (φ : R_base →+* HeckeT) (h_ker : RingHom.ker φ ≤ nilradical R_base) :
    (nilradical HeckeT).comap φ = nilradical R_base := by
  ext r
  simp only [Ideal.mem_comap, mem_nilradical]
  refine ⟨?_, fun hr ↦ hr.map φ⟩
  rintro ⟨n, hn⟩
  rw [← map_pow] at hn
  have hmem : r ^ n ∈ nilradical R_base := h_ker (RingHom.mem_ker.mpr hn)
  obtain ⟨m, hm⟩ := hmem
  refine ⟨n * m, ?_⟩
  rw [pow_mul, hm]

/-- Any surjective ring homomorphism `φ : R_base →+* HeckeT` with kernel in `nilradical R_base`
induces a canonical ring isomorphism on reduced quotients
`(R_base ⧸ nilradical R_base) ≃+* (HeckeT ⧸ nilradical HeckeT)`. -/
noncomputable def quotientNilradicalEquivOfSurjective [CommRing R_base] [CommRing HeckeT]
    (φ : R_base →+* HeckeT) (hφ : Function.Surjective φ)
    (h_ker : RingHom.ker φ ≤ nilradical R_base) :
    (R_base ⧸ nilradical R_base) ≃+* (HeckeT ⧸ nilradical HeckeT) := by
  have h_comap : (nilradical HeckeT).comap φ = nilradical R_base :=
    comap_nilradical_eq_of_ker_le_nilradical φ h_ker
  refine RingEquiv.ofBijective (Ideal.quotientMap (nilradical HeckeT) φ h_comap.ge) ⟨?_, ?_⟩
  · exact Ideal.quotientMap_injective' h_comap.le
  · exact Ideal.quotientMap_surjective hφ

@[simp]
theorem quotientNilradicalEquivOfSurjective_mk [CommRing R_base] [CommRing HeckeT]
    (φ : R_base →+* HeckeT) (hφ : Function.Surjective φ)
    (h_ker : RingHom.ker φ ≤ nilradical R_base) (r : R_base) :
    quotientNilradicalEquivOfSurjective φ hφ h_ker (Ideal.Quotient.mk (nilradical R_base) r) =
      Ideal.Quotient.mk (nilradical HeckeT) (φ r) :=
  rfl

/-- Canonical reduced ring isomorphism `((R_inf ⧸ J) ⧸ nilradical (R_inf ⧸ J)) ≃+*
(HeckeT ⧸ nilradical HeckeT)` deduced from a finitely generated faithful patched module `M_inf`. -/
noncomputable def reducedDeformationHeckeEquiv [CommRing HeckeT] [Module.Finite R_inf M_inf]
    (h_faith : Module.annihilator R_inf M_inf = ⊥) (J : Ideal R_inf)
    (φ : (R_inf ⧸ J) →+* HeckeT) (hφ : Function.Surjective φ)
    (h_ker : RingHom.ker φ ≤
      Module.annihilator (R_inf ⧸ J) (M_inf ⧸ (J • (⊤ : Submodule R_inf M_inf)))) :
    ((R_inf ⧸ J) ⧸ nilradical (R_inf ⧸ J)) ≃+* (HeckeT ⧸ nilradical HeckeT) :=
  quotientNilradicalEquivOfSurjective φ hφ (ker_deformationHecke_le_nilradical h_faith J φ h_ker)

@[simp]
theorem reducedDeformationHeckeEquiv_mk [CommRing HeckeT] [Module.Finite R_inf M_inf]
    (h_faith : Module.annihilator R_inf M_inf = ⊥) (J : Ideal R_inf)
    (φ : (R_inf ⧸ J) →+* HeckeT) (hφ : Function.Surjective φ)
    (h_ker : RingHom.ker φ ≤
      Module.annihilator (R_inf ⧸ J) (M_inf ⧸ (J • (⊤ : Submodule R_inf M_inf))))
    (r : R_inf ⧸ J) :
    reducedDeformationHeckeEquiv h_faith J φ hφ h_ker
        (Ideal.Quotient.mk (nilradical (R_inf ⧸ J)) r) =
      Ideal.Quotient.mk (nilradical HeckeT) (φ r) :=
  rfl

/-- When the specialized deformation ring `R_inf ⧸ J` is reduced, any surjective homomorphism
`φ : (R_inf ⧸ J) →+* HeckeT` factoring the action on `M_inf ⧸ (J • ⊤)` is bijective. -/
theorem bijective_deformationHecke_of_isReduced [CommRing HeckeT] [Module.Finite R_inf M_inf]
    (h_faith : Module.annihilator R_inf M_inf = ⊥) (J : Ideal R_inf) [IsReduced (R_inf ⧸ J)]
    (φ : (R_inf ⧸ J) →+* HeckeT) (hφ : Function.Surjective φ)
    (h_ker : RingHom.ker φ ≤
      Module.annihilator (R_inf ⧸ J) (M_inf ⧸ (J • (⊤ : Submodule R_inf M_inf)))) :
    Function.Bijective φ := by
  refine ⟨?_, hφ⟩
  rw [RingHom.injective_iff_ker_eq_bot, ← le_bot_iff]
  have hnil : nilradical (R_inf ⧸ J) = ⊥ := nilradical_eq_bot_iff.mpr inferInstance
  rw [← hnil]
  exact ker_deformationHecke_le_nilradical h_faith J φ h_ker

/-- Integral isomorphism `(R_inf ⧸ J) ≃+* HeckeT` in framed patching whenever `R_inf ⧸ J` is
reduced. -/
noncomputable def reducedBaseDeformationHeckeEquiv [CommRing HeckeT] [Module.Finite R_inf M_inf]
    (h_faith : Module.annihilator R_inf M_inf = ⊥) (J : Ideal R_inf) [IsReduced (R_inf ⧸ J)]
    (φ : (R_inf ⧸ J) →+* HeckeT) (hφ : Function.Surjective φ)
    (h_ker : RingHom.ker φ ≤
      Module.annihilator (R_inf ⧸ J) (M_inf ⧸ (J • (⊤ : Submodule R_inf M_inf)))) :
    (R_inf ⧸ J) ≃+* HeckeT :=
  RingEquiv.ofBijective φ (bijective_deformationHecke_of_isReduced h_faith J φ hφ h_ker)

@[simp]
theorem reducedBaseDeformationHeckeEquiv_apply [CommRing HeckeT] [Module.Finite R_inf M_inf]
    (h_faith : Module.annihilator R_inf M_inf = ⊥) (J : Ideal R_inf) [IsReduced (R_inf ⧸ J)]
    (φ : (R_inf ⧸ J) →+* HeckeT) (hφ : Function.Surjective φ)
    (h_ker : RingHom.ker φ ≤
      Module.annihilator (R_inf ⧸ J) (M_inf ⧸ (J • (⊤ : Submodule R_inf M_inf))))
    (r : R_inf ⧸ J) :
    reducedBaseDeformationHeckeEquiv h_faith J φ hφ h_ker r = φ r :=
  rfl

end FramedCayleyHamilton

/-! ### 3. Inverting $p$: Generic-Fiber Isomorphism $R_\emptyset[1/p] \simeq \mathbb{T}[1/p]$ -/

section GenericFiberLocalization

variable {R_inf M_inf R_base HeckeT : Type*}

/-- Induced generic-fiber localization morphism `Localization.Away p →+* Localization.Away (φ p)`
along a ring homomorphism `φ : R_base →+* HeckeT` upon inverting `p : R_base`. -/
noncomputable def awayMap [CommRing R_base] [CommRing HeckeT] (φ : R_base →+* HeckeT)
    (p : R_base) :
    Localization.Away p →+* Localization.Away (φ p) :=
  Localization.awayMap φ p

@[simp]
theorem awayMap_algebraMap [CommRing R_base] [CommRing HeckeT] (φ : R_base →+* HeckeT)
    (p r : R_base) :
    awayMap φ p (algebraMap R_base (Localization.Away p) r) =
      algebraMap HeckeT (Localization.Away (φ p)) (φ r) := by
  simp [awayMap, Localization.awayMap, IsLocalization.Away.map]

/-- If `φ : R_base →+* HeckeT` is surjective, then the localized homomorphism `awayMap φ p` is
surjective for every `p : R_base`. -/
theorem awayMap_surjective [CommRing R_base] [CommRing HeckeT] (φ : R_base →+* HeckeT)
    (hφ : Function.Surjective φ) (p : R_base) :
    Function.Surjective (awayMap φ p) := by
  rw [awayMap, Localization.awayMap_surjective_iff]
  intro a
  obtain ⟨b, rfl⟩ := hφ a
  refine ⟨b, 0, ?_⟩
  rw [pow_zero, one_mul]

/-- If `RingHom.ker φ ≤ nilradical R_base`, then every element in the kernel of `awayMap φ p` is
nilpotent in `Localization.Away p`. -/
theorem isNilpotent_of_mem_ker_awayMap [CommRing R_base] [CommRing HeckeT] (φ : R_base →+* HeckeT)
    (h_ker : RingHom.ker φ ≤ nilradical R_base) (p : R_base) {z : Localization.Away p}
    (hz : z ∈ RingHom.ker (awayMap φ p)) :
    IsNilpotent z := by
  rw [RingHom.mem_ker] at hz
  obtain ⟨s, r, hsr⟩ := IsLocalization.Away.surj p z
  have hmap_zero : algebraMap HeckeT (Localization.Away (φ p)) (φ r) =
      algebraMap HeckeT (Localization.Away (φ p)) 0 := by
    rw [map_zero, ← awayMap_algebraMap φ p r, ← hsr, map_mul, hz, zero_mul]
  obtain ⟨t, ht⟩ := IsLocalization.Away.exists_of_eq (φ p) hmap_zero
  rw [mul_zero, ← map_pow, ← map_mul] at ht
  have hptr_nil : p ^ t * r ∈ nilradical R_base := h_ker (RingHom.mem_ker.mpr ht)
  obtain ⟨k, hk⟩ := hptr_nil
  have h_eq_loc : z * algebraMap R_base (Localization.Away p) p ^ (s + t) =
      algebraMap R_base (Localization.Away p) (p ^ t * r) := by
    rw [pow_add, ← mul_assoc, hsr, map_mul, map_pow, mul_comm]
  have h_pow_loc : z ^ k * (algebraMap R_base (Localization.Away p) p ^ (s + t)) ^ k = 0 := by
    rw [← mul_pow, h_eq_loc, ← map_pow, hk, map_zero]
  have hu : IsUnit ((algebraMap R_base (Localization.Away p) p ^ (s + t)) ^ k) :=
    ((IsLocalization.Away.algebraMap_isUnit p).pow (s + t)).pow k
  refine ⟨k, ?_⟩
  exact hu.mul_left_eq_zero.mp h_pow_loc

/-- Ideal-theoretic form of `isNilpotent_of_mem_ker_awayMap`: `RingHom.ker (awayMap φ p)` is
contained in `nilradical (Localization.Away p)` whenever `RingHom.ker φ ≤ nilradical R_base`. -/
theorem ker_awayMap_le_nilradical [CommRing R_base] [CommRing HeckeT] (φ : R_base →+* HeckeT)
    (h_ker : RingHom.ker φ ≤ nilradical R_base) (p : R_base) :
    RingHom.ker (awayMap φ p) ≤ nilradical (Localization.Away p) :=
  fun _ hz ↦ isNilpotent_of_mem_ker_awayMap φ h_ker p hz

/-- When `Localization.Away p` is reduced and `RingHom.ker φ ≤ nilradical R_base`, the localized
homomorphism `awayMap φ p` is injective. -/
theorem awayMap_injective_of_isReduced [CommRing R_base] [CommRing HeckeT] (φ : R_base →+* HeckeT)
    (h_ker : RingHom.ker φ ≤ nilradical R_base) (p : R_base) [IsReduced (Localization.Away p)] :
    Function.Injective (awayMap φ p) := by
  rw [RingHom.injective_iff_ker_eq_bot, ← le_bot_iff]
  have hnil : nilradical (Localization.Away p) = ⊥ := nilradical_eq_bot_iff.mpr inferInstance
  rw [← hnil]
  exact ker_awayMap_le_nilradical φ h_ker p

/-- When `Localization.Away p` is reduced and `φ : R_base →+* HeckeT` is surjective with nilpotent
kernel, `awayMap φ p` is bijective. -/
theorem awayMap_bijective_of_isReduced [CommRing R_base] [CommRing HeckeT] (φ : R_base →+* HeckeT)
    (hφ : Function.Surjective φ) (h_ker : RingHom.ker φ ≤ nilradical R_base) (p : R_base)
    [IsReduced (Localization.Away p)] :
    Function.Bijective (awayMap φ p) :=
  ⟨awayMap_injective_of_isReduced φ h_ker p, awayMap_surjective φ hφ p⟩

/-- Generic-fiber ring isomorphism `Localization.Away p ≃+* Localization.Away (φ p)` deduced from
surjectivity of `φ`, nilpotence of `RingHom.ker φ`, and reducedness of `Localization.Away p`. -/
noncomputable def genericFiberLocalizationEquiv [CommRing R_base] [CommRing HeckeT]
    (φ : R_base →+* HeckeT) (hφ : Function.Surjective φ)
    (h_ker : RingHom.ker φ ≤ nilradical R_base) (p : R_base) [IsReduced (Localization.Away p)] :
    Localization.Away p ≃+* Localization.Away (φ p) :=
  RingEquiv.ofBijective (awayMap φ p) (awayMap_bijective_of_isReduced φ hφ h_ker p)

@[simp]
theorem genericFiberLocalizationEquiv_apply [CommRing R_base] [CommRing HeckeT]
    (φ : R_base →+* HeckeT) (hφ : Function.Surjective φ)
    (h_ker : RingHom.ker φ ≤ nilradical R_base) (p : R_base) [IsReduced (Localization.Away p)]
    (z : Localization.Away p) :
    genericFiberLocalizationEquiv φ hφ h_ker p z = awayMap φ p z :=
  rfl

/-- Compatibility of `genericFiberLocalizationEquiv` with the canonical localization maps. -/
theorem genericFiberLocalizationEquiv_algebraMap [CommRing R_base] [CommRing HeckeT]
    (φ : R_base →+* HeckeT) (hφ : Function.Surjective φ)
    (h_ker : RingHom.ker φ ≤ nilradical R_base) (p r : R_base) [IsReduced (Localization.Away p)] :
    genericFiberLocalizationEquiv φ hφ h_ker p (algebraMap R_base (Localization.Away p) r) =
      algebraMap HeckeT (Localization.Away (φ p)) (φ r) :=
  awayMap_algebraMap φ p r

/-- Under the hypotheses of `genericFiberLocalizationEquiv`, the localized Hecke algebra
`Localization.Away (φ p)` is also reduced. -/
theorem isReduced_hecke_genericFiber [CommRing R_base] [CommRing HeckeT]
    (φ : R_base →+* HeckeT) (hφ : Function.Surjective φ)
    (h_ker : RingHom.ker φ ≤ nilradical R_base) (p : R_base) [IsReduced (Localization.Away p)] :
    IsReduced (Localization.Away (φ p)) :=
  isReduced_of_injective (genericFiberLocalizationEquiv φ hφ h_ker p).symm
    (genericFiberLocalizationEquiv φ hφ h_ker p).symm.injective

/-- End-to-end bijectivity of `awayMap φ p : Localization.Away p →+* Localization.Away (φ p)` in
framed local-global patching from a finitely generated faithful `R_inf`-module `M_inf` when the
generic fiber `Localization.Away p` of `R_inf ⧸ J` is reduced. -/
theorem patchedGenericFiber_bijective [CommRing R_inf] [AddCommGroup M_inf] [Module R_inf M_inf]
    [Module.Finite R_inf M_inf] [CommRing HeckeT]
    (h_faith : Module.annihilator R_inf M_inf = ⊥) (J : Ideal R_inf)
    (φ : (R_inf ⧸ J) →+* HeckeT) (hφ : Function.Surjective φ)
    (h_ker : RingHom.ker φ ≤
      Module.annihilator (R_inf ⧸ J) (M_inf ⧸ (J • (⊤ : Submodule R_inf M_inf))))
    (p : R_inf ⧸ J) [IsReduced (Localization.Away p)] :
    Function.Bijective (awayMap φ p) :=
  awayMap_bijective_of_isReduced φ hφ (ker_deformationHecke_le_nilradical h_faith J φ h_ker) p

/-- End-to-end generic-fiber modularity isomorphism
`Localization.Away p ≃+* Localization.Away (φ p)` ($R_\emptyset[1/p] \xrightarrow{\sim}
\mathbb{T}[1/p]$) deduced from a finitely generated faithful patched module `M_inf` when
`Localization.Away p` is reduced. -/
noncomputable def patchedGenericFiberLocalizationEquiv [CommRing R_inf] [AddCommGroup M_inf]
    [Module R_inf M_inf] [Module.Finite R_inf M_inf] [CommRing HeckeT]
    (h_faith : Module.annihilator R_inf M_inf = ⊥) (J : Ideal R_inf)
    (φ : (R_inf ⧸ J) →+* HeckeT) (hφ : Function.Surjective φ)
    (h_ker : RingHom.ker φ ≤
      Module.annihilator (R_inf ⧸ J) (M_inf ⧸ (J • (⊤ : Submodule R_inf M_inf))))
    (p : R_inf ⧸ J) [IsReduced (Localization.Away p)] :
    Localization.Away p ≃+* Localization.Away (φ p) :=
  genericFiberLocalizationEquiv φ hφ (ker_deformationHecke_le_nilradical h_faith J φ h_ker) p

@[simp]
theorem patchedGenericFiberLocalizationEquiv_algebraMap [CommRing R_inf] [AddCommGroup M_inf]
    [Module R_inf M_inf] [Module.Finite R_inf M_inf] [CommRing HeckeT]
    (h_faith : Module.annihilator R_inf M_inf = ⊥) (J : Ideal R_inf)
    (φ : (R_inf ⧸ J) →+* HeckeT) (hφ : Function.Surjective φ)
    (h_ker : RingHom.ker φ ≤
      Module.annihilator (R_inf ⧸ J) (M_inf ⧸ (J • (⊤ : Submodule R_inf M_inf))))
    (p r : R_inf ⧸ J) [IsReduced (Localization.Away p)] :
    patchedGenericFiberLocalizationEquiv h_faith J φ hφ h_ker p
        (algebraMap (R_inf ⧸ J) (Localization.Away p) r) =
      algebraMap HeckeT (Localization.Away (φ p)) (φ r) :=
  awayMap_algebraMap φ p r

end GenericFiberLocalization

/-! ### 4. Concrete Unconditional Realizations and Branched-Cover Sharpness Counterexample -/

section ConcreteSmoothPolynomialRealization

/-- Augmentation ideal `(X) ◁ ℤ[X]` in the concrete smooth polynomial patching model. -/
noncomputable def smoothPolyAugIdeal : Ideal (Polynomial ℤ) :=
  Ideal.span ({Polynomial.X} : Set (Polynomial ℤ))

/-- The augmentation ideal `(X)` of `ℤ[X]` is proper. -/
theorem smoothPolyAugIdeal_ne_top : smoothPolyAugIdeal ≠ ⊤ := by
  intro htop
  have h1 : (1 : Polynomial ℤ) ∈ smoothPolyAugIdeal := by
    rw [htop]
    exact Submodule.mem_top
  rw [smoothPolyAugIdeal, Ideal.mem_span_singleton] at h1
  obtain ⟨g, hg⟩ := h1
  have hc := congr_arg (fun f : Polynomial ℤ ↦ f.eval 0) hg
  simp at hc

/-- Canonical evaluation homomorphism `(ℤ[X] ⧸ (X)) →+* ℤ` sending `X ↦ 0`. -/
noncomputable def smoothPolyHeckeHom : (Polynomial ℤ ⧸ smoothPolyAugIdeal) →+* ℤ :=
  Ideal.Quotient.lift smoothPolyAugIdeal (Polynomial.evalRingHom 0) (by
    intro f hf
    rw [smoothPolyAugIdeal, Ideal.mem_span_singleton] at hf
    obtain ⟨g, rfl⟩ := hf
    simp)

@[simp]
theorem smoothPolyHeckeHom_mk (f : Polynomial ℤ) :
    smoothPolyHeckeHom (Ideal.Quotient.mk smoothPolyAugIdeal f) = f.eval 0 :=
  rfl

/-- Surjectivity of `smoothPolyHeckeHom : (ℤ[X] ⧸ (X)) →+* ℤ`. -/
theorem surjective_smoothPolyHeckeHom : Function.Surjective smoothPolyHeckeHom := by
  intro n
  refine ⟨Ideal.Quotient.mk smoothPolyAugIdeal (Polynomial.C n), ?_⟩
  simp

/-- The kernel of `smoothPolyHeckeHom` annihilates the specialized module `ℤ[X] ⧸ ((X) • ⊤)`. -/
theorem ker_smoothPolyHeckeHom_le_annihilator :
    RingHom.ker smoothPolyHeckeHom ≤
      Module.annihilator (Polynomial ℤ ⧸ smoothPolyAugIdeal)
        (Polynomial ℤ ⧸
          (smoothPolyAugIdeal • (⊤ : Submodule (Polynomial ℤ) (Polynomial ℤ)))) := by
  intro q hq
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [RingHom.mem_ker, smoothPolyHeckeHom_mk] at hq
  have hXdvd : Polynomial.X ∣ f := by
    simpa using Polynomial.dvd_iff_isRoot.mpr hq
  have hf_mem : f ∈ smoothPolyAugIdeal := Ideal.mem_span_singleton.mpr hXdvd
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hf_mem]
  exact Submodule.zero_mem _

/-- Explicit integral $R = \mathbb{T}$ isomorphism `(ℤ[X] ⧸ (X)) ≃+* ℤ` instantiated via
`integralDeformationHeckeEquiv`. -/
noncomputable def smoothPolyDiamondEquiv : (Polynomial ℤ ⧸ smoothPolyAugIdeal) ≃+* ℤ :=
  have _ : Nontrivial (Polynomial ℤ ⧸ smoothPolyAugIdeal) :=
    Ideal.Quotient.nontrivial_iff.mpr smoothPolyAugIdeal_ne_top
  integralDeformationHeckeEquiv (S_inf := Polynomial ℤ) (R_inf := Polynomial ℤ)
    (M_inf := Polynomial ℤ) Function.surjective_id smoothPolyAugIdeal smoothPolyHeckeHom
    surjective_smoothPolyHeckeHom ker_smoothPolyHeckeHom_le_annihilator

/-- Unconditional verification of the smooth Taylor--Wiles--Diamond conclusions on
`S_inf = R_inf = M_inf = ℤ[X]` at `J = (X)` with `HeckeT = ℤ`. -/
theorem smoothPolyDiamond_bijective_and_free :
    smoothPolyAugIdeal ≠ ⊤ ∧
      Function.Bijective smoothPolyHeckeHom ∧
      Module.Free (Polynomial ℤ ⧸ smoothPolyAugIdeal)
        (Polynomial ℤ ⧸ (smoothPolyAugIdeal • (⊤ : Submodule (Polynomial ℤ) (Polynomial ℤ)))) := by
  have _ : Nontrivial (Polynomial ℤ ⧸ smoothPolyAugIdeal) :=
    Ideal.Quotient.nontrivial_iff.mpr smoothPolyAugIdeal_ne_top
  refine ⟨smoothPolyAugIdeal_ne_top, ?_, ?_⟩
  · exact bijective_deformationHecke_of_patched (S_inf := Polynomial ℤ) (R_inf := Polynomial ℤ)
      (M_inf := Polynomial ℤ) Function.surjective_id smoothPolyAugIdeal smoothPolyHeckeHom
      surjective_smoothPolyHeckeHom ker_smoothPolyHeckeHom_le_annihilator
  · exact free_coinvariants_of_patched (S_inf := Polynomial ℤ) (R_inf := Polynomial ℤ)
      (M_inf := Polynomial ℤ) Function.surjective_id smoothPolyAugIdeal

end ConcreteSmoothPolynomialRealization

section ConcreteTorsionNilpotentRealization

/-- Ideal `(3X, X²) ◁ ℤ[X]` defining a deformation ring with `3`-torsion nilradical. -/
noncomputable def torsionNilpotentIdeal : Ideal (Polynomial ℤ) :=
  Ideal.span ({3 * Polynomial.X, Polynomial.X ^ 2} : Set (Polynomial ℤ))

/-- Specialized deformation ring `R_∅ = ℤ[X] ⧸ (3X, X²)` carrying a nonzero `3`-torsion nilpotent
class. -/
abbrev TorsionNilpotentQuotient : Type :=
  Polynomial ℤ ⧸ torsionNilpotentIdeal

/-- Residue class of `X` in `TorsionNilpotentQuotient = ℤ[X] ⧸ (3X, X²)`. -/
noncomputable def torsionNilpotentGen : TorsionNilpotentQuotient :=
  Ideal.Quotient.mk torsionNilpotentIdeal Polynomial.X

private theorem coeff_zero_and_three_dvd_coeff_one_of_mem {f : Polynomial ℤ}
    (hf : f ∈ torsionNilpotentIdeal) :
    f.coeff 0 = 0 ∧ (3 : ℤ) ∣ f.coeff 1 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · intro g hg
    rcases hg with rfl | rfl
    · refine ⟨by simp, ⟨1, by simp⟩⟩
    · refine ⟨by simp, ⟨0, by simp⟩⟩
  · exact ⟨Polynomial.coeff_zero 0, dvd_zero 3⟩
  · intro p q _ _ hp hq
    refine ⟨?_, ?_⟩
    · rw [Polynomial.coeff_add, hp.1, hq.1, add_zero]
    · rw [Polynomial.coeff_add]
      exact dvd_add hp.2 hq.2
  · intro g p _ hp
    rw [smul_eq_mul]
    refine ⟨?_, ?_⟩
    · rw [Polynomial.mul_coeff_zero, hp.1, mul_zero]
    · rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
        Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
      simp only [zero_add, hp.1, mul_zero, add_zero]
      exact dvd_mul_of_dvd_right hp.2 (g.coeff 0)

/-- The nilpotent generator `X` in `ℤ[X] ⧸ (3X, X²)` is nonzero integrally. -/
theorem torsionNilpotentGen_ne_zero : torsionNilpotentGen ≠ 0 := by
  intro h0
  rw [torsionNilpotentGen, Ideal.Quotient.eq_zero_iff_mem] at h0
  have hdiv := (coeff_zero_and_three_dvd_coeff_one_of_mem h0).2
  rw [Polynomial.coeff_X_one] at hdiv
  omega

/-- The generator `X` in `ℤ[X] ⧸ (3X, X²)` squares to zero. -/
@[simp]
theorem torsionNilpotentGen_sq : torsionNilpotentGen ^ 2 = 0 := by
  rw [torsionNilpotentGen, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Or.inr rfl)

/-- The ring `ℤ[X] ⧸ (3X, X²)` is not reduced integrally. -/
theorem not_isReduced_torsionNilpotentQuotient : ¬ IsReduced TorsionNilpotentQuotient := by
  intro hred
  have hnil : IsNilpotent torsionNilpotentGen := ⟨2, torsionNilpotentGen_sq⟩
  exact torsionNilpotentGen_ne_zero hnil.eq_zero

/-- Surjective deformation-to-Hecke homomorphism `ℤ[X] ⧸ (3X, X²) →+* ℤ` sending `X ↦ 0`. -/
noncomputable def torsionNilpotentHeckeHom : TorsionNilpotentQuotient →+* ℤ :=
  Ideal.Quotient.lift torsionNilpotentIdeal (Polynomial.evalRingHom 0) (by
    intro f hf
    change f.eval 0 = 0
    rw [← Polynomial.coeff_zero_eq_eval_zero]
    exact (coeff_zero_and_three_dvd_coeff_one_of_mem hf).1)

@[simp]
theorem torsionNilpotentHeckeHom_mk (f : Polynomial ℤ) :
    torsionNilpotentHeckeHom (Ideal.Quotient.mk torsionNilpotentIdeal f) = f.eval 0 :=
  rfl

/-- `torsionNilpotentHeckeHom : ℤ[X] ⧸ (3X, X²) →+* ℤ` is surjective. -/
theorem surjective_torsionNilpotentHeckeHom : Function.Surjective torsionNilpotentHeckeHom := by
  intro n
  refine ⟨Ideal.Quotient.mk torsionNilpotentIdeal (Polynomial.C n), ?_⟩
  simp

/-- `torsionNilpotentHeckeHom : ℤ[X] ⧸ (3X, X²) →+* ℤ` fails to be injective integrally because
`torsionNilpotentGen ≠ 0` lies in its kernel. -/
theorem not_injective_torsionNilpotentHeckeHom :
    ¬ Function.Injective torsionNilpotentHeckeHom := by
  intro hinj
  apply torsionNilpotentGen_ne_zero
  apply hinj
  rw [map_zero, torsionNilpotentGen, torsionNilpotentHeckeHom_mk, Polynomial.eval_X]

/-- Every element in the kernel of `torsionNilpotentHeckeHom` is nilpotent in `ℤ[X] ⧸ (3X, X²)`. -/
theorem ker_torsionNilpotentHeckeHom_le_nilradical :
    RingHom.ker torsionNilpotentHeckeHom ≤ nilradical TorsionNilpotentQuotient := by
  intro q hq
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [RingHom.mem_ker, torsionNilpotentHeckeHom_mk] at hq
  have hXdvd : Polynomial.X ∣ f := by
    simpa using Polynomial.dvd_iff_isRoot.mpr hq
  obtain ⟨g, rfl⟩ := hXdvd
  rw [mem_nilradical]
  refine ⟨2, ?_⟩
  rw [map_mul, mul_pow, ← torsionNilpotentGen, torsionNilpotentGen_sq, zero_mul]

/-- After inverting `p = 3`, the `3`-torsion nilpotent `(X)` vanishes and
`Localization.Away (3 : TorsionNilpotentQuotient)` becomes reduced. -/
theorem isReduced_away_three_torsionNilpotentQuotient :
    IsReduced (Localization.Away (3 : TorsionNilpotentQuotient)) := by
  have h3_ne : torsionNilpotentHeckeHom 3 ≠ 0 := by
    change torsionNilpotentHeckeHom (Ideal.Quotient.mk torsionNilpotentIdeal 3) ≠ 0
    simp
  have _ : IsDomain (Localization.Away (torsionNilpotentHeckeHom 3)) :=
    Localization.Away.isDomain h3_ne
  have hinj : Function.Injective (Localization.awayMap torsionNilpotentHeckeHom 3) := by
    rw [Localization.awayMap_injective_iff]
    intro q hq
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [torsionNilpotentHeckeHom_mk] at hq
    have hXdvd : Polynomial.X ∣ f := by
      simpa using Polynomial.dvd_iff_isRoot.mpr hq
    obtain ⟨g, rfl⟩ := hXdvd
    refine ⟨1, ?_⟩
    rw [pow_one]
    change Ideal.Quotient.mk torsionNilpotentIdeal (3 * (Polynomial.X * g)) = 0
    rw [← mul_assoc, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right g _ (Ideal.subset_span (Or.inl rfl))
  exact isReduced_of_injective (Localization.awayMap torsionNilpotentHeckeHom 3) hinj

/-- Generic-fiber isomorphism `(ℤ[X] ⧸ (3X, X²))[1/3] ≃+* ℤ[1/3]` instantiated directly from
`genericFiberLocalizationEquiv` despite the failure of integral injectivity. -/
noncomputable def torsionNilpotentGenericFiberEquiv :
    Localization.Away (3 : TorsionNilpotentQuotient) ≃+*
      Localization.Away (torsionNilpotentHeckeHom 3) :=
  have _ : IsReduced (Localization.Away (3 : TorsionNilpotentQuotient)) :=
    isReduced_away_three_torsionNilpotentQuotient
  genericFiberLocalizationEquiv torsionNilpotentHeckeHom surjective_torsionNilpotentHeckeHom
    ker_torsionNilpotentHeckeHom_le_nilradical 3

/-- Explicit realization contrasting integral failure (`¬ Function.Injective`) with generic-fiber
isomorphism (`Function.Bijective (awayMap ... 3)`) when `R_∅` has `3`-torsion nilradical. -/
theorem torsionNilpotent_not_injective_yet_away_bijective :
    ¬ Function.Injective torsionNilpotentHeckeHom ∧
      Function.Bijective (awayMap torsionNilpotentHeckeHom 3) := by
  have _ : IsReduced (Localization.Away (3 : TorsionNilpotentQuotient)) :=
    isReduced_away_three_torsionNilpotentQuotient
  exact ⟨not_injective_torsionNilpotentHeckeHom,
    awayMap_bijective_of_isReduced torsionNilpotentHeckeHom surjective_torsionNilpotentHeckeHom
      ker_torsionNilpotentHeckeHom_le_nilradical 3⟩

end ConcreteTorsionNilpotentRealization

section BranchedDoubleCoverCounterexample

/-- Branched quadratic cover homomorphism `ℚ[Y] →+* ℚ[X]` sending the single variable `Y` of
`MvPolynomial Unit ℚ` to `X ^ 2 ∈ Polynomial ℚ`. -/
noncomputable def branchedCoverRingHom : MvPolynomial Unit ℚ →+* Polynomial ℚ :=
  (Polynomial.expand ℚ 2).toRingHom.comp (MvPolynomial.uniqueAlgEquiv ℚ Unit).toRingHom

/-- Local `MvPolynomial Unit ℚ`-algebra structure on `Polynomial ℚ` via `Y ↦ X²`. -/
noncomputable local instance instAlgebraMvPolyBranched :
    Algebra (MvPolynomial Unit ℚ) (Polynomial ℚ) :=
  RingHom.toAlgebra branchedCoverRingHom

private theorem branchedCover_smul_def (p : MvPolynomial Unit ℚ) (f : Polynomial ℚ) :
    p • f = Polynomial.expand ℚ 2 (MvPolynomial.uniqueAlgEquiv ℚ Unit p) * f :=
  rfl

/-- The branched quadratic cover `ℚ[Y] →+* ℚ[X]` (`Y ↦ X²`) is not surjective, since every image
polynomial has vanishing linear coefficient. -/
theorem not_surjective_branchedCoverRingHom : ¬ Function.Surjective branchedCoverRingHom := by
  intro hsurj
  obtain ⟨p, hp⟩ := hsurj Polynomial.X
  have hc : (Polynomial.expand ℚ 2 (MvPolynomial.uniqueAlgEquiv ℚ Unit p)).coeff 1 =
      (Polynomial.X : Polynomial ℚ).coeff 1 :=
    congr_arg (fun f : Polynomial ℚ ↦ f.coeff 1) hp
  rw [Polynomial.coeff_X_one, Polynomial.coeff_expand (by norm_num : 0 < 2)] at hc
  have hnotdvd : ¬ (2 ∣ (1 : ℕ)) := by omega
  rw [ite_eq_right_iff.mpr (fun h ↦ (hnotdvd h).elim)] at hc
  exact zero_ne_one hc

private noncomputable def oddContractRat (f : Polynomial ℚ) : Polynomial ℚ :=
  ∑ n ∈ Finset.range (f.natDegree + 1), Polynomial.monomial n (f.coeff (2 * n + 1))

private theorem coeff_oddContractRat (f : Polynomial ℚ) (n : ℕ) :
    (oddContractRat f).coeff n = f.coeff (2 * n + 1) := by
  simp only [oddContractRat, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
    Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with hn
  · rfl
  · symm
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    omega

private theorem expand_two_add_X_mul_expand_two_coeff_even (g₀ g₁ : Polynomial ℚ) (k : ℕ) :
    (Polynomial.expand ℚ 2 g₀ + Polynomial.X * Polynomial.expand ℚ 2 g₁).coeff (2 * k) =
      g₀.coeff k := by
  rw [Polynomial.coeff_add, Polynomial.coeff_expand_mul' (by norm_num : 0 < 2)]
  suffices (Polynomial.X * Polynomial.expand ℚ 2 g₁).coeff (2 * k) = 0 by
    rw [this, add_zero]
  rcases k with _ | k
  · simp
  · have hsucc : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [hsucc, mul_comm Polynomial.X _, Polynomial.coeff_mul_X,
      Polynomial.coeff_expand (by norm_num : 0 < 2)]
    have hndvd : ¬ (2 ∣ 2 * k + 1) := by omega
    exact ite_eq_right_iff.mpr (fun h ↦ (hndvd h).elim)

private theorem expand_two_add_X_mul_expand_two_coeff_odd (g₀ g₁ : Polynomial ℚ) (k : ℕ) :
    (Polynomial.expand ℚ 2 g₀ + Polynomial.X * Polynomial.expand ℚ 2 g₁).coeff (2 * k + 1) =
      g₁.coeff k := by
  rw [Polynomial.coeff_add, mul_comm Polynomial.X _, Polynomial.coeff_mul_X,
    Polynomial.coeff_expand_mul' (by norm_num : 0 < 2)]
  suffices (Polynomial.expand ℚ 2 g₀).coeff (2 * k + 1) = 0 by
    rw [this, zero_add]
  rw [Polynomial.coeff_expand (by norm_num : 0 < 2)]
  have hndvd : ¬ (2 ∣ 2 * k + 1) := by omega
  exact ite_eq_right_iff.mpr (fun h ↦ (hndvd h).elim)

private noncomputable def branchedDoubleCoverBasis :
    Module.Basis (Fin 2) (MvPolynomial Unit ℚ) (Polynomial ℚ) := by
  let v : Fin 2 → Polynomial ℚ := ![1, Polynomial.X]
  refine Module.Basis.mk (v := v) ?_ ?_
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_two] at hc
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, branchedCover_smul_def, mul_one] at hc
    rw [mul_comm _ Polynomial.X] at hc
    intro i
    fin_cases i
    · apply (MvPolynomial.uniqueAlgEquiv ℚ Unit).injective
      rw [map_zero]
      ext k
      have hk := congr_arg (fun f : Polynomial ℚ ↦ f.coeff (2 * k)) hc
      rw [expand_two_add_X_mul_expand_two_coeff_even, Polynomial.coeff_zero] at hk
      exact hk
    · apply (MvPolynomial.uniqueAlgEquiv ℚ Unit).injective
      rw [map_zero]
      ext k
      have hk := congr_arg (fun f : Polynomial ℚ ↦ f.coeff (2 * k + 1)) hc
      rw [expand_two_add_X_mul_expand_two_coeff_odd, Polynomial.coeff_zero] at hk
      exact hk
  · intro f _
    let p₀ : MvPolynomial Unit ℚ :=
      (MvPolynomial.uniqueAlgEquiv ℚ Unit).symm (Polynomial.contract 2 f)
    let p₁ : MvPolynomial Unit ℚ :=
      (MvPolynomial.uniqueAlgEquiv ℚ Unit).symm (oddContractRat f)
    have hf_eq : f = p₀ • v 0 + p₁ • v 1 := by
      simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, branchedCover_smul_def,
        p₀, p₁, AlgEquiv.apply_symm_apply, mul_one]
      rw [mul_comm _ Polynomial.X]
      ext n
      rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
      · rw [expand_two_add_X_mul_expand_two_coeff_even,
          Polynomial.coeff_contract (by norm_num : (2 : ℕ) ≠ 0), mul_comm]
      · rw [expand_two_add_X_mul_expand_two_coeff_odd, coeff_oddContractRat]
    rw [hf_eq]
    refine Submodule.add_mem _ ?_ ?_
    · exact Submodule.smul_mem _ p₀ (Submodule.subset_span ⟨0, rfl⟩)
    · exact Submodule.smul_mem _ p₁ (Submodule.subset_span ⟨1, rfl⟩)

/-- `ℚ[X]` is a free module over `ℚ[Y]` under the branched quadratic cover `Y ↦ X²`. -/
theorem free_branchedDoubleCover : Module.Free (MvPolynomial Unit ℚ) (Polynomial ℚ) :=
  Module.Free.of_basis branchedDoubleCoverBasis

/-- `ℚ[X]` has rank `2` over `ℚ[Y]` under the branched quadratic cover `Y ↦ X²` (spanned by
`1` and `X`). -/
theorem exists_basis_fin_two_branchedDoubleCover :
    Nonempty (Module.Basis (Fin 2) (MvPolynomial Unit ℚ) (Polynomial ℚ)) :=
  ⟨branchedDoubleCoverBasis⟩

/-- Extended augmentation ideal `(X²) ◁ ℚ[X]` at the ramified fiber `Y = 0` of `Y ↦ X²`. -/
noncomputable def branchedAugIdeal : Ideal (Polynomial ℚ) :=
  Ideal.span ({Polynomial.X ^ 2} : Set (Polynomial ℚ))

/-- Special fiber ring `R_∅ = ℚ[X] ⧸ (X²)` (dual numbers over `ℚ`) at the ramified point `Y = 0`. -/
abbrev BranchedSpecialFiber : Type :=
  Polynomial ℚ ⧸ branchedAugIdeal

/-- Nilpotent generator `X` in `BranchedSpecialFiber = ℚ[X] ⧸ (X²)`. -/
noncomputable def branchedSpecialGen : BranchedSpecialFiber :=
  Ideal.Quotient.mk branchedAugIdeal Polynomial.X

/-- The generator `X` is nonzero in `ℚ[X] ⧸ (X²)`. -/
theorem branchedSpecialGen_ne_zero : branchedSpecialGen ≠ 0 := by
  intro h0
  rw [branchedSpecialGen, Ideal.Quotient.eq_zero_iff_mem, branchedAugIdeal,
    Ideal.mem_span_singleton] at h0
  obtain ⟨g, hg⟩ := h0
  have hc := congr_arg (fun f : Polynomial ℚ ↦ f.coeff 1) hg
  have hrhs : (Polynomial.X ^ 2 * g).coeff 1 = 0 := by
    rw [sq, mul_assoc, mul_comm Polynomial.X _, Polynomial.coeff_mul_X, mul_comm Polynomial.X _,
      Polynomial.coeff_mul_X_zero]
  rw [Polynomial.coeff_X_one, hrhs] at hc
  exact one_ne_zero hc

/-- The generator `X` squares to zero in `ℚ[X] ⧸ (X²)`. -/
@[simp]
theorem branchedSpecialGen_sq : branchedSpecialGen ^ 2 = 0 := by
  rw [branchedSpecialGen, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_span_singleton_self (Polynomial.X ^ 2)

/-- The ramified special fiber `ℚ[X] ⧸ (X²)` is not reduced. -/
theorem not_isReduced_branchedSpecialFiber : ¬ IsReduced BranchedSpecialFiber := by
  intro hred
  have hnil : IsNilpotent branchedSpecialGen := ⟨2, branchedSpecialGen_sq⟩
  exact branchedSpecialGen_ne_zero hnil.eq_zero

/-- Natural surjection `ℚ[X] ⧸ (X²) →+* ℚ` onto the reduced quotient (`X ↦ 0`). -/
noncomputable def branchedHeckeHom : BranchedSpecialFiber →+* ℚ :=
  Ideal.Quotient.lift branchedAugIdeal (Polynomial.evalRingHom 0) (by
    intro f hf
    rw [branchedAugIdeal, Ideal.mem_span_singleton] at hf
    obtain ⟨g, rfl⟩ := hf
    simp)

@[simp]
theorem branchedHeckeHom_mk (f : Polynomial ℚ) :
    branchedHeckeHom (Ideal.Quotient.mk branchedAugIdeal f) = f.eval 0 :=
  rfl

private theorem isUnit_natPrime_in_branchedSpecialFiber {p : ℕ} (hp : Nat.Prime p) :
    IsUnit (p : BranchedSpecialFiber) := by
  have hp_q : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  refine isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk branchedAugIdeal (Polynomial.C (p : ℚ)⁻¹), ?_⟩
  change Ideal.Quotient.mk branchedAugIdeal (Polynomial.C (p : ℚ)) *
    Ideal.Quotient.mk branchedAugIdeal (Polynomial.C (p : ℚ)⁻¹) = 1
  rw [← map_mul, ← Polynomial.C_mul, mul_inv_cancel₀ hp_q, Polynomial.C_1, map_one]

/-- Branched double-cover sharpness counterexample: for the integral domain `R_inf = ℚ[X]` over
`S_inf = ℚ[Y]` via `Y ↦ X²` with `M_inf = R_inf` and `J = (X²)`, `M_inf` is free of rank `2` over
`S_inf` and faithful of rank `1` over `R_inf`, and `branchedHeckeHom : ℚ[X] ⧸ (X²) →+* ℚ` is
surjective with nilpotent kernel, yet `ℚ[X] ⧸ (X²)` is non-reduced and `awayMap branchedHeckeHom p`
fails to be injective even after inverting any prime `p ∈ ℕ`. -/
theorem branchedDoubleCover_counterexample :
    Module.Free (MvPolynomial Unit ℚ) (Polynomial ℚ) ∧
      Module.annihilator (Polynomial ℚ) (Polynomial ℚ) = ⊥ ∧
      Function.Surjective branchedHeckeHom ∧
      RingHom.ker branchedHeckeHom ≤ nilradical BranchedSpecialFiber ∧
      ∀ p : ℕ, Nat.Prime p →
        ¬ IsReduced (Localization.Away (p : BranchedSpecialFiber)) ∧
          ¬ Function.Injective (awayMap branchedHeckeHom (p : BranchedSpecialFiber)) := by
  refine ⟨free_branchedDoubleCover, ?_, ?_, ?_, ?_⟩
  · exact annihilator_eq_bot_of_free_nontrivial
  · intro q
    refine ⟨Ideal.Quotient.mk branchedAugIdeal (Polynomial.C q), ?_⟩
    simp
  · intro z hz
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [RingHom.mem_ker, branchedHeckeHom_mk] at hz
    have hXdvd : Polynomial.X ∣ f := by
      simpa using Polynomial.dvd_iff_isRoot.mpr hz
    obtain ⟨g, rfl⟩ := hXdvd
    rw [mem_nilradical]
    refine ⟨2, ?_⟩
    rw [map_mul, mul_pow, ← branchedSpecialGen, branchedSpecialGen_sq, zero_mul]
  · intro p hp
    have hu : IsUnit (p : BranchedSpecialFiber) := isUnit_natPrime_in_branchedSpecialFiber hp
    let locGen : Localization.Away (p : BranchedSpecialFiber) :=
      algebraMap BranchedSpecialFiber (Localization.Away (p : BranchedSpecialFiber))
        branchedSpecialGen
    have hloc_ne : locGen ≠ 0 := by
      intro h0
      have hinj : Function.Injective
          (algebraMap BranchedSpecialFiber (Localization.Away (p : BranchedSpecialFiber))) := by
        intro a b hab
        obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq (p : BranchedSpecialFiber) hab
        exact (hu.pow n).mul_right_inj.mp hn
      apply branchedSpecialGen_ne_zero
      apply hinj
      rw [map_zero]
      exact h0
    have hloc_sq : locGen ^ 2 = 0 := by
      rw [← map_pow, branchedSpecialGen_sq, map_zero]
    refine ⟨?_, ?_⟩
    · intro hred
      have hnil : IsNilpotent locGen := ⟨2, hloc_sq⟩
      exact hloc_ne hnil.eq_zero
    · intro hinj
      apply hloc_ne
      apply hinj
      rw [map_zero, awayMap_algebraMap]
      have hx0 : branchedHeckeHom branchedSpecialGen = 0 := by
        rw [branchedSpecialGen, branchedHeckeHom_mk, Polynomial.eval_X]
      rw [hx0, map_zero]

end BranchedDoubleCoverCounterexample

end NumberTheory.ModularityLifting.ModularityIsoDeduction

end
