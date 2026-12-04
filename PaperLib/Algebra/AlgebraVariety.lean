module

public import PaperLib.Algebra.AlgebraVariety.Basic
public import PaperLib.Algebra.AlgebraVariety.Degeneration
public import PaperLib.Algebra.AlgebraVariety.DerivationBound

/-!
# Affine Varieties of Algebras, Degenerations, Rigidity, and Derivation Bounds

Curated Layer 3 umbrella for `PaperLib.Algebra.AlgebraVariety`, re-exporting:
- Structure constant tensors `AlgStruct R n`, canonical tensor-homomorphism and dual-tensor
  equivalences of rank $n^3$, `GL_n` conjugation actions and orbits, Zariski topology and
  Noetherianity, and Zariski-closed polynomial-identity varieties
  (`PaperLib.Algebra.AlgebraVariety.Basic`).
- Orbit degenerations, proper degenerations, Zariski rigidity, finite unique irreducible-component
  decompositions, orbit irreducibility over infinite fields, rigidity–component equivalence for
  locally closed orbits, algebraic polynomial-family degenerations, and the complex
  $\mathbb{C}^*$-parametrized basis limit criterion
  (`PaperLib.Algebra.AlgebraVariety.Degeneration`).
- Derivation linear systems, upper semicontinuity of derivation dimension, local closedness of
  `GL_n`-orbits over algebraically closed fields, and Grunewald–O'Halloran's strict
  derivation-dimension jump under proper degeneration in characteristic zero
  (`PaperLib.Algebra.AlgebraVariety.DerivationBound`).

## Main declarations

- `AlgebraVariety.AlgStruct`, `AlgebraVariety.AlgStruct.toBilinMap`,
  `AlgebraVariety.AlgStruct.toTensorHom`, `AlgebraVariety.algStructEquivTensorHom`,
  `AlgebraVariety.tensorHomEquivDualTensor`, `AlgebraVariety.finrank_algStruct`,
  `AlgebraVariety.finrank_tensorHom`, `AlgebraVariety.AlgStruct.Alg`,
  `AlgebraVariety.conjAction`, `AlgebraVariety.orbit`, `AlgebraVariety.Isomorphic`,
  `AlgebraVariety.zariskiTopology`, `AlgebraVariety.noetherianSpace_zariskiTopology`,
  `AlgebraVariety.AlgIdentity`, `AlgebraVariety.SatisfiesIdentity`,
  `AlgebraVariety.varietyOfIdentities`, `AlgebraVariety.isZariskiClosed_varietyOfIdentities`
  (`PaperLib.Algebra.AlgebraVariety.Basic`).
- `AlgebraVariety.DegeneratesTo`, `AlgebraVariety.ProperlyDegeneratesTo`,
  `AlgebraVariety.IsRigidIn`, `AlgebraVariety.irreducibleComponentsIn`,
  `AlgebraVariety.finite_irreducibleComponentsIn`,
  `AlgebraVariety.eq_irreducibleComponentsIn_of_finite_cover`,
  `AlgebraVariety.isIrreducible_zariskiClosure_orbit`,
  `AlgebraVariety.isRigidIn_iff_zariskiClosure_orbit_mem_irreducibleComponentsIn`,
  `AlgebraVariety.paramBasisStruct`, `AlgebraVariety.IsParametrizedBasis`,
  `AlgebraVariety.IsParametrizedBasis.degeneratesTo`
  (`PaperLib.Algebra.AlgebraVariety.Degeneration`).
- `AlgebraVariety.derivationSystemMatrix`,
  `AlgebraVariety.finrank_derivationLieAlgebra_eq_sub_rank`,
  `AlgebraVariety.finrank_derivationLieAlgebra_le_of_mem_zariskiClosure_orbit`,
  `AlgebraVariety.isLocallyClosed_orbit`,
  `AlgebraVariety.finrank_derivationLieAlgebra_lt_of_mem_zariskiClosure_orbit`,
  `AlgebraVariety.isomorphic_of_mem_zariskiClosure_orbit_of_min_derivation`
  (`PaperLib.Algebra.AlgebraVariety.DerivationBound`).
-/

@[expose] public section

namespace AlgebraVariety

section Bridges

/-- Over an algebraically closed field, a structure constant tensor `c` in a Zariski-closed
`GL_n`-invariant set `V` is rigid in `V` if and only if the Zariski closure of its orbit is an
irreducible component of `V`. -/
theorem isRigidIn_iff_zariskiClosure_orbit_mem_irreducibleComponentsIn
    {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ}
    {V : Set (AlgStruct K n)} (hVc : IsZariskiClosed V)
    (hVinv : ∀ g : Matrix.GeneralLinearGroup (Fin n) K, ∀ x ∈ V, conjAction g x ∈ V)
    {c : AlgStruct K n} (hc : c ∈ V) :
    IsRigidIn V c ↔ MvPolynomial.zariskiClosure K (orbit c) ∈ irreducibleComponentsIn V :=
  isRigidIn_iff_zariskiClosure_orbit_mem_irreducibleComponentsIn_of_isLocallyClosed
    hVc hVinv hc (isLocallyClosed_orbit c)

/-- Grunewald–O'Halloran's strict derivation-dimension jump phrased directly for
`ProperlyDegeneratesTo`: over an algebraically closed field of characteristic zero, every proper
degeneration strictly increases the dimension of `TauCeti.derivationLieAlgebra`. -/
theorem ProperlyDegeneratesTo.finrank_derivationLieAlgebra_lt
    {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {n : ℕ}
    {c₁ c₂ : AlgStruct K n} (h : ProperlyDegeneratesTo c₁ c₂) :
    Module.finrank K (TauCeti.derivationLieAlgebra K c₁.Alg) <
      Module.finrank K (TauCeti.derivationLieAlgebra K c₂.Alg) :=
  finrank_derivationLieAlgebra_lt_of_mem_zariskiClosure_orbit h.1 h.2

end Bridges

end AlgebraVariety
