module

public import PaperLib.NumberTheory.ModularityLifting.IharaCongruenceLemma.SemidirectCocycle
public import PaperLib.NumberTheory.ModularityLifting.IharaCongruenceLemma.AmalgamatedCohomology
public import PaperLib.NumberTheory.ModularityLifting.IharaCongruenceLemma.TreeAmalgam
public import PaperLib.NumberTheory.ModularityLifting.IharaCongruenceLemma.CongruenceAmalgam
public import PaperLib.NumberTheory.ModularityLifting.IharaCongruenceLemma.GorensteinAlgebra
public import PaperLib.NumberTheory.ModularityLifting.IharaCongruenceLemma.CongruenceModule
public import PaperLib.NumberTheory.ModularityLifting.IharaCongruenceLemma.ArithmeticDegeneracy
public import PaperLib.NumberTheory.ModularityLifting.IharaCongruenceLemma.EisensteinSharpness

/-!
# Ihara's Congruence Lemma, Non-Eisenstein Cohomology Localization, and Ribet Level Lowering

Under standard Lean axioms, this synthesis module unites the tree-amalgam, group-cohomology,
congruence-subgroup, and Gorenstein congruence-module components of the Ihara–Ribet–Wiles pipeline:

1. **Arithmetic Mayer–Vietoris Exactness and Ihara Degeneracy-Kernel Isomorphisms**:
   Defines the level-$1$ and level-$N$ ($\gcd(N, \ell) = 1$) arithmetic two-degeneracy maps
   (`sl2IharaDegeneracyMap`, `gamma1IharaDegeneracyMap`) and signed amalgam restriction maps
   (`sl2IharaSignedRes`, `gamma1IharaSignedRes`), proving Mayer–Vietoris exactness and canonical
   $R$-linear kernel isomorphisms (`sl2IharaDegeneracyKernelEquiv`,
   `gamma1IharaDegeneracyKernelEquiv`, and their `groupCohomology.H1` bridges).
2. **Unconditional Level-$1$ Injectivity ($12 \in R^\times$) and Hecke-Localized Ihara Lemma**:
   Proves unconditional global injectivity of `sl2IharaDegeneracyMap` when $12 \in R^\times$
   (`sl2_ihara_degeneracy_injective_of_isUnit_twelve`, hence over $\mathbb{Z}/p\mathbb{Z}$ for all
   primes $p \ge 5$) and proves `gamma1_nonEisenstein_ihara_localized_injective` at level $N$ upon
   inverting any Hecke operator $\eta_q$ annihilating $H^1(\Gamma_1(N, \mathbb{Z}[1/\ell]), M)$,
   with non-vacuous witnesses at $(N, \ell, p) = (3, 2, 5)$ and $(5, 3, 7)$ plus a non-unit
   idempotent transition at $(N, \ell) = (5, 3)$ over $\mathbb{Z}/35\mathbb{Z}$.
3. **Arithmetic Eisenstein Sharpness Counterexample on $\Gamma_1(5)$ at $\ell = 2$**:
   Proves `not_injective_gamma1IharaDegeneracyMap_five_two` (and at $(7, 3)$ over $\mathbb{F}_7$),
   exhibiting an explicit nonzero Eisenstein class in $\ker(\mathrm{gamma1IharaDegeneracyMap})$.
4. **End-to-End Ribet–Wiles Integral Lattice, Congruence Module, and Gorenstein $\eta$-Bridge**:
   Proves `ihara_level_raising_congruence_bridge` and `ihara_gorenstein_eta_divisibility_bridge`,
   accompanied by simultaneous arithmetic witnesses over $\mathbb{Z}_2$ and $\mathbb{Z}_3$.

## Canonical references

- K. A. Ribet (1990), *On modular representations of
  $\mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q})$ arising from modular forms*, Invent. Math. 100,
  431–476.
- Y. Ihara (1966), *On discrete subgroups of the two by two projective linear group over $p$-adic
  fields*, J. Math. Soc. Japan 18, 219–235.
- J.-P. Serre (1980), *Trees*, Springer Monographs in Mathematics.
- F. Diamond and R. Taylor (1994), *Non-optimal levels of mod $\ell$ modular representations*,
  Invent. Math. 115, 435–462.
- A. Wiles (1995), *Modular elliptic curves and Fermat's Last Theorem*, Ann. of Math. 141, 443–551.

## Main declarations

* `ModularityLifting.IharaCongruence.sl2IharaDegeneracyMap`,
  `ModularityLifting.IharaCongruence.gamma1IharaDegeneracyMap`: arithmetic two-degeneracy maps.
* `ModularityLifting.IharaCongruence.sl2_ihara_degeneracy_injective_of_isUnit_twelve`,
  `ModularityLifting.IharaCongruence.gamma1_nonEisenstein_ihara_localized_injective`: level-1 and
  Hecke-localized coprime level-`N` Ihara injectivity theorems.
* `ModularityLifting.IharaCongruence.ihara_level_raising_congruence_bridge`,
  `ModularityLifting.IharaCongruence.ihara_gorenstein_eta_divisibility_bridge`: integral DVR
  congruence-module and Wiles Gorenstein `η`-divisibility bridges.
-/

@[expose] public section

open scoped MatrixGroups Pointwise
open ModularityLifting.IharaCongruence.SemidirectCocycle
open ModularityLifting.IharaCongruence.AmalgamatedCohomology
open ModularityLifting.IharaCongruence.TreeAmalgam
open ModularityLifting.IharaCongruence.CongruenceAmalgam
open ModularityLifting.IharaCongruence.GorensteinAlgebra
open ModularityLifting.IharaCongruence.CongruenceModule
open ModularityLifting.IharaCongruence.ArithmeticDegeneracy
open ModularityLifting.IharaCongruence.EisensteinSharpness

namespace ModularityLifting.IharaCongruence

/-! ### 1. Arithmetic Mayer–Vietoris Exactness and Ihara Degeneracy-Kernel Isomorphisms -/

section ArithmeticKernelEquiv

/-- **Level-`1` Arithmetic Ihara Two-Degeneracy Map**:
`(x₁, x₂) ↦ res_{Γ₀(ℓ)}(x₁) + (gamma0SwapHom ℓ)*(x₂)` from `H¹(SL₂(ℤ), M)²` to `H¹(Γ₀(ℓ), M)`. -/
def sl2IharaDegeneracyMap {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (ℓ : ℕ) [DistribMulAction SL(2, ℤ) M] [SMulCommClass SL(2, ℤ) R M]
    [CompatibleAction M (gamma0SwapHom ℓ)] :
    CohomologyH1 R SL(2, ℤ) M × CohomologyH1 R SL(2, ℤ) M →ₗ[R]
      CohomologyH1 R ↥(CongruenceSubgroup.Gamma0 ℓ) M :=
  (resH1 (CongruenceSubgroup.Gamma0 ℓ).subtype).coprod (resH1 (gamma0SwapHom ℓ))

@[simp]
theorem sl2IharaDegeneracyMap_apply {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (ℓ : ℕ) [DistribMulAction SL(2, ℤ) M] [SMulCommClass SL(2, ℤ) R M]
    [CompatibleAction M (gamma0SwapHom ℓ)]
    (p : CohomologyH1 R SL(2, ℤ) M × CohomologyH1 R SL(2, ℤ) M) :
    sl2IharaDegeneracyMap ℓ p =
      resH1 (CongruenceSubgroup.Gamma0 ℓ).subtype p.1 + resH1 (gamma0SwapHom ℓ) p.2 :=
  rfl

/-- **Level-`1` Signed Amalgam Restriction Map**:
`z ↦ ((sl2StdEmb ℓ)*(z), -(sl2ConjEmb ℓ)*(z))` from `H¹(SL₂(ℤ[1/ℓ]), M)` to `H¹(SL₂(ℤ), M)²`. -/
noncomputable def sl2IharaSignedRes {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (ℓ : ℕ) [DistribMulAction SL(2, Localization.Away (ℓ : ℤ)) M]
    [SMulCommClass SL(2, Localization.Away (ℓ : ℤ)) R M]
    [DistribMulAction SL(2, ℤ) M] [SMulCommClass SL(2, ℤ) R M]
    [CompatibleAction M (sl2StdEmb ℓ)] [CompatibleAction M (sl2ConjEmb ℓ)] :
    CohomologyH1 R SL(2, Localization.Away (ℓ : ℤ)) M →ₗ[R]
      CohomologyH1 R SL(2, ℤ) M × CohomologyH1 R SL(2, ℤ) M :=
  LinearMap.prod (resH1 (sl2StdEmb ℓ)) (-resH1 (sl2ConjEmb ℓ))

@[simp]
theorem sl2IharaSignedRes_apply {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (ℓ : ℕ) [DistribMulAction SL(2, Localization.Away (ℓ : ℤ)) M]
    [SMulCommClass SL(2, Localization.Away (ℓ : ℤ)) R M]
    [DistribMulAction SL(2, ℤ) M] [SMulCommClass SL(2, ℤ) R M]
    [CompatibleAction M (sl2StdEmb ℓ)] [CompatibleAction M (sl2ConjEmb ℓ)]
    (z : CohomologyH1 R SL(2, Localization.Away (ℓ : ℤ)) M) :
    sl2IharaSignedRes ℓ z = (resH1 (sl2StdEmb ℓ) z, -resH1 (sl2ConjEmb ℓ) z) :=
  rfl

theorem sl2IharaDegeneracyMap_sl2IharaSignedRes {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (ℓ : ℕ) [DistribMulAction SL(2, Localization.Away (ℓ : ℤ)) M]
    [SMulCommClass SL(2, Localization.Away (ℓ : ℤ)) R M]
    [DistribMulAction SL(2, ℤ) M] [SMulCommClass SL(2, ℤ) R M]
    [CompatibleAction M (sl2StdEmb ℓ)] [CompatibleAction M (sl2ConjEmb ℓ)]
    [CompatibleAction M (gamma0SwapHom ℓ)]
    (z : CohomologyH1 R SL(2, Localization.Away (ℓ : ℤ)) M) :
    sl2IharaDegeneracyMap ℓ (sl2IharaSignedRes ℓ z) = 0 := by
  obtain ⟨c, rfl⟩ := mkH1_surjective z
  simp only [sl2IharaSignedRes_apply, sl2IharaDegeneracyMap_apply, map_neg, resH1_mkH1]
  have hEq :
      resCocycle (CongruenceSubgroup.Gamma0 ℓ).subtype (resCocycle (sl2StdEmb ℓ) c) =
        resCocycle (gamma0SwapHom ℓ) (resCocycle (sl2ConjEmb ℓ) c) :=
    OneCocycle.ext fun h => congrArg c (sl2StdEmb_eq_sl2ConjEmb_gamma0SwapHom ℓ h)
  rw [hEq, add_neg_cancel]

/-- **Level-`N` Arithmetic Ihara Two-Degeneracy Map**:
`(x₁, x₂) ↦ (gamma1InfIncl N ℓ)*(x₁) + (gamma1SwapHom N ℓ hcop)*(x₂)` from `H¹(Γ₁(N), M)²` to
`H¹(Γ₁(N) ∩ Γ₀(ℓ), M)`. -/
def gamma1IharaDegeneracyMap {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (N ℓ : ℕ) (hcop : Nat.Coprime N ℓ)
    [DistribMulAction ↥(CongruenceSubgroup.Gamma1 N) M]
    [SMulCommClass ↥(CongruenceSubgroup.Gamma1 N) R M]
    [DistribMulAction ↥(CongruenceSubgroup.Gamma1 N ⊓ CongruenceSubgroup.Gamma0 ℓ) M]
    [SMulCommClass ↥(CongruenceSubgroup.Gamma1 N ⊓ CongruenceSubgroup.Gamma0 ℓ) R M]
    [CompatibleAction M (gamma1InfIncl N ℓ)]
    [CompatibleAction M (gamma1SwapHom N ℓ hcop)] :
    CohomologyH1 R ↥(CongruenceSubgroup.Gamma1 N) M ×
      CohomologyH1 R ↥(CongruenceSubgroup.Gamma1 N) M →ₗ[R]
      CohomologyH1 R ↥(CongruenceSubgroup.Gamma1 N ⊓ CongruenceSubgroup.Gamma0 ℓ) M :=
  (resH1 (gamma1InfIncl N ℓ)).coprod (resH1 (gamma1SwapHom N ℓ hcop))

@[simp]
theorem gamma1IharaDegeneracyMap_apply {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (N ℓ : ℕ) (hcop : Nat.Coprime N ℓ)
    [DistribMulAction ↥(CongruenceSubgroup.Gamma1 N) M]
    [SMulCommClass ↥(CongruenceSubgroup.Gamma1 N) R M]
    [DistribMulAction ↥(CongruenceSubgroup.Gamma1 N ⊓ CongruenceSubgroup.Gamma0 ℓ) M]
    [SMulCommClass ↥(CongruenceSubgroup.Gamma1 N ⊓ CongruenceSubgroup.Gamma0 ℓ) R M]
    [CompatibleAction M (gamma1InfIncl N ℓ)]
    [CompatibleAction M (gamma1SwapHom N ℓ hcop)]
    (p : CohomologyH1 R ↥(CongruenceSubgroup.Gamma1 N) M ×
      CohomologyH1 R ↥(CongruenceSubgroup.Gamma1 N) M) :
    gamma1IharaDegeneracyMap N ℓ hcop p =
      resH1 (gamma1InfIncl N ℓ) p.1 + resH1 (gamma1SwapHom N ℓ hcop) p.2 :=
  rfl

/-- **Level-`N` Signed Amalgam Restriction Map**:
`z ↦ ((gamma1StdEmb N ℓ)*(z), -(gamma1ConjEmb N ℓ)*(z))` from `H¹(Γ₁(N, ℤ[1/ℓ]), M)` to
`H¹(Γ₁(N), M)²`. -/
noncomputable def gamma1IharaSignedRes {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (N ℓ : ℕ) [DistribMulAction ↥(Gamma1ZInv N ℓ) M] [SMulCommClass ↥(Gamma1ZInv N ℓ) R M]
    [DistribMulAction ↥(CongruenceSubgroup.Gamma1 N) M]
    [SMulCommClass ↥(CongruenceSubgroup.Gamma1 N) R M]
    [CompatibleAction M (gamma1StdEmb N ℓ)] [CompatibleAction M (gamma1ConjEmb N ℓ)] :
    CohomologyH1 R ↥(Gamma1ZInv N ℓ) M →ₗ[R]
      CohomologyH1 R ↥(CongruenceSubgroup.Gamma1 N) M ×
        CohomologyH1 R ↥(CongruenceSubgroup.Gamma1 N) M :=
  LinearMap.prod (resH1 (gamma1StdEmb N ℓ)) (-resH1 (gamma1ConjEmb N ℓ))

@[simp]
theorem gamma1IharaSignedRes_apply {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (N ℓ : ℕ) [DistribMulAction ↥(Gamma1ZInv N ℓ) M] [SMulCommClass ↥(Gamma1ZInv N ℓ) R M]
    [DistribMulAction ↥(CongruenceSubgroup.Gamma1 N) M]
    [SMulCommClass ↥(CongruenceSubgroup.Gamma1 N) R M]
    [CompatibleAction M (gamma1StdEmb N ℓ)] [CompatibleAction M (gamma1ConjEmb N ℓ)]
    (z : CohomologyH1 R ↥(Gamma1ZInv N ℓ) M) :
    gamma1IharaSignedRes N ℓ z =
      (resH1 (gamma1StdEmb N ℓ) z, -resH1 (gamma1ConjEmb N ℓ) z) :=
  rfl

theorem gamma1IharaDegeneracyMap_gamma1IharaSignedRes {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] (N ℓ : ℕ) (hcop : Nat.Coprime N ℓ)
    [DistribMulAction ↥(Gamma1ZInv N ℓ) M] [SMulCommClass ↥(Gamma1ZInv N ℓ) R M]
    [DistribMulAction ↥(CongruenceSubgroup.Gamma1 N) M]
    [SMulCommClass ↥(CongruenceSubgroup.Gamma1 N) R M]
    [DistribMulAction ↥(CongruenceSubgroup.Gamma1 N ⊓ CongruenceSubgroup.Gamma0 ℓ) M]
    [SMulCommClass ↥(CongruenceSubgroup.Gamma1 N ⊓ CongruenceSubgroup.Gamma0 ℓ) R M]
    [CompatibleAction M (gamma1StdEmb N ℓ)] [CompatibleAction M (gamma1ConjEmb N ℓ)]
    [CompatibleAction M (gamma1InfIncl N ℓ)] [CompatibleAction M (gamma1SwapHom N ℓ hcop)]
    (z : CohomologyH1 R ↥(Gamma1ZInv N ℓ) M) :
    gamma1IharaDegeneracyMap N ℓ hcop (gamma1IharaSignedRes N ℓ z) = 0 := by
  obtain ⟨c, rfl⟩ := mkH1_surjective z
  simp only [gamma1IharaSignedRes_apply, gamma1IharaDegeneracyMap_apply, map_neg, resH1_mkH1]
  have hEq :
      resCocycle (gamma1InfIncl N ℓ) (resCocycle (gamma1StdEmb N ℓ) c) =
        resCocycle (gamma1SwapHom N ℓ hcop) (resCocycle (gamma1ConjEmb N ℓ) c) := by
    ext h
    simp only [resCocycle_apply]
    exact congrArg c (Subtype.ext (sl2StdEmb_eq_sl2ConjEmb_gamma0SwapHom ℓ ⟨h.1, h.2.2⟩))
  rw [hEq, add_neg_cancel]

/-- **Arithmetic Mayer–Vietoris Degree-`1` Exactness for `SL(2, ℤ[1/ℓ])`**:
composes `sl2ZInvEquivAmalgam` with `mayer_vietoris_amalgam_exact` via
`exact_signedRes_coprod_of_pushoutEquiv`. -/
theorem exact_sl2IharaSignedRes_sl2IharaDegeneracyMap {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] {ℓ : ℕ} (hℓ : Nat.Prime ℓ)
    [DistribMulAction SL(2, Localization.Away (ℓ : ℤ)) M]
    [SMulCommClass SL(2, Localization.Away (ℓ : ℤ)) R M]
    [DistribMulAction SL(2, ℤ) M] [SMulCommClass SL(2, ℤ) R M]
    [CompatibleAction M (sl2StdEmb ℓ)] [CompatibleAction M (sl2ConjEmb ℓ)]
    [CompatibleAction M (gamma0SwapHom ℓ)] :
    Function.Exact
      (sl2IharaSignedRes (R := R) (M := M) ℓ)
      (sl2IharaDegeneracyMap (R := R) (M := M) ℓ) := by
  let _ : ∀ b : Bool, CompatibleAction M (sl2AmalgamDiagram ℓ b) :=
    fun b => match b with
    | false => compatibleAction_subtype (CongruenceSubgroup.Gamma0 ℓ)
    | true => ⟨fun h m => CompatibleAction.map_smul_compat (f := gamma0SwapHom ℓ) h m⟩
  exact exact_signedRes_coprod_of_pushoutEquiv (sl2AmalgamDiagram ℓ) (sl2ZInvEquivAmalgam hℓ)
    (sl2StdEmb ℓ) (sl2ConjEmb ℓ) (amalgamToSl2ZInv_of_false ℓ) (amalgamToSl2ZInv_of_true ℓ)
    (sl2StdEmb_eq_sl2ConjEmb_gamma0SwapHom ℓ)

/-- **Arithmetic Mayer–Vietoris Degree-`1` Exactness for `Γ₁(N, ℤ[1/ℓ])`**:
composes `gamma1ZInvEquivAmalgam` with `mayer_vietoris_amalgam_exact` via
`exact_signedRes_coprod_of_pushoutEquiv`. -/
theorem exact_gamma1IharaSignedRes_gamma1IharaDegeneracyMap {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] {N ℓ : ℕ} (hℓ : Nat.Prime ℓ) (hcop : Nat.Coprime N ℓ)
    [DistribMulAction ↥(Gamma1ZInv N ℓ) M] [SMulCommClass ↥(Gamma1ZInv N ℓ) R M]
    [DistribMulAction ↥(CongruenceSubgroup.Gamma1 N) M]
    [SMulCommClass ↥(CongruenceSubgroup.Gamma1 N) R M]
    [DistribMulAction ↥(CongruenceSubgroup.Gamma1 N ⊓ CongruenceSubgroup.Gamma0 ℓ) M]
    [SMulCommClass ↥(CongruenceSubgroup.Gamma1 N ⊓ CongruenceSubgroup.Gamma0 ℓ) R M]
    [CompatibleAction M (gamma1StdEmb N ℓ)] [CompatibleAction M (gamma1ConjEmb N ℓ)]
    [CompatibleAction M (gamma1InfIncl N ℓ)] [CompatibleAction M (gamma1SwapHom N ℓ hcop)] :
    Function.Exact
      (gamma1IharaSignedRes (R := R) (M := M) N ℓ)
      (gamma1IharaDegeneracyMap (R := R) (M := M) N ℓ hcop) := by
  let _ : ∀ b : Bool, CompatibleAction M (gamma1AmalgamDiagram N ℓ hcop b) :=
    fun b => match b with
    | false =>
        ⟨fun h m => CompatibleAction.map_smul_compat (f := gamma1InfIncl N ℓ) h m⟩
    | true =>
        ⟨fun h m => CompatibleAction.map_smul_compat (f := gamma1SwapHom N ℓ hcop) h m⟩
  exact exact_signedRes_coprod_of_pushoutEquiv (gamma1AmalgamDiagram N ℓ hcop)
    (gamma1ZInvEquivAmalgam hℓ hcop) (gamma1StdEmb N ℓ) (gamma1ConjEmb N ℓ)
    (amalgamToGamma1ZInv_of_false N ℓ hcop) (amalgamToGamma1ZInv_of_true N ℓ hcop)
    (fun h => Subtype.ext (sl2StdEmb_eq_sl2ConjEmb_gamma0SwapHom ℓ ⟨h.1, h.2.2⟩))

/-- **Level-`1` Ihara Degeneracy-Kernel Isomorphism**:
for prime `ℓ` and any compatible module `M` satisfying `M^{Γ₀(ℓ)} = M^{SL₂(ℤ)}`, establishes
`ker(sl2IharaDegeneracyMap ℓ) ≃ₗ[R] H¹(SL₂(ℤ[1/ℓ]), M)`. -/
noncomputable def sl2IharaDegeneracyKernelEquiv {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] {ℓ : ℕ} (hℓ : Nat.Prime ℓ)
    [DistribMulAction SL(2, Localization.Away (ℓ : ℤ)) M]
    [SMulCommClass SL(2, Localization.Away (ℓ : ℤ)) R M]
    [DistribMulAction SL(2, ℤ) M] [SMulCommClass SL(2, ℤ) R M]
    [CompatibleAction M (sl2StdEmb ℓ)] [CompatibleAction M (sl2ConjEmb ℓ)]
    [CompatibleAction M (gamma0SwapHom ℓ)]
    (hinv : InvariantsH0 R ↥(CongruenceSubgroup.Gamma0 ℓ) M = InvariantsH0 R SL(2, ℤ) M) :
    LinearMap.ker (sl2IharaDegeneracyMap (R := R) (M := M) ℓ) ≃ₗ[R]
      CohomologyH1 R SL(2, Localization.Away (ℓ : ℤ)) M :=
  transportDegeneracyKernelEquiv
    (sl2_subgroupAmalgamToAmbient_bijective hℓ)
    (sl2StdSubgroupEquiv hℓ.ne_zero)
    (sl2ConjSubgroupEquiv hℓ.ne_zero)
    (sl2InfSubgroupEquiv hℓ.ne_zero)
    (sl2StdEmb ℓ) (sl2ConjEmb ℓ) (CongruenceSubgroup.Gamma0 ℓ).subtype (gamma0SwapHom ℓ)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun h => sl2StdEmb_eq_sl2ConjEmb_gamma0SwapHom ℓ h)
    hinv.le

/-- Bridge from `ker(sl2IharaDegeneracyMap ℓ)` to Mathlib's `groupCohomology.H1`. -/
noncomputable def sl2IharaDegeneracyKernelEquivGroupCohomologyH1
    (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] {ℓ : ℕ} (hℓ : Nat.Prime ℓ)
    [DistribMulAction SL(2, Localization.Away (ℓ : ℤ)) M]
    [SMulCommClass SL(2, Localization.Away (ℓ : ℤ)) R M]
    [DistribMulAction SL(2, ℤ) M] [SMulCommClass SL(2, ℤ) R M]
    [CompatibleAction M (sl2StdEmb ℓ)] [CompatibleAction M (sl2ConjEmb ℓ)]
    [CompatibleAction M (gamma0SwapHom ℓ)]
    (hinv : InvariantsH0 R ↥(CongruenceSubgroup.Gamma0 ℓ) M = InvariantsH0 R SL(2, ℤ) M) :
    LinearMap.ker (sl2IharaDegeneracyMap (R := R) (M := M) ℓ) ≃ₗ[R]
      groupCohomology.H1 (Rep.ofDistribMulAction R SL(2, Localization.Away (ℓ : ℤ)) M) :=
  (sl2IharaDegeneracyKernelEquiv hℓ hinv).trans
    (cohomologyH1LinearEquivGroupCohomologyH1 R SL(2, Localization.Away (ℓ : ℤ)) M)

/-- **Level-`N` Ihara Degeneracy-Kernel Isomorphism**:
for prime `ℓ` with `gcd(N, ℓ) = 1` and any compatible module `M` satisfying
`M^{Γ₁(N) ∩ Γ₀(ℓ)} = M^{Γ₁(N)}`, establishes
`ker(gamma1IharaDegeneracyMap N ℓ hcop) ≃ₗ[R] H¹(Γ₁(N, ℤ[1/ℓ]), M)`. -/
noncomputable def gamma1IharaDegeneracyKernelEquiv {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] {N ℓ : ℕ} (hℓ : Nat.Prime ℓ) (hcop : Nat.Coprime N ℓ)
    [DistribMulAction ↥(Gamma1ZInv N ℓ) M] [SMulCommClass ↥(Gamma1ZInv N ℓ) R M]
    [DistribMulAction ↥(CongruenceSubgroup.Gamma1 N) M]
    [SMulCommClass ↥(CongruenceSubgroup.Gamma1 N) R M]
    [DistribMulAction ↥(CongruenceSubgroup.Gamma1 N ⊓ CongruenceSubgroup.Gamma0 ℓ) M]
    [SMulCommClass ↥(CongruenceSubgroup.Gamma1 N ⊓ CongruenceSubgroup.Gamma0 ℓ) R M]
    [CompatibleAction M (gamma1StdEmb N ℓ)] [CompatibleAction M (gamma1ConjEmb N ℓ)]
    [CompatibleAction M (gamma1InfIncl N ℓ)] [CompatibleAction M (gamma1SwapHom N ℓ hcop)]
    (hinv : InvariantsH0 R ↥(CongruenceSubgroup.Gamma1 N ⊓ CongruenceSubgroup.Gamma0 ℓ) M =
      InvariantsH0 R ↥(CongruenceSubgroup.Gamma1 N) M) :
    LinearMap.ker (gamma1IharaDegeneracyMap (R := R) (M := M) N ℓ hcop) ≃ₗ[R]
      CohomologyH1 R ↥(Gamma1ZInv N ℓ) M :=
  transportDegeneracyKernelEquiv
    (gamma1_subgroupAmalgamToAmbient_bijective hℓ hcop)
    (gamma1StdSubgroupEquiv (N := N) hℓ.ne_zero)
    (gamma1ConjSubgroupEquiv (N := N) hℓ.ne_zero)
    (gamma1InfSubgroupEquiv hℓ.ne_zero hcop)
    (gamma1StdEmb N ℓ) (gamma1ConjEmb N ℓ) (gamma1InfIncl N ℓ) (gamma1SwapHom N ℓ hcop)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun h => Subtype.ext (sl2StdEmb_eq_sl2ConjEmb_gamma0SwapHom ℓ ⟨h.1, h.2.2⟩))
    hinv.le

/-- Bridge from `ker(gamma1IharaDegeneracyMap N ℓ hcop)` to Mathlib's `groupCohomology.H1`. -/
noncomputable def gamma1IharaDegeneracyKernelEquivGroupCohomologyH1
    (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] {N ℓ : ℕ}
    (hℓ : Nat.Prime ℓ) (hcop : Nat.Coprime N ℓ)
    [DistribMulAction ↥(Gamma1ZInv N ℓ) M] [SMulCommClass ↥(Gamma1ZInv N ℓ) R M]
    [DistribMulAction ↥(CongruenceSubgroup.Gamma1 N) M]
    [SMulCommClass ↥(CongruenceSubgroup.Gamma1 N) R M]
    [DistribMulAction ↥(CongruenceSubgroup.Gamma1 N ⊓ CongruenceSubgroup.Gamma0 ℓ) M]
    [SMulCommClass ↥(CongruenceSubgroup.Gamma1 N ⊓ CongruenceSubgroup.Gamma0 ℓ) R M]
    [CompatibleAction M (gamma1StdEmb N ℓ)] [CompatibleAction M (gamma1ConjEmb N ℓ)]
    [CompatibleAction M (gamma1InfIncl N ℓ)] [CompatibleAction M (gamma1SwapHom N ℓ hcop)]
    (hinv : InvariantsH0 R ↥(CongruenceSubgroup.Gamma1 N ⊓ CongruenceSubgroup.Gamma0 ℓ) M =
      InvariantsH0 R ↥(CongruenceSubgroup.Gamma1 N) M) :
    LinearMap.ker (gamma1IharaDegeneracyMap (R := R) (M := M) N ℓ hcop) ≃ₗ[R]
      groupCohomology.H1 (Rep.ofDistribMulAction R ↥(Gamma1ZInv N ℓ) M) :=
  (gamma1IharaDegeneracyKernelEquiv hℓ hcop hinv).trans
    (cohomologyH1LinearEquivGroupCohomologyH1 R ↥(Gamma1ZInv N ℓ) M)

theorem sl2_ihara_degeneracy_injective_iff {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {ℓ : ℕ} (hℓ : Nat.Prime ℓ)
    [DistribMulAction SL(2, Localization.Away (ℓ : ℤ)) M]
    [SMulCommClass SL(2, Localization.Away (ℓ : ℤ)) R M]
    [DistribMulAction SL(2, ℤ) M] [SMulCommClass SL(2, ℤ) R M]
    [CompatibleAction M (sl2StdEmb ℓ)] [CompatibleAction M (sl2ConjEmb ℓ)]
    [CompatibleAction M (gamma0SwapHom ℓ)]
    (hinv : InvariantsH0 R ↥(CongruenceSubgroup.Gamma0 ℓ) M = InvariantsH0 R SL(2, ℤ) M) :
    Function.Injective (sl2IharaDegeneracyMap (R := R) (M := M) ℓ) ↔
      Subsingleton (CohomologyH1 R SL(2, Localization.Away (ℓ : ℤ)) M) := by
  rw [← LinearMap.ker_eq_bot, ← Submodule.subsingleton_iff_eq_bot]
  exact (sl2IharaDegeneracyKernelEquiv hℓ hinv).subsingleton_congr

theorem gamma1_ihara_degeneracy_injective_iff {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {N ℓ : ℕ} (hℓ : Nat.Prime ℓ) (hcop : Nat.Coprime N ℓ)
    [DistribMulAction ↥(Gamma1ZInv N ℓ) M] [SMulCommClass ↥(Gamma1ZInv N ℓ) R M]
    [DistribMulAction ↥(CongruenceSubgroup.Gamma1 N) M]
    [SMulCommClass ↥(CongruenceSubgroup.Gamma1 N) R M]
    [DistribMulAction ↥(CongruenceSubgroup.Gamma1 N ⊓ CongruenceSubgroup.Gamma0 ℓ) M]
    [SMulCommClass ↥(CongruenceSubgroup.Gamma1 N ⊓ CongruenceSubgroup.Gamma0 ℓ) R M]
    [CompatibleAction M (gamma1StdEmb N ℓ)] [CompatibleAction M (gamma1ConjEmb N ℓ)]
    [CompatibleAction M (gamma1InfIncl N ℓ)] [CompatibleAction M (gamma1SwapHom N ℓ hcop)]
    (hinv : InvariantsH0 R ↥(CongruenceSubgroup.Gamma1 N ⊓ CongruenceSubgroup.Gamma0 ℓ) M =
      InvariantsH0 R ↥(CongruenceSubgroup.Gamma1 N) M) :
    Function.Injective (gamma1IharaDegeneracyMap (R := R) (M := M) N ℓ hcop) ↔
      Subsingleton (CohomologyH1 R ↥(Gamma1ZInv N ℓ) M) := by
  rw [← LinearMap.ker_eq_bot, ← Submodule.subsingleton_iff_eq_bot]
  exact (gamma1IharaDegeneracyKernelEquiv hℓ hcop hinv).subsingleton_congr

end ArithmeticKernelEquiv

/-! ### 2. Unconditional Level-`1` Injectivity (`12 ∈ Rˣ`) and Hecke-Localized Ihara Lemma -/

section GlobalAndLocalizedIhara

/-- **Unconditional Level-`1` Global Ihara Degeneracy Injectivity (`12 ∈ Rˣ`)**:
when `M` carries the trivial `SL(2, ℤ[1/ℓ])`-action and `(12 : R)` is a unit in `R`,
`CohomologyH1 R SL(2, ℤ[1/ℓ]) M` vanishes and `sl2IharaDegeneracyMap ℓ` is injective without any
Hecke localization. -/
theorem sl2_ihara_degeneracy_injective_of_isUnit_twelve {ℓ : ℕ} (hℓ : Nat.Prime ℓ)
    {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [DistribMulAction SL(2, Localization.Away (ℓ : ℤ)) M]
    [SMulCommClass SL(2, Localization.Away (ℓ : ℤ)) R M]
    [DistribMulAction SL(2, ℤ) M] [SMulCommClass SL(2, ℤ) R M]
    [CompatibleAction M (sl2StdEmb ℓ)] [CompatibleAction M (sl2ConjEmb ℓ)]
    [CompatibleAction M (gamma0SwapHom ℓ)]
    (htriv : ∀ (g : SL(2, Localization.Away (ℓ : ℤ))) (m : M), g • m = m)
    (h12 : IsUnit (12 : R)) :
    Function.Injective (sl2IharaDegeneracyMap (R := R) (M := M) ℓ) := by
  have htrivZ : ∀ (g : SL(2, ℤ)) (m : M), g • m = m := fun g m => by
    rw [← CompatibleAction.map_smul_compat (f := sl2StdEmb ℓ), htriv]
  have hinv : InvariantsH0 R ↥(CongruenceSubgroup.Gamma0 ℓ) M = InvariantsH0 R SL(2, ℤ) M := by
    rw [invariantsH0_eq_top_of_trivial (fun h m => htrivZ h.1 m),
      invariantsH0_eq_top_of_trivial htrivZ]
  rw [sl2_ihara_degeneracy_injective_iff hℓ hinv]
  have h12_reg : ∀ m : M, (12 : ℕ) • m = 0 → m = 0 := by
    rcases h12 with ⟨u, hu⟩
    intro m hm
    have hcast : ((12 : ℕ) : R) = (12 : R) := Nat.cast_ofNat
    have hsmul : (u : R) • m = 0 := by
      rw [hu, ← hcast, Nat.cast_smul_eq_nsmul]
      exact hm
    calc
      m = (1 : R) • m := (one_smul R m).symm
      _ = (((u⁻¹ : Rˣ) * u : Rˣ) : R) • m := by rw [inv_mul_cancel, Units.val_one]
      _ = ((u⁻¹ : Rˣ) : R) • ((u : R) • m) := by rw [Units.val_mul, mul_smul]
      _ = 0 := by rw [hsmul, smul_zero]
  refine ⟨fun z₁ z₂ => ?_⟩
  obtain ⟨c₁, rfl⟩ := mkH1_surjective z₁
  obtain ⟨c₂, rfl⟩ := mkH1_surjective z₂
  have hgen := sup_eq_top_of_subgroupAmalgam_surjective
    (sl2_subgroupAmalgamToAmbient_bijective hℓ).2
  have hc_zero : ∀ c : OneCocycle R SL(2, Localization.Away (ℓ : ℤ)) M, c = 0 := by
    intro c
    refine cocycle_eq_zero_of_res_sup_eq_top hgen c ?_ ?_
    · have hd0 : resCocycle (sl2StdEmb ℓ) c = 0 :=
        sl2_cocycle_eq_zero_of_twelve_regular htrivZ h12_reg (resCocycle (sl2StdEmb ℓ) c)
      exact OneCocycle.ext fun ⟨_, ⟨g, rfl⟩⟩ => congrArg (fun d => d g) hd0
    · have hd1 : resCocycle (sl2ConjEmb ℓ) c = 0 :=
        sl2_cocycle_eq_zero_of_twelve_regular htrivZ h12_reg (resCocycle (sl2ConjEmb ℓ) c)
      exact OneCocycle.ext fun ⟨_, ⟨g, rfl⟩⟩ => congrArg (fun d => d g) hd1
  rw [hc_zero c₁, hc_zero c₂]

/-- For every prime `ℓ` and every prime `p ≥ 5`, the level-`1` Ihara degeneracy map over `ZMod p`
is unconditionally injective. -/
theorem sl2_ihara_degeneracy_injective_zmod_prime_ge_five {ℓ p : ℕ} (hℓ : Nat.Prime ℓ)
    (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
    Function.Injective
      (sl2IharaDegeneracyMap (R := ZMod p) (M := TrivialActionModule (ZMod p)) ℓ) := by
  refine sl2_ihara_degeneracy_injective_of_isUnit_twelve hℓ
    TrivialActionModule.trivial_smul ?_
  have h12_cast : ((12 : ℕ) : ZMod p) = (12 : ZMod p) := rfl
  rw [← h12_cast, ZMod.isUnit_iff_coprime, Nat.coprime_comm, hp.coprime_iff_not_dvd]
  intro hdvd
  have hle : p ≤ 12 := Nat.le_of_dvd (by decide) hdvd
  have hp_cases : p = 5 ∨ p = 7 ∨ p = 11 := by
    have h2 : ¬ (2 ∣ p) := fun h2p => by
      rcases (Nat.dvd_prime hp).mp h2p with h1 | rfl
      · omega
      · omega
    have h3 : ¬ (3 ∣ p) := fun h3p => by
      rcases (Nat.dvd_prime hp).mp h3p with h1 | rfl
      · omega
      · omega
    omega
  rcases hp_cases with rfl | rfl | rfl
  · exact absurd hdvd (by decide)
  · exact absurd hdvd (by decide)
  · exact absurd hdvd (by decide)

/-- Concrete unconditional level-`1` witness 1 at `(ℓ, p) = (2, 5)`. -/
theorem sl2_ihara_degeneracy_witness_two_mod5 :
    let M₅ := TrivialActionModule (ZMod 5)
    Function.Injective (sl2IharaDegeneracyMap (R := ZMod 5) (M := M₅) 2) ∧
    Function.Exact
      (sl2IharaSignedRes (R := ZMod 5) (M := M₅) 2)
      (sl2IharaDegeneracyMap (R := ZMod 5) (M := M₅) 2) ∧
    sl2IharaDegeneracyKernelEquiv (R := ZMod 5) (M := M₅) Nat.prime_two
      (by
        rw [invariantsH0_eq_top_of_trivial TrivialActionModule.trivial_smul,
          invariantsH0_eq_top_of_trivial TrivialActionModule.trivial_smul]) 0 = 0 ∧
    sl2IharaDegeneracyKernelEquivGroupCohomologyH1 (ZMod 5) M₅ Nat.prime_two
      (by
        rw [invariantsH0_eq_top_of_trivial TrivialActionModule.trivial_smul,
          invariantsH0_eq_top_of_trivial TrivialActionModule.trivial_smul]) 0 = 0 ∧
    Subsingleton
      (groupCohomology.H1
        (Rep.ofDistribMulAction (ZMod 5) SL(2, Localization.Away (2 : ℤ)) M₅)) := by
  intro M₅
  have hinj := sl2_ihara_degeneracy_injective_zmod_prime_ge_five (p := 5) Nat.prime_two
    (by decide) (by decide)
  have hinv :
      InvariantsH0 (ZMod 5) ↥(CongruenceSubgroup.Gamma0 2) M₅ =
        InvariantsH0 (ZMod 5) SL(2, ℤ) M₅ := by
    rw [invariantsH0_eq_top_of_trivial TrivialActionModule.trivial_smul,
      invariantsH0_eq_top_of_trivial TrivialActionModule.trivial_smul]
  have hker :
      Subsingleton (LinearMap.ker (sl2IharaDegeneracyMap (R := ZMod 5) (M := M₅) 2)) :=
    Submodule.subsingleton_iff_eq_bot.mpr (LinearMap.ker_eq_bot.mpr hinj)
  exact ⟨hinj, exact_sl2IharaSignedRes_sl2IharaDegeneracyMap Nat.prime_two, map_zero _, map_zero _,
    (sl2IharaDegeneracyKernelEquivGroupCohomologyH1 (ZMod 5) M₅
      Nat.prime_two hinv).subsingleton_congr.mp hker⟩

/-- Concrete unconditional level-`1` witness 2 at `(ℓ, p) = (3, 7)`. -/
theorem sl2_ihara_degeneracy_witness_three_mod7 :
    let M₇ := TrivialActionModule (ZMod 7)
    Function.Injective (sl2IharaDegeneracyMap (R := ZMod 7) (M := M₇) 3) ∧
    Function.Exact
      (sl2IharaSignedRes (R := ZMod 7) (M := M₇) 3)
      (sl2IharaDegeneracyMap (R := ZMod 7) (M := M₇) 3) ∧
    sl2IharaDegeneracyKernelEquiv (R := ZMod 7) (M := M₇) Nat.prime_three
      (by
        rw [invariantsH0_eq_top_of_trivial TrivialActionModule.trivial_smul,
          invariantsH0_eq_top_of_trivial TrivialActionModule.trivial_smul]) 0 = 0 ∧
    sl2IharaDegeneracyKernelEquivGroupCohomologyH1 (ZMod 7) M₇ Nat.prime_three
      (by
        rw [invariantsH0_eq_top_of_trivial TrivialActionModule.trivial_smul,
          invariantsH0_eq_top_of_trivial TrivialActionModule.trivial_smul]) 0 = 0 ∧
    Subsingleton
      (groupCohomology.H1
        (Rep.ofDistribMulAction (ZMod 7) SL(2, Localization.Away (3 : ℤ)) M₇)) := by
  intro M₇
  have hinj := sl2_ihara_degeneracy_injective_zmod_prime_ge_five (p := 7) Nat.prime_three
    (by decide) (by decide)
  have hinv :
      InvariantsH0 (ZMod 7) ↥(CongruenceSubgroup.Gamma0 3) M₇ =
        InvariantsH0 (ZMod 7) SL(2, ℤ) M₇ := by
    rw [invariantsH0_eq_top_of_trivial TrivialActionModule.trivial_smul,
      invariantsH0_eq_top_of_trivial TrivialActionModule.trivial_smul]
  have hker :
      Subsingleton (LinearMap.ker (sl2IharaDegeneracyMap (R := ZMod 7) (M := M₇) 3)) :=
    Submodule.subsingleton_iff_eq_bot.mpr (LinearMap.ker_eq_bot.mpr hinj)
  exact ⟨hinj, exact_sl2IharaSignedRes_sl2IharaDegeneracyMap Nat.prime_three, map_zero _,
    map_zero _,
    (sl2IharaDegeneracyKernelEquivGroupCohomologyH1 (ZMod 7) M₇
      Nat.prime_three hinv).subsingleton_congr.mp hker⟩

/-- Promotion of `gamma1IharaDegeneracyMap N ℓ hcop` to a `T`-linear map for any commutative ring
`T` of Hecke operators commuting with both level-`N` degeneracy restriction maps. -/
def gamma1HeckeDegeneracyMap {R M T : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [CommRing T] (N ℓ : ℕ) (hcop : Nat.Coprime N ℓ)
    [DistribMulAction ↥(CongruenceSubgroup.Gamma1 N) M]
    [SMulCommClass ↥(CongruenceSubgroup.Gamma1 N) R M]
    [DistribMulAction ↥(CongruenceSubgroup.Gamma1 N ⊓ CongruenceSubgroup.Gamma0 ℓ) M]
    [SMulCommClass ↥(CongruenceSubgroup.Gamma1 N ⊓ CongruenceSubgroup.Gamma0 ℓ) R M]
    [CompatibleAction M (gamma1InfIncl N ℓ)]
    [CompatibleAction M (gamma1SwapHom N ℓ hcop)]
    [Module T (CohomologyH1 R ↥(CongruenceSubgroup.Gamma1 N) M)]
    [Module T (CohomologyH1 R ↥(CongruenceSubgroup.Gamma1 N ⊓ CongruenceSubgroup.Gamma0 ℓ) M)]
    (hT_inf : ∀ (t : T) (x : CohomologyH1 R ↥(CongruenceSubgroup.Gamma1 N) M),
      resH1 (gamma1InfIncl N ℓ) (t • x) = t • resH1 (gamma1InfIncl N ℓ) x)
    (hT_swap : ∀ (t : T) (x : CohomologyH1 R ↥(CongruenceSubgroup.Gamma1 N) M),
      resH1 (gamma1SwapHom N ℓ hcop) (t • x) = t • resH1 (gamma1SwapHom N ℓ hcop) x) :
    CohomologyH1 R ↥(CongruenceSubgroup.Gamma1 N) M ×
      CohomologyH1 R ↥(CongruenceSubgroup.Gamma1 N) M →ₗ[T]
      CohomologyH1 R ↥(CongruenceSubgroup.Gamma1 N ⊓ CongruenceSubgroup.Gamma0 ℓ) M where
  toFun := gamma1IharaDegeneracyMap N ℓ hcop
  map_add' := (gamma1IharaDegeneracyMap N ℓ hcop).map_add
  map_smul' t p := by
    simp only [gamma1IharaDegeneracyMap_apply, Prod.smul_fst, Prod.smul_snd, hT_inf, hT_swap,
      RingHom.id_apply, smul_add]

@[simp]
theorem gamma1HeckeDegeneracyMap_apply {R M T : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [CommRing T] (N ℓ : ℕ) (hcop : Nat.Coprime N ℓ)
    [DistribMulAction ↥(CongruenceSubgroup.Gamma1 N) M]
    [SMulCommClass ↥(CongruenceSubgroup.Gamma1 N) R M]
    [DistribMulAction ↥(CongruenceSubgroup.Gamma1 N ⊓ CongruenceSubgroup.Gamma0 ℓ) M]
    [SMulCommClass ↥(CongruenceSubgroup.Gamma1 N ⊓ CongruenceSubgroup.Gamma0 ℓ) R M]
    [CompatibleAction M (gamma1InfIncl N ℓ)]
    [CompatibleAction M (gamma1SwapHom N ℓ hcop)]
    [Module T (CohomologyH1 R ↥(CongruenceSubgroup.Gamma1 N) M)]
    [Module T (CohomologyH1 R ↥(CongruenceSubgroup.Gamma1 N ⊓ CongruenceSubgroup.Gamma0 ℓ) M)]
    (hT_inf : ∀ (t : T) (x : CohomologyH1 R ↥(CongruenceSubgroup.Gamma1 N) M),
      resH1 (gamma1InfIncl N ℓ) (t • x) = t • resH1 (gamma1InfIncl N ℓ) x)
    (hT_swap : ∀ (t : T) (x : CohomologyH1 R ↥(CongruenceSubgroup.Gamma1 N) M),
      resH1 (gamma1SwapHom N ℓ hcop) (t • x) = t • resH1 (gamma1SwapHom N ℓ hcop) x)
    (p : CohomologyH1 R ↥(CongruenceSubgroup.Gamma1 N) M ×
      CohomologyH1 R ↥(CongruenceSubgroup.Gamma1 N) M) :
    gamma1HeckeDegeneracyMap N ℓ hcop hT_inf hT_swap p = gamma1IharaDegeneracyMap N ℓ hcop p :=
  rfl

/-- **Non-Eisenstein Hecke-Localized Ihara Congruence Lemma at Level `N`**:
for prime `ℓ` with `gcd(N, ℓ) = 1`, if a commuting Hecke operator `η_q ∈ S` (for a multiplicative
submonoid `S : Submonoid T`, modeling `T_q - (1 + q⟨q⟩)` outside a non-Eisenstein maximal ideal)
annihilates `CohomologyH1 R ↥(Gamma1ZInv N ℓ) M`, then the `S`-localized level-`N` Ihara
two-degeneracy map is **injective**. -/
theorem gamma1_nonEisenstein_ihara_localized_injective {R M T : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [CommRing T] {N ℓ : ℕ} (hℓ : Nat.Prime ℓ)
    (hcop : Nat.Coprime N ℓ) (S : Submonoid T)
    [DistribMulAction ↥(Gamma1ZInv N ℓ) M] [SMulCommClass ↥(Gamma1ZInv N ℓ) R M]
    [DistribMulAction ↥(CongruenceSubgroup.Gamma1 N) M]
    [SMulCommClass ↥(CongruenceSubgroup.Gamma1 N) R M]
    [DistribMulAction ↥(CongruenceSubgroup.Gamma1 N ⊓ CongruenceSubgroup.Gamma0 ℓ) M]
    [SMulCommClass ↥(CongruenceSubgroup.Gamma1 N ⊓ CongruenceSubgroup.Gamma0 ℓ) R M]
    [CompatibleAction M (gamma1StdEmb N ℓ)] [CompatibleAction M (gamma1ConjEmb N ℓ)]
    [CompatibleAction M (gamma1InfIncl N ℓ)] [CompatibleAction M (gamma1SwapHom N ℓ hcop)]
    [Module T (CohomologyH1 R ↥(Gamma1ZInv N ℓ) M)]
    [Module T (CohomologyH1 R ↥(CongruenceSubgroup.Gamma1 N) M)]
    [Module T (CohomologyH1 R ↥(CongruenceSubgroup.Gamma1 N ⊓ CongruenceSubgroup.Gamma0 ℓ) M)]
    (hT_std : ∀ (t : T) (z : CohomologyH1 R ↥(Gamma1ZInv N ℓ) M),
      resH1 (gamma1StdEmb N ℓ) (t • z) = t • resH1 (gamma1StdEmb N ℓ) z)
    (hT_conj : ∀ (t : T) (z : CohomologyH1 R ↥(Gamma1ZInv N ℓ) M),
      resH1 (gamma1ConjEmb N ℓ) (t • z) = t • resH1 (gamma1ConjEmb N ℓ) z)
    (hT_inf : ∀ (t : T) (x : CohomologyH1 R ↥(CongruenceSubgroup.Gamma1 N) M),
      resH1 (gamma1InfIncl N ℓ) (t • x) = t • resH1 (gamma1InfIncl N ℓ) x)
    (hT_swap : ∀ (t : T) (x : CohomologyH1 R ↥(CongruenceSubgroup.Gamma1 N) M),
      resH1 (gamma1SwapHom N ℓ hcop) (t • x) = t • resH1 (gamma1SwapHom N ℓ hcop) x)
    {L₁ L₂ : Type*} [AddCommGroup L₁] [Module T L₁] [AddCommGroup L₂] [Module T L₂]
    (f₁ : CohomologyH1 R ↥(CongruenceSubgroup.Gamma1 N) M ×
      CohomologyH1 R ↥(CongruenceSubgroup.Gamma1 N) M →ₗ[T] L₁) [IsLocalizedModule S f₁]
    (f₂ : CohomologyH1 R ↥(CongruenceSubgroup.Gamma1 N ⊓ CongruenceSubgroup.Gamma0 ℓ) M →ₗ[T] L₂)
    [IsLocalizedModule S f₂]
    {η_q : T} (hηS : η_q ∈ S)
    (hann : ∀ z : CohomologyH1 R ↥(Gamma1ZInv N ℓ) M, η_q • z = 0) :
    Function.Injective
      (IsLocalizedModule.map S f₁ f₂ (gamma1HeckeDegeneracyMap N ℓ hcop hT_inf hT_swap)) := by
  let resT : CohomologyH1 R ↥(Gamma1ZInv N ℓ) M →ₗ[T]
      CohomologyH1 R ↥(CongruenceSubgroup.Gamma1 N) M ×
        CohomologyH1 R ↥(CongruenceSubgroup.Gamma1 N) M :=
    { toFun := gamma1IharaSignedRes N ℓ
      map_add' := (gamma1IharaSignedRes N ℓ).map_add
      map_smul' := fun t z => by
        simp only [gamma1IharaSignedRes_apply, hT_std, hT_conj, RingHom.id_apply, smul_neg,
          Prod.smul_mk] }
  let sumT := gamma1HeckeDegeneracyMap N ℓ hcop hT_inf hT_swap
  have hexactT : Function.Exact resT sumT :=
    exact_gamma1IharaSignedRes_gamma1IharaDegeneracyMap hℓ hcop
  have hexactLoc :=
    IsLocalizedModule.map_exact S
      (LocalizedModule.mkLinearMap S (CohomologyH1 R ↥(Gamma1ZInv N ℓ) M))
      f₁ f₂ resT sumT hexactT
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro y hy
  rw [LinearMap.mem_ker] at hy
  obtain ⟨x, rfl⟩ := (hexactLoc y).mp hy
  have hx_zero : x = 0 := by
    refine LocalizedModule.induction_on (fun z _ => ?_) x
    rw [← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq]
    refine ⟨⟨η_q, hηS⟩, ?_⟩
    simp only [one_smul, smul_zero]
    exact hann z
  rw [hx_zero, map_zero]

/-- Concrete non-vacuous level-`N` witness 1 at `(N, ℓ, p) = (3, 2, 5)`. -/
theorem gamma1_nonEisenstein_witness_three_two_five :
    let S : Submonoid (ZMod 5) := Submonoid.powers (1 : ZMod 5)
    let M₅ := TrivialActionModule (ZMod 5)
    (0 : ZMod 5) ∉ S ∧
    Function.Exact
      (gamma1IharaSignedRes (R := ZMod 5) (M := M₅) 3 2)
      (gamma1IharaDegeneracyMap (R := ZMod 5) (M := M₅) 3 2 (by decide)) ∧
    gamma1IharaDegeneracyKernelEquiv (R := ZMod 5) (M := M₅) (N := 3) Nat.prime_two (by decide)
      (by
        rw [invariantsH0_eq_top_of_trivial TrivialActionModule.trivial_smul,
          invariantsH0_eq_top_of_trivial TrivialActionModule.trivial_smul]) 0 = 0 ∧
    gamma1IharaDegeneracyKernelEquivGroupCohomologyH1 (ZMod 5) M₅ (N := 3)
      Nat.prime_two (by decide)
      (by
        rw [invariantsH0_eq_top_of_trivial TrivialActionModule.trivial_smul,
          invariantsH0_eq_top_of_trivial TrivialActionModule.trivial_smul]) 0 = 0 ∧
    Subsingleton (groupCohomology.H1 (Rep.ofDistribMulAction (ZMod 5) ↥(Gamma1ZInv 3 2) M₅)) ∧
    Function.Injective (gamma1IharaDegeneracyMap (R := ZMod 5) (M := M₅) 3 2 (by decide)) ∧
    Function.Injective
      (IsLocalizedModule.map S
        (LocalizedModule.mkLinearMap S
          (CohomologyH1 (ZMod 5) ↥(CongruenceSubgroup.Gamma1 3) M₅ ×
            CohomologyH1 (ZMod 5) ↥(CongruenceSubgroup.Gamma1 3) M₅))
        (LocalizedModule.mkLinearMap S
          (CohomologyH1 (ZMod 5) ↥(CongruenceSubgroup.Gamma1 3 ⊓ CongruenceSubgroup.Gamma0 2) M₅))
        (gamma1HeckeDegeneracyMap 3 2 (by decide)
          (fun t x => (resH1 (gamma1InfIncl 3 2)).map_smul t x)
          (fun t x => (resH1 (gamma1SwapHom 3 2 (by decide))).map_smul t x))) := by
  intro S M₅
  have h0S : (0 : ZMod 5) ∉ S := by
    rintro ⟨n, hn⟩
    dsimp only at hn
    rw [one_pow] at hn
    exact absurd hn (by decide)
  have hsub := subsingleton_cohomologyH1_gamma1ZInv_three_two_mod5
  have hinv :
      InvariantsH0 (ZMod 5) ↥(CongruenceSubgroup.Gamma1 3 ⊓ CongruenceSubgroup.Gamma0 2) M₅ =
        InvariantsH0 (ZMod 5) ↥(CongruenceSubgroup.Gamma1 3) M₅ := by
    rw [invariantsH0_eq_top_of_trivial TrivialActionModule.trivial_smul,
      invariantsH0_eq_top_of_trivial TrivialActionModule.trivial_smul]
  have hinj := (gamma1_ihara_degeneracy_injective_iff Nat.prime_two (by decide) hinv).mpr hsub
  have hkerSub :
      Subsingleton
        (LinearMap.ker (gamma1IharaDegeneracyMap (R := ZMod 5) (M := M₅) 3 2 (by decide))) :=
    Submodule.subsingleton_iff_eq_bot.mpr (LinearMap.ker_eq_bot.mpr hinj)
  have hgcSub :=
    (gamma1IharaDegeneracyKernelEquivGroupCohomologyH1 (ZMod 5) M₅
      Nat.prime_two (by decide) hinv).subsingleton_congr.mp hkerSub
  refine ⟨h0S, exact_gamma1IharaSignedRes_gamma1IharaDegeneracyMap Nat.prime_two (by decide),
    map_zero _, map_zero _, hgcSub, hinj, ?_⟩
  exact gamma1_nonEisenstein_ihara_localized_injective Nat.prime_two (by decide) S
    (fun t z => (resH1 (gamma1StdEmb 3 2)).map_smul t z)
    (fun t z => (resH1 (gamma1ConjEmb 3 2)).map_smul t z)
    (fun t x => (resH1 (gamma1InfIncl 3 2)).map_smul t x)
    (fun t x => (resH1 (gamma1SwapHom 3 2 (by decide))).map_smul t x)
    (LocalizedModule.mkLinearMap S _)
    (LocalizedModule.mkLinearMap S _)
    (Submonoid.mem_powers (1 : ZMod 5))
    (fun _ => Subsingleton.elim _ _)

/-- Concrete non-vacuous level-`N` witness 2 at `(N, ℓ, p) = (5, 3, 7)`. -/
theorem gamma1_nonEisenstein_witness_five_three_seven :
    let S : Submonoid (ZMod 7) := Submonoid.powers (1 : ZMod 7)
    let M₇ := TrivialActionModule (ZMod 7)
    (0 : ZMod 7) ∉ S ∧
    Function.Exact
      (gamma1IharaSignedRes (R := ZMod 7) (M := M₇) 5 3)
      (gamma1IharaDegeneracyMap (R := ZMod 7) (M := M₇) 5 3 (by decide)) ∧
    gamma1IharaDegeneracyKernelEquiv (R := ZMod 7) (M := M₇) (N := 5)
      Nat.prime_three (by decide)
      (by
        rw [invariantsH0_eq_top_of_trivial TrivialActionModule.trivial_smul,
          invariantsH0_eq_top_of_trivial TrivialActionModule.trivial_smul]) 0 = 0 ∧
    gamma1IharaDegeneracyKernelEquivGroupCohomologyH1 (ZMod 7) M₇ (N := 5)
      Nat.prime_three (by decide)
      (by
        rw [invariantsH0_eq_top_of_trivial TrivialActionModule.trivial_smul,
          invariantsH0_eq_top_of_trivial TrivialActionModule.trivial_smul]) 0 = 0 ∧
    Subsingleton (groupCohomology.H1 (Rep.ofDistribMulAction (ZMod 7) ↥(Gamma1ZInv 5 3) M₇)) ∧
    Function.Injective (gamma1IharaDegeneracyMap (R := ZMod 7) (M := M₇) 5 3 (by decide)) ∧
    Function.Injective
      (IsLocalizedModule.map S
        (LocalizedModule.mkLinearMap S
          (CohomologyH1 (ZMod 7) ↥(CongruenceSubgroup.Gamma1 5) M₇ ×
            CohomologyH1 (ZMod 7) ↥(CongruenceSubgroup.Gamma1 5) M₇))
        (LocalizedModule.mkLinearMap S
          (CohomologyH1 (ZMod 7) ↥(CongruenceSubgroup.Gamma1 5 ⊓ CongruenceSubgroup.Gamma0 3) M₇))
        (gamma1HeckeDegeneracyMap 5 3 (by decide)
          (fun t x => (resH1 (gamma1InfIncl 5 3)).map_smul t x)
          (fun t x => (resH1 (gamma1SwapHom 5 3 (by decide))).map_smul t x))) := by
  intro S M₇
  have h0S : (0 : ZMod 7) ∉ S := by
    rintro ⟨n, hn⟩
    dsimp only at hn
    rw [one_pow] at hn
    exact absurd hn (by decide)
  have hsub := subsingleton_cohomologyH1_gamma1ZInv_five_three_mod7
  have hinv :
      InvariantsH0 (ZMod 7) ↥(CongruenceSubgroup.Gamma1 5 ⊓ CongruenceSubgroup.Gamma0 3) M₇ =
        InvariantsH0 (ZMod 7) ↥(CongruenceSubgroup.Gamma1 5) M₇ := by
    rw [invariantsH0_eq_top_of_trivial TrivialActionModule.trivial_smul,
      invariantsH0_eq_top_of_trivial TrivialActionModule.trivial_smul]
  have hinj := (gamma1_ihara_degeneracy_injective_iff Nat.prime_three (by decide) hinv).mpr hsub
  have hkerSub :
      Subsingleton
        (LinearMap.ker (gamma1IharaDegeneracyMap (R := ZMod 7) (M := M₇) 5 3 (by decide))) :=
    Submodule.subsingleton_iff_eq_bot.mpr (LinearMap.ker_eq_bot.mpr hinj)
  have hgcSub :=
    (gamma1IharaDegeneracyKernelEquivGroupCohomologyH1 (ZMod 7) M₇
      Nat.prime_three (by decide) hinv).subsingleton_congr.mp hkerSub
  refine ⟨h0S, exact_gamma1IharaSignedRes_gamma1IharaDegeneracyMap Nat.prime_three (by decide),
    map_zero _, map_zero _, hgcSub, hinj, ?_⟩
  exact gamma1_nonEisenstein_ihara_localized_injective Nat.prime_three (by decide) S
    (fun t z => (resH1 (gamma1StdEmb 5 3)).map_smul t z)
    (fun t z => (resH1 (gamma1ConjEmb 5 3)).map_smul t z)
    (fun t x => (resH1 (gamma1InfIncl 5 3)).map_smul t x)
    (fun t x => (resH1 (gamma1SwapHom 5 3 (by decide))).map_smul t x)
    (LocalizedModule.mkLinearMap S _)
    (LocalizedModule.mkLinearMap S _)
    (Submonoid.mem_powers (1 : ZMod 7))
    (fun _ => Subsingleton.elim _ _)

end GlobalAndLocalizedIhara

/-! ### 3. Arithmetic Eisenstein Sharpness Counterexample on `Γ₁(5)` at Prime `ℓ = 2` -/

section EisensteinCounterexample

/-- Explicit nonzero Eisenstein kernel class in `ker(gamma1IharaDegeneracyMap 5 2)` over
`ZMod 5`. -/
theorem exists_nonzero_ker_gamma1IharaDegeneracyMap_five_two :
    ∃ p : CohomologyH1 (ZMod 5) ↥(CongruenceSubgroup.Gamma1 5) (TrivialActionModule (ZMod 5)) ×
        CohomologyH1 (ZMod 5) ↥(CongruenceSubgroup.Gamma1 5) (TrivialActionModule (ZMod 5)),
      p ≠ 0 ∧
      p ∈ LinearMap.ker
        (gamma1IharaDegeneracyMap (R := ZMod 5) (M := TrivialActionModule (ZMod 5))
          5 2 (by decide)) := by
  let z := mkH1 (gamma1ZInvUpperRightCocycle 5 2 (by decide))
  refine ⟨gamma1IharaSignedRes 5 2 z, ?_, ?_⟩
  · intro hp0
    have hfst : resH1 (gamma1StdEmb 5 2) z = 0 := congrArg Prod.fst hp0
    exact mkH1_res_upperRightCocycle_ne_zero (by decide : 1 < 5) (by decide) hfst
  · rw [LinearMap.mem_ker]
    exact gamma1IharaDegeneracyMap_gamma1IharaSignedRes 5 2 (by decide) z

/-- **Eisenstein Sharpness Theorem at `(N, ℓ) = (5, 2)` over `𝔽₅`**:
without non-Eisenstein Hecke localization, `gamma1IharaDegeneracyMap 5 2` over `ZMod 5` is **not**
injective. -/
theorem not_injective_gamma1IharaDegeneracyMap_five_two :
    ¬ Function.Injective
        (gamma1IharaDegeneracyMap (R := ZMod 5) (M := TrivialActionModule (ZMod 5))
          5 2 (by decide)) := by
  intro hinj
  obtain ⟨p, hp_ne, hp_ker⟩ := exists_nonzero_ker_gamma1IharaDegeneracyMap_five_two
  exact hp_ne (hinj (hp_ker.trans (map_zero _).symm))

/-- Second distinct Eisenstein sharpness producer at `(N, ℓ) = (7, 3)` over `𝔽₇`. -/
theorem not_injective_gamma1IharaDegeneracyMap_seven_three :
    ¬ Function.Injective
        (gamma1IharaDegeneracyMap (R := ZMod 7) (M := TrivialActionModule (ZMod 7))
          7 3 (by decide)) := by
  intro hinj
  let z := mkH1 (gamma1ZInvUpperRightCocycle 7 3 (by decide))
  have hp_ker :
      gamma1IharaDegeneracyMap 7 3 (by decide) (gamma1IharaSignedRes 7 3 z) =
        gamma1IharaDegeneracyMap 7 3 (by decide) 0 := by
    rw [map_zero]
    exact gamma1IharaDegeneracyMap_gamma1IharaSignedRes 7 3 (by decide) z
  have hp0 := hinj hp_ker
  exact mkH1_res_upperRightCocycle_ne_zero (by decide : 1 < 7) (by decide) (congrArg Prod.fst hp0)

/-- Non-unit idempotent Hecke localization transition at `(N, ℓ) = (5, 3)` over `ZMod 35`:
the unlocalized `gamma1IharaDegeneracyMap 5 3` over `ZMod 35` is **not** injective, whereas
localizing at `Submonoid.powers (15 : ZMod 35)` (`¬ IsUnit 15`, `0 ∉ powers 15`) makes it
**injective**. -/
theorem gamma1_nonunit_hecke_localization_five_three_mod35 :
    let S : Submonoid (ZMod 35) := Submonoid.powers (15 : ZMod 35)
    let M₃₅ := TrivialActionModule (ZMod 35)
    ¬ IsUnit (15 : ZMod 35) ∧
    (0 : ZMod 35) ∉ S ∧
    ¬ Function.Injective (gamma1IharaDegeneracyMap (R := ZMod 35) (M := M₃₅) 5 3 (by decide)) ∧
    Function.Injective
      (IsLocalizedModule.map S
        (LocalizedModule.mkLinearMap S
          (CohomologyH1 (ZMod 35) ↥(CongruenceSubgroup.Gamma1 5) M₃₅ ×
            CohomologyH1 (ZMod 35) ↥(CongruenceSubgroup.Gamma1 5) M₃₅))
        (LocalizedModule.mkLinearMap S
          (CohomologyH1 (ZMod 35) ↥(CongruenceSubgroup.Gamma1 5 ⊓ CongruenceSubgroup.Gamma0 3)
            M₃₅))
        (gamma1HeckeDegeneracyMap 5 3 (by decide)
          (fun t x => (resH1 (gamma1InfIncl 5 3)).map_smul t x)
          (fun t x => (resH1 (gamma1SwapHom 5 3 (by decide))).map_smul t x))) := by
  intro S M₃₅
  have hnotUnit : ¬ IsUnit (15 : ZMod 35) := by decide
  have hpow15 : ∀ n : ℕ, (15 : ZMod 35) ^ n = 1 ∨ (15 : ZMod 35) ^ n = 15 := by
    intro n
    induction n with
    | zero => exact Or.inl rfl
    | succ k ih =>
      rcases ih with hk1 | hk15
      · right
        rw [pow_succ, hk1, one_mul]
      · right
        rw [pow_succ, hk15]
        decide
  have h0S : (0 : ZMod 35) ∉ S := by
    rintro ⟨n, hn⟩
    dsimp only at hn
    rcases hpow15 n with h1 | h15
    · rw [h1] at hn
      exact absurd hn (by decide)
    · rw [h15] at hn
      exact absurd hn (by decide)
  have hnotInj :
      ¬ Function.Injective
          (gamma1IharaDegeneracyMap (R := ZMod 35) (M := M₃₅) 5 3 (by decide)) := by
    intro hinj
    let lift7 : ZMod 5 →+ ZMod 35 :=
      { toFun := fun x => (7 : ZMod 35) * (x.val : ZMod 35)
        map_zero' := by decide
        map_add' := by decide }
    let c₅ := gamma1ZInvUpperRightCocycle 5 3 (by decide)
    let c₃₅ : OneCocycle (ZMod 35) ↥(Gamma1ZInv 5 3) M₃₅ :=
      { toFun := fun γ => ⟨lift7 (c₅ γ).val⟩
        map_mul_cocycle' := fun γ δ => by
          apply TrivialActionModule.ext
          have h := congrArg TrivialActionModule.val (c₅.map_mul_cocycle γ δ)
          change lift7 (c₅ (γ * δ)).val = lift7 (c₅ γ).val + lift7 (c₅ δ).val
          rw [h, TrivialActionModule.add_val, TrivialActionModule.trivial_smul, map_add] }
    let z₃₅ := mkH1 c₃₅
    have hker := gamma1IharaDegeneracyMap_gamma1IharaSignedRes 5 3 (by decide) z₃₅
    rw [← map_zero (gamma1IharaDegeneracyMap 5 3 (by decide))] at hker
    have hp0 := hinj hker
    have hfst : resH1 (gamma1StdEmb 5 3) z₃₅ = 0 := congrArg Prod.fst hp0
    rw [resH1_mkH1, mkH1_eq_zero_iff,
      oneCoboundary_eq_bot_of_trivial TrivialActionModule.trivial_smul, Submodule.mem_bot] at hfst
    have hval := congrArg (fun d => (d (modularTInGamma1 5)).val) hfst
    change lift7 ((resCocycle (gamma1StdEmb 5 3) c₅ (modularTInGamma1 5)).val) = 0 at hval
    rw [res_gamma1StdEmb_upperRightCocycle_apply_T] at hval
    exact absurd hval (by decide)
  refine ⟨hnotUnit, h0S, hnotInj, ?_⟩
  refine gamma1_nonEisenstein_ihara_localized_injective Nat.prime_three (by decide) S
    (fun t z => (resH1 (gamma1StdEmb 5 3)).map_smul t z)
    (fun t z => (resH1 (gamma1ConjEmb 5 3)).map_smul t z)
    (fun t x => (resH1 (gamma1InfIncl 5 3)).map_smul t x)
    (fun t x => (resH1 (gamma1SwapHom 5 3 (by decide))).map_smul t x)
    (LocalizedModule.mkLinearMap S _)
    (LocalizedModule.mkLinearMap S _)
    (Submonoid.mem_powers (15 : ZMod 35)) ?_
  intro z
  have h20 := twenty_smul_cohomologyH1_gamma1ZInv_five_three_eq_zero z
  rw [← Nat.cast_smul_eq_nsmul (ZMod 35) 20 z] at h20
  have h15_eq : (15 : ZMod 35) = -((20 : ℕ) : ZMod 35) := by decide
  rw [h15_eq, neg_smul, h20, neg_zero]

end EisensteinCounterexample

/-! ### 4. End-to-End Ribet–Wiles Lattice, Congruence Module & Gorenstein `η`-Divisibility -/

section RibetWilesBridge

/-- **End-to-End Ihara–Ribet Level-Raising / Level-Lowering Congruence Bridge**:
connects non-Eisenstein Hecke-localized `H¹` Ihara injectivity at `(N, ℓ)` (`gcd(N, ℓ) = 1`) via a
mod-`ϖ` lattice intertwining on free finitely generated DVR cohomology lattices
`ι : L_old × L_old →ₗ[O] L_new` to `ϖ`-saturation (`L_new ⧸ range ι` torsion-free), direct-summand
splitting, Wiles's `η`-ideal bound `η_π ≤ (ϖ)`, and nontriviality of the congruence quotients. -/
theorem ihara_level_raising_congruence_bridge
    {O M T₀ T T_new L_old L_new : Type*}
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [AddCommGroup M] [Module O M] [CommRing T₀]
    [CommRing T] [CommRing T_new] [Algebra O T] [Algebra O T_new]
    [AddCommGroup L_old] [Module O L_old]
    [AddCommGroup L_new] [Module O L_new] [Module.Finite O L_new] [Module.Free O L_new]
    [Module T L_new]
    {N ℓ : ℕ} (hℓ : Nat.Prime ℓ) (hcop : Nat.Coprime N ℓ)
    {ϖ : O} (hϖ : Irreducible ϖ)
    (S₀ : Submonoid T₀)
    [DistribMulAction ↥(Gamma1ZInv N ℓ) M] [SMulCommClass ↥(Gamma1ZInv N ℓ) O M]
    [DistribMulAction ↥(CongruenceSubgroup.Gamma1 N) M]
    [SMulCommClass ↥(CongruenceSubgroup.Gamma1 N) O M]
    [DistribMulAction ↥(CongruenceSubgroup.Gamma1 N ⊓ CongruenceSubgroup.Gamma0 ℓ) M]
    [SMulCommClass ↥(CongruenceSubgroup.Gamma1 N ⊓ CongruenceSubgroup.Gamma0 ℓ) O M]
    [CompatibleAction M (gamma1StdEmb N ℓ)] [CompatibleAction M (gamma1ConjEmb N ℓ)]
    [CompatibleAction M (gamma1InfIncl N ℓ)] [CompatibleAction M (gamma1SwapHom N ℓ hcop)]
    [Module T₀ (CohomologyH1 O ↥(Gamma1ZInv N ℓ) M)]
    [Module T₀ (CohomologyH1 O ↥(CongruenceSubgroup.Gamma1 N) M)]
    [Module T₀ (CohomologyH1 O ↥(CongruenceSubgroup.Gamma1 N ⊓ CongruenceSubgroup.Gamma0 ℓ) M)]
    (hT_std : ∀ (t : T₀) (z : CohomologyH1 O ↥(Gamma1ZInv N ℓ) M),
      resH1 (gamma1StdEmb N ℓ) (t • z) = t • resH1 (gamma1StdEmb N ℓ) z)
    (hT_conj : ∀ (t : T₀) (z : CohomologyH1 O ↥(Gamma1ZInv N ℓ) M),
      resH1 (gamma1ConjEmb N ℓ) (t • z) = t • resH1 (gamma1ConjEmb N ℓ) z)
    (hT_inf : ∀ (t : T₀) (x : CohomologyH1 O ↥(CongruenceSubgroup.Gamma1 N) M),
      resH1 (gamma1InfIncl N ℓ) (t • x) = t • resH1 (gamma1InfIncl N ℓ) x)
    (hT_swap : ∀ (t : T₀) (x : CohomologyH1 O ↥(CongruenceSubgroup.Gamma1 N) M),
      resH1 (gamma1SwapHom N ℓ hcop) (t • x) = t • resH1 (gamma1SwapHom N ℓ hcop) x)
    {Loc₁ Loc₂ : Type*} [AddCommGroup Loc₁] [Module T₀ Loc₁] [AddCommGroup Loc₂] [Module T₀ Loc₂]
    (f₁ : CohomologyH1 O ↥(CongruenceSubgroup.Gamma1 N) M ×
      CohomologyH1 O ↥(CongruenceSubgroup.Gamma1 N) M →ₗ[T₀] Loc₁) [IsLocalizedModule S₀ f₁]
    (f₂ : CohomologyH1 O ↥(CongruenceSubgroup.Gamma1 N ⊓ CongruenceSubgroup.Gamma0 ℓ) M →ₗ[T₀]
      Loc₂) [IsLocalizedModule S₀ f₂]
    {η_q : T₀} (hηS : η_q ∈ S₀)
    (hann : ∀ z : CohomologyH1 O ↥(Gamma1ZInv N ℓ) M, η_q • z = 0)
    {ι : L_old × L_old →ₗ[O] L_new} (hι : Function.Injective ι)
    {e_old : QuotSMulTop ϖ (L_old × L_old) → Loc₁} (he_old : Function.Injective e_old)
    (j_new : QuotSMulTop ϖ L_new → Loc₂)
    (hcompat : ∀ q : QuotSMulTop ϖ (L_old × L_old),
      j_new (QuotSMulTop.map ϖ ι q) =
        IsLocalizedModule.map S₀ f₁ f₂ (gamma1HeckeDegeneracyMap N ℓ hcop hT_inf hT_swap)
          (e_old q))
    (S_pair : SplitHeckePair O T O T_new)
    (hAnn : (S_pair.rightPureIdeal : Submodule T_new T_new).annihilator = ⊥)
    {pairing : L_new →ₗ[O] L_new →ₗ[O] O} (hbij : Function.Bijective pairing)
    (hadj : ∀ (t : T) (x y : L_new), pairing (t • x) y = pairing x (t • y))
    (h_new : ∀ (t : T) (y : L_new), S_pair.projRight t = 0 → t • y ∈ LinearMap.range ι)
    {v₀ : L_old × L_old} (hv₀ : (Submodule.Quotient.mk v₀ : QuotSMulTop ϖ (L_old × L_old)) ≠ 0)
    (heig : ∀ t : T, t • ι v₀ = S_pair.projLeft t • ι v₀)
    (h_pair_old : ∀ x : L_old × L_old, pairing (ι v₀) (ι x) ∈ Ideal.span {ϖ}) :
    Function.Injective (QuotSMulTop.map ϖ ι) ∧
      Module.IsTorsionFree O (L_new ⧸ LinearMap.range ι) ∧
      (∃ L_perp : Submodule O L_new, IsCompl (LinearMap.range ι) L_perp) ∧
      S_pair.toAugmentedAlgebra.etaIdeal ≤ Ideal.span {ϖ} ∧
      Nontrivial S_pair.toAugmentedAlgebra.CongruenceQuotient ∧
      Nontrivial (T_new ⧸ S_pair.rightPureIdeal) ∧
      ¬ Function.Surjective S_pair.prodHom := by
  have hloc_inj := gamma1_nonEisenstein_ihara_localized_injective hℓ hcop S₀
    hT_std hT_conj hT_inf hT_swap f₁ f₂ hηS hann
  have hmod_inj : Function.Injective (QuotSMulTop.map ϖ ι) := by
    intro q₁ q₂ hq
    apply he_old
    apply hloc_inj
    rw [← hcompat q₁, ← hcompat q₂, hq]
  have htf := (mod_uniformizer_injective_iff_quotient_torsionFree hϖ hι).mp hmod_inj
  have hcompl := (mod_uniformizer_injective_iff_exists_isCompl hϖ hι).mp hmod_inj
  have hribet := multiplicity_one_level_raising_congruence hϖ S_pair hAnn hbij hadj hmod_inj
    h_new hv₀ heig h_pair_old
  exact ⟨hmod_inj, htf, hcompl, hribet.1, hribet.2.1, hribet.2.2.1, hribet.2.2.2⟩

/-- **End-to-End Ihara–Wiles Gorenstein `η`-Divisibility Bridge**:
under the hypotheses of `ihara_level_raising_congruence_bridge` together with a symmetric
Gorenstein `O`-algebra structure `G : SymmetricGorensteinAlgebra O T`, Wiles's congruence ideal is
principal (`η_π = (p_O(t_π))`) and divisible by the uniformizer `ϖ ∣ p_O(t_π)`. -/
theorem ihara_gorenstein_eta_divisibility_bridge
    {O M T₀ T T_new L_old L_new : Type*}
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [AddCommGroup M] [Module O M] [CommRing T₀]
    [CommRing T] [CommRing T_new] [Algebra O T] [Algebra O T_new]
    [AddCommGroup L_old] [Module O L_old]
    [AddCommGroup L_new] [Module O L_new] [Module.Finite O L_new] [Module.Free O L_new]
    [Module T L_new]
    {N ℓ : ℕ} (hℓ : Nat.Prime ℓ) (hcop : Nat.Coprime N ℓ)
    {ϖ : O} (hϖ : Irreducible ϖ)
    (G : SymmetricGorensteinAlgebra O T)
    (S₀ : Submonoid T₀)
    [DistribMulAction ↥(Gamma1ZInv N ℓ) M] [SMulCommClass ↥(Gamma1ZInv N ℓ) O M]
    [DistribMulAction ↥(CongruenceSubgroup.Gamma1 N) M]
    [SMulCommClass ↥(CongruenceSubgroup.Gamma1 N) O M]
    [DistribMulAction ↥(CongruenceSubgroup.Gamma1 N ⊓ CongruenceSubgroup.Gamma0 ℓ) M]
    [SMulCommClass ↥(CongruenceSubgroup.Gamma1 N ⊓ CongruenceSubgroup.Gamma0 ℓ) O M]
    [CompatibleAction M (gamma1StdEmb N ℓ)] [CompatibleAction M (gamma1ConjEmb N ℓ)]
    [CompatibleAction M (gamma1InfIncl N ℓ)] [CompatibleAction M (gamma1SwapHom N ℓ hcop)]
    [Module T₀ (CohomologyH1 O ↥(Gamma1ZInv N ℓ) M)]
    [Module T₀ (CohomologyH1 O ↥(CongruenceSubgroup.Gamma1 N) M)]
    [Module T₀ (CohomologyH1 O ↥(CongruenceSubgroup.Gamma1 N ⊓ CongruenceSubgroup.Gamma0 ℓ) M)]
    (hT_std : ∀ (t : T₀) (z : CohomologyH1 O ↥(Gamma1ZInv N ℓ) M),
      resH1 (gamma1StdEmb N ℓ) (t • z) = t • resH1 (gamma1StdEmb N ℓ) z)
    (hT_conj : ∀ (t : T₀) (z : CohomologyH1 O ↥(Gamma1ZInv N ℓ) M),
      resH1 (gamma1ConjEmb N ℓ) (t • z) = t • resH1 (gamma1ConjEmb N ℓ) z)
    (hT_inf : ∀ (t : T₀) (x : CohomologyH1 O ↥(CongruenceSubgroup.Gamma1 N) M),
      resH1 (gamma1InfIncl N ℓ) (t • x) = t • resH1 (gamma1InfIncl N ℓ) x)
    (hT_swap : ∀ (t : T₀) (x : CohomologyH1 O ↥(CongruenceSubgroup.Gamma1 N) M),
      resH1 (gamma1SwapHom N ℓ hcop) (t • x) = t • resH1 (gamma1SwapHom N ℓ hcop) x)
    {Loc₁ Loc₂ : Type*} [AddCommGroup Loc₁] [Module T₀ Loc₁] [AddCommGroup Loc₂] [Module T₀ Loc₂]
    (f₁ : CohomologyH1 O ↥(CongruenceSubgroup.Gamma1 N) M ×
      CohomologyH1 O ↥(CongruenceSubgroup.Gamma1 N) M →ₗ[T₀] Loc₁) [IsLocalizedModule S₀ f₁]
    (f₂ : CohomologyH1 O ↥(CongruenceSubgroup.Gamma1 N ⊓ CongruenceSubgroup.Gamma0 ℓ) M →ₗ[T₀]
      Loc₂) [IsLocalizedModule S₀ f₂]
    {η_q : T₀} (hηS : η_q ∈ S₀)
    (hann : ∀ z : CohomologyH1 O ↥(Gamma1ZInv N ℓ) M, η_q • z = 0)
    {ι : L_old × L_old →ₗ[O] L_new} (hι : Function.Injective ι)
    {e_old : QuotSMulTop ϖ (L_old × L_old) → Loc₁} (he_old : Function.Injective e_old)
    (j_new : QuotSMulTop ϖ L_new → Loc₂)
    (hcompat : ∀ q : QuotSMulTop ϖ (L_old × L_old),
      j_new (QuotSMulTop.map ϖ ι q) =
        IsLocalizedModule.map S₀ f₁ f₂ (gamma1HeckeDegeneracyMap N ℓ hcop hT_inf hT_swap)
          (e_old q))
    (S_pair : SplitHeckePair O T O T_new)
    (hAnn : (S_pair.rightPureIdeal : Submodule T_new T_new).annihilator = ⊥)
    {pairing : L_new →ₗ[O] L_new →ₗ[O] O} (hbij : Function.Bijective pairing)
    (hadj : ∀ (t : T) (x y : L_new), pairing (t • x) y = pairing x (t • y))
    (h_new : ∀ (t : T) (y : L_new), S_pair.projRight t = 0 → t • y ∈ LinearMap.range ι)
    {v₀ : L_old × L_old} (hv₀ : (Submodule.Quotient.mk v₀ : QuotSMulTop ϖ (L_old × L_old)) ≠ 0)
    (heig : ∀ t : T, t • ι v₀ = S_pair.projLeft t • ι v₀)
    (h_pair_old : ∀ x : L_old × L_old, pairing (ι v₀) (ι x) ∈ Ideal.span {ϖ}) :
    S_pair.toAugmentedAlgebra.etaIdeal =
        Ideal.span {S_pair.projLeft (G.dualGen S_pair.toAugmentedAlgebra)} ∧
      ϖ ∣ S_pair.projLeft (G.dualGen S_pair.toAugmentedAlgebra) := by
  have hbridge := ihara_level_raising_congruence_bridge hℓ hcop hϖ S₀
    hT_std hT_conj hT_inf hT_swap f₁ f₂ hηS hann hι he_old j_new hcompat S_pair hAnn hbij hadj
    h_new hv₀ heig h_pair_old
  exact ⟨G.gorenstein_dual_generator_eta S_pair.toAugmentedAlgebra,
    gorenstein_level_raising_dvd_dualGen hϖ G S_pair hAnn hbij hadj hbridge.1 h_new hv₀ heig
      h_pair_old⟩

private theorem padic_bridge_witness_of_cocycle
    (p N ℓ : ℕ) [Fact (Nat.Prime p)] (hℓ : Nat.Prime ℓ) (hcop : Nat.Coprime N ℓ)
    (hann : ∀ z : CohomologyH1 ℤ_[p] ↥(Gamma1ZInv N ℓ)
      (TrivialActionModule (QuotSMulTop (p : ℤ_[p]) ℤ_[p])), z = 0)
    (c₀ : OneCocycle ℤ_[p] ↥(CongruenceSubgroup.Gamma1 N)
      (TrivialActionModule (QuotSMulTop (p : ℤ_[p]) ℤ_[p])))
    (hc₀_T : (c₀ (modularTInGamma1 N)).val = Submodule.Quotient.mk (1 : ℤ_[p])) :
    let ϖ : ℤ_[p] := (p : ℤ_[p])
    let S_pair := congruenceHeckePair ℤ_[p] ϖ
    ∃ G : SymmetricGorensteinAlgebra ℤ_[p] (congruenceSubalgebra ℤ_[p] ϖ),
      S_pair.toAugmentedAlgebra.etaIdeal =
          Ideal.span {S_pair.projLeft (G.dualGen S_pair.toAugmentedAlgebra)} ∧
        ϖ ∣ S_pair.projLeft (G.dualGen S_pair.toAugmentedAlgebra) ∧
        Nontrivial S_pair.toAugmentedAlgebra.CongruenceQuotient ∧
        Nontrivial (ℤ_[p] ⧸ S_pair.rightPureIdeal) ∧
        ¬ Function.Surjective S_pair.prodHom := by
  intro ϖ S_pair
  have hϖ : Irreducible ϖ := PadicInt.irreducible_p
  let G := congruenceGorensteinAlgebra ℤ_[p] hϖ.ne_zero
  let M_p := TrivialActionModule (QuotSMulTop ϖ ℤ_[p])
  let Tp := congruenceSubalgebra ℤ_[p] ϖ
  let e := congruenceLinearEquiv ℤ_[p] hϖ.ne_zero
  let _ : Module.Finite ℤ_[p] Tp := Module.Finite.equiv e
  let _ : Module.Free ℤ_[p] Tp := Module.Free.of_equiv e
  let e₂ : Tp := e (0, 1)
  have he₂_coe : (e₂ : ℤ_[p] × ℤ_[p]) = (ϖ, 0) := by
    change ((congruenceLinearEquiv ℤ_[p] hϖ.ne_zero (0, 1) : Tp) : ℤ_[p] × ℤ_[p]) = (ϖ, 0)
    rw [congruenceLinearEquiv_apply_coe]
    exact Prod.ext (by ring) rfl
  let α1 : ℤ_[p] →ₗ[ℤ_[p]] Tp := LinearMap.toSpanSingleton ℤ_[p] Tp e₂
  let r1 : Tp →ₗ[ℤ_[p]] ℤ_[p] := (LinearMap.snd ℤ_[p] ℤ_[p] ℤ_[p]).comp e.symm.toLinearMap
  let ι : ℤ_[p] × ℤ_[p] →ₗ[ℤ_[p]] Tp × Tp := α1.prodMap α1
  let ret : Tp × Tp →ₗ[ℤ_[p]] ℤ_[p] × ℤ_[p] := r1.prodMap r1
  have hr1α1 : ∀ u : ℤ_[p], r1 (α1 u) = u := fun u => by
    change (e.symm (u • e (0, 1))).2 = u
    rw [map_smul, LinearEquiv.symm_apply_apply]
    simp
  have hret : ret ∘ₗ ι = LinearMap.id :=
    LinearMap.ext fun uv => Prod.ext (hr1α1 uv.1) (hr1α1 uv.2)
  have hι : Function.Injective ι := fun u v huv => by
    have h := congrArg ret huv
    rwa [← LinearMap.comp_apply, ← LinearMap.comp_apply, hret, LinearMap.id_apply,
      LinearMap.id_apply] at h
  let S₀ : Submonoid ℤ_[p] := Submonoid.powers (1 : ℤ_[p])
  let f₁ : CohomologyH1 ℤ_[p] ↥(CongruenceSubgroup.Gamma1 N) M_p ×
      CohomologyH1 ℤ_[p] ↥(CongruenceSubgroup.Gamma1 N) M_p →ₗ[ℤ_[p]] _ := LinearMap.id
  let f₂ :
      CohomologyH1 ℤ_[p] ↥(CongruenceSubgroup.Gamma1 N ⊓ CongruenceSubgroup.Gamma0 ℓ) M_p →ₗ[ℤ_[p]]
        _ := LinearMap.id
  let _ : IsLocalizedModule S₀ f₁ := isLocalizedModule_powers_one_id ℤ_[p] _
  let _ : IsLocalizedModule S₀ f₂ := isLocalizedModule_powers_one_id ℤ_[p] _
  let e_old := padicEmbedOld p N c₀
  have he_old : Function.Injective e_old := padicEmbedOld_injective p N c₀ hc₀_T
  let degMap := gamma1HeckeDegeneracyMap (R := ℤ_[p]) (M := M_p) (T := ℤ_[p]) N ℓ hcop
    (fun t x => (resH1 (gamma1InfIncl N ℓ)).map_smul t x)
    (fun t x => (resH1 (gamma1SwapHom N ℓ hcop)).map_smul t x)
  let locDeg := IsLocalizedModule.map S₀ f₁ f₂ degMap
  let j_new : QuotSMulTop ϖ (Tp × Tp) → _ := fun q => locDeg (e_old (QuotSMulTop.map ϖ ret q))
  have hcompat : ∀ q : QuotSMulTop ϖ (ℤ_[p] × ℤ_[p]),
      j_new (QuotSMulTop.map ϖ ι q) = locDeg (e_old q) := by
    intro q
    change locDeg (e_old ((QuotSMulTop.map ϖ ret ∘ₗ QuotSMulTop.map ϖ ι) q)) = locDeg (e_old q)
    rw [← QuotSMulTop.map_comp, hret, QuotSMulTop.map_id, LinearMap.id_apply]
  have hAnn := annihilator_rightPureIdeal_congruenceHeckePair ℤ_[p] hϖ.ne_zero
  have hbij := bijective_orthSumLinearPairing G.bijective_pairing
  have hadj : ∀ (t : Tp) (x y : Tp × Tp),
      orthSumLinearPairing G.pairing (t • x) y = orthSumLinearPairing G.pairing x (t • y) := by
    intro t x y
    simp only [orthSumLinearPairing_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [G.pairing_mul_left, G.pairing_mul_left]
  have h_new : ∀ (t : Tp) (y : Tp × Tp), S_pair.projRight t = 0 → t • y ∈ LinearMap.range ι := by
    intro t y htR
    have ht2 : t.1.2 = 0 := by simpa only [S_pair, congruenceHeckePair_projRight] using htR
    obtain ⟨u, hu⟩ := (mem_congruenceSubalgebra_iff t.1).mp t.2
    rw [ht2, sub_zero] at hu
    have hmul_coord : ∀ z : Tp, (u * z.1.1) • e₂ = t * z := fun z => by
      apply Subtype.ext
      change (u * z.1.1) • (e₂ : ℤ_[p] × ℤ_[p]) = (t : ℤ_[p] × ℤ_[p]) * (z : ℤ_[p] × ℤ_[p])
      rw [he₂_coe]
      refine Prod.ext ?_ ?_
      · change (u * z.1.1) * ϖ = t.1.1 * z.1.1
        rw [hu]
        ring
      · change (u * z.1.1) * 0 = t.1.2 * z.1.2
        rw [ht2, mul_zero, zero_mul]
    exact ⟨(u * y.1.1.1, u * y.2.1.1), Prod.ext (hmul_coord y.1) (hmul_coord y.2)⟩
  have hv₀ :
      (Submodule.Quotient.mk ((1 : ℤ_[p]), (0 : ℤ_[p])) : QuotSMulTop ϖ (ℤ_[p] × ℤ_[p])) ≠ 0 := by
    intro h0
    obtain ⟨⟨a, _⟩, ha⟩ := (mk_quotSMulTop_zero_iff ϖ ((1 : ℤ_[p]), (0 : ℤ_[p]))).mp h0
    have ha1 : ϖ * a = 1 := congrArg Prod.fst ha
    exact hϖ.not_isUnit (isUnit_of_dvd_one ⟨a, ha1.symm⟩)
  have heig : ∀ t : Tp, t • ι (1, 0) = S_pair.projLeft t • ι (1, 0) := by
    intro t
    have hproj : S_pair.projLeft t = t.1.1 := congruenceHeckePair_projLeft t
    rw [hproj]
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · change (t : ℤ_[p] × ℤ_[p]) * ((1 : ℤ_[p]) • (e₂ : ℤ_[p] × ℤ_[p])) =
        t.1.1 • ((1 : ℤ_[p]) • (e₂ : ℤ_[p] × ℤ_[p]))
      rw [one_smul, he₂_coe]
      exact Prod.ext rfl (by simp)
    · change (t : ℤ_[p] × ℤ_[p]) * ((0 : ℤ_[p]) • (e₂ : ℤ_[p] × ℤ_[p])) =
        t.1.1 • ((0 : ℤ_[p]) • (e₂ : ℤ_[p] × ℤ_[p]))
      rw [zero_smul, mul_zero, smul_zero]
  have h_pair_old : ∀ x : ℤ_[p] × ℤ_[p],
      orthSumLinearPairing G.pairing (ι (1, 0)) (ι x) ∈ Ideal.span {ϖ} := by
    intro x
    have he₂_eq : e₂ = G.dualGen (congruenceAugmentedAlgebra ℤ_[p] ϖ) := by
      rw [dualGen_congruenceGorensteinAlgebra ℤ_[p] hϖ.ne_zero]
      exact Subtype.ext he₂_coe
    have hval : orthSumLinearPairing G.pairing (ι (1, 0)) (ι x) = ϖ * x.1 := by
      change G.pairing ((1 : ℤ_[p]) • e₂) (x.1 • e₂) +
          G.pairing ((0 : ℤ_[p]) • e₂) (x.2 • e₂) = ϖ * x.1
      rw [one_smul, zero_smul, map_zero, LinearMap.zero_apply, add_zero, map_smul, smul_eq_mul,
        he₂_eq, G.pairing_dualGen, congruenceAugmentedAlgebra_aug, ← he₂_eq, he₂_coe]
      ring
    rw [hval, Ideal.mem_span_singleton]
    exact dvd_mul_right ϖ x.1
  have hbr := ihara_level_raising_congruence_bridge hℓ hcop hϖ S₀
    (fun t z => (resH1 (gamma1StdEmb N ℓ)).map_smul t z)
    (fun t z => (resH1 (gamma1ConjEmb N ℓ)).map_smul t z)
    (fun t x => (resH1 (gamma1InfIncl N ℓ)).map_smul t x)
    (fun t x => (resH1 (gamma1SwapHom N ℓ hcop)).map_smul t x)
    f₁ f₂ (Submonoid.mem_powers (1 : ℤ_[p])) (fun z => by rw [one_smul, hann z])
    hι he_old j_new hcompat S_pair hAnn hbij hadj h_new hv₀ heig h_pair_old
  have hgor := ihara_gorenstein_eta_divisibility_bridge hℓ hcop hϖ G S₀
    (fun t z => (resH1 (gamma1StdEmb N ℓ)).map_smul t z)
    (fun t z => (resH1 (gamma1ConjEmb N ℓ)).map_smul t z)
    (fun t x => (resH1 (gamma1InfIncl N ℓ)).map_smul t x)
    (fun t x => (resH1 (gamma1SwapHom N ℓ hcop)).map_smul t x)
    f₁ f₂ (Submonoid.mem_powers (1 : ℤ_[p])) (fun z => by rw [one_smul, hann z])
    hι he_old j_new hcompat S_pair hAnn hbij hadj h_new hv₀ heig h_pair_old
  exact ⟨G, hgor.1, hgor.2, hbr.2.2.2.2.1, hbr.2.2.2.2.2.1, hbr.2.2.2.2.2.2⟩

/-- **Simultaneous `PadicInt 2` (`ℤ_[2]`) End-to-End Bridge Witness**:
inhabits all hypotheses of `ihara_level_raising_congruence_bridge` and
`ihara_gorenstein_eta_divisibility_bridge` simultaneously over `ℤ_[2]` at `(N, ℓ) = (3, 2)`. -/
theorem padicTwo_ihara_congruence_bridge_witness :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let ϖ : ℤ_[2] := (2 : ℤ_[2])
    let S_pair := congruenceHeckePair ℤ_[2] ϖ
    ∃ G : SymmetricGorensteinAlgebra ℤ_[2] (congruenceSubalgebra ℤ_[2] ϖ),
      S_pair.toAugmentedAlgebra.etaIdeal =
          Ideal.span {S_pair.projLeft (G.dualGen S_pair.toAugmentedAlgebra)} ∧
        ϖ ∣ S_pair.projLeft (G.dualGen S_pair.toAugmentedAlgebra) ∧
        Nontrivial S_pair.toAugmentedAlgebra.CongruenceQuotient ∧
        Nontrivial (ℤ_[2] ⧸ S_pair.rightPureIdeal) ∧
        ¬ Function.Surjective S_pair.prodHom := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let ϖ : ℤ_[2] := (2 : ℤ_[2])
  have hann :
      ∀ z : CohomologyH1 ℤ_[2] ↥(Gamma1ZInv 3 2) (TrivialActionModule (QuotSMulTop ϖ ℤ_[2])),
        z = 0 := by
    intro z
    have h9 := nine_smul_cohomologyH1_gamma1ZInv_three_two_eq_zero z
    have h8 : (8 : ℕ) • z = 0 := by
      obtain ⟨c, rfl⟩ := mkH1_surjective z
      rw [← map_nsmul]
      suffices hc8 : (8 : ℕ) • c = 0 by rw [hc8, map_zero]
      refine OneCocycle.ext fun g => TrivialActionModule.ext ?_
      obtain ⟨u, hu⟩ := Submodule.Quotient.mk_surjective _ (c g).val
      change (8 : ℕ) • (c g).val = 0
      rw [← hu]
      change Submodule.Quotient.mk ((8 : ℕ) • u) = 0
      rw [mk_quotSMulTop_zero_iff]
      refine ⟨(4 : ℤ_[2]) * u, ?_⟩
      change ϖ * ((4 : ℤ_[2]) * u) = (8 : ℤ_[2]) * u
      dsimp only [ϖ]
      ring
    calc
      z = (9 : ℕ) • z - (8 : ℕ) • z := by abel
      _ = 0 := by rw [h9, h8, sub_zero]
  let c₂ := padicLiftCocycle 2 (resCocycle (CongruenceSubgroup.Gamma1 3).subtype sl2ModTwoCocycle)
  have hc₂_T : (c₂ (modularTInGamma1 3)).val = Submodule.Quotient.mk (1 : ℤ_[2]) := by
    rw [padicLiftCocycle_apply_val, resCocycle_apply, Subgroup.coe_subtype, coe_modularTInGamma1,
      sl2ModTwoCocycle_apply_T, zmodToQuotPadic_apply, ZMod.val_one, Nat.cast_one]
  exact padic_bridge_witness_of_cocycle 2 3 2 Nat.prime_two (by decide) hann c₂ hc₂_T

/-- **Simultaneous `PadicInt 3` (`ℤ_[3]`) End-to-End Bridge Witness**:
inhabits all hypotheses of `ihara_level_raising_congruence_bridge` and
`ihara_gorenstein_eta_divisibility_bridge` simultaneously over `ℤ_[3]` at `(N, ℓ) = (5, 3)`. -/
theorem padicThree_ihara_congruence_bridge_witness :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let ϖ : ℤ_[3] := (3 : ℤ_[3])
    let S_pair := congruenceHeckePair ℤ_[3] ϖ
    ∃ G : SymmetricGorensteinAlgebra ℤ_[3] (congruenceSubalgebra ℤ_[3] ϖ),
      S_pair.toAugmentedAlgebra.etaIdeal =
          Ideal.span {S_pair.projLeft (G.dualGen S_pair.toAugmentedAlgebra)} ∧
        ϖ ∣ S_pair.projLeft (G.dualGen S_pair.toAugmentedAlgebra) ∧
        Nontrivial S_pair.toAugmentedAlgebra.CongruenceQuotient ∧
        Nontrivial (ℤ_[3] ⧸ S_pair.rightPureIdeal) ∧
        ¬ Function.Surjective S_pair.prodHom := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let ϖ : ℤ_[3] := (3 : ℤ_[3])
  have hann :
      ∀ z : CohomologyH1 ℤ_[3] ↥(Gamma1ZInv 5 3) (TrivialActionModule (QuotSMulTop ϖ ℤ_[3])),
        z = 0 := by
    intro z
    have h20 := twenty_smul_cohomologyH1_gamma1ZInv_five_three_eq_zero z
    have h21 : (21 : ℕ) • z = 0 := by
      obtain ⟨c, rfl⟩ := mkH1_surjective z
      rw [← map_nsmul]
      suffices hc21 : (21 : ℕ) • c = 0 by rw [hc21, map_zero]
      refine OneCocycle.ext fun g => TrivialActionModule.ext ?_
      obtain ⟨u, hu⟩ := Submodule.Quotient.mk_surjective _ (c g).val
      change (21 : ℕ) • (c g).val = 0
      rw [← hu]
      change Submodule.Quotient.mk ((21 : ℕ) • u) = 0
      rw [mk_quotSMulTop_zero_iff]
      refine ⟨(7 : ℤ_[3]) * u, ?_⟩
      change ϖ * ((7 : ℤ_[3]) * u) = (21 : ℤ_[3]) * u
      dsimp only [ϖ]
      ring
    calc
      z = (21 : ℕ) • z - (20 : ℕ) • z := by abel
      _ = 0 := by rw [h21, h20, sub_zero]
  let c₃ :=
    padicLiftCocycle 3 (resCocycle (CongruenceSubgroup.Gamma1 5).subtype sl2ModThreeCocycle)
  have hc₃_T : (c₃ (modularTInGamma1 5)).val = Submodule.Quotient.mk (1 : ℤ_[3]) := by
    rw [padicLiftCocycle_apply_val, resCocycle_apply, Subgroup.coe_subtype, coe_modularTInGamma1,
      sl2ModThreeCocycle_apply_T, zmodToQuotPadic_apply, ZMod.val_one, Nat.cast_one]
  exact padic_bridge_witness_of_cocycle 3 5 3 Nat.prime_three (by decide) hann c₃ hc₃_T

end RibetWilesBridge

end ModularityLifting.IharaCongruence
