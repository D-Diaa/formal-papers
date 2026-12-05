module

public import PaperLib.NumberTheory.ModularityLifting.AdequateSubgroup.TraceZeroPairing
public import PaperLib.NumberTheory.ModularityLifting.AdequateSubgroup.ThorneAdequacy
public import PaperLib.NumberTheory.ModularityLifting.AdequateSubgroup.RegularSemisimpleProjector
public import PaperLib.NumberTheory.ModularityLifting.AdequateSubgroup.SelmerAnnihilation

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Thorne Adequate Subgroups and Taylor–Wiles Auxiliary Prime Supply

Under standard Lean axioms, this headline synthesis module unifies the four foundational pillars of
Thorne's theory of adequate subgroups of $\mathrm{GL}_n(k)$ and the Taylor–Wiles auxiliary-prime
selection mechanism (`TraceZeroPairing`, `ThorneAdequacy`, `RegularSemisimpleProjector`, and
`SelmerAnnihilation`):

1. **Unified Adjoint Splitting, Self-Duality, and Mazur $(H_4)$ Deformation Rigidity**
   (Mazur 1989, §1.2, and Thorne 2012, §2): equivariant module and degree-one cohomology bridges
   between `ThorneAdequacy.AdZeroHMod`, `TraceZeroPairing.traceZeroSubmodule`, and
   `GaloisDeformation.tracelessAdjointSubmodule`, scalar-traceless splitting on `AdjointModule ρ₀`,
   contragredient self-duality, vanishing of $H^0$/$H^1$, irreducibility on $k^n$, and Mazur's
   Condition $(H_4)$ on `GaloisDeformation.deformationFunctor ρ₀`.
2. **Inflation–Restriction and Thorne's Spectral Projector Frobenius Avoidance Chain**
   (Thorne 2012, Proposition 2.5 and Lemma 2.7): rank-one `eigenProjector` avoidance for spanning
   families of split regular semisimple matrices, injectivity of restriction along
   $1 \to N \to G \to G/N \to 1$, automatic vanishing of quotient cohomology $H^1(G/\ker\rho_0, -)$
   from `IsThorneAdequate k ρ₀.range`, and Thorne's coset-shift selector producing $\gamma \in G_1$
   with prescribed residual image and non-vanishing spectral trace $\mathrm{tr}(e \cdot c(\gamma))$.
3. **End-to-End Taylor–Wiles Level-$N$ Auxiliary Prime Supply and Balanced Tangent Rank**
   (Wiles 1995, Prop. 1.2, Taylor–Wiles 1995, Diamond 1997, §2, and Thorne 2012, Prop. 4.4):
   Frobenius–Chebotarev realization bridge to `AdmitsLevelAuxiliaryPlace`, simultaneous deformation
   rigidity and level-$N$ dual Selmer annihilation (`|Q_N| = r`), Poitou–Tate / Greenberg–Wiles
   level-independent primal tangent rank `finrank S(L^{Q_N}) = finrank S(L)` across an indexed
   level family `Q : ℕ → Finset V`, and the converse sharpness lower bound for `|Q| < r`.
4. **Unconditional Arithmetic Master Witnesses and Unified Sharpness Suite**: end-to-end rank-$2$
   non-abelian dihedral $D_8(\mathbb{F}_5)$ and $D_8(\mathbb{Q})$ master witnesses, strict
   separation between `HasScalarCentralizer` / $(H_4)$ and `IsThorneAdequate` on $B_2(k)$, and
   unified sharpness witnesses for $p \mid n$ trace degeneracy, Borel/unipotent inadequacy, and
   unipotent shear `shearTwo` projector failure.

## Main declarations

* `adZeroHModLinearEquivTraceZero`, `adZeroHModEquivTracelessSubtype`, `scalarAdjointSubmodule`,
  `isCompl_scalarAdjointSubmodule_tracelessAdjointSubmodule`, `adZeroHModSelfDualEquiv`,
  `equivariantCocycleLinearMap`, `equivariantH1LinearMap`, `firstCohomologyEquivOfLinearEquiv`,
  `firstCohomologyAdZeroLinearEquiv`: equivariant adjoint and first-cohomology bridges.
* `thorneAdequate_selfDuality_and_mazurRigidity`,
  `thorneAdequate_range_selfDuality_and_mazurRigidity`,
  `coprimeOrder_thorneAdequate_and_mazurRigidity`: unified Thorne adequacy, $\mathfrak{sl}_n(k)$
  self-duality, $H^0$/$H^1$ vanishing, irreducibility, and Mazur $(H_4)$ deformation rigidity.
* `sum_smul_eigenProjector_eq`, `exists_eigenProjector_trace_mul_ne_zero`,
  `exists_spectralIdempotent_trace_mul_traceZero_cocycle_ne_zero`,
  `exists_eigenProjector_trace_mul_cocycle_ne_zero`, `quotientKerAdjointH1LinearEquiv`,
  `quotientKerTracelessAdjointH1LinearEquiv`, `thorneAdequate_frobenius_coset_avoidance`,
  `thorneAdequate_semisimpleCarrier_frobenius_avoidance`: inflation–restriction and spectral
  projector Frobenius avoidance chain.
* `admitsLevelAuxiliaryPlace_of_frobenius_realization`,
  `taylorWiles_level_supply_le_finrank_of_isThorneAdequate`,
  `taylorWiles_level_supply_and_balanced_tangent_of_isThorneAdequate`,
  `exists_level_taylorWiles_prime_family`, `exists_level_taylorWiles_prime_family_primal_eq_bot`,
  `taylorWiles_balanced_tangent_of_exact_poitouTate`: end-to-end Taylor–Wiles level-$N$ prime
  supply, balanced tangent rank, and sharpness lower bound.
* `frobModFiveProjector`, `dihedralEight_zmod_five_endToEnd_witness`,
  `dihedralEight_rat_endToEnd_witness`, `hasScalarCentralizer_borelTwoSubgroup`,
  `borelTwoSubgroup_h4_yet_not_isThorneAdequate`, `not_hasScalarCentralizer_unipotentTwoSubgroup`,
  `sharpness_unipotent_shear`, `sharpness_traceBilin_and_adequacy`: unconditional rank-$2$
  arithmetic witnesses and sharpness suite.

## References

* J. Thorne, *On the automorphy of $l$-adic Galois representations with small residual image*,
  J. Inst. Math. Jussieu 11 (2012), no. 4, 855--920.
* A. Wiles, *Modular elliptic curves and Fermat's Last Theorem*, Ann. of Math. (2) 141 (1995),
  no. 3, 443--551.
* R. Taylor and A. Wiles, *Ring-theoretic properties of certain Hecke algebras*, Ann. of Math. (2)
  141 (1995), no. 3, 553--572.
* F. Diamond, *The Taylor--Wiles construction and multiplicity one*, Invent. Math. 128 (1997),
  no. 2, 379--391.
* B. Mazur, *Deforming Galois representations*, in Galois Groups over $\mathbb{Q}$, Math. Sci. Res.
  Inst. Publ., vol. 16, Springer, New York, 1989, 385--437.
-/

@[expose] public section

open scoped Matrix
open Matrix (GeneralLinearGroup)
open NumberTheory GaloisDeformation
open TauCeti.Deformation (PreservesSurjectivePullbacks SatisfiesH4)

namespace NumberTheory.ModularityLifting.AdequateSubgroupSupply

/-! ### 1. Unified Adjoint Splitting, Self-Duality, and Mazur $(H_4)$ Deformation Rigidity -/

section AdjointBridges
/-- Canonical $k$-linear isomorphism identifying `ThorneAdequacy.AdZeroHMod k n H` with
`TraceZeroPairing.traceZeroSubmodule k n`. -/
def adZeroHModLinearEquivTraceZero (k : Type*) [CommRing k] (n : ℕ)
    (H : Subgroup (GeneralLinearGroup (Fin n) k)) :
    ThorneAdequacy.AdZeroHMod k n H ≃ₗ[k] TraceZeroPairing.traceZeroSubmodule k n where
  toFun x := ⟨x.val, TraceZeroPairing.mem_traceZeroSubmodule_iff.mpr x.trace_eq_zero⟩
  map_add' x y := Subtype.ext (ThorneAdequacy.AdZeroHMod.val_add x y)
  map_smul' c x := Subtype.ext (ThorneAdequacy.AdZeroHMod.val_smul c x)
  invFun X := ⟨X.1, TraceZeroPairing.mem_traceZeroSubmodule_iff.mp X.2⟩
  left_inv _ := ThorneAdequacy.AdZeroHMod.ext rfl
  right_inv _ := Subtype.ext rfl

/-- Underlying matrix of `adZeroHModLinearEquivTraceZero k n H x`. -/
@[simp] theorem coe_adZeroHModLinearEquivTraceZero_apply {k : Type*} [CommRing k] {n : ℕ}
    (H : Subgroup (GeneralLinearGroup (Fin n) k)) (x : ThorneAdequacy.AdZeroHMod k n H) :
    (adZeroHModLinearEquivTraceZero k n H x : Matrix (Fin n) (Fin n) k) = x.val := rfl

/-- Underlying matrix of `(adZeroHModLinearEquivTraceZero k n H).symm X`. -/
@[simp] theorem val_adZeroHModLinearEquivTraceZero_symm_apply {k : Type*} [CommRing k] {n : ℕ}
    (H : Subgroup (GeneralLinearGroup (Fin n) k)) (X : TraceZeroPairing.traceZeroSubmodule k n) :
    ((adZeroHModLinearEquivTraceZero k n H).symm X).val = X.1 := rfl

/-- $H$-equivariance of `adZeroHModLinearEquivTraceZero` intertwining subgroup conjugation with
`TraceZeroPairing.traceZeroConjLinearEquiv`. -/
theorem adZeroHModLinearEquivTraceZero_smul {k : Type*} [CommRing k] {n : ℕ}
    (H : Subgroup (GeneralLinearGroup (Fin n) k)) (h : H) (x : ThorneAdequacy.AdZeroHMod k n H) :
    adZeroHModLinearEquivTraceZero k n H (h • x) =
      TraceZeroPairing.traceZeroConjLinearEquiv h.1 (adZeroHModLinearEquivTraceZero k n H x) := by
  apply Subtype.ext
  rw [coe_adZeroHModLinearEquivTraceZero_apply,
    TraceZeroPairing.coe_traceZeroConjLinearEquiv_apply,
    coe_adZeroHModLinearEquivTraceZero_apply, ThorneAdequacy.AdZeroHMod.val_conj_smul,
    TraceZeroPairing.conjAct_def]

/-- Canonical $k$-linear isomorphism identifying `ThorneAdequacy.AdZeroHMod k n H` with
`tracelessAdjointSubmodule H.subtype`. -/
def adZeroHModEquivTracelessSubtype (k : Type*) [CommRing k] {n : ℕ}
    (H : Subgroup (GeneralLinearGroup (Fin n) k)) :
    ThorneAdequacy.AdZeroHMod k n H ≃ₗ[k] tracelessAdjointSubmodule H.subtype :=
  (adZeroHModLinearEquivTraceZero k n H).trans
    (TraceZeroPairing.tracelessAdjointLinearEquiv H.subtype).symm

/-- Underlying matrix of `adZeroHModEquivTracelessSubtype k H x`. -/
@[simp] theorem toMatrix_adZeroHModEquivTracelessSubtype_apply {k : Type*} [CommRing k] {n : ℕ}
    (H : Subgroup (GeneralLinearGroup (Fin n) k)) (x : ThorneAdequacy.AdZeroHMod k n H) :
    ((adZeroHModEquivTracelessSubtype k H x).1).toMatrix = x.val := rfl

/-- Underlying matrix of `(adZeroHModEquivTracelessSubtype k H).symm y`. -/
@[simp] theorem val_adZeroHModEquivTracelessSubtype_symm_apply {k : Type*} [CommRing k] {n : ℕ}
    (H : Subgroup (GeneralLinearGroup (Fin n) k)) (y : tracelessAdjointSubmodule H.subtype) :
    ((adZeroHModEquivTracelessSubtype k H).symm y).val = y.1.toMatrix := rfl

/-- $H$-equivariance of `adZeroHModEquivTracelessSubtype` intertwining subgroup conjugation. -/
theorem adZeroHModEquivTracelessSubtype_smul {k : Type*} [CommRing k] {n : ℕ}
    (H : Subgroup (GeneralLinearGroup (Fin n) k)) (h : H) (x : ThorneAdequacy.AdZeroHMod k n H) :
    adZeroHModEquivTracelessSubtype k H (h • x) = h • adZeroHModEquivTracelessSubtype k H x := by
  apply Subtype.ext
  apply AdjointModule.ext
  change (adZeroHModEquivTracelessSubtype k H (h • x)).1.toMatrix =
    (h • (adZeroHModEquivTracelessSubtype k H x).1).toMatrix
  rw [toMatrix_adZeroHModEquivTracelessSubtype_apply, ThorneAdequacy.AdZeroHMod.val_conj_smul,
    AdjointModule.smul_toMatrix, toMatrix_adZeroHModEquivTracelessSubtype_apply]
  rfl

/-- The scalar $R$-submodule $R \cdot I_n$ inside `AdjointModule ρ₀`. -/
def scalarAdjointSubmodule {R : Type*} [CommRing R] {G : Type*} [Monoid G] {n : ℕ}
    (ρ₀ : G →* GeneralLinearGroup (Fin n) R) : Submodule R (AdjointModule ρ₀) :=
  (TraceZeroPairing.scalarMatrixSubmodule R n).comap
    (TraceZeroPairing.adjointModuleLinearEquiv ρ₀).toLinearMap

/-- Membership in `scalarAdjointSubmodule ρ₀` agrees with membership of `x.toMatrix` in
`TraceZeroPairing.scalarMatrixSubmodule R n`. -/
@[simp] theorem mem_scalarAdjointSubmodule_iff {R : Type*} [CommRing R] {G : Type*} [Monoid G]
    {n : ℕ} {ρ₀ : G →* GeneralLinearGroup (Fin n) R} {x : AdjointModule ρ₀} :
    x ∈ scalarAdjointSubmodule ρ₀ ↔ x.toMatrix ∈ TraceZeroPairing.scalarMatrixSubmodule R n :=
  Iff.rfl
end AdjointBridges

section SplittingDualityAndCohomology
/-- Vector-space dimension $\dim_k \mathrm{ad}^0_n(k) = n^2 - 1$ of `ThorneAdequacy.AdZeroHMod`
over any field $k$ for $n \ge 1$. -/
theorem finrank_adZeroHMod {k : Type*} [Field k] {n : ℕ} (hn : 1 ≤ n)
    (H : Subgroup (GeneralLinearGroup (Fin n) k)) :
    Module.finrank k (ThorneAdequacy.AdZeroHMod k n H) = n ^ 2 - 1 := by
  rw [LinearEquiv.finrank_eq (adZeroHModLinearEquivTraceZero k n H)]
  exact TraceZeroPairing.finrank_traceZeroSubmodule k hn

/-- Vector-space dimension $\dim_k \mathrm{Ad}^0(\rho_0) = n^2 - 1$ of
`tracelessAdjointSubmodule ρ₀` over any field $k$ for $n \ge 1$. -/
theorem finrank_tracelessAdjointSubmodule {k G : Type*} [Field k] [Monoid G] {n : ℕ} (hn : 1 ≤ n)
    (ρ₀ : G →* GeneralLinearGroup (Fin n) k) :
    Module.finrank k (tracelessAdjointSubmodule ρ₀) = n ^ 2 - 1 := by
  rw [LinearEquiv.finrank_eq (TraceZeroPairing.tracelessAdjointLinearEquiv ρ₀)]
  exact TraceZeroPairing.finrank_traceZeroSubmodule k hn

/-- Internal direct-sum splitting $\mathrm{Ad}(\rho_0) = k \cdot I_n \oplus \mathrm{Ad}^0(\rho_0)$
on `AdjointModule ρ₀` whenever $(n : k) \neq 0$. -/
theorem isCompl_scalarAdjointSubmodule_tracelessAdjointSubmodule
    {k G : Type*} [Field k] [Monoid G] {n : ℕ} (hn : (n : k) ≠ 0)
    (ρ₀ : G →* GeneralLinearGroup (Fin n) k) :
    IsCompl (scalarAdjointSubmodule ρ₀) (tracelessAdjointSubmodule ρ₀) := by
  have hmat := TraceZeroPairing.isCompl_scalarMatrixSubmodule_traceZeroSubmodule hn
  refine ⟨disjoint_iff.mpr ?_, Submodule.codisjoint_iff_exists_add_eq.mpr fun x ↦ ?_⟩
  · rw [Submodule.eq_bot_iff]
    rintro x ⟨hscal, htr⟩
    have hmem : x.toMatrix ∈ TraceZeroPairing.scalarMatrixSubmodule k n ⊓
        TraceZeroPairing.traceZeroSubmodule k n :=
      ⟨mem_scalarAdjointSubmodule_iff.mp hscal,
        TraceZeroPairing.mem_tracelessAdjointSubmodule_iff_mem_traceZeroSubmodule.mp htr⟩
    rw [disjoint_iff.mp hmat.disjoint, Submodule.mem_bot] at hmem
    exact AdjointModule.ext hmem
  · obtain ⟨u, v, hu, hv, huv⟩ :=
      Submodule.codisjoint_iff_exists_add_eq.mp hmat.codisjoint x.toMatrix
    refine ⟨⟨u⟩, ⟨v⟩, hu,
      TraceZeroPairing.mem_tracelessAdjointSubmodule_iff_mem_traceZeroSubmodule.mpr hv, ?_⟩
    exact AdjointModule.ext huv

/-- Contragredient self-duality isomorphism $\mathrm{ad}^0_n(k) \simeq_k (\mathrm{ad}^0_n(k))^*$ on
`ThorneAdequacy.AdZeroHMod k n H` induced by `adZeroTraceBilin` whenever $(n : k) \neq 0$. -/
noncomputable def adZeroHModSelfDualEquiv {k : Type*} [Field k] {n : ℕ} (hn : (n : k) ≠ 0)
    (H : Subgroup (GeneralLinearGroup (Fin n) k)) :
    ThorneAdequacy.AdZeroHMod k n H ≃ₗ[k] Module.Dual k (ThorneAdequacy.AdZeroHMod k n H) :=
  (adZeroHModLinearEquivTraceZero k n H).trans <|
    (TraceZeroPairing.adZeroSelfDualEquiv k n hn).trans
      (adZeroHModLinearEquivTraceZero k n H).dualMap

/-- Explicit trace evaluation formula for `adZeroHModSelfDualEquiv`. -/
@[simp] theorem adZeroHModSelfDualEquiv_apply {k : Type*} [Field k] {n : ℕ} (hn : (n : k) ≠ 0)
    (H : Subgroup (GeneralLinearGroup (Fin n) k)) (x y : ThorneAdequacy.AdZeroHMod k n H) :
    adZeroHModSelfDualEquiv hn H x y = (x.val * y.val).trace := rfl

/-- Contragredient $H$-equivariance of `adZeroHModSelfDualEquiv`:
$\Phi(h \cdot x)(y) = \Phi(x)(h^{-1} \cdot y)$. -/
theorem adZeroHModSelfDualEquiv_smul_apply {k : Type*} [Field k] {n : ℕ} (hn : (n : k) ≠ 0)
    (H : Subgroup (GeneralLinearGroup (Fin n) k)) (h : H)
    (x y : ThorneAdequacy.AdZeroHMod k n H) :
    adZeroHModSelfDualEquiv hn H (h • x) y = adZeroHModSelfDualEquiv hn H x (h⁻¹ • y) := by
  have h1 := adZeroHModLinearEquivTraceZero_smul H h x
  have h2 := adZeroHModLinearEquivTraceZero_smul H h⁻¹ y
  have key := TraceZeroPairing.adZeroSelfDualEquiv_conjAct_apply hn h.1
    (adZeroHModLinearEquivTraceZero k n H x) (adZeroHModLinearEquivTraceZero k n H y)
  change TraceZeroPairing.adZeroSelfDualEquiv k n hn
      (adZeroHModLinearEquivTraceZero k n H (h • x)) (adZeroHModLinearEquivTraceZero k n H y) =
    TraceZeroPairing.adZeroSelfDualEquiv k n hn (adZeroHModLinearEquivTraceZero k n H x)
      (adZeroHModLinearEquivTraceZero k n H (h⁻¹ • y))
  rw [h1, h2]
  exact key
section EquivariantH1Transport
variable {R G₁ G₂ M₁ M₂ : Type*} [CommRing R] [Group G₁] [Group G₂]
  [AddCommGroup M₁] [Module R M₁] [DistribMulAction G₁ M₁] [SMulCommClass G₁ R M₁]
  [AddCommGroup M₂] [Module R M₂] [DistribMulAction G₂ M₂] [SMulCommClass G₂ R M₂]
/-- Pushforward of inhomogeneous $1$-cocycles along `eG : G₁ ≃* G₂` and an `eG`-equivariant linear
isomorphism `eM : M₁ ≃ₗ[R] M₂`. -/
def equivariantCocycleLinearMap (eG : G₁ ≃* G₂) (eM : M₁ ≃ₗ[R] M₂)
    (heq : ∀ (g : G₁) (m : M₁), eM (g • m) = eG g • eM m) :
    oneCocycleSubmodule R G₁ M₁ →ₗ[R] oneCocycleSubmodule R G₂ M₂ where
  toFun c := ⟨fun g₂ ↦ eM (c.1 (eG.symm g₂)), by
    rw [mem_oneCocycleSubmodule_iff, isOneCocycle_iff]
    intro a b
    have hc := isOneCocycle_iff.mp c.2 (eG.symm a) (eG.symm b)
    rw [← map_mul eG.symm a b] at hc
    rw [hc, map_add, heq, eG.apply_symm_apply]⟩
  map_add' c₁ c₂ := Subtype.ext <| funext fun _ ↦ map_add eM (c₁.1 _) (c₂.1 _)
  map_smul' r c := Subtype.ext <| funext fun _ ↦ map_smul eM r (c.1 _)

/-- Pushforward on `FirstCohomology` induced by `equivariantCocycleLinearMap`. -/
def equivariantH1LinearMap (eG : G₁ ≃* G₂) (eM : M₁ ≃ₗ[R] M₂)
    (heq : ∀ (g : G₁) (m : M₁), eM (g • m) = eG g • eM m) :
    FirstCohomology G₁ M₁ →ₗ[R] FirstCohomology G₂ M₂ :=
  Submodule.liftQ
    ((oneCoboundarySubmodule R G₁ M₁).comap (oneCocycleSubmodule R G₁ M₁).subtype)
    ((firstCohomologyLinearMk R G₂ M₂).comp (equivariantCocycleLinearMap eG eM heq))
    (fun c hc ↦ by
      rw [Submodule.mem_comap, mem_oneCoboundarySubmodule_iff] at hc
      rcases hc with ⟨m, hm⟩
      rw [LinearMap.mem_ker, LinearMap.comp_apply, firstCohomologyLinearMk_apply,
        firstCohomologyMk_eq_zero_iff_exists]
      refine ⟨eM m, fun g₂ ↦ ?_⟩
      have hmg := congrFun hm (eG.symm g₂)
      rw [principalOneCoboundary_apply] at hmg
      change eG.symm g₂ • m - m = c.1 (eG.symm g₂) at hmg
      change eM (c.1 (eG.symm g₂)) = g₂ • eM m - eM m
      rw [← hmg, map_sub, heq, eG.apply_symm_apply])

/-- Transport of `FirstCohomology` as an $R$-linear isomorphism along `eG : G₁ ≃* G₂` and an
`eG`-equivariant linear isomorphism `eM : M₁ ≃ₗ[R] M₂`. -/
def firstCohomologyEquivOfLinearEquiv (eG : G₁ ≃* G₂) (eM : M₁ ≃ₗ[R] M₂)
    (heq : ∀ (g : G₁) (m : M₁), eM (g • m) = eG g • eM m) :
    FirstCohomology G₁ M₁ ≃ₗ[R] FirstCohomology G₂ M₂ := by
  have heqSymm : ∀ (g₂ : G₂) (m₂ : M₂), eM.symm (g₂ • m₂) = eG.symm g₂ • eM.symm m₂ := by
    intro g₂ m₂
    apply eM.injective
    rw [eM.apply_symm_apply, heq, eG.apply_symm_apply, eM.apply_symm_apply]
  exact
    { equivariantH1LinearMap eG eM heq with
      invFun := equivariantH1LinearMap eG.symm eM.symm heqSymm
      left_inv := fun x ↦ by
        obtain ⟨c, rfl⟩ := firstCohomologyLinearMk_surjective (R := R) x
        change firstCohomologyLinearMk R G₁ M₁ _ = firstCohomologyLinearMk R G₁ M₁ c
        congr 1
        apply Subtype.ext
        funext g₁
        change eM.symm (eM (c.1 (eG.symm (eG g₁)))) = c.1 g₁
        rw [eG.symm_apply_apply, eM.symm_apply_apply]
      right_inv := fun y ↦ by
        obtain ⟨c, rfl⟩ := firstCohomologyLinearMk_surjective (R := R) y
        change firstCohomologyLinearMk R G₂ M₂ _ = firstCohomologyLinearMk R G₂ M₂ c
        congr 1
        apply Subtype.ext
        funext g₂
        change eM (eM.symm (c.1 (eG (eG.symm g₂)))) = c.1 g₂
        rw [eG.apply_symm_apply, eM.apply_symm_apply] }

/-- Action of `firstCohomologyEquivOfLinearEquiv` on classes represented by $1$-cocycles. -/
theorem firstCohomologyEquivOfLinearEquiv_mk (eG : G₁ ≃* G₂) (eM : M₁ ≃ₗ[R] M₂)
    (heq : ∀ (g : G₁) (m : M₁), eM (g • m) = eG g • eM m) (c : oneCocycleSubmodule R G₁ M₁) :
    firstCohomologyEquivOfLinearEquiv eG eM heq (firstCohomologyLinearMk R G₁ M₁ c) =
      firstCohomologyLinearMk R G₂ M₂ (equivariantCocycleLinearMap eG eM heq c) := rfl
end EquivariantH1Transport
/-- Canonical $k$-linear isomorphism between `FirstCohomology H (AdZeroHMod k n H)` and
`FirstCohomology H (tracelessAdjointSubmodule H.subtype)`. -/
def firstCohomologyAdZeroLinearEquiv (k : Type*) [CommRing k] {n : ℕ}
    (H : Subgroup (GeneralLinearGroup (Fin n) k)) :
    FirstCohomology H (ThorneAdequacy.AdZeroHMod k n H) ≃ₗ[k]
      FirstCohomology H (tracelessAdjointSubmodule H.subtype) :=
  firstCohomologyEquivOfLinearEquiv (MulEquiv.refl H)
    (adZeroHModEquivTracelessSubtype k H) (adZeroHModEquivTracelessSubtype_smul H)

/-- Explicit evaluation of `firstCohomologyAdZeroLinearEquiv` on cocycle classes. -/
theorem firstCohomologyAdZeroLinearEquiv_mk (k : Type*) [CommRing k] {n : ℕ}
    (H : Subgroup (GeneralLinearGroup (Fin n) k))
    (c : oneCocycleSubmodule k H (ThorneAdequacy.AdZeroHMod k n H)) :
    firstCohomologyAdZeroLinearEquiv k H
        (firstCohomologyLinearMk k H (ThorneAdequacy.AdZeroHMod k n H) c) =
      firstCohomologyLinearMk k H (tracelessAdjointSubmodule H.subtype)
        (equivariantCocycleLinearMap (MulEquiv.refl H) (adZeroHModEquivTracelessSubtype k H)
          (adZeroHModEquivTracelessSubtype_smul H) c) := rfl

/-- When `ThorneAdequacy.IsThorneAdequate k H`, the degree-one trace-zero cohomology
`FirstCohomology H (tracelessAdjointSubmodule H.subtype)` vanishes. -/
theorem subsingleton_firstCohomology_tracelessAdjoint_of_isThorneAdequate {k : Type*} [Field k]
    {n : ℕ} {H : Subgroup (GeneralLinearGroup (Fin n) k)}
    (hH : ThorneAdequacy.IsThorneAdequate k H) :
    Subsingleton (FirstCohomology H (tracelessAdjointSubmodule H.subtype)) :=
  (Equiv.subsingleton_congr (firstCohomologyAdZeroLinearEquiv k H).toEquiv).mp hH.h1_adZero

/-- Vanishing of $H^0(G, \mathrm{Ad}^0(\rho_0))$ for any representation $\rho_0 : G \to
\mathrm{GL}_n(k)$ whose image contains a Thorne-adequate subgroup $H$ when $(n : k) \neq 0$. -/
theorem fixedPoints_tracelessAdjoint_eq_bot_of_exists_isThorneAdequate_le_range
    {k G : Type*} [Field k] [Group G] {n : ℕ} {ρ₀ : G →* GeneralLinearGroup (Fin n) k}
    {H : Subgroup (GeneralLinearGroup (Fin n) k)}
    (hH : ThorneAdequacy.IsThorneAdequate k H) (hle : H ≤ ρ₀.range) (hn : (n : k) ≠ 0) :
    fixedPointsSubmodule k G (tracelessAdjointSubmodule ρ₀) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  rw [mem_fixedPointsSubmodule_iff] at hx
  have hscal := ThorneAdequacy.hasScalarCentralizer_of_exists_isThorneAdequate_le_range hH hle
  rw [hasScalarCentralizer_iff] at hscal
  have hcomm : ∀ g : G, (ρ₀ g : Matrix (Fin n) (Fin n) k) * x.1.toMatrix =
      x.1.toMatrix * (ρ₀ g : Matrix (Fin n) (Fin n) k) := fun g ↦ by
    have hfix : (g • x.1).toMatrix = x.1.toMatrix :=
      congrArg (fun z : tracelessAdjointSubmodule ρ₀ ↦ z.1.toMatrix) (hx g)
    rw [AdjointModule.smul_toMatrix] at hfix
    calc
      (ρ₀ g).val * x.1.toMatrix = ((ρ₀ g).val * x.1.toMatrix * (ρ₀ g)⁻¹.val) * (ρ₀ g).val := by
        rw [Matrix.mul_assoc, Units.inv_mul (ρ₀ g), Matrix.mul_one]
      _ = x.1.toMatrix * (ρ₀ g).val := by rw [hfix]
  obtain ⟨c, hc⟩ := hscal x.1.toMatrix hcomm
  have htr : (n : k) * c = 0 := by
    have h0 : x.1.toMatrix.trace = 0 := mem_tracelessAdjointSubmodule_iff.mp x.2
    rw [hc, Matrix.scalar_apply, Matrix.trace_diagonal, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at h0
    exact h0
  have hc0 : c = 0 := (mul_eq_zero.mp htr).resolve_left hn
  apply Subtype.ext
  apply AdjointModule.ext
  rw [hc, hc0, map_zero]
  rfl

/-- Specialization of `fixedPoints_tracelessAdjoint_eq_bot_of_exists_isThorneAdequate_le_range`
when `ρ₀.range` itself is Thorne adequate. -/
theorem fixedPoints_tracelessAdjoint_eq_bot_of_isThorneAdequate_range
    {k G : Type*} [Field k] [Group G] {n : ℕ} {ρ₀ : G →* GeneralLinearGroup (Fin n) k}
    (hρ₀ : ThorneAdequacy.IsThorneAdequate k ρ₀.range) (hn : (n : k) ≠ 0) :
    fixedPointsSubmodule k G (tracelessAdjointSubmodule ρ₀) = ⊥ :=
  fixedPoints_tracelessAdjoint_eq_bot_of_exists_isThorneAdequate_le_range hρ₀ le_rfl hn

/-- Irreducibility of the standard $k[G]$-representation $k^n$ whenever `ρ₀.range` contains a
Thorne-adequate subgroup $H \le \mathrm{GL}_n(k)$. -/
theorem irreducible_stdRep_of_exists_isThorneAdequate_le_range
    {k G : Type*} [Field k] [Group G] {n : ℕ} {ρ₀ : G →* GeneralLinearGroup (Fin n) k}
    {H : Subgroup (GeneralLinearGroup (Fin n) k)}
    (hH : ThorneAdequacy.IsThorneAdequate k H) (hle : H ≤ ρ₀.range)
    (W : Submodule k (Fin n → k)) (hW : ∀ g : G, ∀ v ∈ W, (ρ₀ g).val.mulVec v ∈ W) :
    W = ⊥ ∨ W = ⊤ :=
  hH.irreducible_stdRep W fun h hh v hv ↦ by
    obtain ⟨g, rfl⟩ := hle hh
    exact hW g v hv
end SplittingDualityAndCohomology

section UnifiedThorneMazurMaster
private theorem one_le_of_natCast_ne_zero {R : Type*} [AddGroupWithOne R] {m : ℕ}
    (hm : (m : R) ≠ 0) : 1 ≤ m := by
  by_contra hlt
  have hzero : m = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge hlt)
  subst hzero
  exact hm Nat.cast_zero

/-- **Unified Thorne Adequacy, Self-Dual $\mathfrak{sl}_n(k)$, and Mazur $(H_4)$ Deformation
Rigidity Theorem** (Mazur 1989, §1.2, and Thorne 2012, Definition 2.3): if $\rho_0 : G \to
\mathrm{GL}_n(k)$ has residual image containing an adequate subgroup $H \le \mathrm{GL}_n(k)$ and
$(n : k) \neq 0$, then simultaneously:
(i) $M_n(k) = k \cdot I_n \oplus \mathfrak{sl}_n(k)$ and $\mathrm{Ad}(\rho_0) = k \cdot I_n \oplus
\mathrm{Ad}^0(\rho_0)$ with $\dim_k \mathfrak{sl}_n(k) = n^2 - 1$,
(ii) `adZeroTraceBilin k n` is non-degenerate and induces $G$-equivariant contragredient
self-duality on `tracelessAdjointSubmodule ρ₀`,
(iii) $H^0(H, \mathrm{ad}^0) = 0$, $H^0(G, \mathrm{Ad}^0(\rho_0)) = 0$, $H^1(H, k) = 0$,
$H^1(H, \mathrm{ad}^0) = 0$, and $H^1(H, \mathrm{Ad}) = 0$, and
(iv) $\rho_0$ acts irreducibly on $k^n$, satisfies `HasScalarCentralizer ρ₀`, and its unframed
Galois deformation functor satisfies `PreservesSurjectivePullbacks` and Condition $(H_4)$. -/
theorem thorneAdequate_selfDuality_and_mazurRigidity
    {Λ k G : Type*} [CommRing Λ] [Field k] [Algebra Λ k] [Group G] {n : ℕ}
    {H : Subgroup (GeneralLinearGroup (Fin n) k)} {ρ₀ : G →* GeneralLinearGroup (Fin n) k}
    (hH : ThorneAdequacy.IsThorneAdequate k H) (hle : H ≤ ρ₀.range) (hn : (n : k) ≠ 0) :
    (IsCompl (TraceZeroPairing.scalarMatrixSubmodule k n)
        (TraceZeroPairing.traceZeroSubmodule k n) ∧
      IsCompl (scalarAdjointSubmodule ρ₀) (tracelessAdjointSubmodule ρ₀) ∧
      Module.finrank k (TraceZeroPairing.traceZeroSubmodule k n) = n ^ 2 - 1) ∧
    ((TraceZeroPairing.adZeroTraceBilin k n).Nondegenerate ∧
      ∀ (g : G) (x y : tracelessAdjointSubmodule ρ₀),
        TraceZeroPairing.tracelessAdjointSelfDualEquiv hn ρ₀ (g • x) y =
          TraceZeroPairing.tracelessAdjointSelfDualEquiv hn ρ₀ x (g⁻¹ • y)) ∧
    (fixedPointsSubmodule k H (ThorneAdequacy.AdZeroHMod k n H) = ⊥ ∧
      fixedPointsSubmodule k G (tracelessAdjointSubmodule ρ₀) = ⊥ ∧
      Subsingleton (FirstCohomology H (ThorneAdequacy.TrivialHMod k H)) ∧
      Subsingleton (FirstCohomology H (ThorneAdequacy.AdZeroHMod k n H)) ∧
      Subsingleton (FirstCohomology H (tracelessAdjointSubmodule H.subtype)) ∧
      Subsingleton (FirstCohomology H (AdjointModule H.subtype))) ∧
    ((∀ W : Submodule k (Fin n → k),
        (∀ g : G, ∀ v ∈ W, (ρ₀ g).val.mulVec v ∈ W) → W = ⊥ ∨ W = ⊤) ∧
      HasScalarCentralizer ρ₀ ∧
      PreservesSurjectivePullbacks (deformationFunctor (Λ := Λ) ρ₀) ∧
      SatisfiesH4 (deformationFunctor (Λ := Λ) ρ₀)) := by
  have hn1 : 1 ≤ n := one_le_of_natCast_ne_zero hn
  have hscal := ThorneAdequacy.hasScalarCentralizer_of_exists_isThorneAdequate_le_range hH hle
  refine ⟨⟨TraceZeroPairing.isCompl_scalarMatrixSubmodule_traceZeroSubmodule hn,
      isCompl_scalarAdjointSubmodule_tracelessAdjointSubmodule hn ρ₀,
      TraceZeroPairing.finrank_traceZeroSubmodule k hn1⟩,
    ⟨TraceZeroPairing.nondegenerate_adZeroTraceBilin_of_ne_zero hn,
      TraceZeroPairing.tracelessAdjointSelfDualEquiv_smul_apply hn ρ₀⟩,
    ⟨ThorneAdequacy.fixedPoints_adZero_eq_bot hH hn,
      fixedPoints_tracelessAdjoint_eq_bot_of_exists_isThorneAdequate_le_range hH hle hn,
      hH.h1_trivial, hH.h1_adZero,
      subsingleton_firstCohomology_tracelessAdjoint_of_isThorneAdequate hH,
      hH.subsingleton_firstCohomology_adjointModule⟩,
    ⟨irreducible_stdRep_of_exists_isThorneAdequate_le_range hH hle, hscal,
      preservesSurjectivePullbacks_deformationFunctor_of_hasScalarCentralizer hscal,
      ThorneAdequacy.h4_deformationFunctor_of_exists_isThorneAdequate_le_range hH hle⟩⟩

/-- Direct specialization of `thorneAdequate_selfDuality_and_mazurRigidity` when the residual
image `ρ₀.range` itself is Thorne adequate over $k$ with $(n : k) \neq 0$. -/
theorem thorneAdequate_range_selfDuality_and_mazurRigidity
    {Λ k G : Type*} [CommRing Λ] [Field k] [Algebra Λ k] [Group G] {n : ℕ}
    {ρ₀ : G →* GeneralLinearGroup (Fin n) k}
    (hρ₀ : ThorneAdequacy.IsThorneAdequate k ρ₀.range) (hn : (n : k) ≠ 0) :
    IsCompl (TraceZeroPairing.scalarMatrixSubmodule k n)
      (TraceZeroPairing.traceZeroSubmodule k n) ∧
    Module.finrank k (TraceZeroPairing.traceZeroSubmodule k n) = n ^ 2 - 1 ∧
    (TraceZeroPairing.adZeroTraceBilin k n).Nondegenerate ∧
    fixedPointsSubmodule k G (tracelessAdjointSubmodule ρ₀) = ⊥ ∧
    Subsingleton (FirstCohomology ρ₀.range (AdjointModule ρ₀.range.subtype)) ∧
    HasScalarCentralizer ρ₀ ∧ SatisfiesH4 (deformationFunctor (Λ := Λ) ρ₀) := by
  have h := thorneAdequate_selfDuality_and_mazurRigidity (Λ := Λ) hρ₀ le_rfl hn
  exact ⟨h.1.1, h.1.2.2, h.2.1.1, h.2.2.1.2.1, h.2.2.1.2.2.2.2.2, h.2.2.2.2.1, h.2.2.2.2.2.2⟩

/-- **Coprime-Order Adequacy, Self-Duality, and Mazur $(H_4)$ Synthesis** (Thorne 2012, Lemma 2.4):
if $H \le \mathrm{GL}_n(k)$ is finite with $(|H| : k) \neq 0$, $\mathrm{span}_k(H) = M_n(k)$,
$H \le \rho_0.\mathrm{range}$, and $(n : k) \neq 0$, then $H$ is Thorne adequate, $\mathfrak{sl}_n$
splits self-dually with vanishing $H^0$/$H^1$, and $\mathrm{Def}_{\rho_0}$ satisfies $(H_4)$. -/
theorem coprimeOrder_thorneAdequate_and_mazurRigidity
    {Λ k G : Type*} [CommRing Λ] [Field k] [Algebra Λ k] [Group G] {n : ℕ}
    (H : Subgroup (GeneralLinearGroup (Fin n) k)) [Fintype H]
    {ρ₀ : G →* GeneralLinearGroup (Fin n) k} (hcard : ((Fintype.card H : ℕ) : k) ≠ 0)
    (hspan : Submodule.span k {A : Matrix (Fin n) (Fin n) k | ∃ h ∈ H, A = h.val} = ⊤)
    (hle : H ≤ ρ₀.range) (hn : (n : k) ≠ 0) :
    ThorneAdequacy.IsThorneAdequate k H ∧
      IsCompl (TraceZeroPairing.scalarMatrixSubmodule k n)
        (TraceZeroPairing.traceZeroSubmodule k n) ∧
      (TraceZeroPairing.adZeroTraceBilin k n).Nondegenerate ∧
      fixedPointsSubmodule k G (tracelessAdjointSubmodule ρ₀) = ⊥ ∧
      HasScalarCentralizer ρ₀ ∧ SatisfiesH4 (deformationFunctor (Λ := Λ) ρ₀) := by
  have hH := ThorneAdequacy.isThorneAdequate_of_card_ne_zero_of_span_eq_top H hcard hspan
  have h := thorneAdequate_selfDuality_and_mazurRigidity (Λ := Λ) hH hle hn
  exact ⟨hH, h.1.1, h.2.1.1, h.2.2.1.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2⟩
end UnifiedThorneMazurMaster

/-! ### 2. Inflation–Restriction and Thorne's Spectral Projector Frobenius Avoidance Chain -/

section RegularEigenprojectorAvoidance
open NumberTheory.ModularityLifting.RegularSemisimpleProjector
  (IsSplitRegularSemisimple IsSpectralIdempotentOf IsRankOneTraceIdempotent eigenProjector
    cornerSubmodule)
/-- Coordinate spectral expansion $P \cdot \mathrm{diag}(d) \cdot P^{-1} = \sum_i d_i e_i$ in terms
of `RegularSemisimpleProjector.eigenProjector P i`. -/
theorem sum_smul_eigenProjector_eq {k : Type*} [Field k] {n : ℕ}
    (P : GeneralLinearGroup (Fin n) k) (d : Fin n → k) :
    ∑ i : Fin n, d i • eigenProjector P i = P.val * Matrix.diagonal d * P⁻¹.val := by
  have hdiag : (∑ i : Fin n, d i • Matrix.single i i (1 : k)) = Matrix.diagonal d := by
    ext r s
    rw [Matrix.sum_apply, Finset.sum_eq_single r]
    · by_cases hrs : r = s
      · subst hrs
        simp
      · have h0 : (Matrix.single r r (1 : k)) r s = 0 := by
          change (if r = r ∧ r = s then (1 : k) else 0) = 0
          simp [hrs]
        rw [Matrix.smul_apply, h0, smul_zero, Matrix.diagonal_apply_ne _ hrs]
    · intro i _ hir
      have h0 : (Matrix.single i i (1 : k)) r s = 0 := by
        change (if i = r ∧ i = s then (1 : k) else 0) = 0
        simp [hir]
      rw [Matrix.smul_apply, h0, smul_zero]
    · exact fun hr ↦ False.elim (hr (Finset.mem_univ r))
  calc
    ∑ i : Fin n, d i • eigenProjector P i
      = ∑ i : Fin n, P.val * (d i • Matrix.single i i (1 : k)) * P⁻¹.val :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [RegularSemisimpleProjector.eigenProjector_def, Matrix.mul_smul, Matrix.smul_mul]
    _ = P.val * (∑ i : Fin n, d i • Matrix.single i i (1 : k)) * P⁻¹.val := by
          rw [Finset.mul_sum, Finset.sum_mul]
    _ = P.val * Matrix.diagonal d * P⁻¹.val := by rw [hdiag]

/-- **Rank-One Eigenprojector Avoidance for Split Regular Semisimple Spanning Sets**
(Thorne 2012, Proposition 2.5): if $S \subseteq M_n(k)$ consists of split regular semisimple
matrices spanning $M_n(k)$, then for every nonzero $\psi \in M_n(k)$ there exist $A \in S$, a
regular diagonalization $A = P \mathrm{diag}(d) P^{-1}$, and an index $i$ whose rank-one coordinate
projector $e_i = \mathrm{eigenProjector}(P, i)$ satisfies `IsSpectralIdempotentOf A e_i (d i)`,
`IsRankOneTraceIdempotent e_i`, `e_i M_n(k) e_i = k • e_i`, and `(e_i * ψ).trace ≠ 0`. -/
theorem exists_eigenProjector_trace_mul_ne_zero {k : Type*} [Field k] {n : ℕ}
    {S : Set (Matrix (Fin n) (Fin n) k)} (hS : ∀ A ∈ S, IsSplitRegularSemisimple k A)
    (hspan : Submodule.span k S = ⊤) {ψ : Matrix (Fin n) (Fin n) k} (hψ : ψ ≠ 0) :
    ∃ A ∈ S, ∃ (P : GeneralLinearGroup (Fin n) k) (d : Fin n → k) (i : Fin n),
      Function.Injective d ∧ A = P.val * Matrix.diagonal d * P⁻¹.val ∧
      IsSpectralIdempotentOf A (eigenProjector P i) (d i) ∧
      IsRankOneTraceIdempotent (eigenProjector P i) ∧
      cornerSubmodule (eigenProjector P i) = Submodule.span k {eigenProjector P i} ∧
      (eigenProjector P i * ψ).trace ≠ 0 := by
  by_contra! hall
  let trPsi : Matrix (Fin n) (Fin n) k →ₗ[k] k :=
    (Matrix.traceLinearMap (Fin n) k k).comp (LinearMap.mulRight k ψ)
  have hle : Submodule.span k S ≤ LinearMap.ker trPsi := by
    refine Submodule.span_le.mpr fun A hAS ↦ ?_
    obtain ⟨P, d, hd, hA⟩ := hS A hAS
    change (A * ψ).trace = 0
    rw [hA, ← sum_smul_eigenProjector_eq P d, Finset.sum_mul, Matrix.trace_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Matrix.smul_mul, Matrix.trace_smul]
    have h0 := hall A hAS P d i hd hA
      (RegularSemisimpleProjector.isSpectralIdempotentOf_eigenProjector P hd hA i)
      (RegularSemisimpleProjector.isRankOneTraceIdempotent_eigenProjector P i)
      (RegularSemisimpleProjector.cornerSubmodule_eigenProjector_eq_span P i)
    rw [h0, smul_zero]
  rw [hspan] at hle
  refine hψ (Matrix.ext_iff_trace_mul_left.mpr fun X ↦ ?_)
  simpa [trPsi] using hle (Submodule.mem_top : X ∈ ⊤)

/-- Specialization of `exists_eigenProjector_trace_mul_ne_zero` to nonzero trace-zero elements
$\psi \in \mathfrak{sl}_n(k)$. -/
theorem exists_eigenProjector_trace_mul_ne_zero_of_mem_traceZero {k : Type*} [Field k] {n : ℕ}
    {S : Set (Matrix (Fin n) (Fin n) k)} (hS : ∀ A ∈ S, IsSplitRegularSemisimple k A)
    (hspan : Submodule.span k S = ⊤) {ψ : TraceZeroPairing.traceZeroSubmodule k n} (hψ : ψ ≠ 0) :
    ∃ A ∈ S, ∃ (P : GeneralLinearGroup (Fin n) k) (d : Fin n → k) (i : Fin n),
      Function.Injective d ∧ A = P.val * Matrix.diagonal d * P⁻¹.val ∧
      IsSpectralIdempotentOf A (eigenProjector P i) (d i) ∧
      IsRankOneTraceIdempotent (eigenProjector P i) ∧
      cornerSubmodule (eigenProjector P i) = Submodule.span k {eigenProjector P i} ∧
      (eigenProjector P i * ψ.1).trace ≠ 0 :=
  exists_eigenProjector_trace_mul_ne_zero hS hspan (fun h0 ↦ hψ (Subtype.ext h0))
end RegularEigenprojectorAvoidance

section InflationRestrictionProjectorChain
open NumberTheory.ModularityLifting.RegularSemisimpleProjector
  (IsSplitDiagonalizable IsSplitRegularSemisimple IsSpectralIdempotentOf IsRankOneTraceIdempotent
    eigenProjector cornerSubmodule)
variable {k G : Type*} [Field k] [Group G] {n : ℕ}
/-- **Trace-Zero Inflation–Restriction and Spectral Projector Avoidance**
(Thorne 2012, Proposition 2.5 and Lemma 2.7): for $1 \to N \to G \to G/N \to 1$ where $N$ acts
trivially on $\mathfrak{sl}_n(k)$ and $H^1(G/N, \mathfrak{sl}_n(k)) = 0$, restriction to
$\mathrm{Hom}_{G/N}(N, \mathfrak{sl}_n(k))$ is injective, and if $S \subseteq M_n(k)$ consists of
split-diagonalizable matrices spanning $M_n(k)$, every cohomologically nontrivial $1$-cocycle $c$
admits $\sigma \in N$, $A \in S$, $\alpha \in k$, and a polynomial spectral idempotent $e$ of $A$
with $\mathrm{tr}(e \cdot c(\sigma)) \neq 0$. -/
theorem exists_spectralIdempotent_trace_mul_traceZero_cocycle_ne_zero
    [DistribMulAction G (TraceZeroPairing.traceZeroSubmodule k n)]
    [SMulCommClass G k (TraceZeroPairing.traceZeroSubmodule k n)] (N : Subgroup G) [N.Normal]
    [DistribMulAction (G ⧸ N) (TraceZeroPairing.traceZeroSubmodule k n)]
    [SMulCommClass (G ⧸ N) k (TraceZeroPairing.traceZeroSubmodule k n)]
    (hquot : ∀ (g : G) (X : TraceZeroPairing.traceZeroSubmodule k n),
      (QuotientGroup.mk (s := N) g) • X = g • X)
    [Subsingleton (FirstCohomology (G ⧸ N) (TraceZeroPairing.traceZeroSubmodule k n))]
    {S : Set (Matrix (Fin n) (Fin n) k)} (hS : ∀ A ∈ S, IsSplitDiagonalizable k A)
    (hspan : Submodule.span k S = ⊤) :
    Function.Injective (RegularSemisimpleProjector.restrictionToEquivHom k N
        (RegularSemisimpleProjector.smul_eq_self_of_quotient_smul N hquot)) ∧
      ∀ {c : oneCocycleSubmodule k G (TraceZeroPairing.traceZeroSubmodule k n)},
        firstCohomologyLinearMk k G (TraceZeroPairing.traceZeroSubmodule k n) c ≠ 0 →
          ∃ σ ∈ N, ∃ A ∈ S, ∃ α : k, ∃ e : Matrix (Fin n) (Fin n) k,
            IsSpectralIdempotentOf A e α ∧ (e * (c.1 σ).1).trace ≠ 0 := by
  refine ⟨RegularSemisimpleProjector.restriction_injective_of_subsingleton_quotient_h1 k N hquot,
    fun {c} hc ↦ ?_⟩
  obtain ⟨σ, hσN, hcσ⟩ :=
    RegularSemisimpleProjector.exists_mem_normal_cocycle_ne_zero_of_ne_zero k N hquot hc
  obtain ⟨A, hAS, α, e, he, htr⟩ :=
    RegularSemisimpleProjector.exists_spectralIdempotent_trace_mul_ne_zero hS hspan
      (fun h0 ↦ hcσ (Subtype.ext h0))
  exact ⟨σ, hσN, A, hAS, α, e, he, htr⟩

/-- **Regular Semisimple Rank-One Eigenprojector Cocycle Avoidance on $M_n(k)$**: strengthening
`RegularSemisimpleProjector.exists_spectralIdempotent_trace_mul_cocycle_ne_zero` when $S \subseteq
M_n(k)$ consists of split regular semisimple matrices spanning $M_n(k)$, producing a rank-one
coordinate projector `eigenProjector P i` with compressed corner `k • eigenProjector P i`. -/
theorem exists_eigenProjector_trace_mul_cocycle_ne_zero
    [DistribMulAction G (Matrix (Fin n) (Fin n) k)]
    [SMulCommClass G k (Matrix (Fin n) (Fin n) k)] (N : Subgroup G) [N.Normal]
    [DistribMulAction (G ⧸ N) (Matrix (Fin n) (Fin n) k)]
    [SMulCommClass (G ⧸ N) k (Matrix (Fin n) (Fin n) k)]
    (hquot : ∀ (g : G) (X : Matrix (Fin n) (Fin n) k), (QuotientGroup.mk (s := N) g) • X = g • X)
    [Subsingleton (FirstCohomology (G ⧸ N) (Matrix (Fin n) (Fin n) k))]
    {S : Set (Matrix (Fin n) (Fin n) k)} (hS : ∀ A ∈ S, IsSplitRegularSemisimple k A)
    (hspan : Submodule.span k S = ⊤) {c : oneCocycleSubmodule k G (Matrix (Fin n) (Fin n) k)}
    (hc : firstCohomologyLinearMk k G (Matrix (Fin n) (Fin n) k) c ≠ 0) :
    ∃ σ ∈ N, ∃ A ∈ S, ∃ (P : GeneralLinearGroup (Fin n) k) (d : Fin n → k) (i : Fin n),
      Function.Injective d ∧ A = P.val * Matrix.diagonal d * P⁻¹.val ∧
      IsSpectralIdempotentOf A (eigenProjector P i) (d i) ∧
      IsRankOneTraceIdempotent (eigenProjector P i) ∧
      cornerSubmodule (eigenProjector P i) = Submodule.span k {eigenProjector P i} ∧
      (eigenProjector P i * c.1 σ).trace ≠ 0 := by
  obtain ⟨σ, hσN, hcσ⟩ :=
    RegularSemisimpleProjector.exists_mem_normal_cocycle_ne_zero_of_ne_zero k N hquot hc
  obtain ⟨A, hAS, P, d, i, hd, hA, hSpec, hRank1, hCorner, htr⟩ :=
    exists_eigenProjector_trace_mul_ne_zero hS hspan hcσ
  exact ⟨σ, hσN, A, hAS, P, d, i, hd, hA, hSpec, hRank1, hCorner, htr⟩

/-- **Regular Semisimple Rank-One Eigenprojector Cocycle Avoidance on $\mathfrak{sl}_n(k)$**. -/
theorem exists_eigenProjector_trace_mul_traceZero_cocycle_ne_zero
    [DistribMulAction G (TraceZeroPairing.traceZeroSubmodule k n)]
    [SMulCommClass G k (TraceZeroPairing.traceZeroSubmodule k n)] (N : Subgroup G) [N.Normal]
    [DistribMulAction (G ⧸ N) (TraceZeroPairing.traceZeroSubmodule k n)]
    [SMulCommClass (G ⧸ N) k (TraceZeroPairing.traceZeroSubmodule k n)]
    (hquot : ∀ (g : G) (X : TraceZeroPairing.traceZeroSubmodule k n),
      (QuotientGroup.mk (s := N) g) • X = g • X)
    [Subsingleton (FirstCohomology (G ⧸ N) (TraceZeroPairing.traceZeroSubmodule k n))]
    {S : Set (Matrix (Fin n) (Fin n) k)} (hS : ∀ A ∈ S, IsSplitRegularSemisimple k A)
    (hspan : Submodule.span k S = ⊤)
    {c : oneCocycleSubmodule k G (TraceZeroPairing.traceZeroSubmodule k n)}
    (hc : firstCohomologyLinearMk k G (TraceZeroPairing.traceZeroSubmodule k n) c ≠ 0) :
    ∃ σ ∈ N, ∃ A ∈ S, ∃ (P : GeneralLinearGroup (Fin n) k) (d : Fin n → k) (i : Fin n),
      Function.Injective d ∧ A = P.val * Matrix.diagonal d * P⁻¹.val ∧
      IsSpectralIdempotentOf A (eigenProjector P i) (d i) ∧
      IsRankOneTraceIdempotent (eigenProjector P i) ∧
      cornerSubmodule (eigenProjector P i) = Submodule.span k {eigenProjector P i} ∧
      (eigenProjector P i * (c.1 σ).1).trace ≠ 0 := by
  obtain ⟨σ, hσN, hcσ⟩ :=
    RegularSemisimpleProjector.exists_mem_normal_cocycle_ne_zero_of_ne_zero k N hquot hc
  obtain ⟨A, hAS, P, d, i, hd, hA, hSpec, hRank1, hCorner, htr⟩ :=
    exists_eigenProjector_trace_mul_ne_zero_of_mem_traceZero hS hspan hcσ
  exact ⟨σ, hσN, A, hAS, P, d, i, hd, hA, hSpec, hRank1, hCorner, htr⟩
end InflationRestrictionProjectorChain

section ThorneKernelFrobeniusAvoidance
/-- Elements of `ρ₀.ker` act trivially by conjugation on `AdjointModule ρ₀`. -/
theorem ker_smul_adjointModule_eq_self {R G : Type*} [CommRing R] [Group G] {n : ℕ}
    (ρ₀ : G →* GeneralLinearGroup (Fin n) R) {σ : G} (hσ : σ ∈ ρ₀.ker) (x : AdjointModule ρ₀) :
    σ • x = x := by
  apply AdjointModule.ext
  rw [AdjointModule.smul_toMatrix, MonoidHom.mem_ker.mp hσ]
  simp

/-- Elements of `ρ₀.ker` act trivially on `tracelessAdjointSubmodule ρ₀`. -/
theorem ker_smul_tracelessAdjointSubmodule_eq_self {R G : Type*} [CommRing R] [Group G]
    {n : ℕ} (ρ₀ : G →* GeneralLinearGroup (Fin n) R) {σ : G} (hσ : σ ∈ ρ₀.ker)
    (x : tracelessAdjointSubmodule ρ₀) : σ • x = x :=
  Subtype.ext (ker_smul_adjointModule_eq_self ρ₀ hσ x.1)

/-- Induced distributive `G ⧸ ρ₀.ker`-action on `AdjointModule ρ₀`. -/
abbrev quotientKerDistribMulActionAdjoint {R G : Type*} [CommRing R] [Group G] {n : ℕ}
    (ρ₀ : G →* GeneralLinearGroup (Fin n) R) : DistribMulAction (G ⧸ ρ₀.ker) (AdjointModule ρ₀) :=
  RegularSemisimpleProjector.quotientDistribMulAction
    (N := ρ₀.ker) (fun _ hσ x ↦ ker_smul_adjointModule_eq_self ρ₀ hσ x)

/-- Induced `SMulCommClass` for `G ⧸ ρ₀.ker` on `AdjointModule ρ₀`. -/
abbrev quotientKerSMulCommAdjoint {R G : Type*} [CommRing R] [Group G] {n : ℕ}
    (ρ₀ : G →* GeneralLinearGroup (Fin n) R) :
    @SMulCommClass (G ⧸ ρ₀.ker) R (AdjointModule ρ₀)
      (quotientKerDistribMulActionAdjoint ρ₀).toSMul _ :=
  RegularSemisimpleProjector.quotientSMulCommClass
    (N := ρ₀.ker) (fun _ hσ x ↦ ker_smul_adjointModule_eq_self ρ₀ hσ x)

/-- Induced distributive `G ⧸ ρ₀.ker`-action on `tracelessAdjointSubmodule ρ₀`. -/
abbrev quotientKerDistribMulActionTraceless {R G : Type*} [CommRing R] [Group G] {n : ℕ}
    (ρ₀ : G →* GeneralLinearGroup (Fin n) R) :
    DistribMulAction (G ⧸ ρ₀.ker) (tracelessAdjointSubmodule ρ₀) :=
  RegularSemisimpleProjector.quotientDistribMulAction
    (N := ρ₀.ker) (fun _ hσ x ↦ ker_smul_tracelessAdjointSubmodule_eq_self ρ₀ hσ x)

/-- Induced `SMulCommClass` for `G ⧸ ρ₀.ker` on `tracelessAdjointSubmodule ρ₀`. -/
abbrev quotientKerSMulCommTraceless {R G : Type*} [CommRing R] [Group G] {n : ℕ}
    (ρ₀ : G →* GeneralLinearGroup (Fin n) R) :
    @SMulCommClass (G ⧸ ρ₀.ker) R (tracelessAdjointSubmodule ρ₀)
      (quotientKerDistribMulActionTraceless ρ₀).toSMul _ :=
  RegularSemisimpleProjector.quotientSMulCommClass
    (N := ρ₀.ker) (fun _ hσ x ↦ ker_smul_tracelessAdjointSubmodule_eq_self ρ₀ hσ x)
attribute [local instance] quotientKerDistribMulActionAdjoint quotientKerSMulCommAdjoint
  quotientKerDistribMulActionTraceless quotientKerSMulCommTraceless
/-- Canonical $R$-linear isomorphism identifying `AdjointModule ρ₀` with
`AdjointModule ρ₀.range.subtype`. -/
def quotientKerAdjointLinearEquiv {R G : Type*} [CommRing R] [Group G] {n : ℕ}
    (ρ₀ : G →* GeneralLinearGroup (Fin n) R) :
    AdjointModule ρ₀ ≃ₗ[R] AdjointModule ρ₀.range.subtype :=
  (TraceZeroPairing.adjointModuleLinearEquiv ρ₀).trans
    (TraceZeroPairing.adjointModuleLinearEquiv ρ₀.range.subtype).symm

/-- Underlying matrix of `quotientKerAdjointLinearEquiv ρ₀ x`. -/
@[simp] theorem quotientKerAdjointLinearEquiv_apply_toMatrix {R G : Type*} [CommRing R] [Group G]
    {n : ℕ} (ρ₀ : G →* GeneralLinearGroup (Fin n) R) (x : AdjointModule ρ₀) :
    (quotientKerAdjointLinearEquiv ρ₀ x).toMatrix = x.toMatrix := rfl

/-- Canonical $R$-linear isomorphism identifying `tracelessAdjointSubmodule ρ₀` with
`tracelessAdjointSubmodule ρ₀.range.subtype`. -/
def quotientKerTracelessLinearEquiv {R G : Type*} [CommRing R] [Group G] {n : ℕ}
    (ρ₀ : G →* GeneralLinearGroup (Fin n) R) :
    tracelessAdjointSubmodule ρ₀ ≃ₗ[R] tracelessAdjointSubmodule ρ₀.range.subtype :=
  (TraceZeroPairing.tracelessAdjointLinearEquiv ρ₀).trans
    (TraceZeroPairing.tracelessAdjointLinearEquiv ρ₀.range.subtype).symm

/-- Underlying matrix of `quotientKerTracelessLinearEquiv ρ₀ x`. -/
@[simp] theorem quotientKerTracelessLinearEquiv_apply_toMatrix {R G : Type*} [CommRing R] [Group G]
    {n : ℕ} (ρ₀ : G →* GeneralLinearGroup (Fin n) R) (x : tracelessAdjointSubmodule ρ₀) :
    (quotientKerTracelessLinearEquiv ρ₀ x).1.toMatrix = x.1.toMatrix := rfl

/-- Canonical $R$-linear isomorphism between `FirstCohomology (G ⧸ ρ₀.ker) (AdjointModule ρ₀)` and
`FirstCohomology ρ₀.range (AdjointModule ρ₀.range.subtype)` along `quotientKerEquivRange ρ₀`. -/
noncomputable def quotientKerAdjointH1LinearEquiv {R G : Type*} [CommRing R] [Group G] {n : ℕ}
    (ρ₀ : G →* GeneralLinearGroup (Fin n) R) :
    FirstCohomology (G ⧸ ρ₀.ker) (AdjointModule ρ₀) ≃ₗ[R]
      FirstCohomology ρ₀.range (AdjointModule ρ₀.range.subtype) :=
  firstCohomologyEquivOfLinearEquiv (QuotientGroup.quotientKerEquivRange ρ₀)
    (quotientKerAdjointLinearEquiv ρ₀) (fun q x ↦ QuotientGroup.induction_on q fun g ↦ by
      apply AdjointModule.ext
      change (g • x).toMatrix =
        ((QuotientGroup.quotientKerEquivRange ρ₀ (QuotientGroup.mk (s := ρ₀.ker) g)) •
          quotientKerAdjointLinearEquiv ρ₀ x).toMatrix
      rw [AdjointModule.smul_toMatrix, AdjointModule.smul_toMatrix,
        quotientKerAdjointLinearEquiv_apply_toMatrix]
      rfl)

/-- Canonical $R$-linear isomorphism between
`FirstCohomology (G ⧸ ρ₀.ker) (tracelessAdjointSubmodule ρ₀)` and
`FirstCohomology ρ₀.range (tracelessAdjointSubmodule ρ₀.range.subtype)`. -/
noncomputable def quotientKerTracelessAdjointH1LinearEquiv {R G : Type*} [CommRing R] [Group G]
    {n : ℕ} (ρ₀ : G →* GeneralLinearGroup (Fin n) R) :
    FirstCohomology (G ⧸ ρ₀.ker) (tracelessAdjointSubmodule ρ₀) ≃ₗ[R]
      FirstCohomology ρ₀.range (tracelessAdjointSubmodule ρ₀.range.subtype) :=
  firstCohomologyEquivOfLinearEquiv (QuotientGroup.quotientKerEquivRange ρ₀)
    (quotientKerTracelessLinearEquiv ρ₀) (fun q x ↦ QuotientGroup.induction_on q fun g ↦ by
      apply Subtype.ext
      apply AdjointModule.ext
      change (g • x.1).toMatrix =
        (((QuotientGroup.quotientKerEquivRange ρ₀ (QuotientGroup.mk (s := ρ₀.ker) g)) •
          quotientKerTracelessLinearEquiv ρ₀ x).1).toMatrix
      rw [AdjointModule.smul_toMatrix]
      rfl)
variable {k G : Type*} [Field k] [Group G] {n : ℕ} {ρ₀ : G →* GeneralLinearGroup (Fin n) k}
/-- **Quotient Full-Adjoint $H^1$ Vanishing from Thorne Adequacy**. -/
theorem subsingleton_quotientKer_firstCohomology_adjoint_of_isThorneAdequate
    (hρ₀ : ThorneAdequacy.IsThorneAdequate k ρ₀.range) :
    Subsingleton (FirstCohomology (G ⧸ ρ₀.ker) (AdjointModule ρ₀)) :=
  (Equiv.subsingleton_congr (quotientKerAdjointH1LinearEquiv ρ₀).toEquiv).mpr
    hρ₀.subsingleton_firstCohomology_adjointModule

/-- **Quotient Trace-Zero Adjoint $H^1$ Vanishing from Thorne Adequacy**. -/
theorem subsingleton_quotientKer_firstCohomology_tracelessAdjoint_of_isThorneAdequate
    (hρ₀ : ThorneAdequacy.IsThorneAdequate k ρ₀.range) :
    Subsingleton (FirstCohomology (G ⧸ ρ₀.ker) (tracelessAdjointSubmodule ρ₀)) :=
  (Equiv.subsingleton_congr (quotientKerTracelessAdjointH1LinearEquiv ρ₀).toEquiv).mpr
    (subsingleton_firstCohomology_tracelessAdjoint_of_isThorneAdequate hρ₀)

/-- **Injectivity of Kernel Restriction on Full Adjoint $H^1$** from `IsThorneAdequate`. -/
theorem restriction_ker_adjoint_injective_of_isThorneAdequate
    (hρ₀ : ThorneAdequacy.IsThorneAdequate k ρ₀.range) :
    Function.Injective (RegularSemisimpleProjector.restrictionToEquivHom k ρ₀.ker
      (fun _ hσ x ↦ ker_smul_adjointModule_eq_self ρ₀ hσ x)) :=
  @RegularSemisimpleProjector.restriction_injective_of_subsingleton_quotient_h1
    k G (AdjointModule ρ₀) _ _ _ _ _ _ ρ₀.ker _ _ _ (fun _ _ ↦ rfl)
    (subsingleton_quotientKer_firstCohomology_adjoint_of_isThorneAdequate hρ₀)

/-- **Injectivity of Kernel Restriction on Trace-Zero Adjoint $H^1$** from `IsThorneAdequate`. -/
theorem restriction_ker_tracelessAdjoint_injective_of_isThorneAdequate
    (hρ₀ : ThorneAdequacy.IsThorneAdequate k ρ₀.range) :
    Function.Injective (RegularSemisimpleProjector.restrictionToEquivHom k ρ₀.ker
      (fun _ hσ x ↦ ker_smul_tracelessAdjointSubmodule_eq_self ρ₀ hσ x)) :=
  @RegularSemisimpleProjector.restriction_injective_of_subsingleton_quotient_h1
    k G (tracelessAdjointSubmodule ρ₀) _ _ _ _ _ _ ρ₀.ker _ _ _ (fun _ _ ↦ rfl)
    (subsingleton_quotientKer_firstCohomology_tracelessAdjoint_of_isThorneAdequate hρ₀)

/-- **Thorne's Coset-Shift Frobenius Avoidance Theorem** (Thorne 2012, Proposition 2.5 and
Lemma 2.7): suppose `IsThorneAdequate k ρ₀.range`, $G_1 \le G$ contains $\ker \rho_0$, and
$S \subseteq \{\rho_0(g) \mid g \in G_1\}$ consists of split-diagonalizable matrices spanning
$M_n(k)$. Then for every $1$-cocycle $c \in Z^1(G, \mathrm{Ad}^0(\rho_0))$ with $[c] \neq 0$, there
exist $\sigma \in \ker \rho_0$ with $c(\sigma) \neq 0$, and $\gamma \in G_1$, $\alpha \in k$, and a
spectral idempotent $e$ of $\rho_0(\gamma) \in S$ with $\mathrm{tr}(e \cdot c(\gamma)) \neq 0$. -/
theorem thorneAdequate_frobenius_coset_avoidance
    (hρ₀ : ThorneAdequacy.IsThorneAdequate k ρ₀.range) {G₁ : Subgroup G} (hker : ρ₀.ker ≤ G₁)
    {S : Set (Matrix (Fin n) (Fin n) k)}
    (hS_sub : S ⊆ {A : Matrix (Fin n) (Fin n) k | ∃ g ∈ G₁, A = (ρ₀ g).val})
    (hS_diag : ∀ A ∈ S, RegularSemisimpleProjector.IsSplitDiagonalizable k A)
    (hspan : Submodule.span k S = ⊤) {c : oneCocycleSubmodule k G (tracelessAdjointSubmodule ρ₀)}
    (hc : firstCohomologyLinearMk k G (tracelessAdjointSubmodule ρ₀) c ≠ 0) :
    (∃ σ ∈ ρ₀.ker, c.1 σ ≠ 0) ∧
      ∃ γ ∈ G₁, (ρ₀ γ).val ∈ S ∧ ∃ α : k, ∃ e : Matrix (Fin n) (Fin n) k,
        RegularSemisimpleProjector.IsSpectralIdempotentOf (ρ₀ γ).val e α ∧
          (e * (c.1 γ).1.toMatrix).trace ≠ 0 := by
  have hsub := subsingleton_quotientKer_firstCohomology_tracelessAdjoint_of_isThorneAdequate hρ₀
  obtain ⟨σ, hσKer, hcσ⟩ :=
    @RegularSemisimpleProjector.exists_mem_normal_cocycle_ne_zero_of_ne_zero
      k G (tracelessAdjointSubmodule ρ₀) _ _ _ _ _ _ ρ₀.ker _ _ _ (fun _ _ ↦ rfl) hsub c hc
  refine ⟨⟨σ, hσKer, hcσ⟩, ?_⟩
  have hcσMat : (c.1 σ).1.toMatrix ≠ 0 := fun h0 ↦ hcσ (Subtype.ext (AdjointModule.ext h0))
  obtain ⟨A, hAS, α, e, he, htrσ⟩ :=
    RegularSemisimpleProjector.exists_spectralIdempotent_trace_mul_ne_zero hS_diag hspan hcσMat
  obtain ⟨g₀, hg₀G₁, rfl⟩ := hS_sub hAS
  by_cases htrg₀ : (e * (c.1 g₀).1.toMatrix).trace ≠ 0
  · exact ⟨g₀, hg₀G₁, hAS, α, e, he, htrg₀⟩
  · rw [not_ne_iff] at htrg₀
    have hρσ : ρ₀ (σ * g₀) = ρ₀ g₀ := by rw [map_mul, MonoidHom.mem_ker.mp hσKer, one_mul]
    refine ⟨σ * g₀, G₁.mul_mem (hker hσKer) hg₀G₁, hρσ ▸ hAS, α, e, hρσ ▸ he, ?_⟩
    have hcoc : c.1 (σ * g₀) = c.1 σ + c.1 g₀ := by
      have h1 := isOneCocycle_iff.mp c.2 σ g₀
      rwa [ker_smul_tracelessAdjointSubmodule_eq_self ρ₀ hσKer] at h1
    have hmat : (c.1 (σ * g₀)).1.toMatrix = (c.1 σ).1.toMatrix + (c.1 g₀).1.toMatrix :=
      congrArg (fun z : tracelessAdjointSubmodule ρ₀ ↦ z.1.toMatrix) hcoc
    rw [hmat, Matrix.mul_add, Matrix.trace_add, htrg₀, add_zero]
    exact htrσ

/-- **Intrinsic Adequacy Semisimple-Carrier Frobenius Avoidance**: when every matrix in
`semisimpleSubgroupCarrier k n ρ₀.range` splits over $k$, `IsThorneAdequate k ρ₀.range` alone
produces $\gamma \in G$ and a spectral idempotent $e$ of $\rho_0(\gamma)$ with
$\mathrm{tr}(e \cdot c(\gamma)) \neq 0$. -/
theorem thorneAdequate_semisimpleCarrier_frobenius_avoidance
    (hρ₀ : ThorneAdequacy.IsThorneAdequate k ρ₀.range)
    (hSplit : ∀ A ∈ ThorneAdequacy.semisimpleSubgroupCarrier k n ρ₀.range,
      RegularSemisimpleProjector.IsSplitDiagonalizable k A)
    {c : oneCocycleSubmodule k G (tracelessAdjointSubmodule ρ₀)}
    (hc : firstCohomologyLinearMk k G (tracelessAdjointSubmodule ρ₀) c ≠ 0) :
    ∃ (γ : G), (ρ₀ γ).val ∈ ThorneAdequacy.semisimpleSubgroupCarrier k n ρ₀.range ∧
      ∃ α : k, ∃ e : Matrix (Fin n) (Fin n) k,
        RegularSemisimpleProjector.IsSpectralIdempotentOf (ρ₀ γ).val e α ∧
          (e * (c.1 γ).1.toMatrix).trace ≠ 0 := by
  have hsub : ThorneAdequacy.semisimpleSubgroupCarrier k n ρ₀.range ⊆
      {A : Matrix (Fin n) (Fin n) k | ∃ g ∈ (⊤ : Subgroup G), A = (ρ₀ g).val} := by
    rintro A hA
    rw [ThorneAdequacy.mem_semisimpleSubgroupCarrier_iff] at hA
    rcases hA with ⟨_, ⟨g, rfl⟩, rfl, _⟩
    exact ⟨g, Subgroup.mem_top g, rfl⟩
  obtain ⟨_, γ, _, hγS, α, e, he, htr⟩ :=
    thorneAdequate_frobenius_coset_avoidance hρ₀ (le_top : ρ₀.ker ≤ ⊤) hsub hSplit
      hρ₀.span_semisimple_eq_top hc
  exact ⟨γ, hγS, α, e, he, htr⟩
end ThorneKernelFrobeniusAvoidance

/-! ### 3. End-to-End Taylor–Wiles Level-$N$ Auxiliary Prime Supply and Balanced Tangent Rank -/

section TaylorWilesMasterSynthesis
open NumberTheory.ModularityLifting.SelmerAnnihilation
  (twAugmentedSelmer IsLevelTaylorWilesPlace AdmitsLevelAuxiliaryPlace)
variable {k V : Type*} {Hloc HlocDual : V → Type*} {Hglob HglobDual : Type*} [Field k]
  [∀ v, AddCommGroup (Hloc v)] [∀ v, Module k (Hloc v)]
  [∀ v, AddCommGroup (HlocDual v)] [∀ v, Module k (HlocDual v)]
  [AddCommGroup Hglob] [Module k Hglob] [AddCommGroup HglobDual] [Module k HglobDual]
/-- **Frobenius–Chebotarev Realization Bridge**: combining `IsThorneAdequate k ρ₀.range` and
`thorneAdequate_semisimpleCarrier_frobenius_avoidance` with Frobenius place realization (supplied in
global number fields by the Chebotarev density theorem) yields `AdmitsLevelAuxiliaryPlace`. -/
theorem admitsLevelAuxiliaryPlace_of_frobenius_realization {G : Type*} [Group G] {n : ℕ}
    {ρ₀ : G →* GeneralLinearGroup (Fin n) k} (hρ₀ : ThorneAdequacy.IsThorneAdequate k ρ₀.range)
    (hSplit : ∀ A ∈ ThorneAdequacy.semisimpleSubgroupCarrier k n ρ₀.range,
      RegularSemisimpleProjector.IsSplitDiagonalizable k A)
    {B : ∀ v : V, Hloc v →ₗ[k] HlocDual v →ₗ[k] k} {locDual : ∀ v : V, HglobDual →ₗ[k] HlocDual v}
    {L : LinearSelmerStructure k Hloc} {twLine : ∀ v : V, Submodule k (Hloc v)}
    {normAt : V → ℕ} {p : ℕ}
    (classToCocycle : HglobDual →ₗ[k] oneCocycleSubmodule k G (tracelessAdjointSubmodule ρ₀))
    (hClassInj : ∀ ψ ∈ selmerModule locDual (dualSelmerStructure B L),
      ψ ≠ 0 → firstCohomologyLinearMk k G (tracelessAdjointSubmodule ρ₀) (classToCocycle ψ) ≠ 0)
    (hChebotarev : ∀ (N : ℕ) (S_avoid : Finset V) (ψ : HglobDual) (γ : G) (α : k)
      (e : Matrix (Fin n) (Fin n) k),
      ψ ∈ selmerModule locDual (dualSelmerStructure B L) →
      RegularSemisimpleProjector.IsSpectralIdempotentOf (ρ₀ γ).val e α →
      (e * ((classToCocycle ψ).1 γ).1.toMatrix).trace ≠ 0 →
      ∃ q ∉ S_avoid, IsLevelTaylorWilesPlace normAt p N q ∧
        ∃ x ∈ twLine q, B q x (locDual q ψ) ≠ 0) :
    AdmitsLevelAuxiliaryPlace B locDual L twLine normAt p := by
  rw [SelmerAnnihilation.admitsLevelAuxiliaryPlace_def]
  intro N S_avoid ψ hψ hψNe
  obtain ⟨γ, _, α, e, he, htr⟩ :=
    thorneAdequate_semisimpleCarrier_frobenius_avoidance hρ₀ hSplit (hClassInj ψ hψ hψNe)
  exact hChebotarev N S_avoid ψ γ α e hψ he htr

/-- **Unified Adequacy Rigidity and Level-$N$ Auxiliary Prime Supply (`|Q_N| ≤ r`)**: given an
adequate subgroup $H \le \rho_0.\mathrm{range}$ with $(n : k) \neq 0$ and
`AdmitsLevelAuxiliaryPlace`, Mazur's Condition $(H_4)$ and trace-zero self-duality hold, and for
every level $N$ and finite bad set $S_{\mathrm{bad}}$ there exists a level-$N$ Taylor–Wiles set
$Q_N$ of size $\le r$ killing the dual Selmer group. -/
theorem taylorWiles_level_supply_le_finrank_of_isThorneAdequate
    {Λ G : Type*} [CommRing Λ] [Algebra Λ k] [Group G] {n : ℕ}
    {H : Subgroup (GeneralLinearGroup (Fin n) k)} {ρ₀ : G →* GeneralLinearGroup (Fin n) k}
    (hH : ThorneAdequacy.IsThorneAdequate k H) (hle : H ≤ ρ₀.range) (hn : (n : k) ≠ 0)
    (B : ∀ v : V, Hloc v →ₗ[k] HlocDual v →ₗ[k] k) (locDual : ∀ v : V, HglobDual →ₗ[k] HlocDual v)
    (L : LinearSelmerStructure k Hloc) (twLine : ∀ v : V, Submodule k (Hloc v))
    [FiniteDimensional k (selmerModule locDual (dualSelmerStructure B L))] {normAt : V → ℕ} {p : ℕ}
    (hSupply : AdmitsLevelAuxiliaryPlace B locDual L twLine normAt p) :
    HasScalarCentralizer ρ₀ ∧ SatisfiesH4 (deformationFunctor (Λ := Λ) ρ₀) ∧
      (TraceZeroPairing.adZeroTraceBilin k n).Nondegenerate ∧
      ∀ (N : ℕ) (S_bad : Finset V), ∃ Q_N : Finset V,
        Disjoint Q_N S_bad ∧
        Q_N.card ≤ Module.finrank k (selmerModule locDual (dualSelmerStructure B L)) ∧
        (∀ q ∈ Q_N, IsLevelTaylorWilesPlace normAt p N q) ∧
        selmerModule locDual (dualSelmerStructure B (twAugmentedSelmer L twLine Q_N)) = ⊥ :=
  ⟨ThorneAdequacy.hasScalarCentralizer_of_exists_isThorneAdequate_le_range hH hle,
    ThorneAdequacy.h4_deformationFunctor_of_exists_isThorneAdequate_le_range hH hle,
    TraceZeroPairing.nondegenerate_adZeroTraceBilin_of_ne_zero hn,
    fun N S_bad ↦
      SelmerAnnihilation.exists_taylorWiles_prime_set_le_finrank B locDual L twLine hSupply N S_bad⟩

/-- **Unified Taylor–Wiles Level-$N$ Auxiliary Prime Supply and Balanced Tangent Rank Theorem**
(Wiles 1995, Proposition 1.2, Diamond 1997, §2, and Thorne 2012, Proposition 4.4): given an adequate
residual representation $\rho_0 : G \to \mathrm{GL}_n(k)$ with $(n : k) \neq 0$ and a Selmer
structure $L$ of dual Selmer rank $r = \dim_k H^1_{L^\perp}$ admitting level-$N$ auxiliary places
with $\dim_k \mathcal{L}_{\mathrm{TW}}(q) \le 1$, simultaneously:
(i) `HasScalarCentralizer ρ₀`, `PreservesSurjectivePullbacks`, Mazur's Condition $(H_4)$,
$H^0(G, \mathrm{Ad}^0(\rho_0)) = ⊥$, and trace-zero self-duality hold,
(ii) & (iii) for every level $N$ and bad set $S_{\mathrm{bad}}$, under Greenberg–Wiles balance there
exists a finite set $Q_N$ of level-$N$ Taylor–Wiles places disjoint from $S_{\mathrm{bad}}$ of exact
size $|Q_N| = r$ completely annihilating the dual Selmer group and preserving the exact
level-independent primal tangent rank $\dim_k S(L^{Q_N}) = \dim_k S(L)$, and
(iv) **Sharpness Lower Bound**: every finite candidate set $Q$ with $|Q| < r$ leaves a nontrivial
dual Selmer obstruction. -/
theorem taylorWiles_level_supply_and_balanced_tangent_of_isThorneAdequate
    {Λ G : Type*} [CommRing Λ] [Algebra Λ k] [Group G] {n : ℕ}
    {ρ₀ : G →* GeneralLinearGroup (Fin n) k}
    (hρ₀ : ThorneAdequacy.IsThorneAdequate k ρ₀.range) (hn : (n : k) ≠ 0)
    (B : ∀ v : V, Hloc v →ₗ[k] HlocDual v →ₗ[k] k) (loc : ∀ v : V, Hglob →ₗ[k] Hloc v)
    (locDual : ∀ v : V, HglobDual →ₗ[k] HlocDual v)
    (L : LinearSelmerStructure k Hloc) (twLine : ∀ v : V, Submodule k (Hloc v))
    [FiniteDimensional k (selmerModule locDual (dualSelmerStructure B L))]
    (hfdLine : ∀ q : V, FiniteDimensional k (twLine q))
    (hLine : ∀ q : V, Module.finrank k (twLine q) ≤ 1) {normAt : V → ℕ} {p : ℕ}
    (hSupply : AdmitsLevelAuxiliaryPlace B locDual L twLine normAt p) :
    (HasScalarCentralizer ρ₀ ∧ PreservesSurjectivePullbacks (deformationFunctor (Λ := Λ) ρ₀) ∧
      SatisfiesH4 (deformationFunctor (Λ := Λ) ρ₀) ∧
      (TraceZeroPairing.adZeroTraceBilin k n).Nondegenerate ∧
      fixedPointsSubmodule k G (tracelessAdjointSubmodule ρ₀) = ⊥) ∧
    (∀ (N : ℕ) (S_bad : Finset V),
      (∀ Q : Finset V, Disjoint Q S_bad → (∀ q ∈ Q, IsLevelTaylorWilesPlace normAt p N q) →
        Module.finrank k (selmerModule loc (twAugmentedSelmer L twLine Q)) +
          Module.finrank k (selmerModule locDual (dualSelmerStructure B L)) =
        Module.finrank k (selmerModule loc L) +
          Module.finrank k
            (selmerModule locDual (dualSelmerStructure B (twAugmentedSelmer L twLine Q))) +
          Q.card) →
      ∃ Q_N : Finset V,
        Disjoint Q_N S_bad ∧
        Q_N.card = Module.finrank k (selmerModule locDual (dualSelmerStructure B L)) ∧
        (∀ q ∈ Q_N, IsLevelTaylorWilesPlace normAt p N q) ∧
        selmerModule locDual (dualSelmerStructure B (twAugmentedSelmer L twLine Q_N)) = ⊥ ∧
        Module.finrank k (selmerModule loc (twAugmentedSelmer L twLine Q_N)) =
          Module.finrank k (selmerModule loc L)) ∧
    (∀ Q : Finset V,
      Q.card < Module.finrank k (selmerModule locDual (dualSelmerStructure B L)) →
      selmerModule locDual (dualSelmerStructure B (twAugmentedSelmer L twLine Q)) ≠ ⊥) :=
  ⟨⟨ThorneAdequacy.hasScalarCentralizer_of_isThorneAdequate_range hρ₀,
      ThorneAdequacy.preservesSurjectivePullbacks_of_isThorneAdequate_range hρ₀,
      ThorneAdequacy.h4_deformationFunctor_of_isThorneAdequate_range hρ₀,
      TraceZeroPairing.nondegenerate_adZeroTraceBilin_of_ne_zero hn,
      fixedPoints_tracelessAdjoint_eq_bot_of_isThorneAdequate_range hρ₀ hn⟩,
    fun N S_bad hGW ↦
      SelmerAnnihilation.exists_taylorWiles_prime_set_balanced_tangent B loc locDual L twLine
        hSupply hfdLine hLine N S_bad hGW,
    fun _ hcard ↦
      SelmerAnnihilation.dual_selmer_ne_bot_of_card_lt_finrank B locDual twLine L
        (fun q _ ↦ hfdLine q) (fun q _ ↦ hLine q) hcard⟩

/-- **Uniform Level-Indexed Taylor–Wiles Prime Family (`Q : ℕ → Finset V`)**: extracts a global
sequence of auxiliary prime sets across all levels $N \in \mathbb{N}$ simultaneously having constant
cardinality $r = \dim_k H^1_{L^\perp}$, vanishing dual Selmer groups, and constant level-independent
primal tangent dimension $g = \dim_k S(L)$ (feeding `DiamondFujiwaraPatching`). -/
theorem exists_level_taylorWiles_prime_family
    (B : ∀ v : V, Hloc v →ₗ[k] HlocDual v →ₗ[k] k) (loc : ∀ v : V, Hglob →ₗ[k] Hloc v)
    (locDual : ∀ v : V, HglobDual →ₗ[k] HlocDual v)
    (L : LinearSelmerStructure k Hloc) (twLine : ∀ v : V, Submodule k (Hloc v))
    [FiniteDimensional k (selmerModule locDual (dualSelmerStructure B L))]
    (hfdLine : ∀ q : V, FiniteDimensional k (twLine q))
    (hLine : ∀ q : V, Module.finrank k (twLine q) ≤ 1) {normAt : V → ℕ} {p : ℕ} (S_bad : Finset V)
    (hSupply : AdmitsLevelAuxiliaryPlace B locDual L twLine normAt p)
    (hGW : ∀ (N : ℕ) (Q : Finset V), Disjoint Q S_bad →
      (∀ q ∈ Q, IsLevelTaylorWilesPlace normAt p N q) →
      Module.finrank k (selmerModule loc (twAugmentedSelmer L twLine Q)) +
        Module.finrank k (selmerModule locDual (dualSelmerStructure B L)) =
      Module.finrank k (selmerModule loc L) +
        Module.finrank k
          (selmerModule locDual (dualSelmerStructure B (twAugmentedSelmer L twLine Q))) +
        Q.card) :
    ∃ Q : ℕ → Finset V, ∀ N : ℕ,
      Disjoint (Q N) S_bad ∧
      (Q N).card = Module.finrank k (selmerModule locDual (dualSelmerStructure B L)) ∧
      (∀ q ∈ Q N, IsLevelTaylorWilesPlace normAt p N q) ∧
      selmerModule locDual (dualSelmerStructure B (twAugmentedSelmer L twLine (Q N))) = ⊥ ∧
      Module.finrank k (selmerModule loc (twAugmentedSelmer L twLine (Q N))) =
        Module.finrank k (selmerModule loc L) := by
  have hall : ∀ N : ℕ, ∃ Q_N : Finset V,
      Disjoint Q_N S_bad ∧
      Q_N.card = Module.finrank k (selmerModule locDual (dualSelmerStructure B L)) ∧
      (∀ q ∈ Q_N, IsLevelTaylorWilesPlace normAt p N q) ∧
      selmerModule locDual (dualSelmerStructure B (twAugmentedSelmer L twLine Q_N)) = ⊥ ∧
      Module.finrank k (selmerModule loc (twAugmentedSelmer L twLine Q_N)) =
        Module.finrank k (selmerModule loc L) :=
    fun N ↦ SelmerAnnihilation.exists_taylorWiles_prime_set_balanced_tangent B loc locDual L
      twLine hSupply hfdLine hLine N S_bad (hGW N)
  exact ⟨fun N ↦ Classical.choose (hall N), fun N ↦ Classical.choose_spec (hall N)⟩

/-- **Unobstructed Minimal Base Specialization (`S(L) = ⊥ → S(L^{Q_N}) = ⊥`)**: when the base
primal Selmer tangent space vanishes, the level-$N$ Taylor–Wiles family `Q N` simultaneously kills
both the dual Selmer group and the augmented primal Selmer group at every level $N$. -/
theorem exists_level_taylorWiles_prime_family_primal_eq_bot
    (B : ∀ v : V, Hloc v →ₗ[k] HlocDual v →ₗ[k] k) (loc : ∀ v : V, Hglob →ₗ[k] Hloc v)
    (locDual : ∀ v : V, HglobDual →ₗ[k] HlocDual v)
    (L : LinearSelmerStructure k Hloc) (twLine : ∀ v : V, Submodule k (Hloc v))
    [FiniteDimensional k (selmerModule locDual (dualSelmerStructure B L))]
    (hfdPrimal : ∀ Q : Finset V,
      FiniteDimensional k (selmerModule loc (twAugmentedSelmer L twLine Q)))
    (hfdLine : ∀ q : V, FiniteDimensional k (twLine q))
    (hLine : ∀ q : V, Module.finrank k (twLine q) ≤ 1) {normAt : V → ℕ} {p : ℕ} (S_bad : Finset V)
    (hSupply : AdmitsLevelAuxiliaryPlace B locDual L twLine normAt p)
    (hPrimalBot : selmerModule loc L = ⊥)
    (hGW : ∀ (N : ℕ) (Q : Finset V), Disjoint Q S_bad →
      (∀ q ∈ Q, IsLevelTaylorWilesPlace normAt p N q) →
      Module.finrank k (selmerModule loc (twAugmentedSelmer L twLine Q)) +
        Module.finrank k (selmerModule locDual (dualSelmerStructure B L)) =
      Module.finrank k (selmerModule loc L) +
        Module.finrank k
          (selmerModule locDual (dualSelmerStructure B (twAugmentedSelmer L twLine Q))) +
        Q.card) :
    ∃ Q : ℕ → Finset V, ∀ N : ℕ,
      Disjoint (Q N) S_bad ∧
      (Q N).card = Module.finrank k (selmerModule locDual (dualSelmerStructure B L)) ∧
      (∀ q ∈ Q N, IsLevelTaylorWilesPlace normAt p N q) ∧
      selmerModule locDual (dualSelmerStructure B (twAugmentedSelmer L twLine (Q N))) = ⊥ ∧
      selmerModule loc (twAugmentedSelmer L twLine (Q N)) = ⊥ := by
  obtain ⟨Q, hQ⟩ := exists_level_taylorWiles_prime_family B loc locDual L twLine hfdLine hLine
    S_bad hSupply hGW
  refine ⟨Q, fun N ↦ ?_⟩
  obtain ⟨hDisj, hCard, hLev, hDualBot, _⟩ := hQ N
  have hfdN := hfdPrimal (Q N)
  have hPrimBot :=
    @SelmerAnnihilation.selmer_twAugmented_eq_bot_of_primal_eq_bot_of_card_eq_dual_finrank
      k V Hloc HlocDual Hglob HglobDual _ _ _ _ _ _ _ _ _ B loc locDual L twLine (Q N) hfdN
      (hGW N (Q N) hDisj hLev) hPrimalBot hCard hDualBot
  exact ⟨hDisj, hCard, hLev, hDualBot, hPrimBot⟩

/-- **Poitou–Tate Exactness to Balanced Tangent Rank Bridge**: deduces the exact augmented tangent
dimension $\dim_k S(L^Q) + \dim_k S^\perp(L) = \dim_k S(L) + |Q|$ directly from a four-term
Poitou–Tate exact sequence `0 → S(L) → S(L^Q) → LocSurplus → DualObs → 0` when $S^\perp(L^Q) = ⊥$.
-/
theorem taylorWiles_balanced_tangent_of_exact_poitouTate {LocSurplus DualObs : Type*}
    [AddCommGroup LocSurplus] [Module k LocSurplus] [FiniteDimensional k LocSurplus]
    [AddCommGroup DualObs] [Module k DualObs]
    (B : ∀ v : V, Hloc v →ₗ[k] HlocDual v →ₗ[k] k) (loc : ∀ v : V, Hglob →ₗ[k] Hloc v)
    (locDual : ∀ v : V, HglobDual →ₗ[k] HlocDual v)
    (L : LinearSelmerStructure k Hloc) (twLine : ∀ v : V, Submodule k (Hloc v)) (Q : Finset V)
    [FiniteDimensional k (selmerModule loc (twAugmentedSelmer L twLine Q))]
    (α : selmerModule loc L →ₗ[k] selmerModule loc (twAugmentedSelmer L twLine Q))
    (β : selmerModule loc (twAugmentedSelmer L twLine Q) →ₗ[k] LocSurplus)
    (γ : LocSurplus →ₗ[k] DualObs) (hα : Function.Injective α) (hαβ : Function.Exact α β)
    (hβγ : Function.Exact β γ) (hγ : Function.Surjective γ)
    (hLocRank : Module.finrank k LocSurplus = Q.card)
    (hDualObs : Module.finrank k DualObs +
      Module.finrank k
        (selmerModule locDual (dualSelmerStructure B (twAugmentedSelmer L twLine Q))) =
      Module.finrank k (selmerModule locDual (dualSelmerStructure B L)))
    (hDualBot :
      selmerModule locDual (dualSelmerStructure B (twAugmentedSelmer L twLine Q)) = ⊥) :
    Module.finrank k (selmerModule loc (twAugmentedSelmer L twLine Q)) +
      Module.finrank k (selmerModule locDual (dualSelmerStructure B L)) =
      Module.finrank k (selmerModule loc L) + Q.card := by
  have hGW := SelmerAnnihilation.greenbergWiles_balance_of_exact_poitouTate
    α β γ hα hαβ hβγ hγ hDualObs
  rw [hLocRank] at hGW
  exact SelmerAnnihilation.finrank_selmer_twAugmented_of_dual_eq_bot B loc locDual L twLine hGW
    hDualBot
end TaylorWilesMasterSynthesis

/-! ### 4. Concrete Unconditional End-to-End Arithmetic Witnesses and Sharpness Suite -/

section EndToEndWitnessesAndSharpness
open NumberTheory.ModularityLifting.SelmerAnnihilation (twAugmentedSelmer IsLevelTaylorWilesPlace)
open NumberTheory.ModularityLifting.RegularSemisimpleProjector
  (IsSplitDiagonalizable IsSplitRegularSemisimple IsSpectralIdempotentOf IsRankOneTraceIdempotent)
attribute [local instance] ThorneAdequacy.fact_prime_five
private lemma mat2_ext {R : Type*} {A B : Matrix (Fin 2) (Fin 2) R}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j
  fin_cases i
  · fin_cases j
    · exact h00
    · exact h01
  · fin_cases j
    · exact h10
    · exact h11

/-- Explicit Lagrange rank-one spectral idempotent `Matrix.of ![![1, 4], ![0, 0]] ∈ M_2(ZMod 5)` of
`RegularSemisimpleProjector.frobModFive` for eigenvalue `1`. -/
def frobModFiveProjector : Matrix (Fin 2) (Fin 2) (ZMod 5) := Matrix.of ![![1, 4], ![0, 0]]

/-- `frobModFiveProjector` is idempotent. -/
@[simp] theorem frobModFiveProjector_mul_self :
    frobModFiveProjector * frobModFiveProjector = frobModFiveProjector := by decide

/-- `frobModFiveProjector` has trace `1` in `ZMod 5`. -/
@[simp] theorem trace_frobModFiveProjector : frobModFiveProjector.trace = 1 := by decide

/-- `frobModFiveProjector` is a spectral idempotent of `frobModFive` for eigenvalue `1`. -/
theorem isSpectralIdempotentOf_frobModFiveProjector :
    IsSpectralIdempotentOf RegularSemisimpleProjector.frobModFive frobModFiveProjector 1 := by
  have h1 : frobModFiveProjector * frobModFiveProjector = frobModFiveProjector :=
    frobModFiveProjector_mul_self
  have h2 : RegularSemisimpleProjector.frobModFive * frobModFiveProjector =
      (1 : ZMod 5) • frobModFiveProjector := by decide
  have h3 : frobModFiveProjector * RegularSemisimpleProjector.frobModFive =
      (1 : ZMod 5) • frobModFiveProjector := by decide
  have hlin : frobModFiveProjector =
      (3 : ZMod 5) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 5)) +
        (3 : ZMod 5) • RegularSemisimpleProjector.frobModFive := by decide
  refine ⟨h1, h2, h3, ?_⟩
  rw [hlin]
  exact add_mem (Subalgebra.smul_mem _ (one_mem _) 3)
    (Subalgebra.smul_mem _ (Algebra.self_mem_adjoin_singleton (ZMod 5) _) 3)

/-- `frobModFiveProjector` is a rank-one trace-`1` idempotent over `ZMod 5`. -/
theorem isRankOneTraceIdempotent_frobModFiveProjector :
    IsRankOneTraceIdempotent frobModFiveProjector :=
  ⟨frobModFiveProjector_mul_self, trace_frobModFiveProjector⟩

/-- **End-to-End Rank-2 Non-Abelian Dihedral $D_8 \le \mathrm{GL}_2(\mathbb{F}_5)$ Master Witness**:
unconditionally packages (a) Thorne adequacy, cardinality $8$, non-abelianity, scalar centralizer,
and Mazur $(H_4)$ for $D_8(\mathbb{F}_5)$, (b) non-degeneracy of `adZeroTraceBilin`,
scalar-traceless splitting, $\dim_{\mathbb{F}_5} \mathfrak{sl}_2(\mathbb{F}_5) = 3$, and Chevalley
Gram determinant $3$, (c) split regular semisimplicity and polynomial rank-one spectral projector
for `frobModFive`, (d) level-$1$ ($Q_1 = \{11, 41\}$), level-$2$ ($Q_2 = \{101, 151\}$), and
arbitrary-level-$N$ rank-$2$ dual Selmer annihilation, and (e) singleton $|Q| = 1 < 2$ sharpness. -/
theorem dihedralEight_zmod_five_endToEnd_witness :
    (ThorneAdequacy.IsThorneAdequate (ZMod 5) (ThorneAdequacy.dihedralEightSubgroup (ZMod 5)) ∧
      Nat.card (ThorneAdequacy.dihedralEightSubgroup (ZMod 5)) = 8 ∧
      ThorneAdequacy.swapGL (ZMod 5) * ThorneAdequacy.reflGL (ZMod 5) ≠
        ThorneAdequacy.reflGL (ZMod 5) * ThorneAdequacy.swapGL (ZMod 5) ∧
      HasScalarCentralizer (ThorneAdequacy.dihedralEightSubgroup (ZMod 5)).subtype ∧
      SatisfiesH4
        (deformationFunctor (Λ := ZMod 5)
          (ThorneAdequacy.dihedralEightSubgroup (ZMod 5)).subtype)) ∧
    ((TraceZeroPairing.adZeroTraceBilin (ZMod 5) 2).Nondegenerate ∧
      IsCompl (TraceZeroPairing.scalarMatrixSubmodule (ZMod 5) 2)
        (TraceZeroPairing.traceZeroSubmodule (ZMod 5) 2) ∧
      Module.finrank (ZMod 5) (TraceZeroPairing.traceZeroSubmodule (ZMod 5) 2) = 3 ∧
      (LinearMap.BilinForm.toMatrix (TraceZeroPairing.chevalleyBasis (ZMod 5))
        (TraceZeroPairing.adZeroTraceBilin (ZMod 5) 2)).det = 3) ∧
    (IsSplitRegularSemisimple (ZMod 5) RegularSemisimpleProjector.frobModFive ∧
      IsSpectralIdempotentOf RegularSemisimpleProjector.frobModFive frobModFiveProjector 1 ∧
      IsRankOneTraceIdempotent frobModFiveProjector) ∧
    ((IsLevelTaylorWilesPlace id 5 1 11 ∧ IsLevelTaylorWilesPlace id 5 1 41 ∧
        ({11, 41} : Finset ℕ).card = 2 ∧
        selmerModule SelmerAnnihilation.zmodFiveSplitLocDual
          (dualSelmerStructure SelmerAnnihilation.zmodFivePrimePairing
            (twAugmentedSelmer (strictSelmerStructure (Hloc := fun _ : ℕ ↦ ZMod 5))
              SelmerAnnihilation.zmodFivePrimeLine {11, 41})) = ⊥) ∧
      (IsLevelTaylorWilesPlace id 5 2 101 ∧ IsLevelTaylorWilesPlace id 5 2 151 ∧
        ({101, 151} : Finset ℕ).card = 2 ∧
        selmerModule SelmerAnnihilation.zmodFiveSplitLocDual
          (dualSelmerStructure SelmerAnnihilation.zmodFivePrimePairing
            (twAugmentedSelmer (strictSelmerStructure (Hloc := fun _ : ℕ ↦ ZMod 5))
              SelmerAnnihilation.zmodFivePrimeLine {101, 151})) = ⊥) ∧
      (∀ (N : ℕ) (S_bad : Finset ℕ), ∃ Q_N : Finset ℕ,
        Disjoint Q_N S_bad ∧ Q_N.card = 2 ∧ (∀ q ∈ Q_N, IsLevelTaylorWilesPlace id 5 N q) ∧
        selmerModule SelmerAnnihilation.zmodFiveSplitLocDual
          (dualSelmerStructure SelmerAnnihilation.zmodFivePrimePairing
            (twAugmentedSelmer (strictSelmerStructure (Hloc := fun _ : ℕ ↦ ZMod 5))
              SelmerAnnihilation.zmodFivePrimeLine Q_N)) = ⊥)) ∧
    (∀ q : ℕ, selmerModule SelmerAnnihilation.zmodFiveSplitLocDual
      (dualSelmerStructure SelmerAnnihilation.zmodFivePrimePairing
        (twAugmentedSelmer (strictSelmerStructure (Hloc := fun _ : ℕ ↦ ZMod 5))
          SelmerAnnihilation.zmodFivePrimeLine {q})) ≠ ⊥) := by
  have h2ne : (2 : ZMod 5) ≠ 0 := by decide
  have hadq := ThorneAdequacy.isThorneAdequate_dihedralEight_zmod_five
  have hle : ThorneAdequacy.dihedralEightSubgroup (ZMod 5) ≤
      (ThorneAdequacy.dihedralEightSubgroup (ZMod 5)).subtype.range := by
    rw [Subgroup.range_subtype]
  refine ⟨⟨hadq, ThorneAdequacy.natCard_dihedralEightSubgroup h2ne,
      ThorneAdequacy.swapGL_mul_reflGL_ne_reflGL_mul_swapGL h2ne,
      ThorneAdequacy.hasScalarCentralizer_of_exists_isThorneAdequate_le_range hadq hle,
      ThorneAdequacy.h4_deformationFunctor_of_exists_isThorneAdequate_le_range hadq hle⟩,
    TraceZeroPairing.nondegenerate_adZeroTraceBilin_zmod_five_two,
    ⟨RegularSemisimpleProjector.isSplitRegularSemisimple_frobModFive,
      isSpectralIdempotentOf_frobModFiveProjector, isRankOneTraceIdempotent_frobModFiveProjector⟩,
    ⟨SelmerAnnihilation.zmodFiveSplit_dual_eq_bot_eleven_fortyOne,
      SelmerAnnihilation.zmodFiveSplit_dual_eq_bot_level_two,
      SelmerAnnihilation.exists_zmodFiveSplit_level_prime_set⟩,
    SelmerAnnihilation.zmodFiveSplit_dual_ne_bot_singleton⟩

/-- **Characteristic-Zero End-to-End Rank-2 Master Witness over $\mathbb{Q}$**: unconditionally
packages Thorne adequacy and Mazur $(H_4)$ for $D_8(\mathbb{Q})$, non-degeneracy and dimension $3$
of $\mathfrak{sl}_2(\mathbb{Q})$ with Chevalley Gram determinant $-2$, split regular semisimplicity
and polynomial rank-one spectral projector of `upperTriRatTwo`, explicit level-$1$ ($Q_1 = \{11,
31\}$) and arbitrary-level-$N$ rank-$2$ Vandermonde dual Selmer annihilation, and singleton
sharpness. -/
theorem dihedralEight_rat_endToEnd_witness :
    (ThorneAdequacy.IsThorneAdequate ℚ (ThorneAdequacy.dihedralEightSubgroup ℚ) ∧
      Nat.card (ThorneAdequacy.dihedralEightSubgroup ℚ) = 8 ∧
      HasScalarCentralizer (ThorneAdequacy.dihedralEightSubgroup ℚ).subtype ∧
      SatisfiesH4 (deformationFunctor (Λ := ℚ) (ThorneAdequacy.dihedralEightSubgroup ℚ).subtype)) ∧
    ((TraceZeroPairing.adZeroTraceBilin ℚ 2).Nondegenerate ∧
      IsCompl (TraceZeroPairing.scalarMatrixSubmodule ℚ 2)
        (TraceZeroPairing.traceZeroSubmodule ℚ 2) ∧
      Module.finrank ℚ (TraceZeroPairing.traceZeroSubmodule ℚ 2) = 3 ∧
      (LinearMap.BilinForm.toMatrix (TraceZeroPairing.chevalleyBasis ℚ)
        (TraceZeroPairing.adZeroTraceBilin ℚ 2)).det = -2) ∧
    (IsSplitRegularSemisimple ℚ RegularSemisimpleProjector.upperTriRatTwo ∧
      IsSpectralIdempotentOf RegularSemisimpleProjector.upperTriRatTwo
        RegularSemisimpleProjector.upperTriRatTwoProjectorZero 2 ∧
      IsRankOneTraceIdempotent RegularSemisimpleProjector.upperTriRatTwoProjectorZero) ∧
    ((IsLevelTaylorWilesPlace id 5 1 11 ∧ IsLevelTaylorWilesPlace id 5 1 31 ∧
        ({11, 31} : Finset ℕ).card = 2 ∧
        selmerModule SelmerAnnihilation.ratVandermondeLocDual
          (dualSelmerStructure SelmerAnnihilation.ratPrimePairing
            (twAugmentedSelmer (strictSelmerStructure (Hloc := fun _ : ℕ ↦ ℚ))
              SelmerAnnihilation.ratPrimeLine {11, 31})) = ⊥) ∧
      (∀ (N : ℕ) (S_bad : Finset ℕ), ∃ Q_N : Finset ℕ,
        Disjoint Q_N S_bad ∧ Q_N.card = 2 ∧ (∀ q ∈ Q_N, IsLevelTaylorWilesPlace id 5 N q) ∧
        selmerModule SelmerAnnihilation.ratVandermondeLocDual
          (dualSelmerStructure SelmerAnnihilation.ratPrimePairing
            (twAugmentedSelmer (strictSelmerStructure (Hloc := fun _ : ℕ ↦ ℚ))
              SelmerAnnihilation.ratPrimeLine Q_N)) = ⊥)) ∧
    (∀ q : ℕ, selmerModule SelmerAnnihilation.ratVandermondeLocDual
      (dualSelmerStructure SelmerAnnihilation.ratPrimePairing
        (twAugmentedSelmer (strictSelmerStructure (Hloc := fun _ : ℕ ↦ ℚ))
          SelmerAnnihilation.ratPrimeLine {q})) ≠ ⊥) := by
  have hadq := ThorneAdequacy.isThorneAdequate_dihedralEight_rat
  have hle : ThorneAdequacy.dihedralEightSubgroup ℚ ≤
      (ThorneAdequacy.dihedralEightSubgroup ℚ).subtype.range := by
    rw [Subgroup.range_subtype]
  have hrat := TraceZeroPairing.nondegenerate_adZeroTraceBilin_rat_two
  have hvand := SelmerAnnihilation.ratVandermonde_dual_eq_bot_eleven_thirtyOne
  refine ⟨⟨hadq, ThorneAdequacy.natCard_dihedralEightSubgroup two_ne_zero,
      ThorneAdequacy.hasScalarCentralizer_of_exists_isThorneAdequate_le_range hadq hle,
      ThorneAdequacy.h4_deformationFunctor_of_exists_isThorneAdequate_le_range hadq hle⟩,
    ⟨hrat.1, hrat.2.1, TraceZeroPairing.finrank_traceZeroSubmodule_rat_two,
      TraceZeroPairing.det_toMatrix_chevalleyBasis_adZeroTraceBilin ℚ⟩,
    ⟨RegularSemisimpleProjector.isSplitRegularSemisimple_upperTriRatTwo,
      RegularSemisimpleProjector.isSpectralIdempotentOf_upperTriRatTwoProjectorZero,
      RegularSemisimpleProjector.isRankOneTraceIdempotent_upperTriRatTwoProjectorZero⟩,
    ⟨⟨hvand.1, hvand.2.1, hvand.2.2.1, hvand.2.2.2.1⟩,
      SelmerAnnihilation.exists_ratVandermonde_level_prime_set⟩,
    SelmerAnnihilation.ratVandermonde_dual_ne_bot_singleton⟩

private def diagNegOneGL (k : Type*) [Field k] : GeneralLinearGroup (Fin 2) k :=
  ⟨Matrix.of ![![1, 0], ![0, -1]],
    Matrix.of ![![1, 0], ![0, -1]],
    mat2_ext (by simp) (by simp) (by simp) (by simp),
    mat2_ext (by simp) (by simp) (by simp) (by simp)⟩

private def upperUnitShearGL (k : Type*) [Field k] : GeneralLinearGroup (Fin 2) k :=
  ⟨Matrix.of ![![1, 1], ![0, 1]],
    Matrix.of ![![1, -1], ![0, 1]],
    mat2_ext (by simp) (by simp) (by simp) (by simp),
    mat2_ext (by simp) (by simp) (by simp) (by simp)⟩

/-- Over any field $k$ with `(2 : k) ≠ 0`, the reducible upper-triangular Borel subgroup
`borelTwoSubgroup k` nevertheless has scalar centralizer in $M_2(k)$. -/
theorem hasScalarCentralizer_borelTwoSubgroup {k : Type*} [Field k] (h2 : (2 : k) ≠ 0) :
    HasScalarCentralizer (ThorneAdequacy.borelTwoSubgroup k).subtype := by
  rw [hasScalarCentralizer_iff]
  intro C hC
  have hd_comm := hC ⟨diagNegOneGL k, ThorneAdequacy.mem_borelTwoSubgroup_iff.mpr rfl⟩
  have hu_comm := hC ⟨upperUnitShearGL k, ThorneAdequacy.mem_borelTwoSubgroup_iff.mpr rfl⟩
  have h01_eq : C 0 1 = -C 0 1 := by
    simpa [diagNegOneGL, Matrix.mul_apply, Fin.sum_univ_two] using
      congrArg (fun M : Matrix (Fin 2) (Fin 2) k ↦ M 0 1) hd_comm
  have h10_eq : -C 1 0 = C 1 0 := by
    simpa [diagNegOneGL, Matrix.mul_apply, Fin.sum_univ_two] using
      congrArg (fun M : Matrix (Fin 2) (Fin 2) k ↦ M 1 0) hd_comm
  have hm01 : (2 : k) * C 0 1 = 0 := by linear_combination h01_eq
  have hm10 : (2 : k) * C 1 0 = 0 := by linear_combination -h10_eq
  have h01 : C 0 1 = 0 := (mul_eq_zero.mp hm01).resolve_left h2
  have h10 : C 1 0 = 0 := (mul_eq_zero.mp hm10).resolve_left h2
  have hdiag_eq : C 0 1 + C 1 1 = C 0 0 + C 0 1 := by
    simpa [upperUnitShearGL, Matrix.mul_apply, Fin.sum_univ_two] using
      congrArg (fun M : Matrix (Fin 2) (Fin 2) k ↦ M 0 1) hu_comm
  have h11 : C 1 1 = C 0 0 := by linear_combination hdiag_eq
  exact ⟨C 0 0, mat2_ext (by simp) (by simp [h01]) (by simp [h10]) (by simp [h11])⟩

/-- **Strict Separation Between Mazur Scalar Rigidity and Thorne Adequacy**: whenever `(2 : k) ≠ 0`,
`borelTwoSubgroup k` satisfies `HasScalarCentralizer` and Schlessinger's Condition $(H_4)$ on its
deformation functor, yet fails `IsThorneAdequate k` because its semisimple elements cannot span
$M_2(k)$. -/
theorem borelTwoSubgroup_h4_yet_not_isThorneAdequate
    {Λ k : Type*} [CommRing Λ] [Field k] [Algebra Λ k] (h2 : (2 : k) ≠ 0) :
    HasScalarCentralizer (ThorneAdequacy.borelTwoSubgroup k).subtype ∧
      SatisfiesH4 (deformationFunctor (Λ := Λ) (ThorneAdequacy.borelTwoSubgroup k).subtype) ∧
      ¬ ThorneAdequacy.IsThorneAdequate k (ThorneAdequacy.borelTwoSubgroup k) := by
  have hscal := hasScalarCentralizer_borelTwoSubgroup h2
  exact ⟨hscal, satisfiesH4_deformationFunctor_of_hasScalarCentralizer hscal,
    ThorneAdequacy.not_isThorneAdequate_borelTwoSubgroup k⟩

/-- Over every field $k$, the upper unipotent subgroup `unipotentTwoSubgroup k` fails
`HasScalarCentralizer` because it is abelian and commutes with `Matrix.of ![![1, 1], ![0, 1]]`. -/
theorem not_hasScalarCentralizer_unipotentTwoSubgroup (k : Type*) [Field k] :
    ¬ HasScalarCentralizer (ThorneAdequacy.unipotentTwoSubgroup k).subtype := by
  rw [hasScalarCentralizer_iff]
  intro hscal
  let U : Matrix (Fin 2) (Fin 2) k := Matrix.of ![![1, 1], ![0, 1]]
  have hcomm : ∀ g : ThorneAdequacy.unipotentTwoSubgroup k,
      (g.1 : Matrix (Fin 2) (Fin 2) k) * U = U * (g.1 : Matrix (Fin 2) (Fin 2) k) := fun g ↦ by
    obtain ⟨h00, h11, h10⟩ := ThorneAdequacy.mem_unipotentTwoSubgroup_iff.mp g.2
    exact mat2_ext (by simp [U, Matrix.mul_apply, Fin.sum_univ_two, h00, h10])
      (by simp [U, Matrix.mul_apply, Fin.sum_univ_two, h00, h11, add_comm])
      (by simp [U, Matrix.mul_apply, Fin.sum_univ_two, h10, h11])
      (by simp [U, Matrix.mul_apply, Fin.sum_univ_two, h10, h11])
  obtain ⟨c, hc⟩ := hscal U hcomm
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) k ↦ M 0 1) hc
  simp [U] at h01

/-- **Universal Unipotent Shear Projector Sharpness**: over every field $k$, the unipotent shear
`shearTwo k` is neither split diagonalizable nor split regular semisimple, and
`Algebra.adjoin k {shearTwo k}` contains no rank-one trace-`1` idempotent. -/
theorem sharpness_unipotent_shear (k : Type*) [Field k] :
    ¬ RegularSemisimpleProjector.IsSplitDiagonalizable k
        (RegularSemisimpleProjector.shearTwo k) ∧
      ¬ RegularSemisimpleProjector.IsSplitRegularSemisimple k
        (RegularSemisimpleProjector.shearTwo k) ∧
      ¬ ∃ e ∈ Algebra.adjoin k {RegularSemisimpleProjector.shearTwo k},
        RegularSemisimpleProjector.IsRankOneTraceIdempotent e :=
  ⟨RegularSemisimpleProjector.not_isSplitDiagonalizable_shearTwo k,
    RegularSemisimpleProjector.not_isSplitRegularSemisimple_shearTwo k,
    RegularSemisimpleProjector.not_exists_mem_adjoin_shearTwo_isRankOneTraceIdempotent k⟩

/-- **Unified Sharpness Suite across All Four Sub-Pillars**: packages (a) $p \mid n$ (`ZMod 2`,
$n = 2$ and `ZMod 3`, $n = 3$) trace-form degeneracy, failure of scalar-traceless complementation,
and non-vanishing of $H^0(H, \mathrm{ad}^0_2(\mathbb{F}_2))$, (b) Borel and unipotent failures of
Thorne adequacy (`borelTwoSubgroup (ZMod 5)` and `unipotentTwoSubgroup (ZMod 3)`), and (c) unipotent
shear failure of rank-one spectral idempotents over `ZMod 5` and `ZMod 2`. -/
theorem sharpness_traceBilin_and_adequacy :
    (¬ (TraceZeroPairing.adZeroTraceBilin (ZMod 2) 2).Nondegenerate ∧
      ¬ IsCompl (TraceZeroPairing.scalarMatrixSubmodule (ZMod 2) 2)
        (TraceZeroPairing.traceZeroSubmodule (ZMod 2) 2) ∧
      (∀ H : Subgroup (GeneralLinearGroup (Fin 2) (ZMod 2)),
        fixedPointsSubmodule (ZMod 2) H (ThorneAdequacy.AdZeroHMod (ZMod 2) 2 H) ≠ ⊥) ∧
      ¬ (TraceZeroPairing.adZeroTraceBilin (ZMod 3) 3).SeparatingLeft) ∧
    (¬ ThorneAdequacy.IsThorneAdequate (ZMod 5) (ThorneAdequacy.borelTwoSubgroup (ZMod 5)) ∧
      HasScalarCentralizer (ThorneAdequacy.borelTwoSubgroup (ZMod 5)).subtype ∧
      ¬ Subsingleton (FirstCohomology (ThorneAdequacy.unipotentTwoSubgroup (ZMod 3))
        (ThorneAdequacy.TrivialHMod (ZMod 3) (ThorneAdequacy.unipotentTwoSubgroup (ZMod 3)))) ∧
      Submodule.span (ZMod 3)
        (ThorneAdequacy.semisimpleSubgroupCarrier (ZMod 3) 2
          (ThorneAdequacy.unipotentTwoSubgroup (ZMod 3))) ≠ ⊤ ∧
      ¬ ThorneAdequacy.IsThorneAdequate (ZMod 3)
        (ThorneAdequacy.unipotentTwoSubgroup (ZMod 3))) ∧
    (¬ ∃ e ∈ Algebra.adjoin (ZMod 5) {RegularSemisimpleProjector.shearTwo (ZMod 5)},
        RegularSemisimpleProjector.IsRankOneTraceIdempotent e) ∧
    (¬ ∃ e ∈ Algebra.adjoin (ZMod 2) {RegularSemisimpleProjector.shearTwo (ZMod 2)},
        RegularSemisimpleProjector.IsRankOneTraceIdempotent e) := by
  have hunip3 := ThorneAdequacy.not_isThorneAdequate_unipotentTwoSubgroup_zmod_three
  refine ⟨⟨TraceZeroPairing.not_nondegenerate_adZeroTraceBilin_zmod_two,
      TraceZeroPairing.not_isCompl_scalarMatrixSubmodule_traceZeroSubmodule_zmod_two,
      fun H ↦ ThorneAdequacy.fixedPoints_adZero_ne_bot_of_natCast_eq_zero H
        (by decide : 1 ≤ 2) (by decide),
      TraceZeroPairing.not_separatingLeft_adZeroTraceBilin_zmod_three⟩,
    ⟨ThorneAdequacy.not_isThorneAdequate_borelTwoSubgroup (ZMod 5),
      hasScalarCentralizer_borelTwoSubgroup (by decide : (2 : ZMod 5) ≠ 0),
      hunip3.1, hunip3.2.1, hunip3.2.2⟩,
    RegularSemisimpleProjector.not_exists_mem_adjoin_shearTwo_isRankOneTraceIdempotent (ZMod 5),
    RegularSemisimpleProjector.not_exists_mem_adjoin_shearTwo_isRankOneTraceIdempotent (ZMod 2)⟩
end EndToEndWitnessesAndSharpness

end NumberTheory.ModularityLifting.AdequateSubgroupSupply

end
