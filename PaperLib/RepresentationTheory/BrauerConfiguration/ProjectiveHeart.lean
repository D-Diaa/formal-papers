module

public import PaperLib.RepresentationTheory.BrauerConfiguration.MultisetEquivalence
public import PaperLib.RepresentationTheory.BrauerConfiguration.OrbitBranch
public import PaperLib.RingTheory.KrullSchmidt.Multiplicity

import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import TauCeti.RingTheory.Idempotents.Primitive.Decomposition

/-!
# Projective Hearts and Indecomposable Projective Classification

This module develops the heart $\mathrm{rad}(M) / (\mathrm{rad}(M) \cap \mathrm{soc}(M))$ of an
arbitrary left $R$-module $M$ (`Module.heart`), proves that every nontrivial uniserial module over a
ring is indecomposable (`Module.IsUniserial.isIndecomposableModule`), and establishes three core
structural theorems for Brauer configuration algebras $\Lambda_\Gamma(K)$ (following Green and
Schroll, *Brauer configuration algebras: A generalization of Brauer graph algebras*, Bull. Sci.
Math. 141 (2017), 539–572):

1. **Nonvanishing radical square**: over any field $K$ and nondegenerate Brauer configuration
   $\Gamma$ on a finite angle type $H$, every principal projective summand $P(U)$ satisfies
   $\mathrm{rad}_{\Lambda_\Gamma(K)}(R(U)) \neq \bot$ and
   $J(\Lambda_\Gamma(K))^2 \cdot P(U) \neq \bot$ (hence $J(\Lambda_\Gamma(K))^2 \neq \bot$),
   witnessed by the polygon special cycle $\overline{C}_U$.
2. **Projective heart decomposition and Krull–Schmidt summand count**: for each non-truncated angle
   $h \in U$, the image $\overline{M}_h$ of $M_h$ in $\mathrm{heart}(P(U)) =
   \mathrm{rad}(P(U)) / \mathrm{soc}(P(U))$ has $K$-dimension $\ell(h) - 1 \ge 1$, is uniserial and
   indecomposable, and the family $\{\overline{M}_h\}$ forms an internal direct-sum decomposition of
   $\mathrm{heart}(P(U))$. Consequently, the total Krull–Schmidt indecomposable summand count of
   $\mathrm{heart}(P(U))$ equals the number of non-truncated angles in $U$, i.e.
   $\sum_{w \in \Gamma_0,\, w\text{ non-trunc.}} \mathrm{occ}(w, U)$, with the matching formula on
   `MultisetBrauerConfiguration`.
3. **Classification of finitely generated indecomposable projective modules**: two principal
   projective summands $P(U)$ and $P(V)$ are $\Lambda_\Gamma(K)$-linearly equivalent if and only if
   $U = V$, and every finitely generated indecomposable projective left $\Lambda_\Gamma(K)$-module
   is isomorphic to $P(U)$ for a unique polygon $U \in \Gamma_1$.

## Main declarations

- Module heart and uniserial indecomposability: `Module.heart`, `Module.heart_def`,
  `Module.mkHeart`, `LinearEquiv.heartCongr`, `Module.IsUniserial.isIndecomposableModule`.
- Nonvanishing radical square: `BrauerConfiguration.jacobson_projRadical_ne_bot`,
  `BrauerConfiguration.jacobson_sq_smul_top_projSummand_ne_bot`,
  `BrauerConfiguration.jacobson_brauerAlgebra_sq_ne_bot`.
- Projective heart decomposition and summand count: `BrauerConfiguration.heartBranchSubmodule`,
  `BrauerConfiguration.orbitBranchQuotSocleEquivHeartBranch`,
  `BrauerConfiguration.finrank_heartBranchSubmodule`,
  `BrauerConfiguration.isIndecomposableModule_heartBranchSubmodule`,
  `BrauerConfiguration.iSupIndep_heartBranchSubmodule`,
  `BrauerConfiguration.iSup_heartBranchSubmodule_eq_top`,
  `BrauerConfiguration.isInternal_heartBranchSubmodule`,
  `BrauerConfiguration.projHeartDirectSumEquiv`,
  `BrauerConfiguration.indecomposableSummandCount_heart_projSummand`,
  `BrauerConfiguration.indecomposableSummandCount_heart_projSummand_eq_sum_occ`,
  `MultisetBrauerConfiguration.indecomposableSummandCount_heart_projSummand`.
- Indecomposable projective classification: `BrauerConfiguration.brauerAlgebraDirectSumEquiv`,
  `BrauerConfiguration.nonempty_projSummand_linearEquiv_iff`,
  `BrauerConfiguration.existsUnique_projSummand_linearEquiv`.
-/

public section

/-! ### 1. Module Heart, Linear Equivalence Transfer, and Uniserial Indecomposability -/

namespace Module

/-- The **heart** $\mathrm{rad}(M) / (\mathrm{rad}(M) \cap \mathrm{soc}(M))$ of a left `R`-module
`M`, defined as the quotient of `Module.jacobson R M` by the pullback of `TauCeti.socle R M` along
the submodule inclusion `(Module.jacobson R M).subtype`. -/
@[expose] def heart (R M : Type*) [Ring R] [AddCommGroup M] [Module R M] : Type _ :=
  ↥(Module.jacobson R M) ⧸ (TauCeti.socle R M).comap (Module.jacobson R M).subtype

/-- Definitional unfolding of `Module.heart`. -/
theorem heart_def (R M : Type*) [Ring R] [AddCommGroup M] [Module R M] :
    Module.heart R M =
      (↥(Module.jacobson R M) ⧸ (TauCeti.socle R M).comap (Module.jacobson R M).subtype) :=
  rfl

/-- Additive commutative group structure on `Module.heart R M`. -/
instance instAddCommGroupHeart (R M : Type*) [Ring R] [AddCommGroup M] [Module R M] :
    AddCommGroup (Module.heart R M) :=
  inferInstanceAs (AddCommGroup
    (↥(Module.jacobson R M) ⧸ (TauCeti.socle R M).comap (Module.jacobson R M).subtype))

/-- Left `R`-module structure on `Module.heart R M`. -/
instance instModuleHeart (R M : Type*) [Ring R] [AddCommGroup M] [Module R M] :
    Module R (Module.heart R M) :=
  inferInstanceAs (Module R
    (↥(Module.jacobson R M) ⧸ (TauCeti.socle R M).comap (Module.jacobson R M).subtype))

/-- Base `k`-module structure on `Module.heart R M` along an algebra scalar tower `k → R → M`. -/
instance instModuleHeartOfTower (k R M : Type*) [CommSemiring k] [Ring R] [Algebra k R]
    [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M] :
    Module k (Module.heart R M) :=
  inferInstanceAs (Module k
    (↥(Module.jacobson R M) ⧸ (TauCeti.socle R M).comap (Module.jacobson R M).subtype))

/-- Scalar-tower compatibility `IsScalarTower k R (Module.heart R M)`. -/
instance instIsScalarTowerHeart (k R M : Type*) [CommSemiring k] [Ring R] [Algebra k R]
    [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M] :
    IsScalarTower k R (Module.heart R M) :=
  inferInstanceAs (IsScalarTower k R
    (↥(Module.jacobson R M) ⧸ (TauCeti.socle R M).comap (Module.jacobson R M).subtype))

/-- A Noetherian module has Noetherian heart. -/
instance instIsNoetherianHeart (R M : Type*) [Ring R] [AddCommGroup M] [Module R M]
    [IsNoetherian R M] : IsNoetherian R (Module.heart R M) :=
  inferInstanceAs (IsNoetherian R
    (↥(Module.jacobson R M) ⧸ (TauCeti.socle R M).comap (Module.jacobson R M).subtype))

/-- An Artinian module has Artinian heart. -/
instance instIsArtinianHeart (R M : Type*) [Ring R] [AddCommGroup M] [Module R M]
    [IsArtinian R M] : IsArtinian R (Module.heart R M) :=
  inferInstanceAs (IsArtinian R
    (↥(Module.jacobson R M) ⧸ (TauCeti.socle R M).comap (Module.jacobson R M).subtype))

/-- Finite-dimensionality over a field `K` passes from `M` to `Module.heart R M`. -/
instance instFiniteDimensionalHeart (K R M : Type*) [Field K] [Ring R] [Algebra K R]
    [AddCommGroup M] [Module K M] [Module R M] [IsScalarTower K R M] [FiniteDimensional K M] :
    FiniteDimensional K (Module.heart R M) := by
  let _ : FiniteDimensional K ↥(Module.jacobson R M) :=
    FiniteDimensional.finiteDimensional_submodule ((Module.jacobson R M).restrictScalars K)
  exact Module.Finite.quotient K
    (((TauCeti.socle R M).comap (Module.jacobson R M).subtype).restrictScalars K)

/-- A subsingleton module has subsingleton heart. -/
instance instSubsingletonHeart (R M : Type*) [Ring R] [AddCommGroup M] [Module R M]
    [Subsingleton M] : Subsingleton (Module.heart R M) :=
  inferInstanceAs (Subsingleton
    (↥(Module.jacobson R M) ⧸ (TauCeti.socle R M).comap (Module.jacobson R M).subtype))

/-- Canonical quotient `R`-linear projection from `Module.jacobson R M` onto `Module.heart R M`. -/
@[expose] def mkHeart (R M : Type*) [Ring R] [AddCommGroup M] [Module R M] :
    ↥(Module.jacobson R M) →ₗ[R] Module.heart R M :=
  ((TauCeti.socle R M).comap (Module.jacobson R M).subtype).mkQ

/-- Definitional unfolding of `Module.mkHeart`. -/
theorem mkHeart_def (R M : Type*) [Ring R] [AddCommGroup M] [Module R M] :
    Module.mkHeart R M = ((TauCeti.socle R M).comap (Module.jacobson R M).subtype).mkQ :=
  rfl

/-- The quotient projection `Module.mkHeart R M` is surjective. -/
theorem mkHeart_surjective (R M : Type*) [Ring R] [AddCommGroup M] [Module R M] :
    Function.Surjective (Module.mkHeart R M) :=
  Submodule.mkQ_surjective _

/-- Kernel of `Module.mkHeart R M`. -/
@[simp, grind =]
theorem ker_mkHeart (R M : Type*) [Ring R] [AddCommGroup M] [Module R M] :
    LinearMap.ker (Module.mkHeart R M) =
      (TauCeti.socle R M).comap (Module.jacobson R M).subtype :=
  Submodule.ker_mkQ _

/-- An element `x` of `Module.jacobson R M` maps to `0` in `Module.heart R M` if and only if
`(x : M)` lies in `TauCeti.socle R M`. -/
@[simp, grind =]
theorem mkHeart_eq_zero_iff {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {x : ↥(Module.jacobson R M)} :
    Module.mkHeart R M x = 0 ↔ (x : M) ∈ TauCeti.socle R M :=
  Submodule.Quotient.mk_eq_zero _

/-- Every nontrivial uniserial module over a ring is indecomposable: since its submodule lattice is
linearly ordered, any complementary pair `(P, Q)` satisfies `P ≤ Q` or `Q ≤ P`, forcing `P = ⊥` or
`Q = ⊥`. -/
theorem IsUniserial.isIndecomposableModule {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [Module.IsUniserial R M] [Nontrivial M] : TauCeti.IsIndecomposableModule R M :=
  TauCeti.isIndecomposableModule_of_forall_isCompl fun P Q hPQ ↦ by
    rcases Module.IsUniserial.le_total P Q with hle | hle
    · exact Or.inl ((inf_eq_left.mpr hle).symm.trans hPQ.disjoint.eq_bot)
    · exact Or.inr ((inf_eq_right.mpr hle).symm.trans hPQ.disjoint.eq_bot)

end Module

namespace LinearEquiv

section HeartCongr

variable {R M N P : Type*} [Ring R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

private def jacobsonCongr (e : M ≃ₗ[R] N) :
    ↥(Module.jacobson R M) ≃ₗ[R] ↥(Module.jacobson R N) where
  toFun x := ⟨e x.1, Module.map_jacobson_linearEquiv e ▸ Submodule.mem_map_of_mem x.2⟩
  invFun y := ⟨e.symm y.1, Module.map_jacobson_linearEquiv e.symm ▸ Submodule.mem_map_of_mem y.2⟩
  map_add' x y := Subtype.ext (map_add e x.1 y.1)
  map_smul' r x := Subtype.ext (map_smul e r x.1)
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)

private lemma map_comap_socle_jacobsonCongr (e : M ≃ₗ[R] N) :
    Submodule.map (jacobsonCongr e : ↥(Module.jacobson R M) →ₗ[R] ↥(Module.jacobson R N))
      ((TauCeti.socle R M).comap (Module.jacobson R M).subtype) =
      (TauCeti.socle R N).comap (Module.jacobson R N).subtype := by
  ext y
  simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype]
  refine ⟨?_, fun hy ↦ ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact TauCeti.map_socle_linearEquiv e ▸ Submodule.mem_map_of_mem hx
  · refine ⟨(jacobsonCongr e).symm y, ?_, (jacobsonCongr e).apply_symm_apply y⟩
    exact TauCeti.map_socle_linearEquiv e.symm ▸ Submodule.mem_map_of_mem hy

/-- Canonical `R`-linear equivalence `Module.heart R M ≃ₗ[R] Module.heart R N` induced by an
`R`-linear equivalence `e : M ≃ₗ[R] N`. -/
def heartCongr (e : M ≃ₗ[R] N) : Module.heart R M ≃ₗ[R] Module.heart R N :=
  Submodule.Quotient.equiv
    ((TauCeti.socle R M).comap (Module.jacobson R M).subtype)
    ((TauCeti.socle R N).comap (Module.jacobson R N).subtype)
    (jacobsonCongr e) (map_comap_socle_jacobsonCongr e)

/-- Definitional characterization of `LinearEquiv.heartCongr` on quotient classes. -/
theorem heartCongr_def (e : M ≃ₗ[R] N) (x : ↥(Module.jacobson R M)) :
    e.heartCongr (Module.mkHeart R M x) =
      Module.mkHeart R N ⟨e x.1,
        Module.map_jacobson_linearEquiv e ▸ Submodule.mem_map_of_mem x.2⟩ := by
  change (Submodule.Quotient.equiv _ _ (jacobsonCongr e) (map_comap_socle_jacobsonCongr e))
    (Submodule.Quotient.mk x) = _
  rw [Submodule.Quotient.equiv_apply]
  rfl

@[simp, grind =]
theorem heartCongr_mkHeart (e : M ≃ₗ[R] N) (x : ↥(Module.jacobson R M)) :
    e.heartCongr (Module.mkHeart R M x) =
      Module.mkHeart R N ⟨e x.1,
        Module.map_jacobson_linearEquiv e ▸ Submodule.mem_map_of_mem x.2⟩ :=
  e.heartCongr_def x

@[simp, grind =]
theorem heartCongr_refl :
    (LinearEquiv.refl R M).heartCongr = LinearEquiv.refl R (Module.heart R M) := by
  ext x
  obtain ⟨x, rfl⟩ := Module.mkHeart_surjective R M x
  rw [heartCongr_mkHeart]
  rfl

@[simp, grind =]
theorem heartCongr_symm (e : M ≃ₗ[R] N) :
    e.heartCongr.symm = e.symm.heartCongr := by
  ext y
  obtain ⟨y, rfl⟩ := Module.mkHeart_surjective R N y
  apply e.heartCongr.injective
  rw [LinearEquiv.apply_symm_apply, heartCongr_mkHeart, heartCongr_mkHeart]
  congr 1
  exact Subtype.ext (e.apply_symm_apply y.1).symm

@[simp, grind =]
theorem heartCongr_trans (e₁ : M ≃ₗ[R] N) (e₂ : N ≃ₗ[R] P) :
    (e₁.trans e₂).heartCongr = e₁.heartCongr.trans e₂.heartCongr := by
  ext x
  obtain ⟨x, rfl⟩ := Module.mkHeart_surjective R M x
  simp only [LinearEquiv.trans_apply, heartCongr_mkHeart]

end HeartCongr

end LinearEquiv

/-! ### 2. Nonvanishing Radical Square of Projective Summands -/

namespace BrauerConfiguration

open TauCeti TauCeti.PathAlgebra TauCeti.Quiver

/-- Computable decidability of `BrauerConfiguration.IsTruncated` on finite decidable angle types. -/
instance instDecidablePredIsTruncated {H : Type*} [Fintype H] [DecidableEq H]
    (Γ : BrauerConfiguration H) : DecidablePred Γ.IsTruncated :=
  fun w ↦ decidable_of_iff
    (Γ.m w * (Finset.univ.filter fun h : H ↦ Γ.s h = w).card = 1) <| by
      rw [Γ.isTruncated_iff, Γ.valency_eq_card_vertexFinset, Γ.vertexFinset_def]

section RadicalSquare

variable (K : Type*) [Field K] {H : Type*} [Finite H] (Γ : BrauerConfiguration H)
  [Γ.IsNondegenerate] (U : Γ.Polygon)

omit [Γ.IsNondegenerate] in
private lemma arrowElem_mem_jacobson_brauerAlgebra (h : H) (ht : ¬ Γ.IsTruncated (Γ.s h)) :
    Γ.arrowElem K h ht ∈ Ring.jacobson (Γ.BrauerAlgebra K) := by
  rw [Γ.jacobson_brauerAlgebra_eq_map_arrowIdeal K, arrowElem_def, mkQBrauerAlgebra_eq_mk]
  exact Ideal.mem_map_of_mem _ (ofArrow_mem_arrowIdeal (Γ.arrowOfAngle h ht))

omit [Γ.IsNondegenerate] in
private lemma orbitElem_mem_jacobson_brauerAlgebra_of_pos (h : H) (ht : ¬ Γ.IsTruncated (Γ.s h))
    {m : ℕ} (hm : 0 < m) : Γ.orbitElem K h ht m ∈ Ring.jacobson (Γ.BrauerAlgebra K) := by
  rw [Γ.jacobson_brauerAlgebra_eq_map_arrowIdeal K, orbitElem_def, mkQBrauerAlgebra_eq_mk]
  refine Ideal.mem_map_of_mem _ (ofPath_mem_arrowIdeal ?_)
  rwa [Γ.length_orbitTotalPath]

private lemma polygonSpecialCycle_mem_jacobson_sq :
    Γ.polygonSpecialCycle K U ∈ Ring.jacobson (Γ.BrauerAlgebra K) ^ 2 := by
  set h₀ := Γ.repAngle U
  have ht₀ : ¬ Γ.IsTruncated (Γ.s h₀) := Γ.not_isTruncated_repAngle U
  have h2 : 2 ≤ Γ.specialCycleLength h₀ :=
    (Γ.two_le_specialCycleLength_iff_not_isTruncated h₀).mpr ht₀
  have hfact : Γ.polygonSpecialCycle K U =
      Γ.arrowElem K ((Γ.σ ^ (Γ.specialCycleLength h₀ - 1)) h₀)
        (Γ.not_isTruncated_σ_pow ht₀ (Γ.specialCycleLength h₀ - 1)) *
      Γ.orbitElem K h₀ ht₀ (Γ.specialCycleLength h₀ - 1) := by
    rw [← Γ.orbitElem_succ K h₀ ht₀ (Γ.specialCycleLength h₀ - 1),
      Nat.sub_add_cancel (by omega), Γ.orbitElem_specialCycleLength K,
      Γ.specialCycleClass_eq_polygonSpecialCycle K h₀ ht₀, Γ.repAngle_polygonOf U]
  rw [hfact]
  rw [show (2 : ℕ) = 1 + 1 from rfl, Submodule.pow_succ, Submodule.pow_one]
  exact Ideal.mul_mem_mul
    (arrowElem_mem_jacobson_brauerAlgebra K Γ _ _)
    (orbitElem_mem_jacobson_brauerAlgebra_of_pos K Γ h₀ ht₀ (by omega))

private lemma properOrbit_eq_of_eq {A : Type*} {Γ₀ : BrauerConfiguration A}
    {h : A} {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm₁' : m₁ < Γ₀.specialCycleLength h)
    (hm₂ : 0 < m₂) (hm₂' : m₂ < Γ₀.specialCycleLength h) (heq : m₁ = m₂) :
    (BasisIndex.properOrbit h m₁ hm₁ hm₁' : Γ₀.BasisIndex) =
      BasisIndex.properOrbit h m₂ hm₂ hm₂' := by
  subst heq; rfl

/-- **Nonvanishing radical of $R(U)$**: for every polygon $U \in \Gamma_1$ of a nondegenerate
Brauer configuration $\Gamma$ on a finite angle type $H$,
$\mathrm{rad}_{\Lambda_\Gamma(K)}(R(U)) \neq \bot$. -/
theorem jacobson_projRadical_ne_bot :
    Module.jacobson (Γ.BrauerAlgebra K) (Γ.projRadical K U) ≠ ⊥ := by
  intro hbot
  set h₀ := Γ.repAngle U
  have hp₀ : Γ.polygonOf h₀ = U := Γ.repAngle_polygonOf U
  have ht₀ : ¬ Γ.IsTruncated (Γ.s h₀) := Γ.not_isTruncated_repAngle U
  have h2 : 2 ≤ Γ.specialCycleLength h₀ :=
    (Γ.two_le_specialCycleLength_iff_not_isTruncated h₀).mpr ht₀
  let uPrev : Γ.projRadical K U :=
    ⟨Γ.orbitStepElem K U h₀ hp₀ (Γ.specialCycleLength h₀ - 1),
      Γ.orbitStepElem_mem_projRadical K U h₀ hp₀ _⟩
  let bLast : Γ.BasisIndex :=
    .properOrbit ((Γ.σ ^ (Γ.specialCycleLength h₀ - 1)) h₀) 1 Nat.one_pos
      (by rw [Γ.specialCycleLength_σ_pow]; omega)
  have hbLast_mem : bLast.toAlgebra K ∈ Ring.jacobson (Γ.BrauerAlgebra K) := by
    rw [BasisIndex.toAlgebra_properOrbit (k := K) (ht := Γ.not_isTruncated_σ_pow ht₀ _),
      orbitElem_one]
    exact arrowElem_mem_jacobson_brauerAlgebra K Γ _ _
  have hsmul_mem : bLast.toAlgebra K • uPrev ∈
      Module.jacobson (Γ.BrauerAlgebra K) (Γ.projRadical K U) :=
    Ring.jacobson_smul_top_le (Γ.BrauerAlgebra K) (Γ.projRadical K U)
      (Submodule.smul_mem_smul hbLast_mem Submodule.mem_top)
  rw [hbot, Submodule.mem_bot] at hsmul_mem
  have hval := congrArg (Subtype.val : Γ.projRadical K U → Γ.projSummand K U) hsmul_mem
  simp only [Submodule.coe_smul, ZeroMemClass.coe_zero, uPrev, bLast] at hval
  have hlen_sub : Γ.specialCycleLength h₀ - (Γ.specialCycleLength h₀ - 1) = 1 := by omega
  have hmul := Γ.properOrbit_smul_orbitStepElem K U h₀ hp₀ (by omega)
    (by omega : Γ.specialCycleLength h₀ - 1 < Γ.specialCycleLength h₀) le_rfl
  change (BasisIndex.properOrbit ((Γ.σ ^ (Γ.specialCycleLength h₀ - 1)) h₀)
      (Γ.specialCycleLength h₀ - (Γ.specialCycleLength h₀ - 1)) _ _).toAlgebra K •
      Γ.orbitStepElem K U h₀ hp₀ (Γ.specialCycleLength h₀ - 1) =
    Γ.orbitStepElem K U h₀ hp₀ (Γ.specialCycleLength h₀) at hmul
  have hb_eq : (BasisIndex.properOrbit ((Γ.σ ^ (Γ.specialCycleLength h₀ - 1)) h₀)
      (Γ.specialCycleLength h₀ - (Γ.specialCycleLength h₀ - 1))
      (Nat.sub_pos_of_lt (by omega))
      (by rw [Γ.specialCycleLength_σ_pow]; omega) : Γ.BasisIndex) =
      BasisIndex.properOrbit ((Γ.σ ^ (Γ.specialCycleLength h₀ - 1)) h₀) 1 Nat.one_pos
        (by rw [Γ.specialCycleLength_σ_pow]; omega) :=
    properOrbit_eq_of_eq _ _ _ _ hlen_sub
  rw [hb_eq, hval] at hmul
  rw [Γ.orbitStepElem_specialCycleLength K U h₀ hp₀] at hmul
  exact Γ.projSpecialCycle_ne_zero K U hmul.symm

/-- **Nonvanishing squared radical action on $P(U)$**: for every polygon $U \in \Gamma_1$ of a
nondegenerate Brauer configuration $\Gamma$ on a finite angle type $H$,
$J(\Lambda_\Gamma(K))^2 \cdot P(U) \neq \bot$. -/
theorem jacobson_sq_smul_top_projSummand_ne_bot :
    (Ring.jacobson (Γ.BrauerAlgebra K) ^ 2) •
      (⊤ : Submodule (Γ.BrauerAlgebra K) (Γ.projSummand K U)) ≠ ⊥ := by
  intro hbot
  have hmem : Γ.polygonSpecialCycle K U • Γ.projIdem K U ∈
      (Ring.jacobson (Γ.BrauerAlgebra K) ^ 2) •
        (⊤ : Submodule (Γ.BrauerAlgebra K) (Γ.projSummand K U)) :=
    Submodule.smul_mem_smul (polygonSpecialCycle_mem_jacobson_sq K Γ U) Submodule.mem_top
  have heq : Γ.polygonSpecialCycle K U • Γ.projIdem K U = Γ.projSpecialCycle K U :=
    Subtype.ext ((Γ.mem_projSummand_iff K U).mp (Γ.projSpecialCycle K U).2)
  rw [heq, hbot, Submodule.mem_bot] at hmem
  exact Γ.projSpecialCycle_ne_zero K U hmem

/-- For any nondegenerate Brauer configuration $\Gamma$ on a finite angle type $H$ over a field $K$,
the squared Jacobson radical $J(\Lambda_\Gamma(K))^2$ is nonzero. -/
theorem jacobson_brauerAlgebra_sq_ne_bot :
    Ring.jacobson (Γ.BrauerAlgebra K) ^ 2 ≠ ⊥ := by
  obtain ⟨U⟩ := Γ.polygon_nonempty
  intro hbot
  apply Γ.jacobson_sq_smul_top_projSummand_ne_bot K U
  rw [hbot, Submodule.bot_smul]

end RadicalSquare

/-! ### 3. Heart Branch Decomposition & Krull–Schmidt Summand Count -/

open DirectSum

section HeartDecomposition

variable (K : Type*) [Field K] {H : Type*} [Finite H] (Γ : BrauerConfiguration H)
  [Γ.IsNondegenerate] (U : Γ.Polygon)

/-- The **heart-branch submodule** $\overline{M}_h \le \mathrm{heart}(P(U))$ attached to a
non-truncated angle $h \in U$, defined as the image of
$M_h \cap \mathrm{rad}(P(U)) \le \mathrm{rad}(P(U))$ under `Module.mkHeart`. -/
@[expose] noncomputable def heartBranchSubmodule
    (h : {h : H // Γ.polygonOf h = U ∧ ¬ Γ.IsTruncated (Γ.s h)}) :
    Submodule (Γ.BrauerAlgebra K)
      (Module.heart (Γ.BrauerAlgebra K) (Γ.projSummand K U)) :=
  Submodule.map (Module.mkHeart (Γ.BrauerAlgebra K) (Γ.projSummand K U))
    ((Γ.orbitBranchSubmodule K U h.1 h.2.1).comap
      (Module.jacobson (Γ.BrauerAlgebra K) (Γ.projSummand K U)).subtype)

/-- Definitional unfolding of `BrauerConfiguration.heartBranchSubmodule`. -/
theorem heartBranchSubmodule_def
    (h : {h : H // Γ.polygonOf h = U ∧ ¬ Γ.IsTruncated (Γ.s h)}) :
    Γ.heartBranchSubmodule K U h =
      Submodule.map (Module.mkHeart (Γ.BrauerAlgebra K) (Γ.projSummand K U))
        ((Γ.orbitBranchSubmodule K U h.1 h.2.1).comap
          (Module.jacobson (Γ.BrauerAlgebra K) (Γ.projSummand K U)).subtype) :=
  rfl

private lemma orbitBranchSubmodule_le_jacobson (h : H) (hp : Γ.polygonOf h = U) :
    Γ.orbitBranchSubmodule K U h hp ≤
      Module.jacobson (Γ.BrauerAlgebra K) (Γ.projSummand K U) := by
  rw [Γ.jacobson_projSummand K U]
  exact Γ.orbitBranchSubmodule_le_projRadical K U h hp

/-- Canonical $\Lambda_\Gamma(K)$-linear equivalence identifying the quotient
$M_h / S(U)$ of an orbit branch by the socle with the heart-branch submodule $\overline{M}_h$. -/
noncomputable def orbitBranchQuotSocleEquivHeartBranch
    (h : {h : H // Γ.polygonOf h = U ∧ ¬ Γ.IsTruncated (Γ.s h)}) :
    (↥(Γ.orbitBranchSubmodule K U h.1 h.2.1) ⧸
        (Γ.projSocle K U).comap
          (Γ.orbitBranchSubmodule K U h.1 h.2.1).subtype) ≃ₗ[Γ.BrauerAlgebra K]
      ↥(Γ.heartBranchSubmodule K U h) := by
  let Mh := Γ.orbitBranchSubmodule K U h.1 h.2.1
  let J := Module.jacobson (Γ.BrauerAlgebra K) (Γ.projSummand K U)
  let ι : ↥Mh →ₗ[Γ.BrauerAlgebra K] ↥J :=
    Submodule.inclusion (orbitBranchSubmodule_le_jacobson K Γ U h.1 h.2.1)
  let ψ : ↥Mh →ₗ[Γ.BrauerAlgebra K] Module.heart (Γ.BrauerAlgebra K) (Γ.projSummand K U) :=
    (Module.mkHeart (Γ.BrauerAlgebra K) (Γ.projSummand K U)).comp ι
  have hker : LinearMap.ker ψ = (Γ.projSocle K U).comap Mh.subtype := by
    ext x
    simp only [ψ, LinearMap.mem_ker, LinearMap.comp_apply, Module.mkHeart_eq_zero_iff,
      Γ.socle_projSummand K U, Submodule.mem_comap, Submodule.coe_subtype, ι,
      Submodule.coe_inclusion]
  have hrange : LinearMap.range ψ = Γ.heartBranchSubmodule K U h := by
    rw [heartBranchSubmodule_def, LinearMap.range_eq_map]
    ext q
    simp only [ψ, Submodule.mem_map, Submodule.mem_top, true_and, LinearMap.comp_apply,
      Submodule.mem_comap, Submodule.coe_subtype]
    refine ⟨fun ⟨x, hx⟩ ↦ ⟨ι x, x.2, hx⟩, fun ⟨y, hy, hyq⟩ ↦ ⟨⟨y.1, hy⟩, hyq⟩⟩
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans
    ((ψ.quotKerEquivRange).trans (LinearEquiv.ofEq _ _ hrange))

/-- **Exact $K$-dimension of $\overline{M}_h$**: $\dim_K \overline{M}_h = \ell(h) - 1$. -/
@[simp]
theorem finrank_heartBranchSubmodule
    (h : {h : H // Γ.polygonOf h = U ∧ ¬ Γ.IsTruncated (Γ.s h)}) :
    Module.finrank K ↥(Γ.heartBranchSubmodule K U h) = Γ.specialCycleLength h.1 - 1 := by
  let Mh := Γ.orbitBranchSubmodule K U h.1 h.2.1
  let S_Mh := (Γ.projSocle K U).comap Mh.subtype
  have heq := ((Γ.orbitBranchQuotSocleEquivHeartBranch K U h).restrictScalars K).finrank_eq
  have hadd := Submodule.finrank_quotient_add_finrank (S_Mh.restrictScalars K)
  change Module.finrank K (↥Mh ⧸ S_Mh) + Module.finrank K ↥S_Mh = Module.finrank K ↥Mh at hadd
  have eSoc : ↥(Γ.projSocle K U) ≃ₗ[K] ↥S_Mh :=
    { toFun := fun x ↦ ⟨⟨x.1, Γ.projSocle_le_orbitBranchSubmodule K U h.1 h.2.1 x.2⟩, x.2⟩
      invFun := fun y ↦ ⟨y.1.1, y.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hdim := eSoc.finrank_eq
  rw [Γ.finrank_projSocle K U] at hdim
  rw [← hdim, Γ.finrank_orbitBranchSubmodule K U h.1 h.2.1] at hadd
  change Module.finrank K (↥Mh ⧸ S_Mh) =
      Module.finrank K ↥(Γ.heartBranchSubmodule K U h) at heq
  rw [heq] at hadd
  have h1 : 1 ≤ Γ.specialCycleLength h.1 := Γ.specialCycleLength_pos h.1
  omega

/-- Every heart-branch submodule $\overline{M}_h$ at a non-truncated angle $h \in U$ is nontrivial
($\ell(h) \ge 2$). -/
instance instNontrivialHeartBranchSubmodule
    (h : {h : H // Γ.polygonOf h = U ∧ ¬ Γ.IsTruncated (Γ.s h)}) :
    Nontrivial ↥(Γ.heartBranchSubmodule K U h) := by
  have h2 : 2 ≤ Γ.specialCycleLength h.1 :=
    (Γ.two_le_specialCycleLength_iff_not_isTruncated h.1).mpr h.2.2
  have hpos : 0 < Module.finrank K ↥(Γ.heartBranchSubmodule K U h) := by
    rw [Γ.finrank_heartBranchSubmodule K U h]; omega
  exact Module.nontrivial_of_finrank_pos hpos

/-- Named theorem alias for `Nontrivial ↥(Γ.heartBranchSubmodule K U h)`. -/
theorem nontrivial_heartBranchSubmodule
    (h : {h : H // Γ.polygonOf h = U ∧ ¬ Γ.IsTruncated (Γ.s h)}) :
    Nontrivial ↥(Γ.heartBranchSubmodule K U h) :=
  inferInstance

/-- Every heart-branch submodule $\overline{M}_h$ is a uniserial left
$\Lambda_\Gamma(K)$-module. -/
instance instIsUniserialHeartBranchSubmodule
    (h : {h : H // Γ.polygonOf h = U ∧ ¬ Γ.IsTruncated (Γ.s h)}) :
    Module.IsUniserial (Γ.BrauerAlgebra K) ↥(Γ.heartBranchSubmodule K U h) := by
  let _ : Module.IsUniserial (Γ.BrauerAlgebra K) ↥(Γ.orbitBranchSubmodule K U h.1 h.2.1) :=
    Γ.isUniserial_orbitBranchSubmodule K U h.1 h.2.1
  let _ : Module.IsUniserial (Γ.BrauerAlgebra K)
      (↥(Γ.orbitBranchSubmodule K U h.1 h.2.1) ⧸
        (Γ.projSocle K U).comap (Γ.orbitBranchSubmodule K U h.1 h.2.1).subtype) :=
    Module.IsUniserial.quotient _
  exact (LinearEquiv.isUniserial_iff (Γ.orbitBranchQuotSocleEquivHeartBranch K U h)).mp
    inferInstance

/-- Named theorem alias for `Module.IsUniserial` on `Γ.heartBranchSubmodule K U h`. -/
theorem isUniserial_heartBranchSubmodule
    (h : {h : H // Γ.polygonOf h = U ∧ ¬ Γ.IsTruncated (Γ.s h)}) :
    Module.IsUniserial (Γ.BrauerAlgebra K) ↥(Γ.heartBranchSubmodule K U h) :=
  inferInstance

/-- Every heart-branch submodule $\overline{M}_h$ at a non-truncated angle $h \in U$ is an
indecomposable left $\Lambda_\Gamma(K)$-module. -/
theorem isIndecomposableModule_heartBranchSubmodule
    (h : {h : H // Γ.polygonOf h = U ∧ ¬ Γ.IsTruncated (Γ.s h)}) :
    TauCeti.IsIndecomposableModule (Γ.BrauerAlgebra K) ↥(Γ.heartBranchSubmodule K U h) :=
  Module.IsUniserial.isIndecomposableModule

private lemma orbitBranchSubmodule_eq_sum_orbitStepElem' (h : H) (hp : Γ.polygonOf h = U)
    {x : Γ.projSummand K U} (hx : x ∈ Γ.orbitBranchSubmodule K U h hp) :
    x = ∑ r : Γ.OrbitBranchIndex h,
      (Γ.orbitBranchBasis K U h hp).repr ⟨x, hx⟩ r • Γ.orbitStepElem K U h hp r.1 := by
  simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, coe_orbitBranchBasis_apply] using
    (congrArg Subtype.val ((Γ.orbitBranchBasis K U h hp).sum_repr ⟨x, hx⟩)).symm

private lemma coordLinear_properOrbit_of_mem_orbitBranchSubmodule'
    {h₁ h₂ : H} (hp₂ : Γ.polygonOf h₂ = U) (hne : h₁ ≠ h₂) {m : ℕ}
    (hm₁ : 0 < m) (hm₂ : m < Γ.specialCycleLength h₁) {x : Γ.projSummand K U}
    (hx : x ∈ Γ.orbitBranchSubmodule K U h₂ hp₂) :
    Γ.coordLinear K (.properOrbit h₁ m hm₁ hm₂) x.1 = 0 := by
  have hx' : x.1 = ∑ r : Γ.OrbitBranchIndex h₂,
      (Γ.orbitBranchBasis K U h₂ hp₂).repr ⟨x, hx⟩ r •
        (Γ.orbitStepElem K U h₂ hp₂ r.1 : Γ.BrauerAlgebra K) := by
    simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using
      congrArg (fun z : Γ.projSummand K U ↦ z.1)
        (orbitBranchSubmodule_eq_sum_orbitStepElem' K Γ U h₂ hp₂ hx)
  rw [hx', map_sum]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  rw [map_smul]
  by_cases hr : r.1 < Γ.specialCycleLength h₂
  · rw [Γ.orbitStepElem_of_lt K U h₂ hp₂ (by have := r.2.1; omega) hr,
      Γ.coordLinear_toAlgebra_of_ne K (fun he ↦ by cases he; exact hne rfl), smul_zero]
  · have hreq : r.1 = Γ.specialCycleLength h₂ := by have := r.2.2; omega
    rw [hreq, Γ.orbitStepElem_specialCycleLength K U h₂ hp₂, coe_projSpecialCycle,
      ← BasisIndex.toAlgebra_specialCycle,
      Γ.coordLinear_toAlgebra_of_ne K (fun he ↦ by cases he), smul_zero]

private lemma coordLinear_properOrbit_orbitBranchBasis'
    (h : H) (hp : Γ.polygonOf h = U) (x : Γ.orbitBranchSubmodule K U h hp)
    (r : Γ.OrbitBranchIndex h) (hr : r.1 < Γ.specialCycleLength h) :
    Γ.coordLinear K (.properOrbit h r.1 (by have := r.2.1; omega) hr) x.1.1 =
      (Γ.orbitBranchBasis K U h hp).repr x r := by
  have hx' : x.1.1 = ∑ r' : Γ.OrbitBranchIndex h,
      (Γ.orbitBranchBasis K U h hp).repr x r' •
        (Γ.orbitStepElem K U h hp r'.1 : Γ.BrauerAlgebra K) := by
    simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using
      congrArg (fun z : Γ.projSummand K U ↦ z.1)
        (orbitBranchSubmodule_eq_sum_orbitStepElem' K Γ U h hp x.2)
  rw [hx', map_sum, Finset.sum_eq_single r]
  · rw [map_smul, Γ.orbitStepElem_of_lt K U h hp (by have := r.2.1; omega) hr,
      Γ.coordLinear_toAlgebra_self K, smul_eq_mul, mul_one]
  · intro r' _ hne
    rw [map_smul]
    by_cases hr' : r'.1 < Γ.specialCycleLength h
    · rw [Γ.orbitStepElem_of_lt K U h hp (by have := r'.2.1; omega) hr',
        Γ.coordLinear_toAlgebra_of_ne K
          (fun he ↦ hne (Subtype.ext (by injection he with _ hh; exact hh.symm))),
        smul_zero]
    · have hreq : r'.1 = Γ.specialCycleLength h := by have := r'.2.2; omega
      rw [hreq, Γ.orbitStepElem_specialCycleLength K U h hp, coe_projSpecialCycle,
        ← BasisIndex.toAlgebra_specialCycle,
        Γ.coordLinear_toAlgebra_of_ne K (fun he ↦ by cases he), smul_zero]
  · intro hnot; exact absurd (Finset.mem_univ r) hnot

/-- **Independence of heart branches**: the family $\{\overline{M}_h\}$ indexed by non-truncated
angles $h \in U$ is `iSupIndep` in $\mathrm{heart}(P(U))$. -/
theorem iSupIndep_heartBranchSubmodule :
    iSupIndep (Γ.heartBranchSubmodule K U) := by
  intro h₀
  rw [Submodule.disjoint_def]
  let J := Module.jacobson (Γ.BrauerAlgebra K) (Γ.projSummand K U)
  let π := Module.mkHeart (Γ.BrauerAlgebra K) (Γ.projSummand K U)
  let M' : {h : H // Γ.polygonOf h = U ∧ ¬ Γ.IsTruncated (Γ.s h)} →
      Submodule (Γ.BrauerAlgebra K) ↥J :=
    fun h ↦ (Γ.orbitBranchSubmodule K U h.1 h.2.1).comap J.subtype
  intro q hq₀ hq_rest
  obtain ⟨x, hx₀, rfl⟩ := hq₀
  have hmap : (⨆ (h) (_ : h ≠ h₀), Γ.heartBranchSubmodule K U h) =
      Submodule.map π (⨆ (h) (_ : h ≠ h₀), M' h) := by
    simp_rw [heartBranchSubmodule_def, Submodule.map_iSup]; rfl
  rw [hmap] at hq_rest
  obtain ⟨z, hz_rest, hzx⟩ := hq_rest
  have hdiff_soc : (x - z : ↥J).1 ∈ Γ.projSocle K U := by
    rw [← Γ.socle_projSummand K U, ← Module.mkHeart_eq_zero_iff, map_sub, sub_eq_zero]
    exact hzx.symm
  obtain ⟨c, hc⟩ := (Γ.mem_projSocle_iff K U).mp hdiff_soc
  have hz_coord : ∀ {m : ℕ} (hm₁ : 0 < m) (hm₂ : m < Γ.specialCycleLength h₀.1),
      Γ.coordLinear K (.properOrbit h₀.1 m hm₁ hm₂) z.1.1 = 0 := by
    intro m hm₁ hm₂
    refine Submodule.iSup_induction (fun h ↦ ⨆ (_ : h ≠ h₀), M' h)
      (motive := fun y : ↥J ↦ Γ.coordLinear K (.properOrbit h₀.1 m hm₁ hm₂) y.1.1 = 0) hz_rest
      (fun h y hy ↦ ?_) (map_zero _) (fun a b ha hb ↦ by simp [map_add, ha, hb])
    refine Submodule.iSup_induction (fun _ : h ≠ h₀ ↦ M' h)
      (motive := fun y : ↥J ↦ Γ.coordLinear K (.properOrbit h₀.1 m hm₁ hm₂) y.1.1 = 0) hy
      (fun hne y hy' ↦ coordLinear_properOrbit_of_mem_orbitBranchSubmodule' K Γ U h.2.1
        (fun he ↦ hne (Subtype.ext he.symm)) hm₁ hm₂ hy')
      (map_zero _) (fun a b ha hb ↦ by simp [map_add, ha, hb])
  have hx_soc : x.1 ∈ Γ.projSocle K U := by
    let rTop : Γ.OrbitBranchIndex h₀.1 :=
      ⟨Γ.specialCycleLength h₀.1, Γ.specialCycleLength_pos h₀.1, le_rfl⟩
    rw [Γ.mem_projSocle_iff K U]
    refine ⟨(Γ.orbitBranchBasis K U h₀.1 h₀.2.1).repr ⟨x.1, hx₀⟩ rTop, ?_⟩
    have hx_sum : x.1 = ∑ r : Γ.OrbitBranchIndex h₀.1,
        (Γ.orbitBranchBasis K U h₀.1 h₀.2.1).repr ⟨x.1, hx₀⟩ r •
          Γ.orbitStepElem K U h₀.1 h₀.2.1 r.1 :=
      orbitBranchSubmodule_eq_sum_orbitStepElem' K Γ U h₀.1 h₀.2.1 hx₀
    change x.1 = _
    conv_lhs => rw [hx_sum]
    rw [Finset.sum_eq_single rTop]
    · rw [Γ.orbitStepElem_specialCycleLength K U h₀.1 h₀.2.1]
    · intro r _ hrne
      have hrlt : r.1 < Γ.specialCycleLength h₀.1 :=
        lt_of_le_of_ne r.2.2 fun hEq ↦ hrne (Subtype.ext hEq)
      have hcoeff : (Γ.orbitBranchBasis K U h₀.1 h₀.2.1).repr ⟨x.1, hx₀⟩ r = 0 := by
        rw [← coordLinear_properOrbit_orbitBranchBasis' K Γ U h₀.1 h₀.2.1 ⟨x.1, hx₀⟩ r hrlt]
        have hx_split : x.1.1 = z.1.1 + (x - z : ↥J).1.1 := by simp
        rw [hx_split, map_add, hz_coord (by have := r.2.1; omega) hrlt, zero_add]
        have hc' : (x - z : ↥J).1.1 = (c • Γ.projSpecialCycle K U).1 := congrArg Subtype.val hc
        rw [hc', Submodule.coe_smul_of_tower, coe_projSpecialCycle,
          ← BasisIndex.toAlgebra_specialCycle, map_smul,
          Γ.coordLinear_toAlgebra_of_ne K (fun he ↦ by cases he), smul_zero]
      rw [hcoeff, zero_smul]
    · intro hnot; exact absurd (Finset.mem_univ rTop) hnot
  exact (Module.mkHeart_eq_zero_iff).mpr ((Γ.socle_projSummand K U).symm ▸ hx_soc)

/-- **Spanning of $\mathrm{heart}(P(U))$ by heart branches**:
$\bigsqcup_h \overline{M}_h = \top$ in $\mathrm{heart}(P(U))$. -/
theorem iSup_heartBranchSubmodule_eq_top :
    (⨆ h : {h : H // Γ.polygonOf h = U ∧ ¬ Γ.IsTruncated (Γ.s h)},
      Γ.heartBranchSubmodule K U h) = ⊤ := by
  let J := Module.jacobson (Γ.BrauerAlgebra K) (Γ.projSummand K U)
  have hsup_J : (⨆ h : {h : H // Γ.polygonOf h = U ∧ ¬ Γ.IsTruncated (Γ.s h)},
      (Γ.orbitBranchSubmodule K U h.1 h.2.1).comap J.subtype) = ⊤ := by
    apply Submodule.map_injective_of_injective J.injective_subtype
    rw [Submodule.map_iSup, Submodule.map_subtype_top]
    have hcongr : ∀ h : {h : H // Γ.polygonOf h = U ∧ ¬ Γ.IsTruncated (Γ.s h)},
        Submodule.map J.subtype ((Γ.orbitBranchSubmodule K U h.1 h.2.1).comap J.subtype) =
          Γ.orbitBranchSubmodule K U h.1 h.2.1 := fun h ↦ by
      rw [Submodule.map_comap_subtype,
        inf_eq_right.mpr (orbitBranchSubmodule_le_jacobson K Γ U h.1 h.2.1)]
    simp_rw [hcongr]
    exact Γ.iSup_orbitBranchSubmodule_eq_jacobson K U
  simp_rw [heartBranchSubmodule_def]
  rw [← Submodule.map_iSup, hsup_J, Submodule.map_top]
  exact LinearMap.range_eq_top.mpr (Module.mkHeart_surjective _ _)

/-- **Internal direct-sum decomposition of $\mathrm{heart}(P(U))$** into the uniserial
indecomposable branches $\overline{M}_h$. -/
theorem isInternal_heartBranchSubmodule
    [DecidableEq {h : H // Γ.polygonOf h = U ∧ ¬ Γ.IsTruncated (Γ.s h)}] :
    DirectSum.IsInternal (Γ.heartBranchSubmodule K U) :=
  (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
    ⟨Γ.iSupIndep_heartBranchSubmodule K U, Γ.iSup_heartBranchSubmodule_eq_top K U⟩

/-- Canonical $\Lambda_\Gamma(K)$-linear isomorphism
$\mathrm{heart}(P(U)) \simeq_{\Lambda_\Gamma(K)} \bigoplus_h \overline{M}_h$. -/
@[expose] noncomputable def projHeartDirectSumEquiv
    [DecidableEq {h : H // Γ.polygonOf h = U ∧ ¬ Γ.IsTruncated (Γ.s h)}] :
    Module.heart (Γ.BrauerAlgebra K) (Γ.projSummand K U) ≃ₗ[Γ.BrauerAlgebra K]
      (⨁ h : {h : H // Γ.polygonOf h = U ∧ ¬ Γ.IsTruncated (Γ.s h)},
        ↥(Γ.heartBranchSubmodule K U h)) :=
  (LinearEquiv.ofBijective (DirectSum.coeLinearMap (Γ.heartBranchSubmodule K U))
    (Γ.isInternal_heartBranchSubmodule K U)).symm

/-- Definitional characterization of the inverse of `BrauerConfiguration.projHeartDirectSumEquiv`
via `DirectSum.coeLinearMap`. -/
theorem projHeartDirectSumEquiv_def
    [DecidableEq {h : H // Γ.polygonOf h = U ∧ ¬ Γ.IsTruncated (Γ.s h)}] :
    (Γ.projHeartDirectSumEquiv K U).symm.toLinearMap =
      DirectSum.coeLinearMap (Γ.heartBranchSubmodule K U) :=
  rfl

/-- **Krull–Schmidt summand count of $\mathrm{heart}(P(U))$ (`Nat.card` form)**: over any field $K$
and finite angle type $H$, the number of indecomposable direct summands of $\mathrm{heart}(P(U))$
equals `Nat.card {h : H // Γ.polygonOf h = U ∧ ¬ Γ.IsTruncated (Γ.s h)}`. -/
theorem indecomposableSummandCount_heart_projSummand_eq_natCard :
    Module.indecomposableSummandCount (Γ.BrauerAlgebra K)
      (Module.heart (Γ.BrauerAlgebra K) (Γ.projSummand K U)) =
      Nat.card {h : H // Γ.polygonOf h = U ∧ ¬ Γ.IsTruncated (Γ.s h)} := by
  let _ : DecidableEq {h : H // Γ.polygonOf h = U ∧ ¬ Γ.IsTruncated (Γ.s h)} :=
    Classical.typeDecidableEq _
  exact (Module.natCard_eq_indecomposableSummandCount_of_directSum (Γ.projHeartDirectSumEquiv K U)
    (Γ.isIndecomposableModule_heartBranchSubmodule K U)).symm

/-- **Krull–Schmidt summand count of $\mathrm{heart}(P(U))$ (`Fintype.card` form)**. -/
theorem indecomposableSummandCount_heart_projSummand
    [Fintype {h : H // Γ.polygonOf h = U ∧ ¬ Γ.IsTruncated (Γ.s h)}] :
    Module.indecomposableSummandCount (Γ.BrauerAlgebra K)
      (Module.heart (Γ.BrauerAlgebra K) (Γ.projSummand K U)) =
      Fintype.card {h : H // Γ.polygonOf h = U ∧ ¬ Γ.IsTruncated (Γ.s h)} := by
  rw [Γ.indecomposableSummandCount_heart_projSummand_eq_natCard K U, Nat.card_eq_fintype_card]

end HeartDecomposition

section HeartSummandCountSumOcc

/-- **Krull–Schmidt summand count of $\mathrm{heart}(P(U))$ via vertex occurrences**: on a finite
decidable angle type $H$, the number of indecomposable direct summands of $\mathrm{heart}(P(U))$
equals $\sum_{w \in \Gamma_0,\, w\text{ non-trunc.}} \mathrm{occ}(w, U)$. -/
theorem indecomposableSummandCount_heart_projSummand_eq_sum_occ
    (K : Type*) [Field K] {H : Type*} [Fintype H] [DecidableEq H]
    (Γ : BrauerConfiguration H) [Γ.IsNondegenerate] (U : Γ.Polygon) :
    Module.indecomposableSummandCount (Γ.BrauerAlgebra K)
      (Module.heart (Γ.BrauerAlgebra K) (Γ.projSummand K U)) =
      ∑ w ∈ Finset.univ.filter (fun w : Γ.Vertex ↦ ¬ Γ.IsTruncated w), Γ.occ w U := by
  classical
  rw [Γ.indecomposableSummandCount_heart_projSummand_eq_natCard K U, Nat.card_eq_fintype_card,
    Fintype.card_of_subtype
      (Finset.univ.filter fun h : H ↦ Γ.polygonOf h = U ∧ ¬ Γ.IsTruncated (Γ.s h))
      (fun h ↦ by simp)]
  set W := Finset.univ.filter (fun w : Γ.Vertex ↦ ¬ Γ.IsTruncated w)
  have hpart : (Finset.univ.filter fun h : H ↦ Γ.polygonOf h = U ∧ ¬ Γ.IsTruncated (Γ.s h)) =
      W.biUnion (fun w ↦ Finset.univ.filter fun h : H ↦ Γ.s h = w ∧ Γ.polygonOf h = U) := by
    ext h
    simp only [W, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    exact ⟨fun ⟨hp, hnt⟩ ↦ ⟨Γ.s h, hnt, rfl, hp⟩, fun ⟨w, hnt, hs, hp⟩ ↦ ⟨hp, hs ▸ hnt⟩⟩
  rw [hpart, Finset.card_biUnion]
  · simp_rw [← Γ.occ_eq_card_filter]
  · intro w₁ _ w₂ _ hne
    refine Finset.disjoint_left.mpr fun h hh₁ hh₂ ↦ hne ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh₁ hh₂
    exact hh₁.1.symm.trans hh₂.1

end HeartSummandCountSumOcc

end BrauerConfiguration

namespace MultisetBrauerConfiguration

/-- Computable decidability of `MultisetBrauerConfiguration.IsTruncated` when `Γ₀` is finite and
`Γ₁` carries `Fintype`. -/
instance instDecidablePredIsTruncated {Γ₀ Γ₁ : Type*} [Finite Γ₀] [Fintype Γ₁]
    (M : MultisetBrauerConfiguration Γ₀ Γ₁) : DecidablePred M.IsTruncated :=
  fun u ↦ decidable_of_iff (¬ (2 ≤ M.mult u * ∑ W : Γ₁, M.occ W u)) <| by
    rw [← M.not_isTruncated_iff_two_le, not_not]

/-- **Krull–Schmidt summand count of the projective heart for a labeled-multiset Brauer
configuration**: for any nondegenerate `M : MultisetBrauerConfiguration Γ₀ Γ₁` on finite vertex
and polygon carriers and any polygon label $V \in \Gamma_1$, the heart of the principal projective
summand at $V$ decomposes into
$\sum_{u \in \Gamma_0,\, u\text{ non-trunc.}} \mathrm{occ}(V, u)$ indecomposable summands. -/
theorem indecomposableSummandCount_heart_projSummand (K : Type*) [Field K]
    {Γ₀ Γ₁ : Type*} [Fintype Γ₀] [Fintype Γ₁]
    (M : MultisetBrauerConfiguration Γ₀ Γ₁) [M.IsNondegenerate] (V : Γ₁) :
    Module.indecomposableSummandCount (M.toBrauerConfiguration.BrauerAlgebra K)
      (Module.heart (M.toBrauerConfiguration.BrauerAlgebra K)
        (M.toBrauerConfiguration.projSummand K (M.polygonEquiv.symm V))) =
      ∑ u ∈ Finset.univ.filter (fun u : Γ₀ ↦ ¬ M.IsTruncated u), M.occ V u := by
  classical
  let _ : Fintype M.HalfEdge := Sigma.instFintype
  rw [M.toBrauerConfiguration.indecomposableSummandCount_heart_projSummand_eq_sum_occ K
    (M.polygonEquiv.symm V)]
  simp_rw [M.toBrauerConfiguration_occ _ (M.polygonEquiv.symm V),
    M.polygonEquiv.apply_symm_apply]
  have hsum := Finset.sum_equiv M.vertexEquiv
    (s := Finset.univ.filter fun w : M.toBrauerConfiguration.Vertex ↦
      ¬ M.toBrauerConfiguration.IsTruncated w)
    (t := Finset.univ.filter fun u : Γ₀ ↦ ¬ M.IsTruncated u)
    (f := fun w ↦ M.occ V (M.vertexEquiv w))
    (g := fun u ↦ M.occ V u)
    (fun w ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      M.isTruncated_toBrauerConfiguration_iff])
    (fun w _ ↦ rfl)
  exact hsum

end MultisetBrauerConfiguration

/-! ### 4. Classification of Finitely Generated Indecomposable Projective Modules -/

namespace BrauerConfiguration

open DirectSum TauCeti

section ProjectiveClassification

variable (K : Type*) [Field K] {H : Type*} [Finite H] (Γ : BrauerConfiguration H)
  [Γ.IsNondegenerate]

/-- Canonical left $\Lambda_\Gamma(K)$-linear decomposition
$\Lambda_\Gamma(K) \simeq_{\Lambda_\Gamma(K)} \bigoplus_{U \in \Gamma_1} P(U)$ induced by the
complete orthogonal system of polygon idempotents $\{\overline{e}_U\}_{U \in \Gamma_1}$. -/
noncomputable def brauerAlgebraDirectSumEquiv :
    Γ.BrauerAlgebra K ≃ₗ[Γ.BrauerAlgebra K] ⨁ U : Γ.Polygon, ↥(Γ.projSummand K U) := by
  classical
  let _ := Fintype.ofFinite H
  have hint : DirectSum.IsInternal (fun U : Γ.Polygon ↦ Γ.projSummand K U) := by
    simpa only [Γ.projSummand_def K] using
      (Γ.completeOrthogonalIdempotents_vertexIdem K).isInternal_span_singleton
  exact (LinearEquiv.ofBijective (DirectSum.coeLinearMap fun U : Γ.Polygon ↦ Γ.projSummand K U)
    hint).symm

/-- **Pairwise non-isomorphism of distinct principal projective summands**:
$P(U) \simeq_{\Lambda_\Gamma(K)} P(V)$ holds if and only if $U = V$. -/
@[simp]
theorem nonempty_projSummand_linearEquiv_iff {U V : Γ.Polygon} :
    Nonempty (Γ.projSummand K U ≃ₗ[Γ.BrauerAlgebra K] Γ.projSummand K V) ↔ U = V := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun hUV ↦ hUV ▸ ⟨LinearEquiv.refl _ _⟩⟩
  by_contra hUV
  let y : Γ.projSummand K V := e (Γ.projIdem K U)
  have hy_smul : Γ.vertexIdem K U • y = y := by
    dsimp only [y]
    rw [← map_smul]
    exact congrArg e (Subtype.ext (Γ.vertexIdem_mul_self K U))
  have hy_rad : y ∈ Γ.projRadical K V := by
    rw [Γ.mem_projRadical_iff K V]
    have hcoe : y.1 = Γ.vertexIdem K U * y.1 := (congrArg Subtype.val hy_smul).symm
    rw [hcoe, map_mul, Γ.augAlgHom_vertexIdem_of_ne K (Ne.symm hUV), zero_mul]
  have htop : Γ.projRadical K V = ⊤ := by
    rw [eq_top_iff]
    intro z _
    let x : Γ.projSummand K U := e.symm z
    have hx : x.1 • Γ.projIdem K U = x := Subtype.ext ((Γ.mem_projSummand_iff K U).mp x.2)
    have hz : z = x.1 • y := by
      calc z = e x := (e.apply_symm_apply z).symm
        _ = e (x.1 • Γ.projIdem K U) := by rw [hx]
        _ = x.1 • y := map_smul e x.1 (Γ.projIdem K U)
    rw [hz]
    exact (Γ.projRadical K V).smul_mem x.1 hy_rad
  exact (Γ.isCoatom_projRadical K V).1 htop

/-- **Classification of finitely generated indecomposable projective left
$\Lambda_\Gamma(K)$-modules**: every finitely generated indecomposable projective left
$\Lambda_\Gamma(K)$-module $P$ is $\Lambda_\Gamma(K)$-linearly equivalent to $P(U)$ for a unique
polygon $U \in \Gamma_1$. -/
theorem existsUnique_projSummand_linearEquiv (P : Type*) [AddCommGroup P]
    [Module (Γ.BrauerAlgebra K) P] [Module.Finite (Γ.BrauerAlgebra K) P]
    [Module.Projective (Γ.BrauerAlgebra K) P]
    (hP : TauCeti.IsIndecomposableModule (Γ.BrauerAlgebra K) P) :
    ∃! U : Γ.Polygon, Nonempty (P ≃ₗ[Γ.BrauerAlgebra K] Γ.projSummand K U) := by
  let Λ := Γ.BrauerAlgebra K
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := Λ) (M := P)
  let π : (Fin n → Λ) →ₗ[Λ] P := Fintype.linearCombination Λ s
  have hπ_surj : Function.Surjective π := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, hs]
  obtain ⟨σ, hπσ⟩ := Module.projective_lifting_property π LinearMap.id hπ_surj
  have hπσ_apply : ∀ p : P, π (σ p) = p := fun p ↦ congrArg (· p) hπσ
  have hσ_inj : Function.Injective σ := fun p q hpq ↦ by
    rw [← hπσ_apply p, hpq, hπσ_apply q]
  let M₁ : Submodule Λ (Fin n → Λ) := LinearMap.range σ
  let M₂ : Submodule Λ (Fin n → Λ) := LinearMap.ker π
  have hcompl : IsCompl M₁ M₂ := by
    refine ⟨Submodule.disjoint_def.mpr ?_, codisjoint_iff.mpr ?_⟩
    · rintro x ⟨p, rfl⟩ hx₂
      have hp0 : p = 0 := by rw [← hπσ_apply p]; exact hx₂
      rw [hp0, map_zero]
    · rw [eq_top_iff]
      intro x _
      have h1 : σ (π x) ∈ M₁ := ⟨π x, rfl⟩
      have h2 : x - σ (π x) ∈ M₂ := by simp [M₂, hπσ_apply]
      simpa only [add_sub_cancel] using Submodule.add_mem_sup h1 h2
  let eM₁ : ↥M₁ ≃ₗ[Λ] P := (LinearEquiv.ofInjective σ hσ_inj).symm
  have hmult_pi : TauCeti.indecomposableMultiplicity Λ (Fin n → Λ) P ≠ 0 :=
    (Module.indecomposableMultiplicity_ne_zero_iff).mpr ⟨hP, M₁, M₂, hcompl, ⟨eM₁⟩⟩
  rw [Module.indecomposableMultiplicity_fin_pi] at hmult_pi
  have hmult_reg : TauCeti.indecomposableMultiplicity Λ Λ P ≠ 0 := right_ne_zero_of_mul hmult_pi
  rw [Module.indecomposableMultiplicity_eq_natCard_of_directSum
    (Γ.brauerAlgebraDirectSumEquiv K) (Γ.isIndecomposableModule_projSummand K)] at hmult_reg
  have hne : Nonempty {U : Γ.Polygon // Nonempty (↥(Γ.projSummand K U) ≃ₗ[Λ] P)} := by
    rw [← not_isEmpty_iff]
    exact fun _ ↦ hmult_reg Nat.card_of_isEmpty
  obtain ⟨U, ⟨eUP⟩⟩ := hne
  refine ⟨U, ⟨eUP.symm⟩, fun V ⟨ePV⟩ ↦ ?_⟩
  exact (Γ.nonempty_projSummand_linearEquiv_iff K).mp ⟨ePV.symm.trans eUP.symm⟩

end ProjectiveClassification

/-! ### 5. Concrete Non-Vacuity Witnesses -/

section ConcreteWitnesses

/-- Concrete witness on `triangleBrauerConfig` ($3$-gon with zero truncated vertices): the heart of
its unique principal projective summand over `ℚ` decomposes into $3$ indecomposable summands
(witnessing a genuinely multiserial, non-biserial projective heart). -/
theorem indecomposableSummandCount_heart_triangleBrauerConfig_rat :
    Module.indecomposableSummandCount (triangleBrauerConfig.BrauerAlgebra ℚ)
      (Module.heart (triangleBrauerConfig.BrauerAlgebra ℚ)
        (triangleBrauerConfig.projSummand ℚ (triangleBrauerConfig.polygonOf 0))) = 3 := by
  classical
  rw [triangleBrauerConfig.indecomposableSummandCount_heart_projSummand ℚ]
  have hsub : (Finset.univ.filter fun h : Fin 3 ↦
      triangleBrauerConfig.polygonOf h = triangleBrauerConfig.polygonOf 0 ∧
        ¬ triangleBrauerConfig.IsTruncated (triangleBrauerConfig.s h)) = Finset.univ := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact ⟨(triangleBrauerConfig.polygonOf_eq_iff).mpr trivial,
      BrauerConfiguration.not_isTruncated_of_apply_ne (by fin_cases h <;> decide)⟩
  rw [Fintype.card_of_subtype
      (Finset.univ.filter fun h : Fin 3 ↦
        triangleBrauerConfig.polygonOf h = triangleBrauerConfig.polygonOf 0 ∧
          ¬ triangleBrauerConfig.IsTruncated (triangleBrauerConfig.s h))
      (fun h ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ h))),
    hsub, Finset.card_fin]

/-- Concrete witness on `intervalBrauerGraph` (single edge with one non-truncated vertex `s 0` and
one truncated vertex `s 1`): the heart of its principal projective summand over `ℚ` has exactly $1$
indecomposable summand, confirming that the truncated angle contributes zero heart summands. -/
theorem indecomposableSummandCount_heart_intervalBrauerGraph_rat :
    Module.indecomposableSummandCount (intervalBrauerGraph.BrauerAlgebra ℚ)
      (Module.heart (intervalBrauerGraph.BrauerAlgebra ℚ)
        (intervalBrauerGraph.projSummand ℚ (intervalBrauerGraph.polygonOf 0))) = 1 := by
  classical
  rw [intervalBrauerGraph.indecomposableSummandCount_heart_projSummand ℚ]
  have hsub : (Finset.univ.filter fun h : Fin 2 ↦
      intervalBrauerGraph.polygonOf h = intervalBrauerGraph.polygonOf 0 ∧
        ¬ intervalBrauerGraph.IsTruncated (intervalBrauerGraph.s h)) = {0} := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    fin_cases h
    · exact ⟨fun _ ↦ rfl, fun _ ↦ ⟨rfl, not_isTruncated_intervalBrauerGraph_zero⟩⟩
    · exact ⟨fun ⟨_, hnt⟩ ↦ absurd isTruncated_intervalBrauerGraph_one hnt,
        fun h10 ↦ absurd h10 (by decide)⟩
  rw [Fintype.card_of_subtype
      (Finset.univ.filter fun h : Fin 2 ↦
        intervalBrauerGraph.polygonOf h = intervalBrauerGraph.polygonOf 0 ∧
          ¬ intervalBrauerGraph.IsTruncated (intervalBrauerGraph.s h))
      (fun h ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ h))),
    hsub, Finset.card_singleton]

/-- Concrete non-isomorphism witness on `doubleEdgeBrauerGraph`: its two distinct edge polygons
`polygonOf 0` and `polygonOf 2` yield non-isomorphic principal projective summands over `ℚ`. -/
theorem not_nonempty_projSummand_linearEquiv_doubleEdgeBrauerGraph_rat :
    ¬ Nonempty (doubleEdgeBrauerGraph.projSummand ℚ (doubleEdgeBrauerGraph.polygonOf 0) ≃ₗ[
      doubleEdgeBrauerGraph.BrauerAlgebra ℚ]
        doubleEdgeBrauerGraph.projSummand ℚ (doubleEdgeBrauerGraph.polygonOf 2)) := by
  rw [doubleEdgeBrauerGraph.nonempty_projSummand_linearEquiv_iff ℚ]
  intro hp
  exact absurd ((doubleEdgeBrauerGraph_polygonOf_eq_iff 0 2).mp hp) (by decide)

end ConcreteWitnesses

end BrauerConfiguration

namespace MultisetBrauerConfiguration

open BrauerConfiguration

/-- Concrete labeled-multiset witness on `intervalMultisetBrauerConfig`: its projective heart over
`ℚ` has $1$ indecomposable summand. -/
theorem indecomposableSummandCount_heart_intervalMultisetBrauerConfig_rat :
    Module.indecomposableSummandCount
      (intervalMultisetBrauerConfig.toBrauerConfiguration.BrauerAlgebra ℚ)
      (Module.heart (intervalMultisetBrauerConfig.toBrauerConfiguration.BrauerAlgebra ℚ)
        (intervalMultisetBrauerConfig.toBrauerConfiguration.projSummand ℚ
          (intervalMultisetBrauerConfig.polygonEquiv.symm
            (intervalBrauerGraph.polygonOf 0)))) = 1 := by
  classical
  rw [intervalMultisetBrauerConfig.indecomposableSummandCount_heart_projSummand ℚ]
  have hfilt : (Finset.univ.filter fun u : intervalBrauerGraph.Vertex ↦
      ¬ intervalMultisetBrauerConfig.IsTruncated u) = {intervalBrauerGraph.s 0} := by
    ext u
    obtain ⟨h, rfl⟩ := intervalBrauerGraph.s_surjective u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    fin_cases h
    · exact ⟨fun _ ↦ rfl, fun _ ↦ not_isTruncated_intervalMultisetBrauerConfig_zero⟩
    · refine ⟨fun hnt ↦ absurd isTruncated_intervalMultisetBrauerConfig_one hnt, fun hs ↦ ?_⟩
      have h10 := (intervalBrauerGraph.s_eq_iff_eq_of_isTruncated
        isTruncated_intervalBrauerGraph_one).mp hs
      exact absurd h10 (by decide)
  rw [hfilt, Finset.sum_singleton, intervalMultisetBrauerConfig_def,
    BrauerConfiguration.toMultisetBrauerConfiguration_occ, intervalBrauerGraph.occ_eq_card_filter]
  have hocc : (Finset.univ.filter fun h : Fin 2 ↦
      intervalBrauerGraph.s h = intervalBrauerGraph.s 0 ∧
        intervalBrauerGraph.polygonOf h = intervalBrauerGraph.polygonOf 0) = {0} := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    fin_cases h
    · exact ⟨fun _ ↦ rfl, fun _ ↦ ⟨rfl, rfl⟩⟩
    · refine ⟨fun ⟨hs, _⟩ ↦ ?_, fun h10 ↦ absurd h10 (by decide)⟩
      exact (intervalBrauerGraph.s_eq_iff_eq_of_isTruncated
        isTruncated_intervalBrauerGraph_one).mp hs
  rw [hocc, Finset.card_singleton]

end MultisetBrauerConfiguration
