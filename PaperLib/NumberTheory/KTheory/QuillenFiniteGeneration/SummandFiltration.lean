module

public import PaperLib.NumberTheory.KTheory.SolomonTitsBuilding.Defs
public import PaperLib.RingTheory.DedekindDomain.Steinitz
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Direct-Summand Subposet, Saturation Equivalence, and Quillen's Rank Filtration

Following Quillen (1973, §3–4), Borel–Serre (1973, §9), and Weibel (*The K-Book*, Ch. IV.9 & V.8),
this module formalizes the geometric-algebraic poset heart of Quillen's finite generation theorem
for projective modules over Dedekind domains:

1. **Direct-summand subposet and torsion-free quotient characterization**:
   * `IsDirectSummandSubmodule`, `ProperDirectSummand`, `summandOrderComplex`, and
     `ProperDirectSummand.mapLinearEquiv`.
   * `isDirectSummandSubmodule_iff_isTorsionFree_quotient` and
     `isDirectSummandSubmodule_iff_noZeroSMulDivisors_quotient`: over a Dedekind domain `R`, a
     submodule `M ≤ P` of a finitely generated projective `R`-module `P` is a direct summand if and
     only if `P ⧸ M` is torsion-free.

2. **Saturation / intersection equivalence with the spherical Tits building**:
   * `latticeProperDirectSummandOrderIso`: for any full `R`-lattice `Λ ≤ V`, extension of scalars
     `M ↦ span_F (Λ.subtype '' M)` and contraction `W ↦ W.comap Λ.subtype` establish
     `ProperDirectSummand R Λ ≃o SolomonTitsBuilding.ProperSubspace F V`.
   * `properDirectSummandOrderIsoProperSubspace`: canonical `LinearEquiv`-equivariant order
     isomorphism `ProperDirectSummand R P ≃o SolomonTitsBuilding.ProperSubspace F (F ⊗[R] P)`
     (`properDirectSummandOrderIsoProperSubspace_mapLinearEquiv`).
   * `summandToTitsSimplicialMap`, `titsToSummandSimplicialMap`, and `summandFaceOrderIsoTits`:
     mutually inverse simplicial maps and `DecidableEq`-free face-poset order isomorphism with
     `SolomonTitsBuilding.titsBuilding F (F ⊗[R] P)`.

3. **Quillen's rank filtration, concrete integral witnesses, and sharpness counterexample**:
   * `summandRank`, `RankBoundedSummand`, and `rankFiltrationComplex`, together with rank bounds,
     strict monotonicity, emptiness at `0`, exhaustion at `finrank - 1`, and `LinearEquiv` action.
   * Concrete `0`-axiom witnesses `intFstSummand`, `intSndSummand`, `intDiagSummand`,
     `intFstRankOneSummand`, `intSndRankOneSummand`, and sharpness counterexample
     `not_isDirectSummandSubmodule_span_two_zero` (`ℤ(2, 0) ≤ ℤ × ℤ` has rank `1` and is proper
     yet is NOT a direct summand because `(ℤ × ℤ) ⧸ ℤ(2, 0)` has `2`-torsion `(1, 0)`).
-/

@[expose] public section

namespace NumberTheory.KTheory.QuillenFiniteGeneration

open scoped TensorProduct nonZeroDivisors

universe u v w

/-! ### 1. Direct-summand subposet and torsion-free quotient criterion -/

/-- A submodule `M ≤ P` is a direct summand if it admits a complementary submodule `Q ≤ P`
satisfying `IsCompl M Q` (`\label{def:qfg-direct-summand-poset}`). -/
def IsDirectSummandSubmodule {R : Type*} [Ring R] {P : Type*} [AddCommGroup P] [Module R P]
    (M : Submodule R P) : Prop :=
  ∃ Q : Submodule R P, IsCompl M Q

theorem isDirectSummandSubmodule_iff {R : Type*} [Ring R] {P : Type*} [AddCommGroup P]
    [Module R P] {M : Submodule R P} :
    IsDirectSummandSubmodule M ↔ ∃ Q : Submodule R P, IsCompl M Q :=
  Iff.rfl

/-- The zero submodule `⊥` is a direct summand (`\label{def:qfg-direct-summand-poset}`). -/
theorem isDirectSummandSubmodule_bot (R : Type*) [Ring R] (P : Type*) [AddCommGroup P]
    [Module R P] : IsDirectSummandSubmodule (⊥ : Submodule R P) :=
  ⟨⊤, isCompl_bot_top⟩

/-- The improper submodule `⊤` is a direct summand (`\label{def:qfg-direct-summand-poset}`). -/
theorem isDirectSummandSubmodule_top (R : Type*) [Ring R] (P : Type*) [AddCommGroup P]
    [Module R P] : IsDirectSummandSubmodule (⊤ : Submodule R P) :=
  ⟨⊥, isCompl_top_bot⟩

/-- Direct summands are preserved by `R`-linear equivalences
(`\label{def:qfg-direct-summand-poset}`). -/
theorem IsDirectSummandSubmodule.map_linearEquiv {R : Type*} [Ring R] {P P' : Type*}
    [AddCommGroup P] [Module R P] [AddCommGroup P'] [Module R P'] (e : P ≃ₗ[R] P')
    {M : Submodule R P} (hM : IsDirectSummandSubmodule M) :
    IsDirectSummandSubmodule (M.map e.toLinearMap) := by
  rcases hM with ⟨Q, hQ⟩
  exact ⟨Q.map e.toLinearMap, (Submodule.orderIsoMapComap e).isCompl_iff.mp hQ⟩

@[simp]
theorem isDirectSummandSubmodule_map_linearEquiv_iff {R : Type*} [Ring R] {P P' : Type*}
    [AddCommGroup P] [Module R P] [AddCommGroup P'] [Module R P'] (e : P ≃ₗ[R] P')
    {M : Submodule R P} :
    IsDirectSummandSubmodule (M.map e.toLinearMap) ↔ IsDirectSummandSubmodule M := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_linearEquiv e⟩
  have h' := h.map_linearEquiv e.symm
  have hid : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id :=
    LinearMap.ext e.symm_apply_apply
  rwa [← Submodule.map_comp, hid, Submodule.map_id] at h'

/-- Poset of proper nonzero direct summands `{M : Submodule R P // IsDirectSummandSubmodule M ∧
M ≠ ⊥ ∧ M ≠ ⊤}`, ordered by submodule inclusion (`\label{def:qfg-direct-summand-poset}`). -/
def ProperDirectSummand (R : Type u) [Ring R] (P : Type v) [AddCommGroup P] [Module R P] :
    Type v :=
  {M : Submodule R P // IsDirectSummandSubmodule M ∧ M ≠ ⊥ ∧ M ≠ ⊤}

namespace ProperDirectSummand

instance instPartialOrder {R : Type u} [Ring R] {P : Type v} [AddCommGroup P] [Module R P] :
    PartialOrder (ProperDirectSummand R P) := Subtype.partialOrder _

/-- Underlying `R`-submodule of a proper nonzero direct summand. -/
def toSubmodule {R : Type u} [Ring R] {P : Type v} [AddCommGroup P] [Module R P]
    (M : ProperDirectSummand R P) : Submodule R P := M.1

@[simp]
theorem toSubmodule_mk {R : Type u} [Ring R] {P : Type v} [AddCommGroup P] [Module R P]
    (M : Submodule R P) (h : IsDirectSummandSubmodule M ∧ M ≠ ⊥ ∧ M ≠ ⊤) :
    toSubmodule ⟨M, h⟩ = M := rfl

/-- Every element of `ProperDirectSummand R P` is a direct summand of `P`. -/
theorem isDirectSummand {R : Type u} [Ring R] {P : Type v} [AddCommGroup P] [Module R P]
    (M : ProperDirectSummand R P) : IsDirectSummandSubmodule M.1 := M.2.1

/-- Every element of `ProperDirectSummand R P` is nonzero. -/
theorem ne_bot {R : Type u} [Ring R] {P : Type v} [AddCommGroup P] [Module R P]
    (M : ProperDirectSummand R P) : M.1 ≠ ⊥ := M.2.2.1

/-- Every element of `ProperDirectSummand R P` is proper. -/
theorem ne_top {R : Type u} [Ring R] {P : Type v} [AddCommGroup P] [Module R P]
    (M : ProperDirectSummand R P) : M.1 ≠ ⊤ := M.2.2.2

@[ext]
theorem ext {R : Type u} [Ring R] {P : Type v} [AddCommGroup P] [Module R P]
    {M₁ M₂ : ProperDirectSummand R P} (h : M₁.1 = M₂.1) : M₁ = M₂ := Subtype.ext h

@[simp]
theorem le_iff {R : Type u} [Ring R] {P : Type v} [AddCommGroup P] [Module R P]
    {M₁ M₂ : ProperDirectSummand R P} : M₁ ≤ M₂ ↔ M₁.1 ≤ M₂.1 := Iff.rfl

@[simp]
theorem lt_iff {R : Type u} [Ring R] {P : Type v} [AddCommGroup P] [Module R P]
    {M₁ M₂ : ProperDirectSummand R P} : M₁ < M₂ ↔ M₁.1 < M₂.1 := Iff.rfl

/-- Order isomorphism on proper direct summands induced by an `R`-linear equivalence
(`\label{def:qfg-direct-summand-poset}`). -/
def mapLinearEquiv {R : Type u} [Ring R] {P : Type v} [AddCommGroup P] [Module R P]
    {P' : Type w} [AddCommGroup P'] [Module R P'] (e : P ≃ₗ[R] P') :
    ProperDirectSummand R P ≃o ProperDirectSummand R P' where
  toFun M :=
    ⟨M.1.map e.toLinearMap,
      ⟨M.isDirectSummand.map_linearEquiv e,
        (Submodule.orderIsoMapComap e).map_bot ▸
          (Submodule.orderIsoMapComap e).injective.ne M.ne_bot,
        (Submodule.orderIsoMapComap e).map_top ▸
          (Submodule.orderIsoMapComap e).injective.ne M.ne_top⟩⟩
  invFun M' :=
    ⟨M'.1.map e.symm.toLinearMap,
      ⟨M'.isDirectSummand.map_linearEquiv e.symm,
        (Submodule.orderIsoMapComap e.symm).map_bot ▸
          (Submodule.orderIsoMapComap e.symm).injective.ne M'.ne_bot,
        (Submodule.orderIsoMapComap e.symm).map_top ▸
          (Submodule.orderIsoMapComap e.symm).injective.ne M'.ne_top⟩⟩
  left_inv M := by
    apply ext
    have hid : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id :=
      LinearMap.ext e.symm_apply_apply
    change (M.1.map e.toLinearMap).map e.symm.toLinearMap = M.1
    rw [← Submodule.map_comp, hid, Submodule.map_id]
  right_inv M' := by
    apply ext
    have hid : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id :=
      LinearMap.ext e.apply_symm_apply
    change (M'.1.map e.symm.toLinearMap).map e.toLinearMap = M'.1
    rw [← Submodule.map_comp, hid, Submodule.map_id]
  map_rel_iff' := fun {_ _} ↦ (Submodule.orderIsoMapComap e).le_iff_le

@[simp]
theorem toSubmodule_mapLinearEquiv {R : Type u} [Ring R] {P : Type v} [AddCommGroup P]
    [Module R P] {P' : Type w} [AddCommGroup P'] [Module R P'] (e : P ≃ₗ[R] P')
    (M : ProperDirectSummand R P) :
    (mapLinearEquiv e M).toSubmodule = M.toSubmodule.map e.toLinearMap := rfl

@[simp]
theorem mapLinearEquiv_refl {R : Type u} [Ring R] {P : Type v} [AddCommGroup P] [Module R P] :
    mapLinearEquiv (LinearEquiv.refl R P) = OrderIso.refl (ProperDirectSummand R P) := by
  ext M x
  change x ∈ M.1.map LinearMap.id ↔ x ∈ M.1
  rw [Submodule.map_id]

@[simp]
theorem mapLinearEquiv_symm {R : Type u} [Ring R] {P : Type v} [AddCommGroup P] [Module R P]
    {P' : Type w} [AddCommGroup P'] [Module R P'] (e : P ≃ₗ[R] P') :
    (mapLinearEquiv e).symm = mapLinearEquiv e.symm := rfl

theorem mapLinearEquiv_trans {R : Type u} [Ring R] {P : Type v} [AddCommGroup P] [Module R P]
    {P' : Type w} [AddCommGroup P'] [Module R P'] {P'' : Type*} [AddCommGroup P''] [Module R P'']
    (e₁ : P ≃ₗ[R] P') (e₂ : P' ≃ₗ[R] P'') :
    (mapLinearEquiv e₁).trans (mapLinearEquiv e₂) = mapLinearEquiv (e₁.trans e₂) := by
  ext M z
  change z ∈ (M.1.map e₁.toLinearMap).map e₂.toLinearMap ↔ z ∈ M.1.map (e₁.trans e₂).toLinearMap
  rw [← Submodule.map_comp]
  rfl

end ProperDirectSummand

/-- Simplicial order complex `Δ(S_R(P))` of proper nonzero direct summands
(`\label{def:qfg-direct-summand-poset}`). -/
noncomputable def summandOrderComplex (R : Type u) [Ring R] (P : Type v)
    [AddCommGroup P] [Module R P] : AbstractSimplicialComplex (ProperDirectSummand R P) :=
  TauCeti.AbstractSimplicialComplex.orderComplex (ProperDirectSummand R P)

@[simp]
theorem summandOrderComplex_def (R : Type u) [Ring R] (P : Type v) [AddCommGroup P] [Module R P] :
    summandOrderComplex R P =
      TauCeti.AbstractSimplicialComplex.orderComplex (ProperDirectSummand R P) := rfl

/-- Every projective module over an integral domain is torsion-free
(`\label{thm:qfg-summand-iff-torsionfree-quotient}`). -/
theorem isTorsionFree_of_projective (R : Type*) [CommRing R] [IsDomain R]
    (P : Type*) [AddCommGroup P] [Module R P] [Module.Projective R P] :
    Module.IsTorsionFree R P := by
  obtain ⟨s, hs⟩ := ‹Module.Projective R P›.out
  refine Module.IsTorsionFree.of_smul_eq_zero fun r x hrx ↦ ?_
  by_cases hr : r = 0
  · exact Or.inl hr
  · refine Or.inr ?_
    have hs0 : s x = 0 := by
      ext p
      have hp : (s (r • x)) p = 0 := by rw [hrx, map_zero, Finsupp.zero_apply]
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul] at hp
      exact (mul_eq_zero.mp hp).resolve_left hr
    have hx := hs x
    rw [hs0, map_zero] at hx
    exact hx.symm

private lemma isTorsionFree_iff_noZeroSMulDivisors (R : Type*) [CommRing R] [IsDomain R]
    (Q : Type*) [AddCommGroup Q] [Module R Q] :
    Module.IsTorsionFree R Q ↔ NoZeroSMulDivisors R Q := by
  rw [Module.isTorsionFree_iff_smul_eq_zero, noZeroSMulDivisors_iff_right_eq_zero_of_smul]
  refine ⟨fun h r hr m hrm ↦ (h r m hrm).resolve_left hr, fun h r m hrm ↦ ?_⟩
  by_cases hr : r = 0
  · exact Or.inl hr
  · exact Or.inr (h r hr m hrm)

/-- Over a Dedekind domain `R`, a submodule `M ≤ P` of a finitely generated torsion-free `R`-module
`P` is a direct summand if and only if `P ⧸ M` is torsion-free
(`\label{thm:qfg-summand-iff-torsionfree-quotient}`). -/
theorem isDirectSummandSubmodule_iff_isTorsionFree_quotient_of_isTorsionFree
    {R : Type*} [CommRing R] [IsDedekindDomain R] {P : Type*} [AddCommGroup P] [Module R P]
    [Module.Finite R P] [Module.IsTorsionFree R P] (M : Submodule R P) :
    IsDirectSummandSubmodule M ↔ Module.IsTorsionFree R (P ⧸ M) := by
  constructor
  · rintro ⟨Q, hQ⟩
    let f : (P ⧸ M) →ₗ[R] P := Q.subtype.comp (M.quotientEquivOfIsCompl Q hQ).toLinearMap
    exact Function.Injective.moduleIsTorsionFree f
      (Q.injective_subtype.comp (M.quotientEquivOfIsCompl Q hQ).injective) f.map_smul
  · intro _
    have _ : Module.Finite R (P ⧸ M) :=
      Module.Finite.of_surjective M.mkQ (Submodule.mkQ_surjective M)
    have _ : Module.Projective R (P ⧸ M) := Module.projective_of_finite_of_isTorsionFree R
    obtain ⟨s, hs⟩ :=
      Module.projective_lifting_property M.mkQ LinearMap.id (Submodule.mkQ_surjective M)
    refine ⟨LinearMap.range s, ⟨Submodule.disjoint_def.mpr ?_, codisjoint_iff_le_sup.mpr ?_⟩⟩
    · rintro x hxM ⟨q, rfl⟩
      have hq : M.mkQ (s q) = q := LinearMap.congr_fun hs q
      have h0 : M.mkQ (s q) = 0 := (Submodule.Quotient.mk_eq_zero M).mpr hxM
      rw [← hq, h0, map_zero]
    · intro x _
      have hsq : M.mkQ (s (M.mkQ x)) = M.mkQ x := LinearMap.congr_fun hs (M.mkQ x)
      have hm : x - s (M.mkQ x) ∈ M := by
        rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, hsq, sub_self]
      rw [← sub_add_cancel x (s (M.mkQ x))]
      exact Submodule.add_mem_sup hm (LinearMap.mem_range_self s (M.mkQ x))

/-- **Characterization via Torsion-Free Quotient**: over a Dedekind domain `R`, a submodule `M ≤ P`
of a finitely generated projective `R`-module `P` is a direct summand if and only if `P ⧸ M` is
torsion-free (`\label{thm:qfg-summand-iff-torsionfree-quotient}`). -/
theorem isDirectSummandSubmodule_iff_isTorsionFree_quotient
    {R : Type*} [CommRing R] [IsDedekindDomain R] {P : Type*} [AddCommGroup P] [Module R P]
    [Module.Finite R P] [Module.Projective R P] (M : Submodule R P) :
    IsDirectSummandSubmodule M ↔ Module.IsTorsionFree R (P ⧸ M) := by
  have _ : Module.IsTorsionFree R P := isTorsionFree_of_projective R P
  exact isDirectSummandSubmodule_iff_isTorsionFree_quotient_of_isTorsionFree M

/-- Equivalent formulation via `NoZeroSMulDivisors R (P ⧸ M)`
(`\label{thm:qfg-summand-iff-torsionfree-quotient}`). -/
theorem isDirectSummandSubmodule_iff_noZeroSMulDivisors_quotient
    {R : Type*} [CommRing R] [IsDedekindDomain R] {P : Type*} [AddCommGroup P] [Module R P]
    [Module.Finite R P] [Module.Projective R P] (M : Submodule R P) :
    IsDirectSummandSubmodule M ↔ NoZeroSMulDivisors R (P ⧸ M) :=
  (isDirectSummandSubmodule_iff_isTorsionFree_quotient M).trans
    (isTorsionFree_iff_noZeroSMulDivisors R (P ⧸ M))

/-! ### 2. Saturation order isomorphism and simplicial identification with the Tits building -/

/-- Order isomorphism on `ProperSubspace F V` induced by an `F`-linear equivalence
(`\label{thm:qfg-saturation-order-iso}`). -/
def properSubspaceMapLinearEquiv {F : Type u} [DivisionRing F]
    {V : Type v} [AddCommGroup V] [Module F V] {V' : Type w} [AddCommGroup V'] [Module F V']
    (e : V ≃ₗ[F] V') :
    SolomonTitsBuilding.ProperSubspace F V ≃o SolomonTitsBuilding.ProperSubspace F V' where
  toFun W :=
    ⟨W.1.map e.toLinearMap,
      ⟨(Submodule.orderIsoMapComap e).map_bot ▸
          (Submodule.orderIsoMapComap e).injective.ne W.ne_bot,
        (Submodule.orderIsoMapComap e).map_top ▸
          (Submodule.orderIsoMapComap e).injective.ne W.ne_top⟩⟩
  invFun W' :=
    ⟨W'.1.map e.symm.toLinearMap,
      ⟨(Submodule.orderIsoMapComap e.symm).map_bot ▸
          (Submodule.orderIsoMapComap e.symm).injective.ne W'.ne_bot,
        (Submodule.orderIsoMapComap e.symm).map_top ▸
          (Submodule.orderIsoMapComap e.symm).injective.ne W'.ne_top⟩⟩
  left_inv W := by
    apply SolomonTitsBuilding.ProperSubspace.ext
    have hid : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id :=
      LinearMap.ext e.symm_apply_apply
    change (W.1.map e.toLinearMap).map e.symm.toLinearMap = W.1
    rw [← Submodule.map_comp, hid, Submodule.map_id]
  right_inv W' := by
    apply SolomonTitsBuilding.ProperSubspace.ext
    have hid : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id :=
      LinearMap.ext e.apply_symm_apply
    change (W'.1.map e.symm.toLinearMap).map e.toLinearMap = W'.1
    rw [← Submodule.map_comp, hid, Submodule.map_id]
  map_rel_iff' := fun {_ _} ↦ (Submodule.orderIsoMapComap e).le_iff_le

@[simp]
theorem toSubmodule_properSubspaceMapLinearEquiv {F : Type u} [DivisionRing F]
    {V : Type v} [AddCommGroup V] [Module F V] {V' : Type w} [AddCommGroup V'] [Module F V']
    (e : V ≃ₗ[F] V') (W : SolomonTitsBuilding.ProperSubspace F V) :
    (properSubspaceMapLinearEquiv e W).toSubmodule = W.toSubmodule.map e.toLinearMap := rfl

private lemma exists_ne_zero_smul_mem_of_mem_span_subtype
    {R : Type*} [CommRing R] [IsDedekindDomain R]
    {F : Type u} [Field F] [Algebra R F] [IsFractionRing R F]
    {V : Type v} [AddCommGroup V] [Module R V] [Module F V] [IsScalarTower R F V]
    {Λ : Submodule R V} (M : Submodule R Λ) {v : V}
    (hv : v ∈ Submodule.span F (Λ.subtype '' (M : Set Λ))) :
    ∃ d : R, d ≠ 0 ∧ ∃ m ∈ M, d • v = (m : V) := by
  induction hv using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨m, hm, rfl⟩
    exact ⟨1, one_ne_zero, m, hm, one_smul R (m : V)⟩
  | zero => exact ⟨1, one_ne_zero, 0, M.zero_mem, smul_zero 1⟩
  | add y z _ _ hy hz =>
    rcases hy with ⟨d₁, hd₁, m₁, hm₁, h₁⟩
    rcases hz with ⟨d₂, hd₂, m₂, hm₂, h₂⟩
    refine ⟨d₁ * d₂, mul_ne_zero hd₁ hd₂, d₂ • m₁ + d₁ • m₂,
      M.add_mem (M.smul_mem d₂ hm₁) (M.smul_mem d₁ hm₂), ?_⟩
    rw [smul_add, mul_comm d₁ d₂, mul_smul, h₁, mul_comm d₂ d₁, mul_smul, h₂]
    rfl
  | smul c y _ hy =>
    rcases hy with ⟨d₁, hd₁, m₁, hm₁, h₁⟩
    obtain ⟨⟨a, b⟩, hcab⟩ := IsLocalization.surj R⁰ c
    have hb0 : (b : R) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b.2
    refine ⟨d₁ * (b : R), mul_ne_zero hd₁ hb0, a • m₁, M.smul_mem a hm₁, ?_⟩
    have hby : (b : R) • (c • y) = a • y := by
      rw [← algebraMap_smul F (b : R) (c • y), smul_smul, mul_comm (algebraMap R F b) c, hcab,
        algebraMap_smul]
    rw [mul_smul, hby, smul_comm d₁ a y, h₁]
    rfl

private lemma isTorsionFree_submodule_of_fractionRing_tower
    {R : Type*} [CommRing R] [IsDedekindDomain R]
    (F : Type u) [Field F] [Algebra R F] [IsFractionRing R F]
    {V : Type v} [AddCommGroup V] [Module R V] [Module F V] [IsScalarTower R F V]
    (Λ : Submodule R V) :
    Module.IsTorsionFree R Λ := by
  have _ : Module.IsTorsionFree R V := by
    refine Module.IsTorsionFree.of_smul_eq_zero fun r v hrv ↦ ?_
    by_cases hr : r = 0
    · exact Or.inl hr
    · have hrF : algebraMap R F r ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hr)
      rw [← algebraMap_smul F r v] at hrv
      exact Or.inr ((smul_eq_zero.mp hrv).resolve_left hrF)
  exact Function.Injective.moduleIsTorsionFree Λ.subtype Λ.injective_subtype Λ.subtype.map_smul

/-- Contraction `(W.restrictScalars R).comap Λ.subtype` of any `F`-subspace `W ≤ V` to a full
`R`-lattice `Λ ≤ V` over a Dedekind domain is a direct summand of `Λ`
(`\label{thm:qfg-saturation-order-iso}`). -/
theorem isDirectSummandSubmodule_comap_subtype_of_isLattice
    {R : Type*} [CommRing R] [IsDedekindDomain R]
    {F : Type u} [Field F] [Algebra R F] [IsFractionRing R F]
    {V : Type v} [AddCommGroup V] [Module R V] [Module F V] [IsScalarTower R F V]
    (Λ : Submodule R V) [Submodule.IsFullLattice F Λ] (W : Submodule F V) :
    IsDirectSummandSubmodule ((W.restrictScalars R).comap Λ.subtype) := by
  have _ : Module.Finite R Λ := Submodule.IsLattice.finite F Λ
  have _ : Module.IsTorsionFree R Λ := isTorsionFree_submodule_of_fractionRing_tower F Λ
  rw [isDirectSummandSubmodule_iff_isTorsionFree_quotient_of_isTorsionFree]
  refine Module.IsTorsionFree.of_smul_eq_zero fun r q hrq ↦ ?_
  by_cases hr : r = 0
  · exact Or.inl hr
  · refine Or.inr ?_
    rcases Submodule.Quotient.mk_surjective _ q with ⟨x, rfl⟩
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
      Submodule.restrictScalars_mem, LinearMap.map_smul] at hrq
    have hrF : algebraMap R F r ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hr)
    have hmem : (algebraMap R F r) • (x : V) ∈ W := by rwa [algebraMap_smul]
    have hinv := W.smul_mem (algebraMap R F r)⁻¹ hmem
    rw [inv_smul_smul₀ hrF] at hinv
    exact (Submodule.Quotient.mk_eq_zero _).mpr hinv

/-- Extending the contraction `W ∩ Λ` of an `F`-subspace `W ≤ V` recovers `W`
(`\label{thm:qfg-saturation-order-iso}`). -/
theorem span_image_comap_subtype_eq
    {R : Type*} [CommRing R] [IsDedekindDomain R]
    {F : Type u} [Field F] [Algebra R F] [IsFractionRing R F]
    {V : Type v} [AddCommGroup V] [Module R V] [Module F V] [IsScalarTower R F V]
    (Λ : Submodule R V) [Submodule.IsFullLattice F Λ] (W : Submodule F V) :
    Submodule.span F (Λ.subtype '' (((W.restrictScalars R).comap Λ.subtype : Submodule R Λ) :
      Set Λ)) = W := by
  refine le_antisymm (Submodule.span_le.mpr ?_) fun w hw ↦ ?_
  · rintro v ⟨x, hx, rfl⟩
    exact hx
  · have htop : w ∈ Submodule.span F (Λ.subtype '' ((⊤ : Submodule R Λ) : Set Λ)) := by
      have himg : Λ.subtype '' ((⊤ : Submodule R Λ) : Set Λ) = (Λ : Set V) := by
        ext y
        simp
      rw [himg, Submodule.IsFullLattice.span_eq_top (A := F) (M := Λ)]
      trivial
    obtain ⟨d, hd0, m, _, hdw⟩ :=
      exists_ne_zero_smul_mem_of_mem_span_subtype (F := F) (⊤ : Submodule R Λ) htop
    have hdF : algebraMap R F d ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hd0)
    have hmW : m ∈ (W.restrictScalars R).comap Λ.subtype := by
      change (m : V) ∈ W
      rw [← hdw, ← algebraMap_smul F d w]
      exact W.smul_mem (algebraMap R F d) hw
    have hm_span : (m : V) ∈ Submodule.span F
        (Λ.subtype '' (((W.restrictScalars R).comap Λ.subtype : Submodule R Λ) : Set Λ)) :=
      Submodule.subset_span ⟨m, hmW, rfl⟩
    have hinv := Submodule.smul_mem _ (algebraMap R F d)⁻¹ hm_span
    rwa [← hdw, ← algebraMap_smul F d w, inv_smul_smul₀ hdF] at hinv

/-- Contracting `span_F M` back to a full lattice `Λ` recovers any direct summand `M ≤ Λ`
(`\label{thm:qfg-saturation-order-iso}`). -/
theorem comap_subtype_span_image_eq
    {R : Type*} [CommRing R] [IsDedekindDomain R]
    {F : Type u} [Field F] [Algebra R F] [IsFractionRing R F]
    {V : Type v} [AddCommGroup V] [Module R V] [Module F V] [IsScalarTower R F V]
    {Λ : Submodule R V} [Submodule.IsFullLattice F Λ] {M : Submodule R Λ}
    (hM : IsDirectSummandSubmodule M) :
    ((Submodule.span F (Λ.subtype '' (M : Set Λ))).restrictScalars R).comap Λ.subtype = M := by
  refine le_antisymm (fun x hx ↦ ?_) fun x hx ↦ Submodule.subset_span ⟨x, hx, rfl⟩
  change (x : V) ∈ Submodule.span F (Λ.subtype '' (M : Set Λ)) at hx
  obtain ⟨d, hd0, m, hm, hdx⟩ := exists_ne_zero_smul_mem_of_mem_span_subtype (F := F) M hx
  have hdx_eq : d • x = m := Λ.injective_subtype hdx
  have _ : Module.Finite R Λ := Submodule.IsLattice.finite F Λ
  have _ : Module.IsTorsionFree R Λ := isTorsionFree_submodule_of_fractionRing_tower F Λ
  have _ : Module.IsTorsionFree R (Λ ⧸ M) :=
    (isDirectSummandSubmodule_iff_isTorsionFree_quotient_of_isTorsionFree M).mp hM
  have hq0 : d • (Submodule.Quotient.mk x : Λ ⧸ M) = 0 := by
    rw [← Submodule.Quotient.mk_smul, hdx_eq, Submodule.Quotient.mk_eq_zero]
    exact hm
  exact (Submodule.Quotient.mk_eq_zero M).mp ((smul_eq_zero.mp hq0).resolve_left hd0)

/-- Order isomorphism between all direct summands of a full `R`-lattice `Λ ≤ V` and all
`F`-subspaces of `V` (`\label{thm:qfg-saturation-order-iso}`). -/
noncomputable def latticeDirectSummandOrderIsoSubspace
    (R : Type*) [CommRing R] [IsDedekindDomain R]
    (F : Type u) [Field F] [Algebra R F] [IsFractionRing R F]
    (V : Type v) [AddCommGroup V] [Module R V] [Module F V] [IsScalarTower R F V]
    (Λ : Submodule R V) [Submodule.IsFullLattice F Λ] :
    {M : Submodule R Λ // IsDirectSummandSubmodule M} ≃o Submodule F V where
  toFun M := Submodule.span F (Λ.subtype '' (M.1 : Set Λ))
  invFun W := ⟨(W.restrictScalars R).comap Λ.subtype,
    isDirectSummandSubmodule_comap_subtype_of_isLattice (F := F) Λ W⟩
  left_inv M := Subtype.ext (comap_subtype_span_image_eq (F := F) M.2)
  right_inv W := span_image_comap_subtype_eq Λ W
  map_rel_iff' := by
    intro M₁ M₂
    refine ⟨fun hle ↦ ?_, fun hle ↦ Submodule.span_mono (Set.image_mono hle)⟩
    change M₁.1 ≤ M₂.1
    rw [← comap_subtype_span_image_eq (F := F) M₁.2,
      ← comap_subtype_span_image_eq (F := F) M₂.2]
    intro x hx
    exact hle hx

/-- **Lattice Saturation Equivalence**: for a full `R`-lattice `Λ ≤ V` over a Dedekind domain `R`
with fraction field `F`, `M ↦ span_F (Λ.subtype '' M)` and `W ↦ W.comap Λ.subtype` establish an
order isomorphism `ProperDirectSummand R Λ ≃o SolomonTitsBuilding.ProperSubspace F V`
(`\label{thm:qfg-saturation-order-iso}`). -/
noncomputable def latticeProperDirectSummandOrderIso
    (R : Type*) [CommRing R] [IsDedekindDomain R]
    (F : Type u) [Field F] [Algebra R F] [IsFractionRing R F]
    (V : Type v) [AddCommGroup V] [Module R V] [Module F V] [IsScalarTower R F V]
    (Λ : Submodule R V) [Submodule.IsFullLattice F Λ] :
    ProperDirectSummand R Λ ≃o SolomonTitsBuilding.ProperSubspace F V where
  toFun M :=
    ⟨Submodule.span F (Λ.subtype '' (M.1 : Set Λ)),
      ⟨fun hbot ↦ M.ne_bot (by
          rw [← comap_subtype_span_image_eq (F := F) M.isDirectSummand, hbot]
          ext x
          simp),
        fun htop ↦ M.ne_top (by
          rw [← comap_subtype_span_image_eq (F := F) M.isDirectSummand, htop]
          ext x
          simp)⟩⟩
  invFun W :=
    ⟨(W.1.restrictScalars R).comap Λ.subtype,
      ⟨isDirectSummandSubmodule_comap_subtype_of_isLattice (F := F) Λ W.1,
        fun hbot ↦ W.ne_bot (by
          rw [← span_image_comap_subtype_eq (F := F) Λ W.1, hbot]
          simp),
        fun htop ↦ W.ne_top (by
          rw [← span_image_comap_subtype_eq (F := F) Λ W.1, htop]
          have himg : Λ.subtype '' ((⊤ : Submodule R Λ) : Set Λ) = (Λ : Set V) := by
            ext y
            simp
          rw [himg]
          exact Submodule.IsFullLattice.span_eq_top (A := F) (M := Λ))⟩⟩
  left_inv M := ProperDirectSummand.ext (comap_subtype_span_image_eq (F := F) M.isDirectSummand)
  right_inv W := SolomonTitsBuilding.ProperSubspace.ext (span_image_comap_subtype_eq Λ W.1)
  map_rel_iff' := by
    intro M₁ M₂
    refine ⟨fun hle ↦ ?_, fun hle ↦ Submodule.span_mono (Set.image_mono hle)⟩
    rw [ProperDirectSummand.le_iff,
      ← comap_subtype_span_image_eq (F := F) M₁.isDirectSummand,
      ← comap_subtype_span_image_eq (F := F) M₂.isDirectSummand]
    intro x hx
    exact hle hx

@[simp]
theorem toSubmodule_latticeProperDirectSummandOrderIso
    {R : Type*} [CommRing R] [IsDedekindDomain R]
    {F : Type u} [Field F] [Algebra R F] [IsFractionRing R F]
    {V : Type v} [AddCommGroup V] [Module R V] [Module F V] [IsScalarTower R F V]
    (Λ : Submodule R V) [Submodule.IsFullLattice F Λ] (M : ProperDirectSummand R Λ) :
    (latticeProperDirectSummandOrderIso R F V Λ M).toSubmodule =
      Submodule.span F (Λ.subtype '' (M.1 : Set Λ)) := rfl

@[simp]
theorem toSubmodule_latticeProperDirectSummandOrderIso_symm
    {R : Type*} [CommRing R] [IsDedekindDomain R]
    {F : Type u} [Field F] [Algebra R F] [IsFractionRing R F]
    {V : Type v} [AddCommGroup V] [Module R V] [Module F V] [IsScalarTower R F V]
    (Λ : Submodule R V) [Submodule.IsFullLattice F Λ]
    (W : SolomonTitsBuilding.ProperSubspace F V) :
    ((latticeProperDirectSummandOrderIso R F V Λ).symm W).toSubmodule =
      (W.toSubmodule.restrictScalars R).comap Λ.subtype := rfl

/-- Over an integral domain `R` with fraction field `F`, `P →ₗ[R] F ⊗[R] P` is injective for every
torsion-free `R`-module `P` (`\label{thm:qfg-saturation-order-iso}`). -/
theorem injective_tensorProduct_mk_of_isTorsionFree (R F P : Type*)
    [CommRing R] [IsDomain R] [Field F] [Algebra R F] [IsFractionRing R F]
    [AddCommGroup P] [Module R P] [Module.IsTorsionFree R P] :
    Function.Injective (TensorProduct.mk R F P 1) := by
  rw [IsLocalizedModule.injective_iff_isRegular R⁰ (TensorProduct.mk R F P 1)]
  exact fun c _ _ hxy ↦ smul_right_injective P (mem_nonZeroDivisors_iff_ne_zero.mp c.2) hxy

/-- The image of a finitely generated `R`-module `P` in `F ⊗[R] P` is a full `R`-lattice
(`\label{thm:qfg-saturation-order-iso}`). -/
theorem isLattice_range_tensorProduct_mk_of_finite (R F P : Type*)
    [CommRing R] [Field F] [Algebra R F] [IsFractionRing R F]
    [AddCommGroup P] [Module R P] [Module.Finite R P] :
    Submodule.IsFullLattice F (LinearMap.range (TensorProduct.mk R F P 1)) := by
  refine { toIsLattice := .of_fg F ?_, span_eq_top := ?_ }
  · rw [LinearMap.range_eq_map]
    exact (Module.Finite.fg_top (R := R) (M := P)).map (TensorProduct.mk R F P 1)
  · rw [eq_top_iff]
    rintro z -
    induction z using TensorProduct.inductionOn with
    | tmul c p =>
      rw [← mul_one c, ← smul_eq_mul, ← TensorProduct.smul_tmul']
      exact Submodule.smul_mem _ c (Submodule.subset_span ⟨p, rfl⟩)
    | add _ _ hx hy => exact Submodule.add_mem _ hx hy

/-- Base-changing a finitely generated `R`-module `P` to `F` gives a finite-dimensional space
(`\label{prop:qfg-summand-rank-properties}`). -/
theorem finiteDimensional_tensorProduct_of_finite (R F P : Type*)
    [CommRing R] [Field F] [Algebra R F] [AddCommGroup P] [Module R P] [Module.Finite R P] :
    FiniteDimensional F (F ⊗[R] P) := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := P)
  refine Module.finite_def.mpr ⟨s.image (TensorProduct.mk R F P 1), ?_⟩
  rw [Finset.coe_image, ← Submodule.span_span_of_tower R F, ← Submodule.map_span, hs,
    ← LinearMap.range_eq_map, eq_top_iff]
  rintro z -
  induction z using TensorProduct.inductionOn with
  | tmul c p =>
    rw [← mul_one c, ← smul_eq_mul, ← TensorProduct.smul_tmul']
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨p, rfl⟩)
  | add _ _ hx hy => exact Submodule.add_mem _ hx hy

/-- Canonical `R`-linear equivalence from a torsion-free `R`-module `P` onto its lattice image in
`F ⊗[R] P` (`\label{thm:qfg-saturation-order-iso}`). -/
noncomputable def toTensorLatticeLinearEquiv (R : Type*) [CommRing R] [IsDomain R]
    (F : Type*) [Field F] [Algebra R F] [IsFractionRing R F]
    (P : Type*) [AddCommGroup P] [Module R P] [Module.IsTorsionFree R P] :
    P ≃ₗ[R] LinearMap.range (TensorProduct.mk R F P 1) :=
  LinearEquiv.ofInjective (TensorProduct.mk R F P 1)
    (injective_tensorProduct_mk_of_isTorsionFree R F P)

@[simp]
theorem coe_toTensorLatticeLinearEquiv_apply {R : Type*} [CommRing R] [IsDomain R]
    {F : Type*} [Field F] [Algebra R F] [IsFractionRing R F]
    {P : Type*} [AddCommGroup P] [Module R P] [Module.IsTorsionFree R P] (x : P) :
    (toTensorLatticeLinearEquiv R F P x : F ⊗[R] P) = (1 : F) ⊗ₜ[R] x := rfl

/-- **Saturation / Intersection Equivalence**: over a Dedekind domain `R` with fraction field `F`,
base-change `M ↦ M.baseChange F` and contraction `W ↦ {x ∈ P | 1 ⊗ x ∈ W}` establish a canonical
order isomorphism `ProperDirectSummand R P ≃o SolomonTitsBuilding.ProperSubspace F (F ⊗[R] P)`
(`\label{thm:qfg-saturation-order-iso}`). -/
noncomputable def properDirectSummandOrderIsoProperSubspace
    (R : Type u) [CommRing R] [IsDedekindDomain R]
    (F : Type v) [Field F] [Algebra R F] [IsFractionRing R F]
    (P : Type w) [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P] :
    ProperDirectSummand R P ≃o SolomonTitsBuilding.ProperSubspace F (F ⊗[R] P) :=
  let _ : Module.IsTorsionFree R P := isTorsionFree_of_projective R P
  let _ : Submodule.IsFullLattice F (LinearMap.range (TensorProduct.mk R F P 1)) :=
    isLattice_range_tensorProduct_mk_of_finite R F P
  (ProperDirectSummand.mapLinearEquiv (toTensorLatticeLinearEquiv R F P)).trans
    (latticeProperDirectSummandOrderIso R F (F ⊗[R] P)
      (LinearMap.range (TensorProduct.mk R F P 1)))

@[simp]
theorem toSubmodule_properDirectSummandOrderIsoProperSubspace
    {R : Type u} [CommRing R] [IsDedekindDomain R]
    {F : Type v} [Field F] [Algebra R F] [IsFractionRing R F]
    {P : Type w} [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P]
    (M : ProperDirectSummand R P) :
    (properDirectSummandOrderIsoProperSubspace R F P M).toSubmodule = M.1.baseChange F := by
  have _ : Module.IsTorsionFree R P := isTorsionFree_of_projective R P
  have himg : (LinearMap.range (TensorProduct.mk R F P 1)).subtype ''
      ((M.1.map (toTensorLatticeLinearEquiv R F P).toLinearMap :
        Submodule R (LinearMap.range (TensorProduct.mk R F P 1))) :
        Set (LinearMap.range (TensorProduct.mk R F P 1))) =
      (M.1.map (TensorProduct.mk R F P 1) : Set (F ⊗[R] P)) := by
    ext z
    simp only [Set.mem_image, SetLike.mem_coe, Submodule.mem_map]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, by simp⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨toTensorLatticeLinearEquiv R F P x, ⟨x, hx, rfl⟩, by simp⟩
  rw [Submodule.baseChange_eq_span]
  exact congrArg (Submodule.span F) himg

/-- The image subspace equals `LinearMap.range (AlgebraTensorModule.map LinearMap.id M.1.subtype)`
(`\label{thm:qfg-saturation-order-iso}`). -/
theorem toSubmodule_properDirectSummandOrderIsoProperSubspace_eq_range
    {R : Type u} [CommRing R] [IsDedekindDomain R]
    {F : Type v} [Field F] [Algebra R F] [IsFractionRing R F]
    {P : Type w} [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P]
    (M : ProperDirectSummand R P) :
    (properDirectSummandOrderIsoProperSubspace R F P M).toSubmodule =
      LinearMap.range
        (TensorProduct.AlgebraTensorModule.map (LinearMap.id : F →ₗ[F] F) M.1.subtype) := by
  rw [toSubmodule_properDirectSummandOrderIsoProperSubspace]
  rfl

@[simp]
theorem toSubmodule_properDirectSummandOrderIsoProperSubspace_symm
    {R : Type u} [CommRing R] [IsDedekindDomain R]
    {F : Type v} [Field F] [Algebra R F] [IsFractionRing R F]
    {P : Type w} [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P]
    (W : SolomonTitsBuilding.ProperSubspace F (F ⊗[R] P)) :
    ((properDirectSummandOrderIsoProperSubspace R F P).symm W).toSubmodule =
      (W.toSubmodule.restrictScalars R).comap (TensorProduct.mk R F P 1) := by
  ext x
  have _ : Module.IsTorsionFree R P := isTorsionFree_of_projective R P
  let e := toTensorLatticeLinearEquiv R F P
  change x ∈ (((W.toSubmodule.restrictScalars R).comap
    (LinearMap.range (TensorProduct.mk R F P 1)).subtype).map e.symm.toLinearMap) ↔
    x ∈ (W.toSubmodule.restrictScalars R).comap (TensorProduct.mk R F P 1)
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hyx : (y : F ⊗[R] P) = (1 : F) ⊗ₜ[R] (e.symm y) :=
      (congrArg Subtype.val (e.apply_symm_apply y)).symm
    change (1 : F) ⊗ₜ[R] (e.symm y) ∈ W.toSubmodule
    rwa [← hyx]
  · intro hx
    exact ⟨e x, hx, e.symm_apply_apply x⟩

/-- Membership characterization `{x ∈ P | 1 ⊗ x ∈ W}` for the saturation inverse
(`\label{thm:qfg-saturation-order-iso}`). -/
theorem mem_properDirectSummandOrderIsoProperSubspace_symm_iff
    {R : Type u} [CommRing R] [IsDedekindDomain R]
    {F : Type v} [Field F] [Algebra R F] [IsFractionRing R F]
    {P : Type w} [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P]
    (W : SolomonTitsBuilding.ProperSubspace F (F ⊗[R] P)) (x : P) :
    x ∈ ((properDirectSummandOrderIsoProperSubspace R F P).symm W).1 ↔
      (1 : F) ⊗ₜ[R] x ∈ W.1 := by
  change x ∈ ((properDirectSummandOrderIsoProperSubspace R F P).symm W).toSubmodule ↔
    (1 : F) ⊗ₜ[R] x ∈ W.toSubmodule
  rw [toSubmodule_properDirectSummandOrderIsoProperSubspace_symm]
  rfl

/-- Base-change `F`-linear equivalence `F ⊗[R] P ≃ₗ[F] F ⊗[R] P'` induced by `g : P ≃ₗ[R] P'`
(`\label{thm:qfg-saturation-order-iso}`). -/
noncomputable def baseChangeLinearEquiv {R : Type*} [CommRing R] (F : Type*) [Field F]
    [Algebra R F] {P P' : Type*} [AddCommGroup P] [Module R P] [AddCommGroup P'] [Module R P']
    (g : P ≃ₗ[R] P') : (F ⊗[R] P) ≃ₗ[F] (F ⊗[R] P') :=
  TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl F F) g

@[simp]
theorem baseChangeLinearEquiv_tmul {R : Type*} [CommRing R] (F : Type*) [Field F] [Algebra R F]
    {P P' : Type*} [AddCommGroup P] [Module R P] [AddCommGroup P'] [Module R P']
    (g : P ≃ₗ[R] P') (c : F) (x : P) :
    baseChangeLinearEquiv F g (c ⊗ₜ[R] x) = c ⊗ₜ[R] g x := rfl

/-- **`LinearEquiv`-Equivariance of `properDirectSummandOrderIsoProperSubspace`**: in particular,
`Aut_R(P)` acts on `ProperDirectSummand R P` compatibly with `Aut_F(F ⊗[R] P)` on `T(F ⊗[R] P)`
(`\label{thm:qfg-saturation-order-iso}`). -/
theorem properDirectSummandOrderIsoProperSubspace_mapLinearEquiv
    {R : Type u} [CommRing R] [IsDedekindDomain R]
    {F : Type v} [Field F] [Algebra R F] [IsFractionRing R F]
    {P P' : Type w} [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P]
    [AddCommGroup P'] [Module R P'] [Module.Finite R P'] [Module.Projective R P']
    (g : P ≃ₗ[R] P') (M : ProperDirectSummand R P) :
    properDirectSummandOrderIsoProperSubspace R F P' (ProperDirectSummand.mapLinearEquiv g M) =
      properSubspaceMapLinearEquiv (baseChangeLinearEquiv F g)
        (properDirectSummandOrderIsoProperSubspace R F P M) := by
  apply SolomonTitsBuilding.ProperSubspace.ext
  change (properDirectSummandOrderIsoProperSubspace R F P'
      (ProperDirectSummand.mapLinearEquiv g M)).toSubmodule =
    (properSubspaceMapLinearEquiv (baseChangeLinearEquiv F g)
      (properDirectSummandOrderIsoProperSubspace R F P M)).toSubmodule
  rw [toSubmodule_properDirectSummandOrderIsoProperSubspace,
    toSubmodule_properSubspaceMapLinearEquiv,
    toSubmodule_properDirectSummandOrderIsoProperSubspace]
  change (M.1.map g.toLinearMap).baseChange F =
    (M.1.baseChange F).map (baseChangeLinearEquiv F g).toLinearMap
  rw [Submodule.baseChange_eq_span, Submodule.baseChange_eq_span, LinearMap.map_span]
  congr 1
  ext z
  simp only [Submodule.map_coe, Set.mem_image, SetLike.mem_coe]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨(1 : F) ⊗ₜ[R] x, ⟨x, hx, rfl⟩, by simp⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨g x, ⟨x, hx, rfl⟩, by simp⟩

/-- Forward simplicial map from `summandOrderComplex R P` to `titsBuilding F (F ⊗[R] P)`
(`\label{thm:qfg-saturation-order-iso}`). -/
noncomputable def summandToTitsSimplicialMap
    (R : Type u) [CommRing R] [IsDedekindDomain R]
    (F : Type v) [Field F] [Algebra R F] [IsFractionRing R F]
    (P : Type w) [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P]
    [DecidableEq (SolomonTitsBuilding.ProperSubspace F (F ⊗[R] P))] :
    PreAbstractSimplicialComplex.SimplicialMap
      (summandOrderComplex R P).toPreAbstractSimplicialComplex
      (SolomonTitsBuilding.titsBuilding F (F ⊗[R] P)).toPreAbstractSimplicialComplex :=
  TauCeti.AbstractSimplicialComplex.orderComplexMap
    { toFun := properDirectSummandOrderIsoProperSubspace R F P
      monotone' := (properDirectSummandOrderIsoProperSubspace R F P).monotone }

/-- Inverse simplicial map from `titsBuilding F (F ⊗[R] P)` to `summandOrderComplex R P`
(`\label{thm:qfg-saturation-order-iso}`). -/
noncomputable def titsToSummandSimplicialMap
    (R : Type u) [CommRing R] [IsDedekindDomain R]
    (F : Type v) [Field F] [Algebra R F] [IsFractionRing R F]
    (P : Type w) [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P]
    [DecidableEq (ProperDirectSummand R P)] :
    PreAbstractSimplicialComplex.SimplicialMap
      (SolomonTitsBuilding.titsBuilding F (F ⊗[R] P)).toPreAbstractSimplicialComplex
      (summandOrderComplex R P).toPreAbstractSimplicialComplex :=
  TauCeti.AbstractSimplicialComplex.orderComplexMap
    { toFun := (properDirectSummandOrderIsoProperSubspace R F P).symm
      monotone' := (properDirectSummandOrderIsoProperSubspace R F P).symm.monotone }

/-- `titsToSummandSimplicialMap` is a left inverse to `summandToTitsSimplicialMap`
(`\label{thm:qfg-saturation-order-iso}`). -/
@[simp]
theorem titsToSummand_comp_summandToTits
    (R : Type u) [CommRing R] [IsDedekindDomain R]
    (F : Type v) [Field F] [Algebra R F] [IsFractionRing R F]
    (P : Type w) [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P]
    [DecidableEq (ProperDirectSummand R P)]
    [DecidableEq (SolomonTitsBuilding.ProperSubspace F (F ⊗[R] P))] :
    (titsToSummandSimplicialMap R F P).comp (summandToTitsSimplicialMap R F P) =
      PreAbstractSimplicialComplex.SimplicialMap.id
        (summandOrderComplex R P).toPreAbstractSimplicialComplex := by
  unfold summandToTitsSimplicialMap titsToSummandSimplicialMap summandOrderComplex
    SolomonTitsBuilding.titsBuilding
  apply DFunLike.coe_injective
  rw [PreAbstractSimplicialComplex.SimplicialMap.coe_comp,
    PreAbstractSimplicialComplex.SimplicialMap.coe_id,
    TauCeti.AbstractSimplicialComplex.coe_orderComplexMap,
    TauCeti.AbstractSimplicialComplex.coe_orderComplexMap]
  funext M
  exact (properDirectSummandOrderIsoProperSubspace R F P).symm_apply_apply M

/-- `titsToSummandSimplicialMap` is a right inverse to `summandToTitsSimplicialMap`
(`\label{thm:qfg-saturation-order-iso}`). -/
@[simp]
theorem summandToTits_comp_titsToSummand
    (R : Type u) [CommRing R] [IsDedekindDomain R]
    (F : Type v) [Field F] [Algebra R F] [IsFractionRing R F]
    (P : Type w) [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P]
    [DecidableEq (ProperDirectSummand R P)]
    [DecidableEq (SolomonTitsBuilding.ProperSubspace F (F ⊗[R] P))] :
    (summandToTitsSimplicialMap R F P).comp (titsToSummandSimplicialMap R F P) =
      PreAbstractSimplicialComplex.SimplicialMap.id
        (SolomonTitsBuilding.titsBuilding F (F ⊗[R] P)).toPreAbstractSimplicialComplex := by
  unfold summandToTitsSimplicialMap titsToSummandSimplicialMap summandOrderComplex
    SolomonTitsBuilding.titsBuilding
  apply DFunLike.coe_injective
  rw [PreAbstractSimplicialComplex.SimplicialMap.coe_comp,
    PreAbstractSimplicialComplex.SimplicialMap.coe_id,
    TauCeti.AbstractSimplicialComplex.coe_orderComplexMap,
    TauCeti.AbstractSimplicialComplex.coe_orderComplexMap]
  funext W
  exact (properDirectSummandOrderIsoProperSubspace R F P).apply_symm_apply W

/-- An order isomorphism maps chains in `orderComplex α` to chains in `orderComplex β`. -/
theorem map_mem_orderComplex {α β : Type*} [Preorder α] [Preorder β] (e : α ≃o β)
    {σ : Finset α} (hσ : σ ∈ TauCeti.AbstractSimplicialComplex.orderComplex α) :
    σ.map e.toEquiv.toEmbedding ∈ TauCeti.AbstractSimplicialComplex.orderComplex β := by
  rw [TauCeti.AbstractSimplicialComplex.mem_orderComplex_iff] at hσ ⊢
  refine ⟨Finset.map_nonempty.mpr hσ.1, ?_⟩
  rw [Finset.coe_map]
  exact e.monotone.isChain_image hσ.2

/-- Canonical `DecidableEq`-free order isomorphism between the face posets of
`summandOrderComplex R P` and `titsBuilding F (F ⊗[R] P)`
(`\label{thm:qfg-saturation-order-iso}`). -/
noncomputable def summandFaceOrderIsoTits
    (R : Type u) [CommRing R] [IsDedekindDomain R]
    (F : Type v) [Field F] [Algebra R F] [IsFractionRing R F]
    (P : Type w) [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P] :
    TauCeti.SetLike.Face (summandOrderComplex R P) ≃o
      TauCeti.SetLike.Face (SolomonTitsBuilding.titsBuilding F (F ⊗[R] P)) where
  toFun σ :=
    ⟨σ.1.map (properDirectSummandOrderIsoProperSubspace R F P).toEquiv.toEmbedding,
      map_mem_orderComplex (properDirectSummandOrderIsoProperSubspace R F P) σ.2⟩
  invFun τ :=
    ⟨τ.1.map (properDirectSummandOrderIsoProperSubspace R F P).symm.toEquiv.toEmbedding,
      map_mem_orderComplex (properDirectSummandOrderIsoProperSubspace R F P).symm τ.2⟩
  left_inv σ := Subtype.ext (by
    ext M
    simp)
  right_inv τ := Subtype.ext (by
    ext W
    simp)
  map_rel_iff' := fun {_ _} ↦ Finset.map_subset_map

/-! ### 3. Quillen's rank function and rank-bounded summand filtration -/

/-- Quillen's rank `finrank_F (F ⊗_R M)` of a proper nonzero direct summand `M ≤ P`
(`\label{def:qfg-summand-rank-filtration}`). -/
noncomputable def summandRank (R : Type u) [CommRing R] (F : Type v) [Field F] [Algebra R F]
    (P : Type w) [AddCommGroup P] [Module R P] (M : ProperDirectSummand R P) : ℕ :=
  Module.finrank F (F ⊗[R] M.1)

theorem summandRank_def (R : Type u) [CommRing R] (F : Type v) [Field F] [Algebra R F]
    (P : Type w) [AddCommGroup P] [Module R P] (M : ProperDirectSummand R P) :
    summandRank R F P M = Module.finrank F (F ⊗[R] M.1) := rfl

/-- Rank-`k` truncation subposet `{M : ProperDirectSummand R P // summandRank R F P M ≤ k}` forming
Quillen's rank filtration (`\label{def:qfg-summand-rank-filtration}`). -/
def RankBoundedSummand (R : Type u) [CommRing R] (F : Type v) [Field F] [Algebra R F]
    (P : Type w) [AddCommGroup P] [Module R P] (k : ℕ) : Type w :=
  {M : ProperDirectSummand R P // summandRank R F P M ≤ k}

namespace RankBoundedSummand

instance instPartialOrder {R : Type u} [CommRing R] {F : Type v} [Field F] [Algebra R F]
    {P : Type w} [AddCommGroup P] [Module R P] {k : ℕ} :
    PartialOrder (RankBoundedSummand R F P k) := Subtype.partialOrder _

/-- Underlying proper direct summand of an element of `RankBoundedSummand R F P k`. -/
def toSummand {R : Type u} [CommRing R] {F : Type v} [Field F] [Algebra R F]
    {P : Type w} [AddCommGroup P] [Module R P] {k : ℕ}
    (M : RankBoundedSummand R F P k) : ProperDirectSummand R P := M.1

@[simp]
theorem toSummand_mk {R : Type u} [CommRing R] {F : Type v} [Field F] [Algebra R F]
    {P : Type w} [AddCommGroup P] [Module R P] {k : ℕ}
    (M : ProperDirectSummand R P) (h : summandRank R F P M ≤ k) :
    toSummand ⟨M, h⟩ = M := rfl

/-- Rank bound carried by an element of `RankBoundedSummand R F P k`. -/
theorem summandRank_le {R : Type u} [CommRing R] {F : Type v} [Field F] [Algebra R F]
    {P : Type w} [AddCommGroup P] [Module R P] {k : ℕ}
    (M : RankBoundedSummand R F P k) : summandRank R F P M.1 ≤ k := M.2

@[ext]
theorem ext {R : Type u} [CommRing R] {F : Type v} [Field F] [Algebra R F]
    {P : Type w} [AddCommGroup P] [Module R P] {k : ℕ}
    {M₁ M₂ : RankBoundedSummand R F P k} (h : M₁.1 = M₂.1) : M₁ = M₂ := Subtype.ext h

@[simp]
theorem le_iff {R : Type u} [CommRing R] {F : Type v} [Field F] [Algebra R F]
    {P : Type w} [AddCommGroup P] [Module R P] {k : ℕ}
    {M₁ M₂ : RankBoundedSummand R F P k} : M₁ ≤ M₂ ↔ M₁.1 ≤ M₂.1 := Iff.rfl

@[simp]
theorem lt_iff {R : Type u} [CommRing R] {F : Type v} [Field F] [Algebra R F]
    {P : Type w} [AddCommGroup P] [Module R P] {k : ℕ}
    {M₁ M₂ : RankBoundedSummand R F P k} : M₁ < M₂ ↔ M₁.1 < M₂.1 := Iff.rfl

/-- Monotone filtration inclusion `RankBoundedSummand R F P k →o RankBoundedSummand R F P l` for
`k ≤ l` (`\label{prop:qfg-summand-rank-properties}`). -/
def inclusion {R : Type u} [CommRing R] {F : Type v} [Field F] [Algebra R F]
    {P : Type w} [AddCommGroup P] [Module R P] {k l : ℕ} (hkl : k ≤ l) :
    RankBoundedSummand R F P k →o RankBoundedSummand R F P l where
  toFun M := ⟨M.1, M.2.trans hkl⟩
  monotone' _ _ h := h

@[simp]
theorem toSummand_inclusion {R : Type u} [CommRing R] {F : Type v} [Field F] [Algebra R F]
    {P : Type w} [AddCommGroup P] [Module R P] {k l : ℕ} (hkl : k ≤ l)
    (M : RankBoundedSummand R F P k) :
    (inclusion hkl M).toSummand = M.toSummand := rfl

end RankBoundedSummand

/-- Simplicial order complex `Δ(F_k(P))` of the `k`-th stage of Quillen's rank filtration
(`\label{def:qfg-summand-rank-filtration}`). -/
noncomputable def rankFiltrationComplex (R : Type u) [CommRing R]
    (F : Type v) [Field F] [Algebra R F] (P : Type w) [AddCommGroup P] [Module R P] (k : ℕ) :
    AbstractSimplicialComplex (RankBoundedSummand R F P k) :=
  TauCeti.AbstractSimplicialComplex.orderComplex (RankBoundedSummand R F P k)

@[simp]
theorem rankFiltrationComplex_def (R : Type u) [CommRing R]
    (F : Type v) [Field F] [Algebra R F] (P : Type w) [AddCommGroup P] [Module R P] (k : ℕ) :
    rankFiltrationComplex R F P k =
      TauCeti.AbstractSimplicialComplex.orderComplex (RankBoundedSummand R F P k) := rfl

/-- For any direct summand `M ≤ P`, the base-change map `F ⊗_R M →ₗ[F] F ⊗_R P` is injective, giving
`F ⊗_R M ≃ₗ[F] M.baseChange F` (`\label{prop:qfg-summand-rank-properties}`). -/
noncomputable def tensorSummandEquivBaseChange {R : Type*} [CommRing R]
    (F : Type*) [Field F] [Algebra R F] {P : Type*} [AddCommGroup P] [Module R P]
    {M : Submodule R P} (hM : IsDirectSummandSubmodule M) :
    (F ⊗[R] M) ≃ₗ[F] M.baseChange F := by
  have hinj : Function.Injective (M.subtype.baseChange F) := by
    rcases hM with ⟨Q, hQ⟩
    let π : P →ₗ[R] M := M.projectionOnto Q hQ
    have hleft : Function.LeftInverse (π.baseChange F) (M.subtype.baseChange F) := fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul c m => simp [π, Submodule.projectionOnto_apply_left]
      | add x y hx hy => rw [map_add, map_add, hx, hy]
    exact hleft.injective
  exact LinearEquiv.ofInjective (M.subtype.baseChange F) hinj

/-- `summandRank R F P M` coincides with `subspaceRank` on `T(F ⊗[R] P)`
(`\label{prop:qfg-summand-rank-properties}`). -/
theorem summandRank_eq_subspaceRank
    {R : Type u} [CommRing R] [IsDedekindDomain R]
    (F : Type v) [Field F] [Algebra R F] [IsFractionRing R F]
    {P : Type w} [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P]
    (M : ProperDirectSummand R P) :
    summandRank R F P M =
      (properDirectSummandOrderIsoProperSubspace R F P M).subspaceRank := by
  rw [summandRank_def, SolomonTitsBuilding.ProperSubspace.subspaceRank_def]
  change Module.finrank F (F ⊗[R] M.1) =
    Module.finrank F (properDirectSummandOrderIsoProperSubspace R F P M).toSubmodule
  rw [toSubmodule_properDirectSummandOrderIsoProperSubspace]
  exact (tensorSummandEquivBaseChange F M.isDirectSummand).finrank_eq

/-- Every proper nonzero direct summand satisfies `1 ≤ summandRank`
(`\label{prop:qfg-summand-rank-properties}`). -/
theorem one_le_summandRank
    {R : Type u} [CommRing R] [IsDedekindDomain R]
    (F : Type v) [Field F] [Algebra R F] [IsFractionRing R F]
    {P : Type w} [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P]
    (M : ProperDirectSummand R P) :
    1 ≤ summandRank R F P M := by
  have _ : FiniteDimensional F (F ⊗[R] P) := finiteDimensional_tensorProduct_of_finite R F P
  rw [summandRank_eq_subspaceRank F]
  exact (properDirectSummandOrderIsoProperSubspace R F P M).one_le_subspaceRank

/-- Every proper nonzero direct summand satisfies `summandRank M < finrank_F (F ⊗_R P)`
(`\label{prop:qfg-summand-rank-properties}`). -/
theorem summandRank_lt_finrank
    {R : Type u} [CommRing R] [IsDedekindDomain R]
    (F : Type v) [Field F] [Algebra R F] [IsFractionRing R F]
    {P : Type w} [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P]
    (M : ProperDirectSummand R P) :
    summandRank R F P M < Module.finrank F (F ⊗[R] P) := by
  have _ : FiniteDimensional F (F ⊗[R] P) := finiteDimensional_tensorProduct_of_finite R F P
  rw [summandRank_eq_subspaceRank F]
  exact (properDirectSummandOrderIsoProperSubspace R F P M).subspaceRank_lt_finrank

/-- Every proper nonzero direct summand satisfies `summandRank M ≤ finrank_F (F ⊗_R P) - 1`
(`\label{prop:qfg-summand-rank-properties}`). -/
theorem summandRank_le_finrank_sub_one
    {R : Type u} [CommRing R] [IsDedekindDomain R]
    (F : Type v) [Field F] [Algebra R F] [IsFractionRing R F]
    {P : Type w} [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P]
    (M : ProperDirectSummand R P) :
    summandRank R F P M ≤ Module.finrank F (F ⊗[R] P) - 1 := by
  have hlt := summandRank_lt_finrank F M
  omega

/-- `summandRank` is strictly monotone on `ProperDirectSummand R P`
(`\label{prop:qfg-summand-rank-properties}`). -/
theorem summandRank_strictMono
    {R : Type u} [CommRing R] [IsDedekindDomain R]
    (F : Type v) [Field F] [Algebra R F] [IsFractionRing R F]
    {P : Type w} [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P] :
    StrictMono (summandRank R F P) := by
  have _ : FiniteDimensional F (F ⊗[R] P) := finiteDimensional_tensorProduct_of_finite R F P
  intro M₁ M₂ hlt
  rw [summandRank_eq_subspaceRank F, summandRank_eq_subspaceRank F]
  exact SolomonTitsBuilding.ProperSubspace.subspaceRank_strictMono
    ((properDirectSummandOrderIsoProperSubspace R F P).strictMono hlt)

/-- The zeroth stage `RankBoundedSummand R F P 0` of Quillen's rank filtration is empty
(`\label{prop:qfg-summand-rank-properties}`). -/
theorem isEmpty_rankBoundedSummand_zero
    {R : Type u} [CommRing R] [IsDedekindDomain R]
    (F : Type v) [Field F] [Algebra R F] [IsFractionRing R F]
    {P : Type w} [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P] :
    IsEmpty (RankBoundedSummand R F P 0) := by
  refine ⟨fun M ↦ ?_⟩
  have h1 := one_le_summandRank F M.1
  have h0 := M.2
  omega

/-- Exhaustion of Quillen's rank filtration: for `finrank_F (F ⊗_R P) - 1 ≤ k`, the forgetful map
`RankBoundedSummand R F P k → ProperDirectSummand R P` is an order isomorphism
(`\label{prop:qfg-summand-rank-properties}`). -/
def rankBoundedSummandTopOrderIso
    {R : Type u} [CommRing R] [IsDedekindDomain R]
    {F : Type v} [Field F] [Algebra R F] [IsFractionRing R F]
    {P : Type w} [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P]
    {k : ℕ} (hk : Module.finrank F (F ⊗[R] P) - 1 ≤ k) :
    RankBoundedSummand R F P k ≃o ProperDirectSummand R P where
  toFun M := M.1
  invFun M := ⟨M, (summandRank_le_finrank_sub_one F M).trans hk⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- `R`-linear equivalences preserve `summandRank` (`\label{prop:qfg-summand-rank-properties}`). -/
@[simp]
theorem summandRank_mapLinearEquiv {R : Type u} [CommRing R] (F : Type v) [Field F] [Algebra R F]
    {P P' : Type w} [AddCommGroup P] [Module R P] [AddCommGroup P'] [Module R P']
    (g : P ≃ₗ[R] P') (M : ProperDirectSummand R P) :
    summandRank R F P' (ProperDirectSummand.mapLinearEquiv g M) = summandRank R F P M :=
  (baseChangeLinearEquiv F (g.submoduleMap M.1)).symm.finrank_eq

/-- Order isomorphism on `RankBoundedSummand` induced by `g : P ≃ₗ[R] P'`
(`\label{prop:qfg-summand-rank-properties}`). -/
def RankBoundedSummand.mapLinearEquiv {R : Type u} [CommRing R] (F : Type v) [Field F]
    [Algebra R F] {P P' : Type w} [AddCommGroup P] [Module R P] [AddCommGroup P'] [Module R P']
    (g : P ≃ₗ[R] P') (k : ℕ) :
    RankBoundedSummand R F P k ≃o RankBoundedSummand R F P' k where
  toFun M :=
    ⟨ProperDirectSummand.mapLinearEquiv g M.1,
      (summandRank_mapLinearEquiv F g M.1).le.trans M.2⟩
  invFun M' :=
    ⟨ProperDirectSummand.mapLinearEquiv g.symm M'.1,
      (summandRank_mapLinearEquiv F g.symm M'.1).le.trans M'.2⟩
  left_inv M :=
    RankBoundedSummand.ext ((ProperDirectSummand.mapLinearEquiv g).symm_apply_apply M.1)
  right_inv M' :=
    RankBoundedSummand.ext ((ProperDirectSummand.mapLinearEquiv g).apply_symm_apply M'.1)
  map_rel_iff' := fun {_ _} ↦ (ProperDirectSummand.mapLinearEquiv g).le_iff_le

/-! ### 4. Concrete integral witnesses and non-summand sharpness counterexample -/

/-- First coordinate direct summand `ℤ × {0} ≤ ℤ × ℤ`
(`\label{prop:qfg-summand-witnesses-sharpness}`). -/
def intFstSummand : ProperDirectSummand ℤ (ℤ × ℤ) :=
  ⟨LinearMap.range (LinearMap.inl ℤ ℤ ℤ),
    ⟨⟨LinearMap.range (LinearMap.inr ℤ ℤ ℤ), LinearMap.isCompl_range_inl_inr⟩,
      fun hbot ↦ by
        have hmem : ((1 : ℤ), (0 : ℤ)) ∈ (⊥ : Submodule ℤ (ℤ × ℤ)) := hbot ▸ ⟨1, rfl⟩
        have h1 : (1 : ℤ) = 0 := congrArg Prod.fst ((Submodule.mem_bot ℤ).mp hmem)
        omega,
      fun htop ↦ by
        have hmem : ((0 : ℤ), (1 : ℤ)) ∈ LinearMap.range (LinearMap.inl ℤ ℤ ℤ) :=
          htop.symm ▸ trivial
        rcases hmem with ⟨a, ha⟩
        have h1 : (0 : ℤ) = 1 := congrArg Prod.snd ha
        omega⟩⟩

/-- Second coordinate direct summand `{0} × ℤ ≤ ℤ × ℤ`
(`\label{prop:qfg-summand-witnesses-sharpness}`). -/
def intSndSummand : ProperDirectSummand ℤ (ℤ × ℤ) :=
  ⟨LinearMap.range (LinearMap.inr ℤ ℤ ℤ),
    ⟨⟨LinearMap.range (LinearMap.inl ℤ ℤ ℤ), LinearMap.isCompl_range_inl_inr.symm⟩,
      fun hbot ↦ by
        have hmem : ((0 : ℤ), (1 : ℤ)) ∈ (⊥ : Submodule ℤ (ℤ × ℤ)) := hbot ▸ ⟨1, rfl⟩
        have h1 : (1 : ℤ) = 0 := congrArg Prod.snd ((Submodule.mem_bot ℤ).mp hmem)
        omega,
      fun htop ↦ by
        have hmem : ((1 : ℤ), (0 : ℤ)) ∈ LinearMap.range (LinearMap.inr ℤ ℤ ℤ) :=
          htop.symm ▸ trivial
        rcases hmem with ⟨b, hb⟩
        have h1 : (0 : ℤ) = 1 := congrArg Prod.fst hb
        omega⟩⟩

/-- Diagonal direct summand `{(n, n) : n ∈ ℤ} ≤ ℤ × ℤ` complementary to `{0} × ℤ`
(`\label{prop:qfg-summand-witnesses-sharpness}`). -/
def intDiagSummand : ProperDirectSummand ℤ (ℤ × ℤ) :=
  ⟨LinearMap.range (LinearMap.prod (LinearMap.id : ℤ →ₗ[ℤ] ℤ) LinearMap.id),
    ⟨⟨LinearMap.range (LinearMap.inr ℤ ℤ ℤ),
      ⟨Submodule.disjoint_def.mpr fun x hxD hxR ↦ by
          rcases hxD with ⟨n, rfl⟩
          rcases hxR with ⟨b, hb⟩
          have hn0 : 0 = n := congrArg Prod.fst hb
          subst hn0
          rfl,
        codisjoint_iff_le_sup.mpr fun p _ ↦ by
          have hp : p = (p.1, p.1) + (0, p.2 - p.1) :=
            Prod.ext (add_zero p.1).symm (add_sub_cancel p.1 p.2).symm
          rw [hp]
          exact Submodule.add_mem_sup ⟨p.1, rfl⟩ ⟨p.2 - p.1, rfl⟩⟩⟩,
      fun hbot ↦ by
        have hmem : ((1 : ℤ), (1 : ℤ)) ∈ (⊥ : Submodule ℤ (ℤ × ℤ)) := hbot ▸ ⟨1, rfl⟩
        have h1 : (1 : ℤ) = 0 := congrArg Prod.fst ((Submodule.mem_bot ℤ).mp hmem)
        omega,
      fun htop ↦ by
        have hmem : ((1 : ℤ), (0 : ℤ)) ∈
            LinearMap.range (LinearMap.prod (LinearMap.id : ℤ →ₗ[ℤ] ℤ) LinearMap.id) :=
          htop.symm ▸ trivial
        rcases hmem with ⟨n, hn⟩
        have h1 : n = 1 := congrArg Prod.fst hn
        have h2 : n = 0 := congrArg Prod.snd hn
        omega⟩⟩

/-- `intFstSummand` and `intSndSummand` are distinct proper direct summands of `ℤ × ℤ`
(`\label{prop:qfg-summand-witnesses-sharpness}`). -/
theorem intFstSummand_ne_snd : intFstSummand ≠ intSndSummand := by
  intro h
  have hmem : ((1 : ℤ), (0 : ℤ)) ∈ intFstSummand.toSubmodule := ⟨1, rfl⟩
  rw [h] at hmem
  rcases hmem with ⟨b, hb⟩
  have h0 : (0 : ℤ) = 1 := congrArg Prod.fst hb
  omega

/-- `intDiagSummand` is distinct from `intFstSummand`
(`\label{prop:qfg-summand-witnesses-sharpness}`). -/
theorem intDiagSummand_ne_fst : intDiagSummand ≠ intFstSummand := by
  intro h
  have hmem : ((1 : ℤ), (1 : ℤ)) ∈ intDiagSummand.toSubmodule := ⟨1, rfl⟩
  rw [h] at hmem
  rcases hmem with ⟨a, ha⟩
  have h0 : (0 : ℤ) = 1 := congrArg Prod.snd ha
  omega

/-- `summandRank ℤ ℚ (ℤ × ℤ) intFstSummand = 1` (`\label{prop:qfg-summand-witnesses-sharpness}`). -/
theorem summandRank_intFstSummand : summandRank ℤ ℚ (ℤ × ℤ) intFstSummand = 1 := by
  let e : ℤ ≃ₗ[ℤ] intFstSummand.1 :=
    LinearEquiv.ofInjective (LinearMap.inl ℤ ℤ ℤ) (fun _ _ hab ↦ congrArg Prod.fst hab)
  rw [summandRank_def, ← (baseChangeLinearEquiv ℚ e).finrank_eq,
    (TensorProduct.AlgebraTensorModule.rid ℤ ℚ ℚ).finrank_eq]
  exact Module.finrank_self ℚ

/-- `summandRank ℤ ℚ (ℤ × ℤ) intSndSummand = 1` (`\label{prop:qfg-summand-witnesses-sharpness}`). -/
theorem summandRank_intSndSummand : summandRank ℤ ℚ (ℤ × ℤ) intSndSummand = 1 := by
  let e : ℤ ≃ₗ[ℤ] intSndSummand.1 :=
    LinearEquiv.ofInjective (LinearMap.inr ℤ ℤ ℤ) (fun _ _ hab ↦ congrArg Prod.snd hab)
  rw [summandRank_def, ← (baseChangeLinearEquiv ℚ e).finrank_eq,
    (TensorProduct.AlgebraTensorModule.rid ℤ ℚ ℚ).finrank_eq]
  exact Module.finrank_self ℚ

/-- First concrete witness in `RankBoundedSummand ℤ ℚ (ℤ × ℤ) 1`
(`\label{prop:qfg-summand-witnesses-sharpness}`). -/
def intFstRankOneSummand : RankBoundedSummand ℤ ℚ (ℤ × ℤ) 1 :=
  ⟨intFstSummand, summandRank_intFstSummand.le⟩

/-- Second concrete witness in `RankBoundedSummand ℤ ℚ (ℤ × ℤ) 1`
(`\label{prop:qfg-summand-witnesses-sharpness}`). -/
def intSndRankOneSummand : RankBoundedSummand ℤ ℚ (ℤ × ℤ) 1 :=
  ⟨intSndSummand, summandRank_intSndSummand.le⟩

/-- `intFstRankOneSummand` and `intSndRankOneSummand` are distinct vertices of
`rankFiltrationComplex ℤ ℚ (ℤ × ℤ) 1` (`\label{prop:qfg-summand-witnesses-sharpness}`). -/
theorem intFstRankOneSummand_ne_snd : intFstRankOneSummand ≠ intSndRankOneSummand :=
  fun h ↦ intFstSummand_ne_snd (congrArg Subtype.val h)

/-- Concrete singleton simplices in `summandOrderComplex ℤ (ℤ × ℤ)` and
`rankFiltrationComplex ℤ ℚ (ℤ × ℤ) 1` (`\label{prop:qfg-summand-witnesses-sharpness}`). -/
theorem singleton_intFst_mem_complexes :
    ({intFstSummand} : Finset (ProperDirectSummand ℤ (ℤ × ℤ))) ∈
        summandOrderComplex ℤ (ℤ × ℤ) ∧
      ({intFstRankOneSummand} : Finset (RankBoundedSummand ℤ ℚ (ℤ × ℤ) 1)) ∈
        rankFiltrationComplex ℤ ℚ (ℤ × ℤ) 1 :=
  ⟨(summandOrderComplex ℤ (ℤ × ℤ)).singleton_mem intFstSummand,
    (rankFiltrationComplex ℤ ℚ (ℤ × ℤ) 1).singleton_mem intFstRankOneSummand⟩

/-- `Submodule.span ℤ {(2, 0)} ≤ ℤ × ℤ` is nonzero, proper, and has `ℚ`-rank `1`
(`\label{prop:qfg-summand-witnesses-sharpness}`). -/
theorem span_two_zero_proper_and_rank_one :
    Submodule.span ℤ {((2 : ℤ), (0 : ℤ))} ≠ ⊥ ∧
      Submodule.span ℤ {((2 : ℤ), (0 : ℤ))} ≠ ⊤ ∧
      Module.finrank ℚ (ℚ ⊗[ℤ] Submodule.span ℤ {((2 : ℤ), (0 : ℤ))}) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro hbot
    have hmem : ((2 : ℤ), (0 : ℤ)) ∈ (⊥ : Submodule ℤ (ℤ × ℤ)) :=
      hbot ▸ Submodule.mem_span_singleton_self ((2 : ℤ), (0 : ℤ))
    have h2 : (2 : ℤ) = 0 := congrArg Prod.fst ((Submodule.mem_bot ℤ).mp hmem)
    omega
  · intro htop
    have hmem : ((1 : ℤ), (0 : ℤ)) ∈ Submodule.span ℤ {((2 : ℤ), (0 : ℤ))} :=
      htop.symm ▸ trivial
    rw [Submodule.mem_span_singleton] at hmem
    rcases hmem with ⟨k, hk⟩
    have h1 : k * 2 = 1 := congrArg Prod.fst hk
    omega
  · let f : ℤ →ₗ[ℤ] ℤ × ℤ :=
      { toFun := fun n ↦ (2 * n, 0)
        map_add' := fun a b ↦ Prod.ext (mul_add 2 a b) (add_zero 0).symm
        map_smul' := fun r a ↦ by
          dsimp only [RingHom.id_apply, Prod.smul_mk, smul_eq_mul]
          exact Prod.ext (by ring) (mul_zero r).symm }
    have hf_inj : Function.Injective f := fun a b hab ↦ by
      have h2 : 2 * a = 2 * b := congrArg Prod.fst hab
      omega
    have hf_range : LinearMap.range f = Submodule.span ℤ {((2 : ℤ), (0 : ℤ))} := by
      ext x
      rw [LinearMap.mem_range, Submodule.mem_span_singleton]
      constructor
      · rintro ⟨n, rfl⟩
        refine ⟨n, ?_⟩
        apply Prod.ext
        · change n * 2 = 2 * n
          ring
        · simp [f]
      · rintro ⟨n, rfl⟩
        refine ⟨n, ?_⟩
        apply Prod.ext
        · change 2 * n = n * 2
          ring
        · simp [f]
    let e := (LinearEquiv.ofInjective f hf_inj).trans (LinearEquiv.ofEq _ _ hf_range)
    rw [← (baseChangeLinearEquiv ℚ e).finrank_eq,
      (TensorProduct.AlgebraTensorModule.rid ℤ ℚ ℚ).finrank_eq]
    exact Module.finrank_self ℚ

/-- **Sharpness Counterexample**: `Submodule.span ℤ {(2, 0)} ≤ ℤ × ℤ` is NOT a direct summand
because `(ℤ × ℤ) ⧸ span {(2, 0)}` contains the nonzero `2`-torsion class `(1, 0)`
(`\label{prop:qfg-summand-witnesses-sharpness}`). -/
theorem not_isDirectSummandSubmodule_span_two_zero :
    ¬ IsDirectSummandSubmodule (Submodule.span ℤ {((2 : ℤ), (0 : ℤ))}) := by
  rw [isDirectSummandSubmodule_iff_isTorsionFree_quotient]
  intro _
  let N : Submodule ℤ (ℤ × ℤ) := Submodule.span ℤ {((2 : ℤ), (0 : ℤ))}
  let q : (ℤ × ℤ) ⧸ N := Submodule.Quotient.mk ((1 : ℤ), (0 : ℤ))
  have h2q : (2 : ℤ) • q = 0 := by
    change Submodule.Quotient.mk ((2 : ℤ) • ((1 : ℤ), (0 : ℤ))) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    have heq : (2 : ℤ) • ((1 : ℤ), (0 : ℤ)) = ((2 : ℤ), (0 : ℤ)) :=
      Prod.ext (by decide) (by decide)
    rw [heq]
    exact Submodule.mem_span_singleton_self ((2 : ℤ), (0 : ℤ))
  have hq0 : q = 0 := (smul_eq_zero.mp h2q).resolve_left (by decide)
  have hmem : ((1 : ℤ), (0 : ℤ)) ∈ N := (Submodule.Quotient.mk_eq_zero N).mp hq0
  rw [Submodule.mem_span_singleton] at hmem
  rcases hmem with ⟨k, hk⟩
  have h1 : k * 2 = 1 := congrArg Prod.fst hk
  omega

end NumberTheory.KTheory.QuillenFiniteGeneration
