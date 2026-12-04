module

public import PaperLib.NumberTheory.CyclotomicSouleNormDescent.CircularUnitDistribution
public import PaperLib.NumberTheory.CyclotomicSouleNormDescent.KummerLogDerivative
public import PaperLib.NumberTheory.CyclotomicSouleNormDescent.SouleNormClasses
public import PaperLib.NumberTheory.CyclotomicSouleNormDescent.TateTwistCohomology
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots

import Mathlib.FieldTheory.Normal.Closure
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.PowerBasis
import Mathlib.RingTheory.RootsOfUnity.Minpoly
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Rational

/-!
# Cyclotomic Galois Descent, Parity, Teichmüller Projectors, and Strict Nonvanishing

This module establishes the Galois-equivariant descent theory for Soulé's inverse-limit cohomology
classes over cyclotomic $\mathbb{Z}_p$-towers:

* **Cohomology conjugation and Galois equivariance**: inner automorphisms act trivially on
  $H^1(G, M)$ (`conjH1_eq_id`), corestriction is conjugation-invariant
  (`explicitCor1_conjH1Subgroup`), restriction-of-corestriction satisfies the Mackey formula for
  open normal subgroups (`explicitRes1_explicitCor1`), and Soulé classes transform by
  $\chi_{\mathrm{cyc}}^{1 - i}$ (`souleClassLevel_galoisAct`, `souleElement_galoisAct`).
* **Complex conjugation parity**: existence of complex conjugation over $\mathbb{Q}$
  (`exists_complexConj_rat`), even-weight vanishing for conjugation-invariant unit systems
  (`souleElement_eq_zero_of_even_of_complexConj_fixed`), and odd-weight invariance.
* **Teichmüller eigenspace projectors**: idempotent, mutually orthogonal linear projectors
  `teichmullerProj` summing to the identity for any faithful character of a finite group over an
  integral domain in which the group order is invertible.
* **Norm-compatible cyclotomic unit systems and unconditional nonvanishing over $\mathbb{Q}$**:
  construction of `cyclotomicOneSubUnitSystem` and `realCyclotomicUnitSystem`, exact level-$1$
  restriction-of-corestriction formulas, vanishing of
  $H^0(G_{\mathbb{Q}}, (\mathbb{Z}/p\mathbb{Z})(i))$ for odd $p$ and odd $i$, and unconditional
  strict nonvanishing / infinite $\mathbb{Z}_p$-order both when $(p - 1) \mid (i - 1)$ and when
  $B_k / k \not\equiv 0 \pmod{p}$ for even $2 \le k \le p - 3$ with $k \equiv 1 - i \pmod{p - 1}$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open TauCeti TauCeti.ContCohomology

namespace NumberField.CyclotomicSoule

/-! ## Section 1: Conjugation on Continuous $H^1$, Galois Equivariance, and Parity -/

section SmulHom

variable {G M : Type*} [Group G] [AddCommGroup M] [DistribMulAction G M]

/-- Additive automorphism `m ↦ τ • m` of a `G`-module `M`. -/
def smulAddMonoidHom (τ : G) : M →+ M where
  toFun m := τ • m
  map_zero' := smul_zero τ
  map_add' := smul_add τ

@[simp] theorem smulAddMonoidHom_apply (τ : G) (m : M) : smulAddMonoidHom τ m = τ • m := by rfl

end SmulHom

section CohomologyConjugation

variable {G M : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M]

/-- Continuous conjugation endomorphism `g ↦ τ⁻¹ * g * τ` of a topological group `G`. -/
def conjContinuousMonoidHom (τ : G) : G →ₜ* G where
  toFun g := τ⁻¹ * g * τ
  map_one' := by simp
  map_mul' a b := by group
  continuous_toFun := (continuous_const.mul continuous_id).mul continuous_const

@[simp] theorem conjContinuousMonoidHom_apply (τ g : G) :
    conjContinuousMonoidHom τ g = τ⁻¹ * g * τ := by rfl

omit [IsTopologicalGroup G] [IsTopologicalAddGroup M] in
/-- Continuity of the scalar-multiplication map `m ↦ τ • m`. -/
theorem continuous_smulAddMonoidHom (τ : G) : Continuous (smulAddMonoidHom (M := M) τ) :=
  continuous_const_smul τ

omit [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousSMul G M] in
private theorem smulAddMonoidHom_conj_equiv (τ g : G) (m : M) :
    smulAddMonoidHom τ (conjContinuousMonoidHom τ g • m) = g • smulAddMonoidHom τ m := by
  simp only [smulAddMonoidHom_apply, conjContinuousMonoidHom_apply, ← mul_smul]; congr 1; group

/-- Conjugation action of `τ : G` on `H1 G M` induced by `g ↦ τ⁻¹ * g * τ` and `m ↦ τ • m`. -/
noncomputable def conjH1 (τ : G) : H1 G M →+ H1 G M :=
  explicitMap1 G M G M (conjContinuousMonoidHom τ) (smulAddMonoidHom (M := M) τ)
    (continuous_smulAddMonoidHom τ) (smulAddMonoidHom_conj_equiv τ)

/-- Inner conjugation acts trivially on `H1 G M`. -/
theorem conjH1_eq_id (τ : G) (x : H1 G M) : conjH1 τ x = x := by
  induction x using QuotientAddGroup.induction_on with | H c =>
  unfold conjH1; rw [explicitMap1_mk, ← sub_eq_zero, ← QuotientAddGroup.mk_sub, H1pi_eq_zero_iff]
  have hdiff : ((cocyclesMap1 G M G M (conjContinuousMonoidHom τ)
      (smulAddMonoidHom (M := M) τ) (continuous_smulAddMonoidHom τ)
      (smulAddMonoidHom_conj_equiv τ) c - c : Z1 G M) : G → M) = d0 G M ((c : G → M) τ) := by
    funext g
    have hcoc := (mem_Z1_iff.mp c.2).2
    have hc1 := hcoc g τ; have hc2 := hcoc τ (τ⁻¹ * g * τ)
    rw [show τ * (τ⁻¹ * g * τ) = g * τ by group] at hc2
    rw [AddSubgroup.coe_sub, Pi.sub_apply, cocyclesMap1_apply, smulAddMonoidHom_apply,
      conjContinuousMonoidHom_apply, d0_apply]
    have hEq : g • (c : G → M) τ + (c : G → M) g =
        τ • (c : G → M) (τ⁻¹ * g * τ) + (c : G → M) τ := hc1.symm.trans hc2
    exact eq_sub_of_add_eq (by
      calc τ • (c : G → M) (τ⁻¹ * g * τ) - (c : G → M) g + (c : G → M) τ
          = (τ • (c : G → M) (τ⁻¹ * g * τ) + (c : G → M) τ) - (c : G → M) g := by abel
        _ = (g • (c : G → M) τ + (c : G → M) g) - (c : G → M) g := by rw [hEq]
        _ = g • (c : G → M) τ := by abel)
  rw [hdiff]; exact d0_mem_B1 ((c : G → M) τ)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem conj_mem_inv (U : Subgroup G) [hU : U.Normal] (τ : G) (u : U) :
    τ⁻¹ * u.1 * τ ∈ U := by simpa [inv_inv] using hU.conj_mem u.1 u.2 τ⁻¹

/-- Continuous conjugation automorphism `u ↦ τ⁻¹ * u * τ` of a normal subgroup `U ◁ G`. -/
def conjSubgroupContinuousMonoidHom (U : Subgroup G) [U.Normal] (τ : G) : U →ₜ* U where
  toFun u := ⟨τ⁻¹ * u.1 * τ, conj_mem_inv U τ u⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp only [Subgroup.coe_mul]; group)
  continuous_toFun :=
    ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _

@[simp] theorem coe_conjSubgroupContinuousMonoidHom (U : Subgroup G) [U.Normal] (τ : G) (u : U) :
    (conjSubgroupContinuousMonoidHom U τ u : G) = τ⁻¹ * (u : G) * τ := by rfl

omit [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousSMul G M] in
/-- Equivariance of `smulAddMonoidHom τ` along conjugation on a normal subgroup `U ◁ G`. -/
theorem smulAddMonoidHom_conjSubgroup_equiv (U : Subgroup G) [U.Normal]
    (τ : G) (u : U) (m : M) :
    smulAddMonoidHom τ (conjSubgroupContinuousMonoidHom U τ u • m) =
      u • smulAddMonoidHom τ m := by
  change τ • ((τ⁻¹ * (u : G) * τ) • m) = (u : G) • (τ • m)
  rw [← mul_smul, ← mul_smul]; congr 1; group

/-- Conjugation action of `τ : G` on `H1 U M` for a normal subgroup `U ◁ G`. -/
noncomputable def conjH1Subgroup (U : Subgroup G) [U.Normal] (τ : G) : H1 U M →+ H1 U M :=
  explicitMap1 U M U M (conjSubgroupContinuousMonoidHom U τ) (smulAddMonoidHom (M := M) τ)
    (continuous_smulAddMonoidHom τ) (smulAddMonoidHom_conjSubgroup_equiv U τ)

/-- Unfolding lemma for `conjH1Subgroup`. -/
theorem conjH1Subgroup_def (U : Subgroup G) [U.Normal] (τ : G) :
    conjH1Subgroup (M := M) U τ =
      explicitMap1 U M U M (conjSubgroupContinuousMonoidHom U τ) (smulAddMonoidHom (M := M) τ)
        (continuous_smulAddMonoidHom τ) (smulAddMonoidHom_conjSubgroup_equiv U τ) := by rfl

private theorem conjH1Subgroup_explicitCup10 {N P : Type*}
    [AddCommGroup N] [TopologicalSpace N]
    [DistribMulAction G N]
    [AddCommGroup P] [TopologicalSpace P] [IsTopologicalAddGroup P]
    [DistribMulAction G P] [ContinuousSMul G P]
    (U : Subgroup G) [U.Normal] (τ : G) (μ : M →+ N →+ P)
    (hμ : Continuous (fun q : M × N => μ q.1 q.2))
    (hequiv : ∀ (g : G) (m : M) (n : N), μ (g • m) (g • n) = g • μ m n)
    (a : H1 U M) (b : H0 U N) :
    conjH1Subgroup U τ (explicitCup10 U M N P μ hμ (fun g => hequiv g) a b) =
      explicitCup10 U M N P μ hμ (fun g => hequiv g) (conjH1Subgroup U τ a)
        (explicitMap0 U N (conjSubgroupContinuousMonoidHom U τ : U →* U) (smulAddMonoidHom τ)
          (smulAddMonoidHom_conjSubgroup_equiv U τ) b) :=
  explicitMap1_explicitCup10 (G := U) (M := M) (N := N) (P := P) (H := U) (M' := M) (N' := N)
    (P' := P) (φ := conjSubgroupContinuousMonoidHom U τ) (fM := smulAddMonoidHom τ)
    (hcM := continuous_smulAddMonoidHom τ) (hfM := smulAddMonoidHom_conjSubgroup_equiv U τ)
    (fN := smulAddMonoidHom τ) (hfN := smulAddMonoidHom_conjSubgroup_equiv U τ)
    (fP := smulAddMonoidHom τ) (hcP := continuous_smulAddMonoidHom τ)
    (hfP := smulAddMonoidHom_conjSubgroup_equiv U τ) (μ := μ) (hμ := hμ)
    (hequiv := fun g => hequiv g) (μ' := μ) (hμ' := hμ) (hequiv' := fun g => hequiv g)
    (hpair := fun x y => (hequiv τ x y).symm) a b

/-- Corestriction from an open normal subgroup `U ◁ G` is invariant under conjugation by `τ : G`. -/
theorem explicitCor1_conjH1Subgroup (U : Subgroup G) [hUn : U.Normal] [U.FiniteIndex]
    (hU : IsOpen (U : Set G)) (τ : G) (x : H1 U M) :
    explicitCor1 G M U hU (conjH1Subgroup U τ x) = explicitCor1 G M U hU x := by
  let e : G ≃ₜ* G :=
    { toFun := fun g => τ * g * τ⁻¹, invFun := fun g => τ⁻¹ * g * τ
      left_inv := fun g => by group, right_inv := fun g => by group, map_mul' := fun a b => by group
      continuous_toFun := (continuous_const.mul continuous_id).mul continuous_const
      continuous_invFun := (continuous_const.mul continuous_id).mul continuous_const }
  have hmem : ∀ g : G, g ∈ U ↔ e g ∈ U := fun g =>
    ⟨fun hg => hUn.conj_mem g hg τ,
      fun hg => by simpa [e, mul_assoc] using hUn.conj_mem' (e g) hg τ⟩
  let qEquiv : G ⧸ U ≃ G ⧸ U :=
    { toFun := Quotient.lift (fun g => (QuotientGroup.mk (e g) : G ⧸ U)) fun a b hab =>
        QuotientGroup.eq.mpr (by
          simpa [map_mul, map_inv] using (hmem (a⁻¹ * b)).mp (QuotientGroup.leftRel_apply.mp hab))
      invFun := Quotient.lift (fun g => (QuotientGroup.mk (e.symm g) : G ⧸ U)) fun a b hab =>
        QuotientGroup.eq.mpr (by
          have : e (e.symm (a⁻¹ * b)) ∈ U := by simpa using QuotientGroup.leftRel_apply.mp hab
          simpa [map_mul, map_inv] using (hmem _).mpr this)
      left_inv := fun q => Quotient.inductionOn' q fun g => by
        change (QuotientGroup.mk (e.symm (e g)) : G ⧸ U) = QuotientGroup.mk g; simp
      right_inv := fun q => Quotient.inductionOn' q fun g => by
        change (QuotientGroup.mk (e (e.symm g)) : G ⧸ U) = QuotientGroup.mk g; simp }
  let t₂ : G ⧸ U → G := fun q => e (Quotient.out (qEquiv.symm q))
  have ht₂ : ∀ q, (QuotientGroup.mk (t₂ q) : G ⧸ U) = q := fun q => by
    have h := congrArg qEquiv (Quotient.out_eq (qEquiv.symm q))
    rwa [show qEquiv (QuotientGroup.mk _) = QuotientGroup.mk (e _) from rfl,
      Equiv.apply_symm_apply] at h
  have hconj : conjH1 τ (explicitCor1 G M U hU x) =
      explicitCor1 G M U hU (conjH1Subgroup U τ x) := by
    conv_rhs => rw [explicitCor1_eq_transversal G M U t₂ ht₂ hU]
    induction x using QuotientAddGroup.induction_on with | H c =>
    unfold conjH1 conjH1Subgroup
    rw [explicitCor1_mk, explicitMap1_mk, explicitMap1_mk, explicitCor1Transversal_mk]
    apply congrArg (fun z : Z1 G M => (z : H1 G M)); apply Subtype.ext; ext γ
    rw [cocyclesMap1_apply, coe_cocyclesCor1, coe_cocyclesCor1, cochainsCor1_apply,
      cochainsCor1_apply, map_sum]
    refine Finset.sum_equiv qEquiv (fun _ => by simp) fun u₁ _ => ?_
    rw [smulAddMonoidHom_apply, cocyclesMap1_apply, smulAddMonoidHom_apply]
    have ht_eq : ∀ u, t₂ (qEquiv u) = e (Quotient.out u) := fun u => by simp [t₂]
    have hword : lWord U t₂ (qEquiv u₁) γ = e (lWord U Quotient.out u₁ (e.symm γ)) := by
      simpa using lWord_map U Quotient.out U t₂ e.toMonoidHom qEquiv (fun _ => rfl) ht_eq u₁
        (e.symm γ)
    have hsmul : τ • (Quotient.out u₁ • (c : U → M) ⟨lWord U Quotient.out u₁ (e.symm γ),
        lWord_mem U Quotient.out Quotient.out_eq u₁ (e.symm γ)⟩) =
        t₂ (qEquiv u₁) • (τ • (c : U → M) ⟨lWord U Quotient.out u₁ (e.symm γ),
          lWord_mem U Quotient.out Quotient.out_eq u₁ (e.symm γ)⟩) := by
      rw [ht_eq u₁, ← mul_smul, ← mul_smul]
      congr 1; change τ * Quotient.out u₁ = τ * Quotient.out u₁ * τ⁻¹ * τ; group
    rw [show conjContinuousMonoidHom τ γ = e.symm γ from rfl, hsmul]
    congr 2; apply congrArg (c : U → M); apply Subtype.ext; rw [coe_conjSubgroupContinuousMonoidHom]
    change lWord U Quotient.out u₁ (e.symm γ) = τ⁻¹ * lWord U t₂ (qEquiv u₁) γ * τ
    rw [hword]; change lWord U Quotient.out u₁ (e.symm γ) =
      τ⁻¹ * (τ * lWord U Quotient.out u₁ (e.symm γ) * τ⁻¹) * τ; group
  rw [← hconj, conjH1_eq_id]

/-- **Mackey / restriction-of-corestriction formula** for an open normal subgroup `U ◁ G`:
for any left transversal `t : G ⧸ U → G`, restricting `Cor_U^G(x)` back to `U` yields the sum
over cosets `q ∈ G ⧸ U` of the conjugated classes `conjH1Subgroup U (t q) x`. -/
theorem explicitRes1_explicitCor1 (U : Subgroup G) [U.Normal] [U.FiniteIndex] [Fintype (G ⧸ U)]
    (hU : IsOpen (U : Set G)) (t : G ⧸ U → G)
    (ht : ∀ q : G ⧸ U, (QuotientGroup.mk (t q) : G ⧸ U) = q) (x : H1 U M) :
    explicitRes1 G M U (explicitCor1 G M U hU x) = ∑ q : G ⧸ U, conjH1Subgroup U (t q) x := by
  rw [explicitCor1_eq_transversal G M U t ht hU]
  induction x using QuotientAddGroup.induction_on with | H c =>
  rw [explicitCor1Transversal_mk, explicitRes1_mk]
  let f : G ⧸ U → Z1 U M := fun q => cocyclesMap1 U M U M (conjSubgroupContinuousMonoidHom U (t q))
    (smulAddMonoidHom (M := M) (t q)) (continuous_smulAddMonoidHom (t q))
    (smulAddMonoidHom_conjSubgroup_equiv U (t q)) c
  have hsum : ∑ q : G ⧸ U, conjH1Subgroup U (t q) (c : H1 U M) = ((∑ q : G ⧸ U, f q : Z1 U M) :
      H1 U M) := by
    rw [show ((∑ q : G ⧸ U, f q : Z1 U M) : H1 U M) = ∑ q : G ⧸ U, (f q : H1 U M) from
      map_sum (QuotientAddGroup.mk' _) _ _]
    exact Finset.sum_congr rfl fun q _ => explicitMap1_mk _ _ _ _ _ _ _ _ c
  rw [hsum]; apply congrArg (fun z : Z1 U M => (z : H1 U M)); apply Subtype.ext; funext γ
  rw [cocyclesMap1_apply, AddMonoidHom.id_apply, coe_cocyclesCor1, cochainsCor1_apply,
    show ((∑ q : G ⧸ U, f q : Z1 U M) : U → M) = ∑ q : G ⧸ U, (f q : U → M) from
      map_sum (AddSubgroup.subtype _) _ _, Finset.sum_apply]
  refine Finset.sum_congr (by ext; simp) fun q _ => ?_
  rw [cocyclesMap1_apply, smulAddMonoidHom_apply]; congr 1
  apply congrArg (c : U → M); apply Subtype.ext; rw [coe_conjSubgroupContinuousMonoidHom]
  exact lWord_of_mem_of_normal (U := U) (t := t) (N := U) le_rfl γ.2 q

end CohomologyConjugation

/-! ## Section 2: Galois Action on Cyclotomic Layers and Equivariance of Soulé Classes -/

section GaloisEquivariance

variable {K : Type*} [Field K] {p : ℕ}

private theorem mem_cyclotomicLayer_map [Fact p.Prime] (rs : CyclotomicRootTower K p) (n : ℕ)
    (τ : AbsoluteGaloisGroup K) {x : SeparableClosure K} (hx : x ∈ cyclotomicLayer rs n) :
    τ x ∈ cyclotomicLayer rs n :=
  ((IntermediateField.normal_iff_forall_map_le' (L := SeparableClosure K)).mp
    (normal_cyclotomicLayer rs n) τ) ⟨x, hx, rfl⟩

/-- The `K`-automorphism of `cyclotomicLayer rs n` induced by `τ : AbsoluteGaloisGroup K`. -/
noncomputable def cyclotomicLayerAut [Fact p.Prime] (rs : CyclotomicRootTower K p) (n : ℕ)
    (τ : AbsoluteGaloisGroup K) : cyclotomicLayer rs n ≃ₐ[K] cyclotomicLayer rs n where
  toFun x := ⟨τ x.1, mem_cyclotomicLayer_map rs n τ x.2⟩
  invFun x := ⟨τ.symm x.1, mem_cyclotomicLayer_map rs n τ.symm x.2⟩
  left_inv x := Subtype.ext (τ.symm_apply_apply x.1)
  right_inv x := Subtype.ext (τ.apply_symm_apply x.1)
  map_mul' _ _ := Subtype.ext (map_mul τ _ _)
  map_add' _ _ := Subtype.ext (map_add τ _ _)
  commutes' r := Subtype.ext (τ.commutes r)

@[simp] theorem coe_cyclotomicLayerAut [Fact p.Prime] (rs : CyclotomicRootTower K p) (n : ℕ)
    (τ : AbsoluteGaloisGroup K) (x : cyclotomicLayer rs n) :
    ((cyclotomicLayerAut rs n τ x : cyclotomicLayer rs n) : SeparableClosure K) =
      τ (x : SeparableClosure K) := by rfl

@[simp] theorem cyclotomicLayerAut_one [Fact p.Prime] (rs : CyclotomicRootTower K p) (n : ℕ) :
    cyclotomicLayerAut rs n 1 = AlgEquiv.refl := by ext x; rfl

theorem cyclotomicLayerAut_mul [Fact p.Prime] (rs : CyclotomicRootTower K p) (n : ℕ)
    (τ₁ τ₂ : AbsoluteGaloisGroup K) (x : cyclotomicLayer rs n) :
    cyclotomicLayerAut rs n (τ₁ * τ₂) x =
      cyclotomicLayerAut rs n τ₁ (cyclotomicLayerAut rs n τ₂ x) := by apply Subtype.ext; rfl

private theorem algebra_norm_map_of_semilinear {E₁ F₁ E₂ F₂ : Type*}
    [Field E₁] [Field F₁] [Algebra E₁ F₁] [FiniteDimensional E₁ F₁]
    [Field E₂] [Field F₂] [Algebra E₂ F₂]
    (σE : E₁ ≃+* E₂) (σF : F₁ ≃+* F₂)
    (hσ : ∀ e : E₁, σF (algebraMap E₁ F₁ e) = algebraMap E₂ F₂ (σE e)) (u : F₁) :
    Algebra.norm E₂ (σF u) = σE (Algebra.norm E₁ u) := by
  have hσ_smul : ∀ (e : E₁) (y : F₁), σF (e • y) = σE e • σF y := fun e y => by
    simp only [Algebra.smul_def, map_mul, hσ]
  have hσ_symm_smul : ∀ (e : E₂) (y : F₂), σF.symm (e • y) = σE.symm e • σF.symm y := fun e y =>
    σF.injective (by rw [σF.apply_symm_apply, hσ_smul, σE.apply_symm_apply, σF.apply_symm_apply])
  let b := Module.Free.chooseBasis E₁ F₁; let ι := Module.Free.ChooseBasisIndex E₁ F₁
  have _ : Fintype ι := Module.Free.ChooseBasisIndex.fintype E₁ F₁
  let eRepr : F₂ ≃ₗ[E₂] (ι →₀ E₂) :=
    { toFun := fun y => (b.repr (σF.symm y)).mapRange σE (map_zero σE)
      invFun := fun f => σF (b.repr.symm (f.mapRange σE.symm (map_zero σE.symm)))
      map_add' := fun x y => by
        ext i; simp only [map_add, Finsupp.mapRange_apply, Finsupp.add_apply]
      map_smul' := fun e y => by
        ext i; simp only [hσ_symm_smul, map_smul, Finsupp.mapRange_apply, Finsupp.coe_smul,
          Pi.smul_apply, smul_eq_mul, map_mul, σE.apply_symm_apply, RingHom.id_apply]
      left_inv := fun y => by
        dsimp only
        have hmap : ((b.repr (σF.symm y)).mapRange σE (map_zero σE)).mapRange σE.symm
            (map_zero σE.symm) = b.repr (σF.symm y) := by
          ext i; simp only [Finsupp.mapRange_apply, RingEquiv.symm_apply_apply]
        rw [hmap, LinearEquiv.symm_apply_apply, σF.apply_symm_apply]
      right_inv := fun f => by
        ext i; simp only [Finsupp.mapRange_apply, σF.symm_apply_apply, LinearEquiv.apply_symm_apply,
          RingEquiv.apply_symm_apply] }
  let b' : Module.Basis ι E₂ F₂ := ⟨eRepr⟩
  have hb'_apply : ∀ j : ι, b' j = σF (b j) := fun j => by
    change σF (b.repr.symm ((Finsupp.single j (1 : E₂)).mapRange σE.symm (map_zero σE.symm))) = _
    rw [Finsupp.mapRange_single, map_one, b.repr_symm_single_one j]
  have hmat : Algebra.leftMulMatrix b' (σF u) =
      σE.toRingHom.mapMatrix (Algebra.leftMulMatrix b u) := by
    ext i j; simp only [Algebra.leftMulMatrix_eq_repr_mul, RingHom.mapMatrix_apply,
      Matrix.map_apply, hb'_apply, ← map_mul σF]
    change ((b.repr (σF.symm (σF (u * b j)))).mapRange σE (map_zero σE)) i = σE (b.repr (u * b j) i)
    rw [σF.symm_apply_apply, Finsupp.mapRange_apply]
  rw [Algebra.norm_eq_matrix_det b', hmat, ← RingHom.map_det, ← Algebra.norm_eq_matrix_det b]; rfl

/-- `cyclotomicLayerAut` commutes with the norm map `cyclotomicLayerNormUnits` between consecutive
cyclotomic layers. -/
theorem cyclotomicLayerNormUnits_map_cyclotomicLayerAut [Fact p.Prime]
    (rs : CyclotomicRootTower K p) (n : ℕ) (τ : AbsoluteGaloisGroup K)
    (u : (cyclotomicLayer rs (n + 1))ˣ) :
    cyclotomicLayerNormUnits rs n
        (Units.map (cyclotomicLayerAut rs (n + 1) τ).toMonoidHom u) =
      Units.map (cyclotomicLayerAut rs n τ).toMonoidHom (cyclotomicLayerNormUnits rs n u) := by
  let E := cyclotomicLayer rs n; let F := cyclotomicLayer rs (n + 1)
  let _ : Algebra E F :=
    (IntermediateField.inclusion (cyclotomicLayer_le_succ rs n)).toRingHom.toAlgebra
  have _ : IsScalarTower K E F := IsScalarTower.of_algebraMap_eq fun _ => Subtype.ext rfl
  have _ : FiniteDimensional E F := FiniteDimensional.right K E F
  apply Units.ext
  rw [cyclotomicLayerNormUnits_eq_algebraNormUnits rs n (fun _ => rfl),
    cyclotomicLayerNormUnits_eq_algebraNormUnits rs n (fun _ => rfl)]
  simp only [Units.coe_map, Algebra.coe_normUnits]
  exact algebra_norm_map_of_semilinear (cyclotomicLayerAut rs n τ).toRingEquiv
    (cyclotomicLayerAut rs (n + 1) τ).toRingEquiv (fun _ => Subtype.ext rfl) (u : F)

/-- Action of `τ : AbsoluteGaloisGroup K` on a `NormCompatibleUnitTower rs`. -/
noncomputable def galoisActUnitSystem [Fact p.Prime] (rs : CyclotomicRootTower K p)
    (τ : AbsoluteGaloisGroup K) (ε : NormCompatibleUnitTower rs) :
    NormCompatibleUnitTower rs where
  unit n hn := Units.map (cyclotomicLayerAut rs n τ).toMonoidHom (ε.unit n hn)
  norm_compat n hn := by rw [cyclotomicLayerNormUnits_map_cyclotomicLayerAut, ε.norm_compat n hn]

@[simp] theorem galoisActUnitSystem_unit [Fact p.Prime] (rs : CyclotomicRootTower K p)
    (τ : AbsoluteGaloisGroup K) (ε : NormCompatibleUnitTower rs) (n : ℕ) (hn : 1 ≤ n) :
    (galoisActUnitSystem rs τ ε).unit n hn =
      Units.map (cyclotomicLayerAut rs n τ).toMonoidHom (ε.unit n hn) := by rfl

private theorem exists_pow_root_in_sepClosure [NeZero (p : K)]
    (rs : CyclotomicRootTower K p) (n : ℕ) (u : (cyclotomicLayer rs n)ˣ) :
    ∃ α : (SeparableClosure K)ˣ,
      (α : SeparableClosure K) ^ (p ^ n) = ((u : cyclotomicLayer rs n) : SeparableClosure K) := by
  have hm : IsUnit ((p ^ n : ℕ) : cyclotomicLayer rs n) := by
    simpa only [Nat.cast_pow, map_natCast] using
      ((isUnit_iff_ne_zero.mpr (NeZero.ne (p : K))).map
        (algebraMap K (cyclotomicLayer rs n))).pow n
  obtain ⟨α', hα'⟩ := exists_pow_eq_units_map hm u
  let Φ := separableClosureRingEquiv K (cyclotomicLayer rs n) (cyclotomicLayer rs n).val
  refine ⟨Units.map Φ.toMonoidHom α', ?_⟩
  have h2 := congrArg Units.val ((map_pow (Units.map Φ.toMonoidHom) α' (p ^ n)).symm)
  simp only [Units.val_pow_eq_pow_val] at h2; rw [h2, hα']
  exact separableClosureRingEquiv_algebraMap K (cyclotomicLayer rs n) (cyclotomicLayer rs n).val u

/-- Conjugation by `τ : AbsoluteGaloisGroup K` on `kummerTateClass` equals applying `τ` to the
unit in `cyclotomicLayer rs n`. -/
theorem conjH1Subgroup_kummerTateClass [Fact p.Prime] [NeZero (p : K)]
    (rs : CyclotomicRootTower K p) (n : ℕ) (τ : AbsoluteGaloisGroup K)
    (u : (cyclotomicLayer rs n)ˣ) :
    conjH1Subgroup (cyclotomicFixingSubgroup rs n) τ (kummerTateClass rs n u) =
      kummerTateClass rs n (Units.map (cyclotomicLayerAut rs n τ).toMonoidHom u) := by
  obtain ⟨α, hα⟩ := exists_pow_root_in_sepClosure rs n u
  obtain ⟨c₁, hc₁_eq, hc₁_val⟩ := kummerTateClass_eq_cocycle rs n u hα
  let β : (SeparableClosure K)ˣ := Units.map τ.toRingHom.toMonoidHom α
  have hβ : (β : SeparableClosure K) ^ (p ^ n) =
      (((Units.map (cyclotomicLayerAut rs n τ).toMonoidHom u :
        (cyclotomicLayer rs n)ˣ) : cyclotomicLayer rs n) : SeparableClosure K) := by
    change (τ (α : SeparableClosure K)) ^ (p ^ n) = τ ((u : cyclotomicLayer rs n) : _)
    rw [← map_pow, hα]
  obtain ⟨c₂, hc₂_eq, hc₂_val⟩ :=
    kummerTateClass_eq_cocycle rs n (Units.map (cyclotomicLayerAut rs n τ).toMonoidHom u) hβ
  rw [← hc₁_eq, ← hc₂_eq, conjH1Subgroup_def, explicitMap1_mk]
  congr 1; apply Subtype.ext; funext h
  rw [cocyclesMap1_apply, smulAddMonoidHom_apply]
  apply (kummerCoeffEquivTateTwistOne rs n).symm.injective
  refine Additive.toMul.injective (Subtype.ext ?_)
  let h' := conjSubgroupContinuousMonoidHom (cyclotomicFixingSubgroup rs n) τ h
  have hsymm_smul : (kummerCoeffEquivTateTwistOne rs n).symm (τ • (c₁ : _ → _) h') =
      τ • (kummerCoeffEquivTateTwistOne rs n).symm ((c₁ : _ → _) h') :=
    (kummerCoeffEquivTateTwistOne rs n).injective (by
      rw [kummerCoeffEquivTateTwistOne_smul, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply])
  rw [hsymm_smul, hc₂_val h,
    show ((τ • (kummerCoeffEquivTateTwistOne rs n).symm ((c₁ : _ → _) h')).toMul :
      (SeparableClosure K)ˣ) = Units.map τ.toRingHom.toMonoidHom
        (((kummerCoeffEquivTateTwistOne rs n).symm ((c₁ : _ → _) h')).toMul) from rfl,
    hc₁_val, map_mul, map_inv]
  apply Units.ext; simp only [Units.val_mul, Units.coe_map, Units.val_inv_eq_inv_val, β]
  change τ ((h' : AbsoluteGaloisGroup K) (α : SeparableClosure K)) * (τ (α : _))⁻¹ =
    (h : AbsoluteGaloisGroup K) (τ (α : SeparableClosure K)) * (τ (α : _))⁻¹
  congr 1
  change (τ * (τ⁻¹ * (h : AbsoluteGaloisGroup K) * τ)) (α : SeparableClosure K) =
    ((h : AbsoluteGaloisGroup K) * τ) (α : SeparableClosure K)
  congr 1; group

/-- Conjugation by `τ : AbsoluteGaloisGroup K` on `kummerTwistClass` pulls out the factor
`χ(τ)^(i - 1)` mod `p ^ n`. -/
theorem conjH1Subgroup_kummerTwistClass [Fact p.Prime] [NeZero (p : K)]
    (rs : CyclotomicRootTower K p) (i : ℤ) (n : ℕ) (τ : AbsoluteGaloisGroup K)
    (u : (cyclotomicLayer rs n)ˣ) :
    conjH1Subgroup (cyclotomicFixingSubgroup rs n) τ (kummerTwistClass rs i n u) =
      (charScalar (tateTwistChar (absCyclotomicChar K p) (i - 1)) n τ).val •
        kummerTwistClass rs i n (Units.map (cyclotomicLayerAut rs n τ).toMonoidHom u) := by
  have hgen : explicitMap0 (cyclotomicFixingSubgroup rs n)
      (TateTwist (absCyclotomicChar K p) (i - 1) n)
      (conjSubgroupContinuousMonoidHom (cyclotomicFixingSubgroup rs n) τ :
        cyclotomicFixingSubgroup rs n →* cyclotomicFixingSubgroup rs n)
      (smulAddMonoidHom τ)
      (smulAddMonoidHom_conjSubgroup_equiv (cyclotomicFixingSubgroup rs n) τ)
      (tateTwistGen rs (i - 1) n) =
      (charScalar (tateTwistChar (absCyclotomicChar K p) (i - 1)) n τ).val •
        tateTwistGen rs (i - 1) n :=
    Subtype.ext (ZModTwist.ext (by
      rw [coe_explicitMap0, smulAddMonoidHom_apply, coe_tateTwistGen, AddSubgroup.coe_nsmul,
        coe_tateTwistGen, ZModTwist.val_smul, ZModTwist.val_nsmul, mul_one, nsmul_eq_mul, mul_one,
        ZMod.natCast_zmod_val]))
  rw [kummerTwistClass_def, kummerTwistClass_def,
    conjH1Subgroup_explicitCup10 (cyclotomicFixingSubgroup rs n) τ
      (tateTwistPairingOneSub (absCyclotomicChar K p) i n)
      (continuous_tateTwistPairingOneSub (absCyclotomicChar K p) i n)
      (tateTwistPairingOneSub_smul (absCyclotomicChar K p) i n)
      (kummerTateClass rs n u) (tateTwistGen rs (i - 1) n),
    conjH1Subgroup_kummerTateClass, hgen]
  exact AddMonoidHom.map_nsmul _ _ _

private theorem nsmul_eq_zero_H1 {G M : Type*} [Group G] [TopologicalSpace G]
    [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction G M] [ContinuousSMul G M]
    {k : ℕ} (hk : ∀ m : M, k • m = 0) (x : H1 G M) : k • x = 0 := by
  induction x using QuotientAddGroup.induction_on with | H c =>
  change ((k • c : Z1 G M) : H1 G M) = 0
  rw [show k • c = 0 from Subtype.ext (funext fun g => hk ((c : G → M) g)),
    QuotientAddGroup.mk_zero]

private theorem charScalar_tateTwistChar_mul_neg [Fact p.Prime]
    (χ : AbsoluteGaloisGroup K →ₜ* ℤ_[p]ˣ) (j : ℤ) (n : ℕ) (τ : AbsoluteGaloisGroup K) :
    charScalar (tateTwistChar χ (-j)) n τ * charScalar (tateTwistChar χ j) n τ = 1 := by
  rw [charScalar_apply, charScalar_apply, ← map_mul, ← Units.val_mul,
    tateTwistChar_apply, tateTwistChar_apply, ← zpow_add, neg_add_cancel, zpow_zero,
    Units.val_one, map_one]

/-- **Galois equivariance of level-`n` Soulé classes**: acting on `u ∈ K(ζ_{p^n})ˣ` by
`τ ∈ G_K` multiplies `souleClassLevel rs i n u` by `χ_cyc(τ)^(1 - i)` modulo `p ^ n`. -/
theorem souleClassLevel_galoisAct [Fact p.Prime] [NeZero (p : K)]
    (rs : CyclotomicRootTower K p) (i : ℤ) (n : ℕ) (τ : AbsoluteGaloisGroup K)
    (u : (cyclotomicLayer rs n)ˣ) :
    souleClassLevel rs i n (Units.map (cyclotomicLayerAut rs n τ).toMonoidHom u) =
      (charScalar (tateTwistChar (absCyclotomicChar K p) (1 - i)) n τ).val •
        souleClassLevel rs i n u := by
  let χ := absCyclotomicChar K p
  have h1 : souleClassLevel rs i n u =
      (charScalar (tateTwistChar χ (i - 1)) n τ).val •
        souleClassLevel rs i n (Units.map (cyclotomicLayerAut rs n τ).toMonoidHom u) := by
    rw [souleClassLevel_def, souleClassLevel_def,
      ← explicitCor1_conjH1Subgroup (cyclotomicFixingSubgroup rs n)
        (isOpen_cyclotomicFixingSubgroup rs n) τ,
      conjH1Subgroup_kummerTwistClass, map_nsmul]
  let a := (charScalar (tateTwistChar χ (1 - i)) n τ).val
  let b := (charScalar (tateTwistChar χ (i - 1)) n τ).val
  have hab_mod : ((a * b : ℕ) : ZMod (p ^ n)) = 1 := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, show (1 : ℤ) - i =
      -(i - 1) by ring]
    exact charScalar_tateTwistChar_mul_neg χ (i - 1) n τ
  have hpn : ∀ y : H1 (AbsoluteGaloisGroup K) (TateTwist χ i n), p ^ n • y = 0 :=
    nsmul_eq_zero_H1 (G := AbsoluteGaloisGroup K)
      (ZModTwist.pow_nsmul_eq_zero (tateTwistChar χ i) n)
  rw [h1, ← mul_smul]
  by_cases hn1 : p ^ n = 1
  · have h1x : souleClassLevel rs i n (Units.map (cyclotomicLayerAut rs n τ).toMonoidHom u) =
      0 := by simpa only [hn1, one_smul] using hpn (souleClassLevel rs i n _)
    rw [h1x, smul_zero]
  · have hgt : 1 < p ^ n := by have := Nat.one_le_pow n p (Fact.out : p.Prime).pos; omega
    have _ : NeZero (p ^ n) := ⟨pow_ne_zero n (Fact.out : p.Prime).ne_zero⟩
    have hpos : 1 ≤ a * b := by
      by_contra h0; rw [show a * b = 0 by omega, Nat.cast_zero] at hab_mod
      have h1n : (1 : ZMod (p ^ n)).val = 0 := by
        simpa [ZMod.val_zero] using congrArg ZMod.val hab_mod.symm
      rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hgt] at h1n; omega
    obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff (a * b - 1) (p ^ n)).mp
      (by rw [Nat.cast_sub hpos, hab_mod, Nat.cast_one, sub_self])
    have hab_eq : a * b = k * p ^ n + 1 := by
      have := Nat.sub_add_cancel hpos; rw [hk, mul_comm] at this; exact this.symm
    rw [hab_eq, add_smul, one_smul, mul_smul, hpn, smul_zero, zero_add]

/-- **Galois equivariance of Soulé's inverse-limit element**: acting by `τ ∈ G_K` on a
norm-compatible unit system multiplies `souleElement rs i ε` by `χ_cyc(τ)^(1 - i) ∈ ℤ_p`. -/
theorem souleElement_galoisAct [Fact p.Prime] [NeZero (p : K)]
    (rs : CyclotomicRootTower K p) (i : ℤ) (τ : AbsoluteGaloisGroup K)
    (ε : NormCompatibleUnitTower rs) :
    souleElement rs i (galoisActUnitSystem rs τ ε) =
      (((absCyclotomicChar K p τ : ℤ_[p]ˣ) ^ (1 - i) : ℤ_[p]ˣ) : ℤ_[p]) •
        souleElement rs i ε := by
  apply ContinuousH1ZpTwist.ext; intro n; cases n with
  | zero =>
    have h0 : ∀ x y : H1 (AbsoluteGaloisGroup K) (TateTwist (absCyclotomicChar K p) i 0),
        x = y := fun x y => by
      induction x using QuotientAddGroup.induction_on with | H cx =>
      induction y using QuotientAddGroup.induction_on with | H cy =>
      congr 1; apply Subtype.ext; funext g; exact Subsingleton.elim _ _
    exact h0 _ _
  | succ m =>
    rw [ContinuousH1ZpTwist.level_smul, souleElement_level rs i _ (m + 1) (Nat.succ_pos m),
      souleElement_level rs i _ (m + 1) (Nat.succ_pos m), galoisActUnitSystem_unit,
      souleClassLevel_galoisAct, charScalar_apply, tateTwistChar_apply]

/-! ### Complex Conjugation Parity over `ℚ` and General Fields -/

/-- Existence of a complex conjugation element `c ∈ AbsoluteGaloisGroup ℚ` with
`absCyclotomicChar ℚ p c = -1`. -/
theorem exists_complexConj_rat (p : ℕ) [Fact p.Prime] :
    ∃ c : AbsoluteGaloisGroup ℚ, absCyclotomicChar ℚ p c = -1 := by
  obtain ⟨σ, hσ⟩ := surjective_localCyclotomicCharacter_rat p (-1 : ℤ_[p]ˣ)
  exact ⟨absoluteGaloisGroupRestrictEquiv ℚ σ, by
    rw [absCyclotomicChar_apply, ContinuousMulEquiv.symm_apply_apply, hσ]⟩

/-- Action of any complex conjugation `c` (`absCyclotomicChar K p c = -1`) on `souleElement`:
it scales by `(-1)^(i - 1)`. -/
theorem souleElement_complexConj [Fact p.Prime] [NeZero (p : K)]
    (rs : CyclotomicRootTower K p) (i : ℤ) (c : AbsoluteGaloisGroup K)
    (hc : absCyclotomicChar K p c = -1) (ε : NormCompatibleUnitTower rs) :
    souleElement rs i (galoisActUnitSystem rs c ε) =
      (((-1 : ℤ_[p]ˣ) ^ (i - 1) : ℤ_[p]ˣ) : ℤ_[p]) • souleElement rs i ε := by
  rw [souleElement_galoisAct, hc]; congr 2
  rw [show (1 : ℤ) - i = -(i - 1) by ring, zpow_neg, ← inv_zpow, inv_neg, inv_one]

/-- **Even-weight vanishing**: for an odd prime `p`, even `i : ℤ`, and a unit system `ε` fixed by
complex conjugation `c`, the Soulé element `souleElement rs i ε` vanishes identically. -/
theorem souleElement_eq_zero_of_even_of_complexConj_fixed [Fact p.Prime] [NeZero (p : K)]
    (hp2 : p ≠ 2) (rs : CyclotomicRootTower K p) {i : ℤ} (hi : Even i)
    (c : AbsoluteGaloisGroup K) (hc : absCyclotomicChar K p c = -1)
    (ε : NormCompatibleUnitTower rs) (hε : galoisActUnitSystem rs c ε = ε) :
    souleElement rs i ε = 0 := by
  have hact := souleElement_complexConj rs i c hc ε; rw [hε] at hact; obtain ⟨k, rfl⟩ := hi
  have hsq : (-1 : ℤ_[p]ˣ) ^ (2 : ℤ) = 1 := by change (-1 : ℤ_[p]ˣ) ^ (2 : ℕ) = 1; simp [sq]
  have hpow : ((-1 : ℤ_[p]ˣ) ^ (k + k - 1) : ℤ_[p]ˣ) = -1 := by
    rw [show k + k - 1 = 2 * k + (-1) by ring, zpow_add, zpow_mul, hsq, one_zpow, one_mul,
      zpow_neg_one, inv_neg, inv_one]
  rw [hpow, Units.val_neg, Units.val_one, neg_one_smul] at hact
  have h2s : (2 : ℤ_[p]) • souleElement rs (k + k) ε = 0 := by
    have h := congrArg (souleElement rs (k + k) ε + ·) hact
    rw [two_smul]; rwa [add_neg_cancel] at h
  have hu2 : IsUnit (2 : ℤ_[p]) := by
    rw [PadicInt.isUnit_iff, PadicInt.norm_eq_zpow_neg_valuation (by norm_num : (2 : ℤ_[p]) ≠ 0)]
    have hndvd : ¬ p ∣ 2 := fun hd => by
      have := Nat.le_of_dvd (by decide) hd; have := (Fact.out : p.Prime).two_le; omega
    have hval : (2 : ℤ_[p]).valuation = 0 := by
      have hnat : ((2 : ℕ) : ℤ_[p]).valuation = padicValNat p 2 := PadicInt.valuation_natCast 2
      rw [Nat.padicValNat_def, multiplicity_eq_zero_of_not_dvd hndvd] at hnat; simpa using hnat
    simp [hval]
  obtain ⟨u2, hu2_eq⟩ := hu2; rw [← hu2_eq] at h2s
  calc souleElement rs (k + k) ε = (1 : ℤ_[p]) • souleElement rs (k + k) ε := (one_smul _ _).symm
    _ = ((u2⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) • ((u2 : ℤ_[p]) • souleElement rs (k + k) ε) := by
      rw [← smul_assoc, smul_eq_mul, Units.inv_mul]
    _ = 0 := by rw [h2s, smul_zero]

/-- **Odd-weight invariance**: for odd `i : ℤ` and complex conjugation `c`,
`souleElement rs i (galoisActUnitSystem rs c ε) = souleElement rs i ε`. -/
theorem souleElement_complexConj_of_odd [Fact p.Prime] [NeZero (p : K)]
    (rs : CyclotomicRootTower K p) {i : ℤ} (hi : Odd i)
    (c : AbsoluteGaloisGroup K) (hc : absCyclotomicChar K p c = -1)
    (ε : NormCompatibleUnitTower rs) :
    souleElement rs i (galoisActUnitSystem rs c ε) = souleElement rs i ε := by
  rw [souleElement_complexConj rs i c hc ε]; obtain ⟨k, rfl⟩ := hi
  have hsq : (-1 : ℤ_[p]ˣ) ^ (2 : ℤ) = 1 := by change (-1 : ℤ_[p]ˣ) ^ (2 : ℕ) = 1; simp [sq]
  rw [show ((-1 : ℤ_[p]ˣ) ^ (2 * k + 1 - 1) : ℤ_[p]ˣ) = 1 by
    rw [add_sub_cancel_right, zpow_mul, hsq, one_zpow], Units.val_one, one_smul]

end GaloisEquivariance

/-! ## Section 3: Teichmüller $\omega^k$-Eigenspace Projectors -/

section TeichmullerProjectors

variable {Δ R M : Type*} [Group Δ] [Fintype Δ] [CommRing R]
  [AddCommGroup M] [Module R M] [DistribMulAction Δ M] [SMulCommClass R Δ M]

/-- The Teichmüller `ω^k`-eigenspace projector on a `Δ`-module `M` over a commutative ring `R`
in which `Fintype.card Δ` is invertible:
`e_k(x) = |Δ|⁻¹ ∑_{δ ∈ Δ} ω(δ)^{-k} (δ • x)`. -/
noncomputable def teichmullerProj (hcard : IsUnit (Fintype.card Δ : R))
    (ω : Δ →* Rˣ) (k : ℤ) : M →ₗ[R] M where
  toFun x := ((hcard.unit⁻¹ : Rˣ) : R) • ∑ δ : Δ, ((ω δ ^ (-k) : Rˣ) : R) • (δ • x)
  map_add' x y := by simp only [smul_add, Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [RingHom.id_apply]; rw [smul_comm r ((hcard.unit⁻¹ : Rˣ) : R)]; congr 1
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun δ _ => by
      rw [smul_comm r ((ω δ ^ (-k) : Rˣ) : R), smul_comm r δ]

/-- Evaluation formula for `teichmullerProj`. -/
@[simp] theorem teichmullerProj_apply (hcard : IsUnit (Fintype.card Δ : R))
    (ω : Δ →* Rˣ) (k : ℤ) (x : M) :
    teichmullerProj hcard ω k x =
      ((hcard.unit⁻¹ : Rˣ) : R) • ∑ δ : Δ, ((ω δ ^ (-k) : Rˣ) : R) • (δ • x) := by rfl

/-- `teichmullerProj hcard ω k` lands in the `ω^k`-eigenspace of `Δ`. -/
theorem teichmullerProj_smul (hcard : IsUnit (Fintype.card Δ : R))
    (ω : Δ →* Rˣ) (k : ℤ) (γ : Δ) (x : M) :
    γ • teichmullerProj hcard ω k x =
      ((ω γ ^ k : Rˣ) : R) • teichmullerProj hcard ω k x := by
  simp only [teichmullerProj_apply]
  rw [← smul_comm ((hcard.unit⁻¹ : Rˣ) : R) γ,
    smul_comm ((ω γ ^ k : Rˣ) : R) ((hcard.unit⁻¹ : Rˣ) : R)]
  congr 1; rw [Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_equiv (Equiv.mulLeft γ) (fun _ => by simp) fun δ _ => ?_
  rw [← smul_comm ((ω δ ^ (-k) : Rˣ) : R) γ, ← mul_smul γ δ x]
  change ((ω δ ^ (-k) : Rˣ) : R) • ((γ * δ) • x) =
    ((ω γ ^ k : Rˣ) : R) • (((ω (γ * δ) ^ (-k) : Rˣ) : R) • ((γ * δ) • x))
  rw [smul_smul, ← Units.val_mul]; congr 2
  rw [map_mul, mul_zpow, ← mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, one_mul]

/-- Idempotence of the Teichmüller projector: `e_k ∘ e_k = e_k`. -/
theorem teichmullerProj_comp_self (hcard : IsUnit (Fintype.card Δ : R))
    (ω : Δ →* Rˣ) (k : ℤ) :
    (teichmullerProj (M := M) hcard ω k).comp (teichmullerProj hcard ω k) =
      teichmullerProj hcard ω k := by
  ext x; simp only [LinearMap.comp_apply]; conv_lhs => rw [teichmullerProj_apply]
  have hterm : ∀ δ : Δ, ((ω δ ^ (-k) : Rˣ) : R) • (δ • teichmullerProj hcard ω k x) =
      teichmullerProj hcard ω k x := fun δ => by
    rw [teichmullerProj_smul, ← smul_assoc, smul_eq_mul, ← Units.val_mul, ← zpow_add,
      neg_add_cancel, zpow_zero, Units.val_one, one_smul]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul R, ← smul_assoc, smul_eq_mul,
    show ((hcard.unit⁻¹ : Rˣ) : R) * (Fintype.card Δ : R) = 1 by
      simpa only [Units.val_mul, Units.val_one, hcard.unit_spec] using
        congrArg Units.val (inv_mul_cancel hcard.unit), one_smul]

/-- Orthogonality of distinct Teichmüller projectors over an integral domain `R`:
if `ω^(j - k) ≠ 1`, then `e_j ∘ e_k = 0`. -/
theorem teichmullerProj_comp_of_ne [IsDomain R] (hcard : IsUnit (Fintype.card Δ : R))
    (ω : Δ →* Rˣ) {j k : ℤ} (hjk : ∃ γ : Δ, ω γ ^ (j - k) ≠ 1) :
    (teichmullerProj (M := M) hcard ω j).comp (teichmullerProj hcard ω k) = 0 := by
  ext x; simp only [LinearMap.comp_apply, LinearMap.zero_apply]
  conv_lhs => rw [teichmullerProj_apply]
  have hterm : ∀ δ : Δ, ((ω δ ^ (-j) : Rˣ) : R) • (δ • teichmullerProj hcard ω k x) =
      ((ω δ ^ (k - j) : Rˣ) : R) • teichmullerProj hcard ω k x := fun δ => by
    rw [teichmullerProj_smul, ← smul_assoc, smul_eq_mul, ← Units.val_mul, ← zpow_add,
      neg_add_eq_sub]
  simp_rw [hterm]; rw [← Finset.sum_smul]; obtain ⟨γ, hγ⟩ := hjk
  have hS : ∑ δ : Δ, ((ω δ ^ (k - j) : Rˣ) : R) = 0 := by
    have hshift : ((ω γ ^ (k - j) : Rˣ) : R) * ∑ δ : Δ, ((ω δ ^ (k - j) : Rˣ) : R) =
        ∑ δ : Δ, ((ω δ ^ (k - j) : Rˣ) : R) := by
      rw [Finset.mul_sum]
      refine Finset.sum_equiv (Equiv.mulLeft γ) (fun _ => by simp) fun δ _ => ?_
      change ((ω γ ^ (k - j) : Rˣ) : R) * ((ω δ ^ (k - j) : Rˣ) : R) =
        ((ω (γ * δ) ^ (k - j) : Rˣ) : R)
      rw [← Units.val_mul, ← mul_zpow, ← map_mul]
    have hne0 : ((ω γ ^ (k - j) : Rˣ) : R) - 1 ≠ 0 := fun h0 => hγ (by
      have h1 : ω γ ^ (k - j) = 1 := Units.ext (sub_eq_zero.mp h0)
      rw [show j - k = -(k - j) by ring, zpow_neg, h1, inv_one])
    exact (mul_eq_zero.mp (by rw [sub_mul, one_mul, hshift, sub_self])).resolve_left hne0
  rw [hS, zero_smul, smul_zero]

/-- Completeness of the Teichmüller eigenspace decomposition: when `R` is an integral domain and
`ω : Δ →* Rˣ` is injective, the projectors `e_0, …, e_{|Δ|-1}` sum to the identity map. -/
theorem sum_teichmullerProj_eq_id [IsDomain R] (hcard : IsUnit (Fintype.card Δ : R))
    (ω : Δ →* Rˣ) (hω : Function.Injective ω) :
    ∑ k ∈ Finset.range (Fintype.card Δ), teichmullerProj (M := M) hcard ω (k : ℤ) =
      LinearMap.id := by
  classical
  ext x; simp only [LinearMap.sum_apply, LinearMap.id_apply, teichmullerProj_apply]
  rw [← Finset.smul_sum, Finset.sum_comm]
  have hinner : ∀ δ : Δ,
      ∑ k ∈ Finset.range (Fintype.card Δ), ((ω δ ^ (-(k : ℤ)) : Rˣ) : R) • (δ • x) =
        if δ = 1 then (Fintype.card Δ : R) • x else 0 := fun δ => by
    rw [← Finset.sum_smul]; split_ifs with hδ
    · subst hδ; simp only [map_one, one_zpow, Units.val_one, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one, one_smul]
    · have hr_pow : (((ω δ⁻¹ : Rˣ) : R)) ^ Fintype.card Δ = 1 := by
        rw [← Units.val_pow_eq_pow_val, ← map_pow, inv_pow, pow_card_eq_one, inv_one, map_one,
          Units.val_one]
      have hr_ne : ((ω δ⁻¹ : Rˣ) : R) ≠ 1 := fun h1 =>
        hδ (inv_eq_one.mp (hω (Units.ext (by simpa using h1))))
      have hgeom : ∑ k ∈ Finset.range (Fintype.card Δ), ((ω δ ^ (-(k : ℤ)) : Rˣ) : R) = 0 := by
        simp_rw [show ∀ k : ℕ, ((ω δ ^ (-(k : ℤ)) : Rˣ) : R) = ((ω δ⁻¹ : Rˣ) : R) ^ k from fun k =>
          by rw [← Units.val_pow_eq_pow_val, zpow_neg, zpow_natCast, ← inv_pow, map_inv]]
        have hmul := geom_sum_mul ((ω δ⁻¹ : Rˣ) : R) (Fintype.card Δ)
        rw [hr_pow, sub_self] at hmul
        exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hr_ne)
      rw [hgeom, zero_smul]
  simp_rw [hinner]
  rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr (fun h => absurd (Finset.mem_univ 1) h),
    ← smul_assoc, smul_eq_mul,
    show ((hcard.unit⁻¹ : Rˣ) : R) * (Fintype.card Δ : R) = 1 by
      simpa only [Units.val_mul, Units.val_one, hcard.unit_spec] using
        congrArg Units.val (inv_mul_cancel hcard.unit), one_smul]

end TeichmullerProjectors

/-! ## Section 4: Norm-Compatible Cyclotomic Unit Systems over $\mathbb{Q}$ and Level-$1$ Descent -/

section CyclotomicUnitSystems

variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
private theorem zeta_isPrimitiveRoot_sepClosure (rs : CyclotomicRootTower ℚ p) (n : ℕ) :
    IsPrimitiveRoot (rs.zeta n : SeparableClosure ℚ) (p ^ n) :=
  IsPrimitiveRoot.coe_units_iff.mpr (rs.isPrimitiveRoot n)

private theorem one_sub_zeta_pow_ne_zero (rs : CyclotomicRootTower ℚ p) {a n : ℕ}
    (ha : Nat.Coprime a p) (hn : 1 ≤ n) :
    (1 : cyclotomicLayer rs n) -
      ⟨(rs.zeta n : SeparableClosure ℚ), zeta_mem_cyclotomicLayer rs n⟩ ^ a ≠ 0 := by
  have hp : p.Prime := Fact.out
  have hza := (zeta_isPrimitiveRoot_sepClosure rs n).pow_of_coprime a (ha.pow_right n)
  intro h0
  have h0' : (1 : SeparableClosure ℚ) - (rs.zeta n : SeparableClosure ℚ) ^ a = 0 := by
    have h1 := congrArg (cyclotomicLayer rs n).val h0
    simp only [map_sub, map_one, map_pow, map_zero] at h1; exact h1
  exact hza.ne_one (one_lt_pow₀ hp.one_lt (by omega)) (sub_eq_zero.mp h0').symm

/-- The field unit `1 - ζ_{p^n}^a ∈ (cyclotomicLayer rs n)ˣ` for `1 ≤ n` and `Nat.Coprime a p`. -/
noncomputable def cyclotomicOneSubUnit (rs : CyclotomicRootTower ℚ p) (a : ℕ)
    (ha : Nat.Coprime a p) (n : ℕ) (hn : 1 ≤ n) : (cyclotomicLayer rs n)ˣ :=
  Units.mk0 ((1 : cyclotomicLayer rs n) -
    ⟨(rs.zeta n : SeparableClosure ℚ), zeta_mem_cyclotomicLayer rs n⟩ ^ a)
    (one_sub_zeta_pow_ne_zero rs ha hn)

@[simp] theorem coe_cyclotomicOneSubUnit (rs : CyclotomicRootTower ℚ p) (a : ℕ)
    (ha : Nat.Coprime a p) (n : ℕ) (hn : 1 ≤ n) :
    ((cyclotomicOneSubUnit rs a ha n hn : cyclotomicLayer rs n) : SeparableClosure ℚ) =
      1 - (rs.zeta n : SeparableClosure ℚ) ^ a := by simp [cyclotomicOneSubUnit]

omit [Fact p.Prime] in
private theorem coe_cyclotomicLayerNormUnits_eq_intermediateFieldNorm
    (rs : CyclotomicRootTower ℚ p) (n : ℕ) (u : (cyclotomicLayer rs (n + 1))ˣ)
    (y : IntermediateField.adjoin ℚ ({(rs.zeta (n + 1) : SeparableClosure ℚ)} : Set _))
    (hy : ((u : cyclotomicLayer rs (n + 1)) : SeparableClosure ℚ) = (y : SeparableClosure ℚ)) :
    (((cyclotomicLayerNormUnits rs n u : (cyclotomicLayer rs n)ˣ) : cyclotomicLayer rs n) :
      SeparableClosure ℚ) =
      ((intermediateFieldNorm
        (cyclotomicTower_le (F := ℚ) (ζ := fun k => (rs.zeta k : SeparableClosure ℚ))
          (fun k => by rw [← Units.val_pow_eq_pow_val, rs.pow_eq]) (Nat.le_succ n)) y :
        IntermediateField.adjoin ℚ ({(rs.zeta n : SeparableClosure ℚ)} : Set _)) :
          SeparableClosure ℚ) := by
  let E₁ := cyclotomicLayer rs n; let F₁ := cyclotomicLayer rs (n + 1)
  let E₂ := IntermediateField.adjoin ℚ ({(rs.zeta n : SeparableClosure ℚ)} : Set _)
  let F₂ := IntermediateField.adjoin ℚ ({(rs.zeta (n + 1) : SeparableClosure ℚ)} : Set _)
  have hle₂ : E₂ ≤ F₂ := cyclotomicTower_le (F := ℚ)
    (ζ := fun k => (rs.zeta k : SeparableClosure ℚ))
    (fun k => by rw [← Units.val_pow_eq_pow_val, rs.pow_eq]) (Nat.le_succ n)
  let _ : Algebra E₁ F₁ :=
    (IntermediateField.inclusion (cyclotomicLayer_le_succ rs n)).toRingHom.toAlgebra
  let _ : Algebra E₂ F₂ := (IntermediateField.inclusion hle₂).toRingHom.toAlgebra
  have _ : IsScalarTower ℚ E₁ F₁ := IsScalarTower.of_algebraMap_eq fun _ => Subtype.ext rfl
  have _ : IsScalarTower ℚ E₂ F₂ := IsScalarTower.of_algebraMap_eq fun _ => Subtype.ext rfl
  have _ : IsScalarTower E₂ F₂ (SeparableClosure ℚ) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have _ : FiniteDimensional ℚ E₂ :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  have _ : FiniteDimensional ℚ F₂ :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  have _ : FiniteDimensional E₁ F₁ := FiniteDimensional.right ℚ E₁ F₁
  have _ : FiniteDimensional E₂ F₂ := FiniteDimensional.right ℚ E₂ F₂
  let σE : E₁ ≃+* E₂ := (IntermediateField.equivOfEq (cyclotomicLayer_def rs n)).toRingEquiv
  let σF : F₁ ≃+* F₂ := (IntermediateField.equivOfEq (cyclotomicLayer_def rs (n + 1))).toRingEquiv
  have hy_eq : σF (u : F₁) = y := Subtype.ext hy
  rw [cyclotomicLayerNormUnits_eq_algebraNormUnits rs n (fun _ => rfl), Algebra.coe_normUnits,
    intermediateFieldNorm_eq_algebraNorm hle₂ y, ← hy_eq,
    algebra_norm_map_of_semilinear σE σF (fun _ => Subtype.ext rfl) (u : F₁)]; rfl

/-- **Norm-compatible cyclotomic unit system** `{1 - ζ_{p^n}^a}_{n ≥ 1}` over `ℚ`, valid for
every prime `p` (both odd `p` and `p = 2`) and every `a` with `Nat.Coprime a p`. -/
noncomputable def cyclotomicOneSubUnitSystem (rs : CyclotomicRootTower ℚ p) (a : ℕ)
    (ha : Nat.Coprime a p) : NormCompatibleUnitTower rs where
  unit n hn := cyclotomicOneSubUnit rs a ha n hn
  norm_compat n hn := by
    have hp : p.Prime := Fact.out; apply Units.ext; apply Subtype.ext
    let y : IntermediateField.adjoin ℚ ({(rs.zeta (n + 1) : SeparableClosure ℚ)} : Set _) :=
      1 - ⟨(rs.zeta (n + 1) : SeparableClosure ℚ), IntermediateField.mem_adjoin_simple_self ℚ _⟩ ^ a
    rw [coe_cyclotomicLayerNormUnits_eq_intermediateFieldNorm rs n _ y (by simp [y]),
      coe_cyclotomicOneSubUnit]
    exact norm_one_sub_rat_cyclotomicTower hp Nat.one_pos hp.not_dvd_one
      (ζ := fun k => (rs.zeta k : SeparableClosure ℚ))
      (fun k => by rw [← Units.val_pow_eq_pow_val, rs.pow_eq])
      (fun k => by simpa [one_mul] using zeta_isPrimitiveRoot_sepClosure rs k)
      hn (Nat.le_succ n) ha

@[simp] theorem cyclotomicOneSubUnitSystem_unit (rs : CyclotomicRootTower ℚ p) (a : ℕ)
    (ha : Nat.Coprime a p) (n : ℕ) (hn : 1 ≤ n) :
    (cyclotomicOneSubUnitSystem rs a ha).unit n hn = cyclotomicOneSubUnit rs a ha n hn := by
  rfl

private theorem realCyclotomicUnit_ne_zero (rs : CyclotomicRootTower ℚ p) {a n : ℕ}
    (ha : Nat.Coprime a p) (hn : 1 ≤ n) :
    realCyclotomicUnit (⟨(rs.zeta n : SeparableClosure ℚ),
      zeta_mem_cyclotomicLayer rs n⟩ : cyclotomicLayer rs n) (a : ℤ) ≠ 0 := by
  have hz_ne : (⟨(rs.zeta n : SeparableClosure ℚ),
      zeta_mem_cyclotomicLayer rs n⟩ : cyclotomicLayer rs n) ≠ 0 :=
    fun h0 => (rs.zeta n).ne_zero (congrArg Subtype.val h0)
  rw [realCyclotomicUnit_eq_neg_zpow_mul_sq hz_ne (a : ℤ), zpow_natCast]
  exact mul_ne_zero (neg_ne_zero.mpr (zpow_ne_zero _ hz_ne))
    (pow_ne_zero 2 (one_sub_zeta_pow_ne_zero rs ha hn))

/-- The symmetrized real cyclotomic unit `(1 - ζ_{p^n}^a)(1 - ζ_{p^n}^{-a})` in
`(cyclotomicLayer rs n)ˣ`. -/
noncomputable def realCyclotomicLayerUnit (rs : CyclotomicRootTower ℚ p) (a : ℕ)
    (ha : Nat.Coprime a p) (n : ℕ) (hn : 1 ≤ n) : (cyclotomicLayer rs n)ˣ :=
  Units.mk0 (realCyclotomicUnit (⟨(rs.zeta n : SeparableClosure ℚ),
    zeta_mem_cyclotomicLayer rs n⟩ : cyclotomicLayer rs n) (a : ℤ))
    (realCyclotomicUnit_ne_zero rs ha hn)

@[simp] theorem coe_realCyclotomicLayerUnit (rs : CyclotomicRootTower ℚ p) (a : ℕ)
    (ha : Nat.Coprime a p) (n : ℕ) (hn : 1 ≤ n) :
    ((realCyclotomicLayerUnit rs a ha n hn : cyclotomicLayer rs n) : SeparableClosure ℚ) =
      realCyclotomicUnit (rs.zeta n : SeparableClosure ℚ) (a : ℤ) := by
  change (cyclotomicLayer rs n).val (realCyclotomicUnit (⟨(rs.zeta n : SeparableClosure ℚ),
    zeta_mem_cyclotomicLayer rs n⟩ : cyclotomicLayer rs n) (a : ℤ)) = _
  simp only [realCyclotomicUnit_apply, map_mul, map_sub, map_one, map_zpow₀]; rfl

/-- **Norm-compatible symmetrized real cyclotomic unit system** over `ℚ`. -/
noncomputable def realCyclotomicUnitSystem (rs : CyclotomicRootTower ℚ p) (a : ℕ)
    (ha : Nat.Coprime a p) : NormCompatibleUnitTower rs where
  unit n hn := realCyclotomicLayerUnit rs a ha n hn
  norm_compat n hn := by
    have hp : p.Prime := Fact.out; apply Units.ext; apply Subtype.ext
    let y : IntermediateField.adjoin ℚ ({(rs.zeta (n + 1) : SeparableClosure ℚ)} : Set _) :=
      realCyclotomicUnit ⟨(rs.zeta (n + 1) : SeparableClosure ℚ),
        IntermediateField.mem_adjoin_simple_self ℚ _⟩ (a : ℤ)
    have hy : ((realCyclotomicLayerUnit rs a ha (n + 1) (Nat.le_succ_of_le hn) :
        cyclotomicLayer rs (n + 1)) : SeparableClosure ℚ) = (y : SeparableClosure ℚ) := by
      rw [coe_realCyclotomicLayerUnit]
      change _ = (IntermediateField.adjoin ℚ ({(rs.zeta (n + 1) : SeparableClosure ℚ)} :
        Set _)).val y
      simp only [y, realCyclotomicUnit_apply, map_mul, map_sub, map_one, map_zpow₀]; rfl
    rw [coe_cyclotomicLayerNormUnits_eq_intermediateFieldNorm rs n _ y hy,
      coe_realCyclotomicLayerUnit]
    exact norm_realCyclotomicUnit_rat_cyclotomicTower hp Nat.one_pos hp.not_dvd_one
      (ζ := fun k => (rs.zeta k : SeparableClosure ℚ))
      (fun k => by rw [← Units.val_pow_eq_pow_val, rs.pow_eq])
      (fun k => by simpa [one_mul] using zeta_isPrimitiveRoot_sepClosure rs k)
      hn (Nat.le_succ n) (by simpa using ha)

@[simp] theorem realCyclotomicUnitSystem_unit (rs : CyclotomicRootTower ℚ p) (a : ℕ)
    (ha : Nat.Coprime a p) (n : ℕ) (hn : 1 ≤ n) :
    (realCyclotomicUnitSystem rs a ha).unit n hn = realCyclotomicLayerUnit rs a ha n hn := by
  rfl

/-- Action of any `τ : AbsoluteGaloisGroup K` on `rs.zeta n`:
`τ (rs.zeta n) = (rs.zeta n) ^ (charScalar (absCyclotomicChar K p) n τ).val`. -/
theorem galois_act_zeta {K : Type*} [Field K]
    (rs : CyclotomicRootTower K p) (n : ℕ) (τ : AbsoluteGaloisGroup K) :
    τ (rs.zeta n : SeparableClosure K) =
      (rs.zeta n : SeparableClosure K) ^ (charScalar (absCyclotomicChar K p) n τ).val := by
  let x : TateTwist (absCyclotomicChar K p) 1 n := ⟨1⟩
  have hsmul :=
    kummerCoeffEquivTateTwistOne_smul rs n τ ((kummerCoeffEquivTateTwistOne rs n).symm x)
  rw [AddEquiv.apply_symm_apply] at hsmul
  have hinv := congrArg (kummerCoeffEquivTateTwistOne rs n).symm hsmul
  rw [AddEquiv.symm_apply_apply] at hinv
  have hmul := congrArg (fun z : KummerCoeff K (p ^ n) =>
    ((z.toMul : (SeparableClosure K)ˣ) : SeparableClosure K)) hinv
  rw [coe_toMul_kummerCoeffEquivTateTwistOne_symm] at hmul
  have h1 : ((((kummerCoeffEquivTateTwistOne rs n).symm x).toMul : (SeparableClosure K)ˣ) :
      SeparableClosure K) = (rs.zeta n : SeparableClosure K) := by
    rw [coe_toMul_kummerCoeffEquivTateTwistOne_symm]
    by_cases hn : p ^ n = 1
    · have hz1 : (rs.zeta n : SeparableClosure K) = 1 := by
        have hp1 := (rs.isPrimitiveRoot n).pow_eq_one; rw [hn, pow_one] at hp1
        exact congrArg Units.val hp1
      rw [Units.val_pow_eq_pow_val, hz1, one_pow]
    · have hgt : 1 < p ^ n := by have := Nat.one_le_pow n p (Fact.out : p.Prime).pos; omega
      have _ : NeZero (p ^ n) := ⟨pow_ne_zero n (Fact.out : p.Prime).ne_zero⟩
      change ((rs.zeta n ^ (1 : ZMod (p ^ n)).val : (SeparableClosure K)ˣ) : SeparableClosure K) =
        _
      rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hgt, pow_one]
  have hval : (τ • x).val = charScalar (absCyclotomicChar K p) n τ := by
    rw [ZModTwist.val_smul, show x.val = 1 from rfl, mul_one, tateTwistChar_one]
  rw [hval, Units.val_pow_eq_pow_val] at hmul
  change τ ((((kummerCoeffEquivTateTwistOne rs n).symm x).toMul : (SeparableClosure K)ˣ) :
    SeparableClosure K) = _ at hmul
  simpa only [← h1] using hmul

/-- Any complex conjugation `c` (`absCyclotomicChar ℚ p c = -1`) inverts every `rs.zeta n`. -/
theorem complexConj_zeta (rs : CyclotomicRootTower ℚ p) (n : ℕ)
    (c : AbsoluteGaloisGroup ℚ) (hc : absCyclotomicChar ℚ p c = -1) :
    c (rs.zeta n : SeparableClosure ℚ) = (rs.zeta n : SeparableClosure ℚ)⁻¹ := by
  rw [galois_act_zeta rs n c, charScalar_apply, hc, Units.val_neg, Units.val_one, map_neg, map_one]
  by_cases hn : p ^ n = 1
  · have hz1 : (rs.zeta n : SeparableClosure ℚ) = 1 := by
      have hp1 := (rs.isPrimitiveRoot n).pow_eq_one; rw [hn, pow_one] at hp1
      exact congrArg Units.val hp1
    rw [hz1, one_pow, inv_one]
  · have hgt : 1 < p ^ n := by have := Nat.one_le_pow n p (Fact.out : p.Prime).pos; omega
    have _ : NeZero (p ^ n) := ⟨pow_ne_zero n (Fact.out : p.Prime).ne_zero⟩
    have hval : (-1 : ZMod (p ^ n)).val = p ^ n - 1 := by
      cases h : p ^ n with | zero => omega | succ m => simp [ZMod.val_neg_one]
    rw [hval]; apply mul_left_cancel₀ (rs.zeta n).ne_zero
    rw [mul_inv_cancel₀ (rs.zeta n).ne_zero, ← pow_succ', Nat.sub_add_cancel (by omega)]
    exact (zeta_isPrimitiveRoot_sepClosure rs n).pow_eq_one

/-- `realCyclotomicUnitSystem` is fixed by any complex conjugation `c`. -/
theorem galoisActUnitSystem_complexConj_realCyclotomicUnitSystem
    (rs : CyclotomicRootTower ℚ p) (a : ℕ) (ha : Nat.Coprime a p)
    (c : AbsoluteGaloisGroup ℚ) (hc : absCyclotomicChar ℚ p c = -1) :
    galoisActUnitSystem rs c (realCyclotomicUnitSystem rs a ha) =
      realCyclotomicUnitSystem rs a ha := by
  refine NormCompatibleUnitTower.ext fun n hn => Units.ext (Subtype.ext ?_)
  change c ((realCyclotomicLayerUnit rs a ha n hn : cyclotomicLayer rs n) : SeparableClosure ℚ) =
    ((realCyclotomicLayerUnit rs a ha n hn : cyclotomicLayer rs n) : SeparableClosure ℚ)
  rw [coe_realCyclotomicLayerUnit, realCyclotomicUnit_apply, map_mul, map_sub, map_sub, map_one,
    map_zpow₀, map_zpow₀, complexConj_zeta rs n c hc, ← realCyclotomicUnit_apply,
    realCyclotomicUnit_inv, realCyclotomicUnit_apply]

/-- **Unconditional even-weight vanishing for real cyclotomic units**: for an odd prime `p`,
even `i : ℤ`, and `Nat.Coprime a p`, the Soulé element of `realCyclotomicUnitSystem rs a ha`
vanishes identically in `H¹_cont(G_ℚ, ℤ_p(i))`. -/
theorem souleElement_realCyclotomicUnitSystem_eq_zero_of_even
    (hp2 : p ≠ 2) (rs : CyclotomicRootTower ℚ p) {i : ℤ} (hi : Even i)
    (a : ℕ) (ha : Nat.Coprime a p) :
    souleElement rs i (realCyclotomicUnitSystem rs a ha) = 0 := by
  obtain ⟨c, hc⟩ := exists_complexConj_rat p
  exact souleElement_eq_zero_of_even_of_complexConj_fixed hp2 rs hi c hc
    (realCyclotomicUnitSystem rs a ha)
    (galoisActUnitSystem_complexConj_realCyclotomicUnitSystem rs a ha c hc)

/-! ### Exact Kummer Kernel for `kummerTwistClass` and Level-$1$ Restriction Formula -/

/-- Exact Kummer criterion for `kummerTwistClass`: `kummerTwistClass rs i n u = 0` if and only if
`u` is a `p ^ n`-th power in `(cyclotomicLayer rs n)ˣ`. -/
theorem kummerTwistClass_eq_zero_iff {K : Type*} [Field K] [NeZero (p : K)]
    (rs : CyclotomicRootTower K p) (i : ℤ) (n : ℕ) (u : (cyclotomicLayer rs n)ˣ) :
    kummerTwistClass rs i n u = 0 ↔ ∃ v : (cyclotomicLayer rs n)ˣ, v ^ (p ^ n) = u := by
  let χ := absCyclotomicChar K p; let U := cyclotomicFixingSubgroup rs n
  let f : TateTwist χ 1 n →+[U] TateTwist χ i n :=
    pairingRight (G := U) (tateTwistPairingOneSub χ i n)
      (fun g => tateTwistPairingOneSub_smul χ i n g) (tateTwistGen rs (i - 1) n)
  have hf_bij : Function.Bijective f :=
    ⟨fun x y hxy => ZModTwist.ext (by
        simpa only [f, pairingRight_apply, coe_tateTwistGen, val_tateTwistPairingOneSub, mul_one]
          using congrArg ZModTwist.val hxy),
      fun y => ⟨⟨y.val⟩, ZModTwist.ext (by
        simp only [f, pairingRight_apply, coe_tateTwistGen, val_tateTwistPairingOneSub, mul_one])⟩⟩
  have hbij := explicitCoeff1_bijective (G := U) (M := TateTwist χ 1 n) (N := TateTwist χ i n)
    (f := f) hf_bij
  have hcont : continuous_pairingRight (G := U) (tateTwistPairingOneSub χ i n)
      (fun g => tateTwistPairingOneSub_smul χ i n g) (continuous_tateTwistPairingOneSub χ i n)
      (tateTwistGen rs (i - 1) n) = continuous_of_discreteTopology := Subsingleton.elim _ _
  rw [kummerTwistClass_def, explicitCup10_apply,
    ← map_zero (explicitCoeff1 U (TateTwist χ 1 n) f continuous_of_discreteTopology),
    hcont, hbij.1.eq_iff]
  exact kummerTateClass_eq_zero_iff rs n u

/-- `kummerTwistClass` converts unit multiplication into cohomology addition. -/
theorem kummerTwistClass_mul {K : Type*} [Field K] [NeZero (p : K)]
    (rs : CyclotomicRootTower K p) (i : ℤ) (n : ℕ) (u v : (cyclotomicLayer rs n)ˣ) :
    kummerTwistClass rs i n (u * v) = kummerTwistClass rs i n u + kummerTwistClass rs i n v := by
  rw [kummerTwistClass_def, kummerTwistClass_def, kummerTwistClass_def, kummerTateClass_mul]
  exact DFunLike.congr_fun (AddMonoidHom.map_add _ _ _) _

/-- `kummerTwistClass` sends `1` to `0`. -/
@[simp] theorem kummerTwistClass_one {K : Type*} [Field K] [NeZero (p : K)]
    (rs : CyclotomicRootTower K p) (i : ℤ) (n : ℕ) : kummerTwistClass rs i n 1 = 0 := by
  rw [kummerTwistClass_def,
    kummerTateClass_one]; exact DFunLike.congr_fun (AddMonoidHom.map_zero _) _

/-- `kummerTwistClass` sends powers `u ^ m` to scalar multiples `m • kummerTwistClass rs i n u`. -/
theorem kummerTwistClass_pow {K : Type*} [Field K] [NeZero (p : K)]
    (rs : CyclotomicRootTower K p) (i : ℤ) (n : ℕ) (u : (cyclotomicLayer rs n)ˣ) (m : ℕ) :
    kummerTwistClass rs i n (u ^ m) = m • kummerTwistClass rs i n u := by
  induction m with | zero => simp | succ k ih => rw [pow_succ, kummerTwistClass_mul, ih, succ_nsmul]

private theorem kummerTwistClass_prod {K : Type*} [Field K] [NeZero (p : K)]
    (rs : CyclotomicRootTower K p) (i : ℤ) (n : ℕ) {ι : Type*} (s : Finset ι)
    (f : ι → (cyclotomicLayer rs n)ˣ) :
    kummerTwistClass rs i n (∏ j ∈ s, f j) = ∑ j ∈ s, kummerTwistClass rs i n (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, kummerTwistClass_mul, ih]

/-- The Teichmüller-weighted cyclotomic product `∏_{a=1}^{p-1} (1 - ζ_p^a)^{a^m}` in
`(cyclotomicLayer rs 1)ˣ`. -/
noncomputable def teichmullerProdUnit (rs : CyclotomicRootTower ℚ p) (m : ℕ) :
    (cyclotomicLayer rs 1)ˣ :=
  ∏ a ∈ (Finset.Ico 1 p).attach, (cyclotomicOneSubUnit rs a.1
    ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr fun hd => not_le_of_gt (Finset.mem_Ico.mp a.2).2
      (Nat.le_of_dvd (by have := (Finset.mem_Ico.mp a.2).1; omega) hd)).symm 1 le_rfl) ^ (a.1 ^ m)

@[simp] theorem coe_teichmullerProdUnit (rs : CyclotomicRootTower ℚ p) (m : ℕ) :
    ((teichmullerProdUnit rs m : cyclotomicLayer rs 1) : SeparableClosure ℚ) =
      ∏ a ∈ Finset.Ico 1 p, (1 - (rs.zeta 1 : SeparableClosure ℚ) ^ a) ^ (a ^ m) := by
  unfold teichmullerProdUnit
  rw [show ((∏ a ∈ (Finset.Ico 1 p).attach, _ : (cyclotomicLayer rs 1)ˣ) : cyclotomicLayer rs 1) =
      ∏ a ∈ (Finset.Ico 1 p).attach, _ from map_prod (Units.coeHom (cyclotomicLayer rs 1)) _ _]
  change (cyclotomicLayer rs 1).val (∏ a ∈ (Finset.Ico 1 p).attach, _) = _
  rw [map_prod (cyclotomicLayer rs 1).val]
  calc ∏ a ∈ (Finset.Ico 1 p).attach, (cyclotomicLayer rs 1).val ((Units.coeHom _)
          ((cyclotomicOneSubUnit rs a.1 _ 1 le_rfl) ^ (a.1 ^ m)))
      = ∏ a ∈ (Finset.Ico 1 p).attach, (1 - (rs.zeta 1 : SeparableClosure ℚ) ^ a.1) ^ (a.1 ^ m) :=
        Finset.prod_congr rfl fun a _ => by
          change (cyclotomicLayer rs 1).val (((cyclotomicOneSubUnit rs a.1 _ 1 le_rfl :
            cyclotomicLayer rs 1) ^ (a.1 ^ m))) = _
          rw [map_pow]; congr 1
    _ = ∏ a ∈ Finset.Ico 1 p, (1 - (rs.zeta 1 : SeparableClosure ℚ) ^ a) ^ (a ^ m) :=
        Finset.prod_attach (Finset.Ico 1 p)
          (fun a => (1 - (rs.zeta 1 : SeparableClosure ℚ) ^ a) ^ (a ^ m))

private noncomputable def cyclotomicCharModP : AbsoluteGaloisGroup ℚ →* (ZMod p)ˣ where
  toFun σ := (isUnit_charScalar (absCyclotomicChar ℚ p) 1 σ).unit.map
    (ZMod.ringEquivCongr (pow_one p)).toRingHom.toMonoidHom
  map_one' := Units.ext (by simp [map_one])
  map_mul' _ _ := Units.ext (by simp [map_mul])

private theorem cyclotomicCharModP_val (σ : AbsoluteGaloisGroup ℚ) :
    ((cyclotomicCharModP (p := p) σ : (ZMod p)ˣ) : ZMod p) =
      ZMod.ringEquivCongr (pow_one p) (charScalar (absCyclotomicChar ℚ p) 1 σ) := by
  simp [cyclotomicCharModP]

private theorem cyclotomicCharModP_surjective :
    Function.Surjective (cyclotomicCharModP (p := p)) := by
  intro u; set a : ℕ := u.val.val
  have ha_pos : 0 < a := by
    by_contra h0; exact u.ne_zero (by
      rw [← ZMod.natCast_zmod_val u.val, show u.val.val = 0 by omega, Nat.cast_zero])
  have hndvd : ¬ p ∣ a := fun hd => not_le_of_gt (ZMod.val_lt u.val) (Nat.le_of_dvd ha_pos hd)
  have hu_padic : IsUnit ((a : ℕ) : ℤ_[p]) := by
    rw [PadicInt.isUnit_iff, PadicInt.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr (by omega))]
    have hval : ((a : ℕ) : ℤ_[p]).valuation = 0 := by
      rw [PadicInt.valuation_natCast, Nat.padicValNat_def]
      exact multiplicity_eq_zero_of_not_dvd hndvd
    rw [hval, Nat.cast_zero, neg_zero, zpow_zero]
  obtain ⟨σ, hσ⟩ := surjective_localCyclotomicCharacter_rat p hu_padic.unit
  refine ⟨absoluteGaloisGroupRestrictEquiv ℚ σ, Units.ext ?_⟩
  rw [cyclotomicCharModP_val, charScalar_apply, absCyclotomicChar_apply,
    ContinuousMulEquiv.symm_apply_apply, hσ, hu_padic.unit_spec, map_natCast, map_natCast]
  exact ZMod.natCast_zmod_val u.val

private theorem cyclotomicCharModP_ker (rs : CyclotomicRootTower ℚ p) :
    (cyclotomicCharModP (p := p)).ker = cyclotomicFixingSubgroup rs 1 := by
  ext σ; rw [MonoidHom.mem_ker]; constructor
  · intro hker
    have h1 : charScalar (absCyclotomicChar ℚ p) 1 σ = 1 :=
      (ZMod.ringEquivCongr (pow_one p)).injective
        (by rw [← cyclotomicCharModP_val, hker, Units.val_one, map_one])
    have hfix : σ (rs.zeta 1 : SeparableClosure ℚ) = (rs.zeta 1 : SeparableClosure ℚ) := by
      have hp : p.Prime := Fact.out; have hgt : 1 < p ^ 1 := by simpa using hp.one_lt
      have _ : NeZero (p ^ 1) := ⟨pow_ne_zero 1 hp.ne_zero⟩
      rw [galois_act_zeta rs 1 σ, h1, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hgt, pow_one]
    have hpow : ∀ k : ℤ, (σ ^ k) (rs.zeta 1 : SeparableClosure ℚ) =
        (rs.zeta 1 : SeparableClosure ℚ) := fun k => by
      induction k with
      | zero => simp
      | succ m ih => rw [zpow_add_one]; change (σ ^ (m : ℤ)) (σ _) = _; rw [hfix]; exact ih
      | pred m ih =>
        rw [zpow_sub_one]; change (σ ^ (-(m : ℤ))) (σ⁻¹ _) = _
        have hinv : σ⁻¹ (rs.zeta 1 : SeparableClosure ℚ) = (rs.zeta 1 : SeparableClosure ℚ) :=
          σ.injective (by change (σ * σ⁻¹) _ = _; rw [mul_inv_cancel]; exact hfix.symm)
        rw [hinv]; exact ih
    intro ⟨x, hx⟩; rw [cyclotomicLayer_def] at hx
    have hle : IntermediateField.adjoin ℚ ({(rs.zeta 1 : SeparableClosure ℚ)} : Set _) ≤
        IntermediateField.fixedField (Subgroup.zpowers σ) := by
      rw [IntermediateField.adjoin_simple_le_iff]
      rintro ⟨g, hg⟩; obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg; exact hpow k
    exact hle hx ⟨σ, Subgroup.mem_zpowers σ⟩
  · intro hmem; exact Units.ext (by
      rw [cyclotomicCharModP_val,
        charScalar_absCyclotomicChar_eq_one_of_mem_cyclotomicFixingSubgroup rs 1 ⟨σ, hmem⟩,
        map_one, Units.val_one])

/-- **Level-$1$ restriction-of-corestriction formula over `ℚ`**:
for any exponent `m : ℕ` satisfying `u ^ (i - 1) = u ^ m` for all `u : (ZMod p)ˣ`, restricting
`souleClassLevel rs i 1 (1 - ζ_p)` to `Gal(ℚˢ / ℚ(ζ_p))` yields the twisted Kummer class of
`∏_{a=1}^{p-1} (1 - ζ_p^a)^{a^m}`. -/
theorem explicitRes1_souleClassLevel_one_sub_rat (rs : CyclotomicRootTower ℚ p) (i : ℤ) (m : ℕ)
    (hm : ∀ u : (ZMod p)ˣ, u ^ (i - 1) = u ^ m) :
    explicitRes1 (AbsoluteGaloisGroup ℚ) (TateTwist (absCyclotomicChar ℚ p) i 1)
        (cyclotomicFixingSubgroup rs 1)
        (souleClassLevel rs i 1 (cyclotomicOneSubUnit rs 1 (Nat.coprime_one_left p) 1 le_rfl)) =
      kummerTwistClass rs i 1 (teichmullerProdUnit rs m) := by
  have hp : p.Prime := Fact.out
  let qEquiv : AbsoluteGaloisGroup ℚ ⧸ cyclotomicFixingSubgroup rs 1 ≃* (ZMod p)ˣ :=
    (QuotientGroup.quotientMulEquivOfEq (cyclotomicCharModP_ker rs).symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective (cyclotomicCharModP (p := p))
        cyclotomicCharModP_surjective)
  let _ : Fintype (AbsoluteGaloisGroup ℚ ⧸ cyclotomicFixingSubgroup rs 1) :=
    Fintype.ofEquiv (ZMod p)ˣ qEquiv.symm.toEquiv
  let eIco : (Finset.Ico 1 p) ≃ (ZMod p)ˣ :=
    { toFun := fun a => Units.mk0 (a.1 : ZMod p) fun h0 => not_le_of_gt (Finset.mem_Ico.mp a.2).2
        (Nat.le_of_dvd (by have := (Finset.mem_Ico.mp a.2).1; omega)
          ((ZMod.natCast_eq_zero_iff a.1 p).mp h0))
      invFun := fun u => ⟨u.val.val, Finset.mem_Ico.mpr ⟨by
        by_contra h0; exact u.ne_zero (by
          rw [← ZMod.natCast_zmod_val u.val, show u.val.val = 0 by omega, Nat.cast_zero]),
        ZMod.val_lt u.val⟩⟩
      left_inv := fun a => Subtype.ext (by
        simpa [ZMod.val_natCast] using Nat.mod_eq_of_lt (Finset.mem_Ico.mp a.2).2)
      right_inv := fun u => Units.ext (by simp) }
  let eTot := eIco.trans qEquiv.symm.toEquiv
  rw [souleClassLevel_def, explicitRes1_explicitCor1 (cyclotomicFixingSubgroup rs 1)
    (isOpen_cyclotomicFixingSubgroup rs 1) Quotient.out Quotient.out_eq]
  unfold teichmullerProdUnit; rw [kummerTwistClass_prod]
  refine (Finset.sum_equiv eTot (fun _ => by simp) fun a _ => ?_).symm
  rw [kummerTwistClass_pow, conjH1Subgroup_kummerTwistClass]
  set τ : AbsoluteGaloisGroup ℚ := Quotient.out (eTot a)
  have hchar_eq : cyclotomicCharModP (p := p) τ = eIco a := by
    have hq_eq : (QuotientGroup.mk τ : AbsoluteGaloisGroup ℚ ⧸ cyclotomicFixingSubgroup rs 1) =
        eTot a := Quotient.out_eq (eTot a)
    change qEquiv (QuotientGroup.mk τ) = eIco a; rw [hq_eq]; exact qEquiv.apply_symm_apply (eIco a)
  have hchar1 : (charScalar (absCyclotomicChar ℚ p) 1 τ).val = a.1 := by
    have h1 : ZMod.ringEquivCongr (pow_one p) (charScalar (absCyclotomicChar ℚ p) 1 τ) =
        (a.1 : ZMod p) := by rw [← cyclotomicCharModP_val, hchar_eq]; rfl
    have hval := congrArg ZMod.val h1
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_Ico.mp a.2).2] at hval
    have hval' : (ZMod.ringEquivCongr (pow_one p)
        (charScalar (absCyclotomicChar ℚ p) 1 τ)).val =
        (charScalar (absCyclotomicChar ℚ p) 1 τ).val := by
      have hlt : (charScalar (absCyclotomicChar ℚ p) 1 τ).val < p := by
        simpa only [pow_one] using ZMod.val_lt (charScalar (absCyclotomicChar ℚ p) 1 τ)
      conv_lhs => rw [← ZMod.natCast_zmod_val (charScalar (absCyclotomicChar ℚ p) 1 τ)]
      rw [map_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    exact hval'.symm.trans hval
  have hunit_eq : Units.map (cyclotomicLayerAut rs 1 τ).toMonoidHom
      (cyclotomicOneSubUnit rs 1 (Nat.coprime_one_left p) 1 le_rfl) =
      cyclotomicOneSubUnit rs a.1 ((hp.coprime_iff_not_dvd.mpr fun hd =>
        not_le_of_gt (Finset.mem_Ico.mp a.2).2
          (Nat.le_of_dvd (by have := (Finset.mem_Ico.mp a.2).1; omega) hd)).symm) 1 le_rfl := by
    apply Units.ext; apply Subtype.ext
    change τ ((cyclotomicOneSubUnit rs 1 (Nat.coprime_one_left p) 1 le_rfl :
      cyclotomicLayer rs 1) : SeparableClosure ℚ) = _
    rw [coe_cyclotomicOneSubUnit, coe_cyclotomicOneSubUnit, pow_one, map_sub, map_one,
      galois_act_zeta rs 1 τ, hchar1]
  rw [hunit_eq]; let c := charScalar (tateTwistChar (absCyclotomicChar ℚ p) (i - 1)) 1 τ
  have hexp_mod : (c.val : ZMod p) = ((a.1 ^ m : ℕ) : ZMod p) := by
    have hpow_zmod : ZMod.ringEquivCongr (pow_one p) c =
        ((eIco a ^ (i - 1) : (ZMod p)ˣ) : ZMod p) := by
      rw [← hchar_eq]
      let φ : ℤ_[p]ˣ →* (ZMod p)ˣ := Units.map ((ZMod.ringEquivCongr (pow_one p)).toRingHom.comp
        (PadicInt.toZModPow 1)).toMonoidHom
      have hφ_eq : φ (absCyclotomicChar ℚ p τ) = cyclotomicCharModP (p := p) τ :=
        Units.ext (by simp [φ, cyclotomicCharModP_val, charScalar_apply])
      have hφ_pow := congrArg Units.val (map_zpow φ (absCyclotomicChar ℚ p τ) (i - 1))
      rw [hφ_eq] at hφ_pow
      change (ZMod.ringEquivCongr (pow_one p)) (PadicInt.toZModPow 1
        (((absCyclotomicChar ℚ p τ) ^ (i - 1) : ℤ_[p]ˣ) : ℤ_[p])) = _ at hφ_pow
      simpa only [c, charScalar_apply, tateTwistChar_apply] using hφ_pow
    rw [hm (eIco a)] at hpow_zmod
    have hval_eq : ZMod.ringEquivCongr (pow_one p) c = (c.val : ZMod p) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val c]
      rw [map_natCast]
    rw [← hval_eq, hpow_zmod]; simp [eIco]
  set x := kummerTwistClass rs i 1 (cyclotomicOneSubUnit rs a.1 _ 1 le_rfl)
  have hpx : p • x = 0 := nsmul_eq_zero_H1 (G := cyclotomicFixingSubgroup rs 1) (fun v => by
    simpa only [pow_one] using
      ZModTwist.pow_nsmul_eq_zero (tateTwistChar (absCyclotomicChar ℚ p) i) 1 v) x
  have hmod : a.1 ^ m % p = c.val % p := by
    have h1 := congrArg ZMod.val hexp_mod
    rw [ZMod.val_natCast, ZMod.val_natCast] at h1; exact h1.symm
  calc (a.1 ^ m) • x = (p * (a.1 ^ m / p) + a.1 ^ m % p) • x := by rw [Nat.div_add_mod]
    _ = (a.1 ^ m % p) • x := by rw [add_smul, mul_comm p, mul_smul, hpx, smul_zero, zero_add]
    _ = (c.val % p) • x := by rw [hmod]
    _ = (p * (c.val / p) + c.val % p) • x := by
      rw [add_smul, mul_comm p, mul_smul, hpx, smul_zero, zero_add]
    _ = c.val • x := by rw [Nat.div_add_mod]

end CyclotomicUnitSystems

/-! ## Section 5: Strict Nonvanishing and Infinite $\mathbb{Z}_p$-Order over $\mathbb{Q}$ -/

section NonvanishingOverRat

variable {p : ℕ} [Fact p.Prime]

/-- For an odd prime `p` and odd `i : ℤ`, `H⁰(G_ℚ, (ℤ/pℤ)(i))` is subsingleton (zero). -/
theorem subsingleton_H0_rat_odd (hp2 : p ≠ 2) (i : ℤ) (hi : Odd i) :
    Subsingleton (H0 (AbsoluteGaloisGroup ℚ) (TateTwist (absCyclotomicChar ℚ p) i 1)) := by
  have hp : p.Prime := Fact.out; apply subsingleton_H0_tateTwist_one_of_exists_ne_one
  obtain ⟨c, hc⟩ := exists_complexConj_rat p; refine ⟨c, ?_⟩; obtain ⟨k, rfl⟩ := hi
  have hsq : (-1 : ℤ_[p]ˣ) ^ (2 : ℤ) = 1 := by change (-1 : ℤ_[p]ˣ) ^ (2 : ℕ) = 1; simp [sq]
  rw [tateTwistChar_apply, hc, show ((-1 : ℤ_[p]ˣ) ^ (2 * k + 1) : ℤ_[p]ˣ) = -1 by
    rw [zpow_add_one, zpow_mul, hsq, one_zpow, one_mul],
    Units.val_neg, Units.val_one, map_neg, map_one]
  intro h
  have h' : (-1 : ZMod p) = 1 := by
    simpa [map_neg, map_one] using congrArg (ZMod.ringEquivCongr (pow_one p)) h
  have h20 : ((2 : ℕ) : ZMod p) = 0 := by
    have : (1 : ZMod p) + 1 = 0 := by linear_combination -h'
    simpa [one_add_one_eq_two] using this
  have hle := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp h20)
  have hge := hp.two_le; omega

/-- For an odd prime `p` and odd `i : ℤ`, `H¹_cont(G_ℚ, ℤ_p(i))` is `ℤ_p`-torsion-free. -/
theorem noZeroSMulDivisors_continuousH1ZpTwist_rat_odd (hp2 : p ≠ 2) (i : ℤ) (hi : Odd i) :
    NoZeroSMulDivisors ℤ_[p]
      (ContinuousH1ZpTwist (AbsoluteGaloisGroup ℚ) (absCyclotomicChar ℚ p) i) := by
  have _ := subsingleton_H0_rat_odd hp2 i hi
  exact noZeroSMulDivisors_continuousH1ZpTwist_of_subsingleton_H0 (absCyclotomicChar ℚ p) i

/-- In `SeparableClosure ℚ`, `∏_{a=1}^{p-1} (1 - ζ_p^a) = p`. -/
theorem prod_one_sub_zeta_eq_prime (rs : CyclotomicRootTower ℚ p) :
    ∏ a ∈ Finset.Ico 1 p, (1 - (rs.zeta 1 : SeparableClosure ℚ) ^ a) =
      (p : SeparableClosure ℚ) := by
  classical
  have hp : p.Prime := Fact.out
  have hζ : IsPrimitiveRoot (rs.zeta 1 : SeparableClosure ℚ) p := by
    simpa only [pow_one] using zeta_isPrimitiveRoot_sepClosure rs 1
  have heval := congrArg (Polynomial.eval (1 : SeparableClosure ℚ))
    (Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hζ)
  rw [Polynomial.eval_one_cyclotomic_prime, Polynomial.eval_prod] at heval
  have hroots : primitiveRoots p (SeparableClosure ℚ) =
      (Finset.Ico 1 p).image (fun a => (rs.zeta 1 : SeparableClosure ℚ) ^ a) := by
    ext μ; rw [mem_primitiveRoots hp.pos, Finset.mem_image]; constructor
    · intro hμ; obtain ⟨a, ha_lt, ha_eq⟩ := hζ.eq_pow_of_pow_eq_one hμ.pow_eq_one
      refine ⟨a, Finset.mem_Ico.mpr ⟨?_, ha_lt⟩, ha_eq⟩
      by_contra h0; rw [show a = 0 by omega, pow_zero] at ha_eq
      exact hμ.ne_one hp.one_lt ha_eq.symm
    · rintro ⟨a, ha, rfl⟩; have ha' := Finset.mem_Ico.mp ha
      exact hζ.pow_of_coprime a ((hp.coprime_iff_not_dvd.mpr fun hd =>
        not_le_of_gt ha'.2 (Nat.le_of_dvd (by omega) hd)).symm)
  rw [hroots, Finset.prod_image fun a ha b hb hab =>
      hζ.pow_inj (Finset.mem_Ico.mp ha).2 (Finset.mem_Ico.mp hb).2 hab] at heval
  simpa only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] using heval.symm

/-- `p` is not a `p`-th power in `(cyclotomicLayer rs 1)ˣ`. -/
theorem prime_not_pow_p_in_cyclotomicLayer (rs : CyclotomicRootTower ℚ p) :
    ¬ ∃ v : (cyclotomicLayer rs 1)ˣ,
      ((v : cyclotomicLayer rs 1) : SeparableClosure ℚ) ^ p = (p : SeparableClosure ℚ) := by
  have hp : p.Prime := Fact.out; rintro ⟨v, hv⟩
  have hζ : IsPrimitiveRoot (rs.zeta 1 : SeparableClosure ℚ) p := by
    simpa only [pow_one] using zeta_isPrimitiveRoot_sepClosure rs 1
  have hfin : Module.finrank ℚ (cyclotomicLayer rs 1) = p - 1 := by
    have h1 := finrank_rat_adjoin_primitiveRoot hp.pos hζ; rw [Nat.totient_prime hp] at h1
    rw [LinearEquiv.finrank_eq
      (IntermediateField.equivOfEq (cyclotomicLayer_def rs 1)).toLinearEquiv, h1]
  have hnorm := congrArg (Algebra.norm ℚ)
    (Subtype.ext (by simpa [SubmonoidClass.coe_pow] using hv) :
      (v : cyclotomicLayer rs 1) ^ p = algebraMap ℚ (cyclotomicLayer rs 1) (p : ℚ))
  rw [map_pow, Algebra.norm_algebraMap, hfin] at hnorm
  have hval := congrArg (padicValRat p) hnorm
  rw [padicValRat.pow, padicValRat.pow, padicValRat.self hp.one_lt, mul_one] at hval
  have hdvd : p ∣ (p - 1) := Int.ofNat_dvd.mp
    ⟨padicValRat p (Algebra.norm ℚ (v : cyclotomicLayer rs 1)), by linarith⟩
  have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hdvd; have := hp.two_le; omega

/-- **Case A strict nonvanishing at level `1`**: when `(p - 1 : ℤ) ∣ (i - 1)`,
`souleClassLevel rs i 1 (1 - ζ_p) ≠ 0`. -/
theorem souleClassLevel_one_sub_ne_zero_of_dvd (rs : CyclotomicRootTower ℚ p) (i : ℤ)
    (hdvd : ((p - 1 : ℕ) : ℤ) ∣ (i - 1)) :
    souleClassLevel rs i 1 (cyclotomicOneSubUnit rs 1 (Nat.coprime_one_left p) 1 le_rfl) ≠ 0 := by
  have hp : p.Prime := Fact.out; intro hzero
  have hres0 : explicitRes1 (AbsoluteGaloisGroup ℚ) (TateTwist (absCyclotomicChar ℚ p) i 1)
      (cyclotomicFixingSubgroup rs 1)
      (souleClassLevel rs i 1 (cyclotomicOneSubUnit rs 1 (Nat.coprime_one_left p) 1 le_rfl)) =
      0 := by rw [hzero, map_zero]
  have hm : ∀ u : (ZMod p)ˣ, u ^ (i - 1) = u ^ (0 : ℕ) := fun u => by
    obtain ⟨k, hk⟩ := hdvd
    rw [hk, zpow_mul, zpow_natCast, pow_zero,
      show p - 1 = Fintype.card (ZMod p)ˣ by rw [ZMod.card_units_eq_totient, Nat.totient_prime hp],
      pow_card_eq_one, one_zpow]
  rw [explicitRes1_souleClassLevel_one_sub_rat rs i 0 hm, kummerTwistClass_eq_zero_iff] at hres0
  obtain ⟨v, hv⟩ := hres0; apply prime_not_pow_p_in_cyclotomicLayer rs; refine ⟨v, ?_⟩
  have hcoe := congrArg (fun x : (cyclotomicLayer rs 1)ˣ =>
    ((x : cyclotomicLayer rs 1) : SeparableClosure ℚ)) hv
  rw [pow_one, Units.val_pow_eq_pow_val, SubmonoidClass.coe_pow, coe_teichmullerProdUnit] at hcoe
  simpa only [pow_zero, pow_one, prod_one_sub_zeta_eq_prime rs] using hcoe

/-- **Case A strict nonvanishing and infinite `ℤ_p`-order of `souleElement`**: for odd prime `p`
and `i : ℤ` with `(p - 1) ∣ (i - 1)`, the Soulé element of `cyclotomicOneSubUnitSystem rs 1`
is strictly nonzero and has infinite `ℤ_p`-order. -/
theorem souleElement_cyclotomicOneSub_infinite_order_of_dvd (hp2 : p ≠ 2)
    (rs : CyclotomicRootTower ℚ p) (i : ℤ) (hdvd : ((p - 1 : ℕ) : ℤ) ∣ (i - 1)) :
    let s := souleElement rs i (cyclotomicOneSubUnitSystem rs 1 (Nat.coprime_one_left p))
    s ≠ 0 ∧ ∀ a : ℤ_[p], a ≠ 0 → a • s ≠ 0 := by
  have hp : p.Prime := Fact.out
  have hi : Odd i := by
    obtain ⟨k, hk⟩ := hdvd; obtain ⟨r, hr⟩ := Nat.Odd.sub_odd (hp.odd_of_ne_two hp2) odd_one
    refine ⟨r * k, ?_⟩; have hr' : ((p - 1 : ℕ) : ℤ) = 2 * (r : ℤ) := by omega
    rw [hr'] at hk; linarith
  have hs_ne :
      souleElement rs i (cyclotomicOneSubUnitSystem rs 1 (Nat.coprime_one_left p)) ≠ 0 := by
    intro h0; have h1 := congrArg (fun x => x.level 1) h0
    rw [ContinuousH1ZpTwist.level_zero, souleElement_level _ _ _ 1 le_rfl] at h1
    exact souleClassLevel_one_sub_ne_zero_of_dvd rs i hdvd h1
  refine ⟨hs_ne, fun a ha hsmul => ?_⟩
  have _ := noZeroSMulDivisors_continuousH1ZpTwist_rat_odd hp2 i hi
  exact (smul_eq_zero.mp hsmul).elim ha hs_ne

private noncomputable def adjoinZetaOnePowerBasis (rs : CyclotomicRootTower ℚ p) :
    PowerBasis ℚ (IntermediateField.adjoin ℚ
      ({(rs.zeta 1 : SeparableClosure ℚ)} : Set (SeparableClosure ℚ))) :=
  IntermediateField.adjoin.powerBasis
    (Algebra.IsIntegral.isIntegral (rs.zeta 1 : SeparableClosure ℚ))

private theorem minpoly_adjoinZetaOne_eq_cyclotomic (rs : CyclotomicRootTower ℚ p) :
    minpoly ℚ (adjoinZetaOnePowerBasis rs).gen = Polynomial.cyclotomic p ℚ := by
  have hp : p.Prime := Fact.out
  have hζ₁_sep : IsPrimitiveRoot (rs.zeta 1 : SeparableClosure ℚ) p := by
    simpa only [pow_one] using zeta_isPrimitiveRoot_sepClosure rs 1
  have hgen_prim : IsPrimitiveRoot (adjoinZetaOnePowerBasis rs).gen p :=
    (IsPrimitiveRoot.map_iff_of_injective (IntermediateField.adjoin ℚ
      ({(rs.zeta 1 : SeparableClosure ℚ)} : Set _)).val.injective).mp hζ₁_sep
  exact (hgen_prim.minpoly_eq_cyclotomic_of_irreducible
    (Polynomial.cyclotomic.irreducible_rat hp.pos)).symm

/-- Canonical `ℚ`-algebra isomorphism `cyclotomicLayer rs 1 ≃ₐ[ℚ] CyclotomicField p ℚ`
sending `rs.zeta 1` to a primitive `p`-th root of unity in `CyclotomicField p ℚ`. -/
noncomputable def cyclotomicLayerOneEquivCyclotomicField (rs : CyclotomicRootTower ℚ p) :
    cyclotomicLayer rs 1 ≃ₐ[ℚ] CyclotomicField p ℚ :=
  have hp : p.Prime := Fact.out; have _ : NeZero p := ⟨hp.ne_zero⟩
  have _ : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  have hspec := IsCyclotomicExtension.zeta_spec p ℚ (CyclotomicField p ℚ)
  (IntermediateField.equivOfEq (cyclotomicLayer_def rs 1)).trans
    ((adjoinZetaOnePowerBasis rs).equivOfMinpoly (hspec.powerBasis ℚ)
      ((minpoly_adjoinZetaOne_eq_cyclotomic rs).trans
        (hspec.minpoly_eq_cyclotomic_of_irreducible
          (Polynomial.cyclotomic.irreducible_rat hp.pos))))

theorem cyclotomicLayerOneEquivCyclotomicField_zeta (rs : CyclotomicRootTower ℚ p) :
    IsPrimitiveRoot (cyclotomicLayerOneEquivCyclotomicField rs
      ⟨(rs.zeta 1 : SeparableClosure ℚ), zeta_mem_cyclotomicLayer rs 1⟩) p := by
  have hp : p.Prime := Fact.out; have _ : NeZero p := ⟨hp.ne_zero⟩
  have _ : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  have heq : cyclotomicLayerOneEquivCyclotomicField rs
      ⟨(rs.zeta 1 : SeparableClosure ℚ), zeta_mem_cyclotomicLayer rs 1⟩ =
      IsCyclotomicExtension.zeta p ℚ (CyclotomicField p ℚ) := by
    unfold cyclotomicLayerOneEquivCyclotomicField
    rw [AlgEquiv.trans_apply]; exact PowerBasis.equivOfMinpoly_gen _ _ _
  rw [heq]; exact IsCyclotomicExtension.zeta_spec p ℚ (CyclotomicField p ℚ)

/-- **Case B strict nonvanishing at level `1`**: for an odd prime `p`, even `2 ≤ k ≤ p - 3`
satisfying `(p - 1) ∣ (k + i - 1)` and `bernoulliDivModP p k ≠ 0`,
`souleClassLevel rs i 1 (1 - ζ_p) ≠ 0`. -/
theorem souleClassLevel_one_sub_ne_zero_of_bernoulli (hp2 : p ≠ 2)
    (rs : CyclotomicRootTower ℚ p) (i : ℤ) {k : ℕ} (hk2 : 2 ≤ k) (hkp : k ≤ p - 3)
    (hcong : ((p - 1 : ℕ) : ℤ) ∣ ((k : ℤ) + (i - 1))) (hB : bernoulliDivModP p k ≠ 0) :
    souleClassLevel rs i 1 (cyclotomicOneSubUnit rs 1 (Nat.coprime_one_left p) 1 le_rfl) ≠ 0 := by
  have hp : p.Prime := Fact.out; intro hzero
  have hres0 : explicitRes1 (AbsoluteGaloisGroup ℚ) (TateTwist (absCyclotomicChar ℚ p) i 1)
      (cyclotomicFixingSubgroup rs 1)
      (souleClassLevel rs i 1 (cyclotomicOneSubUnit rs 1 (Nat.coprime_one_left p) 1 le_rfl)) =
      0 := by rw [hzero, map_zero]
  have hm : ∀ u : (ZMod p)ˣ, u ^ (i - 1) = u ^ (p - 1 - k) := fun u => by
    obtain ⟨q, hq⟩ := hcong
    have hup : u ^ (p - 1) = 1 := by
      rw [show p - 1 = Fintype.card (ZMod p)ˣ by
        rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]]
      exact pow_card_eq_one
    have hsub : ((p - 1 - k : ℕ) : ℤ) = ((p - 1 : ℕ) : ℤ) - (k : ℤ) := by omega
    have hexp : i - 1 = ((p - 1 - k : ℕ) : ℤ) + ((p - 1 : ℕ) : ℤ) * (q - 1) := by linarith
    rw [hexp, zpow_add, zpow_natCast, zpow_mul, zpow_natCast, hup, one_zpow, mul_one]
  rw [explicitRes1_souleClassLevel_one_sub_rat rs i (p - 1 - k) hm,
    kummerTwistClass_eq_zero_iff] at hres0
  obtain ⟨v, hv⟩ := hres0
  let e := cyclotomicLayerOneEquivCyclotomicField rs
  let ζ₀ : CyclotomicField p ℚ :=
    e ⟨(rs.zeta 1 : SeparableClosure ℚ), zeta_mem_cyclotomicLayer rs 1⟩
  have hζ₀ : IsPrimitiveRoot ζ₀ p := cyclotomicLayerOneEquivCyclotomicField_zeta rs
  let ζ_ring : 𝓞 (CyclotomicField p ℚ) := ⟨ζ₀, hζ₀.isIntegral hp.pos⟩
  have hζ_ring : IsPrimitiveRoot ζ_ring p :=
    (IsPrimitiveRoot.map_iff_of_injective
      (NumberField.RingOfIntegers.coe_injective (K := CyclotomicField p ℚ))).mp hζ₀
  apply prod_one_sub_pow_teichmuller_not_pow_p p hp2 hk2 hkp hB ζ_ring hζ_ring
  refine ⟨e (v : cyclotomicLayer rs 1), ?_⟩
  have hv' : (v : cyclotomicLayer rs 1) ^ p = (teichmullerProdUnit rs (p - 1 - k) :
      cyclotomicLayer rs 1) := by
    simpa only [pow_one, Units.val_pow_eq_pow_val] using congrArg Units.val hv
  have hmap := congrArg e hv'; rw [map_pow] at hmap; rw [hmap]
  have hprod_eq : (teichmullerProdUnit rs (p - 1 - k) : cyclotomicLayer rs 1) =
      ∏ a ∈ Finset.Ico 1 p, ((1 : cyclotomicLayer rs 1) -
        ⟨(rs.zeta 1 : SeparableClosure ℚ), zeta_mem_cyclotomicLayer rs 1⟩ ^ a) ^
          (a ^ (p - 1 - k)) := by
    apply Subtype.ext; rw [coe_teichmullerProdUnit]
    change _ = (cyclotomicLayer rs 1).val (∏ a ∈ Finset.Ico 1 p, _)
    rw [map_prod (cyclotomicLayer rs 1).val]
    exact Finset.prod_congr rfl fun a _ => by simp only [map_pow, map_sub, map_one]; rfl
  rw [hprod_eq, map_prod]
  exact Finset.prod_congr rfl fun a _ => by simp only [map_pow, map_sub, map_one, ζ_ring, ζ₀]; rfl

/-- **Case B strict nonvanishing and infinite `ℤ_p`-order of `souleElement`**: for an odd prime
`p`, odd `i : ℤ`, even `2 ≤ k ≤ p - 3` with `(p - 1) ∣ (k + i - 1)` and
`bernoulliDivModP p k ≠ 0`, the Soulé element of `cyclotomicOneSubUnitSystem rs 1` is strictly
nonzero and has infinite `ℤ_p`-order in `H¹_cont(G_ℚ, ℤ_p(i))`. -/
theorem souleElement_cyclotomicOneSub_infinite_order_of_bernoulli (hp2 : p ≠ 2)
    (rs : CyclotomicRootTower ℚ p) {i : ℤ} (hi : Odd i) {k : ℕ} (hk2 : 2 ≤ k) (hkp : k ≤ p - 3)
    (hcong : ((p - 1 : ℕ) : ℤ) ∣ ((k : ℤ) + (i - 1))) (hB : bernoulliDivModP p k ≠ 0) :
    let s := souleElement rs i (cyclotomicOneSubUnitSystem rs 1 (Nat.coprime_one_left p))
    s ≠ 0 ∧ ∀ a : ℤ_[p], a ≠ 0 → a • s ≠ 0 := by
  have hs_ne :
      souleElement rs i (cyclotomicOneSubUnitSystem rs 1 (Nat.coprime_one_left p)) ≠ 0 := by
    intro h0; have h1 := congrArg (fun x => x.level 1) h0
    rw [ContinuousH1ZpTwist.level_zero, souleElement_level _ _ _ 1 le_rfl] at h1
    exact souleClassLevel_one_sub_ne_zero_of_bernoulli hp2 rs i hk2 hkp hcong hB h1
  refine ⟨hs_ne, fun a ha hsmul => ?_⟩
  have _ := noZeroSMulDivisors_continuousH1ZpTwist_rat_odd hp2 i hi
  exact (smul_eq_zero.mp hsmul).elim ha hs_ne

/-- Concrete unconditional witness (Case A): at `p = 3`, `i = 3`, there exists a compatible root
system `rs` over `ℚ` whose cyclotomic Soulé element has infinite `ℤ_3`-order. -/
theorem witness_cyclotomicGaloisDescent_p3_i3 :
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    ∃ rs : CyclotomicRootTower ℚ 3,
      let s := souleElement rs 3 (cyclotomicOneSubUnitSystem rs 1 (Nat.coprime_one_left 3))
      s ≠ 0 ∧ ∀ a : ℤ_[3], a ≠ 0 → a • s ≠ 0 := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨rs⟩ := CyclotomicRootTower.exists ℚ 3
  exact ⟨rs, souleElement_cyclotomicOneSub_infinite_order_of_dvd (by decide) rs 3 ⟨1, by norm_num⟩⟩

/-- Concrete unconditional witness (Case B): at `p = 5`, `i = 3` (`k = 2`, `B_2/2 ≡ 3 ≠ 0 (mod 5)`),
there exists a compatible root system `rs` over `ℚ` whose cyclotomic Soulé element has infinite
`ℤ_5`-order, while its symmetrized real cyclotomic Soulé element at even weight `i = 2` vanishes. -/
theorem witness_cyclotomicGaloisDescent_p5_i3 :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    ∃ rs : CyclotomicRootTower ℚ 5,
      (let s := souleElement rs 3 (cyclotomicOneSubUnitSystem rs 1 (Nat.coprime_one_left 5));
        s ≠ 0 ∧ ∀ a : ℤ_[5], a ≠ 0 → a • s ≠ 0) ∧
      souleElement rs 2 (realCyclotomicUnitSystem rs 1 (Nat.coprime_one_left 5)) = 0 := by
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨rs⟩ := CyclotomicRootTower.exists ℚ 5
  have hB : bernoulliDivModP 5 2 ≠ 0 := by
    rw [witness_bernoulliDivModP_p5_k2.1]
    intro h0; have hv := congrArg ZMod.val h0
    have h3 : (3 : ZMod 5).val = 3 := rfl
    have h0v : (0 : ZMod 5).val = 0 := rfl
    rw [h3, h0v] at hv; omega
  exact ⟨rs,
    souleElement_cyclotomicOneSub_infinite_order_of_bernoulli (by decide) rs ⟨1, by norm_num⟩
      (k := 2) (by decide) (by decide) ⟨1, by norm_num⟩ hB,
    souleElement_realCyclotomicUnitSystem_eq_zero_of_even (by decide) rs ⟨1, by norm_num⟩ 1
      (Nat.coprime_one_left 5)⟩

end NonvanishingOverRat

end NumberField.CyclotomicSoule
