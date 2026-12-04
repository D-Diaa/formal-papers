/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.FontaineIwasawa.FilteredPhiN
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.Fixed
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.FieldTheory.Galois.IsGaloisGroup
public import Mathlib.RepresentationTheory.Invariants

import Mathlib.Data.Rat.Lemmas
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FinCases

/-!
# Speiser's Semilinear Galois Descent and Crystalline Admissibility of Unramified Representations

Under standard Lean axioms, this module establishes Speiser's semilinear Galois descent theorem for
finite Galois period extensions together with Fontaine's inertia factorization, crystalline
admissibility, and Frobenius-fixed recovery for unramified Galois representations (following J.-M.
Fontaine and B. Perrin-Riou, *Autour des conjectures de Bloch et Kato*, Proc. Symp. Pure Math. 55,
Part 1, 1994, §I.1–I.2, and S. Bloch and K. Kato, *L-functions and Tamagawa numbers of motives*,
Grothendieck Festschrift Vol. I, 1990, §1–3):

1. **Artin Galois structure, Dedekind dual trace weights, and Speiser's semilinear Galois descent**:
   `periodFixedSubfieldEquiv`, Artin's isomorphism `periodGaloisMulEquiv` ($G \simeq \mathrm{Gal}(L
   / L^G)$) and $[L : L^G] = |G|$, Dedekind weights `exists_dedekind_trace_weights`, trace
   `periodTrace`, comparison isomorphism `speiserComparisonEquiv`, finite-Galois $L$-admissibility
   `isPeriodAdmissible_of_finiteGalois`, and `finrank_fontaineDieudonne_of_isGaloisGroup`.
2. **Inertia factorization, crystalline admissibility, and Frobenius invariants**:
   `IsUnramifiedRep`, `unramifiedQuotientRep`, residual $(G_K / I_K)$-action on
   $B_{\mathrm{cris}}^{I_K}$, `fontaineDieudonne_eq_unramifiedQuotient`, crystalline admissibility
   `isPeriodAdmissible_of_unramified_galois_factor` over finite Galois subextensions $L \subseteq
   B_{\mathrm{cris}}^{I_K}$, and `dcrisFrobeniusFixedEquiv` ($D_{\mathrm{cris}}(V)^{\varphi = 1}
   \simeq_F V^{G_K}$) when $L^{\varphi = 1} = F$.
3. **Concrete unconditional quadratic witness and ramified sharpness counterexample**: rational
   quadratic field `QuadRatSqrtTwo` ($\mathbb{Q}(\sqrt{2})$) with faithful action of
   $\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$, $2$-dimensional `quadSwapRep` instantiating
   `nonvacuity_unramifiedGaloisDescent`, `not_admissible_over_unramified_period_of_ramified`, and
   `not_isPeriodAdmissible_quadRamifiedRep`.

## Main declarations

* `FontaineTheory.UnramifiedGaloisDescent.periodFixedSubfieldEquiv`,
  `FontaineTheory.UnramifiedGaloisDescent.periodGaloisMulEquiv`,
  `FontaineTheory.UnramifiedGaloisDescent.periodTrace`,
  `FontaineTheory.UnramifiedGaloisDescent.exists_dedekind_trace_weights`,
  `FontaineTheory.UnramifiedGaloisDescent.bijective_fontaineComparisonMap_of_finiteGalois`,
  `FontaineTheory.UnramifiedGaloisDescent.speiserComparisonEquiv`,
  `FontaineTheory.UnramifiedGaloisDescent.isPeriodAdmissible_of_finiteGalois`,
  `FontaineTheory.UnramifiedGaloisDescent.finrank_fontaineDieudonne_of_isGaloisGroup`.
* `FontaineTheory.UnramifiedGaloisDescent.IsUnramifiedRep`,
  `FontaineTheory.UnramifiedGaloisDescent.unramifiedQuotientRep`,
  `FontaineTheory.UnramifiedGaloisDescent.fontaineDieudonne_eq_unramifiedQuotient`,
  `FontaineTheory.UnramifiedGaloisDescent.finrank_fontaineDieudonne_eq_unramifiedQuotient`,
  `FontaineTheory.UnramifiedGaloisDescent.isPeriodAdmissible_of_unramified_galois_factor`,
  `FontaineTheory.UnramifiedGaloisDescent.fontaineDieudonne_eq_galoisFactor`,
  `FontaineTheory.UnramifiedGaloisDescent.dcrisFrobeniusFixed`,
  `FontaineTheory.UnramifiedGaloisDescent.dcrisFrobeniusFixedEquiv`,
  `FontaineTheory.UnramifiedGaloisDescent.finrank_dcrisFrobeniusFixed_eq_invariants`.
* `FontaineTheory.UnramifiedGaloisDescent.QuadRatSqrtTwo`,
  `FontaineTheory.UnramifiedGaloisDescent.quadSwapRep`,
  `FontaineTheory.UnramifiedGaloisDescent.nonvacuity_unramifiedGaloisDescent`,
  `FontaineTheory.UnramifiedGaloisDescent.isUnramifiedRep_of_admissible_unramified_period`,
  `FontaineTheory.UnramifiedGaloisDescent.not_admissible_over_unramified_period_of_ramified`,
  `FontaineTheory.UnramifiedGaloisDescent.quadRamifiedRep`,
  `FontaineTheory.UnramifiedGaloisDescent.not_isPeriodAdmissible_quadRamifiedRep`.

## Source correspondence

Corresponds to `UnramifiedGaloisDescent.tex` (`\label{sec:ft-unramified-galois-descent}`):
- `\label{def:ft-period-galois-trace}`: `periodFixedSubfieldEquiv`, `coe_periodFixedSubfieldEquiv`,
  `periodGaloisHom`, `periodGaloisHom_apply`, `periodGaloisMulEquiv`, `periodGaloisMulEquiv_apply`,
  `instIsScalarTowerPeriodFixedFieldTensor`, `periodTraceSum`, `periodTraceSum_def`, `periodTrace`,
  `coe_periodTrace_apply`.
- `\label{thm:ft-speiser-galois-descent}`: `finiteDimensional_periodFixedField`,
  `isGalois_periodFixedField`, `finrank_periodFixedField_eq_card`, `periodDiagLin_one`,
  `periodDiagLin_mul`, `periodTraceSum_mem_fontaineDieudonne`, `linearIndependent_smul_of_faithful`,
  `exists_dedekind_trace_weights`, `surjective_fontaineComparisonMap_of_finiteGalois`,
  `bijective_fontaineComparisonMap_of_finiteGalois`, `speiserComparisonEquiv`,
  `speiserComparisonEquiv_tmul`, `isPeriodAdmissible_of_finiteGalois`,
  `finrank_fontaineDieudonne_of_isGaloisGroup`.
- `\label{def:ft-unramified-rep-quotient}`: `IsUnramifiedRep`, `isUnramifiedRep_def`,
  `isUnramifiedRep_iff`, `unramifiedQuotientRep`, `unramifiedQuotientRep_mk`,
  `instMulSemiringActionGroupPeriodFixedField`, `instSMulCommClassGroupPeriodFixedField`,
  `coe_smul_groupPeriodFixedField`, `instMulSemiringActionQuotientPeriodFixedField`,
  `instSMulCommClassQuotientPeriodFixedField`, `coe_smul_quotientPeriodFixedField`,
  `unramifiedTensorEmbed`, `unramifiedTensorEmbed_tmul`, `periodTensorFrobenius`,
  `periodTensorFrobenius_tmul`, `dcrisFrobeniusLin`, `coe_dcrisFrobeniusLin_apply`,
  `dcrisFrobeniusFixed`, `mem_dcrisFrobeniusFixed_iff`, `invariantsToDcrisFrobeniusFixed`,
  `coe_invariantsToDcrisFrobeniusFixed_apply`.
- `\label{thm:ft-unramified-crystalline-admissibility}`: `isUnramifiedRep_iff_le_ker`,
  `isUnramifiedRep_trivial`, `isUnramifiedRep_of_unramified_galois_factor`,
  `unramifiedFixedFieldEquiv`, `coe_unramifiedFixedFieldEquiv`, `injective_unramifiedTensorEmbed`,
  `fontaineDieudonne_eq_unramifiedQuotient`, `finrank_fontaineDieudonne_eq_unramifiedQuotient`,
  `isPeriodAdmissible_of_unramified_galois_factor`, `fontaineDieudonne_eq_galoisFactor`,
  `injective_invariantsToDcrisFrobeniusFixed`, `surjective_invariantsToDcrisFrobeniusFixed`,
  `dcrisFrobeniusFixedEquiv`, `dcrisFrobeniusFixedEquiv_symm_apply`,
  `finrank_dcrisFrobeniusFixed_eq_invariants`.
- `\label{def:ft-quadratic-witness-carriers}`: `QuadRatSqrtTwo`, `instFieldQuadRatSqrtTwo`,
  `instAlgebraRatQuadRatSqrtTwo`, `quadZModTwoEquiv`,
  `instMulSemiringActionZModTwoQuadRatSqrtTwo`, `instSMulCommClassZModTwoRatQuadRatSqrtTwo`,
  `instFaithfulSMulZModTwoQuadRatSqrtTwo`, `quadSwapRep`, `quadSwapRep_apply`,
  `quadInertiaSubgroup`, `instNormalQuadInertiaSubgroup`,
  `instMulSemiringActionProdQuadRatSqrtTwo`, `instSMulCommClassProdRatQuadRatSqrtTwo`,
  `quadRamifiedRep`, `quadRamifiedRep_apply`.
- `\label{thm:ft-nonvacuity-and-ramified-sharpness}`: `not_isSquare_two_rat`, `quadSwapRep_ne_one`,
  `nonvacuity_unramifiedGaloisDescent`, `isUnramifiedRep_of_admissible_unramified_period`,
  `not_admissible_over_unramified_period_of_ramified`, `not_isUnramifiedRep_quadRamifiedRep`,
  `not_isPeriodAdmissible_quadRamifiedRep`.

-/

public section

open scoped TensorProduct

namespace PaperLib.FontaineTheory.UnramifiedGaloisDescent

private noncomputable def basisOfSemilinearEquiv {K₁ K₂ M₁ M₂ : Type*} [Field K₁] [Field K₂]
    [AddCommGroup M₁] [Module K₁ M₁] [FiniteDimensional K₁ M₁] [AddCommGroup M₂] [Module K₂ M₂]
    (σ : K₁ ≃+* K₂) (e : M₁ ≃ₛₗ[σ.toRingHom] M₂) :
    Module.Basis (Fin (Module.finrank K₁ M₁)) K₂ M₂ := by
  let b₁ := Module.finBasis K₁ M₁
  have hli : LinearIndependent K₂ (fun i ↦ e (b₁ i)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hsum : e (∑ j, (σ.symm (c j)) • b₁ j) = 0 := by
      rw [map_sum]
      refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) hc
      rw [e.map_smulₛₗ]
      change (σ (σ.symm (c j))) • e (b₁ j) = c j • e (b₁ j)
      rw [σ.apply_symm_apply]
    have h0 := Fintype.linearIndependent_iff.mp b₁.linearIndependent (fun j ↦ σ.symm (c j))
      (e.injective (hsum.trans (map_zero e).symm)) i
    exact σ.symm.injective (h0.trans (map_zero σ.symm).symm)
  have hsp : ⊤ ≤ Submodule.span K₂ (Set.range fun i ↦ e (b₁ i)) := by
    intro y _
    have hy : y = ∑ j, (σ (b₁.repr (e.symm y) j)) • e (b₁ j) := by
      conv_lhs => rw [← e.apply_symm_apply y, ← b₁.sum_repr (e.symm y), map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ e.map_smulₛₗ _ _
    rw [hy]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  exact Module.Basis.mk hli hsp

private lemma finrank_eq_of_semilinearEquiv {K₁ K₂ M₁ M₂ : Type*} [Field K₁] [Field K₂]
    [AddCommGroup M₁] [Module K₁ M₁] [AddCommGroup M₂] [Module K₂ M₂]
    (σ : K₁ ≃+* K₂) (e : M₁ ≃ₛₗ[σ.toRingHom] M₂) :
    Module.finrank K₁ M₁ = Module.finrank K₂ M₂ := by
  by_cases hfin₁ : FiniteDimensional K₁ M₁
  · let b₂ := basisOfSemilinearEquiv σ e
    have _ : FiniteDimensional K₂ M₂ := Module.Finite.of_basis b₂
    rw [Module.finrank_eq_card_basis b₂, Fintype.card_fin]
  · have hfin₂ : ¬ FiniteDimensional K₂ M₂ := fun hf₂ ↦
      hfin₁ (Module.Finite.of_basis (basisOfSemilinearEquiv σ.symm e.symm))
    rw [Module.finrank_of_not_finite hfin₁, Module.finrank_of_not_finite hfin₂]

/-! ### 1. Speiser's semilinear Galois descent and finite Galois admissibility -/

section SpeiserGaloisDescent
variable (G F L : Type*) [Group G] [Field F] [Field L] [Algebra F L]
  [MulSemiringAction G L] [SMulCommClass G F L]

/-- Canonical ring isomorphism `PadicHodge.periodFixedField G F L ≃+* FixedPoints.subfield G L`. -/
@[expose] def periodFixedSubfieldEquiv :
    PadicHodge.periodFixedField G F L ≃+* FixedPoints.subfield G L :=
  { toFun x := ⟨x.1, fun g ↦ (PadicHodge.mem_periodFixedField_iff G F L).mp x.2 g⟩
    invFun x := ⟨x.1, (PadicHodge.mem_periodFixedField_iff G F L).mpr x.2⟩
    left_inv _ := Subtype.ext rfl, right_inv _ := Subtype.ext rfl
    map_mul' _ _ := Subtype.ext rfl, map_add' _ _ := Subtype.ext rfl }

@[simp, grind =]
theorem coe_periodFixedSubfieldEquiv (x : PadicHodge.periodFixedField G F L) :
    ((periodFixedSubfieldEquiv G F L x : FixedPoints.subfield G L) : L) = (x : L) := rfl

/-- Canonical group homomorphism $G \to \mathrm{Gal}(L / L^G)$ via $g \mapsto (x \mapsto g x)$. -/
@[expose] def periodGaloisHom : G →* Gal(L / PadicHodge.periodFixedField G F L) where
  toFun g := { MulSemiringAction.toRingAut G L g with
    commutes' c := (PadicHodge.mem_periodFixedField_iff G F L).mp c.2 g }
  map_one' := AlgEquiv.ext fun x ↦ one_smul G x
  map_mul' g₁ g₂ := AlgEquiv.ext fun x ↦ mul_smul g₁ g₂ x

@[simp, grind =]
theorem periodGaloisHom_apply (g : G) (x : L) : periodGaloisHom G F L g x = g • x := rfl

private noncomputable def periodFixedSemilinearEquiv :
    L ≃ₛₗ[(periodFixedSubfieldEquiv G F L).symm.toRingHom] L :=
  { toFun x := x, invFun x := x, left_inv _ := rfl, right_inv _ := rfl, map_add' _ _ := rfl,
    map_smul' _ _ := by
      rw [Algebra.smul_def, Algebra.smul_def]
      rfl }

/-- For a finite group $G$ acting on $L$ over $F$, $L$ is finite-dimensional over $L^G$. -/
theorem finiteDimensional_periodFixedField [Finite G] :
    FiniteDimensional (PadicHodge.periodFixedField G F L) L :=
  Module.Finite.of_basis (basisOfSemilinearEquiv (periodFixedSubfieldEquiv G F L).symm
    (periodFixedSemilinearEquiv G F L))

/-- For a finite group $G$ acting on $L$ over $F$, the extension $L / L^G$ is Galois. -/
theorem isGalois_periodFixedField [Finite G] :
    IsGalois (PadicHodge.periodFixedField G F L) L := by
  have _ : IsGalois (FixedPoints.subfield G L) L := IsGalois.of_fixed_field L G
  exact IsGalois.of_equiv_equiv (f := (periodFixedSubfieldEquiv G F L).symm)
    (g := RingEquiv.refl L) (RingHom.ext fun _ ↦ rfl)

/-- **Artin's Fixed-Field Degree Theorem**: $[L : L^G] = |G|$ for a faithful finite action. -/
theorem finrank_periodFixedField_eq_card [Finite G] [FaithfulSMul G L] :
    Module.finrank (PadicHodge.periodFixedField G F L) L = Nat.card G := by
  cases nonempty_fintype G
  rw [← finrank_eq_of_semilinearEquiv (periodFixedSubfieldEquiv G F L).symm
    (periodFixedSemilinearEquiv G F L), FixedPoints.finrank_eq_card G L, Nat.card_eq_fintype_card]

/-- **Artin's Galois Group Isomorphism**: $G \simeq \mathrm{Gal}(L / L^G)$ for finite faithful $G$.
-/
@[expose] noncomputable def periodGaloisMulEquiv [Finite G] [FaithfulSMul G L] :
    G ≃* Gal(L / PadicHodge.periodFixedField G F L) :=
  MulEquiv.ofBijective (periodGaloisHom G F L)
    ⟨fun _ _ h ↦ eq_of_smul_eq_smul fun x : L ↦ by
        simpa [periodGaloisHom_apply] using DFunLike.congr_fun h x,
      fun σ ↦ by
        let σS : L ≃ₐ[FixedPoints.subfield G L] L := { σ.toRingEquiv with
          commutes' c := σ.commutes' ⟨c.1, (PadicHodge.mem_periodFixedField_iff G F L).mpr c.2⟩ }
        obtain ⟨g, hg⟩ := (FixedPoints.toAlgAut_bijective G L).2 σS
        exact ⟨g, AlgEquiv.ext fun x ↦ DFunLike.congr_fun hg x⟩⟩

@[simp, grind =]
theorem periodGaloisMulEquiv_apply [Finite G] [FaithfulSMul G L] (g : G) (x : L) :
    periodGaloisMulEquiv G F L g x = g • x := rfl

variable {G F} {V : Type*} [AddCommGroup V] [Module F V]

/-- Scalar-tower compatibility of $F \subseteq L^G$ on $L \otimes_F V$. -/
scoped instance instIsScalarTowerPeriodFixedFieldTensor :
    IsScalarTower F (PadicHodge.periodFixedField G F L) (L ⊗[F] V) where
  smul_assoc r c z := by
    induction z using TensorProduct.inductionOn with
    | tmul b v =>
      change ((r • c) • b) ⊗ₜ[F] v = (r • (c • b)) ⊗ₜ[F] v
      rw [smul_assoc]
    | add x y hx hy => rw [smul_add, hx, hy, smul_add, smul_add]

/-- Identity action law for `PadicHodge.periodDiagLin` on $L \otimes_F V$. -/
@[simp, grind =]
theorem periodDiagLin_one (ρ : Representation F G V) :
    PadicHodge.periodDiagLin L ρ 1 = LinearMap.id := by
  ext b v
  simp [PadicHodge.periodDiagLin_tmul]

/-- Multiplicative composition law for `PadicHodge.periodDiagLin` on $L \otimes_F V$. -/
theorem periodDiagLin_mul (ρ : Representation F G V) (g h : G) :
    PadicHodge.periodDiagLin L ρ (g * h) =
      (PadicHodge.periodDiagLin L ρ g).comp (PadicHodge.periodDiagLin L ρ h) := by
  ext b v
  simp [PadicHodge.periodDiagLin_tmul, mul_smul]

/-- The finitely supported trace sum $\mathrm{Tr}_G(z) = \sum_{h \in G} h \cdot z$. -/
@[expose] noncomputable def periodTraceSum (ρ : Representation F G V) (z : L ⊗[F] V) : L ⊗[F] V :=
  ∑ᶠ h : G, PadicHodge.periodDiagLin L ρ h z

theorem periodTraceSum_def (ρ : Representation F G V) (z : L ⊗[F] V) :
    periodTraceSum L ρ z = ∑ᶠ h : G, PadicHodge.periodDiagLin L ρ h z := rfl

/-- When $G$ is finite, $\mathrm{Tr}_G(z) \in D_L(\rho)$ for every $z \in L \otimes_F V$. -/
theorem periodTraceSum_mem_fontaineDieudonne [Finite G] (ρ : Representation F G V) (z : L ⊗[F] V) :
    periodTraceSum L ρ z ∈ PadicHodge.fontaineDieudonne L ρ := by
  cases nonempty_fintype G
  rw [PadicHodge.mem_fontaineDieudonne_iff]
  intro g
  rw [periodTraceSum_def, finsum_eq_sum_of_fintype, map_sum]
  have hcomp : ∀ h : G, PadicHodge.periodDiagLin L ρ g (PadicHodge.periodDiagLin L ρ h z) =
      PadicHodge.periodDiagLin L ρ (g * h) z := fun h ↦ by
    rw [periodDiagLin_mul, LinearMap.comp_apply]
  simp_rw [hcomp]
  exact Fintype.sum_bijective (fun h : G ↦ g * h) (Group.mulLeft_bijective g) _ _ fun _ ↦ rfl

/-- The $L^G$-linear **period trace** $\mathrm{Tr}_{L, \rho} \colon L \otimes_F V \to D_L(\rho)$. -/
@[expose] noncomputable def periodTrace [Finite G] (ρ : Representation F G V) :
    (L ⊗[F] V) →ₗ[PadicHodge.periodFixedField G F L] PadicHodge.fontaineDieudonne L ρ where
  toFun z := ⟨periodTraceSum L ρ z, periodTraceSum_mem_fontaineDieudonne L ρ z⟩
  map_add' x y := by
    cases nonempty_fintype G
    apply Subtype.ext
    change periodTraceSum L ρ (x + y) = periodTraceSum L ρ x + periodTraceSum L ρ y
    simp_rw [periodTraceSum_def, finsum_eq_sum_of_fintype, map_add, Finset.sum_add_distrib]
  map_smul' c x := by
    cases nonempty_fintype G
    apply Subtype.ext
    change periodTraceSum L ρ ((c : L) • x) = (c : L) • periodTraceSum L ρ x
    simp_rw [periodTraceSum_def, finsum_eq_sum_of_fintype, Finset.smul_sum]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [PadicHodge.periodDiagLin_smul, (PadicHodge.mem_periodFixedField_iff G F L).mp c.2 h]

@[simp, grind =]
theorem coe_periodTrace_apply [Finite G] (ρ : Representation F G V) (z : L ⊗[F] V) :
    (periodTrace L ρ z : L ⊗[F] V) = periodTraceSum L ρ z := rfl

section DedekindWeights
omit [Algebra F L] [SMulCommClass G F L]

/-- **Dedekind Independence of Faithful Field Automorphisms** $(x \mapsto g \cdot x)_{g \in G}$. -/
theorem linearIndependent_smul_of_faithful [FaithfulSMul G L] :
    LinearIndependent L (fun g : G ↦ (fun x : L ↦ g • x)) :=
  (linearIndependent_monoidHom L L).comp (fun g : G ↦ (MulSemiringAction.toRingHom G L g : L →* L))
    (fun _ _ h ↦ eq_of_smul_eq_smul fun x : L ↦ DFunLike.congr_fun h x)

/-- **Dedekind Dual Trace Weights**: finitely supported $c \colon L \to_0 L$ with
$\sum_y c(y) y = 1$ and $\sum_y c(y) (h \cdot y) = 0$ for all $h \neq 1$. -/
theorem exists_dedekind_trace_weights [Finite G] [FaithfulSMul G L] :
    ∃ c : L →₀ L, (∑ y ∈ c.support, c y * y = 1) ∧
      ∀ h : G, h ≠ 1 → ∑ y ∈ c.support, c y * (h • y) = 0 := by
  classical
  have hspan : Submodule.span L (Set.range (flip fun (h : G) (y : L) ↦ h • y)) = ⊤ :=
    span_flip_eq_top_iff_linearIndependent.mpr (linearIndependent_smul_of_faithful L)
  let δ : G → L := Pi.single (1 : G) (1 : L)
  have hmem : δ ∈ Submodule.span L (Set.range fun (y : L) (h : G) ↦ h • y) := by
    change δ ∈ Submodule.span L (Set.range (flip fun (h : G) (y : L) ↦ h • y))
    rw [hspan]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem
  refine ⟨c, ?_, fun h hne ↦ ?_⟩
  · simpa [Finsupp.sum, Finset.sum_apply, δ] using congrFun hc 1
  · simpa [Finsupp.sum, Finset.sum_apply, δ, Pi.single_eq_of_ne hne] using congrFun hc h

end DedekindWeights

/-- **Speiser's Semilinear Galois Descent (Surjectivity)** of $\alpha_L$. -/
theorem surjective_fontaineComparisonMap_of_finiteGalois [Finite G] [FaithfulSMul G L]
    (ρ : Representation F G V) : Function.Surjective (PadicHodge.fontaineComparisonMap L ρ) := by
  classical
  cases nonempty_fintype G
  obtain ⟨c, hc1, hc0⟩ := exists_dedekind_trace_weights (G := G) L
  intro w
  refine ⟨∑ y ∈ c.support, c y ⊗ₜ[PadicHodge.periodFixedField G F L] periodTrace L ρ (y • w), ?_⟩
  simp only [map_sum, PadicHodge.fontaineComparisonMap_tmul, coe_periodTrace_apply,
    periodTraceSum_def, finsum_eq_sum_of_fintype]
  have hexp : ∀ y ∈ c.support, c y • ∑ h : G, PadicHodge.periodDiagLin L ρ h (y • w) =
      ∑ h : G, (c y * (h • y)) • PadicHodge.periodDiagLin L ρ h w := fun y _ ↦ by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun h _ ↦ by rw [PadicHodge.periodDiagLin_smul, smul_smul]
  rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
  simp_rw [← Finset.sum_smul]
  rw [Finset.sum_eq_single (1 : G)]
  · simp_rw [one_smul]
    rw [hc1, one_smul, periodDiagLin_one, LinearMap.id_apply]
  · intro h _ hne
    rw [hc0 h hne, zero_smul]
  · exact fun hnotmem ↦ False.elim (hnotmem (Finset.mem_univ 1))

/-- **Speiser's Semilinear Galois Descent (Bijectivity)** of $\alpha_L$. -/
theorem bijective_fontaineComparisonMap_of_finiteGalois [Finite G] [FaithfulSMul G L]
    (ρ : Representation F G V) : Function.Bijective (PadicHodge.fontaineComparisonMap L ρ) :=
  ⟨PadicHodge.injective_fontaineComparisonMap L ρ,
    surjective_fontaineComparisonMap_of_finiteGalois L ρ⟩

/-- **Speiser's Comparison Equivalence**: $L \otimes_{L^G} D_L(\rho) \simeq_L L \otimes_F V$. -/
@[expose] noncomputable def speiserComparisonEquiv [Finite G] [FaithfulSMul G L]
    (ρ : Representation F G V) :
    L ⊗[PadicHodge.periodFixedField G F L] PadicHodge.fontaineDieudonne L ρ ≃ₗ[L] L ⊗[F] V :=
  LinearEquiv.ofBijective (PadicHodge.fontaineComparisonMap L ρ)
    (bijective_fontaineComparisonMap_of_finiteGalois L ρ)

@[simp, grind =]
theorem speiserComparisonEquiv_tmul [Finite G] [FaithfulSMul G L] (ρ : Representation F G V)
    (b : L) (d : PadicHodge.fontaineDieudonne L ρ) :
    speiserComparisonEquiv L ρ (b ⊗ₜ[PadicHodge.periodFixedField G F L] d) = b • d.1 := rfl

/-- **Speiser's Admissibility Theorem**: every finite-dimensional $F$-representation $\rho$ of a
finite group $G$ acting faithfully on $L$ over $F$ is $L$-admissible. -/
theorem isPeriodAdmissible_of_finiteGalois [Finite G] [FaithfulSMul G L] [FiniteDimensional F V]
    (ρ : Representation F G V) : PadicHodge.IsPeriodAdmissible L ρ :=
  (PadicHodge.isPeriodAdmissible_iff_bijective_comparisonMap L ρ).mpr
    (bijective_fontaineComparisonMap_of_finiteGalois L ρ)

/-- Specialization of Speiser's theorem when $L^G = F$: $\dim_F (L \otimes_F V)^G = \dim_F V$. -/
theorem finrank_fontaineDieudonne_of_isGaloisGroup [Finite G] [IsGaloisGroup G F L]
    [FiniteDimensional F V] (ρ : Representation F G V) :
    Module.finrank F ((PadicHodge.fontaineDieudonne L ρ).restrictScalars F) =
      Module.finrank F V := by
  have _ : FaithfulSMul G L := IsGaloisGroup.faithful F
  have hadm := isPeriodAdmissible_of_finiteGalois L ρ
  let σE : F ≃+* PadicHodge.periodFixedField G F L :=
    RingEquiv.ofBijective (algebraMap F (PadicHodge.periodFixedField G F L))
      ⟨(algebraMap F (PadicHodge.periodFixedField G F L)).injective, fun c ↦ by
        obtain ⟨r, hr⟩ := (inferInstance : IsGaloisGroup G F L).isInvariant.isInvariant c.1
          ((PadicHodge.mem_periodFixedField_iff G F L).mp c.2)
        exact ⟨r, Subtype.ext ((IsScalarTower.algebraMap_apply F
          (PadicHodge.periodFixedField G F L) L r).symm.trans hr)⟩⟩
  let eD : (PadicHodge.fontaineDieudonne L ρ).restrictScalars F ≃ₛₗ[σE.toRingHom]
      PadicHodge.fontaineDieudonne L ρ :=
    { toFun x := x, invFun x := x, left_inv _ := rfl, right_inv _ := rfl, map_add' _ _ := rfl,
      map_smul' r x := Subtype.ext <| by
        change r • x.1 = (algebraMap F (PadicHodge.periodFixedField G F L) r) • x.1
        rw [Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul] }
  rw [finrank_eq_of_semilinearEquiv σE eD, hadm.2]

end SpeiserGaloisDescent

/-! ### 2. Inertia factorization, crystalline admissibility, and Frobenius invariants -/

section UnramifiedCrystallineAdmissibility
variable {G_K F V : Type*} [Group G_K] [Field F] [AddCommGroup V] [Module F V]

private lemma baseChange_repr_sum_tmul {A : Type*} [Field A] [Algebra F A]
    (bV : Module.Basis (Module.Basis.ofVectorSpaceIndex F V) F V) (z : A ⊗[F] V) :
    z = ∑ i ∈ ((bV.baseChange A).repr z).support, ((bV.baseChange A).repr z i) ⊗ₜ[F] bV i := by
  let bA := bV.baseChange A
  conv_lhs => rw [← bA.linearCombination_repr z, Finsupp.linearCombination_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (bA.repr z i) • bA i = (bA.repr z i) ⊗ₜ[F] bV i
  rw [Module.Basis.baseChange_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

private lemma coeff_eq_of_sum_tmul_eq {A : Type*} [Field A] [Algebra F A]
    (bV : Module.Basis (Module.Basis.ofVectorSpaceIndex F V) F V)
    {s : Finset (Module.Basis.ofVectorSpaceIndex F V)}
    {c₁ c₂ : Module.Basis.ofVectorSpaceIndex F V → A}
    (heq : ∑ i ∈ s, c₁ i ⊗ₜ[F] bV i = ∑ i ∈ s, c₂ i ⊗ₜ[F] bV i)
    {i₀ : Module.Basis.ofVectorSpaceIndex F V} (hi₀ : i₀ ∈ s) : c₁ i₀ = c₂ i₀ := by
  let bA := bV.baseChange A
  have hdiff : ∑ i ∈ s, (c₁ i - c₂ i) • bA i = 0 := by
    have hsub := sub_eq_zero.mpr heq
    rw [← Finset.sum_sub_distrib] at hsub
    refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) hsub
    change (c₁ i - c₂ i) • (bV.baseChange A i) = c₁ i ⊗ₜ[F] bV i - c₂ i ⊗ₜ[F] bV i
    rw [Module.Basis.baseChange_apply, sub_smul, TensorProduct.smul_tmul',
      TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul, mul_one, mul_one]
  exact sub_eq_zero.mp (linearIndependent_iff'.mp bA.linearIndependent s
    (fun i ↦ c₁ i - c₂ i) hdiff i₀ hi₀)

private lemma injective_algHom_rTensor {A B : Type*} [Field A] [Field B] [Algebra F A]
    [Algebra F B] (f : A →ₐ[F] B) :
    Function.Injective (TensorProduct.map f.toLinearMap (LinearMap.id : V →ₗ[F] V)) := by
  let bV := Module.Basis.ofVectorSpace F V
  let bA := bV.baseChange A
  let T : A ⊗[F] V →ₗ[F] B ⊗[F] V := TensorProduct.map f.toLinearMap LinearMap.id
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro x hx
  rw [LinearMap.mem_ker] at hx
  rw [Submodule.mem_bot, baseChange_repr_sum_tmul bV x]
  have hTx : ∑ i ∈ (bA.repr x).support, f (bA.repr x i) ⊗ₜ[F] bV i =
      ∑ i ∈ (bA.repr x).support, (0 : B) ⊗ₜ[F] bV i := by
    have h1 : T x = ∑ i ∈ (bA.repr x).support, f (bA.repr x i) ⊗ₜ[F] bV i := by
      conv_lhs => rw [baseChange_repr_sum_tmul bV x, map_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ rfl
    rw [← h1, hx]
    simp
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [(map_eq_zero_iff f f.injective).mp (coeff_eq_of_sum_tmul_eq bV hTx hi),
    TensorProduct.zero_tmul]

private lemma injective_one_tmul (A : Type*) [Field A] [Algebra F A] :
    Function.Injective (fun v : V ↦ (1 : A) ⊗ₜ[F] v) := by
  have heq : (fun v : V ↦ (1 : A) ⊗ₜ[F] v) =
      (TensorProduct.map (Algebra.ofId F A).toLinearMap (LinearMap.id : V →ₗ[F] V)) ∘
        (TensorProduct.lid F V).symm := by
    ext v
    simp
  rw [heq]
  exact (injective_algHom_rTensor (Algebra.ofId F A)).comp (TensorProduct.lid F V).symm.injective

/-- Representation $\rho$ is **unramified** on $I_K \le G_K$ if $\rho(g) = \mathrm{id}_V$ on
$I_K$. -/
@[expose] def IsUnramifiedRep (I_K : Subgroup G_K) (ρ : Representation F G_K V) : Prop :=
  ∀ g ∈ I_K, ρ g = LinearMap.id

theorem isUnramifiedRep_def (I_K : Subgroup G_K) (ρ : Representation F G_K V) :
    IsUnramifiedRep I_K ρ = (∀ g ∈ I_K, ρ g = LinearMap.id) := rfl

@[grind =]
theorem isUnramifiedRep_iff {I_K : Subgroup G_K} {ρ : Representation F G_K V} :
    IsUnramifiedRep I_K ρ ↔ ∀ g ∈ I_K, ρ g = LinearMap.id := Iff.rfl

/-- Characterization of unramifiedness as $I_K \le \ker(\rho)$. -/
theorem isUnramifiedRep_iff_le_ker (I_K : Subgroup G_K) (ρ : Representation F G_K V) :
    IsUnramifiedRep I_K ρ ↔ I_K ≤ ρ.ker := Iff.rfl

/-- The trivial representation is unramified on every subgroup $I_K \le G_K$. -/
theorem isUnramifiedRep_trivial (I_K : Subgroup G_K) :
    IsUnramifiedRep I_K (1 : Representation F G_K V) := fun _ _ ↦ rfl

/-- Descent of an unramified representation $\rho$ along $I_K \trianglelefteq G_K$ to
$G_K / I_K$. -/
@[expose] def unramifiedQuotientRep {I_K : Subgroup G_K} [I_K.Normal] {ρ : Representation F G_K V}
    (hunr : IsUnramifiedRep I_K ρ) : Representation F (G_K ⧸ I_K) V :=
  QuotientGroup.lift I_K ρ fun g hg ↦ hunr g hg

@[simp, grind =]
theorem unramifiedQuotientRep_mk {I_K : Subgroup G_K} [I_K.Normal] {ρ : Representation F G_K V}
    (hunr : IsUnramifiedRep I_K ρ) (g : G_K) :
    unramifiedQuotientRep hunr (QuotientGroup.mk g) = ρ g := rfl

/-- Any representation factoring through $G_K / I_K \to \overline{G}$ is unramified on $I_K$. -/
theorem isUnramifiedRep_of_unramified_galois_factor {I_K : Subgroup G_K} [I_K.Normal]
    {G_bar : Type*} [Group G_bar] {π : (G_K ⧸ I_K) →* G_bar} {ρ : Representation F G_K V}
    {ρ_bar : Representation F G_bar V} (hρ : ∀ g : G_K, ρ g = ρ_bar (π (QuotientGroup.mk g))) :
    IsUnramifiedRep I_K ρ := by
  intro g hg
  rw [hρ g, (QuotientGroup.eq_one_iff g).mpr hg, map_one, map_one]
  rfl

section UnramifiedTensorEmbed
variable (I_K : Subgroup G_K) (B_cris : Type*) [Field B_cris] [Algebra F B_cris]
  [MulSemiringAction G_K B_cris] [SMulCommClass G_K F B_cris]

/-- Canonical $F$-linear map $B_{\mathrm{cris}}^{I_K} \otimes_F V \to B_{\mathrm{cris}} \otimes_F
V$. -/
@[expose] noncomputable def unramifiedTensorEmbed :
    (PadicHodge.periodFixedField I_K F B_cris) ⊗[F] V →ₗ[F] B_cris ⊗[F] V :=
  TensorProduct.map (PadicHodge.periodFixedField I_K F B_cris).val.toLinearMap LinearMap.id

@[simp, grind =]
theorem unramifiedTensorEmbed_tmul (x : PadicHodge.periodFixedField I_K F B_cris) (v : V) :
    unramifiedTensorEmbed I_K B_cris (x ⊗ₜ[F] v) = (x : B_cris) ⊗ₜ[F] v := rfl

/-- Injectivity of $B_{\mathrm{cris}}^{I_K} \otimes_F V \to B_{\mathrm{cris}} \otimes_F V$. -/
theorem injective_unramifiedTensorEmbed :
    Function.Injective (unramifiedTensorEmbed I_K B_cris (F := F) (V := V)) :=
  injective_algHom_rTensor (PadicHodge.periodFixedField I_K F B_cris).val

end UnramifiedTensorEmbed

section InertiaPeriodAction
variable (F) (I_K : Subgroup G_K) [I_K.Normal] (B_cris : Type*) [Field B_cris]
  [Algebra F B_cris] [MulSemiringAction G_K B_cris] [SMulCommClass G_K F B_cris]

/-- Restricted $G_K$-action on $B_{\mathrm{cris}}^{I_K}$ for normal $I_K \trianglelefteq G_K$. -/
scoped instance instMulSemiringActionGroupPeriodFixedField :
    MulSemiringAction G_K (PadicHodge.periodFixedField I_K F B_cris) where
  smul g x := ⟨g • x.1, (PadicHodge.mem_periodFixedField_iff I_K F B_cris).mpr fun h ↦ by
    have hconj : g⁻¹ * h.1 * g ∈ I_K := Subgroup.Normal.conj_mem' ‹I_K.Normal› h.1 h.2 g
    have hfix : (g⁻¹ * h.1 * g) • x.1 = x.1 :=
      (PadicHodge.mem_periodFixedField_iff I_K F B_cris).mp x.2 ⟨g⁻¹ * h.1 * g, hconj⟩
    calc
      h.1 • (g • x.1) = (h.1 * g) • x.1 := (mul_smul h.1 g x.1).symm
      _ = (g * (g⁻¹ * h.1 * g)) • x.1 := by group
      _ = g • ((g⁻¹ * h.1 * g) • x.1) := mul_smul g (g⁻¹ * h.1 * g) x.1
      _ = g • x.1 := by rw [hfix]⟩
  one_smul x := Subtype.ext (one_smul G_K x.1)
  mul_smul g₁ g₂ x := Subtype.ext (mul_smul g₁ g₂ x.1)
  smul_zero g := Subtype.ext (smul_zero g)
  smul_add g x y := Subtype.ext (smul_add g x.1 y.1)
  smul_one g := Subtype.ext (smul_one g)
  smul_mul g x y := Subtype.ext (smul_mul' g x.1 y.1)

/-- $F$-linearity of the $G_K$-action on $B_{\mathrm{cris}}^{I_K}$. -/
scoped instance instSMulCommClassGroupPeriodFixedField :
    SMulCommClass G_K F (PadicHodge.periodFixedField I_K F B_cris) where
  smul_comm g r x := Subtype.ext (smul_comm g r x.1)

@[simp, grind =]
theorem coe_smul_groupPeriodFixedField (g : G_K) (x : PadicHodge.periodFixedField I_K F B_cris) :
    ((g • x : PadicHodge.periodFixedField I_K F B_cris) : B_cris) = g • (x : B_cris) := rfl

/-- Residual $(G_K / I_K)$-action by field automorphisms on $B_{\mathrm{cris}}^{I_K}$. -/
scoped instance instMulSemiringActionQuotientPeriodFixedField :
    MulSemiringAction (G_K ⧸ I_K) (PadicHodge.periodFixedField I_K F B_cris) where
  smul q x := Quotient.liftOn' q (fun g ↦ (g • x : PadicHodge.periodFixedField I_K F B_cris))
    fun g₁ g₂ h ↦ Subtype.ext <| by
      have hfix : (g₁⁻¹ * g₂) • x.1 = x.1 :=
        (PadicHodge.mem_periodFixedField_iff I_K F B_cris).mp x.2
          ⟨g₁⁻¹ * g₂, QuotientGroup.leftRel_apply.mp h⟩
      calc
        g₁ • x.1 = g₁ • ((g₁⁻¹ * g₂) • x.1) := by rw [hfix]
        _ = (g₁ * (g₁⁻¹ * g₂)) • x.1 := (mul_smul g₁ (g₁⁻¹ * g₂) x.1).symm
        _ = g₂ • x.1 := by rw [mul_inv_cancel_left]
  one_smul x := Subtype.ext (one_smul G_K x.1)
  mul_smul q₁ q₂ x := Quotient.inductionOn₂' q₁ q₂ fun g₁ g₂ ↦ Subtype.ext (mul_smul g₁ g₂ x.1)
  smul_zero q := Quotient.inductionOn' q fun g ↦ Subtype.ext (smul_zero g)
  smul_add q x y := Quotient.inductionOn' q fun g ↦ Subtype.ext (smul_add g x.1 y.1)
  smul_one q := Quotient.inductionOn' q fun g ↦ Subtype.ext (smul_one g)
  smul_mul q x y := Quotient.inductionOn' q fun g ↦ Subtype.ext (smul_mul' g x.1 y.1)

/-- $F$-linearity of the residual $(G_K / I_K)$-action on $B_{\mathrm{cris}}^{I_K}$. -/
scoped instance instSMulCommClassQuotientPeriodFixedField :
    SMulCommClass (G_K ⧸ I_K) F (PadicHodge.periodFixedField I_K F B_cris) where
  smul_comm q r x := Quotient.inductionOn' q fun g ↦ Subtype.ext (smul_comm g r x.1)

@[simp, grind =]
theorem coe_smul_quotientPeriodFixedField (g : G_K)
    (x : PadicHodge.periodFixedField I_K F B_cris) :
    (((QuotientGroup.mk g : G_K ⧸ I_K) • x :
        PadicHodge.periodFixedField I_K F B_cris) : B_cris) = g • (x : B_cris) := rfl

/-- Canonical $F$-algebra isomorphism $(B_{\mathrm{cris}}^{I_K})^{G_K / I_K} \simeq_F
B_{\mathrm{cris}}^{G_K}$. -/
@[expose] def unramifiedFixedFieldEquiv :
    PadicHodge.periodFixedField (G_K ⧸ I_K) F (PadicHodge.periodFixedField I_K F B_cris) ≃ₐ[F]
      PadicHodge.periodFixedField G_K F B_cris :=
  { toFun x := ⟨(x.1 : B_cris), (PadicHodge.mem_periodFixedField_iff G_K F B_cris).mpr fun g ↦
      congrArg Subtype.val ((PadicHodge.mem_periodFixedField_iff (G_K ⧸ I_K) F
        (PadicHodge.periodFixedField I_K F B_cris)).mp x.2 (QuotientGroup.mk g))⟩
    invFun y := ⟨⟨(y : B_cris), (PadicHodge.mem_periodFixedField_iff I_K F B_cris).mpr fun h ↦
        (PadicHodge.mem_periodFixedField_iff G_K F B_cris).mp y.2 h.1⟩,
      (PadicHodge.mem_periodFixedField_iff (G_K ⧸ I_K) F
        (PadicHodge.periodFixedField I_K F B_cris)).mpr fun q ↦ Quotient.inductionOn' q fun g ↦
          Subtype.ext ((PadicHodge.mem_periodFixedField_iff G_K F B_cris).mp y.2 g)⟩
    left_inv _ := Subtype.ext (Subtype.ext rfl), right_inv _ := Subtype.ext rfl
    map_mul' _ _ := Subtype.ext rfl, map_add' _ _ := Subtype.ext rfl
    commutes' _ := Subtype.ext rfl }

@[simp, grind =]
theorem coe_unramifiedFixedFieldEquiv
    (x : PadicHodge.periodFixedField (G_K ⧸ I_K) F (PadicHodge.periodFixedField I_K F B_cris)) :
    ((unramifiedFixedFieldEquiv F I_K B_cris x :
        PadicHodge.periodFixedField G_K F B_cris) : B_cris) = (x.1 : B_cris) := rfl

end InertiaPeriodAction

section InertiaFactorizationTheorem
variable (I_K : Subgroup G_K) [I_K.Normal] (B_cris : Type*) [Field B_cris] [Algebra F B_cris]
  [MulSemiringAction G_K B_cris] [SMulCommClass G_K F B_cris]

/-- **Inertia Factorization of $D_{B_{\mathrm{cris}}}(V)$**: for $\rho$ unramified on $I_K$,
$D_{B_{\mathrm{cris}}}(\rho)$ equals the image of
$(B_{\mathrm{cris}}^{I_K} \otimes_F V)^{G_K / I_K}$. -/
theorem fontaineDieudonne_eq_unramifiedQuotient {ρ : Representation F G_K V}
    (hunr : IsUnramifiedRep I_K ρ) :
    (PadicHodge.fontaineDieudonne B_cris ρ).restrictScalars F =
      ((PadicHodge.fontaineDieudonne (PadicHodge.periodFixedField I_K F B_cris)
        (unramifiedQuotientRep hunr)).restrictScalars F).map
          (unramifiedTensorEmbed I_K B_cris) := by
  let B_nr := PadicHodge.periodFixedField I_K F B_cris
  have hcomm : ∀ g : G_K,
      (PadicHodge.periodDiagLin B_cris ρ g).comp (unramifiedTensorEmbed I_K B_cris) =
        (unramifiedTensorEmbed I_K B_cris).comp
          (PadicHodge.periodDiagLin B_nr (unramifiedQuotientRep hunr) (QuotientGroup.mk g)) := by
    intro g
    refine TensorProduct.ext' fun x v ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, unramifiedTensorEmbed_tmul,
      PadicHodge.periodDiagLin_tmul, PadicHodge.periodDiagLin_tmul, unramifiedQuotientRep_mk,
      unramifiedTensorEmbed_tmul, coe_smul_quotientPeriodFixedField]
  ext z
  constructor
  · intro hz
    change ∀ g : G_K, PadicHodge.periodDiagLin B_cris ρ g z = z at hz
    let bV := Module.Basis.ofVectorSpace F V
    let bB := bV.baseChange B_cris
    have hfixed : ∀ (i : _) (h : I_K), h • (bB.repr z i) = bB.repr z i := by
      intro i₀ h
      by_cases hi₀ : i₀ ∈ (bB.repr z).support
      · have hdiag : ∑ i ∈ (bB.repr z).support, (h.1 • (bB.repr z i)) ⊗ₜ[F] bV i =
            ∑ i ∈ (bB.repr z).support, (bB.repr z i) ⊗ₜ[F] bV i := by
          have hact : PadicHodge.periodDiagLin B_cris ρ h.1 z =
              ∑ i ∈ (bB.repr z).support, (h.1 • (bB.repr z i)) ⊗ₜ[F] bV i := by
            conv_lhs => rw [baseChange_repr_sum_tmul bV z, map_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [PadicHodge.periodDiagLin_tmul, hunr h.1 h.2, LinearMap.id_apply]
          rw [← hact, hz h.1, ← baseChange_repr_sum_tmul bV z]
        exact coeff_eq_of_sum_tmul_eq bV hdiag hi₀
      · rw [Finsupp.notMem_support_iff.mp hi₀]
        exact smul_zero h
    let w : B_nr ⊗[F] V := ∑ i ∈ (bB.repr z).support,
      (⟨bB.repr z i, (PadicHodge.mem_periodFixedField_iff I_K F B_cris).mpr (hfixed i)⟩ : B_nr)
        ⊗ₜ[F] bV i
    have hw_eq : unramifiedTensorEmbed I_K B_cris w = z := by
      simp only [w, map_sum]
      exact (baseChange_repr_sum_tmul bV z).symm
    refine ⟨w, ?_, hw_eq⟩
    change ∀ q : G_K ⧸ I_K, PadicHodge.periodDiagLin B_nr (unramifiedQuotientRep hunr) q w = w
    refine fun q ↦ Quotient.inductionOn' q fun g ↦ injective_unramifiedTensorEmbed I_K B_cris ?_
    have hc := LinearMap.congr_fun (hcomm g) w
    simp only [LinearMap.comp_apply] at hc
    rw [← hc, hw_eq, hz g]
  · rintro ⟨w, hw, rfl⟩
    change ∀ q : G_K ⧸ I_K, PadicHodge.periodDiagLin B_nr (unramifiedQuotientRep hunr) q w = w at hw
    change ∀ g : G_K, PadicHodge.periodDiagLin B_cris ρ g (unramifiedTensorEmbed I_K B_cris w) =
      unramifiedTensorEmbed I_K B_cris w
    intro g
    have hc := LinearMap.congr_fun (hcomm g) w
    simp only [LinearMap.comp_apply] at hc
    rw [hc, hw (QuotientGroup.mk g)]

private noncomputable def fontaineDieudonneUnramifiedSemilinearEquiv {ρ : Representation F G_K V}
    (hunr : IsUnramifiedRep I_K ρ) :
    PadicHodge.fontaineDieudonne (PadicHodge.periodFixedField I_K F B_cris)
      (unramifiedQuotientRep hunr) ≃ₛₗ[(unramifiedFixedFieldEquiv F I_K B_cris).toRingHom]
      PadicHodge.fontaineDieudonne B_cris ρ := by
  let B_nr := PadicHodge.periodFixedField I_K F B_cris
  have heq := fontaineDieudonne_eq_unramifiedQuotient I_K B_cris hunr
  have hmem_fwd : ∀ d : PadicHodge.fontaineDieudonne B_nr (unramifiedQuotientRep hunr),
      unramifiedTensorEmbed I_K B_cris d.1 ∈ PadicHodge.fontaineDieudonne B_cris ρ := fun d ↦ by
    change unramifiedTensorEmbed I_K B_cris d.1 ∈
      (PadicHodge.fontaineDieudonne B_cris ρ).restrictScalars F
    rw [heq]
    exact ⟨d.1, d.2, rfl⟩
  let fwd : PadicHodge.fontaineDieudonne B_nr (unramifiedQuotientRep hunr) →ₛₗ[
      (unramifiedFixedFieldEquiv F I_K B_cris).toRingHom]
      PadicHodge.fontaineDieudonne B_cris ρ :=
    { toFun d := ⟨unramifiedTensorEmbed I_K B_cris d.1, hmem_fwd d⟩
      map_add' d₁ d₂ := Subtype.ext (map_add _ d₁.1 d₂.1)
      map_smul' c d := Subtype.ext <| by
        change unramifiedTensorEmbed I_K B_cris ((c : B_nr) • d.1) =
          (c.1 : B_cris) • unramifiedTensorEmbed I_K B_cris d.1
        induction d.1 using TensorProduct.inductionOn with
        | tmul x v =>
          change unramifiedTensorEmbed I_K B_cris ((c.1 * x) ⊗ₜ[F] v) =
            (c.1 : B_cris) • ((x : B_cris) ⊗ₜ[F] v)
          rw [unramifiedTensorEmbed_tmul]
          rfl
        | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add] }
  exact LinearEquiv.ofBijective fwd
    ⟨fun _ _ h ↦ Subtype.ext (injective_unramifiedTensorEmbed I_K B_cris (congrArg Subtype.val h)),
      fun z ↦ by
        have hm : z.1 ∈ (PadicHodge.fontaineDieudonne B_cris ρ).restrictScalars F := z.2
        rw [heq] at hm
        obtain ⟨w, hw, hwz⟩ := hm
        exact ⟨⟨w, hw⟩, Subtype.ext hwz⟩⟩

/-- Dimension equality $\dim_{K_0} D_{B_{\mathrm{cris}}}(\rho) =
\dim_{(B_{\mathrm{cris}}^{I_K})^{G_K / I_K}} D_{B_{\mathrm{cris}}^{I_K}}(\bar{\rho})$. -/
theorem finrank_fontaineDieudonne_eq_unramifiedQuotient {ρ : Representation F G_K V}
    (hunr : IsUnramifiedRep I_K ρ) :
    Module.finrank (PadicHodge.periodFixedField G_K F B_cris)
      (PadicHodge.fontaineDieudonne B_cris ρ) =
    Module.finrank
      (PadicHodge.periodFixedField (G_K ⧸ I_K) F (PadicHodge.periodFixedField I_K F B_cris))
      (PadicHodge.fontaineDieudonne (PadicHodge.periodFixedField I_K F B_cris)
        (unramifiedQuotientRep hunr)) :=
  (finrank_eq_of_semilinearEquiv (unramifiedFixedFieldEquiv F I_K B_cris)
    (fontaineDieudonneUnramifiedSemilinearEquiv I_K B_cris hunr)).symm

end InertiaFactorizationTheorem

section FrobeniusStructures
variable (B_cris : Type*) [Field B_cris] [Algebra F B_cris]
  [MulSemiringAction G_K B_cris] [SMulCommClass G_K F B_cris]

/-- Tensor Frobenius $\varphi \otimes \mathrm{id}_V$ on $B_{\mathrm{cris}} \otimes_F V$. -/
@[expose] noncomputable def periodTensorFrobenius (φ : B_cris →ₐ[F] B_cris) :
    (B_cris ⊗[F] V) →ₗ[F] (B_cris ⊗[F] V) :=
  TensorProduct.map φ.toLinearMap LinearMap.id

@[simp, grind =]
theorem periodTensorFrobenius_tmul (φ : B_cris →ₐ[F] B_cris) (b : B_cris) (v : V) :
    periodTensorFrobenius B_cris φ (b ⊗ₜ[F] v) = φ b ⊗ₜ[F] v := rfl

/-- Restricted $F$-linear crystalline Frobenius endomorphism on $D_{B_{\mathrm{cris}}}(\rho)$. -/
@[expose] noncomputable def dcrisFrobeniusLin (φ : B_cris →ₐ[F] B_cris)
    (hφG : ∀ (g : G_K) (b : B_cris), φ (g • b) = g • φ b) (ρ : Representation F G_K V) :
    ((PadicHodge.fontaineDieudonne B_cris ρ).restrictScalars F) →ₗ[F]
      ((PadicHodge.fontaineDieudonne B_cris ρ).restrictScalars F) where
  toFun d := ⟨periodTensorFrobenius B_cris φ d.1,
    (PadicHodge.mem_fontaineDieudonne_iff B_cris).mpr fun g ↦ by
      have hcomm : (PadicHodge.periodDiagLin B_cris ρ g).comp (periodTensorFrobenius B_cris φ) =
          (periodTensorFrobenius B_cris φ).comp (PadicHodge.periodDiagLin B_cris ρ g) := by
        ext b v
        simp [periodTensorFrobenius_tmul, PadicHodge.periodDiagLin_tmul, hφG g b]
      have hc := LinearMap.congr_fun hcomm d.1
      simp only [LinearMap.comp_apply] at hc
      rw [hc, (PadicHodge.mem_fontaineDieudonne_iff B_cris).mp d.2 g]⟩
  map_add' d₁ d₂ := Subtype.ext (map_add _ d₁.1 d₂.1)
  map_smul' r d := Subtype.ext (map_smul _ r d.1)

@[simp, grind =]
theorem coe_dcrisFrobeniusLin_apply (φ : B_cris →ₐ[F] B_cris)
    (hφG : ∀ (g : G_K) (b : B_cris), φ (g • b) = g • φ b) (ρ : Representation F G_K V)
    (d : (PadicHodge.fontaineDieudonne B_cris ρ).restrictScalars F) :
    (dcrisFrobeniusLin B_cris φ hφG ρ d : B_cris ⊗[F] V) = periodTensorFrobenius B_cris φ d.1 := rfl

/-- The Frobenius-fixed $F$-subspace $D_{\mathrm{cris}}(V)^{\varphi = 1}$ inside
$D_{B_{\mathrm{cris}}}(\rho)$. -/
@[expose] noncomputable def dcrisFrobeniusFixed (φ : B_cris →ₐ[F] B_cris)
    (hφG : ∀ (g : G_K) (b : B_cris), φ (g • b) = g • φ b) (ρ : Representation F G_K V) :
    Submodule F ((PadicHodge.fontaineDieudonne B_cris ρ).restrictScalars F) :=
  LinearMap.ker (dcrisFrobeniusLin B_cris φ hφG ρ - LinearMap.id)

@[simp, grind =]
theorem mem_dcrisFrobeniusFixed_iff (φ : B_cris →ₐ[F] B_cris)
    (hφG : ∀ (g : G_K) (b : B_cris), φ (g • b) = g • φ b) (ρ : Representation F G_K V)
    (d : (PadicHodge.fontaineDieudonne B_cris ρ).restrictScalars F) :
    d ∈ dcrisFrobeniusFixed B_cris φ hφG ρ ↔ dcrisFrobeniusLin B_cris φ hφG ρ d = d := by
  rw [dcrisFrobeniusFixed, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]

/-- Canonical $F$-linear map $V^{G_K} \to D_{\mathrm{cris}}(V)^{\varphi = 1}$ sending
$v \mapsto 1 \otimes v$. -/
@[expose] noncomputable def invariantsToDcrisFrobeniusFixed (φ : B_cris →ₐ[F] B_cris)
    (hφG : ∀ (g : G_K) (b : B_cris), φ (g • b) = g • φ b) (ρ : Representation F G_K V) :
    ρ.invariants →ₗ[F] dcrisFrobeniusFixed B_cris φ hφG ρ where
  toFun v := ⟨⟨(1 : B_cris) ⊗ₜ[F] v.1, (PadicHodge.mem_fontaineDieudonne_iff B_cris).mpr fun g ↦ by
      rw [PadicHodge.periodDiagLin_tmul, smul_one, (Representation.mem_invariants ρ v.1).mp v.2 g]⟩,
    (mem_dcrisFrobeniusFixed_iff B_cris φ hφG ρ _).mpr <| Subtype.ext <| by
      rw [coe_dcrisFrobeniusLin_apply, periodTensorFrobenius_tmul, map_one]⟩
  map_add' v₁ v₂ := Subtype.ext (Subtype.ext (TensorProduct.tmul_add 1 v₁.1 v₂.1))
  map_smul' _ _ := Subtype.ext (Subtype.ext (by simp [TensorProduct.tmul_smul]))

@[simp, grind =]
theorem coe_invariantsToDcrisFrobeniusFixed_apply (φ : B_cris →ₐ[F] B_cris)
    (hφG : ∀ (g : G_K) (b : B_cris), φ (g • b) = g • φ b) (ρ : Representation F G_K V)
    (v : ρ.invariants) :
    ((invariantsToDcrisFrobeniusFixed B_cris φ hφG ρ v :
        (PadicHodge.fontaineDieudonne B_cris ρ).restrictScalars F) : B_cris ⊗[F] V) =
      (1 : B_cris) ⊗ₜ[F] v.1 := rfl

/-- Injectivity of $\eta_\rho \colon V^{G_K} \to D_{\mathrm{cris}}(V)^{\varphi = 1}$. -/
theorem injective_invariantsToDcrisFrobeniusFixed (φ : B_cris →ₐ[F] B_cris)
    (hφG : ∀ (g : G_K) (b : B_cris), φ (g • b) = g • φ b) (ρ : Representation F G_K V) :
    Function.Injective (invariantsToDcrisFrobeniusFixed B_cris φ hφG ρ) :=
  fun _ _ h ↦ Subtype.ext <| injective_one_tmul (F := F) B_cris <|
    congrArg (fun u : dcrisFrobeniusFixed B_cris φ hφG ρ ↦ (u.1 : B_cris ⊗[F] V)) h

end FrobeniusStructures

section UnramifiedGaloisFactor
variable {I_K : Subgroup G_K} [I_K.Normal] (B_cris : Type*) [Field B_cris] [Algebra F B_cris]
  [MulSemiringAction G_K B_cris] [SMulCommClass G_K F B_cris]
variable {G_bar L : Type*} [Group G_bar] [Finite G_bar] [Field L] [Algebra F L]
  [MulSemiringAction G_bar L] [SMulCommClass G_bar F L] [FaithfulSMul G_bar L]
  [FiniteDimensional F V]

/-- **Crystalline Admissibility of Unramified Representations Factoring through Finite Galois
Extensions**: $\rho$ factoring via $\iota \colon L \toₐ[F] B_{\mathrm{cris}}^{I_K}$ is
$B_{\mathrm{cris}}$-admissible. -/
theorem isPeriodAdmissible_of_unramified_galois_factor (π : (G_K ⧸ I_K) →* G_bar)
    (ι : L →ₐ[F] PadicHodge.periodFixedField I_K F B_cris)
    (hι : ∀ (q : G_K ⧸ I_K) (x : L), ι (π q • x) = q • ι x) {ρ : Representation F G_K V}
    (ρ_bar : Representation F G_bar V) (hρ : ∀ g : G_K, ρ g = ρ_bar (π (QuotientGroup.mk g))) :
    PadicHodge.IsPeriodAdmissible B_cris ρ := by
  let actPull : MulSemiringAction G_K L :=
    MulSemiringAction.compHom L (π.comp (QuotientGroup.mk' I_K))
  have hcommPull : @SMulCommClass G_K F L actPull.toSMul _ :=
    ⟨fun g r x ↦ smul_comm (π (QuotientGroup.mk g)) r x⟩
  have hadm_L : @PadicHodge.IsPeriodAdmissible G_K F L _ _ _ _ actPull hcommPull V _ _ ρ := by
    rw [@PadicHodge.isPeriodAdmissible_iff_bijective_comparisonMap G_K F L _ _ _ _ actPull
      hcommPull V _ _ _ ρ]
    refine ⟨@PadicHodge.injective_fontaineComparisonMap G_K F L _ _ _ _ actPull hcommPull V _ _ ρ,
      fun w ↦ ?_⟩
    obtain ⟨t, ht⟩ := surjective_fontaineComparisonMap_of_finiteGalois L ρ_bar w
    obtain ⟨s, rfl⟩ := TensorProduct.exists_finset t
    have hsub_inv : ∀ d : PadicHodge.fontaineDieudonne L ρ_bar,
        d.1 ∈ @PadicHodge.fontaineDieudonne G_K F L _ _ _ _ actPull hcommPull V _ _ ρ := fun d ↦ by
      rw [@PadicHodge.mem_fontaineDieudonne_iff G_K F L _ _ _ _ actPull hcommPull V _ _ ρ]
      intro g
      have hdiag_eq : ∀ z : L ⊗[F] V,
          @PadicHodge.periodDiagLin G_K F L _ _ _ _ actPull hcommPull V _ _ ρ g z =
            PadicHodge.periodDiagLin L ρ_bar (π (QuotientGroup.mk g)) z := fun z ↦ by
        induction z using TensorProduct.inductionOn with
        | tmul x v =>
          rw [@PadicHodge.periodDiagLin_tmul G_K F L _ _ _ _ actPull hcommPull V _ _ ρ,
            PadicHodge.periodDiagLin_tmul, hρ g]
          rfl
        | add x y hx hy => rw [map_add, map_add, hx, hy]
      rw [hdiag_eq d.1]
      exact (PadicHodge.mem_fontaineDieudonne_iff L).mp d.2 (π (QuotientGroup.mk g))
    refine ⟨∑ p ∈ s, p.1 ⊗ₜ[@PadicHodge.periodFixedField G_K F L _ _ _ _ actPull hcommPull]
      (⟨p.2.1, hsub_inv p.2⟩ :
        @PadicHodge.fontaineDieudonne G_K F L _ _ _ _ actPull hcommPull V _ _ ρ), ?_⟩
    rw [← ht, map_sum, map_sum]
    rfl
  let ιB : L →ₐ[F] B_cris := (PadicHodge.periodFixedField I_K F B_cris).val.comp ι
  have hιB : ∀ (g : G_K) (x : L), ιB (@SMul.smul G_K L actPull.toSMul g x) = g • ιB x :=
    fun g x ↦ by
      change (ι (π (QuotientGroup.mk g) • x) : B_cris) = g • (ι x : B_cris)
      rw [hι (QuotientGroup.mk g) x, coe_smul_quotientPeriodFixedField]
  exact @PadicHodge.IsPeriodAdmissible.of_tower G_K F L _ _ _ _ actPull hcommPull V _ _ B_cris _ _ _
    _ ιB hιB ρ hadm_L

/-- **Dieudonné Galois-Subextension Descent**: when $\iota(L^{\overline{G}}) = K_0$,
$D_{B_{\mathrm{cris}}}(\rho)$ equals the image of $D_L(\rho_0)$ in $B_{\mathrm{cris}} \otimes_F
V$. -/
theorem fontaineDieudonne_eq_galoisFactor (π : (G_K ⧸ I_K) →* G_bar)
    (ι : L →ₐ[F] PadicHodge.periodFixedField I_K F B_cris)
    (hι : ∀ (q : G_K ⧸ I_K) (x : L), ι (π q • x) = q • ι x)
    (hK₀ : ∀ b ∈ PadicHodge.periodFixedField G_K F B_cris,
      ∃ x ∈ PadicHodge.periodFixedField G_bar F L, (ι x : B_cris) = b)
    {ρ : Representation F G_K V} (ρ_bar : Representation F G_bar V)
    (hρ : ∀ g : G_K, ρ g = ρ_bar (π (QuotientGroup.mk g))) :
    (PadicHodge.fontaineDieudonne B_cris ρ).restrictScalars F =
      ((PadicHodge.fontaineDieudonne L ρ_bar).restrictScalars F).map
        (TensorProduct.map (((PadicHodge.periodFixedField I_K F B_cris).val.comp ι).toLinearMap)
          LinearMap.id) := by
  let ιB : L →ₐ[F] B_cris := (PadicHodge.periodFixedField I_K F B_cris).val.comp ι
  let T : L ⊗[F] V →ₗ[F] B_cris ⊗[F] V := TensorProduct.map ιB.toLinearMap LinearMap.id
  have hT_inj : Function.Injective T := injective_algHom_rTensor ιB
  have hιB_eq : ∀ (g : G_K) (x : L), ιB (π (QuotientGroup.mk g) • x) = g • ιB x := fun g x ↦ by
    change (ι (π (QuotientGroup.mk g) • x) : B_cris) = g • (ι x : B_cris)
    rw [hι (QuotientGroup.mk g) x, coe_smul_quotientPeriodFixedField]
  have hT_inv : ∀ d : PadicHodge.fontaineDieudonne L ρ_bar,
      T d.1 ∈ PadicHodge.fontaineDieudonne B_cris ρ := fun d ↦ by
    rw [PadicHodge.mem_fontaineDieudonne_iff]
    intro g
    have hcomm : (PadicHodge.periodDiagLin B_cris ρ g).comp T =
        T.comp (PadicHodge.periodDiagLin L ρ_bar (π (QuotientGroup.mk g))) := by
      ext x v
      change (g • ιB x) ⊗ₜ[F] (ρ g v) = ιB (π (QuotientGroup.mk g) • x) ⊗ₜ[F]
        (ρ_bar (π (QuotientGroup.mk g)) v)
      rw [hιB_eq g x, hρ g]
    have hc := LinearMap.congr_fun hcomm d.1
    simp only [LinearMap.comp_apply] at hc
    rw [hc, (PadicHodge.mem_fontaineDieudonne_iff L).mp d.2 (π (QuotientGroup.mk g))]
  have hT_smul : ∀ (x : L) (z : L ⊗[F] V), T (x • z) = ιB x • T z := fun x z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul y v =>
      change ιB (x * y) ⊗ₜ[F] v = ιB x • (ιB y ⊗ₜ[F] v)
      rw [map_mul]
      rfl
    | add y₁ y₂ hy₁ hy₂ => rw [smul_add, map_add, hy₁, hy₂, map_add, smul_add]
  let S : Submodule (PadicHodge.periodFixedField G_K F B_cris)
      (PadicHodge.fontaineDieudonne B_cris ρ) :=
    { carrier := {d | ∃ w : PadicHodge.fontaineDieudonne L ρ_bar, T w.1 = d.1}
      zero_mem' := ⟨0, map_zero T⟩
      add_mem' := by
        rintro _ _ ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩
        refine ⟨w₁ + w₂, ?_⟩
        rw [Submodule.coe_add, map_add, hw₁, hw₂]
        rfl
      smul_mem' := by
        rintro c d ⟨w, hw⟩
        obtain ⟨x, hx, hxc⟩ := hK₀ c.1 c.2
        refine ⟨(⟨x, hx⟩ : PadicHodge.periodFixedField G_bar F L) • w, ?_⟩
        change T (x • w.1) = (c.1 : B_cris) • d.1
        have hxB : ιB x = c.1 := hxc
        rw [hT_smul, ← hw, hxB] }
  let fK₀ : PadicHodge.periodFixedField G_bar F L →+*
      PadicHodge.periodFixedField G_K F B_cris :=
    { toFun x := ⟨ιB x.1, (PadicHodge.mem_periodFixedField_iff G_K F B_cris).mpr fun g ↦ by
        rw [← hιB_eq g x.1,
          (PadicHodge.mem_periodFixedField_iff G_bar F L).mp x.2 (π (QuotientGroup.mk g))]⟩
      map_one' := Subtype.ext (map_one ιB), map_mul' x y := Subtype.ext (map_mul ιB x.1 y.1)
      map_zero' := Subtype.ext (map_zero ιB), map_add' x y := Subtype.ext (map_add ιB x.1 y.1) }
  let σK₀ : PadicHodge.periodFixedField G_bar F L ≃+*
      PadicHodge.periodFixedField G_K F B_cris :=
    RingEquiv.ofBijective fK₀
      ⟨fun _ _ h ↦ Subtype.ext (ιB.injective
          (congrArg (fun u : PadicHodge.periodFixedField G_K F B_cris ↦ (u : B_cris)) h)),
        fun c ↦ by
          obtain ⟨x, hx, hxc⟩ := hK₀ c.1 c.2
          exact ⟨⟨x, hx⟩, Subtype.ext hxc⟩⟩
  let fS : PadicHodge.fontaineDieudonne L ρ_bar →ₛₗ[σK₀.toRingHom] S :=
    { toFun w := ⟨⟨T w.1, hT_inv w⟩, ⟨w, rfl⟩⟩
      map_add' w₁ w₂ := Subtype.ext (Subtype.ext (map_add T w₁.1 w₂.1))
      map_smul' c w := Subtype.ext (Subtype.ext (hT_smul c.1 w.1)) }
  let eS : PadicHodge.fontaineDieudonne L ρ_bar ≃ₛₗ[σK₀.toRingHom] S :=
    LinearEquiv.ofBijective fS
      ⟨fun _ _ h ↦ Subtype.ext (hT_inj (congrArg (fun u : S ↦ (u.1 : B_cris ⊗[F] V)) h)),
        fun u ↦ by
          obtain ⟨w, hw⟩ := u.2
          exact ⟨w, Subtype.ext (Subtype.ext hw)⟩⟩
  have hadm_L := isPeriodAdmissible_of_finiteGalois L ρ_bar
  have hadm_B := isPeriodAdmissible_of_unramified_galois_factor B_cris π ι hι ρ_bar hρ
  have _ : FiniteDimensional (PadicHodge.periodFixedField G_K F B_cris)
      (PadicHodge.fontaineDieudonne B_cris ρ) :=
    PadicHodge.finiteDimensional_fontaineDieudonne B_cris ρ
  have hS_top : S = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← finrank_eq_of_semilinearEquiv σK₀ eS, hadm_L.2, hadm_B.2]
  ext z
  constructor
  · intro hz
    have hmemS : (⟨z, hz⟩ : PadicHodge.fontaineDieudonne B_cris ρ) ∈ S := by
      rw [hS_top]
      exact Submodule.mem_top
    obtain ⟨w, hw⟩ := hmemS
    exact ⟨w.1, w.2, hw⟩
  · rintro ⟨w, hw, rfl⟩
    exact hT_inv ⟨w, hw⟩

/-- Surjectivity of $\eta_\rho \colon V^{G_K} \to D_{\mathrm{cris}}(V)^{\varphi = 1}$ when
$\iota(L^{\overline{G}}) = K_0$ and $L^{\varphi_L = 1} = F$. -/
theorem surjective_invariantsToDcrisFrobeniusFixed (π : (G_K ⧸ I_K) →* G_bar)
    (ι : L →ₐ[F] PadicHodge.periodFixedField I_K F B_cris)
    (hι : ∀ (q : G_K ⧸ I_K) (x : L), ι (π q • x) = q • ι x)
    (hK₀ : ∀ b ∈ PadicHodge.periodFixedField G_K F B_cris,
      ∃ x ∈ PadicHodge.periodFixedField G_bar F L, (ι x : B_cris) = b)
    (φ : B_cris →ₐ[F] B_cris) (hφG : ∀ (g : G_K) (b : B_cris), φ (g • b) = g • φ b)
    (φ_L : L →ₐ[F] L) (hφι : ∀ x : L, φ (ι x : B_cris) = (ι (φ_L x) : B_cris))
    (hφL : ∀ x : L, φ_L x = x → x ∈ Set.range (algebraMap F L)) {ρ : Representation F G_K V}
    (ρ_bar : Representation F G_bar V) (hρ : ∀ g : G_K, ρ g = ρ_bar (π (QuotientGroup.mk g))) :
    Function.Surjective (invariantsToDcrisFrobeniusFixed B_cris φ hφG ρ) := by
  intro u
  let ιB : L →ₐ[F] B_cris := (PadicHodge.periodFixedField I_K F B_cris).val.comp ι
  let z₀ : B_cris ⊗[F] V := u.1.1
  have hz₀ : z₀ ∈ (PadicHodge.fontaineDieudonne B_cris ρ).restrictScalars F := u.1.2
  rw [fontaineDieudonne_eq_galoisFactor B_cris π ι hι hK₀ ρ_bar hρ] at hz₀
  obtain ⟨z, _, hTz⟩ := hz₀
  let bV := Module.Basis.ofVectorSpace F V
  let bL := bV.baseChange L
  have hTz_sum : z₀ = ∑ i ∈ (bL.repr z).support, ιB (bL.repr z i) ⊗ₜ[F] bV i := by
    rw [← hTz]
    conv_lhs => rw [baseChange_repr_sum_tmul bV z, map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl
  have hfrob_eq : ∑ i ∈ (bL.repr z).support, ιB (φ_L (bL.repr z i)) ⊗ₜ[F] bV i =
      ∑ i ∈ (bL.repr z).support, ιB (bL.repr z i) ⊗ₜ[F] bV i := by
    have hu_frob : periodTensorFrobenius B_cris φ z₀ = z₀ :=
      congrArg Subtype.val ((mem_dcrisFrobeniusFixed_iff B_cris φ hφG ρ u.1).mp u.2)
    have hfrob_sum : periodTensorFrobenius B_cris φ z₀ =
        ∑ i ∈ (bL.repr z).support, ιB (φ_L (bL.repr z i)) ⊗ₜ[F] bV i := by
      conv_lhs => rw [hTz_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [periodTensorFrobenius_tmul]
      exact congrArg (fun b : B_cris ↦ b ⊗ₜ[F] bV i) (hφι (bL.repr z i))
    exact hfrob_sum.symm.trans (hu_frob.trans hTz_sum)
  have hcoeff_ex : ∀ i ∈ (bL.repr z).support, ∃ r : F, algebraMap F L r = bL.repr z i :=
    fun i hi ↦ Set.mem_range.mp
      (hφL (bL.repr z i) (ιB.injective (coeff_eq_of_sum_tmul_eq bV hfrob_eq hi)))
  let v₀ : V := ∑ q ∈ (bL.repr z).support.attach, (hcoeff_ex q.1 q.2).choose • bV q.1
  have hu_tmul : z₀ = (1 : B_cris) ⊗ₜ[F] v₀ := by
    rw [hTz_sum, ← Finset.sum_attach (bL.repr z).support]
    simp only [v₀, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    let rq : F := (hcoeff_ex q.1 q.2).choose
    have hq : bL.repr z q.1 = algebraMap F L rq := (hcoeff_ex q.1 q.2).choose_spec.symm
    calc
      ιB (bL.repr z q.1) ⊗ₜ[F] bV q.1 = ιB (algebraMap F L rq) ⊗ₜ[F] bV q.1 :=
        congrArg (fun x : L ↦ ιB x ⊗ₜ[F] bV q.1) hq
      _ = (1 : B_cris) ⊗ₜ[F] (rq • bV q.1) := by
        rw [ιB.commutes, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  have hv₀_inv : v₀ ∈ ρ.invariants := by
    rw [Representation.mem_invariants]
    intro g
    apply injective_one_tmul (F := F) B_cris
    have hg : PadicHodge.periodDiagLin B_cris ρ g z₀ = z₀ :=
      (PadicHodge.mem_fontaineDieudonne_iff B_cris).mp u.1.2 g
    rwa [hu_tmul, PadicHodge.periodDiagLin_tmul, smul_one] at hg
  refine ⟨⟨v₀, hv₀_inv⟩, Subtype.ext (Subtype.ext ?_)⟩
  rw [coe_invariantsToDcrisFrobeniusFixed_apply]
  exact hu_tmul.symm

/-- **Frobenius-Fixed Crystalline Recovery**: $D_{\mathrm{cris}}(V)^{\varphi = 1} \simeq_F V^{G_K}$
when $L^{\varphi_L = 1} = F$. -/
@[expose] noncomputable def dcrisFrobeniusFixedEquiv (π : (G_K ⧸ I_K) →* G_bar)
    (ι : L →ₐ[F] PadicHodge.periodFixedField I_K F B_cris)
    (hι : ∀ (q : G_K ⧸ I_K) (x : L), ι (π q • x) = q • ι x)
    (hK₀ : ∀ b ∈ PadicHodge.periodFixedField G_K F B_cris,
      ∃ x ∈ PadicHodge.periodFixedField G_bar F L, (ι x : B_cris) = b)
    (φ : B_cris →ₐ[F] B_cris) (hφG : ∀ (g : G_K) (b : B_cris), φ (g • b) = g • φ b)
    (φ_L : L →ₐ[F] L) (hφι : ∀ x : L, φ (ι x : B_cris) = (ι (φ_L x) : B_cris))
    (hφL : ∀ x : L, φ_L x = x → x ∈ Set.range (algebraMap F L)) {ρ : Representation F G_K V}
    (ρ_bar : Representation F G_bar V) (hρ : ∀ g : G_K, ρ g = ρ_bar (π (QuotientGroup.mk g))) :
    dcrisFrobeniusFixed B_cris φ hφG ρ ≃ₗ[F] ρ.invariants :=
  (LinearEquiv.ofBijective (invariantsToDcrisFrobeniusFixed B_cris φ hφG ρ)
    ⟨injective_invariantsToDcrisFrobeniusFixed B_cris φ hφG ρ,
      surjective_invariantsToDcrisFrobeniusFixed B_cris π ι hι hK₀ φ hφG φ_L hφι hφL
        ρ_bar hρ⟩).symm

@[simp, grind =]
theorem dcrisFrobeniusFixedEquiv_symm_apply (π : (G_K ⧸ I_K) →* G_bar)
    (ι : L →ₐ[F] PadicHodge.periodFixedField I_K F B_cris)
    (hι : ∀ (q : G_K ⧸ I_K) (x : L), ι (π q • x) = q • ι x)
    (hK₀ : ∀ b ∈ PadicHodge.periodFixedField G_K F B_cris,
      ∃ x ∈ PadicHodge.periodFixedField G_bar F L, (ι x : B_cris) = b)
    (φ : B_cris →ₐ[F] B_cris) (hφG : ∀ (g : G_K) (b : B_cris), φ (g • b) = g • φ b)
    (φ_L : L →ₐ[F] L) (hφι : ∀ x : L, φ (ι x : B_cris) = (ι (φ_L x) : B_cris))
    (hφL : ∀ x : L, φ_L x = x → x ∈ Set.range (algebraMap F L)) {ρ : Representation F G_K V}
    (ρ_bar : Representation F G_bar V) (hρ : ∀ g : G_K, ρ g = ρ_bar (π (QuotientGroup.mk g)))
    (v : ρ.invariants) :
    (((dcrisFrobeniusFixedEquiv B_cris π ι hι hK₀ φ hφG φ_L hφι hφL ρ_bar hρ).symm v :
        (PadicHodge.fontaineDieudonne B_cris ρ).restrictScalars F) : B_cris ⊗[F] V) =
      (1 : B_cris) ⊗ₜ[F] v.1 := rfl

/-- Dimension equality $\dim_F D_{\mathrm{cris}}(V)^{\varphi = 1} = \dim_F V^{G_K}$. -/
theorem finrank_dcrisFrobeniusFixed_eq_invariants (π : (G_K ⧸ I_K) →* G_bar)
    (ι : L →ₐ[F] PadicHodge.periodFixedField I_K F B_cris)
    (hι : ∀ (q : G_K ⧸ I_K) (x : L), ι (π q • x) = q • ι x)
    (hK₀ : ∀ b ∈ PadicHodge.periodFixedField G_K F B_cris,
      ∃ x ∈ PadicHodge.periodFixedField G_bar F L, (ι x : B_cris) = b)
    (φ : B_cris →ₐ[F] B_cris) (hφG : ∀ (g : G_K) (b : B_cris), φ (g • b) = g • φ b)
    (φ_L : L →ₐ[F] L) (hφι : ∀ x : L, φ (ι x : B_cris) = (ι (φ_L x) : B_cris))
    (hφL : ∀ x : L, φ_L x = x → x ∈ Set.range (algebraMap F L)) {ρ : Representation F G_K V}
    (ρ_bar : Representation F G_bar V) (hρ : ∀ g : G_K, ρ g = ρ_bar (π (QuotientGroup.mk g))) :
    Module.finrank F (dcrisFrobeniusFixed B_cris φ hφG ρ) = Module.finrank F ρ.invariants :=
  (dcrisFrobeniusFixedEquiv B_cris π ι hι hK₀ φ hφG φ_L hφι hφL ρ_bar hρ).finrank_eq

end UnramifiedGaloisFactor

/-! ### 3. Sharpness of unramifiedness over $B_{\mathrm{cris}}^{I_K}$ and concrete witnesses -/

section RamifiedSharpness
variable {I_K : Subgroup G_K} [I_K.Normal] (B_cris : Type*) [Field B_cris] [Algebra F B_cris]
  [MulSemiringAction G_K B_cris] [SMulCommClass G_K F B_cris]

/-- **Necessity of Unramifiedness over $B_{\mathrm{cris}}^{I_K}$**: any representation admissible
over $B_{\mathrm{cris}}^{I_K}$ is unramified on $I_K$. -/
theorem isUnramifiedRep_of_admissible_unramified_period {ρ : Representation F G_K V}
    (hadm : PadicHodge.IsPeriodAdmissible (PadicHodge.periodFixedField I_K F B_cris) ρ) :
    IsUnramifiedRep I_K ρ := by
  have _ : FiniteDimensional F V := hadm.1
  let B_nr := PadicHodge.periodFixedField I_K F B_cris
  have hsurj : Function.Surjective (PadicHodge.fontaineComparisonMap B_nr ρ) :=
    ((PadicHodge.isPeriodAdmissible_iff_bijective_comparisonMap B_nr ρ).mp hadm).2
  rw [isUnramifiedRep_iff]
  intro g hg
  ext v
  apply injective_one_tmul (F := F) B_nr
  obtain ⟨t, ht⟩ := hsurj ((1 : B_nr) ⊗ₜ[F] v)
  obtain ⟨s, rfl⟩ := TensorProduct.exists_finset t
  have hact_lhs : PadicHodge.periodDiagLin B_nr ρ g
      (PadicHodge.fontaineComparisonMap B_nr ρ (∑ p ∈ s, p.1 ⊗ₜ p.2)) =
      PadicHodge.fontaineComparisonMap B_nr ρ (∑ p ∈ s, p.1 ⊗ₜ p.2) := by
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [PadicHodge.fontaineComparisonMap_tmul, PadicHodge.periodDiagLin_smul]
    have hg_p1 : g • p.1 = p.1 :=
      Subtype.ext ((PadicHodge.mem_periodFixedField_iff I_K F B_cris).mp p.1.2 ⟨g, hg⟩)
    rw [hg_p1, (PadicHodge.mem_fontaineDieudonne_iff B_nr).mp p.2.2 g]
  rw [ht, PadicHodge.periodDiagLin_tmul, smul_one] at hact_lhs
  simpa using hact_lhs

/-- **Ramified Non-Admissibility Sharpness Theorem**: a ramified representation on $I_K$ cannot be
admissible over the unramified period field $B_{\mathrm{cris}}^{I_K}$. -/
theorem not_admissible_over_unramified_period_of_ramified {ρ : Representation F G_K V}
    (hram : ¬ IsUnramifiedRep I_K ρ) :
    ¬ PadicHodge.IsPeriodAdmissible (PadicHodge.periodFixedField I_K F B_cris) ρ :=
  fun hadm ↦ hram (isUnramifiedRep_of_admissible_unramified_period B_cris hadm)

end RamifiedSharpness

end UnramifiedCrystallineAdmissibility

section ConcreteQuadraticWitnesses

/-- The rational number $2 \in \mathbb{Q}$ is not a square in $\mathbb{Q}$. -/
theorem not_isSquare_two_rat : ¬ IsSquare (2 : ℚ) := by
  have hcast : (2 : ℚ) = ((2 : ℤ) : ℚ) := by norm_num
  rw [hcast, Rat.isSquare_intCast_iff]
  rintro ⟨z, hz⟩
  have h1 : z ≤ 1 := by
    by_contra hgt
    have hsq : 4 ≤ z * z := by nlinarith
    omega
  have h2 : -1 ≤ z := by
    by_contra hlt
    have hsq' : 4 ≤ z * z := by nlinarith
    omega
  have hcases : z = -1 ∨ z = 0 ∨ z = 1 := by omega
  rcases hcases with rfl | rfl | rfl
  · omega
  · omega
  · omega

/-- The rational quadratic field $\mathbb{Q}(\sqrt{2}) = \mathbb{Q}[\omega] / (\omega^2 - 2)$. -/
@[expose] def QuadRatSqrtTwo : Type := QuadraticAlgebra ℚ 2 0

/-- Field structure on $\mathbb{Q}(\sqrt{2})$ over $\mathbb{Q}$. -/
noncomputable instance instFieldQuadRatSqrtTwo : Field QuadRatSqrtTwo :=
  let _ : Fact (∀ r : ℚ, r ^ 2 ≠ (2 : ℚ) + 0 * r) :=
    ⟨fun r hr ↦ not_isSquare_two_rat ⟨r, by linarith [sq r]⟩⟩
  inferInstanceAs (Field (QuadraticAlgebra ℚ 2 0))

/-- Canonical $\mathbb{Q}$-algebra structure on $\mathbb{Q}(\sqrt{2})$. -/
noncomputable instance instAlgebraRatQuadRatSqrtTwo : Algebra ℚ QuadRatSqrtTwo :=
  inferInstanceAs (Algebra ℚ (QuadraticAlgebra ℚ 2 0))

/-- Galois action of $\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$ on $\mathbb{Q}(\sqrt{2})$. -/
@[expose] noncomputable def quadZModTwoEquiv (g : Multiplicative (ZMod 2)) :
    QuadRatSqrtTwo ≃ₐ[ℚ] QuadRatSqrtTwo :=
  if Multiplicative.toAdd g = 0 then AlgEquiv.refl
  else (QuadraticAlgebra.starAlgEquiv : QuadraticAlgebra ℚ 2 0 ≃ₐ[ℚ] QuadraticAlgebra ℚ 2 0)

/-- `MulSemiringAction` of $\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$ on
$\mathbb{Q}(\sqrt{2})$. -/
noncomputable instance instMulSemiringActionZModTwoQuadRatSqrtTwo :
    MulSemiringAction (Multiplicative (ZMod 2)) QuadRatSqrtTwo where
  smul g x := quadZModTwoEquiv g x
  one_smul _ := rfl
  mul_smul g₁ g₂ x := by
    let σ : QuadRatSqrtTwo ≃ₐ[ℚ] QuadRatSqrtTwo :=
      (QuadraticAlgebra.starAlgEquiv : QuadraticAlgebra ℚ 2 0 ≃ₐ[ℚ] QuadraticAlgebra ℚ 2 0)
    change (if Multiplicative.toAdd g₁ + Multiplicative.toAdd g₂ = 0 then AlgEquiv.refl else σ) x =
      (if Multiplicative.toAdd g₁ = 0 then AlgEquiv.refl else σ)
        ((if Multiplicative.toAdd g₂ = 0 then AlgEquiv.refl else σ) x)
    generalize Multiplicative.toAdd g₁ = a₁
    generalize Multiplicative.toAdd g₂ = a₂
    fin_cases a₁
    · fin_cases a₂
      · rfl
      · rfl
    · fin_cases a₂
      · rfl
      · let y : QuadraticAlgebra ℚ 2 0 := x
        exact (star_star y).symm
  smul_zero g := map_zero (quadZModTwoEquiv g)
  smul_add g x y := map_add (quadZModTwoEquiv g) x y
  smul_one g := map_one (quadZModTwoEquiv g)
  smul_mul g x y := map_mul (quadZModTwoEquiv g) x y

/-- $\mathbb{Q}$-linearity of the $\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$-action. -/
@[expose] instance instSMulCommClassZModTwoRatQuadRatSqrtTwo :
    SMulCommClass (Multiplicative (ZMod 2)) ℚ QuadRatSqrtTwo where
  smul_comm g q x := map_smul (quadZModTwoEquiv g) q x

/-- Faithfulness of the $\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$-action on
$\mathbb{Q}(\sqrt{2})$. -/
@[expose] instance instFaithfulSMulZModTwoQuadRatSqrtTwo :
    FaithfulSMul (Multiplicative (ZMod 2)) QuadRatSqrtTwo where
  eq_of_smul_eq_smul {g₁ g₂} h := by
    let ω₀ : QuadRatSqrtTwo := (⟨0, 1⟩ : QuadraticAlgebra ℚ 2 0)
    have hω : quadZModTwoEquiv g₁ ω₀ = quadZModTwoEquiv g₂ ω₀ := h ω₀
    apply Multiplicative.toAdd.injective
    let σ : QuadRatSqrtTwo ≃ₐ[ℚ] QuadRatSqrtTwo :=
      (QuadraticAlgebra.starAlgEquiv : QuadraticAlgebra ℚ 2 0 ≃ₐ[ℚ] QuadraticAlgebra ℚ 2 0)
    change (if Multiplicative.toAdd g₁ = 0 then AlgEquiv.refl else σ) ω₀ =
      (if Multiplicative.toAdd g₂ = 0 then AlgEquiv.refl else σ) ω₀ at hω
    generalize Multiplicative.toAdd g₁ = a₁ at hω ⊢
    generalize Multiplicative.toAdd g₂ = a₂ at hω ⊢
    have him := congrArg (fun z : QuadraticAlgebra ℚ 2 0 ↦ z.im) hω
    fin_cases a₁
    · fin_cases a₂
      · rfl
      · change (1 : ℚ) = -(1 : ℚ) at him
        norm_num at him
    · fin_cases a₂
      · change -(1 : ℚ) = (1 : ℚ) at him
        norm_num at him
      · rfl

/-- Non-trivial $2$-dimensional coordinate-swap representation of $\Gamma_2$ on $\mathbb{Q}^2$. -/
@[expose] def quadSwapRep : Representation ℚ (Multiplicative (ZMod 2)) (Fin 2 → ℚ) where
  toFun g := if Multiplicative.toAdd g = 0 then LinearMap.id else
    { toFun v := fun i ↦ v (Equiv.swap (0 : Fin 2) 1 i), map_add' _ _ := rfl, map_smul' _ _ := rfl }
  map_one' := rfl
  map_mul' g₁ g₂ := LinearMap.ext fun v ↦ funext fun i ↦ by
    let sw : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) :=
      { toFun u := fun j ↦ u (Equiv.swap (0 : Fin 2) 1 j), map_add' _ _ := rfl,
        map_smul' _ _ := rfl }
    change (if Multiplicative.toAdd g₁ + Multiplicative.toAdd g₂ = 0 then
        LinearMap.id else sw) v i =
      (if Multiplicative.toAdd g₁ = 0 then LinearMap.id else sw)
        ((if Multiplicative.toAdd g₂ = 0 then LinearMap.id else sw) v) i
    generalize Multiplicative.toAdd g₁ = a₁
    generalize Multiplicative.toAdd g₂ = a₂
    fin_cases a₁
    · fin_cases a₂
      · rfl
      · rfl
    · fin_cases a₂
      · rfl
      · change v i = v (Equiv.swap (0 : Fin 2) 1 (Equiv.swap (0 : Fin 2) 1 i))
        rw [Equiv.swap_apply_self]

@[simp, grind =]
theorem quadSwapRep_apply (g : Multiplicative (ZMod 2)) (v : Fin 2 → ℚ) (i : Fin 2) :
    quadSwapRep g v i =
      if Multiplicative.toAdd g = 0 then v i else v (Equiv.swap (0 : Fin 2) 1 i) := by
  let sw : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) :=
    { toFun u := fun j ↦ u (Equiv.swap (0 : Fin 2) 1 j), map_add' _ _ := rfl, map_smul' _ _ := rfl }
  change (if Multiplicative.toAdd g = 0 then LinearMap.id else sw) v i =
    if Multiplicative.toAdd g = 0 then v i else v (Equiv.swap (0 : Fin 2) 1 i)
  generalize Multiplicative.toAdd g = a
  fin_cases a
  · rfl
  · rfl

/-- Non-triviality of `quadSwapRep`. -/
theorem quadSwapRep_ne_one : quadSwapRep ≠ 1 := by
  intro h
  let g₀ : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  let e₀ : Fin 2 → ℚ := fun i ↦ if i = 0 then 1 else 0
  have heval : quadSwapRep g₀ e₀ 0 =
      (1 : Representation ℚ (Multiplicative (ZMod 2)) (Fin 2 → ℚ)) g₀ e₀ 0 := by rw [h]
  rw [quadSwapRep_apply] at heval
  have hg₀ : Multiplicative.toAdd g₀ ≠ 0 := one_ne_zero
  have hswap : Equiv.swap (0 : Fin 2) 1 0 = 1 := Equiv.swap_apply_left 0 1
  have h10 : (1 : Fin 2) ≠ 0 := by omega
  simp only [hg₀, ↓reduceIte, hswap, e₀, h10] at heval
  exact zero_ne_one heval

/-- **Unconditional Quadratic Descent Witness**: `isPeriodAdmissible_of_finiteGalois` instantiated
on $\mathbb{Q}(\sqrt{2}) / \mathbb{Q}$ and the $2$-dimensional representation `quadSwapRep`. -/
private theorem nonvacuity_unramifiedGaloisDescent :
    PadicHodge.IsPeriodAdmissible QuadRatSqrtTwo quadSwapRep ∧
      Module.finrank (PadicHodge.periodFixedField (Multiplicative (ZMod 2)) ℚ QuadRatSqrtTwo)
        (PadicHodge.fontaineDieudonne QuadRatSqrtTwo quadSwapRep) = 2 ∧
      quadSwapRep ≠ 1 := by
  have hadm := isPeriodAdmissible_of_finiteGalois QuadRatSqrtTwo quadSwapRep
  refine ⟨hadm, ?_, quadSwapRep_ne_one⟩
  rw [hadm.2, Module.finrank_fin_fun]

/-- Normal inertia subgroup $I_{\mathrm{quad}} = \{1\} \times \Gamma_2$ inside
$\Gamma_2 \times \Gamma_2$. -/
@[expose] def quadInertiaSubgroup : Subgroup (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) :=
  (MonoidHom.fst (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))).ker

/-- Normality of `quadInertiaSubgroup`. -/
@[expose] instance instNormalQuadInertiaSubgroup : quadInertiaSubgroup.Normal :=
  MonoidHom.normal_ker (MonoidHom.fst (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)))

/-- Unramified $(\Gamma_2 \times \Gamma_2)$-action on $\mathbb{Q}(\sqrt{2})$ via first
projection. -/
noncomputable instance instMulSemiringActionProdQuadRatSqrtTwo :
    MulSemiringAction (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) QuadRatSqrtTwo :=
  MulSemiringAction.compHom QuadRatSqrtTwo
    (MonoidHom.fst (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)))

/-- $\mathbb{Q}$-linearity of the $(\Gamma_2 \times \Gamma_2)$-action on $\mathbb{Q}(\sqrt{2})$. -/
@[expose] instance instSMulCommClassProdRatQuadRatSqrtTwo :
    SMulCommClass (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ℚ QuadRatSqrtTwo where
  smul_comm g q x := smul_comm g.1 q x

/-- Concrete $2$-dimensional ramified representation on $\Gamma_2 \times \Gamma_2$. -/
@[expose] def quadRamifiedRep :
    Representation ℚ (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) (Fin 2 → ℚ) :=
  quadSwapRep.comp (MonoidHom.snd (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)))

@[simp, grind =]
theorem quadRamifiedRep_apply
    (g : Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) (v : Fin 2 → ℚ) :
    quadRamifiedRep g v = quadSwapRep g.2 v := rfl

/-- `quadRamifiedRep` is ramified on `quadInertiaSubgroup`. -/
theorem not_isUnramifiedRep_quadRamifiedRep :
    ¬ IsUnramifiedRep quadInertiaSubgroup quadRamifiedRep := by
  rw [isUnramifiedRep_iff]
  intro hunr
  apply quadSwapRep_ne_one
  refine MonoidHom.ext fun g ↦ LinearMap.ext fun v ↦ funext fun i ↦ ?_
  by_cases hg : Multiplicative.toAdd g = 0
  · have hg1 : g = 1 := Multiplicative.toAdd.injective hg
    subst hg1
    simp
  · have hid := hunr (1, g) (rfl : ((1 : Multiplicative (ZMod 2)), g) ∈ quadInertiaSubgroup)
    simpa [quadRamifiedRep_apply] using congrFun (LinearMap.congr_fun hid v) i

/-- **Concrete Ramified Sharpness Counterexample**: `quadRamifiedRep` is not admissible over
$\mathbb{Q}(\sqrt{2})^{I_{\mathrm{quad}}}$. -/
theorem not_isPeriodAdmissible_quadRamifiedRep :
    ¬ PadicHodge.IsPeriodAdmissible
      (PadicHodge.periodFixedField quadInertiaSubgroup ℚ QuadRatSqrtTwo) quadRamifiedRep :=
  not_admissible_over_unramified_period_of_ramified QuadRatSqrtTwo
    not_isUnramifiedRep_quadRamifiedRep

end ConcreteQuadraticWitnesses

end PaperLib.FontaineTheory.UnramifiedGaloisDescent
