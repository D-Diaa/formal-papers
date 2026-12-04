module

public import PaperLib.NumberTheory.LanglandsTrace.AdelicParabolic.BlockParabolic
public import PaperLib.RepresentationTheory.TwistedTraceGeometricElliptic.TwistedAutomorphicKernel
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Parabolic
public import TauCeti.Topology.Algebra.Group.ContinuousAut.Basic

import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-!
# Theta-Stable Subgroups, Dynamic Cocharacters, and Twisted Constant Terms

This module establishes the $\theta$-stable subgroup, dynamic cocharacter naturality, and global
twisted parabolic constant-term annihilation machinery needed for the elliptic geometric side of
the twisted Arthur–Selberg trace formula under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Theta-stable subgroups**:
   Defines `AutomorphicForm.IsThetaStableSubgroup` ($\theta(H) = H$) together with pointwise
   membership characterizations, closure under inversion and intersection, restriction
   isomorphisms (`IsThetaStableSubgroup.restrictMulEquiv`,
   `IsThetaStableSubgroup.continuousAut`, `IsThetaStableSubgroup.rightCosetQuotientEquiv`),
   and non-degenerate positive/negative witnesses on `Multiplicative ℤ` and
   $\mathrm{GL}_2(\mathbb{Z}/3\mathbb{Z})$.
2. **Dynamic cocharacter naturality**:
   Proves pullback and $\theta$-stability directly for `TauCeti.Cocharacter.parabolic`,
   `TauCeti.Cocharacter.levi`, `TauCeti.Cocharacter.unipotent`, and `TauCeti.Cocharacter.limit`
   along Hopf-algebra automorphisms over an arbitrary commutative base ring.
3. **Twisted parabolic constant terms and kernel unipotent killing**:
   Defines `AutomorphicForm.twistedParabolicConstantTerm`, proves linearity and comparison with
   the untwisted constant term when $\theta$ stabilizes $(N, \Gamma_N, \mu_N)$, proves
   cuspidality preservation under `AutomorphicForm.twistedRightConv`, and proves unipotent
   integral annihilation for `AutomorphicForm.twistedAutomorphicKernel`.
-/

public section

noncomputable section

namespace AutomorphicForm

/-! ### 1. Theta-Stable Subgroups and Dynamic Cocharacter Naturality -/

section ThetaStableSubgroup

variable {G : Type*} [Group G]

/-- A subgroup $H \le G$ is **$\theta$-stable** under an automorphism $\theta \in \mathrm{Aut}(G)$
when $\theta(H) = H$. -/
def IsThetaStableSubgroup (θ : G ≃* G) (H : Subgroup G) : Prop :=
  H.map (θ : G →* G) = H

/-- Unfolding formula for `AutomorphicForm.IsThetaStableSubgroup`. -/
theorem isThetaStableSubgroup_def (θ : G ≃* G) (H : Subgroup G) :
    IsThetaStableSubgroup θ H = (H.map (θ : G →* G) = H) := by rfl

/-- Equivalence characterization for `AutomorphicForm.IsThetaStableSubgroup`. -/
@[simp, grind =]
theorem isThetaStableSubgroup_iff (θ : G ≃* G) (H : Subgroup G) :
    IsThetaStableSubgroup θ H ↔ H.map (θ : G →* G) = H := by rfl

/-- Pointwise membership characterization of $\theta$-stability: $\theta(H) = H$ if and only if
$\theta(g) \in H \iff g \in H$ for all $g \in G$. -/
theorem IsThetaStableSubgroup.iff_forall_mem {θ : G ≃* G} {H : Subgroup G} :
    IsThetaStableSubgroup θ H ↔ ∀ g : G, θ g ∈ H ↔ g ∈ H := by
  rw [isThetaStableSubgroup_iff]
  refine ⟨fun h g ↦ ⟨fun hg ↦ ?_, fun hg ↦ h ▸ Subgroup.mem_map.mpr ⟨g, hg, rfl⟩⟩, fun h ↦ ?_⟩
  · obtain ⟨x, hx, hxg⟩ := Subgroup.mem_map.mp (by rwa [h] : θ g ∈ H.map (θ : G →* G))
    rwa [← θ.injective hxg]
  · ext y
    refine ⟨fun hy ↦ ?_, fun hy ↦ Subgroup.mem_map.mpr
      ⟨θ.symm y, (h (θ.symm y)).mp (by rwa [θ.apply_symm_apply]), θ.apply_symm_apply y⟩⟩
    obtain ⟨x, hx, hxy⟩ := Subgroup.mem_map.mp hy
    exact hxy ▸ (h x).mpr hx

/-- A $\theta$-stable subgroup is preserved in the forward direction by $\theta$. -/
theorem IsThetaStableSubgroup.apply_mem {θ : G ≃* G} {H : Subgroup G}
    (hH : IsThetaStableSubgroup θ H) {g : G} (hg : g ∈ H) : θ g ∈ H :=
  (IsThetaStableSubgroup.iff_forall_mem.mp hH g).mpr hg

/-- A $\theta$-stable subgroup is preserved in the backward direction by $\theta^{-1}$. -/
theorem IsThetaStableSubgroup.symm_apply_mem {θ : G ≃* G} {H : Subgroup G}
    (hH : IsThetaStableSubgroup θ H) {g : G} (hg : g ∈ H) : θ.symm g ∈ H :=
  (IsThetaStableSubgroup.iff_forall_mem.mp hH (θ.symm g)).mp (by rwa [θ.apply_symm_apply])

/-- Every subgroup is stable under the identity automorphism. -/
theorem IsThetaStableSubgroup.refl (H : Subgroup G) :
    IsThetaStableSubgroup (MulEquiv.refl G) H :=
  IsThetaStableSubgroup.iff_forall_mem.mpr fun _ ↦ Iff.rfl

/-- Stability under $\theta$ implies stability under $\theta^{-1}$. -/
theorem IsThetaStableSubgroup.symm {θ : G ≃* G} {H : Subgroup G}
    (hH : IsThetaStableSubgroup θ H) : IsThetaStableSubgroup θ.symm H := by
  rw [IsThetaStableSubgroup.iff_forall_mem]
  exact fun g ↦ ⟨fun hg ↦ by have h := hH.apply_mem hg; rwa [θ.apply_symm_apply] at h,
    fun hg ↦ hH.symm_apply_mem hg⟩

/-- The intersection of two $\theta$-stable subgroups is $\theta$-stable. -/
theorem IsThetaStableSubgroup.inf {θ : G ≃* G} {H₁ H₂ : Subgroup G}
    (h₁ : IsThetaStableSubgroup θ H₁) (h₂ : IsThetaStableSubgroup θ H₂) :
    IsThetaStableSubgroup θ (H₁ ⊓ H₂) := by
  rw [IsThetaStableSubgroup.iff_forall_mem]; intro g
  simp only [Subgroup.mem_inf, IsThetaStableSubgroup.iff_forall_mem.mp h₁ g,
    IsThetaStableSubgroup.iff_forall_mem.mp h₂ g]

/-- Restriction of $\theta$ to an automorphism of any $\theta$-stable subgroup $H \le G$. -/
def IsThetaStableSubgroup.restrictMulEquiv {θ : G ≃* G} {H : Subgroup G}
    (hH : IsThetaStableSubgroup θ H) : H ≃* H where
  toFun x := ⟨θ x.1, hH.apply_mem x.2⟩
  invFun x := ⟨θ.symm x.1, hH.symm_apply_mem x.2⟩
  left_inv x := Subtype.ext (θ.symm_apply_apply x.1)
  right_inv x := Subtype.ext (θ.apply_symm_apply x.1)
  map_mul' x y := Subtype.ext (map_mul θ x.1 y.1)

/-- Coercion formula for `IsThetaStableSubgroup.restrictMulEquiv`. -/
@[simp, grind =]
theorem IsThetaStableSubgroup.coe_restrictMulEquiv_apply {θ : G ≃* G} {H : Subgroup G}
    (hH : IsThetaStableSubgroup θ H) (x : H) : (hH.restrictMulEquiv x : G) = θ (x : G) := by rfl

/-- Inverse coercion formula for `IsThetaStableSubgroup.restrictMulEquiv`. -/
@[simp, grind =]
theorem IsThetaStableSubgroup.coe_restrictMulEquiv_symm_apply {θ : G ≃* G} {H : Subgroup G}
    (hH : IsThetaStableSubgroup θ H) (x : H) :
    ((hH.restrictMulEquiv).symm x : G) = θ.symm (x : G) := by rfl

/-- Continuous restriction of a `TauCeti.ContinuousAut` to any $\theta$-stable subgroup equipped
with the subspace topology. -/
def IsThetaStableSubgroup.continuousAut [TopologicalSpace G]
    {θc : TauCeti.ContinuousAut G} {H : Subgroup G}
    (hH : IsThetaStableSubgroup (θc : G ≃* G) H) : TauCeti.ContinuousAut H where
  toMulEquiv := hH.restrictMulEquiv
  continuous_toFun :=
    (θc.continuous.comp continuous_subtype_val).subtype_mk fun x ↦ hH.apply_mem x.2
  continuous_invFun :=
    (θc.symm.continuous.comp continuous_subtype_val).subtype_mk fun x ↦ hH.symm_apply_mem x.2

/-- Underlying `MulEquiv` of `IsThetaStableSubgroup.continuousAut`. -/
@[simp, grind =]
theorem IsThetaStableSubgroup.toMulEquiv_continuousAut [TopologicalSpace G]
    {θc : TauCeti.ContinuousAut G} {H : Subgroup G}
    (hH : IsThetaStableSubgroup (θc : G ≃* G) H) :
    (hH.continuousAut : H ≃* H) = hH.restrictMulEquiv := by rfl

/-- Coercion formula for `IsThetaStableSubgroup.continuousAut`. -/
@[simp, grind =]
theorem IsThetaStableSubgroup.coe_continuousAut_apply [TopologicalSpace G]
    {θc : TauCeti.ContinuousAut G} {H : Subgroup G}
    (hH : IsThetaStableSubgroup (θc : G ≃* G) H) (x : H) :
    (hH.continuousAut x : G) = θc (x : G) := by rfl

/-- Inverse coercion formula for `IsThetaStableSubgroup.continuousAut`. -/
@[simp, grind =]
theorem IsThetaStableSubgroup.coe_continuousAut_symm_apply [TopologicalSpace G]
    {θc : TauCeti.ContinuousAut G} {H : Subgroup G}
    (hH : IsThetaStableSubgroup (θc : G ≃* G) H) (x : H) :
    ((hH.continuousAut).symm x : G) = θc.symm (x : G) := by rfl

/-- Induced bijection on right-coset spaces $\Gamma_N \backslash N$ when $\theta$ stabilizes both
$N$ and $\Gamma_N \le N$. -/
def IsThetaStableSubgroup.rightCosetQuotientEquiv {θ : G ≃* G} {N : Subgroup G}
    (hN : IsThetaStableSubgroup θ N) {ΓN : Subgroup N}
    (hΓN : IsThetaStableSubgroup hN.restrictMulEquiv ΓN) :
    RightCosetQuotient ΓN ≃ RightCosetQuotient ΓN where
  toFun := Quotient.map' hN.restrictMulEquiv fun _ _ h ↦ by
    rw [QuotientGroup.rightRel_apply] at h ⊢; simpa only [map_mul, map_inv] using hΓN.apply_mem h
  invFun := Quotient.map' hN.restrictMulEquiv.symm fun _ _ h ↦ by
    rw [QuotientGroup.rightRel_apply] at h ⊢
    simpa only [map_mul, map_inv] using hΓN.symm_apply_mem h
  left_inv z := Quotient.inductionOn z fun x ↦
    congrArg (Quotient.mk _) (hN.restrictMulEquiv.symm_apply_apply x)
  right_inv z := Quotient.inductionOn z fun x ↦
    congrArg (Quotient.mk _) (hN.restrictMulEquiv.apply_symm_apply x)

/-- Coset action of `IsThetaStableSubgroup.rightCosetQuotientEquiv`. -/
@[simp, grind =]
theorem IsThetaStableSubgroup.rightCosetQuotientEquiv_mk {θ : G ≃* G} {N : Subgroup G}
    (hN : IsThetaStableSubgroup θ N) {ΓN : Subgroup N}
    (hΓN : IsThetaStableSubgroup hN.restrictMulEquiv ΓN) (n : N) :
    hN.rightCosetQuotientEquiv hΓN (Quotient.mk _ n) =
      Quotient.mk _ (hN.restrictMulEquiv n) := by rfl

/-- Inverse coset action of `IsThetaStableSubgroup.rightCosetQuotientEquiv`. -/
@[simp, grind =]
theorem IsThetaStableSubgroup.rightCosetQuotientEquiv_symm_mk {θ : G ≃* G} {N : Subgroup G}
    (hN : IsThetaStableSubgroup θ N) {ΓN : Subgroup N}
    (hΓN : IsThetaStableSubgroup hN.restrictMulEquiv ΓN) (n : N) :
    (hN.rightCosetQuotientEquiv hΓN).symm (Quotient.mk _ n) =
      Quotient.mk _ (hN.restrictMulEquiv.symm n) := by rfl

end ThetaStableSubgroup

section DynamicCocharacterStability

private theorem mapDomain_genericPoint {R H₁ H₂ A : Type*} [CommSemiring R] [Semiring H₁]
    [Semiring H₂] [Bialgebra R H₁] [Bialgebra R H₂] [CommSemiring A] [Algebra R A]
    (φ : H₁ →ₐc[R] H₂) (l : H₂ →ₐc[R] LaurentPolynomial R) :
    BialgHom.mapDomain (A := LaurentPolynomial A) φ (TauCeti.Cocharacter.genericPoint A l) =
      TauCeti.Cocharacter.genericPoint A (l.comp φ) := by
  apply WithConv.ofConv_injective
  rw [BialgHom.mapDomain_apply, WithConv.ofConv_toConv,
    TauCeti.Cocharacter.genericPoint_ofConv, TauCeti.Cocharacter.genericPoint_ofConv,
    BialgHom.comp_toAlgHom, AlgHom.comp_assoc]

private theorem mapDomain_constPoint {R H₁ H₂ A : Type*} [CommSemiring R] [Semiring H₁]
    [Semiring H₂] [Bialgebra R H₁] [Bialgebra R H₂] [CommSemiring A] [Algebra R A]
    (φ : H₁ →ₐc[R] H₂) (g : WithConv (H₂ →ₐ[R] A)) :
    BialgHom.mapDomain (A := LaurentPolynomial A) φ (TauCeti.Cocharacter.constPoint A g) =
      TauCeti.Cocharacter.constPoint A (BialgHom.mapDomain (A := A) φ g) := by
  apply WithConv.ofConv_injective
  rw [BialgHom.mapDomain_apply, TauCeti.Cocharacter.constPoint_apply, WithConv.ofConv_toConv,
    TauCeti.Cocharacter.constPoint_apply, WithConv.ofConv_toConv, BialgHom.mapDomain_apply,
    WithConv.ofConv_toConv, AlgHom.comp_assoc]

private theorem conjugate_mapDomainMulEquiv {R H₁ H₂ A : Type*} [CommSemiring R] [Semiring H₁]
    [Semiring H₂] [_root_.HopfAlgebra R H₁] [_root_.HopfAlgebra R H₂]
    [CommSemiring A] [Algebra R A] (α : H₁ ≃ₐc[R] H₂)
    (l : H₂ →ₐc[R] LaurentPolynomial R) (g : WithConv (H₂ →ₐ[R] A)) :
    TauCeti.Cocharacter.conjugate A (l.comp (α : H₁ →ₐc[R] H₂))
        (BialgEquiv.mapDomainMulEquiv (A := A) α g) =
      BialgEquiv.mapDomainMulEquiv (A := LaurentPolynomial A) α
        (TauCeti.Cocharacter.conjugate A l g) := by
  rw [TauCeti.Cocharacter.conjugate_apply, TauCeti.Cocharacter.conjugate_apply,
    BialgEquiv.mapDomainMulEquiv_apply, BialgEquiv.mapDomainMulEquiv_apply,
    map_mul, map_mul, map_inv, mapDomain_genericPoint, mapDomain_constPoint]

/-- Pullback of a dynamic parabolic subgroup `TauCeti.Cocharacter.parabolic` along a bialgebra
equivalence `α` equals the dynamic parabolic subgroup attached to `l.comp α`. -/
theorem mem_cocharacterParabolic_mapDomainMulEquiv_iff {R H₁ H₂ A : Type*} [CommSemiring R]
    [Semiring H₁] [Semiring H₂] [_root_.HopfAlgebra R H₁] [_root_.HopfAlgebra R H₂]
    [CommSemiring A] [Algebra R A] (α : H₁ ≃ₐc[R] H₂)
    (l : H₂ →ₐc[R] LaurentPolynomial R) (g : WithConv (H₂ →ₐ[R] A)) :
    BialgEquiv.mapDomainMulEquiv (A := A) α g ∈
        TauCeti.Cocharacter.parabolic A (l.comp (α : H₁ →ₐc[R] H₂)) ↔
      g ∈ TauCeti.Cocharacter.parabolic A l := by
  rw [TauCeti.Cocharacter.mem_parabolic_iff, TauCeti.Cocharacter.mem_parabolic_iff]
  constructor
  · rintro ⟨F, hF⟩
    refine ⟨BialgEquiv.mapDomainMulEquiv (A := Polynomial A) α.symm F, ?_⟩
    rw [BialgEquiv.mapDomainMulEquiv_apply, ← BialgHom.mapDomain_ofPolyPoint, hF,
      conjugate_mapDomainMulEquiv,
      ← BialgEquiv.mapDomainMulEquiv_symm_apply (A := LaurentPolynomial A) α,
      (BialgEquiv.mapDomainMulEquiv (A := LaurentPolynomial A) α).symm_apply_apply]
  · rintro ⟨F, hF⟩
    refine ⟨BialgEquiv.mapDomainMulEquiv (A := Polynomial A) α F, ?_⟩
    rw [BialgEquiv.mapDomainMulEquiv_apply, ← BialgHom.mapDomain_ofPolyPoint, hF,
      ← BialgEquiv.mapDomainMulEquiv_apply, ← conjugate_mapDomainMulEquiv]

/-- Pullback of a dynamic Levi subgroup `TauCeti.Cocharacter.levi` along a bialgebra equivalence
`α` equals the dynamic Levi subgroup attached to `l.comp α`. -/
theorem mem_cocharacterLevi_mapDomainMulEquiv_iff {R H₁ H₂ A : Type*} [CommSemiring R]
    [Semiring H₁] [Semiring H₂] [_root_.HopfAlgebra R H₁] [_root_.HopfAlgebra R H₂]
    [CommSemiring A] [Algebra R A] (α : H₁ ≃ₐc[R] H₂)
    (l : H₂ →ₐc[R] LaurentPolynomial R) (g : WithConv (H₂ →ₐ[R] A)) :
    BialgEquiv.mapDomainMulEquiv (A := A) α g ∈
        TauCeti.Cocharacter.levi A (l.comp (α : H₁ →ₐc[R] H₂)) ↔
      g ∈ TauCeti.Cocharacter.levi A l := by
  rw [TauCeti.Cocharacter.mem_levi_iff, TauCeti.Cocharacter.mem_levi_iff,
    conjugate_mapDomainMulEquiv, BialgEquiv.mapDomainMulEquiv_apply,
    BialgEquiv.mapDomainMulEquiv_apply, ← mapDomain_constPoint,
    ← BialgEquiv.mapDomainMulEquiv_apply (A := LaurentPolynomial A) α,
    ← BialgEquiv.mapDomainMulEquiv_apply (A := LaurentPolynomial A) α,
    (BialgEquiv.mapDomainMulEquiv (A := LaurentPolynomial A) α).injective.eq_iff]

/-- Naturality of the dynamic limit homomorphism `TauCeti.Cocharacter.limit` under pullback along
a bialgebra equivalence `α`. -/
theorem limit_cocharacter_mapDomainMulEquiv {R H₁ H₂ A : Type*} [CommSemiring R]
    [Semiring H₁] [Semiring H₂] [_root_.HopfAlgebra R H₁] [_root_.HopfAlgebra R H₂]
    [CommSemiring A] [Algebra R A] (α : H₁ ≃ₐc[R] H₂)
    (l : H₂ →ₐc[R] LaurentPolynomial R) {g : WithConv (H₂ →ₐ[R] A)}
    (hg : g ∈ TauCeti.Cocharacter.parabolic A l) :
    TauCeti.Cocharacter.limit A (l.comp (α : H₁ →ₐc[R] H₂))
        ⟨BialgEquiv.mapDomainMulEquiv (A := A) α g,
          (mem_cocharacterParabolic_mapDomainMulEquiv_iff α l g).mpr hg⟩ =
      BialgEquiv.mapDomainMulEquiv (A := A) α (TauCeti.Cocharacter.limit A l ⟨g, hg⟩) := by
  have hext : TauCeti.Cocharacter.extend A (l.comp (α : H₁ →ₐc[R] H₂))
      ⟨BialgEquiv.mapDomainMulEquiv (A := A) α g,
        (mem_cocharacterParabolic_mapDomainMulEquiv_iff α l g).mpr hg⟩ =
      BialgHom.mapDomain (A := Polynomial A) (α : H₁ →ₐc[R] H₂)
        (TauCeti.Cocharacter.extend A l ⟨g, hg⟩) := by
    apply TauCeti.Cocharacter.extend_unique
    rw [← BialgHom.mapDomain_ofPolyPoint, TauCeti.Cocharacter.ofPolyPoint_extend,
      ← BialgEquiv.mapDomainMulEquiv_apply (A := LaurentPolynomial A) α,
      ← conjugate_mapDomainMulEquiv]
  rw [TauCeti.Cocharacter.limit_apply, TauCeti.Cocharacter.limit_apply, hext,
    ← BialgHom.mapDomain_evalZeroPoint, ← BialgEquiv.mapDomainMulEquiv_apply]

/-- Naturality of `TauCeti.Cocharacter.limit` along a bialgebra equivalence `α` with an explicit
cocharacter identification `l₂.comp α = l₁`. -/
theorem limit_cocharacter_mapDomainMulEquiv_eq {R H₁ H₂ A : Type*} [CommSemiring R]
    [Semiring H₁] [Semiring H₂] [_root_.HopfAlgebra R H₁] [_root_.HopfAlgebra R H₂]
    [CommSemiring A] [Algebra R A] (α : H₁ ≃ₐc[R] H₂)
    {l₁ : H₁ →ₐc[R] LaurentPolynomial R} {l₂ : H₂ →ₐc[R] LaurentPolynomial R}
    (hl : l₂.comp (α : H₁ →ₐc[R] H₂) = l₁)
    {g : WithConv (H₂ →ₐ[R] A)} (hg : g ∈ TauCeti.Cocharacter.parabolic A l₂)
    (hθg : BialgEquiv.mapDomainMulEquiv (A := A) α g ∈ TauCeti.Cocharacter.parabolic A l₁) :
    TauCeti.Cocharacter.limit A l₁ ⟨BialgEquiv.mapDomainMulEquiv (A := A) α g, hθg⟩ =
      BialgEquiv.mapDomainMulEquiv (A := A) α (TauCeti.Cocharacter.limit A l₂ ⟨g, hg⟩) := by
  subst hl; exact limit_cocharacter_mapDomainMulEquiv α l₂ hg

/-- Pullback of a dynamic unipotent subgroup `TauCeti.Cocharacter.unipotent` along a bialgebra
equivalence `α` equals the dynamic unipotent subgroup attached to `l.comp α`. -/
theorem mem_cocharacterUnipotent_mapDomainMulEquiv_iff {R H₁ H₂ A : Type*} [CommSemiring R]
    [Semiring H₁] [Semiring H₂] [_root_.HopfAlgebra R H₁] [_root_.HopfAlgebra R H₂]
    [CommSemiring A] [Algebra R A] (α : H₁ ≃ₐc[R] H₂)
    (l : H₂ →ₐc[R] LaurentPolynomial R) (g : WithConv (H₂ →ₐ[R] A)) :
    BialgEquiv.mapDomainMulEquiv (A := A) α g ∈
        TauCeti.Cocharacter.unipotent A (l.comp (α : H₁ →ₐc[R] H₂)) ↔
      g ∈ TauCeti.Cocharacter.unipotent A l := by
  rw [TauCeti.Cocharacter.mem_unipotent_iff, TauCeti.Cocharacter.mem_unipotent_iff]
  refine ⟨fun ⟨hθg, hlim⟩ ↦ ?_, fun ⟨hg, hlim⟩ ↦ ?_⟩
  · have hg := (mem_cocharacterParabolic_mapDomainMulEquiv_iff α l g).mp hθg
    rw [limit_cocharacter_mapDomainMulEquiv α l hg] at hlim
    exact ⟨hg, (MulEquiv.map_eq_one_iff (BialgEquiv.mapDomainMulEquiv (A := A) α)).mp hlim⟩
  · exact ⟨(mem_cocharacterParabolic_mapDomainMulEquiv_iff α l g).mpr hg,
      by rw [limit_cocharacter_mapDomainMulEquiv α l hg, hlim, map_one]⟩

/-- Any Hopf-algebra automorphism stabilizing a cocharacter `l` stabilizes
`TauCeti.Cocharacter.parabolic A l`. -/
theorem isThetaStableSubgroup_cocharacterParabolic {R H A : Type*} [CommSemiring R]
    [Semiring H] [_root_.HopfAlgebra R H] [CommSemiring A] [Algebra R A]
    (l : H →ₐc[R] LaurentPolynomial R) (α : H ≃ₐc[R] H)
    (hl : l.comp (α : H →ₐc[R] H) = l) :
    IsThetaStableSubgroup (BialgEquiv.mapDomainMulEquiv (A := A) α)
      (TauCeti.Cocharacter.parabolic A l) := by
  rw [IsThetaStableSubgroup.iff_forall_mem]
  intro g
  have h := mem_cocharacterParabolic_mapDomainMulEquiv_iff (A := A) α l g
  rwa [hl] at h

/-- Any Hopf-algebra automorphism stabilizing a cocharacter `l` stabilizes
`TauCeti.Cocharacter.levi A l`. -/
theorem isThetaStableSubgroup_cocharacterLevi {R H A : Type*} [CommSemiring R]
    [Semiring H] [_root_.HopfAlgebra R H] [CommSemiring A] [Algebra R A]
    (l : H →ₐc[R] LaurentPolynomial R) (α : H ≃ₐc[R] H)
    (hl : l.comp (α : H →ₐc[R] H) = l) :
    IsThetaStableSubgroup (BialgEquiv.mapDomainMulEquiv (A := A) α)
      (TauCeti.Cocharacter.levi A l) := by
  rw [IsThetaStableSubgroup.iff_forall_mem]
  intro g
  have h := mem_cocharacterLevi_mapDomainMulEquiv_iff (A := A) α l g
  rwa [hl] at h

/-- Any Hopf-algebra automorphism stabilizing a cocharacter `l` stabilizes
`TauCeti.Cocharacter.unipotent A l`. -/
theorem isThetaStableSubgroup_cocharacterUnipotent {R H A : Type*} [CommSemiring R]
    [Semiring H] [_root_.HopfAlgebra R H] [CommSemiring A] [Algebra R A]
    (l : H →ₐc[R] LaurentPolynomial R) (α : H ≃ₐc[R] H)
    (hl : l.comp (α : H →ₐc[R] H) = l) :
    IsThetaStableSubgroup (BialgEquiv.mapDomainMulEquiv (A := A) α)
      (TauCeti.Cocharacter.unipotent A l) := by
  rw [IsThetaStableSubgroup.iff_forall_mem]
  intro g
  have h := mem_cocharacterUnipotent_mapDomainMulEquiv_iff (A := A) α l g
  rwa [hl] at h

/-- Non-degenerate positive and negative witnesses for `AutomorphicForm.IsThetaStableSubgroup` on
infinite `Multiplicative ℤ` and non-abelian $\mathrm{GL}_2(\mathbb{Z}/3\mathbb{Z})$. -/
theorem exists_isThetaStableSubgroup_witness :
    let θ₁ : Multiplicative ℤ ≃* Multiplicative ℤ :=
      { toFun := Inv.inv, invFun := Inv.inv, left_inv := inv_inv, right_inv := inv_inv
        map_mul' := fun x y ↦ mul_comm x⁻¹ y⁻¹ ▸ _root_.mul_inv_rev x y }
    let H₁ : Subgroup (Multiplicative ℤ) := Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ))
    let f₂ : GL (Fin 2) (ZMod 3) → GL (Fin 2) (ZMod 3) := fun g ↦
      { val := Matrix.transpose (g⁻¹).val, inv := Matrix.transpose g.val
        val_inv := by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
        inv_val := by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one] }
    let θ₂ : GL (Fin 2) (ZMod 3) ≃* GL (Fin 2) (ZMod 3) :=
      { toFun := f₂, invFun := f₂
        left_inv := fun g ↦ Units.ext (Matrix.transpose_transpose g.val)
        right_inv := fun g ↦ Units.ext (Matrix.transpose_transpose g.val)
        map_mul' := fun g h ↦ Units.ext (by
          change Matrix.transpose ((g * h)⁻¹).val =
            Matrix.transpose (g⁻¹).val * Matrix.transpose (h⁻¹).val
          rw [mul_inv_rev, Units.val_mul, Matrix.transpose_mul]) }
    let M₂ := blockLeviSubgroup borelBlockPartitionTwo (ZMod 3)
    let B₂ := blockParabolicSubgroup borelBlockPartitionTwo (ZMod 3)
    (H₁ ≠ ⊥ ∧ H₁ ≠ ⊤ ∧ IsThetaStableSubgroup θ₁ H₁) ∧
      (M₂ ≠ ⊥ ∧ M₂ ≠ ⊤ ∧ IsThetaStableSubgroup θ₂ M₂ ∧ ¬ IsThetaStableSubgroup θ₂ B₂) := by
  intro θ₁ H₁ f₂ θ₂ M₂ B₂
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro hbot
    have hmem : Multiplicative.ofAdd (2 : ℤ) ∈ H₁ :=
      Subgroup.mem_zpowers (Multiplicative.ofAdd (2 : ℤ))
    have heq := congrArg Multiplicative.toAdd (Subgroup.mem_bot.mp (hbot ▸ hmem))
    simp only [toAdd_ofAdd, toAdd_one] at heq; omega
  · intro htop
    have hmem : Multiplicative.ofAdd (1 : ℤ) ∈ H₁ := by rw [htop]; trivial
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
    have heq := congrArg Multiplicative.toAdd hk
    simp only [toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul] at heq; omega
  · exact IsThetaStableSubgroup.iff_forall_mem.mpr fun x ↦ Subgroup.inv_mem_iff H₁
  · intro hbot
    let d : GL (Fin 2) (ZMod 3) := ⟨!![2, 0; 0, 1], !![2, 0; 0, 1], by decide, by decide⟩
    have hdinv : d⁻¹ = d := inv_eq_of_mul_eq_one_right (by
      apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> decide)
    have hdM : d ∈ M₂ := by
      rw [mem_blockLeviSubgroup_iff borelBlockPartitionTwo, borelBlockPartitionTwo_blockOf]
      refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
      · fin_cases i <;> fin_cases j <;> simp_all [d]
      · rw [hdinv]; fin_cases i <;> fin_cases j <;> simp_all [d]
    have h00 := congrArg (fun M : GL (Fin 2) (ZMod 3) ↦
      (M : Matrix (Fin 2) (Fin 2) (ZMod 3)) 0 0) (Subgroup.mem_bot.mp (hbot ▸ hdM))
    revert h00; decide
  · intro htop
    let u : GL (Fin 2) (ZMod 3) := ⟨!![1, 1; 0, 1], !![1, 2; 0, 1], by decide, by decide⟩
    have huM : u ∈ M₂ := by rw [htop]; trivial
    have h01 := ((mem_blockLeviSubgroup_iff borelBlockPartitionTwo).mp huM).1 0 1
      (by rw [borelBlockPartitionTwo_blockOf]; exact (by decide : (0 : Fin 2) ≠ 1))
    revert h01; decide
  · rw [IsThetaStableSubgroup.iff_forall_mem]
    have hθ₂_inv : ∀ x, θ₂ (θ₂ x) = x :=
      fun x ↦ Units.ext (Matrix.transpose_transpose x.val)
    suffices ∀ x : GL (Fin 2) (ZMod 3), x ∈ M₂ → θ₂ x ∈ M₂ from fun g ↦
      ⟨fun h ↦ by have h2 := this (θ₂ g) h; rwa [hθ₂_inv g] at h2, this g⟩
    intro x hx; rw [mem_blockLeviSubgroup_iff borelBlockPartitionTwo] at hx ⊢
    exact ⟨fun i j hij ↦ hx.2 j i hij.symm, fun i j hij ↦ hx.1 j i hij.symm⟩
  · intro hB
    let u : GL (Fin 2) (ZMod 3) := ⟨!![1, 1; 0, 1], !![1, 2; 0, 1], by decide, by decide⟩
    have huinv : (u⁻¹).val = !![1, 2; 0, 1] := by
      let u' : GL (Fin 2) (ZMod 3) := ⟨!![1, 2; 0, 1], !![1, 1; 0, 1], by decide, by decide⟩
      rw [inv_eq_of_mul_eq_one_right (show u * u' = 1 by
        apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> decide)]
    have huB : u ∈ B₂ := by
      rw [mem_blockParabolicSubgroup_iff borelBlockPartitionTwo, borelBlockPartitionTwo_blockOf]
      refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
      · fin_cases i <;> fin_cases j <;> simp_all [u]
      · rw [huinv]; fin_cases i <;> fin_cases j <;> simp_all
    have h10 := ((mem_blockParabolicSubgroup_iff borelBlockPartitionTwo).mp
      (hB.apply_mem huB)).1 1 0 (by rw [borelBlockPartitionTwo_blockOf]; decide)
    have hθu10 : (θ₂ u).val 1 0 = 2 := by
      change (u⁻¹).val 0 1 = 2; rw [huinv]; decide
    rw [hθu10] at h10; revert h10; decide

end DynamicCocharacterStability

/-! ### 2. Twisted Parabolic Constant Term, Cuspidal Preservation, and Kernel Killing -/

section TwistedParabolicConstantTerm
open MeasureTheory

/-- The **$\theta$-twisted parabolic constant term** of $f \colon G \to \mathbb{C}$ along a
subgroup $N \le G$ with discrete lattice $\Gamma_N \le N$ and quotient measure $\mu_N$ on
$\Gamma_N \backslash N$:
$$f^{\theta}_{N}(g) = \int_{\Gamma_N \backslash N} f(\theta(n) g)\, \mathrm{d}\mu_N(\Gamma_N n).$$
-/
def twistedParabolicConstantTerm {G : Type*} [Group G] {N : Subgroup G} (ΓN : Subgroup N)
    [MeasurableSpace (RightCosetQuotient ΓN)]
    (μN : Measure (RightCosetQuotient ΓN)) (θ : G ≃* G) (f : G → ℂ) (g : G) : ℂ :=
  ∫ q, leftCosetEval ΓN (fun n : N ↦ f (θ (n : G) * g)) q ∂μN

/-- Unfolding formula for `AutomorphicForm.twistedParabolicConstantTerm`. -/
theorem twistedParabolicConstantTerm_def {G : Type*} [Group G] {N : Subgroup G} (ΓN : Subgroup N)
    [MeasurableSpace (RightCosetQuotient ΓN)]
    (μN : Measure (RightCosetQuotient ΓN)) (θ : G ≃* G) (f : G → ℂ) (g : G) :
    twistedParabolicConstantTerm ΓN μN θ f g =
      ∫ q, leftCosetEval ΓN (fun n : N ↦ f (θ (n : G) * g)) q ∂μN := by rfl

/-- Vanishing of the twisted parabolic constant term on the zero function. -/
@[simp]
theorem twistedParabolicConstantTerm_zero {G : Type*} [Group G] {N : Subgroup G} (ΓN : Subgroup N)
    [MeasurableSpace (RightCosetQuotient ΓN)]
    (μN : Measure (RightCosetQuotient ΓN)) (θ : G ≃* G) (g : G) :
    twistedParabolicConstantTerm ΓN μN θ 0 g = 0 := by
  rw [twistedParabolicConstantTerm_def,
    show leftCosetEval ΓN (fun n : N ↦ (0 : G → ℂ) (θ (n : G) * g)) = 0 from leftCosetEval_zero ΓN]
  simp only [Pi.zero_apply, integral_zero]

/-- Additivity of `AutomorphicForm.twistedParabolicConstantTerm` on left-$\Gamma_N$-invariant
integrable functions. -/
theorem twistedParabolicConstantTerm_add {G : Type*} [Group G] {N : Subgroup G} (ΓN : Subgroup N)
    [MeasurableSpace (RightCosetQuotient ΓN)]
    (μN : Measure (RightCosetQuotient ΓN)) (θ : G ≃* G) {f₁ f₂ : G → ℂ} {g : G}
    (hf₁ : IsLeftSubgroupInvariant ΓN (fun n : N ↦ f₁ (θ (n : G) * g)))
    (hf₂ : IsLeftSubgroupInvariant ΓN (fun n : N ↦ f₂ (θ (n : G) * g)))
    (hf₁_int : Integrable (leftCosetEval ΓN (fun n : N ↦ f₁ (θ (n : G) * g))) μN)
    (hf₂_int : Integrable (leftCosetEval ΓN (fun n : N ↦ f₂ (θ (n : G) * g))) μN) :
    twistedParabolicConstantTerm ΓN μN θ (f₁ + f₂) g =
      twistedParabolicConstantTerm ΓN μN θ f₁ g +
        twistedParabolicConstantTerm ΓN μN θ f₂ g := by
  rw [twistedParabolicConstantTerm_def, twistedParabolicConstantTerm_def,
    twistedParabolicConstantTerm_def]
  have hf12 : IsLeftSubgroupInvariant ΓN (fun n : N ↦ (f₁ + f₂) (θ (n : G) * g)) := by
    rw [isLeftSubgroupInvariant_iff]; intro γ hγ n
    simp only [Pi.add_apply]
    rw [(isLeftSubgroupInvariant_iff ΓN _).mp hf₁ γ hγ n,
      (isLeftSubgroupInvariant_iff ΓN _).mp hf₂ γ hγ n]
  have hfun : leftCosetEval ΓN (fun n : N ↦ (f₁ + f₂) (θ (n : G) * g)) =
      fun q ↦ leftCosetEval ΓN (fun n : N ↦ f₁ (θ (n : G) * g)) q +
        leftCosetEval ΓN (fun n : N ↦ f₂ (θ (n : G) * g)) q :=
    funext fun q ↦ Quotient.inductionOn q fun n ↦ by
      rw [leftCosetEval_mk hf12 n, leftCosetEval_mk hf₁ n, leftCosetEval_mk hf₂ n]; rfl
  rw [hfun, integral_add hf₁_int hf₂_int]

/-- Scalar homogeneity of `AutomorphicForm.twistedParabolicConstantTerm`. -/
theorem twistedParabolicConstantTerm_smul {G : Type*} [Group G] {N : Subgroup G}
    (ΓN : Subgroup N) [MeasurableSpace (RightCosetQuotient ΓN)]
    (μN : Measure (RightCosetQuotient ΓN)) (θ : G ≃* G) (c : ℂ) (f : G → ℂ) (g : G) :
    twistedParabolicConstantTerm ΓN μN θ (c • f) g =
      c * twistedParabolicConstantTerm ΓN μN θ f g := by
  by_cases hc : c = 0
  · subst hc; rw [zero_smul, twistedParabolicConstantTerm_zero, zero_mul]
  · rw [twistedParabolicConstantTerm_def, twistedParabolicConstantTerm_def]
    by_cases hinv : IsLeftSubgroupInvariant ΓN (fun n : N ↦ f (θ (n : G) * g))
    · have hinvc : IsLeftSubgroupInvariant ΓN (fun n : N ↦ (c • f) (θ (n : G) * g)) := by
        rw [isLeftSubgroupInvariant_iff]; intro γ hγ n
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [(isLeftSubgroupInvariant_iff ΓN _).mp hinv γ hγ n]
      have hfun : leftCosetEval ΓN (fun n : N ↦ (c • f) (θ (n : G) * g)) =
          fun q ↦ c * leftCosetEval ΓN (fun n : N ↦ f (θ (n : G) * g)) q :=
        funext fun q ↦ Quotient.inductionOn q fun n ↦ by
          rw [leftCosetEval_mk hinvc n, leftCosetEval_mk hinv n]; rfl
      rw [hfun, integral_const_mul]
    · have hnotc : ¬ IsLeftSubgroupInvariant ΓN (fun n : N ↦ (c • f) (θ (n : G) * g)) :=
        fun hinvc ↦ hinv <| (isLeftSubgroupInvariant_iff ΓN _).mpr fun γ hγ n ↦ by
          have hm := (isLeftSubgroupInvariant_iff ΓN _).mp hinvc γ hγ n
          simp only [Pi.smul_apply, smul_eq_mul] at hm; exact mul_left_cancel₀ hc hm
      have hz1 : leftCosetEval ΓN (fun n : N ↦ (c • f) (θ (n : G) * g)) = 0 := by
        rw [leftCosetEval_def]; exact dite_eq_right hnotc
      have hz2 : leftCosetEval ΓN (fun n : N ↦ f (θ (n : G) * g)) = 0 := by
        rw [leftCosetEval_def]; exact dite_eq_right hinv
      rw [hz1, hz2]; simp only [Pi.zero_apply, integral_zero, mul_zero]

/-- When $\theta$ stabilizes $N$, $\Gamma_N \le N$, and the quotient measure $\mu_N$, the
$\theta$-twisted parabolic constant term coincides with the untwisted parabolic constant term. -/
theorem twistedParabolicConstantTerm_eq_refl {G : Type*} [Group G] {N : Subgroup G}
    (ΓN : Subgroup N) [MeasurableSpace (RightCosetQuotient ΓN)]
    (μN : Measure (RightCosetQuotient ΓN)) {θ : G ≃* G}
    (hN : IsThetaStableSubgroup θ N) (hΓN : IsThetaStableSubgroup hN.restrictMulEquiv ΓN)
    (hmeas : Measurable (hN.rightCosetQuotientEquiv hΓN))
    (hmeas_inv : Measurable (hN.rightCosetQuotientEquiv hΓN).symm)
    (hμN : Measure.map (hN.rightCosetQuotientEquiv hΓN) μN = μN)
    (ψ : G → ℂ) (g : G) :
    twistedParabolicConstantTerm ΓN μN θ ψ g =
      twistedParabolicConstantTerm ΓN μN (MulEquiv.refl G) ψ g := by
  let eQ := hN.rightCosetQuotientEquiv hΓN
  let eQM : RightCosetQuotient ΓN ≃ᵐ RightCosetQuotient ΓN := ⟨eQ, hmeas, hmeas_inv⟩
  have hinv_iff : IsLeftSubgroupInvariant ΓN (fun n : N ↦ ψ (θ (n : G) * g)) ↔
      IsLeftSubgroupInvariant ΓN (fun n : N ↦ ψ ((MulEquiv.refl G (n : G)) * g)) := by
    rw [isLeftSubgroupInvariant_iff, isLeftSubgroupInvariant_iff]
    constructor
    · intro h γ hγ n
      have h1 : θ ((hN.restrictMulEquiv.symm γ * hN.restrictMulEquiv.symm n : N) : G) =
          ((γ * n : N) : G) := by
        simp only [Subgroup.coe_mul, map_mul,
          IsThetaStableSubgroup.coe_restrictMulEquiv_symm_apply, θ.apply_symm_apply]
      have h2 : θ (hN.restrictMulEquiv.symm n : G) = (n : G) := by
        simp only [IsThetaStableSubgroup.coe_restrictMulEquiv_symm_apply, θ.apply_symm_apply]
      simpa only [MulEquiv.refl_apply, h1, h2] using
        h (hN.restrictMulEquiv.symm γ) (hΓN.symm_apply_mem hγ) (hN.restrictMulEquiv.symm n)
    · intro h γ hγ n
      have h1 : ((hN.restrictMulEquiv γ * hN.restrictMulEquiv n : N) : G) =
          θ ((γ * n : N) : G) := by
        simp only [Subgroup.coe_mul, map_mul, IsThetaStableSubgroup.coe_restrictMulEquiv_apply]
      have h2 : (hN.restrictMulEquiv n : G) = θ (n : G) := by
        simp only [IsThetaStableSubgroup.coe_restrictMulEquiv_apply]
      simpa only [MulEquiv.refl_apply, h1, h2] using
        h (hN.restrictMulEquiv γ) (hΓN.apply_mem hγ) (hN.restrictMulEquiv n)
  rw [twistedParabolicConstantTerm_def, twistedParabolicConstantTerm_def]
  by_cases hinv : IsLeftSubgroupInvariant ΓN (fun n : N ↦ ψ ((MulEquiv.refl G (n : G)) * g))
  · have hinvθ := hinv_iff.mpr hinv
    have hfun : leftCosetEval ΓN (fun n : N ↦ ψ (θ (n : G) * g)) =
        fun q ↦ leftCosetEval ΓN (fun n : N ↦ ψ ((MulEquiv.refl G (n : G)) * g)) (eQM q) :=
      funext fun q ↦ Quotient.inductionOn q fun n ↦ by
        rw [leftCosetEval_mk hinvθ n]
        change ψ (θ (n : G) * g) =
          leftCosetEval ΓN (fun n : N ↦ ψ ((MulEquiv.refl G (n : G)) * g)) (eQ (Quotient.mk _ n))
        rw [IsThetaStableSubgroup.rightCosetQuotientEquiv_mk, leftCosetEval_mk hinv]
        simp only [MulEquiv.refl_apply, IsThetaStableSubgroup.coe_restrictMulEquiv_apply]
    conv_rhs => rw [← hμN]
    change ∫ q, leftCosetEval ΓN (fun n : N ↦ ψ (θ (n : G) * g)) q ∂μN =
      ∫ q, leftCosetEval ΓN (fun n : N ↦ ψ ((MulEquiv.refl G (n : G)) * g)) q ∂Measure.map eQM μN
    rw [integral_map_equiv eQM, hfun]
  · have hz1 : leftCosetEval ΓN (fun n : N ↦ ψ (θ (n : G) * g)) = 0 := by
      rw [leftCosetEval_def]; exact dite_eq_right (fun h ↦ hinv (hinv_iff.mp h))
    have hz2 : leftCosetEval ΓN (fun n : N ↦ ψ ((MulEquiv.refl G (n : G)) * g)) = 0 := by
      rw [leftCosetEval_def]; exact dite_eq_right hinv
    rw [hz1, hz2]

/-- **Cuspidality preservation under twisted right convolution**: if $\varphi$ is
$\Gamma_N$-invariant and has vanishing parabolic constant term along $\Gamma_N \backslash N$,
then under Fubini integrability the $\theta$-twisted parabolic constant term of
`twistedRightConv μG θ f φ` vanishes identically. -/
theorem twistedParabolicConstantTerm_twistedRightConv_eq_zero
    {G : Type*} [Group G] [MeasurableSpace G] {N : Subgroup G}
    (ΓN : Subgroup N) [MeasurableSpace (RightCosetQuotient ΓN)]
    (μN : Measure (RightCosetQuotient ΓN)) (μG : Measure G) [SFinite μN] [SFinite μG]
    (θ : G ≃* G) {f φ : G → ℂ}
    (hφ_inv : IsLeftSubgroupInvariant (ΓN.map N.subtype) φ)
    (hφ_cusp : ∀ x : G, ∫ q, leftCosetEval ΓN (fun n : N ↦ φ ((n : G) * x)) q ∂μN = 0)
    (g : G)
    (h_int : Integrable (fun p : RightCosetQuotient ΓN × G ↦
      f p.2 * leftCosetEval ΓN (fun m : N ↦ φ ((m : G) * θ.symm (g * p.2))) p.1) (μN.prod μG)) :
    twistedParabolicConstantTerm ΓN μN θ (twistedRightConv μG θ f φ) g = 0 := by
  let F : RightCosetQuotient ΓN → G → ℂ := fun q z ↦
    f z * leftCosetEval ΓN (fun m : N ↦ φ ((m : G) * θ.symm (g * z))) q
  have hR_inv : IsLeftSubgroupInvariant ΓN
      (fun n : N ↦ twistedRightConv μG θ f φ (θ (n : G) * g)) := by
    rw [isLeftSubgroupInvariant_iff]; intro γ hγ n
    simp only [twistedRightConv_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_); dsimp only; congr 1
    have hmul : θ.symm (θ ((γ * n : N) : G) * g * z) =
        (γ : G) * θ.symm (θ (n : G) * g * z) := by
      simp only [Subgroup.coe_mul, mul_assoc, map_mul, θ.symm_apply_apply]
    rw [hmul]
    exact (isLeftSubgroupInvariant_iff _ _).mp hφ_inv (γ : G)
      (Subgroup.mem_map.mpr ⟨γ, hγ, rfl⟩) _
  have hφ_shift_inv : ∀ z : G,
      IsLeftSubgroupInvariant ΓN (fun m : N ↦ φ ((m : G) * θ.symm (g * z))) := fun z ↦ by
    rw [isLeftSubgroupInvariant_iff]; intro γ hγ m
    simp only [Subgroup.coe_mul, mul_assoc]
    exact (isLeftSubgroupInvariant_iff _ _).mp hφ_inv (γ : G)
      (Subgroup.mem_map.mpr ⟨γ, hγ, rfl⟩) _
  have hfun : leftCosetEval ΓN (fun n : N ↦ twistedRightConv μG θ f φ (θ (n : G) * g)) =
      fun q ↦ ∫ z, F q z ∂μG :=
    funext fun q ↦ Quotient.inductionOn q fun n ↦ by
      rw [leftCosetEval_mk hR_inv n, twistedRightConv_apply]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_); dsimp only; congr 1
      have hmul : θ.symm (θ (n : G) * g * z) = (n : G) * θ.symm (g * z) := by
        simp only [mul_assoc, map_mul, θ.symm_apply_apply]
      rw [hmul, leftCosetEval_mk (hφ_shift_inv z) n]
  rw [twistedParabolicConstantTerm_def, hfun, integral_integral_swap h_int]
  have hinner : ∀ z : G, ∫ q, F q z ∂μN = 0 := fun z ↦ by
    dsimp [F]; rw [integral_const_mul, hφ_cusp (θ.symm (g * z)), mul_zero]
  simp_rw [hinner]; simp only [integral_zero]

/-- **Cuspidality preservation for untwisted constant term of twisted convolution**: when $\theta$
stabilizes $(N, \Gamma_N, \mu_N)$, the untwisted parabolic constant term of $R_\theta(f)\varphi$
vanishes whenever $\varphi$ is $\Gamma_N$-invariant and cuspidal along $\Gamma_N \backslash N$. -/
theorem twistedParabolicConstantTerm_refl_twistedRightConv_eq_zero
    {G : Type*} [Group G] [MeasurableSpace G] {N : Subgroup G}
    (ΓN : Subgroup N) [MeasurableSpace (RightCosetQuotient ΓN)]
    (μN : Measure (RightCosetQuotient ΓN)) (μG : Measure G) [SFinite μN] [SFinite μG]
    {θ : G ≃* G} (hN : IsThetaStableSubgroup θ N)
    (hΓN : IsThetaStableSubgroup hN.restrictMulEquiv ΓN)
    (hmeas : Measurable (hN.rightCosetQuotientEquiv hΓN))
    (hmeas_inv : Measurable (hN.rightCosetQuotientEquiv hΓN).symm)
    (hμN : Measure.map (hN.rightCosetQuotientEquiv hΓN) μN = μN)
    {f φ : G → ℂ} (hφ_inv : IsLeftSubgroupInvariant (ΓN.map N.subtype) φ)
    (hφ_cusp : ∀ x : G, ∫ q, leftCosetEval ΓN (fun n : N ↦ φ ((n : G) * x)) q ∂μN = 0)
    (g : G)
    (h_int : Integrable (fun p : RightCosetQuotient ΓN × G ↦
      f p.2 * leftCosetEval ΓN (fun m : N ↦ φ ((m : G) * θ.symm (g * p.2))) p.1) (μN.prod μG)) :
    twistedParabolicConstantTerm ΓN μN (MulEquiv.refl G)
      (twistedRightConv μG θ f φ) g = 0 := by
  rw [← twistedParabolicConstantTerm_eq_refl ΓN μN hN hΓN hmeas hmeas_inv hμN]
  exact twistedParabolicConstantTerm_twistedRightConv_eq_zero ΓN μN μG θ hφ_inv hφ_cusp g h_int

private lemma integral_unipotent_shifted_eq_zero {G : Type*} [Group G] {N : Subgroup G}
    [MeasurableSpace N] (μN : Measure N) {θ : G ≃* G} (hN : IsThetaStableSubgroup θ N)
    (hmeas : Measurable hN.restrictMulEquiv) (hmeas_inv : Measurable hN.restrictMulEquiv.symm)
    (hμN : Measure.map hN.restrictMulEquiv μN = μN)
    {f : G → ℂ} (hf_unip : ∀ x y : G, ∫ n : N, f (x * (n : G) * y) ∂μN = 0)
    (x y γ : G) :
    ∫ n : N, f (x⁻¹ * γ * θ ((n : G) * y)) ∂μN = 0 := by
  let eNM : N ≃ᵐ N := ⟨hN.restrictMulEquiv, hmeas, hmeas_inv⟩
  have hmap : (∫ n : N, f (x⁻¹ * γ * θ ((n : G) * y)) ∂μN) =
      ∫ n : N, f (x⁻¹ * γ * (eNM n : G) * θ y) ∂μN := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun n ↦ ?_)
    have hne : (eNM n : G) = θ (n : G) :=
      IsThetaStableSubgroup.coe_restrictMulEquiv_apply hN n
    dsimp only; rw [hne, map_mul]; congr 1; group
  rw [hmap, ← integral_map_equiv eNM (fun n : N ↦ f (x⁻¹ * γ * (n : G) * θ y))]
  change ∫ n : N, f (x⁻¹ * γ * (n : G) * θ y) ∂Measure.map hN.restrictMulEquiv μN = 0
  rw [hμN]; exact hf_unip (x⁻¹ * γ) (θ y)

/-- **Kernel unipotent killing**: if $N \le G$ is $\theta$-stable with $\theta$-invariant
measure $\mu_N$ and $f$ has vanishing unipotent integrals along $N$, then integrating
`twistedAutomorphicKernel Γ θ f x (n * y)` over $n \in N$ yields $0$ under discrete sum/integral
Fubini conditions. -/
theorem twistedAutomorphicKernel_unipotent_integral_eq_zero
    {G : Type*} [Group G] (Γ : Subgroup G) [Countable Γ] {N : Subgroup G}
    [MeasurableSpace N] (μN : Measure N) {θ : G ≃* G} (hN : IsThetaStableSubgroup θ N)
    (hmeas : Measurable hN.restrictMulEquiv) (hmeas_inv : Measurable hN.restrictMulEquiv.symm)
    (hμN : Measure.map hN.restrictMulEquiv μN = μN)
    {f : G → ℂ} (hf_unip : ∀ x y : G, ∫ n : N, f (x * (n : G) * y) ∂μN = 0)
    (x y : G)
    (hF_int : ∀ γ : Γ, Integrable (fun n : N ↦ f (x⁻¹ * (γ : G) * θ ((n : G) * y))) μN)
    (hF_sum : Summable fun γ : Γ ↦ ∫ n : N, ‖f (x⁻¹ * (γ : G) * θ ((n : G) * y))‖ ∂μN) :
    ∫ n : N, twistedAutomorphicKernel Γ θ f x ((n : G) * y) ∂μN = 0 := by
  have hker : (fun n : N ↦ twistedAutomorphicKernel Γ θ f x ((n : G) * y)) =
      fun n : N ↦ ∑' γ : Γ, f (x⁻¹ * (γ : G) * θ ((n : G) * y)) :=
    funext fun n ↦ twistedAutomorphicKernel_def Γ θ f x ((n : G) * y)
  rw [hker, ← integral_tsum_of_summable_integral_norm hF_int hF_sum]
  have hterm : ∀ γ : Γ, ∫ n : N, f (x⁻¹ * (γ : G) * θ ((n : G) * y)) ∂μN = 0 := fun γ ↦
    integral_unipotent_shifted_eq_zero μN hN hmeas hmeas_inv hμN hf_unip x y (γ : G)
  simp_rw [hterm]; exact tsum_zero

/-- Compact topological specialization of `twistedAutomorphicKernel_unipotent_integral_eq_zero`:
for discrete $\Gamma \le G$, continuous compactly supported $f \in C_c(G)$ with vanishing
unipotent integrals, and compact $\theta$-stable subgroup $N \le G$ carrying a finite-on-compacts
$\theta$-invariant measure $\mu_N$, the unipotent average vanishes. -/
theorem twistedAutomorphicKernel_unipotent_integral_eq_zero_of_compact
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T1Space G]
    (Γ : Subgroup G) [DiscreteTopology Γ] {N : Subgroup G}
    [CompactSpace N] [MeasurableSpace N] [BorelSpace N]
    (μN : Measure N) [IsFiniteMeasureOnCompacts μN]
    (θc : TauCeti.ContinuousAut G) (hN : IsThetaStableSubgroup (θc : G ≃* G) N)
    (hμN : Measure.map hN.restrictMulEquiv μN = μN)
    {f : G → ℂ} (hf_cont : Continuous f) (hf_supp : HasCompactSupport f)
    (hf_unip : ∀ x y : G, ∫ n : N, f (x * (n : G) * y) ∂μN = 0)
    (x y : G) :
    ∫ n : N, twistedAutomorphicKernel Γ (θc : G ≃* G) f x ((n : G) * y) ∂μN = 0 := by
  have hN_comp : IsCompact (N : Set G) := by
    rw [show (N : Set G) = Subtype.val '' (Set.univ : Set N) from
      Set.ext fun z ↦ ⟨fun hz ↦ ⟨⟨z, hz⟩, trivial, rfl⟩, fun ⟨w, _, hw⟩ ↦ hw ▸ w.2⟩]
    exact isCompact_univ.image continuous_subtype_val
  obtain ⟨S, hS⟩ := twistedAutomorphicKernel_eq_sum_finset_of_compact Γ θc hf_supp
    isCompact_singleton (hN_comp.image (continuous_id.mul continuous_const))
  have hker : (fun n : N ↦ twistedAutomorphicKernel Γ (θc : G ≃* G) f x ((n : G) * y)) =
      fun n : N ↦ ∑ γ ∈ S, f (x⁻¹ * (γ : G) * (θc : G ≃* G) ((n : G) * y)) :=
    funext fun n ↦ hS x (Set.mem_singleton x) ((n : G) * y) ⟨(n : G), n.2, rfl⟩
  have hF_int : ∀ γ ∈ S, Integrable
      (fun n : N ↦ f (x⁻¹ * (γ : G) * (θc : G ≃* G) ((n : G) * y))) μN := fun γ _ ↦
    integrableOn_univ.mp (ContinuousOn.integrableOn_compact' isCompact_univ
      MeasurableSet.univ (hf_cont.comp (continuous_const.mul
        (θc.continuous.comp (continuous_subtype_val.mul continuous_const)))).continuousOn)
  rw [hker, integral_finsetSum S hF_int]
  exact Finset.sum_eq_zero fun γ _ ↦ integral_unipotent_shifted_eq_zero μN hN
    hN.continuousAut.continuous.measurable hN.continuousAut.symm.continuous.measurable
    hμN hf_unip x y (γ : G)

end TwistedParabolicConstantTerm

end AutomorphicForm
