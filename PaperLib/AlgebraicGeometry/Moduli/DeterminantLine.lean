module

public import PaperLib.AlgebraicGeometry.Grassmannian.ProjectiveSpace.Duality
public import Mathlib.NumberTheory.Zsqrtd.Basic
public import TauCeti.LinearAlgebra.ExteriorPower.Invertible

import TauCeti.LinearAlgebra.ExteriorPower.FreeShortExact
import TauCeti.LinearAlgebra.ExteriorPower.Prod
import TauCeti.RingTheory.PicardGroup.Contraction

/-!
# Knudsen–Mumford Determinant Lines of Projective Complexes and Plücker Polarizations

For a finitely generated projective module $P$ of constant stalk rank $r$ over a commutative ring
$R$, Goldman and Knudsen–Mumford define its invertible determinant module $\det_r(P) :=
\bigwedge^r_R P$ and determinant Picard class $[\det_r(P)] \in \mathrm{Pic}(R)$. This module
develops projective determinant classes, two-term Knudsen–Mumford determinants, Grassmannian
Plücker polarizations, the splitting-independent short-exact determinant isomorphism, universal
Grassmannian determinant duality, base-change commutation, Goldman orientation scaling, projective
resolution invariance, and the non-free Dedekind witness $\mathfrak{p} = (2, 1 + \sqrt{-5})$ in
$\mathbb{Z}[\sqrt{-5}]$.

## Main declarations

* `CommRing.Pic.picardDet`, `CommRing.Pic.knudsenMumfordPic`, `CommRing.Pic.picardDet_shortExact`,
  `CommRing.Pic.knudsenMumfordPic_of_exact`.
* `Module.knudsenMumfordDet`, `Module.rankAtStalk_eq_add_of_exact`,
  `exteriorPower.projectiveShortExactDetEquiv`, `Module.knudsenMumfordDetBaseChangeEquiv`,
  `Module.knudsenMumfordTrivOfEquiv`, `Module.knudsenMumfordResolutionEquiv`.
* `Module.Grassmannian.pluckerModule`, `Module.Grassmannian.pluckerPic`,
  `Module.Grassmannian.pluckerModuleMapEquiv`, `Module.Grassmannian.mapRingHom_pluckerPic`,
  `Module.Grassmannian.picardDet_baseChange_eq_mul_pluckerPic`.
* `Zsqrtd.zsqrtdNegFiveIdeal`, `Zsqrtd.instInvertibleZsqrtdNegFiveIdeal`,
  `Zsqrtd.not_free_zsqrtdNegFiveIdeal`, `Zsqrtd.picardDet_zsqrtdNegFiveIdeal_ne_one`,
  `Zsqrtd.knudsenMumfordPic_zsqrtdNegFiveIdeal_ne_one`, `Zsqrtd.picardDet_zsqrtdNegFiveIdeal_sq`.
-/

public section

universe u v w

open Module TensorProduct
open scoped PaperLib.Module.Grassmannian

/-! ### Projective determinant Picard classes and Knudsen–Mumford two-term determinants -/

namespace Module

/-- The **Knudsen–Mumford determinant module**
$\det_{r_0, r_1}(P_0 \to P_1) := (\bigwedge^{r_0}_R P_0) \otimes_R (\bigwedge^{r_1}_R P_1)^*$. -/
abbrev knudsenMumfordDet (R : Type*) [CommRing R] (r₀ r₁ : ℕ) (P₀ P₁ : Type*)
    [AddCommGroup P₀] [Module R P₀] [AddCommGroup P₁] [Module R P₁] : Type _ :=
  (⋀[R]^r₀ P₀) ⊗[R] Module.Dual R (⋀[R]^r₁ P₁)

/-- When $P_0, P_1$ are finite projective $R$-modules of constant stalk ranks $r_0, r_1$, their
Knudsen–Mumford determinant module $\det_{r_0, r_1}(P_0 \to P_1)$ is invertible. -/
theorem invertible_knudsenMumfordDet {R : Type*} [CommRing R] {r₀ r₁ : ℕ} {P₀ P₁ : Type*}
    [AddCommGroup P₀] [Module R P₀] [Module.Finite R P₀] [Module.Projective R P₀]
    [AddCommGroup P₁] [Module R P₁] [Module.Finite R P₁] [Module.Projective R P₁]
    (hr₀ : ∀ p : PrimeSpectrum R, Module.rankAtStalk P₀ p = r₀)
    (hr₁ : ∀ p : PrimeSpectrum R, Module.rankAtStalk P₁ p = r₁) :
    Module.Invertible R (knudsenMumfordDet R r₀ r₁ P₀ P₁) := by
  have := exteriorPower.invertible_of_rankAtStalk_eq hr₀
  have := exteriorPower.invertible_of_rankAtStalk_eq hr₁; infer_instance
end Module

namespace CommRing.Pic

/-- The **determinant Picard class** $[\det_r(P)] = [\bigwedge^r_R P] \in \mathrm{Pic}(R)$ of a
finitely generated projective $R$-module $P$ of constant stalk rank $r$ on $\mathrm{Spec}(R)$. -/
noncomputable def picardDet (R : Type u) [CommRing R] (r : ℕ) (P : Type*)
    [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P]
    (hr : ∀ p : PrimeSpectrum R, Module.rankAtStalk P p = r) : CommRing.Pic R :=
  let := exteriorPower.invertible_of_rankAtStalk_eq hr; CommRing.Pic.mk R (⋀[R]^r P)

/-- Definitional equation for `picardDet` as the Picard class of $\bigwedge^r_R P$. -/
theorem picardDet_def (R : Type u) [CommRing R] (r : ℕ) (P : Type*)
    [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P]
    (hr : ∀ p : PrimeSpectrum R, Module.rankAtStalk P p = r) :
    let := exteriorPower.invertible_of_rankAtStalk_eq hr
    picardDet R r P hr = CommRing.Pic.mk R (⋀[R]^r P) := (rfl)

section PicardDetAPI
variable {R : Type u} [CommRing R] {r r' : ℕ} {P : Type*}
  [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P]

/-- Isomorphic constant-rank finite projective $R$-modules have equal determinant Picard classes. -/
theorem picardDet_congr {P' : Type*} [AddCommGroup P'] [Module R P']
    [Module.Finite R P'] [Module.Projective R P'] (e : P ≃ₗ[R] P')
    (hr : ∀ p : PrimeSpectrum R, Module.rankAtStalk P p = r)
    (hr' : ∀ p : PrimeSpectrum R, Module.rankAtStalk P' p = r) :
    picardDet R r P hr = picardDet R r P' hr' := by
  have := exteriorPower.invertible_of_rankAtStalk_eq hr
  have := exteriorPower.invertible_of_rankAtStalk_eq hr'
  exact CommRing.Pic.mk_eq_mk_iff.mpr ⟨e.exteriorPower r⟩

/-- Rewriting the target rank along an equality preserves `picardDet`. -/
theorem picardDet_congr_rank (hrr' : r = r')
    (hr : ∀ p : PrimeSpectrum R, Module.rankAtStalk P p = r)
    (hr' : ∀ p : PrimeSpectrum R, Module.rankAtStalk P p = r') :
    picardDet R r P hr = picardDet R r' P hr' := by subst hrr'; rfl

/-- A finite projective $R$-module of constant stalk rank $0$ has trivial determinant class. -/
@[simp, grind =]
theorem picardDet_zero (h0 : ∀ p : PrimeSpectrum R, Module.rankAtStalk P p = 0) :
    picardDet R 0 P h0 = 1 := by
  have := exteriorPower.invertible_of_rankAtStalk_eq h0
  exact CommRing.Pic.mk_eq_one_iff.mpr ⟨exteriorPower.zeroEquiv R P⟩

/-- Base change of `picardDet` along an $R$-algebra $S$ equals `picardDet S r (S ⊗[R] P)`. -/
theorem mapAlgebra_picardDet (S : Type v) [CommRing S] [Algebra R S]
    (hr : ∀ p : PrimeSpectrum R, Module.rankAtStalk P p = r)
    (hrS : ∀ q : PrimeSpectrum S, Module.rankAtStalk (R := S) (S ⊗[R] P) q = r :=
      fun q ↦ (Module.rankAtStalk_baseChange (S := S) (M := P) q).trans (hr _)) :
    CommRing.Pic.mapAlgebra R S (picardDet R r P hr) = picardDet S r (S ⊗[R] P) hrS := by
  have := exteriorPower.invertible_of_rankAtStalk_eq hr
  have := exteriorPower.invertible_of_rankAtStalk_eq hrS
  rw [picardDet_def, picardDet_def, CommRing.Pic.mapAlgebra_apply, CommRing.Pic.mk_eq_mk_iff]
  exact ⟨(CommRing.Pic.mk.linearEquiv R (⋀[R]^r P)).baseChange R S ≪≫ₗ
    (TauCeti.exteriorPower.equivBaseChange S r).symm⟩

/-- Base change of `picardDet` along a ring homomorphism $\varphi \colon R \to S$. -/
theorem mapRingHom_picardDet {S : Type v} [CommRing S] (φ : R →+* S)
    (hr : ∀ p : PrimeSpectrum R, Module.rankAtStalk P p = r) :
    let : Algebra R S := φ.toAlgebra
    CommRing.Pic.mapRingHom φ (picardDet R r P hr) = picardDet S r (S ⊗[R] P)
      (fun q ↦ (Module.rankAtStalk_baseChange (S := S) (M := P) q).trans (hr _)) :=
  let : Algebra R S := φ.toAlgebra; mapAlgebra_picardDet S hr _
end PicardDetAPI

/-- A free finitely generated $R$-module of constant stalk rank $r$ has trivial `picardDet`. -/
@[simp]
theorem picardDet_of_free {R : Type u} [CommRing R] {r : ℕ} {P : Type*}
    [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Free R P]
    (hr : ∀ p : PrimeSpectrum R, Module.rankAtStalk P p = r) : picardDet R r P hr = 1 := by
  have := exteriorPower.invertible_of_rankAtStalk_eq hr
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · obtain ⟨p⟩ : Nonempty (PrimeSpectrum R) := inferInstance
    have hp := hr p; rw [Module.rankAtStalk_eq_finrank_of_free] at hp
    exact CommRing.Pic.mk_eq_one_iff.mpr ⟨(Module.finBasisOfFinrankEq R P hp).exteriorPowerTopEquiv⟩

/-- For an invertible $R$-module $L$, its rank-$1$ determinant Picard class equals `[L]`. -/
@[simp, grind =]
theorem picardDet_one {R : Type u} [CommRing R] {L : Type*} [AddCommGroup L] [Module R L]
    [Module.Invertible R L]
    (h1 : ∀ p : PrimeSpectrum R, Module.rankAtStalk L p = 1 :=
      Module.Invertible.rankAtStalk_eq_one) : picardDet R 1 L h1 = CommRing.Pic.mk R L := by
  have := exteriorPower.invertible_of_rankAtStalk_eq h1
  exact CommRing.Pic.mk_eq_mk_iff.mpr ⟨exteriorPower.oneEquiv R L⟩

section KnudsenMumfordPicDef
variable (R : Type u) [CommRing R] (r₀ r₁ : ℕ) (P₀ P₁ : Type*)
  [AddCommGroup P₀] [Module R P₀] [Module.Finite R P₀] [Module.Projective R P₀]
  [AddCommGroup P₁] [Module R P₁] [Module.Finite R P₁] [Module.Projective R P₁]

/-- The **Knudsen–Mumford Picard class** $[\det_{r_0, r_1}(P_0 \to P_1)] \in \mathrm{Pic}(R)$ of two
finitely generated projective $R$-modules $P_0, P_1$ of constant stalk ranks $r_0, r_1$. -/
noncomputable def knudsenMumfordPic
    (hr₀ : ∀ p : PrimeSpectrum R, Module.rankAtStalk P₀ p = r₀)
    (hr₁ : ∀ p : PrimeSpectrum R, Module.rankAtStalk P₁ p = r₁) : CommRing.Pic R :=
  let := Module.invertible_knudsenMumfordDet hr₀ hr₁
  CommRing.Pic.mk R (Module.knudsenMumfordDet R r₀ r₁ P₀ P₁)

/-- Definitional equation for `knudsenMumfordPic` as the Picard class of
`Module.knudsenMumfordDet`. -/
theorem knudsenMumfordPic_def
    (hr₀ : ∀ p : PrimeSpectrum R, Module.rankAtStalk P₀ p = r₀)
    (hr₁ : ∀ p : PrimeSpectrum R, Module.rankAtStalk P₁ p = r₁) :
    let := Module.invertible_knudsenMumfordDet hr₀ hr₁
    knudsenMumfordPic R r₀ r₁ P₀ P₁ hr₀ hr₁ =
      CommRing.Pic.mk R (Module.knudsenMumfordDet R r₀ r₁ P₀ P₁) := (rfl)

/-- In $\mathrm{Pic}(R)$, `knudsenMumfordPic` equals
$[\det_{r_0}(P_0)] \cdot [\det_{r_1}(P_1)]^{-1}$. -/
theorem knudsenMumfordPic_eq_mul_inv
    (hr₀ : ∀ p : PrimeSpectrum R, Module.rankAtStalk P₀ p = r₀)
    (hr₁ : ∀ p : PrimeSpectrum R, Module.rankAtStalk P₁ p = r₁) :
    knudsenMumfordPic R r₀ r₁ P₀ P₁ hr₀ hr₁ =
      picardDet R r₀ P₀ hr₀ * (picardDet R r₁ P₁ hr₁)⁻¹ := by
  have := exteriorPower.invertible_of_rankAtStalk_eq hr₀
  have := exteriorPower.invertible_of_rankAtStalk_eq hr₁
  have := Module.invertible_knudsenMumfordDet hr₀ hr₁
  rw [knudsenMumfordPic_def, picardDet_def, picardDet_def, CommRing.Pic.mk_tensor,
    CommRing.Pic.mk_dual]
end KnudsenMumfordPicDef
end CommRing.Pic

/-! ### Plücker determinant modules and Picard polarizations on Grassmannians -/

namespace Module.Grassmannian

/-- The **Plücker determinant module** $\mathcal{L}_{\mathrm{Pl}}(N) := \bigwedge^k_A (P / N_0)$ of
$N \in \mathrm{Gr}(k, P; A)$ ($\bigwedge^k_A ((A \otimes_R M) / N_0)$ when $P = A \otimes_R M$). -/
abbrev pluckerModule {A P : Type*} [CommRing A] [AddCommGroup P] [Module A P]
    {k : ℕ} (N : G(k, P; A)) : Type _ := ⋀[A]^k (P ⧸ N.toSubmodule)

/-- The Plücker determinant module $\mathcal{L}_{\mathrm{Pl}}(N)$ is invertible over $A$. -/
instance instInvertiblePluckerModule {A P : Type*} [CommRing A] [AddCommGroup P] [Module A P]
    {k : ℕ} (N : G(k, P; A)) : Module.Invertible A N.pluckerModule :=
  exteriorPower.invertible_of_rankAtStalk_eq N.rankAtStalk_eq

/-- The **Plücker Picard class** $[\mathcal{L}_{\mathrm{Pl}}(N)] \in \mathrm{Pic}(A)$ of
$N \in \mathrm{Gr}(k, P; A)$. -/
noncomputable def pluckerPic {A : Type u} [CommRing A] {P : Type*} [AddCommGroup P] [Module A P]
    {k : ℕ} (N : G(k, P; A)) : CommRing.Pic A :=
  CommRing.Pic.picardDet A k (P ⧸ N.toSubmodule) N.rankAtStalk_eq

/-- Definitional equation for `pluckerPic` as the Picard class of `pluckerModule`. -/
theorem pluckerPic_def {A : Type u} [CommRing A] {P : Type*} [AddCommGroup P] [Module A P]
    {k : ℕ} (N : G(k, P; A)) : N.pluckerPic = CommRing.Pic.mk A N.pluckerModule := (rfl)

/-- At rank $k = 0$, the Plücker Picard class of every Grassmannian point is trivial. -/
@[simp, grind =]
theorem pluckerPic_zero {A : Type u} [CommRing A] {P : Type*} [AddCommGroup P] [Module A P]
    (N : G(0, P; A)) : N.pluckerPic = 1 := CommRing.Pic.picardDet_zero N.rankAtStalk_eq
end Module.Grassmannian

/-! ### Splitting-independent short-exact determinant isomorphism -/

namespace Module

private noncomputable def splitEquivOfSection {R : Type*} [CommRing R] {P' P P'' : Type*}
    [AddCommGroup P'] [Module R P'] [AddCommGroup P] [Module R P] [AddCommGroup P''] [Module R P'']
    {f : P' →ₗ[R] P} {g : P →ₗ[R] P''} (hf : Function.Injective f) (hfg : Function.Exact f g)
    (σ : P'' →ₗ[R] P) (hσ : g ∘ₗ σ = LinearMap.id) : (P' × P'') ≃ₗ[R] P :=
  LinearEquiv.ofBijective (f.coprod σ) ⟨fun ⟨_, w₁⟩ ⟨_, w₂⟩ h ↦ by
    have hw : w₁ = w₂ := by
      have hg_eq := congrArg g h
      simp only [LinearMap.coprod_apply, map_add, hfg.apply_apply_eq_zero, zero_add] at hg_eq
      simpa [← LinearMap.comp_apply, hσ] using hg_eq
    subst hw; exact Prod.ext (hf (add_right_cancel h)) rfl, fun x ↦ by
      obtain ⟨u, hu⟩ := (hfg (x - σ (g x))).mp (by
        rw [map_sub, ← LinearMap.comp_apply, hσ, LinearMap.id_apply, sub_self])
      exact ⟨(u, g x), by simp [LinearMap.coprod_apply, hu]⟩⟩

/-- **Stalk-rank additivity in projective short exact sequences.** Given an exact sequence
$0 \to P' \xrightarrow{f} P \xrightarrow{g} P'' \to 0$ with $P', P''$ finite projective of constant
stalk ranks $a, c$ on $\mathrm{Spec}(R)$, $P$ has constant stalk rank $a + c$. -/
theorem rankAtStalk_eq_add_of_exact {R : Type*} [CommRing R] {P' P P'' : Type*}
    [AddCommGroup P'] [Module R P'] [Module.Finite R P'] [Module.Projective R P']
    [AddCommGroup P] [Module R P]
    [AddCommGroup P''] [Module R P''] [Module.Finite R P''] [Module.Projective R P'']
    {f : P' →ₗ[R] P} {g : P →ₗ[R] P''}
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g) {a c : ℕ}
    (ha : ∀ p : PrimeSpectrum R, Module.rankAtStalk P' p = a)
    (hc : ∀ p : PrimeSpectrum R, Module.rankAtStalk P'' p = c) (p : PrimeSpectrum R) :
    Module.rankAtStalk P p = a + c := by
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property g LinearMap.id hg
  rw [← congrFun (Module.rankAtStalk_eq_of_equiv (splitEquivOfSection hf hfg σ hσ)) p,
    Module.rankAtStalk_prod, Pi.add_apply, ha p, hc p]
end Module

namespace exteriorPower

private theorem coe_isLocalizedModule_map_mk {R M N : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    (S : Submonoid R) (A : Type*) [CommSemiring A] [Algebra R A] [IsLocalization S A]
    (φ : M →ₗ[R] N) :
    ⇑(IsLocalizedModule.map S (TensorProduct.mk R A M 1) (TensorProduct.mk R A N 1) φ) =
      ⇑(φ.baseChange A) := by
  have h : IsLocalizedModule.map S (TensorProduct.mk R A M 1) (TensorProduct.mk R A N 1) φ =
      (φ.baseChange A).restrictScalars R := by
    refine IsLocalizedModule.ext S (TensorProduct.mk R A M 1)
      (IsLocalizedModule.map_units (TensorProduct.mk R A N 1)) (LinearMap.ext fun t ↦ ?_)
    simpa [LinearMap.comp_apply] using
      IsLocalizedModule.map_apply S (TensorProduct.mk R A M 1) (TensorProduct.mk R A N 1) φ t
  rw [h]; rfl

section ShortExact
variable {R : Type*} [CommRing R] {P' P P'' : Type*}
  [AddCommGroup P'] [Module R P'] [AddCommGroup P] [Module R P] [AddCommGroup P''] [Module R P'']
  {f : P' →ₗ[R] P} {g : P →ₗ[R] P''}

private theorem wedgeTensor_ιMulti_tmul_ιMulti {S M N : Type*} [CommRing S]
    [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N] {a c : ℕ}
    (u : Fin a → M) (w : Fin c → N) :
    TauCeti.exteriorPower.wedgeTensor S M N a c (a + c) rfl
      (exteriorPower.ιMulti S a u ⊗ₜ[S] exteriorPower.ιMulti S c w) =
      exteriorPower.ιMulti S (a + c)
        (Fin.append (LinearMap.inl S M N ∘ u) (LinearMap.inr S M N ∘ w)) := by
  apply Subtype.ext
  rw [TauCeti.exteriorPower.coe_wedgeTensor_tmul, ← _root_.exteriorPower.coe_map,
    ← _root_.exteriorPower.coe_map, _root_.exteriorPower.map_apply_ιMulti,
    _root_.exteriorPower.map_apply_ιMulti, _root_.exteriorPower.ιMulti_apply_coe,
    _root_.exteriorPower.ιMulti_apply_coe, _root_.exteriorPower.ιMulti_apply_coe,
    ExteriorAlgebra.ιMulti_mul_ιMulti]

private theorem ext_ιMulti {M Q : Type*} [AddCommGroup M] [Module R M] [AddCommGroup Q] [Module R Q]
    {n : ℕ} {ψ₁ ψ₂ : (⋀[R]^n M) →ₗ[R] Q}
    (h : ∀ u : Fin n → M, ψ₁ (exteriorPower.ιMulti R n u) = ψ₂ (exteriorPower.ιMulti R n u)) :
    ψ₁ = ψ₂ := by
  apply LinearMap.ext; intro y
  have hy : y ∈ Submodule.span R (Set.range (exteriorPower.ιMulti R n (M := M))) := by
    rw [exteriorPower.ιMulti_span]; trivial
  induction hy using Submodule.span_induction with
  | mem _ hm => obtain ⟨u, rfl⟩ := hm; exact h u
  | zero => simp
  | add _ _ _ _ h₁ h₂ => simp [h₁, h₂]
  | smul _ _ _ hz => simp [hz]

private theorem linearMap_ext_on_ιMulti_tmul {Q : Type*} [AddCommGroup Q] [Module R Q] {a c : ℕ}
    {φ₁ φ₂ : ((⋀[R]^a P') ⊗[R] (⋀[R]^c P'')) →ₗ[R] Q}
    (h : ∀ (u : Fin a → P') (w : Fin c → P''),
      φ₁ (exteriorPower.ιMulti R a u ⊗ₜ[R] exteriorPower.ιMulti R c w) =
        φ₂ (exteriorPower.ιMulti R a u ⊗ₜ[R] exteriorPower.ιMulti R c w)) : φ₁ = φ₂ :=
  TensorProduct.ext (ext_ιMulti fun u ↦ ext_ιMulti fun w ↦ h u w)

private theorem baseChange_injective_of_flat {A : Type*} [CommRing A] [Algebra R A]
    [Module.Flat R A] (hf : Function.Injective f) : Function.Injective (f.baseChange A) := by
  rw [LinearMap.baseChange_eq_lTensor]
  exact Module.Flat.lTensor_preserves_injective_linearMap f hf

private theorem baseChange_exact_of_flat {A : Type*} [CommRing A] [Algebra R A]
    [Module.Flat R A] (hfg : Function.Exact f g) :
    Function.Exact (f.baseChange A) (g.baseChange A) := by
  rw [LinearMap.baseChange_eq_lTensor, LinearMap.baseChange_eq_lTensor]
  exact Module.Flat.lTensor_exact A hfg

private theorem splitDetMap_baseChange_eq {A : Type*} [CommRing A] [Algebra R A] [Module.Flat R A]
    {a c : ℕ} (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (σ : P'' →ₗ[R] P) (hσ : g ∘ₗ σ = LinearMap.id)
    (b' : Module.Basis (Fin a) A (A ⊗[R] P')) (b'' : Module.Basis (Fin c) A (A ⊗[R] P'')) :
    let Θ := exteriorPower.map (a + c) (f.coprod σ) ∘ₗ
      TauCeti.exteriorPower.wedgeTensor R P' P'' a c (a + c) rfl
    let eL := (AlgebraTensorModule.distribBaseChange R A (⋀[R]^a P') (⋀[R]^c P'')).trans
      (TensorProduct.congr (TauCeti.exteriorPower.equivBaseChange A a).symm
        (TauCeti.exteriorPower.equivBaseChange A c).symm)
    Θ.baseChange A =
      (TauCeti.exteriorPower.equivBaseChange A (a + c)).toLinearMap ∘ₗ
        (TauCeti.exteriorPower.shortExactEquivOfBasis (baseChange_injective_of_flat hf)
          (baseChange_exact_of_flat hfg)
          (LinearMap.baseChange_surjective A hg) b' b'').toLinearMap ∘ₗ eL.toLinearMap := by
  intro Θ eL
  let RHS := (TauCeti.exteriorPower.equivBaseChange A (a + c)).toLinearMap ∘ₗ
    (TauCeti.exteriorPower.shortExactEquivOfBasis (baseChange_injective_of_flat hf)
      (baseChange_exact_of_flat hfg)
      (LinearMap.baseChange_surjective A hg) b' b'').toLinearMap ∘ₗ eL.toLinearMap
  change Θ.baseChange A = RHS
  suffices hφ : (Θ.baseChange A).restrictScalars R ∘ₗ TensorProduct.mk R A _ 1 =
      RHS.restrictScalars R ∘ₗ TensorProduct.mk R A _ 1 by
    refine AlgebraTensorModule.ext fun s x ↦ ?_
    rw [show s ⊗ₜ[R] x = s • ((1 : A) ⊗ₜ[R] x) by simp [TensorProduct.smul_tmul'],
      map_smul, map_smul]
    exact congrArg (s • ·) (LinearMap.congr_fun hφ x)
  refine linearMap_ext_on_ιMulti_tmul fun u w ↦ ?_
  have hΘ : Θ (exteriorPower.ιMulti R a u ⊗ₜ[R] exteriorPower.ιMulti R c w) =
      exteriorPower.ιMulti R (a + c) (Fin.append (f ∘ u) (σ ∘ w)) := by
    simp only [Θ, LinearMap.comp_apply, wedgeTensor_ιMulti_tmul_ιMulti,
      exteriorPower.map_apply_ιMulti]
    exact congrArg _ (funext fun i ↦ Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) i)
  have hwA : (fun i ↦ (1 : A) ⊗ₜ[R] w i) = (g.baseChange A) ∘ (fun i ↦ (1 : A) ⊗ₜ[R] σ (w i)) :=
    funext fun i ↦ by simpa using congrArg ((1 : A) ⊗ₜ[R] ·) (LinearMap.congr_fun hσ (w i)).symm
  have happ : Fin.append ((f.baseChange A) ∘ fun i ↦ (1 : A) ⊗ₜ[R] u i)
      (fun i ↦ (1 : A) ⊗ₜ[R] σ (w i)) = fun i ↦ (1 : A) ⊗ₜ[R] Fin.append (f ∘ u) (σ ∘ w) i :=
    funext fun i ↦ Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) i
  change (Θ.baseChange A) ((1 : A) ⊗ₜ[R]
      (exteriorPower.ιMulti R a u ⊗ₜ[R] exteriorPower.ιMulti R c w)) =
    TauCeti.exteriorPower.equivBaseChange A (a + c)
      ((TauCeti.exteriorPower.shortExactEquivOfBasis _ _ _ b' b'')
        (eL ((1 : A) ⊗ₜ[R] (exteriorPower.ιMulti R a u ⊗ₜ[R] exteriorPower.ιMulti R c w))))
  rw [LinearMap.baseChange_tmul, hΘ]
  simp only [eL, LinearEquiv.trans_apply, AlgebraTensorModule.distribBaseChange_tmul,
    TensorProduct.congr_tmul, TauCeti.exteriorPower.equivBaseChange_symm_tmul_ιMulti, one_smul]
  rw [hwA, TauCeti.exteriorPower.shortExactEquivOfBasis_tmul_ιMulti, happ]; simp

private theorem splitDetMap_bijective_flat {A : Type*} [CommRing A] [Algebra R A] [Module.Flat R A]
    {a c : ℕ} (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (σ : P'' →ₗ[R] P) (hσ : g ∘ₗ σ = LinearMap.id)
    (b' : Module.Basis (Fin a) A (A ⊗[R] P')) (b'' : Module.Basis (Fin c) A (A ⊗[R] P'')) :
    Function.Bijective ((exteriorPower.map (a + c) (f.coprod σ) ∘ₗ
      TauCeti.exteriorPower.wedgeTensor R P' P'' a c (a + c) rfl).baseChange A) := by
  rw [splitDetMap_baseChange_eq hf hfg hg σ hσ b' b'']
  exact (TauCeti.exteriorPower.equivBaseChange A (a + c)).bijective.comp
    ((TauCeti.exteriorPower.shortExactEquivOfBasis _ _ _ b' b'').bijective.comp
      ((AlgebraTensorModule.distribBaseChange R A (⋀[R]^a P') (⋀[R]^c P'')).trans
        (TensorProduct.congr (TauCeti.exteriorPower.equivBaseChange A a).symm
          (TauCeti.exteriorPower.equivBaseChange A c).symm)).bijective)

section Projective
variable [Module.Finite R P'] [Module.Projective R P']
  [Module.Finite R P''] [Module.Projective R P''] {a c : ℕ}

private theorem splitDetMap_bijective
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (ha : ∀ p : PrimeSpectrum R, Module.rankAtStalk P' p = a)
    (hc : ∀ p : PrimeSpectrum R, Module.rankAtStalk P'' p = c)
    (σ : P'' →ₗ[R] P) (hσ : g ∘ₗ σ = LinearMap.id) :
    Function.Bijective (exteriorPower.map (a + c) (f.coprod σ) ∘ₗ
      TauCeti.exteriorPower.wedgeTensor R P' P'' a c (a + c) rfl) := by
  let Θ := exteriorPower.map (a + c) (f.coprod σ) ∘ₗ
    TauCeti.exteriorPower.wedgeTensor R P' P'' a c (a + c) rfl
  refine bijective_of_isLocalized_maximal
    (fun m _ ↦ Localization.AtPrime m ⊗[R] ((⋀[R]^a P') ⊗[R] (⋀[R]^c P'')))
    (fun m _ ↦ TensorProduct.mk R (Localization.AtPrime m) _ 1)
    (fun m _ ↦ Localization.AtPrime m ⊗[R] ⋀[R]^(a + c) P)
    (fun m _ ↦ TensorProduct.mk R (Localization.AtPrime m) _ 1) Θ fun m hm ↦ ?_
  let A := Localization.AtPrime m
  have : Module.Free A (A ⊗[R] P') := Module.free_of_flat_of_isLocalRing
  have : Module.Free A (A ⊗[R] P'') := Module.free_of_flat_of_isLocalRing
  rw [coe_isLocalizedModule_map_mk m.primeCompl (Localization.AtPrime m) Θ]
  exact splitDetMap_bijective_flat hf hfg hg σ hσ
    (Module.finBasisOfFinrankEq A (A ⊗[R] P')
      ((Module.rankAtStalk_eq_finrank_tensorProduct (M := P') ⟨m, hm.isPrime⟩).symm.trans (ha _)))
    (Module.finBasisOfFinrankEq A (A ⊗[R] P'')
      ((Module.rankAtStalk_eq_finrank_tensorProduct (M := P'') ⟨m, hm.isPrime⟩).symm.trans (hc _)))

private theorem splitDetMap_tmul_ιMulti
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (ha : ∀ p : PrimeSpectrum R, Module.rankAtStalk P' p = a)
    (hc : ∀ p : PrimeSpectrum R, Module.rankAtStalk P'' p = c)
    (σ : P'' →ₗ[R] P) (hσ : g ∘ₗ σ = LinearMap.id) (u : Fin a → P') (v : Fin c → P) :
    (exteriorPower.map (a + c) (f.coprod σ) ∘ₗ
      TauCeti.exteriorPower.wedgeTensor R P' P'' a c (a + c) rfl)
        (exteriorPower.ιMulti R a u ⊗ₜ[R] exteriorPower.ιMulti R c (g ∘ v)) =
      exteriorPower.ιMulti R (a + c) (Fin.append (f ∘ u) v) := by
  let Θ := exteriorPower.map (a + c) (f.coprod σ) ∘ₗ
    TauCeti.exteriorPower.wedgeTensor R P' P'' a c (a + c) rfl
  refine Module.eq_of_localization_maximal
    (fun m _ ↦ Localization.AtPrime m ⊗[R] ⋀[R]^(a + c) P)
    (fun m _ ↦ TensorProduct.mk R (Localization.AtPrime m) _ 1) _ _ fun m hm ↦ ?_
  let A := Localization.AtPrime m
  have : Module.Free A (A ⊗[R] P') := Module.free_of_flat_of_isLocalRing
  have : Module.Free A (A ⊗[R] P'') := Module.free_of_flat_of_isLocalRing
  let b' := Module.finBasisOfFinrankEq A (A ⊗[R] P')
    ((Module.rankAtStalk_eq_finrank_tensorProduct (M := P') ⟨m, hm.isPrime⟩).symm.trans (ha _))
  let b'' := Module.finBasisOfFinrankEq A (A ⊗[R] P'')
    ((Module.rankAtStalk_eq_finrank_tensorProduct (M := P'') ⟨m, hm.isPrime⟩).symm.trans (hc _))
  have hgvA : (fun i ↦ (1 : A) ⊗ₜ[R] g (v i)) = (g.baseChange A) ∘ (fun i ↦ (1 : A) ⊗ₜ[R] v i) :=
    funext fun _ ↦ by simp
  have happ : Fin.append ((f.baseChange A) ∘ fun i ↦ (1 : A) ⊗ₜ[R] u i)
      (fun i ↦ (1 : A) ⊗ₜ[R] v i) = fun i ↦ (1 : A) ⊗ₜ[R] Fin.append (f ∘ u) v i :=
    funext fun i ↦ Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) i
  change (1 : A) ⊗ₜ[R] Θ (exteriorPower.ιMulti R a u ⊗ₜ[R] exteriorPower.ιMulti R c (g ∘ v)) =
    (1 : A) ⊗ₜ[R] exteriorPower.ιMulti R (a + c) (Fin.append (f ∘ u) v)
  rw [(LinearMap.baseChange_tmul Θ 1 _).symm, splitDetMap_baseChange_eq hf hfg hg σ hσ b' b'']
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
    AlgebraTensorModule.distribBaseChange_tmul, TensorProduct.congr_tmul,
    TauCeti.exteriorPower.equivBaseChange_symm_tmul_ιMulti, one_smul]
  change TauCeti.exteriorPower.equivBaseChange A (a + c)
      (TauCeti.exteriorPower.shortExactEquivOfBasis _ _ _ b' b''
        (exteriorPower.ιMulti A a (fun i ↦ (1 : A) ⊗ₜ[R] u i) ⊗ₜ[A]
          exteriorPower.ιMulti A c (fun i ↦ (1 : A) ⊗ₜ[R] g (v i)))) = _
  rw [hgvA, TauCeti.exteriorPower.shortExactEquivOfBasis_tmul_ιMulti, happ,
    TauCeti.exteriorPower.equivBaseChange_ιMulti_tmul, Finset.prod_const_one]

section ExactAPI
variable (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g)
  (ha : ∀ p : PrimeSpectrum R, Module.rankAtStalk P' p = a)
  (hc : ∀ p : PrimeSpectrum R, Module.rankAtStalk P'' p = c)

/-- **Canonical short-exact determinant isomorphism for constant-rank projective modules.**
Given $0 \to P' \xrightarrow{f} P \xrightarrow{g} P'' \to 0$ exact with $P', P''$ finite projective
of constant stalk ranks $a, c$, sends $(u_1 \wedge \dots \wedge u_a) \otimes (g(v_1) \wedge \dots
\wedge g(v_c))$ to $f(u_1) \wedge \dots \wedge f(u_a) \wedge v_1 \wedge \dots \wedge v_c$. -/
noncomputable def projectiveShortExactDetEquiv :
    (⋀[R]^a P') ⊗[R] (⋀[R]^c P'') ≃ₗ[R] ⋀[R]^(a + c) P :=
  let hsec := Module.projective_lifting_property g LinearMap.id hg
  LinearEquiv.ofBijective
    (exteriorPower.map (a + c) (f.coprod hsec.choose) ∘ₗ
      TauCeti.exteriorPower.wedgeTensor R P' P'' a c (a + c) rfl)
    (splitDetMap_bijective hf hfg hg ha hc hsec.choose hsec.choose_spec)

/-- **Universal wedge characterization of `projectiveShortExactDetEquiv`.** -/
@[simp, grind =]
theorem projectiveShortExactDetEquiv_tmul_ιMulti (u : Fin a → P') (v : Fin c → P) :
    projectiveShortExactDetEquiv hf hfg hg ha hc
        (exteriorPower.ιMulti R a u ⊗ₜ[R] exteriorPower.ιMulti R c (g ∘ v)) =
      exteriorPower.ιMulti R (a + c) (Fin.append (f ∘ u) v) :=
  splitDetMap_tmul_ιMulti hf hfg hg ha hc _
    (Module.projective_lifting_property g LinearMap.id hg).choose_spec u v

/-- Action of `(projectiveShortExactDetEquiv ...).symm` on an appended elementary wedge. -/
@[simp, grind =]
theorem projectiveShortExactDetEquiv_symm_ιMulti (u : Fin a → P') (v : Fin c → P) :
    (projectiveShortExactDetEquiv hf hfg hg ha hc).symm
        (exteriorPower.ιMulti R (a + c) (Fin.append (f ∘ u) v)) =
      exteriorPower.ιMulti R a u ⊗ₜ[R] exteriorPower.ιMulti R c (g ∘ v) :=
  (projectiveShortExactDetEquiv hf hfg hg ha hc).symm_apply_eq.mpr
    (projectiveShortExactDetEquiv_tmul_ιMulti hf hfg hg ha hc u v).symm

/-- **Splitting independence and uniqueness of `projectiveShortExactDetEquiv`.** -/
theorem projectiveShortExactDetEquiv_unique
    (e : (⋀[R]^a P') ⊗[R] (⋀[R]^c P'') ≃ₗ[R] ⋀[R]^(a + c) P)
    (he : ∀ (u : Fin a → P') (v : Fin c → P),
      e (exteriorPower.ιMulti R a u ⊗ₜ[R] exteriorPower.ιMulti R c (g ∘ v)) =
        exteriorPower.ιMulti R (a + c) (Fin.append (f ∘ u) v)) :
    e = projectiveShortExactDetEquiv hf hfg hg ha hc := by
  apply LinearEquiv.toLinearMap_injective; refine linearMap_ext_on_ιMulti_tmul fun u w ↦ ?_
  let v : Fin c → P := fun j ↦ (hg (w j)).choose
  have hv : g ∘ v = w := funext fun j ↦ (hg (w j)).choose_spec
  rw [← hv, LinearEquiv.coe_coe, LinearEquiv.coe_coe, he u v,
    projectiveShortExactDetEquiv_tmul_ιMulti]
end ExactAPI
end Projective
end ShortExact
end exteriorPower

namespace CommRing.Pic

/-- **Short-exact multiplicativity of determinant Picard classes.** For a short exact sequence
$0 \to P' \xrightarrow{f} P \xrightarrow{g} P'' \to 0$ of finite projective $R$-modules of constant
stalk ranks $a$, $a + c$, and $c$, $[\det_{a+c}(P)] = [\det_a(P')] \cdot [\det_c(P'')]$. -/
theorem picardDet_shortExact {R : Type u} [CommRing R] {P' P P'' : Type*}
    [AddCommGroup P'] [Module R P'] [Module.Finite R P'] [Module.Projective R P']
    [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P]
    [AddCommGroup P''] [Module R P''] [Module.Finite R P''] [Module.Projective R P'']
    {f : P' →ₗ[R] P} {g : P →ₗ[R] P''}
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g) {a c : ℕ}
    (hP' : ∀ p : PrimeSpectrum R, Module.rankAtStalk P' p = a)
    (hP : ∀ p : PrimeSpectrum R, Module.rankAtStalk P p = a + c)
    (hP'' : ∀ p : PrimeSpectrum R, Module.rankAtStalk P'' p = c) :
    picardDet R (a + c) P hP = picardDet R a P' hP' * picardDet R c P'' hP'' := by
  have := exteriorPower.invertible_of_rankAtStalk_eq hP'
  have := exteriorPower.invertible_of_rankAtStalk_eq hP''
  have := exteriorPower.invertible_of_rankAtStalk_eq hP
  rw [picardDet_def, picardDet_def, picardDet_def, ← CommRing.Pic.mk_tensor]
  exact CommRing.Pic.mk_eq_mk_iff.mpr
    ⟨(exteriorPower.projectiveShortExactDetEquiv hf hfg hg hP' hP'').symm⟩
end CommRing.Pic

/-! ### Grassmannian Plücker base-change compatibility and universal determinant duality -/

namespace Module.Grassmannian

section BaseChangeAndDuality
variable {R : Type u} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

private noncomputable def pluckerModuleBaseChangeEquiv
    {A B : Type w} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
    [Algebra A B] [IsScalarTower R A B] {k : ℕ} (N : G(k, A ⊗[R] M; A)) :
    B ⊗[A] N.pluckerModule ≃ₗ[B] (N.map (IsScalarTower.toAlgHom R A B)).pluckerModule :=
  (TauCeti.exteriorPower.equivBaseChange B k).symm.trans
    (((baseChangeMkQEquiv (B := B) N.toSubmodule).symm.trans
      (Submodule.quotEquivOfEq _ _ (map_toAlgHom_toSubmodule N).symm)).exteriorPower k)

/-- Canonical $B$-linear isomorphism
$B \otimes_A \mathcal{L}_{\mathrm{Pl}}(N) \simeq_B \mathcal{L}_{\mathrm{Pl}}(\varphi_* N)$ along an
$R$-algebra homomorphism $\varphi \colon A \to B$. -/
noncomputable def pluckerModuleMapEquiv
    {A B : Type w} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
    (φ : A →ₐ[R] B) {k : ℕ} (N : G(k, A ⊗[R] M; A)) :
    let : Algebra A B := φ.toRingHom.toAlgebra
    B ⊗[A] N.pluckerModule ≃ₗ[B] (N.map φ).pluckerModule :=
  let : Algebra A B := φ.toRingHom.toAlgebra
  have : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq' φ.comp_algebraMap.symm
  have hφ : IsScalarTower.toAlgHom R A B = φ := AlgHom.ext fun _ ↦ rfl
  (pluckerModuleBaseChangeEquiv N).trans
    ((Submodule.quotEquivOfEq _ _ (by rw [hφ])).exteriorPower k)

/-- **Base-change compatibility of the Plücker Picard class.** Along $\varphi \colon A \to B$,
$\mathrm{Pic}(\varphi)([\mathcal{L}_{\mathrm{Pl}}(N)]) =
[\mathcal{L}_{\mathrm{Pl}}(\varphi_* N)]$. -/
@[simp, grind =]
theorem mapRingHom_pluckerPic {A B : Type w} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
    (φ : A →ₐ[R] B) {k : ℕ} (N : G(k, A ⊗[R] M; A)) :
    CommRing.Pic.mapRingHom (φ : A →+* B) N.pluckerPic = (N.map φ).pluckerPic := by
  let : Algebra A B := φ.toRingHom.toAlgebra
  change CommRing.Pic.mapAlgebra A B (CommRing.Pic.mk A N.pluckerModule) =
    CommRing.Pic.mk B (N.map φ).pluckerModule
  rw [CommRing.Pic.mapAlgebra_apply, CommRing.Pic.mk_eq_mk_iff]
  exact ⟨(CommRing.Pic.mk.linearEquiv A N.pluckerModule).baseChange A B ≪≫ₗ
    pluckerModuleMapEquiv φ N⟩

section ProjectiveAmbient
variable [Module.Finite R M] [Module.Projective R M] {n k : ℕ}

/-- **Universal Grassmannian determinant duality.** When $M$ is finite projective over $R$ of
constant stalk rank $n$ and $k \le n$, for every $R$-algebra $A$ and
$N \in \mathrm{Gr}(k, A \otimes_R M; A)$ we have
$\mathrm{Pic}(R \to A)([\det_n(M)]) = [\det_{n-k}(N_0)] \cdot [\mathcal{L}_{\mathrm{Pl}}(N)]$. -/
theorem picardDet_baseChange_eq_mul_pluckerPic
    (hn : ∀ p : PrimeSpectrum R, Module.rankAtStalk M p = n) (hk : k ≤ n)
    {A : Type v} [CommRing A] [Algebra R A] (N : G(k, A ⊗[R] M; A)) :
    CommRing.Pic.mapAlgebra R A (CommRing.Pic.picardDet R n M hn) =
      CommRing.Pic.picardDet A (n - k) N.toSubmodule
        (rankAtStalk_toSubmodule hn hk N) * N.pluckerPic := by
  have hnA : ∀ q : PrimeSpectrum A, Module.rankAtStalk (R := A) (A ⊗[R] M) q = (n - k) + k :=
    fun q ↦ by rw [Nat.sub_add_cancel hk, Module.rankAtStalk_baseChange, hn]
  have hex : Function.Exact N.toSubmodule.subtype N.toSubmodule.mkQ := by
    rw [LinearMap.exact_iff, N.toSubmodule.ker_mkQ, Submodule.range_subtype]
  have hse := CommRing.Pic.picardDet_shortExact
    N.toSubmodule.injective_subtype hex N.toSubmodule.mkQ_surjective
    (rankAtStalk_toSubmodule hn hk N) hnA N.rankAtStalk_eq
  rw [CommRing.Pic.mapAlgebra_picardDet A hn]
  change _ = _ * CommRing.Pic.picardDet A k ((A ⊗[R] M) ⧸ N.toSubmodule) N.rankAtStalk_eq
  rw [← hse]; exact CommRing.Pic.picardDet_congr_rank (Nat.sub_add_cancel hk).symm _ hnA

/-- Ring-homomorphism form of universal Grassmannian determinant duality in $\mathrm{Pic}(A)$. -/
theorem mapRingHom_picardDet_eq_mul_pluckerPic
    (hn : ∀ p : PrimeSpectrum R, Module.rankAtStalk M p = n) (hk : k ≤ n)
    {A : Type v} [CommRing A] [Algebra R A] (N : G(k, A ⊗[R] M; A)) :
    CommRing.Pic.mapRingHom (algebraMap R A) (CommRing.Pic.picardDet R n M hn) =
      CommRing.Pic.picardDet A (n - k) N.toSubmodule
        (rankAtStalk_toSubmodule hn hk N) * N.pluckerPic := by
  rw [CommRing.Pic.mapRingHom_algebraMap]; exact picardDet_baseChange_eq_mul_pluckerPic hn hk N
end ProjectiveAmbient
end BaseChangeAndDuality
end Module.Grassmannian

/-! ### Base change, Goldman orientation scaling, and resolution invariance -/

namespace Module

/-- **Base-change commutation of Knudsen–Mumford determinant modules.** Canonical $S$-linear
isomorphism $S \otimes_R \det_{r_0, r_1}(P_0 \to P_1) \simeq_S
\det_{r_0, r_1}(S \otimes_R P_0 \to S \otimes_R P_1)$ when $P_1$ is finite projective. -/
noncomputable def knudsenMumfordDetBaseChangeEquiv {R : Type*} [CommRing R]
    (S : Type*) [CommRing S] [Algebra R S] (r₀ r₁ : ℕ) (P₀ P₁ : Type*) [AddCommGroup P₀]
    [Module R P₀] [AddCommGroup P₁] [Module R P₁] [Module.Finite R P₁] [Module.Projective R P₁] :
    S ⊗[R] knudsenMumfordDet R r₀ r₁ P₀ P₁ ≃ₗ[S]
      knudsenMumfordDet S r₀ r₁ (S ⊗[R] P₀) (S ⊗[R] P₁) :=
  (AlgebraTensorModule.distribBaseChange R S (⋀[R]^r₀ P₀) (Module.Dual R (⋀[R]^r₁ P₁))).trans
    (TensorProduct.congr (TauCeti.exteriorPower.equivBaseChange S r₀).symm
      ((TauCeti.Module.Dual.baseChangeEvaluationEquiv (R := R) (A := S) (M := ⋀[R]^r₁ P₁)).trans
        (TauCeti.exteriorPower.equivBaseChange (R := R) (M := P₁) S r₁).dualMap))

/-- Action of `knudsenMumfordDetBaseChangeEquiv` on an elementary base-changed tensor. -/
@[simp]
theorem knudsenMumfordDetBaseChangeEquiv_tmul_ιMulti {R : Type*} [CommRing R]
    (S : Type*) [CommRing S] [Algebra R S] {r₀ r₁ : ℕ} {P₀ P₁ : Type*}
    [AddCommGroup P₀] [Module R P₀]
    [AddCommGroup P₁] [Module R P₁] [Module.Finite R P₁] [Module.Projective R P₁]
    (s : S) (u : Fin r₀ → P₀) (φ : Module.Dual R (⋀[R]^r₁ P₁)) :
    knudsenMumfordDetBaseChangeEquiv S r₀ r₁ P₀ P₁
        (s ⊗ₜ[R] (exteriorPower.ιMulti R r₀ u ⊗ₜ[R] φ)) =
      (s • exteriorPower.ιMulti S r₀ (fun i ↦ (1 : S) ⊗ₜ[R] u i)) ⊗ₜ[S]
        (TauCeti.Module.Dual.baseChangeEvaluation (R := R) (A := S) (M := ⋀[R]^r₁ P₁)
          ((1 : S) ⊗ₜ[R] φ) ∘ₗ (TauCeti.exteriorPower.equivBaseChange S r₁).toLinearMap) := by
  simp [knudsenMumfordDetBaseChangeEquiv]; rfl

section OrientationScaling
variable {R : Type*} [CommRing R] {r : ℕ} {P₀ P₁ : Type*}
  [AddCommGroup P₀] [Module R P₀] [Module.Finite R P₀] [Module.Projective R P₀]
  [AddCommGroup P₁] [Module R P₁]

/-- **Acyclic orientation trivialization.** An $R$-linear isomorphism $e \colon P_0 \simeq_R P_1$
between finite projective $R$-modules of constant stalk rank $r$ induces
$\tau_e \colon \det_{r, r}(P_0 \to P_1) \simeq_R R$ via $x \otimes \varphi \mapsto
\varphi(\bigwedge^r e (x))$. -/
noncomputable def knudsenMumfordTrivOfEquiv
    (hr : ∀ p : PrimeSpectrum R, Module.rankAtStalk P₀ p = r) (e : P₀ ≃ₗ[R] P₁) :
    knudsenMumfordDet R r r P₀ P₁ ≃ₗ[R] R :=
  have : Module.Finite R P₁ := Module.Finite.equiv e
  have : Module.Projective R P₁ := Module.Projective.of_equiv e
  let : Module.Invertible R (⋀[R]^r P₁) := exteriorPower.invertible_of_rankAtStalk_eq fun p ↦ by
    rw [← congrFun (Module.rankAtStalk_eq_of_equiv e) p, hr p]
  (TensorProduct.congr (e.exteriorPower r) (LinearEquiv.refl R (Module.Dual R (⋀[R]^r P₁)))).trans
    ((TensorProduct.comm R (⋀[R]^r P₁) (Module.Dual R (⋀[R]^r P₁))).trans
      (Module.Invertible.linearEquiv R (⋀[R]^r P₁)))

/-- Evaluation of `knudsenMumfordTrivOfEquiv` on a pure tensor $x \otimes \varphi$. -/
@[simp, grind =]
theorem knudsenMumfordTrivOfEquiv_tmul (hr : ∀ p : PrimeSpectrum R, Module.rankAtStalk P₀ p = r)
    (e : P₀ ≃ₗ[R] P₁) (x : ⋀[R]^r P₀) (φ : Module.Dual R (⋀[R]^r P₁)) :
    knudsenMumfordTrivOfEquiv hr e (x ⊗ₜ[R] φ) = φ (e.exteriorPower r x) := by
  simp [knudsenMumfordTrivOfEquiv]

/-- **Goldman determinant scaling of acyclic orientation trivializations.** For any automorphism
$\alpha \colon P_0 \simeq_R P_0$,
$\tau_{e \circ \alpha} = \det_{\mathrm{proj}}(\alpha) \cdot \tau_e$. -/
theorem toLinearMap_knudsenMumfordTrivOfEquiv_trans
    (hr : ∀ p : PrimeSpectrum R, Module.rankAtStalk P₀ p = r)
    (e : P₀ ≃ₗ[R] P₁) (α : P₀ ≃ₗ[R] P₀) :
    (knudsenMumfordTrivOfEquiv hr (α.trans e)).toLinearMap =
      LinearMap.projectiveDet α.toLinearMap • (knudsenMumfordTrivOfEquiv hr e).toLinearMap := by
  refine TensorProduct.ext' fun x φ ↦ ?_
  have hα : α.exteriorPower r x = LinearMap.projectiveDet α.toLinearMap • x := by
    change exteriorPower.map r α.toLinearMap x = _
    rw [exteriorPower.map_eq_projectiveDet_smul_id hr α.toLinearMap]; simp
  simp [LinearEquiv.exteriorPower_trans, hα]

/-- Pointwise Goldman determinant scaling of `knudsenMumfordTrivOfEquiv` under composition with
an automorphism $\alpha \colon P_0 \simeq_R P_0$. -/
@[simp, grind =]
theorem knudsenMumfordTrivOfEquiv_trans_apply
    (hr : ∀ p : PrimeSpectrum R, Module.rankAtStalk P₀ p = r)
    (e : P₀ ≃ₗ[R] P₁) (α : P₀ ≃ₗ[R] P₀) (z : knudsenMumfordDet R r r P₀ P₁) :
    knudsenMumfordTrivOfEquiv hr (α.trans e) z =
      LinearMap.projectiveDet α.toLinearMap • knudsenMumfordTrivOfEquiv hr e z :=
  LinearMap.congr_fun (toLinearMap_knudsenMumfordTrivOfEquiv_trans hr e α) z

/-- Goldman's projective determinant of any $R$-linear automorphism $\alpha \colon P_0 \simeq_R P_0$
is a unit in $R^\times$. -/
theorem isUnit_projectiveDet_of_linearEquiv (α : P₀ ≃ₗ[R] P₀) :
    IsUnit (LinearMap.projectiveDet α.toLinearMap) :=
  .of_mul_eq_one (LinearMap.projectiveDet α.symm.toLinearMap) <| by
    rw [← LinearMap.projectiveDet_comp, α.comp_symm, LinearMap.projectiveDet_id]
end OrientationScaling

/-- **Projective resolution determinant isomorphism.** For an exact sequence
$0 \to P_0 \xrightarrow{d} P_1 \xrightarrow{q} Q \to 0$ with $P_0, Q$ finite projective of constant
stalk ranks $r_0, k$, $\det_{r_0, r_0 + k}(P_0 \to P_1) \simeq_R (\bigwedge^k_R Q)^*$. -/
noncomputable def knudsenMumfordResolutionEquiv {R : Type*} [CommRing R] {P₀ P₁ Q : Type*}
    [AddCommGroup P₀] [Module R P₀] [Module.Finite R P₀] [Module.Projective R P₀]
    [AddCommGroup P₁] [Module R P₁]
    [AddCommGroup Q] [Module R Q] [Module.Finite R Q] [Module.Projective R Q]
    {d : P₀ →ₗ[R] P₁} {q : P₁ →ₗ[R] Q}
    (hd : Function.Injective d) (hdq : Function.Exact d q) (hq : Function.Surjective q) {r₀ k : ℕ}
    (hr₀ : ∀ p : PrimeSpectrum R, Module.rankAtStalk P₀ p = r₀)
    (hQ : ∀ p : PrimeSpectrum R, Module.rankAtStalk Q p = k) :
    knudsenMumfordDet R r₀ (r₀ + k) P₀ P₁ ≃ₗ[R] Module.Dual R (⋀[R]^k Q) :=
  let := exteriorPower.invertible_of_rankAtStalk_eq hr₀
  (TensorProduct.congr (LinearEquiv.refl R (⋀[R]^r₀ P₀))
      ((exteriorPower.projectiveShortExactDetEquiv hd hdq hq hr₀ hQ).dualMap.trans
        (TensorProduct.dualDistribEquiv R (⋀[R]^r₀ P₀) (⋀[R]^k Q)).symm)).trans
    (Module.Invertible.leftCancelDualEquiv R (⋀[R]^r₀ P₀) (Module.Dual R (⋀[R]^k Q)))
end Module

namespace CommRing.Pic

section ComplexPicAPI
variable {R : Type u} [CommRing R] {r₀ r₁ : ℕ} {P₀ P₁ : Type*}
  [AddCommGroup P₀] [Module R P₀] [Module.Finite R P₀] [Module.Projective R P₀]
  [AddCommGroup P₁] [Module R P₁] [Module.Finite R P₁] [Module.Projective R P₁]

/-- **Base-change commutation of `knudsenMumfordPic` along an $R$-algebra $S$.** -/
theorem mapAlgebra_knudsenMumfordPic (S : Type v) [CommRing S] [Algebra R S]
    (hr₀ : ∀ p : PrimeSpectrum R, Module.rankAtStalk P₀ p = r₀)
    (hr₁ : ∀ p : PrimeSpectrum R, Module.rankAtStalk P₁ p = r₁)
    (hr₀S : ∀ q : PrimeSpectrum S, Module.rankAtStalk (R := S) (S ⊗[R] P₀) q = r₀ :=
      fun q ↦ (Module.rankAtStalk_baseChange (S := S) (M := P₀) q).trans (hr₀ _))
    (hr₁S : ∀ q : PrimeSpectrum S, Module.rankAtStalk (R := S) (S ⊗[R] P₁) q = r₁ :=
      fun q ↦ (Module.rankAtStalk_baseChange (S := S) (M := P₁) q).trans (hr₁ _)) :
    CommRing.Pic.mapAlgebra R S (knudsenMumfordPic R r₀ r₁ P₀ P₁ hr₀ hr₁) =
      knudsenMumfordPic S r₀ r₁ (S ⊗[R] P₀) (S ⊗[R] P₁) hr₀S hr₁S := by
  rw [knudsenMumfordPic_eq_mul_inv, knudsenMumfordPic_eq_mul_inv, map_mul, map_inv,
    mapAlgebra_picardDet S hr₀ hr₀S, mapAlgebra_picardDet S hr₁ hr₁S]

/-- Ring-homomorphism form of base-change commutation for `knudsenMumfordPic`. -/
theorem mapRingHom_knudsenMumfordPic {S : Type v} [CommRing S] (φ : R →+* S)
    (hr₀ : ∀ p : PrimeSpectrum R, Module.rankAtStalk P₀ p = r₀)
    (hr₁ : ∀ p : PrimeSpectrum R, Module.rankAtStalk P₁ p = r₁) :
    let : Algebra R S := φ.toAlgebra
    CommRing.Pic.mapRingHom φ (knudsenMumfordPic R r₀ r₁ P₀ P₁ hr₀ hr₁) =
      knudsenMumfordPic S r₀ r₁ (S ⊗[R] P₀) (S ⊗[R] P₁)
        (fun q ↦ (Module.rankAtStalk_baseChange (S := S) (M := P₀) q).trans (hr₀ _))
        (fun q ↦ (Module.rankAtStalk_baseChange (S := S) (M := P₁) q).trans (hr₁ _)) :=
  let : Algebra R S := φ.toAlgebra; mapAlgebra_knudsenMumfordPic S hr₀ hr₁ _ _

/-- **Projective resolution invariance.** For an exact sequence
$0 \to P_0 \xrightarrow{d} P_1 \xrightarrow{q} Q \to 0$ of finite projective $R$-modules of constant
stalk ranks $r_0$, $r_0 + k$, and $k$,
$[\det_{r_0, r_0 + k}(P_0 \to P_1)] = [\det_k(Q)]^{-1}$ in $\mathrm{Pic}(R)$. -/
theorem knudsenMumfordPic_of_exact {Q : Type*}
    [AddCommGroup Q] [Module R Q] [Module.Finite R Q] [Module.Projective R Q]
    {d : P₀ →ₗ[R] P₁} {q : P₁ →ₗ[R] Q}
    (hd : Function.Injective d) (hdq : Function.Exact d q) (hq : Function.Surjective q) {k : ℕ}
    (hr₀ : ∀ p : PrimeSpectrum R, Module.rankAtStalk P₀ p = r₀)
    (hr₁ : ∀ p : PrimeSpectrum R, Module.rankAtStalk P₁ p = r₀ + k)
    (hQ : ∀ p : PrimeSpectrum R, Module.rankAtStalk Q p = k) :
    knudsenMumfordPic R r₀ (r₀ + k) P₀ P₁ hr₀ hr₁ = (picardDet R k Q hQ)⁻¹ := by
  rw [knudsenMumfordPic_eq_mul_inv, picardDet_shortExact hd hdq hq hr₀ hr₁ hQ,
    mul_inv_rev, mul_comm (picardDet R k Q hQ)⁻¹, mul_inv_cancel_left]
end ComplexPicAPI
end CommRing.Pic

/-! ### Non-free Dedekind projective determinant witness over `ℤ[√-5]` -/

namespace Zsqrtd

/-- The non-principal prime ideal $\mathfrak{p} = (2, 1 + \sqrt{-5})$ in $\mathbb{Z}[\sqrt{-5}]$,
providing a rank-$1$ finite projective $\mathbb{Z}[\sqrt{-5}]$-module that is not free and whose
determinant Picard class has exact order $2$. -/
def zsqrtdNegFiveIdeal : Ideal (Zsqrtd (-5)) := Ideal.span {(2 : Zsqrtd (-5)), ⟨1, 1⟩}

private theorem isDomain_zsqrtdNegFive : IsDomain (Zsqrtd (-5)) :=
  have : NoZeroDivisors (Zsqrtd (-5)) := ⟨fun {a b} hab ↦ by
    have h := congrArg Zsqrtd.norm hab
    rw [Zsqrtd.norm_mul, Zsqrtd.norm_zero, mul_eq_zero,
      Zsqrtd.norm_eq_zero_iff (by decide : (-5 : ℤ) < 0),
      Zsqrtd.norm_eq_zero_iff (by decide : (-5 : ℤ) < 0)] at h; exact h⟩
  NoZeroDivisors.to_isDomain (Zsqrtd (-5))

/-- In $\mathbb{Z}[\sqrt{-5}]$, $\mathfrak{p}^2 = (2)$ as ideals. -/
theorem zsqrtdNegFiveIdeal_sq_eq_span_two :
    zsqrtdNegFiveIdeal ^ 2 = Ideal.span {(2 : Zsqrtd (-5))} := by
  rw [sq, zsqrtdNegFiveIdeal]; refine le_antisymm ?_ ?_
  · rw [Ideal.span_mul_span, Ideal.span_le]; rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_span_singleton]
    rcases Set.mem_insert_iff.mp hx with rfl | hx' <;>
      rcases Set.mem_insert_iff.mp hy with rfl | hy'
    · exact ⟨2, by decide⟩
    · rw [Set.mem_singleton_iff.mp hy']; exact ⟨⟨1, 1⟩, rfl⟩
    · rw [Set.mem_singleton_iff.mp hx']; exact ⟨⟨1, 1⟩, by decide⟩
    · rw [Set.mem_singleton_iff.mp hx', Set.mem_singleton_iff.mp hy']; exact ⟨⟨-2, 1⟩, by decide⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    have h2m : (2 : Zsqrtd (-5)) ∈ Ideal.span {(2 : Zsqrtd (-5)), ⟨1, 1⟩} :=
      Ideal.subset_span (Set.mem_insert _ _)
    have hαm : (⟨1, 1⟩ : Zsqrtd (-5)) ∈ Ideal.span {(2 : Zsqrtd (-5)), ⟨1, 1⟩} :=
      Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    rw [show (2 : Zsqrtd (-5)) = (2 : Zsqrtd (-5)) * ⟨1, 1⟩ - ⟨1, 1⟩ * ⟨1, 1⟩ - 2 * 2 by decide]
    exact Ideal.sub_mem _ (Ideal.sub_mem _ (Ideal.mul_mem_mul h2m hαm)
      (Ideal.mul_mem_mul hαm hαm)) (Ideal.mul_mem_mul h2m h2m)

private noncomputable def zsqrtdNegFiveUnit :
    have := isDomain_zsqrtdNegFive
    (Submodule (Zsqrtd (-5)) (FractionRing (Zsqrtd (-5))))ˣ := by
  have := isDomain_zsqrtdNegFive; let K := FractionRing (Zsqrtd (-5))
  have ha2_ne : algebraMap (Zsqrtd (-5)) K 2 ≠ 0 := fun h ↦
    (by decide : (2 : Zsqrtd (-5)) ≠ 0)
      (IsFractionRing.injective (Zsqrtd (-5)) K (h.trans (map_zero _).symm))
  let a2 : K := algebraMap (Zsqrtd (-5)) K 2
  let aα : K := algebraMap (Zsqrtd (-5)) K ⟨1, 1⟩
  let aβ : K := algebraMap (Zsqrtd (-5)) K ⟨1, -1⟩
  let I : Submodule (Zsqrtd (-5)) K := Submodule.span (Zsqrtd (-5)) {a2, aα}
  let J : Submodule (Zsqrtd (-5)) K := Submodule.span (Zsqrtd (-5)) {1, a2⁻¹ * aβ}
  have hmul3 : aα * (a2⁻¹ * aβ) = algebraMap (Zsqrtd (-5)) K 3 := by
    have h1 : aα * aβ = a2 * algebraMap (Zsqrtd (-5)) K 3 := by
      change algebraMap (Zsqrtd (-5)) K ⟨1, 1⟩ * algebraMap (Zsqrtd (-5)) K ⟨1, -1⟩ = _
      rw [← map_mul, show (⟨1, 1⟩ : Zsqrtd (-5)) * ⟨1, -1⟩ = 2 * 3 by decide, map_mul]
    rw [show aα * (a2⁻¹ * aβ) = a2⁻¹ * (aα * aβ) by ring, h1, ← mul_assoc,
      inv_mul_cancel₀ ha2_ne, one_mul]
  refine Units.mkOfMulEqOne I J (le_antisymm ?_ ?_)
  · rw [Submodule.span_mul_span, Submodule.span_le, Submodule.one_eq_range]
    rintro _ ⟨x, hx, y, hy, rfl⟩; change x * y ∈ _
    rcases Set.mem_insert_iff.mp hx with rfl | hx' <;>
      rcases Set.mem_insert_iff.mp hy with rfl | hy'
    · exact ⟨2, (mul_one a2).symm⟩
    · rw [Set.mem_singleton_iff.mp hy', ← mul_assoc, mul_inv_cancel₀ ha2_ne, one_mul]
      exact ⟨⟨1, -1⟩, rfl⟩
    · rw [Set.mem_singleton_iff.mp hx']; exact ⟨⟨1, 1⟩, (mul_one aα).symm⟩
    · rw [Set.mem_singleton_iff.mp hx', Set.mem_singleton_iff.mp hy']; exact ⟨3, hmul3.symm⟩
  · rw [Submodule.one_le, show (1 : K) = algebraMap (Zsqrtd (-5)) K 3 - a2 by
      change (1 : K) = algebraMap (Zsqrtd (-5)) K 3 - algebraMap (Zsqrtd (-5)) K 2
      rw [← map_sub]; norm_num]
    refine (I * J).sub_mem (hmul3 ▸ Submodule.mul_mem_mul (Submodule.subset_span (by simp))
      (Submodule.subset_span (by simp))) ?_
    simpa using Submodule.mul_mem_mul (Submodule.subset_span (Set.mem_insert a2 {aα}))
      (Submodule.subset_span (Set.mem_insert (1 : K) {a2⁻¹ * aβ}))

private theorem map_zsqrtdNegFiveIdeal_eq_unit :
    have := isDomain_zsqrtdNegFive
    Submodule.map (Algebra.linearMap (Zsqrtd (-5)) (FractionRing (Zsqrtd (-5))))
      zsqrtdNegFiveIdeal =
      (zsqrtdNegFiveUnit : Submodule (Zsqrtd (-5)) (FractionRing (Zsqrtd (-5)))) := by
  have := isDomain_zsqrtdNegFive; let K := FractionRing (Zsqrtd (-5))
  change Submodule.map (Algebra.linearMap (Zsqrtd (-5)) K)
    (Submodule.span (Zsqrtd (-5)) {(2 : Zsqrtd (-5)), ⟨1, 1⟩}) =
    Submodule.span (Zsqrtd (-5)) {algebraMap (Zsqrtd (-5)) K 2, algebraMap (Zsqrtd (-5)) K ⟨1, 1⟩}
  rw [Submodule.map_span]; simp

/-- The ideal $\mathfrak{p} = (2, 1 + \sqrt{-5})$ is invertible over $\mathbb{Z}[\sqrt{-5}]$. -/
noncomputable instance instInvertibleZsqrtdNegFiveIdeal :
    Module.Invertible (Zsqrtd (-5)) zsqrtdNegFiveIdeal :=
  let := isDomain_zsqrtdNegFive
  Module.Invertible.congr ((Submodule.equivMapOfInjective
    (Algebra.linearMap (Zsqrtd (-5)) (FractionRing (Zsqrtd (-5))))
    (IsFractionRing.injective (Zsqrtd (-5)) (FractionRing (Zsqrtd (-5)))) zsqrtdNegFiveIdeal).trans
    (LinearEquiv.ofEq _ _ map_zsqrtdNegFiveIdeal_eq_unit)).symm

/-- Constant stalk rank $1$ of `zsqrtdNegFiveIdeal` over $\mathrm{Spec}(\mathbb{Z}[\sqrt{-5}])$. -/
theorem rankAtStalk_zsqrtdNegFiveIdeal (p : PrimeSpectrum (Zsqrtd (-5))) :
    Module.rankAtStalk zsqrtdNegFiveIdeal p = 1 := Module.Invertible.rankAtStalk_eq_one p

private theorem pic_mk_zsqrtdNegFiveIdeal_eq_unitsToPic :
    have := isDomain_zsqrtdNegFive
    CommRing.Pic.mk (Zsqrtd (-5)) zsqrtdNegFiveIdeal =
      Submodule.unitsToPic (Zsqrtd (-5)) (FractionRing (Zsqrtd (-5))) zsqrtdNegFiveUnit :=
  let := isDomain_zsqrtdNegFive
  CommRing.Pic.mk_eq_iff.mpr ⟨((Submodule.equivMapOfInjective
    (Algebra.linearMap (Zsqrtd (-5)) (FractionRing (Zsqrtd (-5))))
    (IsFractionRing.injective (Zsqrtd (-5)) (FractionRing (Zsqrtd (-5)))) zsqrtdNegFiveIdeal).trans
    (LinearEquiv.ofEq _ _ map_zsqrtdNegFiveIdeal_eq_unit)).trans
    (Submodule.unitsToPicEquiv zsqrtdNegFiveUnit).symm⟩

private theorem pic_mk_zsqrtdNegFiveIdeal_ne_one :
    CommRing.Pic.mk (Zsqrtd (-5)) zsqrtdNegFiveIdeal ≠ 1 := by
  have := isDomain_zsqrtdNegFive; let K := FractionRing (Zsqrtd (-5))
  let a2 : K := algebraMap (Zsqrtd (-5)) K 2
  let aα : K := algebraMap (Zsqrtd (-5)) K ⟨1, 1⟩
  rw [pic_mk_zsqrtdNegFiveIdeal_eq_unitsToPic]; intro hu
  obtain ⟨x, hx⟩ := (Submodule.ker_unitsToPic (Zsqrtd (-5)) K ▸ hu :
    zsqrtdNegFiveUnit ∈ (Units.map (Submodule.spanSingleton (Zsqrtd (-5))).toMonoidHom).range)
  have hspan : Submodule.span (Zsqrtd (-5)) {(x : K)} = Submodule.span (Zsqrtd (-5)) {a2, aα} :=
    congrArg Units.val hx
  obtain ⟨u1, u2, hγ⟩ := Submodule.mem_span_pair.mp
    (hspan ▸ Submodule.subset_span rfl : (x : K) ∈ Submodule.span (Zsqrtd (-5)) {a2, aα})
  let γ : Zsqrtd (-5) := u1 * 2 + u2 * ⟨1, 1⟩
  have hxγ : (x : K) = algebraMap (Zsqrtd (-5)) K γ := by
    simpa [γ, a2, aα, Algebra.smul_def, mul_comm] using hγ.symm
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp
    (hspan.symm ▸ Submodule.subset_span (by simp) : a2 ∈ Submodule.span (Zsqrtd (-5)) {(x : K)})
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp
    (hspan.symm ▸ Submodule.subset_span (by simp) : aα ∈ Submodule.span (Zsqrtd (-5)) {(x : K)})
  have hr' : r * γ = 2 := IsFractionRing.injective (Zsqrtd (-5)) K
    (by simpa [hxγ, a2, Algebra.smul_def] using hr)
  have hs' : s * γ = ⟨1, 1⟩ := IsFractionRing.injective (Zsqrtd (-5)) K
    (by simpa [hxγ, aα, Algebra.smul_def] using hs)
  have hnr : 0 ≤ r.norm := Zsqrtd.norm_nonneg (by decide) r
  have hnγ : γ.norm = γ.re * γ.re + 5 * (γ.im * γ.im) := by simp only [Zsqrtd.norm_def]; ring
  have h4 : r.norm * (γ.re * γ.re + 5 * (γ.im * γ.im)) = 4 := by
    have h := congrArg Zsqrtd.norm hr'
    rw [Zsqrtd.norm_mul, hnγ, show (2 : Zsqrtd (-5)).norm = 4 by decide] at h; exact h
  have h6 : s.norm * (γ.re * γ.re + 5 * (γ.im * γ.im)) = 6 := by
    have h := congrArg Zsqrtd.norm hs'
    rw [Zsqrtd.norm_mul, hnγ, show (⟨1, 1⟩ : Zsqrtd (-5)).norm = 6 by decide] at h; exact h
  have him0 : γ.im = 0 := by
    by_contra him
    have : 1 ≤ γ.im * γ.im := by rcases lt_or_gt_of_ne him with _ | _ <;> nlinarith
    rcases eq_or_lt_of_le hnr with h0 | _
    · linarith [show r.norm * (γ.re * γ.re + 5 * (γ.im * γ.im)) = 0 by rw [← h0, zero_mul]]
    · nlinarith [mul_self_nonneg γ.re]
  have hsub : (s.norm - r.norm) * (γ.re * γ.re) = 2 := by rw [him0] at h4 h6; linarith
  have hre1 : γ.re = 1 ∨ γ.re = -1 := by
    by_contra hne; push Not at hne
    rcases (by omega : 2 ≤ γ.re ∨ γ.re ≤ -2 ∨ γ.re = 0) with _ | _ | h0'
    · nlinarith [show 4 ≤ γ.re * γ.re by nlinarith, show 0 < s.norm - r.norm by nlinarith]
    · nlinarith [show 4 ≤ γ.re * γ.re by nlinarith, show 0 < s.norm - r.norm by nlinarith]
    · rw [h0'] at hsub; norm_num at hsub
  have hγ_re : γ.re = 2 * u1.re + u2.re - 5 * u2.im := by
    change (u1 * ⟨2, 0⟩ + u2 * ⟨1, 1⟩ : Zsqrtd (-5)).re = _
    simp only [Zsqrtd.re_add, Zsqrtd.re_mul]; ring
  have hγ_im : γ.im = 2 * u1.im + u2.re + u2.im := by
    change (u1 * ⟨2, 0⟩ + u2 * ⟨1, 1⟩ : Zsqrtd (-5)).im = _
    simp only [Zsqrtd.im_add, Zsqrtd.im_mul]; ring
  omega

/-- The rank-$1$ projective $\mathbb{Z}[\sqrt{-5}]$-module $\mathfrak{p} = (2, 1 + \sqrt{-5})$ is
**not** free over $\mathbb{Z}[\sqrt{-5}]$. -/
theorem not_free_zsqrtdNegFiveIdeal : ¬ Module.Free (Zsqrtd (-5)) zsqrtdNegFiveIdeal := by
  rw [← CommRing.Pic.mk_eq_one_iff_free]; exact pic_mk_zsqrtdNegFiveIdeal_ne_one

/-- The determinant Picard class $[\det_1(\mathfrak{p})]$ of $\mathfrak{p} = (2, 1 + \sqrt{-5})$ is
nontrivial in $\mathrm{Pic}(\mathbb{Z}[\sqrt{-5}])$. -/
theorem picardDet_zsqrtdNegFiveIdeal_ne_one
    (h1 : ∀ p : PrimeSpectrum (Zsqrtd (-5)), Module.rankAtStalk zsqrtdNegFiveIdeal p = 1 :=
      rankAtStalk_zsqrtdNegFiveIdeal) :
    CommRing.Pic.picardDet (Zsqrtd (-5)) 1 zsqrtdNegFiveIdeal h1 ≠ 1 := by
  rw [CommRing.Pic.picardDet_one h1]; exact pic_mk_zsqrtdNegFiveIdeal_ne_one

/-- Non-vacuity witness: the two-term Knudsen–Mumford Picard class
$[\det_{1, 1}(\mathfrak{p} \to \mathbb{Z}[\sqrt{-5}])]$ is nontrivial in
$\mathrm{Pic}(\mathbb{Z}[\sqrt{-5}])$. -/
theorem knudsenMumfordPic_zsqrtdNegFiveIdeal_ne_one
    (h1 : ∀ p : PrimeSpectrum (Zsqrtd (-5)), Module.rankAtStalk zsqrtdNegFiveIdeal p = 1 :=
      rankAtStalk_zsqrtdNegFiveIdeal)
    (hr : ∀ p : PrimeSpectrum (Zsqrtd (-5)), Module.rankAtStalk (Zsqrtd (-5)) p = 1 :=
      congrFun Module.rankAtStalk_self) :
    CommRing.Pic.knudsenMumfordPic (Zsqrtd (-5)) 1 1 zsqrtdNegFiveIdeal (Zsqrtd (-5)) h1 hr ≠
      1 := by
  rw [CommRing.Pic.knudsenMumfordPic_eq_mul_inv, CommRing.Pic.picardDet_of_free hr, inv_one,
    mul_one]
  exact picardDet_zsqrtdNegFiveIdeal_ne_one h1

/-- The determinant Picard class $[\det_1(\mathfrak{p})]$ has square $1$ in
$\mathrm{Pic}(\mathbb{Z}[\sqrt{-5}])$ since $\mathfrak{p}^2 = (2)$ is principal. -/
theorem picardDet_zsqrtdNegFiveIdeal_sq
    (h1 : ∀ p : PrimeSpectrum (Zsqrtd (-5)), Module.rankAtStalk zsqrtdNegFiveIdeal p = 1 :=
      rankAtStalk_zsqrtdNegFiveIdeal) :
    (CommRing.Pic.picardDet (Zsqrtd (-5)) 1 zsqrtdNegFiveIdeal h1) ^ 2 = 1 := by
  have := isDomain_zsqrtdNegFive; let K := FractionRing (Zsqrtd (-5))
  rw [CommRing.Pic.picardDet_one h1, pic_mk_zsqrtdNegFiveIdeal_eq_unitsToPic, ← map_pow,
    ← MonoidHom.mem_ker, Submodule.ker_unitsToPic]
  have ha2_ne : algebraMap (Zsqrtd (-5)) K 2 ≠ 0 := fun h ↦
    (by decide : (2 : Zsqrtd (-5)) ≠ 0)
      (IsFractionRing.injective (Zsqrtd (-5)) K (h.trans (map_zero _).symm))
  refine ⟨Units.mk0 (algebraMap (Zsqrtd (-5)) K 2) ha2_ne, Units.ext ?_⟩
  change Submodule.span (Zsqrtd (-5)) {algebraMap (Zsqrtd (-5)) K 2} =
    ((zsqrtdNegFiveUnit ^ 2 : (Submodule (Zsqrtd (-5)) K)ˣ) : Submodule (Zsqrtd (-5)) K)
  have hmap : Submodule.map (Algebra.ofId (Zsqrtd (-5)) K).toLinearMap zsqrtdNegFiveIdeal =
      (zsqrtdNegFiveUnit : Submodule (Zsqrtd (-5)) K) := map_zsqrtdNegFiveIdeal_eq_unit
  rw [Units.val_pow_eq_pow_val, sq, ← hmap, ← Submodule.map_mul, ← sq,
    zsqrtdNegFiveIdeal_sq_eq_span_two]
  change _ = Submodule.map (Algebra.linearMap (Zsqrtd (-5)) K)
    (Submodule.span (Zsqrtd (-5)) {(2 : Zsqrtd (-5))})
  rw [Submodule.map_span]; simp

end Zsqrtd

/-- Non-vacuity witness: `CommRing.Pic (Zsqrtd (-5))` is nontrivial, witnessed by
`picardDet (Zsqrtd (-5)) 1 Zsqrtd.zsqrtdNegFiveIdeal`. -/
theorem CommRing.Pic.nontrivial_of_zsqrtdNegFiveIdeal :
    Nontrivial (CommRing.Pic (Zsqrtd (-5))) :=
  ⟨⟨CommRing.Pic.picardDet (Zsqrtd (-5)) 1 Zsqrtd.zsqrtdNegFiveIdeal
      Zsqrtd.rankAtStalk_zsqrtdNegFiveIdeal, 1,
    Zsqrtd.picardDet_zsqrtdNegFiveIdeal_ne_one Zsqrtd.rankAtStalk_zsqrtdNegFiveIdeal⟩⟩
