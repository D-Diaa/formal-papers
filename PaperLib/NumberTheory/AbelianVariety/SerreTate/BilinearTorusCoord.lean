module

public import PaperLib.NumberTheory.AbelianVariety.SerreTate.DeformationEquiv
public import PaperLib.RingTheory.MvPowerSeries.Derivation
public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import Mathlib.RingTheory.MvPowerSeries.Inverse

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.MvPolynomial.Ideal

/-!
# Katz's Bilinear Serre–Tate Pairing and Formal Torus Pro-Representability

This module develops Katz's bilinear Serre–Tate coordinate pairing
$$q_{G/A} : T_p(G_0^{\mathrm{\acute{e}t}}) \times T_p((G_0^\vee)^{\mathrm{\acute{e}t}})
\longrightarrow \widehat{\mathbb{G}}_m(A) = 1 + \mathfrak{m}_A$$
for deformations of an ordinary Barsotti–Tate group $G_0$ over Artin local augmented algebras
$(A, \mathfrak{m}_A) \in \mathcal{C}_\Lambda$ (in particular, Artin local $W(k)$-algebras),
establishes the functorial isomorphism of $\mathrm{Def}(G_0)$ with a formal torus of rank
$d(G_0^{\mathrm{\acute{e}t}}) \cdot d((G_0^\vee)^{\mathrm{\acute{e}t}})$ pro-represented by
$W(k)[[t_{i, j}]]$, and verifies all Schlessinger axioms $(H_0)$–$(H_4)$ together with the exact
tangent space dimension.

## Main Definitions

* `PaperLib.SerreTate.qPairing`: Katz's multiplicative bilinear pairing
  $q_{G/A}(x, y) \in \widehat{\mathbb{G}}_m(A)$.
* `PaperLib.SerreTate.serreTateTensorEquiv` and `PaperLib.SerreTate.serreTateTensorNatIso`:
  functorial isomorphism
  $\mathrm{Def}(G_0)(A) \simeq \mathrm{Hom}_{\mathbb{Z}_p}(T_p(G_0^{\mathrm{\acute{e}t}})
  \otimes_{\mathbb{Z}_p} T_p((G_0^\vee)^{\mathrm{\acute{e}t}}), \widehat{\mathbb{G}}_m(A))$.
* `PaperLib.SerreTate.formalTorusFunctor`, `PaperLib.SerreTate.serreTateCoordEquiv`, and
  `PaperLib.SerreTate.serreTateFormalTorusNatIso`: coordinate matrix identification
  $\mathrm{Def}(G_0) \cong \widehat{\mathbb{G}}_m^{\,d_1 \times d_2}$.
* `PaperLib.SerreTate.evalOfNilpotent`, `PaperLib.SerreTate.AugmentedPowerSeriesHom`, and
  `PaperLib.SerreTate.formalTorusProRepFunctor`: pro-represented formal torus functor
  $\mathrm{Spf}\, \Lambda[[t_s]]$.
* `PaperLib.SerreTate.univSerreTateCoord`: the universal formal torus coordinate units
  $q^{\mathrm{univ}}_{i, j} = 1 + t_{i, j} \in (\Lambda[[t_{i, j}]])^\times$.

## Main Results

* `PaperLib.SerreTate.serreTateProRepNatIso`: natural isomorphism
  $\mathrm{Spf}\, \Lambda[[t_{i, j}]] \cong \mathrm{Def}(G_0)$ sending $f$ to the deformation
  with $q_{i, j} = 1 + f(t_{i, j})$.
* `PaperLib.SerreTate.ker_formalTorusAugmentation_witt`: over a perfect field $k$ of
  characteristic $p$, the augmentation $W(k)[[t_s]] \to k$ has kernel equal to the maximal ideal
  of the local ring $W(k)[[t_s]]$.
* `PaperLib.SerreTate.hasSchlessingerH1_deformationFunctor`,
  `PaperLib.SerreTate.hasSchlessingerH2_deformationFunctor`,
  `PaperLib.SerreTate.hasSchlessingerH3_deformationFunctor`,
  `PaperLib.SerreTate.hasSchlessingerH4_deformationFunctor`: full Schlessinger
  pro-representability axioms for $\mathrm{Def}(G_0)$.
* `PaperLib.SerreTate.finrank_tangentSpace_deformationFunctor`: exact tangent space dimension
  $\dim_k T(\mathrm{Def}(G_0)) = d(G_0^{\mathrm{\acute{e}t}}) \cdot
  d((G_0^\vee)^{\mathrm{\acute{e}t}})$.

## References

* N. M. Katz, *Serre–Tate local moduli*, Lecture Notes in Math. 868, Springer, 1981, §2.
* W. Messing, *The Crystals Associated to Barsotti–Tate Groups*, Lecture Notes in Math. 264,
  Springer, 1972, Ch. V.
-/

public section

open CategoryTheory IsLocalRing TauCeti.Deformation
open scoped TensorProduct

universe u v w

namespace PaperLib.SerreTate

/-! ### Katz's Bilinear Serre–Tate Pairing `qPairing` -/

section BilinearPairing

variable {p : ℕ} [Fact p.Prime]
variable {Λ : Type*} [CommRing Λ] {k : Type v} [Field k] [Algebra Λ k] [CharP k p]

/-- Katz's bilinear Serre–Tate pairing
$q_{G/A} : T_p(G_0^{\mathrm{\acute{e}t}}) \times T_p((G_0^\vee)^{\mathrm{\acute{e}t}})
\to \widehat{\mathbb{G}}_m(A)$ associated to a deformation class $G \in \mathrm{Def}(G_0)(A)$. -/
noncomputable def qPairing {G₀ : OrdinaryBTGroup.{u} p} {A : ArtinLocalAlg Λ k}
    (G : DeformationClass G₀ A) (x : G₀.EtaleTate) (y : G₀.DualEtaleTate) : FormalGm A :=
  (DeformationClass.toExtensionHom G x y).toFormalGm

@[simp, grind =]
theorem qPairing_ofExtensionHom {G₀ : OrdinaryBTGroup.{u} p} {A : ArtinLocalAlg Λ k}
    (φ : G₀.EtaleTate →ₗ[ℤ_[p]] MultGroup G₀ A) (x : G₀.EtaleTate) (y : G₀.DualEtaleTate) :
    qPairing (DeformationClass.ofExtensionHom φ) x y = (φ x y).toFormalGm := by
  simp [qPairing]

@[simp, grind =]
theorem qPairing_mk {G₀ : OrdinaryBTGroup.{u} p} {A : ArtinLocalAlg Λ k}
    (E : ConnectedEtaleExtension G₀ A) (x : G₀.EtaleTate) (y : G₀.DualEtaleTate) :
    qPairing (DeformationClass.mk E) x y = (E.extensionHom x y).toFormalGm := by
  simp [qPairing]

@[simp, grind =]
theorem qPairing_zero_left {G₀ : OrdinaryBTGroup.{u} p} {A : ArtinLocalAlg Λ k}
    (G : DeformationClass G₀ A) (y : G₀.DualEtaleTate) :
    qPairing G 0 y = 1 := by
  simp [qPairing]

@[simp, grind =]
theorem qPairing_zero_right {G₀ : OrdinaryBTGroup.{u} p} {A : ArtinLocalAlg Λ k}
    (G : DeformationClass G₀ A) (x : G₀.EtaleTate) :
    qPairing G x 0 = 1 := by
  simp [qPairing]

@[simp, grind =]
theorem qPairing_add_left {G₀ : OrdinaryBTGroup.{u} p} {A : ArtinLocalAlg Λ k}
    (G : DeformationClass G₀ A) (x₁ x₂ : G₀.EtaleTate) (y : G₀.DualEtaleTate) :
    qPairing G (x₁ + x₂) y = qPairing G x₁ y * qPairing G x₂ y := by
  simp [qPairing]

@[simp, grind =]
theorem qPairing_add_right {G₀ : OrdinaryBTGroup.{u} p} {A : ArtinLocalAlg Λ k}
    (G : DeformationClass G₀ A) (x : G₀.EtaleTate) (y₁ y₂ : G₀.DualEtaleTate) :
    qPairing G x (y₁ + y₂) = qPairing G x y₁ * qPairing G x y₂ := by
  simp [qPairing]

@[simp, grind =]
theorem qPairing_neg_left {G₀ : OrdinaryBTGroup.{u} p} {A : ArtinLocalAlg Λ k}
    (G : DeformationClass G₀ A) (x : G₀.EtaleTate) (y : G₀.DualEtaleTate) :
    qPairing G (-x) y = (qPairing G x y)⁻¹ := by
  simp [qPairing]

@[simp, grind =]
theorem qPairing_neg_right {G₀ : OrdinaryBTGroup.{u} p} {A : ArtinLocalAlg Λ k}
    (G : DeformationClass G₀ A) (x : G₀.EtaleTate) (y : G₀.DualEtaleTate) :
    qPairing G x (-y) = (qPairing G x y)⁻¹ := by
  simp [qPairing]

@[simp, grind =]
theorem qPairing_nsmul_left {G₀ : OrdinaryBTGroup.{u} p} {A : ArtinLocalAlg Λ k}
    (G : DeformationClass G₀ A) (n : ℕ) (x : G₀.EtaleTate) (y : G₀.DualEtaleTate) :
    qPairing G (n • x) y = (qPairing G x y) ^ n := by
  simp [qPairing]

@[simp, grind =]
theorem qPairing_nsmul_right {G₀ : OrdinaryBTGroup.{u} p} {A : ArtinLocalAlg Λ k}
    (G : DeformationClass G₀ A) (n : ℕ) (x : G₀.EtaleTate) (y : G₀.DualEtaleTate) :
    qPairing G x (n • y) = (qPairing G x y) ^ n := by
  simp [qPairing]

@[simp, grind =]
theorem qPairing_zsmul_left {G₀ : OrdinaryBTGroup.{u} p} {A : ArtinLocalAlg Λ k}
    (G : DeformationClass G₀ A) (n : ℤ) (x : G₀.EtaleTate) (y : G₀.DualEtaleTate) :
    qPairing G (n • x) y = (qPairing G x y) ^ n := by
  simp [qPairing]

@[simp, grind =]
theorem qPairing_zsmul_right {G₀ : OrdinaryBTGroup.{u} p} {A : ArtinLocalAlg Λ k}
    (G : DeformationClass G₀ A) (n : ℤ) (x : G₀.EtaleTate) (y : G₀.DualEtaleTate) :
    qPairing G x (n • y) = (qPairing G x y) ^ n := by
  simp [qPairing]

/-- Bilinearity of `qPairing` under $\mathbb{Z}_p$-scalar multiplication on the left. -/
theorem qPairing_smul_left {G₀ : OrdinaryBTGroup.{u} p} {A : ArtinLocalAlg Λ k}
    (G : DeformationClass G₀ A) (a : ℤ_[p]) (x : G₀.EtaleTate) (y : G₀.DualEtaleTate) :
    qPairing G (a • x) y = (a • FormalGmAdd.ofFormalGm (qPairing G x y)).toFormalGm := by
  simp only [qPairing, map_smul, LinearMap.smul_apply, FormalGmAdd.ofFormalGm_toFormalGm]

/-- Bilinearity of `qPairing` under $\mathbb{Z}_p$-scalar multiplication on the right. -/
theorem qPairing_smul_right {G₀ : OrdinaryBTGroup.{u} p} {A : ArtinLocalAlg Λ k}
    (G : DeformationClass G₀ A) (a : ℤ_[p]) (x : G₀.EtaleTate) (y : G₀.DualEtaleTate) :
    qPairing G x (a • y) = (a • FormalGmAdd.ofFormalGm (qPairing G x y)).toFormalGm := by
  simp only [qPairing, map_smul, FormalGmAdd.ofFormalGm_toFormalGm]

/-- Functoriality of `qPairing` under morphisms in `ArtinLocalAlg Λ k`. -/
@[simp, grind =]
theorem qPairing_map {G₀ : OrdinaryBTGroup.{u} p} {A B : ArtinLocalAlg Λ k}
    (f : A ⟶ B) (G : DeformationClass G₀ A) (x : G₀.EtaleTate) (y : G₀.DualEtaleTate) :
    qPairing (DeformationClass.map f G) x y = FormalGm.map f (qPairing G x y) := by
  simp [qPairing]

@[simp, grind =]
theorem qPairing_zero_deformation {G₀ : OrdinaryBTGroup.{u} p} {A : ArtinLocalAlg Λ k}
    (x : G₀.EtaleTate) (y : G₀.DualEtaleTate) :
    qPairing (0 : DeformationClass G₀ A) x y = 1 := by
  simp [qPairing]

@[simp, grind =]
theorem qPairing_add_deformation {G₀ : OrdinaryBTGroup.{u} p} {A : ArtinLocalAlg Λ k}
    (G₁ G₂ : DeformationClass G₀ A) (x : G₀.EtaleTate) (y : G₀.DualEtaleTate) :
    qPairing (G₁ + G₂) x y = qPairing G₁ x y * qPairing G₂ x y := by
  simp [qPairing]

/-- Two deformations of `G₀` over `A` are equal if and only if their Serre–Tate pairings coincide
on all pairs `(x, y)`. -/
theorem deformationClass_ext_qPairing {G₀ : OrdinaryBTGroup.{u} p} {A : ArtinLocalAlg Λ k}
    {G₁ G₂ : DeformationClass G₀ A}
    (h : ∀ x y, qPairing G₁ x y = qPairing G₂ x y) : G₁ = G₂ := by
  refine DeformationClass.ext (LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_)
  exact FormalGmAdd.ext (h x y)

/-- Canonical $\mathbb{Z}_p$-linear isomorphism
$\mathrm{Def}(G_0)(A) \simeq \mathrm{Hom}_{\mathbb{Z}_p}(T_p(G_0^{\mathrm{\acute{e}t}})
\otimes_{\mathbb{Z}_p} T_p((G_0^\vee)^{\mathrm{\acute{e}t}}), \widehat{\mathbb{G}}_m(A))$. -/
noncomputable def serreTateTensorEquiv (G₀ : OrdinaryBTGroup.{u} p) (A : ArtinLocalAlg Λ k) :
    DeformationClass G₀ A ≃ₗ[ℤ_[p]]
      ((G₀.EtaleTate ⊗[ℤ_[p]] G₀.DualEtaleTate) →ₗ[ℤ_[p]] FormalGmAdd A) :=
  (serreTateExtensionEquiv G₀ A).trans
    (TensorProduct.lift.equiv (RingHom.id ℤ_[p]) G₀.EtaleTate G₀.DualEtaleTate (FormalGmAdd A))

@[simp, grind =]
theorem serreTateTensorEquiv_apply_tmul {G₀ : OrdinaryBTGroup.{u} p} {A : ArtinLocalAlg Λ k}
    (G : DeformationClass G₀ A) (x : G₀.EtaleTate) (y : G₀.DualEtaleTate) :
    (serreTateTensorEquiv G₀ A G (x ⊗ₜ[ℤ_[p]] y)).toFormalGm = qPairing G x y := by
  simp [serreTateTensorEquiv, qPairing]

variable (Λ k) in
/-- The functor $A \mapsto \mathrm{Hom}_{\mathbb{Z}_p}(T_p(G_0^{\mathrm{\acute{e}t}})
\otimes_{\mathbb{Z}_p} T_p((G_0^\vee)^{\mathrm{\acute{e}t}}), \widehat{\mathbb{G}}_m(A))$. -/
@[expose]
noncomputable def tensorHomFunctor (G₀ : OrdinaryBTGroup.{u} p) :
    ArtinLocalAlg Λ k ⥤ Type (max u v) where
  obj A := (G₀.EtaleTate ⊗[ℤ_[p]] G₀.DualEtaleTate) →ₗ[ℤ_[p]] FormalGmAdd A
  map f := TypeCat.ofHom (fun ψ ↦ (FormalGmAdd.map p f).comp ψ)
  map_id _ := ConcreteCategory.hom_ext _ _ fun ψ ↦ by
    refine LinearMap.ext fun z ↦ ?_
    simp
  map_comp f g := ConcreteCategory.hom_ext _ _ fun ψ ↦ by
    refine LinearMap.ext fun z ↦ ?_
    simp

variable (Λ k) in
/-- **Functorial Tensor-Product Serre–Tate Isomorphism**: natural isomorphism
$\mathrm{Def}(G_0) \cong \mathrm{Hom}_{\mathbb{Z}_p}(T_p(G_0^{\mathrm{\acute{e}t}})
\otimes_{\mathbb{Z}_p} T_p((G_0^\vee)^{\mathrm{\acute{e}t}}), \widehat{\mathbb{G}}_m(-))$. -/
noncomputable def serreTateTensorNatIso (G₀ : OrdinaryBTGroup.{u} p) :
    deformationFunctor Λ k G₀ ≅ tensorHomFunctor Λ k G₀ :=
  NatIso.ofComponents
    (fun A ↦ Equiv.toIso (serreTateTensorEquiv G₀ A).toEquiv)
    (fun {A B} f ↦ ConcreteCategory.hom_ext _ _ fun G ↦ by
      let G' : DeformationClass G₀ A := G
      refine TensorProduct.ext' fun x y ↦ FormalGmAdd.ext ?_
      change (serreTateTensorEquiv G₀ B (DeformationClass.map f G') (x ⊗ₜ y)).toFormalGm =
        (FormalGmAdd.map p f (serreTateTensorEquiv G₀ A G' (x ⊗ₜ y))).toFormalGm
      rw [serreTateTensorEquiv_apply_tmul, FormalGmAdd.map_toFormalGm,
        serreTateTensorEquiv_apply_tmul]
      exact qPairing_map f G' x y)

end BilinearPairing

/-! ### Coordinate Matrices and Formal Torus Functor -/

section FormalTorus

variable {Λ : Type*} [CommRing Λ] {k : Type v} [Field k] [Algebra Λ k]

variable (Λ k) in
/-- The formal torus functor $\widehat{\mathbb{G}}_m^{\,\sigma} : \mathcal{C}_\Lambda \to
\mathbf{Type}$ sending $A \mapsto (\sigma \to \widehat{\mathbb{G}}_m(A))$. -/
@[expose]
def formalTorusFunctor (σ : Type w) : ArtinLocalAlg Λ k ⥤ Type (max v w) where
  obj A := σ → FormalGm A
  map f := TypeCat.ofHom (fun q s ↦ FormalGm.map f (q s))
  map_id _ := ConcreteCategory.hom_ext _ _ fun q ↦ by funext s; simp
  map_comp f g := ConcreteCategory.hom_ext _ _ fun q ↦ by funext s; simp

/-- The formal torus functor preserves all fiber products along surjections in `ArtinLocalAlg Λ k`.
-/
theorem bijective_schlessingerPullbackMap_formalTorus (σ : Type w)
    {A' A'' A : ArtinLocalAlg Λ k} (f : A' ⟶ A) (g : A'' ⟶ A)
    (hg : Function.Surjective g.hom.left.hom) :
    Function.Bijective (schlessingerPullbackMap (formalTorusFunctor Λ k σ) f g hg) := by
  constructor
  · intro q₁ q₂ hq
    funext s
    apply FormalGm.ext
    have h1 := congrArg (fun p ↦ (p.1.1 s).1.1) hq
    have h2 := congrArg (fun p ↦ (p.1.2 s).1.1) hq
    have hf1 : ∀ q : (formalTorusFunctor Λ k σ).obj (ArtinLocalAlg.pullback f g hg),
        ((schlessingerPullbackMap (formalTorusFunctor Λ k σ) f g hg q).1.1 s).1.1 =
          (q s).1.1.1.1 := fun q ↦ by
      change (FormalGm.map (ArtinLocalAlg.pullbackFst f g hg) (q s)).1.1 = _
      rw [FormalGm.map_val, ArtinLocalAlg.pullbackFst_hom_left_hom_apply]
    have hf2 : ∀ q : (formalTorusFunctor Λ k σ).obj (ArtinLocalAlg.pullback f g hg),
        ((schlessingerPullbackMap (formalTorusFunctor Λ k σ) f g hg q).1.2 s).1.1 =
          (q s).1.1.1.2 := fun q ↦ by
      change (FormalGm.map (ArtinLocalAlg.pullbackSnd f g hg) (q s)).1.1 = _
      rw [FormalGm.map_val, ArtinLocalAlg.pullbackSnd_hom_left_hom_apply]
    exact Subtype.ext (Prod.ext ((hf1 q₁).symm.trans (h1.trans (hf1 q₂)))
      ((hf2 q₁).symm.trans (h2.trans (hf2 q₂))))
  · rintro ⟨⟨q', q''⟩, hcomm⟩
    have hcoord : ∀ s, f.hom.left.hom (q' s).1.1 = g.hom.left.hom (q'' s).1.1 := fun s ↦ by
      have hs := congrFun hcomm s
      exact (FormalGm.map_val f (q' s)).symm.trans
        ((congrArg (fun u : FormalGm A ↦ u.1.1) hs).trans (FormalGm.map_val g (q'' s)))
    let elem : σ → (ArtinLocalAlg.pullback f g hg).obj.left := fun s ↦
      ⟨((q' s).1.1 - 1, (q'' s).1.1 - 1), by
        change f.hom.left.hom ((q' s).1.1 - 1) = g.hom.left.hom ((q'' s).1.1 - 1)
        rw [map_sub, map_sub, map_one, map_one, hcoord s]⟩
    have hmem : ∀ s, elem s ∈ IsLocalRing.maximalIdeal (ArtinLocalAlg.pullback f g hg).obj.left :=
      fun s ↦ by
        rw [← (ArtinLocalAlg.pullback f g hg).augmentation_eq_zero_iff,
          ArtinLocalAlg.augmentation_pullback]
        change ArtinLocalAlg.pullbackAugmentation f g (elem s) = 0
        rw [ArtinLocalAlg.pullbackAugmentation_apply]
        change A'.augmentation ((q' s).1.1 - 1) = 0
        rw [map_sub, map_one, FormalGm.augmentation_val (q' s), sub_self]
    let q : (formalTorusFunctor Λ k σ).obj (ArtinLocalAlg.pullback f g hg) := fun s ↦
      oneAddEquivFormalGm (ArtinLocalAlg.pullback f g hg) ⟨elem s, hmem s⟩
    refine ⟨q, Subtype.ext (Prod.ext ?_ ?_)⟩
    · funext s
      apply FormalGm.ext
      change (FormalGm.map (ArtinLocalAlg.pullbackFst f g hg) (q s)).1.1 = (q' s).1.1
      rw [FormalGm.map_val, ArtinLocalAlg.pullbackFst_hom_left_hom_apply,
        oneAddEquivFormalGm_apply_val]
      change 1 + ((q' s).1.1 - 1) = (q' s).1.1
      ring
    · funext s
      apply FormalGm.ext
      change (FormalGm.map (ArtinLocalAlg.pullbackSnd f g hg) (q s)).1.1 = (q'' s).1.1
      rw [FormalGm.map_val, ArtinLocalAlg.pullbackSnd_hom_left_hom_apply,
        oneAddEquivFormalGm_apply_val]
      change 1 + ((q'' s).1.1 - 1) = (q'' s).1.1
      ring

section BasisCoords

variable {p : ℕ} [Fact p.Prime] [CharP k p]

/-- Coordinate matrix bijection identifying $\mathrm{Def}(G_0)(A)$ with $\iota_1 \times \iota_2 \to
\widehat{\mathbb{G}}_m(A)$ relative to $\mathbb{Z}_p$-bases of $T_p(G_0^{\mathrm{\acute{e}t}})$
and $T_p((G_0^\vee)^{\mathrm{\acute{e}t}})$. -/
noncomputable def serreTateCoordEquiv {G₀ : OrdinaryBTGroup.{u} p}
    {ι₁ ι₂ : Type w} [Fintype ι₁] [Fintype ι₂]
    (b₁ : Module.Basis ι₁ ℤ_[p] G₀.EtaleTate)
    (b₂ : Module.Basis ι₂ ℤ_[p] G₀.DualEtaleTate)
    (A : ArtinLocalAlg Λ k) :
    DeformationClass G₀ A ≃ (ι₁ × ι₂ → FormalGm A) where
  toFun G ij := qPairing G (b₁ ij.1) (b₂ ij.2)
  invFun q :=
    DeformationClass.ofExtensionHom <|
      b₁.constr ℤ_[p] fun i ↦ b₂.constr ℤ_[p] fun j ↦ FormalGmAdd.ofFormalGm (q (i, j))
  left_inv G := by
    apply deformationClass_ext_qPairing
    intro x y
    have hlin : ∀ (G' : DeformationClass G₀ A),
        DeformationClass.toExtensionHom G' x y =
          ∑ i, b₁.repr x i • ∑ j, b₂.repr y j •
            DeformationClass.toExtensionHom G' (b₁ i) (b₂ j) := fun G' ↦ by
      conv_lhs => rw [← b₁.sum_repr x]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
      refine Finset.sum_congr rfl fun i _ ↦ congrArg (b₁.repr x i • ·) ?_
      conv_lhs => rw [← b₂.sum_repr y]
      simp only [map_sum, map_smul]
    apply congrArg FormalGmAdd.toFormalGm
    change DeformationClass.toExtensionHom _ x y = DeformationClass.toExtensionHom G x y
    rw [hlin, hlin]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg (b₁.repr x i • ·) ?_
    refine Finset.sum_congr rfl fun j _ ↦ congrArg (b₂.repr y j • ·) ?_
    rw [DeformationClass.toExtensionHom_ofExtensionHom, Module.Basis.constr_basis,
      Module.Basis.constr_basis]
    exact FormalGmAdd.ofFormalGm_toFormalGm _
  right_inv q := by
    funext ⟨i, j⟩
    change qPairing (DeformationClass.ofExtensionHom _) (b₁ i) (b₂ j) = q (i, j)
    rw [qPairing_ofExtensionHom, Module.Basis.constr_basis, Module.Basis.constr_basis,
      FormalGmAdd.toFormalGm_ofFormalGm]

@[simp, grind =]
theorem serreTateCoordEquiv_apply {G₀ : OrdinaryBTGroup.{u} p}
    {ι₁ ι₂ : Type w} [Fintype ι₁] [Fintype ι₂]
    (b₁ : Module.Basis ι₁ ℤ_[p] G₀.EtaleTate)
    (b₂ : Module.Basis ι₂ ℤ_[p] G₀.DualEtaleTate)
    (A : ArtinLocalAlg Λ k) (G : DeformationClass G₀ A) (i : ι₁) (j : ι₂) :
    serreTateCoordEquiv b₁ b₂ A G (i, j) = qPairing G (b₁ i) (b₂ j) := by
  rfl

/-- Shifted coordinate bijection $t_{i, j} = q_{i, j} - 1 \in \mathfrak{m}_A$ between
$\mathrm{Def}(G_0)(A)$ and $\iota_1 \times \iota_2 \to \mathfrak{m}_A$. -/
noncomputable def serreTateShiftCoordEquiv {G₀ : OrdinaryBTGroup.{u} p}
    {ι₁ ι₂ : Type w} [Fintype ι₁] [Fintype ι₂]
    (b₁ : Module.Basis ι₁ ℤ_[p] G₀.EtaleTate)
    (b₂ : Module.Basis ι₂ ℤ_[p] G₀.DualEtaleTate)
    (A : ArtinLocalAlg Λ k) :
    DeformationClass G₀ A ≃ (ι₁ × ι₂ → IsLocalRing.maximalIdeal A.obj.left) :=
  (serreTateCoordEquiv b₁ b₂ A).trans (Equiv.piCongrRight fun _ ↦ (oneAddEquivFormalGm A).symm)

@[simp, grind =]
theorem serreTateShiftCoordEquiv_apply_val {G₀ : OrdinaryBTGroup.{u} p}
    {ι₁ ι₂ : Type w} [Fintype ι₁] [Fintype ι₂]
    (b₁ : Module.Basis ι₁ ℤ_[p] G₀.EtaleTate)
    (b₂ : Module.Basis ι₂ ℤ_[p] G₀.DualEtaleTate)
    (A : ArtinLocalAlg Λ k) (G : DeformationClass G₀ A) (i : ι₁) (j : ι₂) :
    (serreTateShiftCoordEquiv b₁ b₂ A G (i, j) : A.obj.left) =
      ((qPairing G (b₁ i) (b₂ j) : (A.obj.left)ˣ) : A.obj.left) - 1 := by
  simp [serreTateShiftCoordEquiv]

variable (Λ k) in
/-- **Functorial Formal Torus Identification**: relative to $\mathbb{Z}_p$-bases of
$T_p(G_0^{\mathrm{\acute{e}t}})$ and $T_p((G_0^\vee)^{\mathrm{\acute{e}t}})$, the deformation
functor $\mathrm{Def}(G_0)$ is naturally isomorphic to the formal torus
$\widehat{\mathbb{G}}_m^{\,\iota_1 \times \iota_2}$. -/
noncomputable def serreTateFormalTorusNatIso {G₀ : OrdinaryBTGroup.{u} p}
    {ι₁ ι₂ : Type u} [Fintype ι₁] [Fintype ι₂]
    (b₁ : Module.Basis ι₁ ℤ_[p] G₀.EtaleTate)
    (b₂ : Module.Basis ι₂ ℤ_[p] G₀.DualEtaleTate) :
    deformationFunctor Λ k G₀ ≅ formalTorusFunctor Λ k (ι₁ × ι₂) :=
  NatIso.ofComponents
    (fun A ↦ Equiv.toIso (serreTateCoordEquiv b₁ b₂ A))
    (fun {_ _} f ↦ ConcreteCategory.hom_ext _ _ fun G ↦ by
      funext ⟨i, j⟩
      exact qPairing_map f G (b₁ i) (b₂ j))

end BasisCoords

end FormalTorus

/-! ### Pro-Representability by Formal Power Series Rings $\Lambda[[t_{i, j}]]$ -/

section ProRepresentability

variable {Λ : Type u} [CommRing Λ] {k : Type v} [Field k] [Algebra Λ k]

/-- Monotonicity of ideal powers: if `I ≤ J`, then `I ^ N ≤ J ^ N`. -/
private theorem ideal_pow_mono {R : Type*} [CommRing R] {I J : Ideal R} (h : I ≤ J) :
    ∀ N : ℕ, I ^ N ≤ J ^ N
  | 0 => le_rfl
  | N + 1 => by
    rw [pow_succ, pow_succ]
    exact Ideal.mul_mono (ideal_pow_mono h N) h

variable (Λ k) in
/-- The canonical augmentation $\Lambda[[t_s]] \to k$ sending every variable $t_s$ to $0$ and
scalars via $\Lambda \to k$. -/
noncomputable def formalTorusAugmentation (σ : Type w) : MvPowerSeries σ Λ →ₐ[Λ] k where
  toRingHom := (algebraMap Λ k).comp MvPowerSeries.constantCoeff
  commutes' r := by
    change algebraMap Λ k (MvPowerSeries.constantCoeff (MvPowerSeries.C r)) = algebraMap Λ k r
    rw [MvPowerSeries.constantCoeff_C]

@[simp, grind =]
theorem formalTorusAugmentation_apply (σ : Type w) (f : MvPowerSeries σ Λ) :
    formalTorusAugmentation Λ k σ f = algebraMap Λ k (MvPowerSeries.constantCoeff f) := by
  rfl

@[grind =]
theorem formalTorusAugmentation_X (σ : Type w) (s : σ) :
    formalTorusAugmentation Λ k σ (MvPowerSeries.X s) = 0 := by
  simp [formalTorusAugmentation]

/-- Evaluation of formal power series `MvPowerSeries σ Λ` at a tuple `a : σ → 𝔪_A` into a local
`Λ`-algebra `A` with `𝔪_A ^ N = ⊥`. -/
noncomputable def evalOfNilpotent {σ : Type w} [Finite σ] {A : Type*} [CommRing A] [Algebra Λ A]
    [IsLocalRing A] {N : ℕ} (hN : IsLocalRing.maximalIdeal A ^ N = ⊥)
    (a : σ → A) (ha : ∀ s, a s ∈ IsLocalRing.maximalIdeal A) :
    MvPowerSeries σ Λ →ₐ[Λ] A :=
  let evalPoly : MvPolynomial σ Λ →ₐ[Λ] A := MvPolynomial.aeval a
  have hker : MvPolynomial.idealOfVars σ Λ ^ N ≤ RingHom.ker evalPoly.toRingHom := by
    have hmap : Ideal.map evalPoly.toRingHom (MvPolynomial.idealOfVars σ Λ) ≤
        IsLocalRing.maximalIdeal A := by
      rw [MvPolynomial.idealOfVars, Ideal.map_span, Ideal.span_le]
      rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
      simpa [evalPoly] using ha s
    have hpow : Ideal.map evalPoly.toRingHom (MvPolynomial.idealOfVars σ Λ ^ N) ≤ ⊥ := by
      rw [Ideal.map_pow, ← hN]
      exact ideal_pow_mono hmap N
    intro f hf
    exact Ideal.mem_bot.mp (hpow (Ideal.mem_map_of_mem _ hf))
  (Ideal.Quotient.liftₐ (MvPolynomial.idealOfVars σ Λ ^ N) evalPoly hker).comp
    ((MvPowerSeries.truncTotalAlgHom σ Λ N).restrictScalars Λ)

/-- `evalOfNilpotent` sends the indeterminate `X s` to `a s`. -/
@[simp, grind =]
theorem evalOfNilpotent_X {σ : Type w} [Finite σ] {A : Type*} [CommRing A] [Algebra Λ A]
    [IsLocalRing A] {N : ℕ} (hN : IsLocalRing.maximalIdeal A ^ N = ⊥)
    (a : σ → A) (ha : ∀ s, a s ∈ IsLocalRing.maximalIdeal A) (s : σ) :
    evalOfNilpotent hN a ha (MvPowerSeries.X s : MvPowerSeries σ Λ) = a s := by
  have htrunc : MvPowerSeries.truncTotalAlgHom σ Λ N (MvPowerSeries.X s : MvPowerSeries σ Λ) =
      Ideal.Quotient.mk (MvPolynomial.idealOfVars σ Λ ^ N) (MvPolynomial.X s) := by
    rw [← MvPolynomial.coe_X]
    exact (MvPowerSeries.truncTotalAlgHom σ Λ N).commutes (MvPolynomial.X s)
  unfold evalOfNilpotent
  rw [AlgHom.comp_apply, AlgHom.coe_restrictScalars', htrunc]
  exact MvPolynomial.aeval_X a s

/-- Uniqueness of continuous evaluation: any `Λ`-algebra homomorphism `φ : Λ[[t_s]] →ₐ[Λ] A`
sending `X s ↦ a s ∈ 𝔪_A` coincides with `evalOfNilpotent`. -/
theorem evalOfNilpotent_unique {σ : Type w} [Finite σ] {A : Type*} [CommRing A] [Algebra Λ A]
    [IsLocalRing A] {N : ℕ} (hN : IsLocalRing.maximalIdeal A ^ N = ⊥)
    (a : σ → A) (ha : ∀ s, a s ∈ IsLocalRing.maximalIdeal A)
    (φ : MvPowerSeries σ Λ →ₐ[Λ] A) (hφ : ∀ s, φ (MvPowerSeries.X s) = a s) :
    φ = evalOfNilpotent hN a ha := by
  have : Fintype σ := Fintype.ofFinite σ
  ext f
  have hsub : f - (f.truncTotal N : MvPowerSeries σ Λ) ∈ MvPowerSeries.varsIdeal σ Λ ^ N :=
    MvPowerSeries.sub_truncTotal_mem_varsIdeal_pow f N
  have hmap : Ideal.map φ.toRingHom (MvPowerSeries.varsIdeal σ Λ) ≤
      IsLocalRing.maximalIdeal A := by
    rw [MvPowerSeries.varsIdeal_def, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
    simpa [hφ s] using ha s
  have hpow : Ideal.map φ.toRingHom (MvPowerSeries.varsIdeal σ Λ ^ N) ≤ ⊥ := by
    rw [Ideal.map_pow, ← hN]
    exact ideal_pow_mono hmap N
  have hφ_sub : φ (f - (f.truncTotal N : MvPowerSeries σ Λ)) = 0 :=
    Ideal.mem_bot.mp (hpow (Ideal.mem_map_of_mem _ hsub))
  have hφ_eq : φ f = φ (f.truncTotal N : MvPowerSeries σ Λ) := sub_eq_zero.mp (by
    simpa [map_sub] using hφ_sub)
  have hpoly : ∀ P : MvPolynomial σ Λ,
      φ (P : MvPowerSeries σ Λ) = MvPolynomial.aeval a P := by
    intro P
    have hcomp : φ.comp (MvPolynomial.coeToMvPowerSeries.algHom (R := Λ) (σ := σ) Λ) =
        MvPolynomial.aeval a := by
      apply MvPolynomial.algHom_ext
      intro s
      simpa using hφ s
    exact AlgHom.congr_fun hcomp P
  have heval_trunc : evalOfNilpotent hN a ha f = MvPolynomial.aeval a (f.truncTotal N) := by
    rfl
  rw [hφ_eq, hpoly, heval_trunc]

variable (Λ k) in
/-- An augmented $\Lambda$-algebra homomorphism $\Lambda[[t_s]] \to A$ compatible with the
augmentations to $k$. -/
@[ext]
structure AugmentedPowerSeriesHom (σ : Type w) (A : ArtinLocalAlg Λ k) : Type (max u v w) where
  /-- The underlying $\Lambda$-algebra homomorphism. -/
  toAlgHom : MvPowerSeries σ Λ →ₐ[Λ] A.obj.left
  /-- Compatibility with the augmentations to $k$. -/
  augmentation_comp : A.augmentation.comp toAlgHom = formalTorusAugmentation Λ k σ

namespace AugmentedPowerSeriesHom

/-- Pushforward of an augmented power series homomorphism along `φ : A ⟶ B`. -/
noncomputable def map {σ : Type w} {A B : ArtinLocalAlg Λ k} (φ : A ⟶ B)
    (f : AugmentedPowerSeriesHom Λ k σ A) : AugmentedPowerSeriesHom Λ k σ B where
  toAlgHom := φ.hom.left.hom.comp f.toAlgHom
  augmentation_comp := by
    rw [← AlgHom.comp_assoc, ArtinLocalAlg.augmentation_comp, f.augmentation_comp]

@[simp, grind =]
theorem map_toAlgHom {σ : Type w} {A B : ArtinLocalAlg Λ k} (φ : A ⟶ B)
    (f : AugmentedPowerSeriesHom Λ k σ A) :
    (map φ f).toAlgHom = φ.hom.left.hom.comp f.toAlgHom := by
  rfl

end AugmentedPowerSeriesHom

variable (Λ k) in
/-- The formal torus pro-represented functor $\mathrm{Spf}\, \Lambda[[t_s]] : \mathcal{C}_\Lambda
\to \mathbf{Type}$. -/
@[expose]
noncomputable def formalTorusProRepFunctor (σ : Type w) :
    ArtinLocalAlg Λ k ⥤ Type (max u v w) where
  obj A := AugmentedPowerSeriesHom Λ k σ A
  map φ := TypeCat.ofHom (AugmentedPowerSeriesHom.map φ)
  map_id _ := ConcreteCategory.hom_ext _ _ fun f ↦
    AugmentedPowerSeriesHom.ext (by simp [AugmentedPowerSeriesHom.map_toAlgHom])
  map_comp φ ψ := ConcreteCategory.hom_ext _ _ fun f ↦
    AugmentedPowerSeriesHom.ext (by simp [AugmentedPowerSeriesHom.map_toAlgHom, AlgHom.comp_assoc])

variable (Λ) in
/-- The universal Serre–Tate coordinate unit $q^{\mathrm{univ}}_s = 1 + t_s \in
(\Lambda[[t_s]])^\times$. -/
noncomputable def univSerreTateCoord (σ : Type w) (s : σ) :
    (MvPowerSeries σ Λ)ˣ :=
  (MvPowerSeries.isUnit_iff_constantCoeff.mpr (by simp : IsUnit (MvPowerSeries.constantCoeff
    (1 + MvPowerSeries.X s : MvPowerSeries σ Λ)))).unit

variable (Λ) in
@[simp, grind =]
theorem univSerreTateCoord_val (σ : Type w) (s : σ) :
    (univSerreTateCoord Λ σ s : MvPowerSeries σ Λ) = 1 + MvPowerSeries.X s :=
  IsUnit.unit_spec _

/-- Canonical bijection between augmented homomorphisms $\Lambda[[t_s]] \to A$ and formal torus
points $\sigma \to \widehat{\mathbb{G}}_m(A)$, sending $f \mapsto (s \mapsto 1 + f(t_s))$. -/
noncomputable def formalTorusProRepEquiv (σ : Type w) [Finite σ] (A : ArtinLocalAlg Λ k) :
    AugmentedPowerSeriesHom Λ k σ A ≃ (σ → FormalGm A) := by
  let N := (exists_maximalIdeal_pow_eq_bot A).choose
  have hN : IsLocalRing.maximalIdeal A.obj.left ^ N = ⊥ :=
    (exists_maximalIdeal_pow_eq_bot A).choose_spec
  refine
    { toFun := fun f s ↦
        oneAddEquivFormalGm A ⟨f.toAlgHom (MvPowerSeries.X s), by
          rw [← A.augmentation_eq_zero_iff]
          have h := AlgHom.congr_fun f.augmentation_comp (MvPowerSeries.X s)
          simpa using h⟩
      invFun := fun q ↦
        let a : σ → A.obj.left := fun s ↦ ((oneAddEquivFormalGm A).symm (q s) : A.obj.left)
        have ha : ∀ s, a s ∈ IsLocalRing.maximalIdeal A.obj.left := fun s ↦
          ((oneAddEquivFormalGm A).symm (q s)).2
        { toAlgHom := evalOfNilpotent hN a ha
          augmentation_comp := by
            have hmaxk : IsLocalRing.maximalIdeal k ^ 1 = ⊥ := by
              simp [IsLocalRing.maximalIdeal_eq_bot]
            have h0mem : ∀ _ : σ, (0 : k) ∈ IsLocalRing.maximalIdeal k := fun _ ↦ zero_mem _
            refine (evalOfNilpotent_unique hmaxk (fun _ ↦ 0) h0mem _ fun s ↦ ?_).trans
              (evalOfNilpotent_unique hmaxk (fun _ ↦ 0) h0mem _ fun s ↦
                formalTorusAugmentation_X σ s).symm
            rw [AlgHom.comp_apply, evalOfNilpotent_X hN]
            exact A.augmentation_eq_zero_iff.mpr (ha s) }
      left_inv := fun f ↦ AugmentedPowerSeriesHom.ext <| by
        symm
        let q : σ → FormalGm A := fun s ↦
          oneAddEquivFormalGm A ⟨f.toAlgHom (MvPowerSeries.X s), by
            rw [← A.augmentation_eq_zero_iff]
            have h := AlgHom.congr_fun f.augmentation_comp (MvPowerSeries.X s)
            simpa using h⟩
        refine evalOfNilpotent_unique hN
          (fun s ↦ ((oneAddEquivFormalGm A).symm (q s) : A.obj.left))
          (fun s ↦ ((oneAddEquivFormalGm A).symm (q s)).2) f.toAlgHom fun s ↦ ?_
        simp [q]
      right_inv := fun q ↦ by
        funext s
        apply FormalGm.ext
        rw [oneAddEquivFormalGm_apply_val]
        change 1 + evalOfNilpotent hN
            (fun t ↦ ((oneAddEquivFormalGm A).symm (q t) : A.obj.left))
            (fun t ↦ ((oneAddEquivFormalGm A).symm (q t)).2)
            (MvPowerSeries.X s : MvPowerSeries σ Λ) = (q s).1.1
        rw [evalOfNilpotent_X hN, oneAddEquivFormalGm_symm_apply_val]
        ring }

@[simp, grind =]
theorem formalTorusProRepEquiv_apply_val {σ : Type w} [Finite σ] (A : ArtinLocalAlg Λ k)
    (f : AugmentedPowerSeriesHom Λ k σ A) (s : σ) :
    ((formalTorusProRepEquiv σ A f s : (A.obj.left)ˣ) : A.obj.left) =
      f.toAlgHom (univSerreTateCoord Λ σ s : MvPowerSeries σ Λ) := by
  rw [univSerreTateCoord_val, map_add, map_one]
  simp [formalTorusProRepEquiv]

end ProRepresentability

section WittAugmentation

/-- Over a perfect field `k` of characteristic `p`, the kernel of the augmentation
$W(k)[[t_s]] \to k$ is precisely the maximal ideal of the local ring $W(k)[[t_s]]$. -/
theorem ker_formalTorusAugmentation_witt (p : ℕ) [Fact p.Prime] (k : Type v) [Field k]
    [CharP k p] [PerfectRing k p] (σ : Type w) :
    let := wittConstantCoeffAlgebra p k
    RingHom.ker (formalTorusAugmentation (WittVector p k) k σ).toRingHom =
      IsLocalRing.maximalIdeal (MvPowerSeries σ (WittVector p k)) := by
  let := wittConstantCoeffAlgebra p k
  ext f
  rw [RingHom.mem_ker, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    MvPowerSeries.isUnit_iff_constantCoeff, ← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal,
    wittVector_maximalIdeal_eq_span_p p k, ← WittVector.ker_constantCoeff, RingHom.mem_ker]
  change formalTorusAugmentation (WittVector p k) k σ f = 0 ↔ _
  simp [formalTorusAugmentation_apply, wittConstantCoeffAlgebra_algebraMap]

/-- Over any field `k`, the augmentation $W(k)[[t_s]] \to k$ is surjective. -/
theorem formalTorusAugmentation_witt_surjective (p : ℕ) [Fact p.Prime] (k : Type v) [Field k]
    (σ : Type w) :
    let := wittConstantCoeffAlgebra p k
    Function.Surjective (formalTorusAugmentation (WittVector p k) k σ) := by
  dsimp only
  let := wittConstantCoeffAlgebra p k
  intro c
  refine ⟨MvPowerSeries.C (WittVector.teichmuller p c), ?_⟩
  rw [formalTorusAugmentation_apply, MvPowerSeries.constantCoeff_C,
    wittConstantCoeffAlgebra_algebraMap]
  exact WittVector.teichmuller_coeff_zero p c

end WittAugmentation

section SameUniverseProRep

variable {Λ : Type v} [CommRing Λ] {k : Type v} [Field k] [Algebra Λ k]

variable (Λ k) in
/-- Natural isomorphism $\mathrm{Spf}\, \Lambda[[t_s]] \cong \widehat{\mathbb{G}}_m^{\,\sigma}$
on $\mathcal{C}_\Lambda$ (when `Λ` and `k` share universe `v`, as for `Λ = W(k)`). -/
noncomputable def formalTorusProRepNatIso (σ : Type w) [Finite σ] :
    formalTorusProRepFunctor Λ k σ ≅ formalTorusFunctor Λ k σ :=
  NatIso.ofComponents
    (fun A ↦ Equiv.toIso (formalTorusProRepEquiv σ A))
    (fun {A B} φ ↦ ConcreteCategory.hom_ext _ _ fun f ↦ by
      let f' : AugmentedPowerSeriesHom Λ k σ A := f
      funext s
      apply FormalGm.ext
      change (formalTorusProRepEquiv σ B (AugmentedPowerSeriesHom.map φ f') s).1.1 =
        (FormalGm.map φ (formalTorusProRepEquiv σ A f' s)).1.1
      rw [formalTorusProRepEquiv_apply_val, FormalGm.map_val, formalTorusProRepEquiv_apply_val,
        AugmentedPowerSeriesHom.map_toAlgHom, AlgHom.comp_apply])

section SerreTateProRep

variable {p : ℕ} [Fact p.Prime] [CharP k p]

variable (Λ k) in
/-- **Pro-Representability of $\mathrm{Def}(G_0)$ by the Formal Torus Power Series Ring**:
relative to finite $\mathbb{Z}_p$-bases of $T_p(G_0^{\mathrm{\acute{e}t}})$ and
$T_p((G_0^\vee)^{\mathrm{\acute{e}t}})$, the Serre–Tate deformation functor $\mathrm{Def}(G_0)$
is naturally isomorphic to $\mathrm{Spf}\, \Lambda[[t_{i, j}]]$. -/
noncomputable def serreTateProRepNatIso {G₀ : OrdinaryBTGroup.{u} p}
    {ι₁ ι₂ : Type u} [Fintype ι₁] [Fintype ι₂]
    (b₁ : Module.Basis ι₁ ℤ_[p] G₀.EtaleTate)
    (b₂ : Module.Basis ι₂ ℤ_[p] G₀.DualEtaleTate) :
    formalTorusProRepFunctor Λ k (ι₁ × ι₂) ≅ deformationFunctor Λ k G₀ :=
  (formalTorusProRepNatIso Λ k (ι₁ × ι₂)).trans (serreTateFormalTorusNatIso Λ k b₁ b₂).symm

/-- Evaluating a universal coordinate $q^{\mathrm{univ}}_{i, j} = 1 + t_{i, j}$ along
$f : \Lambda[[t_{i, j}]] \to A$ recovers Katz's Serre–Tate pairing $q_{G/A}(b_1 i, b_2 j)$. -/
theorem qPairing_serreTateProRepNatIso {G₀ : OrdinaryBTGroup.{u} p}
    {ι₁ ι₂ : Type u} [Fintype ι₁] [Fintype ι₂]
    (b₁ : Module.Basis ι₁ ℤ_[p] G₀.EtaleTate)
    (b₂ : Module.Basis ι₂ ℤ_[p] G₀.DualEtaleTate)
    (A : ArtinLocalAlg Λ k) (f : AugmentedPowerSeriesHom Λ k (ι₁ × ι₂) A)
    (i : ι₁) (j : ι₂) :
    ((qPairing ((serreTateProRepNatIso Λ k b₁ b₂).hom.app A f) (b₁ i) (b₂ j) :
        (A.obj.left)ˣ) : A.obj.left) =
      f.toAlgHom (univSerreTateCoord Λ (ι₁ × ι₂) (i, j) : MvPowerSeries (ι₁ × ι₂) Λ) := by
  have h := congrFun ((serreTateCoordEquiv b₁ b₂ A).apply_symm_apply
    (formalTorusProRepEquiv (ι₁ × ι₂) A f)) (i, j)
  have hval := congrArg (fun u : FormalGm A ↦ ((u : (A.obj.left)ˣ) : A.obj.left)) h
  exact hval.trans (formalTorusProRepEquiv_apply_val A f (i, j))

end SerreTateProRep

end SameUniverseProRep

/-! ### Schlessinger Axioms `(H₁)`–`(H₄)` and Tangent Space Dimension -/

section SchlessingerAndTangent

variable {p : ℕ} [Fact p.Prime]
variable {Λ : Type*} [CommRing Λ] {k : Type v} [Field k] [Algebra Λ k] [CharP k p]

variable (Λ k) in
/-- $\mathrm{Def}(G_0)$ preserves all fiber products along surjections in `ArtinLocalAlg Λ k`. -/
theorem bijective_schlessingerPullbackMap_deformationFunctor (G₀ : OrdinaryBTGroup.{u} p)
    {A' A'' A : ArtinLocalAlg Λ k} (f : A' ⟶ A) (g : A'' ⟶ A)
    (hg : Function.Surjective g.hom.left.hom) :
    Function.Bijective (schlessingerPullbackMap (deformationFunctor Λ k G₀) f g hg) := by
  let b₁ := Module.Free.chooseBasis ℤ_[p] G₀.EtaleTate
  let b₂ := Module.Free.chooseBasis ℤ_[p] G₀.DualEtaleTate
  exact bijective_schlessingerPullbackMap_of_iso
    (serreTateFormalTorusNatIso Λ k b₁ b₂).symm f g hg
    (bijective_schlessingerPullbackMap_formalTorus _ f g hg)

variable (Λ k) in
/-- Schlessinger's condition $(H_1)$ holds for $\mathrm{Def}(G_0)$. -/
theorem hasSchlessingerH1_deformationFunctor (G₀ : OrdinaryBTGroup.{u} p) :
    HasSchlessingerH1 (deformationFunctor Λ k G₀) := by
  rw [hasSchlessingerH1_iff]
  intro A' A'' A f g hg
  exact (bijective_schlessingerPullbackMap_deformationFunctor Λ k G₀ f g hg.surjective).2

variable (Λ k) in
/-- Schlessinger's condition $(H_2)$ holds for $\mathrm{Def}(G_0)$. -/
theorem hasSchlessingerH2_deformationFunctor (G₀ : OrdinaryBTGroup.{u} p) :
    HasSchlessingerH2 (deformationFunctor Λ k G₀) := by
  rw [hasSchlessingerH2_iff]
  intro A'
  exact bijective_schlessingerPullbackMap_deformationFunctor Λ k G₀
    (ArtinLocalAlg.toResidue A') (ArtinLocalAlg.toResidue (ArtinLocalAlg.dualNumbers Λ k))
    (ArtinLocalAlg.toResidue_surjective (ArtinLocalAlg.dualNumbers Λ k))

instance instHasSchlessingerH2DeformationFunctor (G₀ : OrdinaryBTGroup.{u} p) :
    HasSchlessingerH2 (deformationFunctor Λ k G₀) :=
  hasSchlessingerH2_deformationFunctor Λ k G₀

variable (Λ k) in
/-- Schlessinger's condition $(H_4)$ holds for $\mathrm{Def}(G_0)$. -/
theorem hasSchlessingerH4_deformationFunctor (G₀ : OrdinaryBTGroup.{u} p) :
    HasSchlessingerH4 (deformationFunctor Λ k G₀) := by
  rw [hasSchlessingerH4_iff]
  intro A' A f hf
  exact bijective_schlessingerPullbackMap_deformationFunctor Λ k G₀ f f hf.surjective

/-- Explicit $k$-linear isomorphism identifying the tangent space
$T(\mathrm{Def}(G_0)) = \mathrm{Def}(G_0)(k[\varepsilon]/(\varepsilon^2))$ with
$\iota_1 \times \iota_2 \to k$. -/
noncomputable def tangentSpaceEquiv {G₀ : OrdinaryBTGroup.{u} p}
    {ι₁ ι₂ : Type u} [Fintype ι₁] [Fintype ι₂]
    (b₁ : Module.Basis ι₁ ℤ_[p] G₀.EtaleTate)
    (b₂ : Module.Basis ι₂ ℤ_[p] G₀.DualEtaleTate) :
    TangentSpace (deformationFunctor Λ k G₀) ≃ₗ[k] (ι₁ × ι₂ → k) := by
  let e : TangentSpace (deformationFunctor Λ k G₀) ≃ (ι₁ × ι₂ → k) :=
    (TangentSpace.equiv (deformationFunctor Λ k G₀)).trans
      ((serreTateShiftCoordEquiv b₁ b₂ (ArtinLocalAlg.dualNumbers Λ k)).trans
        (Equiv.piCongrRight fun _ ↦ (ArtinLocalAlg.maximalIdealDualNumbersEquiv Λ k).toEquiv))
  have he_apply : ∀ (v : TangentSpace (deformationFunctor Λ k G₀)) (i : ι₁) (j : ι₂),
      e v (i, j) = TrivSqZeroExt.snd
        ((qPairing v.val (b₁ i) (b₂ j) : ((ArtinLocalAlg.dualNumbers Λ k).obj.left)ˣ).1 - 1) := by
    intro v i j
    change ArtinLocalAlg.maximalIdealDualNumbersEquiv Λ k
        (serreTateShiftCoordEquiv b₁ b₂ (ArtinLocalAlg.dualNumbers Λ k) v.val (i, j)) = _
    rw [ArtinLocalAlg.maximalIdealDualNumbersEquiv_apply]
    exact congrArg (TrivSqZeroExt.snd (R := k) (M := k))
      (serreTateShiftCoordEquiv_apply_val b₁ b₂ (ArtinLocalAlg.dualNumbers Λ k) v.val i j)
  refine
    { toEquiv := e
      map_add' := fun x y ↦ by
        funext ⟨i, j⟩
        let A := ArtinLocalAlg.dualNumbers Λ k
        let P := ArtinLocalAlg.pullback (ArtinLocalAlg.toResidue A) (ArtinLocalAlg.toResidue A)
          (ArtinLocalAlg.toResidue_surjective A)
        let z : DeformationClass G₀ P :=
          (TangentSpace.pullbackEquiv (F := deformationFunctor Λ k G₀)).symm (x, y)
        have hpair := (TangentSpace.pullbackEquiv
          (F := deformationFunctor Λ k G₀)).apply_symm_apply (x, y)
        have hz₁ : DeformationClass.map (ArtinLocalAlg.pullbackFst _ _ _) z = x.val :=
          congrArg (fun p ↦ p.1.val) hpair
        have hz₂ : DeformationClass.map (ArtinLocalAlg.pullbackSnd _ _ _) z = y.val :=
          congrArg (fun p ↦ p.2.val) hpair
        have hadd : (x + y).val = DeformationClass.map (ArtinLocalAlg.addDualNumbers Λ k) z :=
          TangentSpace.add_val_of_map (F := deformationFunctor Λ k G₀) hz₁ hz₂
        have h1 : (qPairing x.val (b₁ i) (b₂ j)).1.1 =
            (ArtinLocalAlg.pullbackFst _ _ _).hom.left.hom (qPairing z (b₁ i) (b₂ j)).1.1 := by
          rw [← hz₁]
          exact (congrArg (fun u : FormalGm A ↦ u.1.1)
            (qPairing_map (ArtinLocalAlg.pullbackFst _ _ _) z (b₁ i) (b₂ j))).trans
              (FormalGm.map_val _ _)
        have h2 : (qPairing y.val (b₁ i) (b₂ j)).1.1 =
            (ArtinLocalAlg.pullbackSnd _ _ _).hom.left.hom (qPairing z (b₁ i) (b₂ j)).1.1 := by
          rw [← hz₂]
          exact (congrArg (fun u : FormalGm A ↦ u.1.1)
            (qPairing_map (ArtinLocalAlg.pullbackSnd _ _ _) z (b₁ i) (b₂ j))).trans
              (FormalGm.map_val _ _)
        have hadd_val : (qPairing (x + y).val (b₁ i) (b₂ j)).1.1 =
            (ArtinLocalAlg.addDualNumbers Λ k).hom.left.hom (qPairing z (b₁ i) (b₂ j)).1.1 := by
          rw [hadd]
          exact (congrArg (fun u : FormalGm A ↦ u.1.1)
            (qPairing_map (ArtinLocalAlg.addDualNumbers Λ k) z (b₁ i) (b₂ j))).trans
              (FormalGm.map_val _ _)
        change e (x + y) (i, j) = e x (i, j) + e y (i, j)
        rw [he_apply, he_apply, he_apply, hadd_val, h1, h2,
          ArtinLocalAlg.addDualNumbers_hom_left_hom_apply,
          ArtinLocalAlg.pullbackFst_hom_left_hom_apply,
          ArtinLocalAlg.pullbackSnd_hom_left_hom_apply]
        let a₁ : TrivSqZeroExt k k := (qPairing z (b₁ i) (b₂ j)).1.1.1.1
        let a₂ : TrivSqZeroExt k k := (qPairing z (b₁ i) (b₂ j)).1.1.1.2
        change (TrivSqZeroExt.inl a₁.fst + TrivSqZeroExt.inr (a₁.snd + a₂.snd) -
            (1 : TrivSqZeroExt k k)).snd = (a₁ - 1).snd + (a₂ - 1).snd
        simp
      map_smul' := fun c x ↦ by
        funext ⟨i, j⟩
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        have hsmul : (c • x).val =
            DeformationClass.map (ArtinLocalAlg.scaleDualNumbers Λ c) x.val :=
          TangentSpace.smul_val c x
        have hq : (qPairing (c • x).val (b₁ i) (b₂ j)).1.1 =
            (ArtinLocalAlg.scaleDualNumbers Λ c).hom.left.hom
              (qPairing x.val (b₁ i) (b₂ j)).1.1 := by
          rw [hsmul]
          exact (congrArg (fun u : FormalGm _ ↦ u.1.1)
            (qPairing_map (ArtinLocalAlg.scaleDualNumbers Λ c) x.val (b₁ i) (b₂ j))).trans
              (FormalGm.map_val _ _)
        change e (c • x) (i, j) = c * e x (i, j)
        rw [he_apply, he_apply, hq, ArtinLocalAlg.scaleDualNumbers_hom_left_hom_apply]
        let a : TrivSqZeroExt k k := (qPairing x.val (b₁ i) (b₂ j)).1.1
        change (TrivSqZeroExt.map (LinearMap.lsmul k k c) a - 1).snd = c * (a - 1).snd
        simp }

variable (Λ k) in
/-- Schlessinger's condition $(H_3)$ (finite-dimensional tangent space) holds for
$\mathrm{Def}(G_0)$. -/
theorem hasSchlessingerH3_deformationFunctor (G₀ : OrdinaryBTGroup.{u} p) :
    HasSchlessingerH3 (deformationFunctor Λ k G₀) := by
  let b₁ := Module.Free.chooseBasis ℤ_[p] G₀.EtaleTate
  let b₂ := Module.Free.chooseBasis ℤ_[p] G₀.DualEtaleTate
  rw [hasSchlessingerH3_iff]
  refine ⟨inferInstance, inferInstance, ?_⟩
  exact Module.Finite.equiv (tangentSpaceEquiv b₁ b₂).symm

variable (Λ k) in
/-- **Exact Tangent Space Dimension Formula**:
$\dim_k T(\mathrm{Def}(G_0)) = d(G_0^{\mathrm{\acute{e}t}}) \cdot
d((G_0^\vee)^{\mathrm{\acute{e}t}})$. -/
theorem finrank_tangentSpace_deformationFunctor (G₀ : OrdinaryBTGroup.{u} p) :
    Module.finrank k (TangentSpace (deformationFunctor Λ k G₀)) =
      G₀.etaleRank * G₀.multRank := by
  let b₁ := Module.Free.chooseBasis ℤ_[p] G₀.EtaleTate
  let b₂ := Module.Free.chooseBasis ℤ_[p] G₀.DualEtaleTate
  rw [(tangentSpaceEquiv b₁ b₂).finrank_eq, Module.finrank_pi, Fintype.card_prod]
  have h1 : Fintype.card (Module.Free.ChooseBasisIndex ℤ_[p] G₀.EtaleTate) = G₀.etaleRank := by
    rw [G₀.etaleRank_eq_finrank, Module.finrank_eq_card_chooseBasisIndex]
  have h2 : Fintype.card (Module.Free.ChooseBasisIndex ℤ_[p] G₀.DualEtaleTate) = G₀.multRank := by
    rw [G₀.multRank_eq_finrank, Module.finrank_eq_card_chooseBasisIndex]
  rw [h1, h2]

end SchlessingerAndTangent

/-! ### Non-Vacuity Witness: Rank-$2$ Asymmetric Formal Torus -/

section Witness

/-- Non-vacuity witness: for the standard ordinary Barsotti–Tate group of étale rank $2$ and
multiplicative rank $1$ over a field $k$ of characteristic $p$, the Serre–Tate tangent space has
exact dimension $2$, and the universal formal torus coordinates evaluate faithfully on
$k[\varepsilon]/(\varepsilon^2)$. -/
private theorem exists_rankTwo_formalTorus_witness (p : ℕ) [Fact p.Prime]
    (Λ : Type u) [CommRing Λ] (k : Type v) [Field k] [Algebra Λ k] [CharP k p] :
    Module.finrank k (TangentSpace (deformationFunctor Λ k (OrdinaryBTGroup.standard p 2 1))) = 2 ∧
      ∃ G : DeformationClass (OrdinaryBTGroup.standard p 2 1) (ArtinLocalAlg.dualNumbers Λ k),
        qPairing G (Pi.single 0 1) (Pi.single 0 1) ≠ 1 ∧
        qPairing G (Pi.single 1 1) (Pi.single 0 1) = 1 := by
  let G₀ := OrdinaryBTGroup.standard p 2 1
  refine ⟨by rw [finrank_tangentSpace_deformationFunctor]; simp, ?_⟩
  let b₁ : Module.Basis (Fin 2) ℤ_[p] G₀.EtaleTate := Pi.basisFun ℤ_[p] (Fin 2)
  let b₂ : Module.Basis (Fin 1) ℤ_[p] G₀.DualEtaleTate := Pi.basisFun ℤ_[p] (Fin 1)
  let A := ArtinLocalAlg.dualNumbers Λ k
  let u₁ : FormalGm A := ((FormalGmAdd.dualNumbersAddEquiv Λ k).symm (1 : k)).toFormalGm
  let q : Fin 2 × Fin 1 → FormalGm A := fun ij ↦ if ij.1 = 0 then u₁ else 1
  refine ⟨(serreTateCoordEquiv b₁ b₂ A).symm q, ?_, ?_⟩
  · have hq0 := congrFun ((serreTateCoordEquiv b₁ b₂ A).apply_symm_apply q) (0, 0)
    change qPairing ((serreTateCoordEquiv b₁ b₂ A).symm q) (b₁ 0) (b₂ 0) = u₁ at hq0
    have hb₁ : b₁ 0 = Pi.single 0 1 := Pi.basisFun_apply ℤ_[p] (Fin 2) 0
    have hb₂ : b₂ 0 = Pi.single 0 1 := Pi.basisFun_apply ℤ_[p] (Fin 1) 0
    rw [← hb₁, ← hb₂, hq0]
    intro h1
    have h0 : FormalGmAdd.ofFormalGm u₁ = 0 := FormalGmAdd.ext (by simpa using h1)
    have hadd := congrArg (FormalGmAdd.dualNumbersAddEquiv Λ k) h0
    rw [map_zero (FormalGmAdd.dualNumbersAddEquiv Λ k),
      FormalGmAdd.ofFormalGm_toFormalGm, AddEquiv.apply_symm_apply] at hadd
    exact one_ne_zero hadd
  · have hq1 := congrFun ((serreTateCoordEquiv b₁ b₂ A).apply_symm_apply q) (1, 0)
    have hb₁ : b₁ 1 = Pi.single 1 1 := Pi.basisFun_apply ℤ_[p] (Fin 2) 1
    have hb₂ : b₂ 0 = Pi.single 0 1 := Pi.basisFun_apply ℤ_[p] (Fin 1) 0
    rw [← hb₁, ← hb₂]
    simpa [q] using hq1

end Witness

end PaperLib.SerreTate
