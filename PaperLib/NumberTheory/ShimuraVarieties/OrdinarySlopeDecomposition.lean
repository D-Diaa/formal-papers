module

public import PaperLib.NumberTheory.ShimuraVarieties.DivisibleUniversalExtension
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Ordinary Slope-{0, 1} Dieudonne Decomposition and Katz's Serre-Tate Coordinates

This module formalizes the connected-etale slope-$\{0, 1\}$ decomposition of ordinary PEL
Barsotti-Tate ($p$-divisible) groups, the equivariant and polarized Grothendieck-Messing
classification of admissible Hodge lifts over Artinian divided-power thickenings, and N. M. Katz's
identification of the truncated divided-power exponential with the bilinear Serre-Tate formal-torus
coordinate $q_G$ (Messing 1972, Ch. V & Appendix, and Katz 1981, Sections 3-4).

## Main declarations

- `NumberTheory.ShimuraVarieties.OrdinarySlopeSplitting`,
  `NumberTheory.ShimuraVarieties.IsOrdinarySlopeSplitting`,
  `NumberTheory.ShimuraVarieties.isFrobVerschiebungPair_of_isOrdinarySlopeSplitting`,
  `NumberTheory.ShimuraVarieties.ker_modPVerschiebung_eq_etale_of_isOrdinarySlopeSplitting`,
  `NumberTheory.ShimuraVarieties.localLocalKernel_eq_bot_of_isOrdinarySlopeSplitting`:
  exact connected-etale slope-$\{0, 1\}$ splittings $\mathbb{D}(G_0) = \mathbb{D}(G_0^0) \oplus
  \mathbb{D}(G_0^{\mathrm{et}})$, modulo-$p$ Verschiebung kernel identification, and vanishing of
  Oort's local-local kernel.
- `NumberTheory.ShimuraVarieties.PelEndomorphismAction`,
  `NumberTheory.ShimuraVarieties.IsPelAdmissibleLift`,
  `NumberTheory.ShimuraVarieties.pelTangentSubmodule`,
  `NumberTheory.ShimuraVarieties.pelGrothendieckMessingEquiv`,
  `NumberTheory.ShimuraVarieties.pelSymplecticForm`,
  `NumberTheory.ShimuraVarieties.isIsotropicSubmodule_graph_iff_selfAdjoint`:
  $\mathcal{O}_B$-equivariant Grothendieck-Messing bijection and equivalence between isotropic
  Lagrangian graphs and self-adjoint tangent operators.
- `NumberTheory.ShimuraVarieties.pdExp`,
  `NumberTheory.ShimuraVarieties.pdExp_add`,
  `NumberTheory.ShimuraVarieties.pdExpUnit`,
  `NumberTheory.ShimuraVarieties.pdQuadLog`,
  `NumberTheory.ShimuraVarieties.SerreTatePairing`,
  `NumberTheory.ShimuraVarieties.serreTateCoord`,
  `NumberTheory.ShimuraVarieties.serreTateCoord_operator_add`,
  `NumberTheory.ShimuraVarieties.serreTateCoord_symm_iff_isotropic`:
  divided-power exponential homomorphism, quadratic logarithm inversion on cube-zero thickenings,
  and Katz's bilinear Serre-Tate coordinate $q_G$.
- `NumberTheory.ShimuraVarieties.rankTwoOrdinarySplitting`,
  `NumberTheory.ShimuraVarieties.rankThreeOrdinarySplitting`,
  `NumberTheory.ShimuraVarieties.rankTwoPelAction`,
  `NumberTheory.ShimuraVarieties.rankThreePelAction`,
  `NumberTheory.ShimuraVarieties.rankTwoPelSymmOp`,
  `NumberTheory.ShimuraVarieties.rankThreePelSymmOp`,
  `NumberTheory.ShimuraVarieties.rankTwoSerreTatePairing`,
  `NumberTheory.ShimuraVarieties.rankThreeSerreTatePairing`,
  `NumberTheory.ShimuraVarieties.zmodOneTwentyFivePDThickening`:
  closed general-rank ($g = 2, 3$) ground realizations (including non-linear quadratic PD terms over
  $\mathbb{Z}/125\mathbb{Z}$) and sharpness counterexamples.

## References

- W. Messing (1972), *The Crystals Associated to Barsotti-Tate Groups: with Applications to
  Abelian Schemes*, Lecture Notes in Math. 264, Springer, Ch. IV-V and Appendix.
- N. M. Katz (1981), *Serre-Tate local moduli*, in *Algebraic Surfaces (Orsay, 1976-78)*,
  Lecture Notes in Math. 868, Springer, 138-202, Sec. 3-4.
-/

@[expose] public section

namespace NumberTheory.ShimuraVarieties

open PaperLib

/-! ### 1. Connected-etale exact sequence and ordinary slope-{0, 1} decomposition -/

section OrdinarySlopeDecomposition

/-- Connected-etale slope-`{0, 1}` decomposition operators for a covariant Dieudonne module `D₀`
over `(W, σ)`: `D_conn` represents the slope-`1` connected summand `D(G₀⁰)` on which Verschiebung
is an isomorphism, and `D_et` represents the slope-`0` etale summand `D(G₀^{et})` on which
Frobenius is an isomorphism (Katz 1981, §3.1, and Messing 1972, Appendix). -/
structure OrdinarySlopeSplitting {W : Type*} [CommRing W] (σ : W ≃+* W)
    (D_conn D₀ D_et : Type*)
    [AddCommGroup D_conn] [Module W D_conn]
    [AddCommGroup D₀] [Module W D₀]
    [AddCommGroup D_et] [Module W D_et] where
  /-- Inclusion `ι⁰ : D(G₀⁰) →ₗ[W] D(G₀)` of the connected Dieudonne submodule. -/
  connIncl : D_conn →ₗ[W] D₀
  /-- Projection `π^{et} : D(G₀) →ₗ[W] D(G₀^{et})` onto the etale Dieudonne quotient. -/
  etaleProj : D₀ →ₗ[W] D_et
  /-- Slope-`1` retraction `r⁰ : D(G₀) →ₗ[W] D(G₀⁰)`. -/
  connRetract : D₀ →ₗ[W] D_conn
  /-- Canonical slope-`0` section `s^{et} : D(G₀^{et}) →ₗ[W] D(G₀)`. -/
  etaleSection : D_et →ₗ[W] D₀
  /-- Forward `σ⁻¹`-semilinear Verschiebung action on the connected summand `D(G₀⁰)`. -/
  verschiebungConn : D_conn →ₛₗ[σ.symm.toRingHom] D_conn
  /-- Inverse `σ`-semilinear Verschiebung action on the connected summand `D(G₀⁰)`. -/
  verschiebungConnInv : D_conn →ₛₗ[σ.toRingHom] D_conn
  /-- Forward `σ`-semilinear Frobenius action on the etale summand `D(G₀^{et})`. -/
  frobEtale : D_et →ₛₗ[σ.toRingHom] D_et
  /-- Inverse `σ⁻¹`-semilinear Frobenius action on the etale summand `D(G₀^{et})`. -/
  frobEtaleInv : D_et →ₛₗ[σ.symm.toRingHom] D_et

/-- Direct-sum biproduct identities for `S : OrdinarySlopeSplitting σ D_conn D₀ D_et`. -/
def OrdinarySlopeSplitting.IsBiproduct {W : Type*} [CommRing W] {σ : W ≃+* W}
    {D_conn D₀ D_et : Type*} [AddCommGroup D_conn] [Module W D_conn]
    [AddCommGroup D₀] [Module W D₀] [AddCommGroup D_et] [Module W D_et]
    (S : OrdinarySlopeSplitting σ D_conn D₀ D_et) : Prop :=
  S.connRetract.comp S.connIncl = LinearMap.id ∧
    S.etaleProj.comp S.etaleSection = LinearMap.id ∧
    S.connRetract.comp S.etaleSection = 0 ∧ S.etaleProj.comp S.connIncl = 0 ∧
    S.connIncl.comp S.connRetract + S.etaleSection.comp S.etaleProj = LinearMap.id

/-- Definitional unfolding of `OrdinarySlopeSplitting.IsBiproduct`. -/
theorem OrdinarySlopeSplitting.isBiproduct_def {W : Type*} [CommRing W] {σ : W ≃+* W}
    {D_conn D₀ D_et : Type*} [AddCommGroup D_conn] [Module W D_conn]
    [AddCommGroup D₀] [Module W D₀] [AddCommGroup D_et] [Module W D_et]
    (S : OrdinarySlopeSplitting σ D_conn D₀ D_et) :
    S.IsBiproduct =
      (S.connRetract.comp S.connIncl = LinearMap.id ∧
        S.etaleProj.comp S.etaleSection = LinearMap.id ∧
        S.connRetract.comp S.etaleSection = 0 ∧ S.etaleProj.comp S.connIncl = 0 ∧
        S.connIncl.comp S.connRetract + S.etaleSection.comp S.etaleProj = LinearMap.id) := rfl

/-- Two-sided invertibility of the connected Verschiebung and etale Frobenius operators on `S`. -/
def OrdinarySlopeSplitting.IsSlopeBijective {W : Type*} [CommRing W] {σ : W ≃+* W}
    {D_conn D₀ D_et : Type*} [AddCommGroup D_conn] [Module W D_conn]
    [AddCommGroup D₀] [Module W D₀] [AddCommGroup D_et] [Module W D_et]
    (S : OrdinarySlopeSplitting σ D_conn D₀ D_et) : Prop :=
  (∀ x : D_conn, S.verschiebungConn (S.verschiebungConnInv x) = x) ∧
    (∀ x : D_conn, S.verschiebungConnInv (S.verschiebungConn x) = x) ∧
    (∀ y : D_et, S.frobEtale (S.frobEtaleInv y) = y) ∧
    ∀ y : D_et, S.frobEtaleInv (S.frobEtale y) = y

/-- Definitional unfolding of `OrdinarySlopeSplitting.IsSlopeBijective`. -/
theorem OrdinarySlopeSplitting.isSlopeBijective_def {W : Type*} [CommRing W] {σ : W ≃+* W}
    {D_conn D₀ D_et : Type*} [AddCommGroup D_conn] [Module W D_conn]
    [AddCommGroup D₀] [Module W D₀] [AddCommGroup D_et] [Module W D_et]
    (S : OrdinarySlopeSplitting σ D_conn D₀ D_et) :
    S.IsSlopeBijective =
      ((∀ x : D_conn, S.verschiebungConn (S.verschiebungConnInv x) = x) ∧
        (∀ x : D_conn, S.verschiebungConnInv (S.verschiebungConn x) = x) ∧
        (∀ y : D_et, S.frobEtale (S.frobEtaleInv y) = y) ∧
        ∀ y : D_et, S.frobEtaleInv (S.frobEtale y) = y) := rfl

/-- Slope-`{0, 1}` intertwining equations relating `(F₀, V₀)` to `S` at scalar parameter `p`. -/
def OrdinarySlopeSplitting.Intertwines {W : Type*} [CommRing W] {σ : W ≃+* W} (p : W)
    {D_conn D₀ D_et : Type*} [AddCommGroup D_conn] [Module W D_conn]
    [AddCommGroup D₀] [Module W D₀] [AddCommGroup D_et] [Module W D_et]
    (F₀ : D₀ →ₛₗ[σ.toRingHom] D₀) (V₀ : D₀ →ₛₗ[σ.symm.toRingHom] D₀)
    (S : OrdinarySlopeSplitting σ D_conn D₀ D_et) : Prop :=
  ((∀ x : D_conn, V₀ (S.connIncl x) = S.connIncl (S.verschiebungConn x)) ∧
    ∀ x : D_conn, F₀ (S.connIncl x) = p • S.connIncl (S.verschiebungConnInv x)) ∧
  ((∀ y : D_et, F₀ (S.etaleSection y) = S.etaleSection (S.frobEtale y)) ∧
    ∀ y : D_et, V₀ (S.etaleSection y) = p • S.etaleSection (S.frobEtaleInv y))

/-- Definitional unfolding of `OrdinarySlopeSplitting.Intertwines`. -/
theorem OrdinarySlopeSplitting.intertwines_def {W : Type*} [CommRing W] {σ : W ≃+* W} (p : W)
    {D_conn D₀ D_et : Type*} [AddCommGroup D_conn] [Module W D_conn]
    [AddCommGroup D₀] [Module W D₀] [AddCommGroup D_et] [Module W D_et]
    (F₀ : D₀ →ₛₗ[σ.toRingHom] D₀) (V₀ : D₀ →ₛₗ[σ.symm.toRingHom] D₀)
    (S : OrdinarySlopeSplitting σ D_conn D₀ D_et) :
    S.Intertwines p F₀ V₀ =
      (((∀ x : D_conn, V₀ (S.connIncl x) = S.connIncl (S.verschiebungConn x)) ∧
        ∀ x : D_conn, F₀ (S.connIncl x) = p • S.connIncl (S.verschiebungConnInv x)) ∧
      ((∀ y : D_et, F₀ (S.etaleSection y) = S.etaleSection (S.frobEtale y)) ∧
        ∀ y : D_et, V₀ (S.etaleSection y) = p • S.etaleSection (S.frobEtaleInv y))) := rfl

/-- Predicate asserting that `S : OrdinarySlopeSplitting σ D_conn D₀ D_et` is a valid slope-`{0, 1}`
splitting of `(F₀, V₀)` at scalar parameter `p : W`. -/
def IsOrdinarySlopeSplitting {W : Type*} [CommRing W] {σ : W ≃+* W} (p : W)
    {D_conn D₀ D_et : Type*} [AddCommGroup D_conn] [Module W D_conn]
    [AddCommGroup D₀] [Module W D₀] [AddCommGroup D_et] [Module W D_et]
    (F₀ : D₀ →ₛₗ[σ.toRingHom] D₀) (V₀ : D₀ →ₛₗ[σ.symm.toRingHom] D₀)
    (S : OrdinarySlopeSplitting σ D_conn D₀ D_et) : Prop :=
  σ p = p ∧ S.IsBiproduct ∧ S.IsSlopeBijective ∧ S.Intertwines p F₀ V₀

/-- Definitional unfolding of `IsOrdinarySlopeSplitting`. -/
theorem isOrdinarySlopeSplitting_def {W : Type*} [CommRing W] {σ : W ≃+* W} (p : W)
    {D_conn D₀ D_et : Type*} [AddCommGroup D_conn] [Module W D_conn]
    [AddCommGroup D₀] [Module W D₀] [AddCommGroup D_et] [Module W D_et]
    (F₀ : D₀ →ₛₗ[σ.toRingHom] D₀) (V₀ : D₀ →ₛₗ[σ.symm.toRingHom] D₀)
    (S : OrdinarySlopeSplitting σ D_conn D₀ D_et) :
    IsOrdinarySlopeSplitting p F₀ V₀ S =
      (σ p = p ∧ S.IsBiproduct ∧ S.IsSlopeBijective ∧ S.Intertwines p F₀ V₀) := rfl

/-- Simp characterization of `IsOrdinarySlopeSplitting`. -/
@[scoped simp]
theorem isOrdinarySlopeSplitting_iff {W : Type*} [CommRing W] {σ : W ≃+* W} {p : W}
    {D_conn D₀ D_et : Type*} [AddCommGroup D_conn] [Module W D_conn]
    [AddCommGroup D₀] [Module W D₀] [AddCommGroup D_et] [Module W D_et]
    {F₀ : D₀ →ₛₗ[σ.toRingHom] D₀} {V₀ : D₀ →ₛₗ[σ.symm.toRingHom] D₀}
    {S : OrdinarySlopeSplitting σ D_conn D₀ D_et} :
    IsOrdinarySlopeSplitting p F₀ V₀ S ↔
      σ p = p ∧ S.IsBiproduct ∧ S.IsSlopeBijective ∧ S.Intertwines p F₀ V₀ :=
  Iff.rfl

/-- Canonical `W`-linear isomorphism `D₀ ≃ₗ[W] D_et × D_conn` induced by an ordinary slope
splitting `S`. -/
def OrdinarySlopeSplitting.directSumEquiv {W : Type*} [CommRing W] {σ : W ≃+* W} {p : W}
    {D_conn D₀ D_et : Type*} [AddCommGroup D_conn] [Module W D_conn]
    [AddCommGroup D₀] [Module W D₀] [AddCommGroup D_et] [Module W D_et]
    {F₀ : D₀ →ₛₗ[σ.toRingHom] D₀} {V₀ : D₀ →ₛₗ[σ.symm.toRingHom] D₀}
    (S : OrdinarySlopeSplitting σ D_conn D₀ D_et)
    (hS : IsOrdinarySlopeSplitting p F₀ V₀ S) :
    D₀ ≃ₗ[W] D_et × D_conn where
  toFun z := (S.etaleProj z, S.connRetract z)
  map_add' z₁ z₂ := Prod.ext (map_add S.etaleProj z₁ z₂) (map_add S.connRetract z₁ z₂)
  map_smul' r z := Prod.ext (map_smul S.etaleProj r z) (map_smul S.connRetract r z)
  invFun pair := S.etaleSection pair.1 + S.connIncl pair.2
  left_inv z := by
    have hid := LinearMap.congr_fun hS.2.1.2.2.2.2 z
    simpa [add_comm] using hid
  right_inv pair := by
    rcases pair with ⟨y, x⟩
    have heS : S.etaleProj (S.etaleSection y) = y := LinearMap.congr_fun hS.2.1.2.1 y
    have heI : S.etaleProj (S.connIncl x) = 0 := LinearMap.congr_fun hS.2.1.2.2.2.1 x
    have hcS : S.connRetract (S.etaleSection y) = 0 := LinearMap.congr_fun hS.2.1.2.2.1 y
    have hcI : S.connRetract (S.connIncl x) = x := LinearMap.congr_fun hS.2.1.1 x
    ext
    · simp [heS, heI]
    · simp [hcS, hcI]

/-- Every ordinary slope splitting verifies the short exact connected-etale sequence
`0 → D_conn → D₀ → D_et → 0`. -/
theorem exact_connected_etale_of_isOrdinarySlopeSplitting {W : Type*} [CommRing W] {σ : W ≃+* W}
    {p : W} {D_conn D₀ D_et : Type*} [AddCommGroup D_conn] [Module W D_conn]
    [AddCommGroup D₀] [Module W D₀] [AddCommGroup D_et] [Module W D_et]
    {F₀ : D₀ →ₛₗ[σ.toRingHom] D₀} {V₀ : D₀ →ₛₗ[σ.symm.toRingHom] D₀}
    {S : OrdinarySlopeSplitting σ D_conn D₀ D_et}
    (hS : IsOrdinarySlopeSplitting p F₀ V₀ S) :
    Function.Injective S.connIncl ∧
      Function.Surjective S.etaleProj ∧
      LinearMap.ker S.etaleProj = LinearMap.range S.connIncl := by
  refine ⟨?_, ?_, ?_⟩
  · intro x₁ x₂ hx
    have h := congrArg S.connRetract hx
    have h1 := LinearMap.congr_fun hS.2.1.1 x₁
    have h2 := LinearMap.congr_fun hS.2.1.1 x₂
    exact h1.symm.trans (h.trans h2)
  · intro y
    exact ⟨S.etaleSection y, LinearMap.congr_fun hS.2.1.2.1 y⟩
  · ext z
    refine ⟨fun hz ↦ ?_, ?_⟩
    · have hid := LinearMap.congr_fun hS.2.1.2.2.2.2 z
      rw [LinearMap.mem_ker] at hz
      refine ⟨S.connRetract z, ?_⟩
      simpa [hz] using hid
    · rintro ⟨x, rfl⟩
      exact LinearMap.congr_fun hS.2.1.2.2.2.1 x

/-- Any module equipped with a valid `IsOrdinarySlopeSplitting` automatically forms a
`DieudonneModule.IsFrobVerschiebungPair` at parameter `p`. -/
theorem isFrobVerschiebungPair_of_isOrdinarySlopeSplitting {W : Type*} [CommRing W] {σ : W ≃+* W}
    {p : W} {D_conn D₀ D_et : Type*} [AddCommGroup D_conn] [Module W D_conn]
    [AddCommGroup D₀] [Module W D₀] [AddCommGroup D_et] [Module W D_et]
    {F₀ : D₀ →ₛₗ[σ.toRingHom] D₀} {V₀ : D₀ →ₛₗ[σ.symm.toRingHom] D₀}
    {S : OrdinarySlopeSplitting σ D_conn D₀ D_et}
    (hS : IsOrdinarySlopeSplitting p F₀ V₀ S) :
    DieudonneModule.IsFrobVerschiebungPair p F₀ V₀ := by
  have hp_symm : σ.symm p = p := σ.injective ((σ.apply_symm_apply p).trans hS.1.symm)
  refine ⟨hS.1, fun z ↦ ?_, fun z ↦ ?_⟩
  · have hz : S.connIncl (S.connRetract z) + S.etaleSection (S.etaleProj z) = z :=
      LinearMap.congr_fun hS.2.1.2.2.2.2 z
    conv_lhs => rw [← hz]
    rw [map_add, map_add, hS.2.2.2.1.1, hS.2.2.2.1.2, hS.2.2.1.2.1,
      hS.2.2.2.2.2, map_smulₛₗ, show σ.toRingHom p = p from hS.1, hS.2.2.2.2.1,
      hS.2.2.1.2.2.1, ← smul_add, hz]
  · have hz : S.connIncl (S.connRetract z) + S.etaleSection (S.etaleProj z) = z :=
      LinearMap.congr_fun hS.2.1.2.2.2.2 z
    conv_lhs => rw [← hz]
    rw [map_add, map_add, hS.2.2.2.1.2, map_smulₛₗ, show σ.symm.toRingHom p = p from hp_symm,
      hS.2.2.2.1.1, hS.2.2.1.1, hS.2.2.2.2.1, hS.2.2.2.2.2,
      hS.2.2.1.2.2.2, ← smul_add, hz]

/-- Under an ordinary slope-`{0, 1}` splitting, the modulo-`p` Verschiebung kernel
`ker(modPVerschiebung p F₀ V₀)` equals the modulo-`p` image of `etaleSection` (`D(G₀^{et})`). -/
theorem ker_modPVerschiebung_eq_etale_of_isOrdinarySlopeSplitting
    {W : Type*} [CommRing W] {σ : W ≃+* W} {p : W}
    {D_conn D₀ D_et : Type*} [AddCommGroup D_conn] [Module W D_conn]
    [AddCommGroup D₀] [Module W D₀] [AddCommGroup D_et] [Module W D_et]
    {F₀ : D₀ →ₛₗ[σ.toRingHom] D₀} {V₀ : D₀ →ₛₗ[σ.symm.toRingHom] D₀}
    [DieudonneModule.IsFrobVerschiebungPair p F₀ V₀]
    {S : OrdinarySlopeSplitting σ D_conn D₀ D_et}
    (hS : IsOrdinarySlopeSplitting p F₀ V₀ S) :
    LinearMap.ker (DieudonneModule.modPVerschiebung p F₀ V₀) =
      LinearMap.range ((DieudonneModule.pSubmodule p D₀).mkQ.comp S.etaleSection) := by
  have hp_symm : σ.symm p = p := σ.injective ((σ.apply_symm_apply p).trans hS.1.symm)
  ext q
  induction q using Submodule.Quotient.induction_on with
  | _ z =>
    rw [LinearMap.mem_ker, DieudonneModule.modPVerschiebung_mk, Submodule.Quotient.mk_eq_zero,
      DieudonneModule.mem_pSubmodule_iff, LinearMap.mem_range]
    refine ⟨fun ⟨b, hb⟩ ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
    · refine ⟨S.etaleProj z, ?_⟩
      change Submodule.Quotient.mk (S.etaleSection (S.etaleProj z)) = Submodule.Quotient.mk z
      rw [Submodule.Quotient.eq, DieudonneModule.mem_pSubmodule_iff]
      have hz : z = S.connIncl (S.connRetract z) + S.etaleSection (S.etaleProj z) :=
        (LinearMap.congr_fun hS.2.1.2.2.2.2 z).symm
      have hvz : V₀ z =
          S.connIncl (S.verschiebungConn (S.connRetract z)) +
            p • S.etaleSection (S.frobEtaleInv (S.etaleProj z)) := by
        conv_lhs => rw [hz]
        rw [map_add, hS.2.2.2.1.1, hS.2.2.2.2.2]
      have hconn_eq : S.verschiebungConn (S.connRetract z) = p • S.connRetract b := by
        have hret := congrArg S.connRetract (hb.trans hvz)
        have hcI : S.connRetract (S.connIncl (S.verschiebungConn (S.connRetract z))) =
            S.verschiebungConn (S.connRetract z) := LinearMap.congr_fun hS.2.1.1 _
        have hcS : S.connRetract (S.etaleSection (S.frobEtaleInv (S.etaleProj z))) = 0 :=
          LinearMap.congr_fun hS.2.1.2.2.1 _
        rw [map_smul, map_add, hcI, map_smul, hcS, smul_zero, add_zero] at hret
        exact hret.symm
      have hx_eq : S.connRetract z = p • S.verschiebungConnInv (S.connRetract b) := by
        have hsym := congrArg S.verschiebungConnInv hconn_eq
        rw [hS.2.2.1.2.1, map_smulₛₗ, show σ.toRingHom p = p from hS.1] at hsym
        exact hsym
      refine ⟨-S.connIncl (S.verschiebungConnInv (S.connRetract b)), ?_⟩
      calc
        p • -S.connIncl (S.verschiebungConnInv (S.connRetract b)) =
            -S.connIncl (p • S.verschiebungConnInv (S.connRetract b)) := by
          rw [smul_neg, map_smul]
        _ = -S.connIncl (S.connRetract z) := by rw [← hx_eq]
        _ = S.etaleSection (S.etaleProj z) -
              (S.connIncl (S.connRetract z) + S.etaleSection (S.etaleProj z)) := by abel
        _ = S.etaleSection (S.etaleProj z) - z := by rw [← hz]
    · change ∃ b : D₀, p • b = V₀ z
      have hmk : Submodule.Quotient.mk (S.etaleSection y) =
          (Submodule.Quotient.mk z : D₀ ⧸ DieudonneModule.pSubmodule p D₀) := hy
      rw [Submodule.Quotient.eq, DieudonneModule.mem_pSubmodule_iff] at hmk
      rcases hmk with ⟨u, hu⟩
      have hz_eq : z = S.etaleSection y - p • u := by
        calc
          z = S.etaleSection y - (S.etaleSection y - z) := by abel
          _ = S.etaleSection y - p • u := by rw [hu]
      refine ⟨S.etaleSection (S.frobEtaleInv y) - V₀ u, ?_⟩
      rw [hz_eq, map_sub, hS.2.2.2.2.2, map_smulₛₗ,
        show σ.symm.toRingHom p = p from hp_symm, smul_sub]

/-- **Oort Local-Local Vanishing for Ordinary Dieudonne Modules**: every ordinary slope-`{0, 1}`
splitting has trivial local-local kernel `DieudonneModule.localLocalKernel p F₀ V₀ = ⊥`. -/
theorem localLocalKernel_eq_bot_of_isOrdinarySlopeSplitting
    {W : Type*} [CommRing W] {σ : W ≃+* W} {p : W}
    {D_conn D₀ D_et : Type*} [AddCommGroup D_conn] [Module W D_conn]
    [AddCommGroup D₀] [Module W D₀] [AddCommGroup D_et] [Module W D_et]
    {F₀ : D₀ →ₛₗ[σ.toRingHom] D₀} {V₀ : D₀ →ₛₗ[σ.symm.toRingHom] D₀}
    [DieudonneModule.IsFrobVerschiebungPair p F₀ V₀]
    {S : OrdinarySlopeSplitting σ D_conn D₀ D_et}
    (hS : IsOrdinarySlopeSplitting p F₀ V₀ S) :
    DieudonneModule.localLocalKernel p F₀ V₀ = ⊥ := by
  have hp_symm : σ.symm p = p := σ.injective ((σ.apply_symm_apply p).trans hS.1.symm)
  rw [Submodule.eq_bot_iff]
  intro q hq
  induction q using Submodule.Quotient.induction_on with
  | _ z =>
    rw [DieudonneModule.mem_localLocalKernel_iff, DieudonneModule.modPFrob_mk,
      DieudonneModule.modPVerschiebung_mk, Submodule.Quotient.mk_eq_zero,
      Submodule.Quotient.mk_eq_zero, DieudonneModule.mem_pSubmodule_iff,
      DieudonneModule.mem_pSubmodule_iff] at hq
    rcases hq with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    have hz : z = S.connIncl (S.connRetract z) + S.etaleSection (S.etaleProj z) :=
      (LinearMap.congr_fun hS.2.1.2.2.2.2 z).symm
    have hvz : V₀ z =
        S.connIncl (S.verschiebungConn (S.connRetract z)) +
          p • S.etaleSection (S.frobEtaleInv (S.etaleProj z)) := by
      conv_lhs => rw [hz]
      rw [map_add, hS.2.2.2.1.1, hS.2.2.2.2.2]
    have hfz : F₀ z =
        p • S.connIncl (S.verschiebungConnInv (S.connRetract z)) +
          S.etaleSection (S.frobEtale (S.etaleProj z)) := by
      conv_lhs => rw [hz]
      rw [map_add, hS.2.2.2.1.2, hS.2.2.2.2.1]
    have hx_eq : S.connRetract z = p • S.verschiebungConnInv (S.connRetract b) := by
      have hret := congrArg S.connRetract (hb.trans hvz)
      have hcI : S.connRetract (S.connIncl (S.verschiebungConn (S.connRetract z))) =
          S.verschiebungConn (S.connRetract z) := LinearMap.congr_fun hS.2.1.1 _
      have hcS : S.connRetract (S.etaleSection (S.frobEtaleInv (S.etaleProj z))) = 0 :=
        LinearMap.congr_fun hS.2.1.2.2.1 _
      rw [map_smul, map_add, hcI, map_smul, hcS, smul_zero, add_zero] at hret
      have hsym := congrArg S.verschiebungConnInv hret.symm
      rw [hS.2.2.1.2.1, map_smulₛₗ, show σ.toRingHom p = p from hS.1] at hsym
      exact hsym
    have hy_eq : S.etaleProj z = p • S.frobEtaleInv (S.etaleProj a) := by
      have hpr := congrArg S.etaleProj (ha.trans hfz)
      have heI : S.etaleProj (S.connIncl (S.verschiebungConnInv (S.connRetract z))) = 0 :=
        LinearMap.congr_fun hS.2.1.2.2.2.1 _
      have heS : S.etaleProj (S.etaleSection (S.frobEtale (S.etaleProj z))) =
          S.frobEtale (S.etaleProj z) := LinearMap.congr_fun hS.2.1.2.1 _
      rw [map_smul, map_add, map_smul, heI, smul_zero, zero_add, heS] at hpr
      have hsym := congrArg S.frobEtaleInv hpr.symm
      rw [hS.2.2.1.2.2.2, map_smulₛₗ, show σ.symm.toRingHom p = p from hp_symm] at hsym
      exact hsym
    rw [Submodule.Quotient.mk_eq_zero, DieudonneModule.mem_pSubmodule_iff]
    refine ⟨S.connIncl (S.verschiebungConnInv (S.connRetract b)) +
      S.etaleSection (S.frobEtaleInv (S.etaleProj a)), ?_⟩
    rw [smul_add, ← S.connIncl.map_smul, ← S.etaleSection.map_smul, ← hx_eq, ← hy_eq, ← hz]

/-- Canonical product `OrdinarySlopeSplitting` on `D_et × D_conn` built from mutually inverse
semilinear pairs `(eF, eFInv)` on `D_et` and `(eV, eVInv)` on `D_conn`. -/
def OrdinarySlopeSplitting.ofProd {W : Type*} [CommRing W] (σ : W ≃+* W)
    (D_et D_conn : Type*) [AddCommGroup D_et] [Module W D_et]
    [AddCommGroup D_conn] [Module W D_conn]
    (eF : D_et →ₛₗ[σ.toRingHom] D_et) (eFInv : D_et →ₛₗ[σ.symm.toRingHom] D_et)
    (eV : D_conn →ₛₗ[σ.symm.toRingHom] D_conn) (eVInv : D_conn →ₛₗ[σ.toRingHom] D_conn) :
    OrdinarySlopeSplitting σ D_conn (D_et × D_conn) D_et where
  connIncl := LinearMap.inr W D_et D_conn
  etaleProj := LinearMap.fst W D_et D_conn
  connRetract := LinearMap.snd W D_et D_conn
  etaleSection := LinearMap.inl W D_et D_conn
  verschiebungConn := eV
  verschiebungConnInv := eVInv
  frobEtale := eF
  frobEtaleInv := eFInv

/-- Frobenius operator `(y, x) ↦ (eF y, p • eVInv x)` of the product ordinary splitting. -/
def prodOrdinaryFrob {W : Type*} [CommRing W] (σ : W ≃+* W) (p : W)
    {D_et D_conn : Type*} [AddCommGroup D_et] [Module W D_et]
    [AddCommGroup D_conn] [Module W D_conn]
    (eF : D_et →ₛₗ[σ.toRingHom] D_et) (eVInv : D_conn →ₛₗ[σ.toRingHom] D_conn) :
    (D_et × D_conn) →ₛₗ[σ.toRingHom] (D_et × D_conn) where
  toFun z := (eF z.1, p • eVInv z.2)
  map_add' z₁ z₂ := Prod.ext (map_add eF z₁.1 z₂.1) (by
    change p • eVInv (z₁.2 + z₂.2) = p • eVInv z₁.2 + p • eVInv z₂.2
    rw [map_add, smul_add])
  map_smul' r z := Prod.ext (eF.map_smulₛₗ r z.1) (by
    change p • eVInv (r • z.2) = σ r • (p • eVInv z.2)
    rw [eVInv.map_smulₛₗ]
    change p • (σ r • eVInv z.2) = σ r • (p • eVInv z.2)
    rw [smul_smul, smul_smul, mul_comm])

/-- Verschiebung operator `(y, x) ↦ (p • eFInv y, eV x)` of the product ordinary splitting. -/
def prodOrdinaryVerschiebung {W : Type*} [CommRing W] (σ : W ≃+* W) (p : W)
    {D_et D_conn : Type*} [AddCommGroup D_et] [Module W D_et]
    [AddCommGroup D_conn] [Module W D_conn]
    (eFInv : D_et →ₛₗ[σ.symm.toRingHom] D_et) (eV : D_conn →ₛₗ[σ.symm.toRingHom] D_conn) :
    (D_et × D_conn) →ₛₗ[σ.symm.toRingHom] (D_et × D_conn) where
  toFun z := (p • eFInv z.1, eV z.2)
  map_add' z₁ z₂ := Prod.ext (by
      change p • eFInv (z₁.1 + z₂.1) = p • eFInv z₁.1 + p • eFInv z₂.1
      rw [map_add, smul_add])
    (map_add eV z₁.2 z₂.2)
  map_smul' r z := Prod.ext
    (by
      change p • eFInv (r • z.1) = σ.symm r • (p • eFInv z.1)
      rw [eFInv.map_smulₛₗ]
      change p • (σ.symm r • eFInv z.1) = σ.symm r • (p • eFInv z.1)
      rw [smul_smul, smul_smul, mul_comm])
    (eV.map_smulₛₗ r z.2)

/-- `OrdinarySlopeSplitting.ofProd` satisfies `IsOrdinarySlopeSplitting` with respect to
`prodOrdinaryFrob` and `prodOrdinaryVerschiebung` whenever `σ p = p` and `(eF, eFInv)`,
`(eV, eVInv)` are two-sided inverses. -/
theorem isOrdinarySlopeSplitting_ofProd {W : Type*} [CommRing W] (σ : W ≃+* W) (p : W)
    {D_et D_conn : Type*} [AddCommGroup D_et] [Module W D_et]
    [AddCommGroup D_conn] [Module W D_conn]
    (eF : D_et →ₛₗ[σ.toRingHom] D_et) (eFInv : D_et →ₛₗ[σ.symm.toRingHom] D_et)
    (eV : D_conn →ₛₗ[σ.symm.toRingHom] D_conn) (eVInv : D_conn →ₛₗ[σ.toRingHom] D_conn)
    (heF : (∀ y, eF (eFInv y) = y) ∧ ∀ y, eFInv (eF y) = y)
    (heV : (∀ x, eV (eVInv x) = x) ∧ ∀ x, eVInv (eV x) = x)
    (hp : σ p = p) :
    IsOrdinarySlopeSplitting p
      (prodOrdinaryFrob σ p eF eVInv) (prodOrdinaryVerschiebung σ p eFInv eV)
      (OrdinarySlopeSplitting.ofProd σ D_et D_conn eF eFInv eV eVInv) := by
  refine ⟨hp, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨heV.1, heV.2, heF.1, heF.2⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · ext x
    rfl
  · ext y
    rfl
  · ext y
    rfl
  · ext x
    rfl
  · refine LinearMap.ext fun ⟨y, x⟩ ↦ Prod.ext ?_ ?_
    · simp [OrdinarySlopeSplitting.ofProd]
    · simp [OrdinarySlopeSplitting.ofProd]
  · intro x
    exact Prod.ext (by
      change p • eFInv 0 = 0
      rw [map_zero, smul_zero]) rfl
  · intro x
    exact Prod.ext ((map_zero eF).trans (smul_zero p).symm) rfl
  · intro y
    exact Prod.ext rfl (by
      change p • eVInv 0 = 0
      rw [map_zero, smul_zero])
  · intro y
    exact Prod.ext rfl ((map_zero eV).trans (smul_zero p).symm)

end OrdinarySlopeDecomposition

/-! ### 2. PEL endomorphism stability and polarized isotropic Lagrangian graphs -/

section PelAdmissibleLiftsAndPolarization

/-- PEL endomorphism action of a ring `O_B` by `R`-linear operators on the etale crystal summand
`W_R` and connected crystal summand `L_R`. -/
structure PelEndomorphismAction (R O_B W_R L_R : Type*)
    [CommRing R] [Ring O_B]
    [AddCommGroup W_R] [Module R W_R]
    [AddCommGroup L_R] [Module R L_R] where
  /-- Ring homomorphism `O_B →+* End_R(W_R)` giving the `O_B`-action on `D(G₀^{et}) ⊗ R`. -/
  actEtale : O_B →+* (W_R →ₗ[R] W_R)
  /-- Ring homomorphism `O_B →+* End_R(L_R)` giving the `O_B`-action on `D(G₀⁰) ⊗ R`. -/
  actConn : O_B →+* (L_R →ₗ[R] L_R)

/-- Diagonal `O_B`-endomorphism `(w, l) ↦ (actEtale b w, actConn b l)` on `W_R × L_R`. -/
def PelEndomorphismAction.diagMap {R O_B W_R L_R : Type*}
    [CommRing R] [Ring O_B]
    [AddCommGroup W_R] [Module R W_R]
    [AddCommGroup L_R] [Module R L_R]
    (P : PelEndomorphismAction R O_B W_R L_R) (b : O_B) :
    (W_R × L_R) →ₗ[R] (W_R × L_R) :=
  blockCrystalMap (P.actEtale b) 0 0 (P.actConn b)

/-- Simp evaluation of `PelEndomorphismAction.diagMap`. -/
@[scoped simp]
theorem PelEndomorphismAction.diagMap_apply {R O_B W_R L_R : Type*}
    [CommRing R] [Ring O_B]
    [AddCommGroup W_R] [Module R W_R]
    [AddCommGroup L_R] [Module R L_R]
    (P : PelEndomorphismAction R O_B W_R L_R) (b : O_B) (z : W_R × L_R) :
    P.diagMap b z = (P.actEtale b z.1, P.actConn b z.2) := by
  simp [PelEndomorphismAction.diagMap]

/-- PEL Grothendieck-Messing admissibility predicate: `Fil ⊆ W_R × L_R` is admissible over `T` and
invariant under `P.diagMap b` for all `b : O_B`. -/
def IsPelAdmissibleLift {R k O_B W_R L_R : Type*}
    [CommRing R] [CommRing k] [Ring O_B]
    [AddCommGroup W_R] [Module R W_R]
    [AddCommGroup L_R] [Module R L_R]
    (T : DividedPowerThickening R k)
    (P : PelEndomorphismAction R O_B W_R L_R)
    (Fil : Submodule R (W_R × L_R)) : Prop :=
  IsAdmissibleFiltration T Fil ∧ ∀ b : O_B, Submodule.map (P.diagMap b) Fil ≤ Fil

/-- Definitional unfolding of `IsPelAdmissibleLift`. -/
theorem isPelAdmissibleLift_def {R k O_B W_R L_R : Type*}
    [CommRing R] [CommRing k] [Ring O_B]
    [AddCommGroup W_R] [Module R W_R]
    [AddCommGroup L_R] [Module R L_R]
    (T : DividedPowerThickening R k)
    (P : PelEndomorphismAction R O_B W_R L_R)
    (Fil : Submodule R (W_R × L_R)) :
    IsPelAdmissibleLift T P Fil =
      (IsAdmissibleFiltration T Fil ∧ ∀ b : O_B, Submodule.map (P.diagMap b) Fil ≤ Fil) := rfl

/-- Simp characterization of `IsPelAdmissibleLift`. -/
@[scoped simp]
theorem isPelAdmissibleLift_iff {R k O_B W_R L_R : Type*}
    [CommRing R] [CommRing k] [Ring O_B]
    [AddCommGroup W_R] [Module R W_R]
    [AddCommGroup L_R] [Module R L_R]
    {T : DividedPowerThickening R k}
    {P : PelEndomorphismAction R O_B W_R L_R}
    {Fil : Submodule R (W_R × L_R)} :
    IsPelAdmissibleLift T P Fil ↔
      IsAdmissibleFiltration T Fil ∧ ∀ b : O_B, Submodule.map (P.diagMap b) Fil ≤ Fil :=
  Iff.rfl

/-- Commutator map `φ ↦ actConn b ∘ φ - φ ∘ actEtale b` as an `R`-linear endomorphism of
`W_R →ₗ[R] L_R`. -/
def PelEndomorphismAction.intertwiningDefect {R O_B W_R L_R : Type*}
    [CommRing R] [Ring O_B]
    [AddCommGroup W_R] [Module R W_R]
    [AddCommGroup L_R] [Module R L_R]
    (P : PelEndomorphismAction R O_B W_R L_R) (b : O_B) :
    (W_R →ₗ[R] L_R) →ₗ[R] (W_R →ₗ[R] L_R) where
  toFun φ := (P.actConn b).comp φ - φ.comp (P.actEtale b)
  map_add' φ₁ φ₂ := by
    ext w
    simp [sub_add_sub_comm]
  map_smul' r φ := by
    ext w
    simp [smul_sub]

/-- The `R`-submodule `Hom_{O_B}(W_R, I • L_R) ⊆ W_R →ₗ[R] L_R` of `O_B`-equivariant `I`-valued
tangent operators. -/
def pelTangentSubmodule {R O_B W_R L_R : Type*}
    [CommRing R] [Ring O_B]
    [AddCommGroup W_R] [Module R W_R]
    [AddCommGroup L_R] [Module R L_R]
    (I : Ideal R) (P : PelEndomorphismAction R O_B W_R L_R) :
    Submodule R (W_R →ₗ[R] L_R) :=
  idealTangentSubmodule I W_R L_R ⊓ ⨅ b : O_B, LinearMap.ker (P.intertwiningDefect b)

/-- Simp membership characterization for `pelTangentSubmodule`. -/
@[scoped simp]
theorem mem_pelTangentSubmodule_iff {R O_B W_R L_R : Type*}
    [CommRing R] [Ring O_B]
    [AddCommGroup W_R] [Module R W_R]
    [AddCommGroup L_R] [Module R L_R]
    {I : Ideal R} {P : PelEndomorphismAction R O_B W_R L_R}
    {φ : W_R →ₗ[R] L_R} :
    φ ∈ pelTangentSubmodule I P ↔
      φ ∈ idealTangentSubmodule I W_R L_R ∧
        ∀ b : O_B, (P.actConn b).comp φ = φ.comp (P.actEtale b) := by
  simp [pelTangentSubmodule, PelEndomorphismAction.intertwiningDefect, sub_eq_zero]

/-- For any `φ ∈ idealTangentSubmodule T.pdIdeal W_R L_R`, `LinearMap.graph φ` satisfies
`IsPelAdmissibleLift T P` if and only if `φ ∈ pelTangentSubmodule T.pdIdeal P`. -/
theorem isPelAdmissibleLift_graph_iff {R k O_B W_R L_R : Type*}
    [CommRing R] [CommRing k] [Ring O_B]
    [AddCommGroup W_R] [Module R W_R]
    [AddCommGroup L_R] [Module R L_R]
    (T : DividedPowerThickening R k)
    (P : PelEndomorphismAction R O_B W_R L_R)
    {φ : W_R →ₗ[R] L_R} (hφ : φ ∈ idealTangentSubmodule T.pdIdeal W_R L_R) :
    IsPelAdmissibleLift T P (LinearMap.graph φ) ↔ φ ∈ pelTangentSubmodule T.pdIdeal P := by
  rw [isPelAdmissibleLift_iff, mem_pelTangentSubmodule_iff]
  refine ⟨fun h ↦ ⟨hφ, fun b ↦ ?_⟩, fun h ↦ ⟨isAdmissibleFiltration_graph T h.1, fun b ↦ ?_⟩⟩
  · exact (map_graph_le_graph_of_diagonal_iff (P.actEtale b) (P.actConn b) φ φ).mp (h.2 b)
  · exact (map_graph_le_graph_of_diagonal_iff (P.actEtale b) (P.actConn b) φ φ).mpr (h.2 b)

/-- **PEL Equivariant Grothendieck-Messing Equivalence** (Katz 1981, §3.6, and Messing 1972,
Ch. V): over a PD-nilpotent thickening `T : R →+* k`, `φ ↦ LinearMap.graph φ` restricts to a
bijection between `pelTangentSubmodule T.pdIdeal P` (`Hom_{O_B}(D(G₀^{et}), D(G₀⁰)) ⊗ m_R`) and
`O_B`-stable Grothendieck-Messing admissible Hodge filtrations. -/
noncomputable def pelGrothendieckMessingEquiv {R k O_B W_R L_R : Type*}
    [CommRing R] [CommRing k] [Ring O_B]
    [AddCommGroup W_R] [Module R W_R] [Module.Finite R W_R] [Module.Projective R W_R]
    [AddCommGroup L_R] [Module R L_R] [Module.Finite R L_R]
    (T : DividedPowerThickening R k) {N : ℕ} (hN : IsPDNilpotent T.dpowStruct N)
    (P : PelEndomorphismAction R O_B W_R L_R) :
    pelTangentSubmodule T.pdIdeal P ≃
      {Fil : Submodule R (W_R × L_R) // IsPelAdmissibleLift T P Fil} where
  toFun φ :=
    ⟨LinearMap.graph φ.1,
      (isPelAdmissibleLift_graph_iff T P (mem_pelTangentSubmodule_iff.mp φ.2).1).mpr φ.2⟩
  invFun Fil :=
    let base := (grothendieckMessingEquiv T hN W_R L_R).symm ⟨Fil.1, Fil.2.1⟩
    ⟨base.1, by
      have hgr : LinearMap.graph base.1 = Fil.1 :=
        congrArg Subtype.val ((grothendieckMessingEquiv T hN W_R L_R).apply_symm_apply
          ⟨Fil.1, Fil.2.1⟩)
      exact (isPelAdmissibleLift_graph_iff T P base.2).mp (hgr ▸ Fil.2)⟩
  left_inv φ := by
    apply Subtype.ext
    change ((grothendieckMessingEquiv T hN W_R L_R).symm
      (grothendieckMessingEquiv T hN W_R L_R ⟨φ.1, (mem_pelTangentSubmodule_iff.mp φ.2).1⟩)).1 = φ.1
    exact congrArg Subtype.val ((grothendieckMessingEquiv T hN W_R L_R).symm_apply_apply _)
  right_inv Fil := by
    apply Subtype.ext
    change ((grothendieckMessingEquiv T hN W_R L_R)
      ((grothendieckMessingEquiv T hN W_R L_R).symm ⟨Fil.1, Fil.2.1⟩)).1 = Fil.1
    exact congrArg Subtype.val ((grothendieckMessingEquiv T hN W_R L_R).apply_symm_apply _)

/-- Forward coercion of `pelGrothendieckMessingEquiv` sends `φ` to `LinearMap.graph φ.1`. -/
@[scoped simp]
theorem pelGrothendieckMessingEquiv_apply_coe {R k O_B W_R L_R : Type*}
    [CommRing R] [CommRing k] [Ring O_B]
    [AddCommGroup W_R] [Module R W_R] [Module.Finite R W_R] [Module.Projective R W_R]
    [AddCommGroup L_R] [Module R L_R] [Module.Finite R L_R]
    (T : DividedPowerThickening R k) {N : ℕ} (hN : IsPDNilpotent T.dpowStruct N)
    (P : PelEndomorphismAction R O_B W_R L_R)
    (φ : pelTangentSubmodule T.pdIdeal P) :
    ((pelGrothendieckMessingEquiv T hN P φ :
        {Fil : Submodule R (W_R × L_R) // IsPelAdmissibleLift T P Fil}) :
        Submodule R (W_R × L_R)) =
      LinearMap.graph φ.1 := rfl

/-- Standard alternating PEL symplectic form `Ψ((w₁, l₁), (w₂, l₂)) = pair w₁ l₂ - pair w₂ l₁`
on `W_R × L_R` induced by a duality pairing `pair : W_R →ₗ[R] L_R →ₗ[R] R`. -/
def pelSymplecticForm {R W_R L_R : Type*} [CommRing R]
    [AddCommGroup W_R] [Module R W_R] [AddCommGroup L_R] [Module R L_R]
    (pair : W_R →ₗ[R] L_R →ₗ[R] R) :
    LinearMap.BilinForm R (W_R × L_R) :=
  LinearMap.mk₂ R (fun z₁ z₂ ↦ pair z₁.1 z₂.2 - pair z₂.1 z₁.2)
    (fun z₁ z₂ w ↦ by
      simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]
      ring)
    (fun r z w ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring)
    (fun z w₁ w₂ ↦ by
      simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]
      ring)
    (fun r z w ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring)

/-- Simp evaluation of `pelSymplecticForm`. -/
@[scoped simp]
theorem pelSymplecticForm_apply {R W_R L_R : Type*} [CommRing R]
    [AddCommGroup W_R] [Module R W_R] [AddCommGroup L_R] [Module R L_R]
    (pair : W_R →ₗ[R] L_R →ₗ[R] R) (z₁ z₂ : W_R × L_R) :
    pelSymplecticForm pair z₁ z₂ = pair z₁.1 z₂.2 - pair z₂.1 z₁.2 := rfl

/-- `pelSymplecticForm pair` is alternating (`Ψ z z = 0` for all `z`). -/
theorem isAlt_pelSymplecticForm {R W_R L_R : Type*} [CommRing R]
    [AddCommGroup W_R] [Module R W_R] [AddCommGroup L_R] [Module R L_R]
    (pair : W_R →ₗ[R] L_R →ₗ[R] R) :
    (pelSymplecticForm pair).IsAlt := fun z ↦ sub_self (pair z.1 z.2)

/-- Predicate asserting that an `R`-submodule `U ⊆ M` is isotropic for a bilinear form `Ψ`. -/
def IsIsotropicSubmodule {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (Ψ : LinearMap.BilinForm R M) (U : Submodule R M) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, Ψ x y = 0

/-- Definitional unfolding of `IsIsotropicSubmodule`. -/
theorem isIsotropicSubmodule_def {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (Ψ : LinearMap.BilinForm R M) (U : Submodule R M) :
    IsIsotropicSubmodule Ψ U = (∀ x ∈ U, ∀ y ∈ U, Ψ x y = 0) := rfl

/-- Symmetry / self-adjointness predicate `pair w₁ (φ w₂) = pair w₂ (φ w₁)` for an operator
`φ : W_R →ₗ[R] L_R` relative to `pair`. -/
def IsSelfAdjointOperator {R W_R L_R : Type*} [CommRing R]
    [AddCommGroup W_R] [Module R W_R] [AddCommGroup L_R] [Module R L_R]
    (pair : W_R →ₗ[R] L_R →ₗ[R] R) (φ : W_R →ₗ[R] L_R) : Prop :=
  ∀ w₁ w₂ : W_R, pair w₁ (φ w₂) = pair w₂ (φ w₁)

/-- Definitional unfolding of `IsSelfAdjointOperator`. -/
theorem isSelfAdjointOperator_def {R W_R L_R : Type*} [CommRing R]
    [AddCommGroup W_R] [Module R W_R] [AddCommGroup L_R] [Module R L_R]
    (pair : W_R →ₗ[R] L_R →ₗ[R] R) (φ : W_R →ₗ[R] L_R) :
    IsSelfAdjointOperator pair φ = (∀ w₁ w₂ : W_R, pair w₁ (φ w₂) = pair w₂ (φ w₁)) := rfl

/-- **Polarized Graph Isotropy Criterion** (Katz 1981, §3.7): `LinearMap.graph φ` is isotropic
with respect to `pelSymplecticForm pair` if and only if `φ` satisfies `IsSelfAdjointOperator`. -/
theorem isIsotropicSubmodule_graph_iff_selfAdjoint {R W_R L_R : Type*} [CommRing R]
    [AddCommGroup W_R] [Module R W_R] [AddCommGroup L_R] [Module R L_R]
    (pair : W_R →ₗ[R] L_R →ₗ[R] R) (φ : W_R →ₗ[R] L_R) :
    IsIsotropicSubmodule (pelSymplecticForm pair) (LinearMap.graph φ) ↔
      IsSelfAdjointOperator pair φ := by
  refine ⟨fun hiso w₁ w₂ ↦ ?_, fun hsym ⟨w₁, l₁⟩ h₁ ⟨w₂, l₂⟩ h₂ ↦ ?_⟩
  · have hmem₁ : (w₁, φ w₁) ∈ LinearMap.graph φ := (LinearMap.mem_graph_iff φ _).mpr rfl
    have hmem₂ : (w₂, φ w₂) ∈ LinearMap.graph φ := (LinearMap.mem_graph_iff φ _).mpr rfl
    exact sub_eq_zero.mp (hiso (w₁, φ w₁) hmem₁ (w₂, φ w₂) hmem₂)
  · have hl₁ : l₁ = φ w₁ := (LinearMap.mem_graph_iff φ _).mp h₁
    have hl₂ : l₂ = φ w₂ := (LinearMap.mem_graph_iff φ _).mp h₂
    rw [pelSymplecticForm_apply, hl₁, hl₂, hsym w₁ w₂, sub_self]

/-- Rosati-involution Hermitian compatibility: if `starOp : O_B → O_B` is adjoint under `pair`,
every `O_B`-equivariant tangent operator `φ ∈ pelTangentSubmodule I P` satisfies
`pair (P.actEtale b w₁) (φ w₂) = pair w₁ (φ (P.actEtale (starOp b) w₂))`. -/
theorem hermitian_pair_of_rosati {R O_B W_R L_R : Type*}
    [CommRing R] [Ring O_B]
    [AddCommGroup W_R] [Module R W_R] [AddCommGroup L_R] [Module R L_R]
    {I : Ideal R} (P : PelEndomorphismAction R O_B W_R L_R)
    (pair : W_R →ₗ[R] L_R →ₗ[R] R) (starOp : O_B → O_B)
    (hros : ∀ (b : O_B) (w : W_R) (l : L_R),
      pair (P.actEtale b w) l = pair w (P.actConn (starOp b) l))
    {φ : W_R →ₗ[R] L_R} (hφ : φ ∈ pelTangentSubmodule I P)
    (b : O_B) (w₁ w₂ : W_R) :
    pair (P.actEtale b w₁) (φ w₂) = pair w₁ (φ (P.actEtale (starOp b) w₂)) := by
  have heq := LinearMap.congr_fun ((mem_pelTangentSubmodule_iff.mp hφ).2 (starOp b)) w₂
  rw [hros b w₁ (φ w₂)]
  exact congrArg (pair w₁) heq

end PelAdmissibleLiftsAndPolarization

/-! ### 3. Nilpotent divided-power exponential and Katz's Serre-Tate coordinate `q_G` -/

section SerreTateFormalTorusCoordinates

/-- Truncated divided-power exponential `exp_γ(x) = ∑_{n=0}^{N-1} γ_n(x)` associated to a
divided-power structure `hI` at cutoff `N`. -/
def pdExp {R : Type*} [CommRing R] {I : Ideal R}
    (hI : DividedPowers I) (N : ℕ) (x : R) : R :=
  ∑ n ∈ Finset.range N, hI.dpow n x

/-- Definitional unfolding of `pdExp`. -/
theorem pdExp_def {R : Type*} [CommRing R] {I : Ideal R}
    (hI : DividedPowers I) (N : ℕ) (x : R) :
    pdExp hI N x = ∑ n ∈ Finset.range N, hI.dpow n x := rfl

/-- At `x = 0`, `pdExp hI N 0 = 1` whenever `1 ≤ N`. -/
@[scoped simp]
theorem pdExp_zero {R : Type*} [CommRing R] {I : Ideal R}
    (hI : DividedPowers I) {N : ℕ} (hN : 1 ≤ N) :
    pdExp hI N 0 = 1 := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hN) with ⟨k, rfl⟩
  rw [pdExp_def, Finset.sum_range_succ', hI.dpow_zero I.zero_mem]
  have htail : ∑ i ∈ Finset.range k, hI.dpow (i + 1) 0 = 0 :=
    Finset.sum_eq_zero fun i _ ↦ hI.dpow_eval_zero (Nat.succ_ne_zero i)
  rw [htail, zero_add]

/-- **Divided-Power Exponential Addition Law**: under `IsPDNilpotent hI N`, `pdExp hI N` converts
addition in `I` into multiplication in `R`. -/
theorem pdExp_add {R : Type*} [CommRing R] {I : Ideal R}
    {hI : DividedPowers I} {N : ℕ} (hN : IsPDNilpotent hI N)
    {x y : R} (hx : x ∈ I) (hy : y ∈ I) :
    pdExp hI N (x + y) = pdExp hI N x * pdExp hI N y := by
  rw [pdExp_def, pdExp_def, pdExp_def, Finset.sum_mul_sum, ← Finset.sum_product']
  have hprod_split := Finset.sum_filter_add_sum_filter_not
    (Finset.range N ×ˢ Finset.range N) (fun p : ℕ × ℕ ↦ p.1 + p.2 < N)
    (fun p : ℕ × ℕ ↦ hI.dpow p.1 x * hI.dpow p.2 y)
  have hhigh :
      ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p : ℕ × ℕ ↦ ¬ p.1 + p.2 < N),
        hI.dpow p.1 x * hI.dpow p.2 y = 0 := by
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [Finset.mem_filter] at hp
    exact hN.2.2 x hx y hy p.1 p.2 (Nat.le_of_not_lt hp.2)
  rw [← hprod_split, hhigh, add_zero]
  have hset :
      (Finset.range N).biUnion Finset.antidiagonal =
        (Finset.range N ×ˢ Finset.range N).filter (fun p : ℕ × ℕ ↦ p.1 + p.2 < N) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_antidiagonal,
      Finset.mem_filter, Finset.mem_product]
    refine ⟨fun ⟨n, hn, hij⟩ ↦ ?_, fun ⟨_, hij⟩ ↦ ⟨i + j, hij, rfl⟩⟩
    rw [← hij] at hn
    exact ⟨⟨by omega, by omega⟩, hn⟩
  have hdisj : Set.PairwiseDisjoint (Finset.range N : Set ℕ) Finset.antidiagonal := by
    intro m _ n _ hmn
    refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ hmn ?_
    rw [← Finset.mem_antidiagonal.mp hp₁, Finset.mem_antidiagonal.mp hp₂]
  rw [← hset, Finset.sum_biUnion hdisj]
  exact Finset.sum_congr rfl fun n _ ↦ hI.dpow_add hx hy

/-- Multiplicative unit `exp_γ(x) ∈ Rˣ` attached to `x ∈ I` under `IsPDNilpotent hI N`. -/
def pdExpUnit {R : Type*} [CommRing R] {I : Ideal R}
    (hI : DividedPowers I) {N : ℕ} (hN : IsPDNilpotent hI N)
    {x : R} (hx : x ∈ I) : Rˣ where
  val := pdExp hI N x
  inv := pdExp hI N (-x)
  val_inv := by
    rw [← pdExp_add hN hx (I.neg_mem hx), add_neg_cancel, pdExp_zero hI hN.1]
  inv_val := by
    rw [← pdExp_add hN (I.neg_mem hx) hx, neg_add_cancel, pdExp_zero hI hN.1]

/-- Coercion of `pdExpUnit` to `R` equals `pdExp hI N x`. -/
@[scoped simp]
theorem coe_pdExpUnit {R : Type*} [CommRing R] {I : Ideal R}
    (hI : DividedPowers I) {N : ℕ} (hN : IsPDNilpotent hI N)
    {x : R} (hx : x ∈ I) :
    ((pdExpUnit hI hN hx : Rˣ) : R) = pdExp hI N x := rfl

/-- At `x = 0`, `pdExpUnit` evaluates to `1 : Rˣ`. -/
@[scoped simp]
theorem pdExpUnit_zero {R : Type*} [CommRing R] {I : Ideal R}
    (hI : DividedPowers I) {N : ℕ} (hN : IsPDNilpotent hI N) :
    pdExpUnit hI hN I.zero_mem = 1 := by
  ext
  exact pdExp_zero hI hN.1

/-- Group-homomorphism law `pdExpUnit (x + y) = pdExpUnit x * pdExpUnit y` in `Rˣ`. -/
theorem pdExpUnit_add {R : Type*} [CommRing R] {I : Ideal R}
    (hI : DividedPowers I) {N : ℕ} (hN : IsPDNilpotent hI N)
    {x y : R} (hx : x ∈ I) (hy : y ∈ I) :
    pdExpUnit hI hN (I.add_mem hx hy) = pdExpUnit hI hN hx * pdExpUnit hI hN hy := by
  ext
  exact pdExp_add hN hx hy

/-- For cutoff `N = 2` and `x ∈ I`, `pdExp hI 2 x = 1 + x`. -/
@[scoped simp]
theorem pdExp_two_of_mem {R : Type*} [CommRing R] {I : Ideal R}
    (hI : DividedPowers I) {x : R} (hx : x ∈ I) :
    pdExp hI 2 x = 1 + x := by
  rw [pdExp_def, Finset.sum_range_succ, Finset.sum_range_one, hI.dpow_zero hx, hI.dpow_one hx]

/-- Truncated quadratic logarithm `log_2(u) = (u - 1) - 2⁻¹ * (u - 1) ^ 2` inverting `pdExp` on
cube-zero ideals `I ^ 3 = 0` when `2` is invertible. -/
noncomputable def pdQuadLog {R : Type*} [CommRing R] (u : R) : R :=
  (u - 1) - Ring.inverse (2 : R) * (u - 1) ^ 2

/-- On any cube-zero ideal `I ^ 3 = 0` with `IsUnit (2 : R)`, `pdQuadLog` is a left inverse to
`pdExp (OfInvertibleFactorial.dividedPowers ...) 3` on `I`. -/
theorem pdQuadLog_pdExp_of_cubeZero {R : Type*} [CommRing R] {I : Ideal R}
    (h2 : IsUnit ((3 - 1).factorial : R)) (hI3 : I ^ 3 = 0)
    [DecidablePred (fun x ↦ x ∈ I)] {x : R} (hx : x ∈ I) :
    pdQuadLog (pdExp (DividedPowers.OfInvertibleFactorial.dividedPowers h2 hI3) 3 x) = x := by
  set hI := DividedPowers.OfInvertibleFactorial.dividedPowers h2 hI3
  have hexp : pdExp hI 3 x = 1 + x + Ring.inverse (2 : R) * x ^ 2 := by
    rw [pdExp_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      hI.dpow_zero hx, hI.dpow_one hx]
    change 1 + x + (DividedPowers.OfInvertibleFactorial.dividedPowers h2 hI3).dpow 2 x =
      1 + x + Ring.inverse (2 : R) * x ^ 2
    rw [DividedPowers.OfInvertibleFactorial.dpow_apply, ite_eq_left hx]
    rfl
  have hx3 : x ^ 3 = 0 := Ideal.pow_eq_zero_of_mem hI3 le_rfl hx
  have hx4 : x ^ 4 = 0 := Ideal.pow_eq_zero_of_mem hI3 (by decide) hx
  rw [hexp, pdQuadLog]
  set c := Ring.inverse (2 : R)
  calc
    (1 + x + c * x ^ 2 - 1) - c * (1 + x + c * x ^ 2 - 1) ^ 2 =
        x - 2 * c ^ 2 * x ^ 3 - c ^ 3 * x ^ 4 := by ring
    _ = x := by rw [hx3, hx4, mul_zero, mul_zero, sub_zero, sub_zero]

/-- Connected-duality bilinear pairing `L_dual →ₗ[R] L_R →ₗ[R] R` used by Katz's Serre-Tate
coordinate construction to pair `T_p((G₀⁰)^∨)_R` against `Lie(G₀⁰)_R = D(G₀⁰) ⊗ R`. -/
structure SerreTatePairing (R : Type*) [CommRing R] (W_R L_R L_dual : Type*)
    [AddCommGroup W_R] [Module R W_R] [AddCommGroup L_R] [Module R L_R]
    [AddCommGroup L_dual] [Module R L_dual] where
  /-- Bilinear duality pairing `⟨χ, l⟩_conn : L_dual →ₗ[R] L_R →ₗ[R] R`. -/
  connPairing : L_dual →ₗ[R] L_R →ₗ[R] R
/-- Pairing any `χ : L_dual` against `φ.1 w` for `φ : idealTangentSubmodule I W_R L_R` lands inside
the ideal `I`. -/
theorem connPairing_mem_ideal {R : Type*} [CommRing R] {I : Ideal R} {W_R L_R L_dual : Type*}
    [AddCommGroup W_R] [Module R W_R] [AddCommGroup L_R] [Module R L_R]
    [AddCommGroup L_dual] [Module R L_dual] (S : SerreTatePairing R W_R L_R L_dual)
    (φ : idealTangentSubmodule I W_R L_R) (χ : L_dual) (w : W_R) :
    S.connPairing χ (φ.1 w) ∈ I := by
  have hmem : φ.1 w ∈ (I • ⊤ : Submodule R L_R) := (mem_idealTangentSubmodule_iff.mp φ.2) w
  refine Submodule.smul_induction_on hmem ?_ ?_
  · intro r hr l _
    rw [map_smul, smul_eq_mul]
    exact I.mul_mem_right (S.connPairing χ l) hr
  · intro l₁ l₂ hl₁ hl₂
    rw [map_add]
    exact I.add_mem hl₁ hl₂
/-- **Katz's Bilinear Serre-Tate Formal-Torus Coordinate** `q_G(φ)(w, χ) = exp_γ(⟨χ, φ(w)⟩) ∈ Rˣ`
over a PD-nilpotent thickening `T : R →+* k` (Katz 1981, Thm. 3.3.1 & Thm. 4.3.1). -/
def serreTateCoord {R k : Type*} [CommRing R] [CommRing k]
    (T : DividedPowerThickening R k) {N : ℕ} (hN : IsPDNilpotent T.dpowStruct N)
    {W_R L_R L_dual : Type*} [AddCommGroup W_R] [Module R W_R] [AddCommGroup L_R] [Module R L_R]
    [AddCommGroup L_dual] [Module R L_dual] (S : SerreTatePairing R W_R L_R L_dual)
    (φ : idealTangentSubmodule T.pdIdeal W_R L_R) (w : W_R) (χ : L_dual) : Rˣ :=
  pdExpUnit T.dpowStruct hN (connPairing_mem_ideal S φ χ w)
/-- Coercion of `serreTateCoord` to `R` equals `pdExp T.dpowStruct N (S.connPairing χ (φ.1 w))`. -/
@[scoped simp]
theorem coe_serreTateCoord {R k : Type*} [CommRing R] [CommRing k]
    (T : DividedPowerThickening R k) {N : ℕ} (hN : IsPDNilpotent T.dpowStruct N)
    {W_R L_R L_dual : Type*} [AddCommGroup W_R] [Module R W_R] [AddCommGroup L_R] [Module R L_R]
    [AddCommGroup L_dual] [Module R L_dual] (S : SerreTatePairing R W_R L_R L_dual)
    (φ : idealTangentSubmodule T.pdIdeal W_R L_R) (w : W_R) (χ : L_dual) :
    ((serreTateCoord T hN S φ w χ : Rˣ) : R) =
      pdExp T.dpowStruct N (S.connPairing χ (φ.1 w)) := rfl
/-- At `φ = 0` (the canonical split lifting `G₀ ×_k R`), `serreTateCoord` is identically `1`. -/
@[scoped simp]
theorem serreTateCoord_zero {R k : Type*} [CommRing R] [CommRing k]
    (T : DividedPowerThickening R k) {N : ℕ} (hN : IsPDNilpotent T.dpowStruct N)
    {W_R L_R L_dual : Type*} [AddCommGroup W_R] [Module R W_R] [AddCommGroup L_R] [Module R L_R]
    [AddCommGroup L_dual] [Module R L_dual] (S : SerreTatePairing R W_R L_R L_dual)
    (w : W_R) (χ : L_dual) :
    serreTateCoord T hN S 0 w χ = 1 := by
  ext
  simp [pdExp_zero T.dpowStruct hN.1]
/-- Bimultiplicativity of `serreTateCoord` in the first variable `w ∈ W_R`. -/
theorem serreTateCoord_add_left {R k : Type*} [CommRing R] [CommRing k]
    (T : DividedPowerThickening R k) {N : ℕ} (hN : IsPDNilpotent T.dpowStruct N)
    {W_R L_R L_dual : Type*} [AddCommGroup W_R] [Module R W_R] [AddCommGroup L_R] [Module R L_R]
    [AddCommGroup L_dual] [Module R L_dual] (S : SerreTatePairing R W_R L_R L_dual)
    (φ : idealTangentSubmodule T.pdIdeal W_R L_R) (w₁ w₂ : W_R) (χ : L_dual) :
    serreTateCoord T hN S φ (w₁ + w₂) χ =
      serreTateCoord T hN S φ w₁ χ * serreTateCoord T hN S φ w₂ χ := by
  ext
  simp only [Units.val_mul, coe_serreTateCoord, map_add]
  exact pdExp_add hN (connPairing_mem_ideal S φ χ w₁) (connPairing_mem_ideal S φ χ w₂)
/-- Bimultiplicativity of `serreTateCoord` in the second variable `χ ∈ L_dual`. -/
theorem serreTateCoord_add_right {R k : Type*} [CommRing R] [CommRing k]
    (T : DividedPowerThickening R k) {N : ℕ} (hN : IsPDNilpotent T.dpowStruct N)
    {W_R L_R L_dual : Type*} [AddCommGroup W_R] [Module R W_R] [AddCommGroup L_R] [Module R L_R]
    [AddCommGroup L_dual] [Module R L_dual] (S : SerreTatePairing R W_R L_R L_dual)
    (φ : idealTangentSubmodule T.pdIdeal W_R L_R) (w : W_R) (χ₁ χ₂ : L_dual) :
    serreTateCoord T hN S φ w (χ₁ + χ₂) =
      serreTateCoord T hN S φ w χ₁ * serreTateCoord T hN S φ w χ₂ := by
  ext
  simp only [Units.val_mul, coe_serreTateCoord, map_add, LinearMap.add_apply]
  exact pdExp_add hN (connPairing_mem_ideal S φ χ₁ w) (connPairing_mem_ideal S φ χ₂ w)
/-- **Katz's Baer-Sum Moduli Theorem** (Katz 1981, Thm. 4.3.1): addition of Grothendieck-Messing
tangent operators `φ₁ + φ₂` corresponds to pointwise multiplication of Serre-Tate coordinates
`q_G(φ₁ + φ₂) = q_G(φ₁) * q_G(φ₂)`. -/
theorem serreTateCoord_operator_add {R k : Type*} [CommRing R] [CommRing k]
    (T : DividedPowerThickening R k) {N : ℕ} (hN : IsPDNilpotent T.dpowStruct N)
    {W_R L_R L_dual : Type*} [AddCommGroup W_R] [Module R W_R] [AddCommGroup L_R] [Module R L_R]
    [AddCommGroup L_dual] [Module R L_dual] (S : SerreTatePairing R W_R L_R L_dual)
    (φ₁ φ₂ : idealTangentSubmodule T.pdIdeal W_R L_R) (w : W_R) (χ : L_dual) :
    serreTateCoord T hN S (φ₁ + φ₂) w χ =
      serreTateCoord T hN S φ₁ w χ * serreTateCoord T hN S φ₂ w χ := by
  ext
  simp only [Units.val_mul, coe_serreTateCoord, Submodule.coe_add, LinearMap.add_apply, map_add]
  exact pdExp_add hN (connPairing_mem_ideal S φ₁ χ w) (connPairing_mem_ideal S φ₂ χ w)

/-- Faithfulness of `serreTateCoord`: when `pdExp` is injective on `T.pdIdeal` and `S.connPairing`
separates points of `L_R`, `serreTateCoord` is injective on `idealTangentSubmodule`. -/
theorem serreTateCoord_injective {R k : Type*} [CommRing R] [CommRing k]
    (T : DividedPowerThickening R k) {N : ℕ} (hN : IsPDNilpotent T.dpowStruct N)
    (hexp_inj : ∀ ⦃x y : R⦄, x ∈ T.pdIdeal → y ∈ T.pdIdeal →
      pdExp T.dpowStruct N x = pdExp T.dpowStruct N y → x = y)
    {W_R L_R L_dual : Type*}
    [AddCommGroup W_R] [Module R W_R]
    [AddCommGroup L_R] [Module R L_R]
    [AddCommGroup L_dual] [Module R L_dual]
    (S : SerreTatePairing R W_R L_R L_dual)
    (hsep : ∀ l : L_R, (∀ χ : L_dual, S.connPairing χ l = 0) → l = 0) :
    Function.Injective (serreTateCoord T hN S) := by
  intro φ₁ φ₂ hq
  apply Subtype.ext
  ext w
  apply sub_eq_zero.mp
  refine hsep (φ₁.1 w - φ₂.1 w) fun χ ↦ ?_
  rw [map_sub, sub_eq_zero]
  have hval : ((serreTateCoord T hN S φ₁ w χ : Rˣ) : R) =
      ((serreTateCoord T hN S φ₂ w χ : Rˣ) : R) :=
    congrArg Units.val (congrFun (congrFun hq w) χ)
  exact hexp_inj (connPairing_mem_ideal S φ₁ χ w) (connPairing_mem_ideal S φ₂ χ w) hval

/-- **Serre-Tate Polarization Symmetry Theorem** (Katz 1981, Thm. 3.7.1 & Cor. 4.3.3): when
`pdExp` is injective on `T.pdIdeal`, a tangent operator `φ` has symmetric Serre-Tate coordinates
`q_G(φ)(w₁, w₂) = q_G(φ)(w₂, w₁)` if and only if its Grothendieck-Messing graph `LinearMap.graph φ`
is isotropic for `pelSymplecticForm S.connPairing`. -/
theorem serreTateCoord_symm_iff_isotropic {R k : Type*} [CommRing R] [CommRing k]
    (T : DividedPowerThickening R k) {N : ℕ} (hN : IsPDNilpotent T.dpowStruct N)
    (hexp_inj : ∀ ⦃x y : R⦄, x ∈ T.pdIdeal → y ∈ T.pdIdeal →
      pdExp T.dpowStruct N x = pdExp T.dpowStruct N y → x = y)
    {W_R L_R : Type*} [AddCommGroup W_R] [Module R W_R]
    [AddCommGroup L_R] [Module R L_R]
    (S : SerreTatePairing R W_R L_R W_R)
    (φ : idealTangentSubmodule T.pdIdeal W_R L_R) :
    (∀ w₁ w₂ : W_R, serreTateCoord T hN S φ w₁ w₂ = serreTateCoord T hN S φ w₂ w₁) ↔
      IsIsotropicSubmodule (pelSymplecticForm S.connPairing) (LinearMap.graph φ.1) := by
  rw [isIsotropicSubmodule_graph_iff_selfAdjoint, isSelfAdjointOperator_def]
  refine ⟨fun hsym w₁ w₂ ↦ ?_, fun hself w₁ w₂ ↦ ?_⟩
  · have hval : ((serreTateCoord T hN S φ w₁ w₂ : Rˣ) : R) =
        ((serreTateCoord T hN S φ w₂ w₁ : Rˣ) : R) :=
      congrArg Units.val (hsym w₁ w₂)
    exact (hexp_inj (connPairing_mem_ideal S φ w₂ w₁) (connPairing_mem_ideal S φ w₁ w₂) hval).symm
  · ext
    simp only [coe_serreTateCoord]
    rw [hself w₁ w₂]

end SerreTateFormalTorusCoordinates

/-! ### 4. General-rank (`g = 2, 3`) ground realizations, cube-zero PD exponential, and sharpness -/

section GroundRealizationsAndSharpness

/-- Closed cube-zero `DividedPowerThickening` `ℤ/125ℤ →+* ℤ/5ℤ` (`I = (5)`, `I ^ 2 ≠ 0`,
`I ^ 3 = 0`) with non-linear quadratic divided powers `γ_2(x) = 63 * x ^ 2`. -/
noncomputable def zmodOneTwentyFivePDThickening :
    DividedPowerThickening (ZMod 125) (ZMod 5) where
  proj := ZMod.castHom (by decide : 5 ∣ 125) (ZMod 5)
  pdIdeal := Ideal.span {(5 : ZMod 125)}
  dpowStruct :=
    @DividedPowers.OfInvertibleFactorial.dividedPowers (ZMod 125) _
      (Ideal.span {(5 : ZMod 125)}) (Classical.decPred _) 3
      ⟨⟨((3 - 1).factorial : ZMod 125), 63, by decide, by decide⟩, rfl⟩
      (by
        rw [Ideal.zero_eq_bot, Ideal.span_singleton_pow,
          show (5 : ZMod 125) ^ 3 = 0 by decide, Ideal.span_singleton_eq_bot])
/-- `zmodOneTwentyFivePDThickening` is a valid nilpotent PD thickening of characteristic `5` and
index `3`, whose PD exponential at `5` equals `81 ≠ 1 + 5` (exhibiting a nonzero quadratic
divided-power term `γ_2(5) = 75`). -/
theorem isNilpotentPDThickening_and_quadExp_zmodOneTwentyFive :
    IsNilpotentPDThickening 5 3 zmodOneTwentyFivePDThickening ∧
      pdExp zmodOneTwentyFivePDThickening.dpowStruct 3 (5 : ZMod 125) = 81 ∧
      pdExp zmodOneTwentyFivePDThickening.dpowStruct 3 (5 : ZMod 125) ≠ 1 + 5 := by
  classical
  have hdvd : 5 ∣ 125 := by decide
  have hker : Ideal.span {(5 : ZMod 125)} = RingHom.ker (ZMod.castHom hdvd (ZMod 5)) := by
    refine le_antisymm ?_ ?_
    · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker,
        show (5 : ZMod 125) = ((5 : ℕ) : ZMod 125) from rfl, map_natCast, ZMod.natCast_self]
    · intro x hx
      rw [RingHom.mem_ker] at hx
      have hx_val : (x.val : ZMod 125) = x := ZMod.natCast_zmod_val x
      have hcast : (x.val : ZMod 5) = 0 := by
        rw [← map_natCast (ZMod.castHom hdvd (ZMod 5)) x.val, hx_val, hx]
      rcases (ZMod.natCast_eq_zero_iff x.val 5).mp hcast with ⟨q, hq⟩
      rw [← hx_val, hq, Nat.cast_mul, Ideal.mem_span_singleton]
      exact ⟨(q : ZMod 125), rfl⟩
  have hnil : IsPDNilpotent zmodOneTwentyFivePDThickening.dpowStruct 3 :=
    isPDNilpotent_ofInvertibleFactorial (by decide)
      ⟨⟨((3 - 1).factorial : ZMod 125), 63, by decide, by decide⟩, rfl⟩
      (by
        change (Ideal.span {(5 : ZMod 125)}) ^ 3 = 0
        rw [Ideal.zero_eq_bot, Ideal.span_singleton_pow,
          show (5 : ZMod 125) ^ 3 = 0 by decide, Ideal.span_singleton_eq_bot])
  have h5_mem : (5 : ZMod 125) ∈ zmodOneTwentyFivePDThickening.pdIdeal := Ideal.subset_span rfl
  have hexp81 : pdExp zmodOneTwentyFivePDThickening.dpowStruct 3 (5 : ZMod 125) = 81 := by
    rw [pdExp_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      zmodOneTwentyFivePDThickening.dpowStruct.dpow_zero h5_mem,
      zmodOneTwentyFivePDThickening.dpowStruct.dpow_one h5_mem]
    have hdp2 : zmodOneTwentyFivePDThickening.dpowStruct.dpow 2 (5 : ZMod 125) = 75 := by
      have hfac := zmodOneTwentyFivePDThickening.dpowStruct.factorial_mul_dpow_eq_pow (n := 2)
        h5_mem
      have hmul := congrArg (fun z : ZMod 125 ↦ (63 : ZMod 125) * z) hfac
      have h63 : (63 : ZMod 125) * ((2 : ℕ).factorial : ZMod 125) = 1 := by decide
      have hrhs : (63 : ZMod 125) * (5 : ZMod 125) ^ 2 = 75 := by decide
      calc
        zmodOneTwentyFivePDThickening.dpowStruct.dpow 2 (5 : ZMod 125) =
            ((63 : ZMod 125) * ((2 : ℕ).factorial : ZMod 125)) *
              zmodOneTwentyFivePDThickening.dpowStruct.dpow 2 (5 : ZMod 125) := by
          rw [h63, one_mul]
        _ = (63 : ZMod 125) *
              (((2 : ℕ).factorial : ZMod 125) *
                zmodOneTwentyFivePDThickening.dpowStruct.dpow 2 (5 : ZMod 125)) := by ring
        _ = 75 := hmul.trans hrhs
    rw [hdp2]
    decide
  refine ⟨⟨⟨ZMod.castHom_surjective hdvd, hker⟩, hnil, ZMod.natCast_self 5⟩, hexp81, ?_⟩
  rw [hexp81]
  decide
/-- Closed general-rank (`g = 2`, height `4`) ground `OrdinarySlopeSplitting` over `ZMod 25`. -/
def rankTwoOrdinarySplitting :
    OrdinarySlopeSplitting (RingEquiv.refl (ZMod 25))
      (Fin 2 → ZMod 25) ((Fin 2 → ZMod 25) × (Fin 2 → ZMod 25)) (Fin 2 → ZMod 25) :=
  OrdinarySlopeSplitting.ofProd (RingEquiv.refl (ZMod 25)) (Fin 2 → ZMod 25) (Fin 2 → ZMod 25)
    LinearMap.id LinearMap.id LinearMap.id LinearMap.id
/-- Closed general-rank (`g = 3`, height `6`) ground `OrdinarySlopeSplitting` over `ZMod 125`. -/
def rankThreeOrdinarySplitting :
    OrdinarySlopeSplitting (RingEquiv.refl (ZMod 125))
      (Fin 3 → ZMod 125) ((Fin 3 → ZMod 125) × (Fin 3 → ZMod 125)) (Fin 3 → ZMod 125) :=
  OrdinarySlopeSplitting.ofProd (RingEquiv.refl (ZMod 125)) (Fin 3 → ZMod 125) (Fin 3 → ZMod 125)
    LinearMap.id LinearMap.id LinearMap.id LinearMap.id
/-- Closed `0`-binder rank-`2` ground realization of `IsOrdinarySlopeSplitting`. -/
theorem isOrdinarySlopeSplitting_rankTwo :
    IsOrdinarySlopeSplitting (5 : ZMod 25)
      (prodOrdinaryFrob (RingEquiv.refl (ZMod 25)) 5 LinearMap.id LinearMap.id)
      (prodOrdinaryVerschiebung (RingEquiv.refl (ZMod 25)) 5 LinearMap.id LinearMap.id)
      rankTwoOrdinarySplitting :=
  isOrdinarySlopeSplitting_ofProd _ _ _ _ _ _ ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
    ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩ rfl
/-- Closed `0`-binder rank-`3` ground realization of `IsOrdinarySlopeSplitting`. -/
theorem isOrdinarySlopeSplitting_rankThree :
    IsOrdinarySlopeSplitting (5 : ZMod 125)
      (prodOrdinaryFrob (RingEquiv.refl (ZMod 125)) 5 LinearMap.id LinearMap.id)
      (prodOrdinaryVerschiebung (RingEquiv.refl (ZMod 125)) 5 LinearMap.id LinearMap.id)
      rankThreeOrdinarySplitting :=
  isOrdinarySlopeSplitting_ofProd _ _ _ _ _ _ ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
    ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩ rfl
/-- Validity of both general-rank ground `OrdinarySlopeSplitting` realizations (`g = 2` at `p = 5`
over `ZMod 25`, and `g = 3` at `p = 5` over `ZMod 125`). -/
theorem isOrdinarySlopeSplitting_rankTwo_and_rankThree :
    IsOrdinarySlopeSplitting (5 : ZMod 25)
      (prodOrdinaryFrob (RingEquiv.refl (ZMod 25)) 5 LinearMap.id LinearMap.id)
      (prodOrdinaryVerschiebung (RingEquiv.refl (ZMod 25)) 5 LinearMap.id LinearMap.id)
      rankTwoOrdinarySplitting ∧
    IsOrdinarySlopeSplitting (5 : ZMod 125)
      (prodOrdinaryFrob (RingEquiv.refl (ZMod 125)) 5 LinearMap.id LinearMap.id)
      (prodOrdinaryVerschiebung (RingEquiv.refl (ZMod 125)) 5 LinearMap.id LinearMap.id)
      rankThreeOrdinarySplitting :=
  ⟨isOrdinarySlopeSplitting_rankTwo, isOrdinarySlopeSplitting_rankThree⟩
/-- Closed `0`-binder rank-`2` ground realization of `OrdinarySlopeSplitting.IsBiproduct`. -/
theorem isBiproduct_rankTwoOrdinarySplitting : rankTwoOrdinarySplitting.IsBiproduct :=
  isOrdinarySlopeSplitting_rankTwo.2.1
/-- Closed `0`-binder rank-`3` ground realization of `OrdinarySlopeSplitting.IsBiproduct`. -/
theorem isBiproduct_rankThreeOrdinarySplitting : rankThreeOrdinarySplitting.IsBiproduct :=
  isOrdinarySlopeSplitting_rankThree.2.1
/-- Closed `0`-binder rank-`2` ground realization of `OrdinarySlopeSplitting.IsSlopeBijective`. -/
theorem isSlopeBijective_rankTwoOrdinarySplitting : rankTwoOrdinarySplitting.IsSlopeBijective :=
  isOrdinarySlopeSplitting_rankTwo.2.2.1
/-- Closed `0`-binder rank-`3` ground realization of `OrdinarySlopeSplitting.IsSlopeBijective`. -/
theorem isSlopeBijective_rankThreeOrdinarySplitting : rankThreeOrdinarySplitting.IsSlopeBijective :=
  isOrdinarySlopeSplitting_rankThree.2.2.1
/-- Closed `0`-binder rank-`2` ground realization of `OrdinarySlopeSplitting.Intertwines`. -/
theorem intertwines_rankTwoOrdinarySplitting :
    rankTwoOrdinarySplitting.Intertwines (5 : ZMod 25)
      (prodOrdinaryFrob (RingEquiv.refl (ZMod 25)) 5 LinearMap.id LinearMap.id)
      (prodOrdinaryVerschiebung (RingEquiv.refl (ZMod 25)) 5 LinearMap.id LinearMap.id) :=
  isOrdinarySlopeSplitting_rankTwo.2.2.2
/-- Closed `0`-binder rank-`3` ground realization of `OrdinarySlopeSplitting.Intertwines`. -/
theorem intertwines_rankThreeOrdinarySplitting :
    rankThreeOrdinarySplitting.Intertwines (5 : ZMod 125)
      (prodOrdinaryFrob (RingEquiv.refl (ZMod 125)) 5 LinearMap.id LinearMap.id)
      (prodOrdinaryVerschiebung (RingEquiv.refl (ZMod 125)) 5 LinearMap.id LinearMap.id) :=
  isOrdinarySlopeSplitting_rankThree.2.2.2
/-- Signature-`(1, 1)` (`g = 2`, height `4`) ground `PelEndomorphismAction` of
`ZMod 25 × ZMod 25` on `(Fin 2 → ZMod 25)` and `(Fin 2 → ZMod 25)`. -/
def rankTwoPelAction :
    PelEndomorphismAction (ZMod 25) (ZMod 25 × ZMod 25)
      (Fin 2 → ZMod 25) (Fin 2 → ZMod 25) where
  actEtale := (Algebra.lmul (ZMod 25) (Fin 2 → ZMod 25)).toRingHom.comp
    (RingHom.pi fun i : Fin 2 ↦ if i = 0 then RingHom.fst _ _ else RingHom.snd _ _)
  actConn := (Algebra.lmul (ZMod 25) (Fin 2 → ZMod 25)).toRingHom.comp
    (RingHom.pi fun i : Fin 2 ↦ if i = 0 then RingHom.fst _ _ else RingHom.snd _ _)
/-- Signature-`(2, 1)` (`g = 3`, height `6`) ground `PelEndomorphismAction` of
`ZMod 125 × ZMod 125` on `(Fin 3 → ZMod 125)` and `(Fin 3 → ZMod 125)`. -/
def rankThreePelAction :
    PelEndomorphismAction (ZMod 125) (ZMod 125 × ZMod 125)
      (Fin 3 → ZMod 125) (Fin 3 → ZMod 125) where
  actEtale := (Algebra.lmul (ZMod 125) (Fin 3 → ZMod 125)).toRingHom.comp
    (RingHom.pi fun i : Fin 3 ↦ if i.val ≤ 1 then RingHom.fst _ _ else RingHom.snd _ _)
  actConn := (Algebra.lmul (ZMod 125) (Fin 3 → ZMod 125)).toRingHom.comp
    (RingHom.pi fun i : Fin 3 ↦ if i.val ≤ 1 then RingHom.fst _ _ else RingHom.snd _ _)
/-- Standard dot-product `SerreTatePairing` on `(ι → R)` for finite index type `ι`. -/
def SerreTatePairing.ofDotProduct (R : Type*) [CommRing R] (ι : Type*) [Fintype ι] :
    SerreTatePairing R (ι → R) (ι → R) (ι → R) where
  connPairing :=
    LinearMap.mk₂ R (fun χ l ↦ ∑ i : ι, χ i * l i)
      (fun χ₁ χ₂ l ↦ by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
      (fun r χ l ↦ by simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum])
      (fun χ l₁ l₂ ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib])
      (fun r χ l ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring)
/-- Closed general-rank (`g = 2`, height `4`) ground `SerreTatePairing` over `ZMod 25`. -/
def rankTwoSerreTatePairing :
    SerreTatePairing (ZMod 25) (Fin 2 → ZMod 25) (Fin 2 → ZMod 25) (Fin 2 → ZMod 25) :=
  SerreTatePairing.ofDotProduct (ZMod 25) (Fin 2)
/-- Closed general-rank (`g = 3`, height `6`) ground `SerreTatePairing` over `ZMod 125`. -/
def rankThreeSerreTatePairing :
    SerreTatePairing (ZMod 125) (Fin 3 → ZMod 125) (Fin 3 → ZMod 125) (Fin 3 → ZMod 125) :=
  SerreTatePairing.ofDotProduct (ZMod 125) (Fin 3)
/-- Closed symmetric PEL-equivariant rank-`2` tangent operator `![![5, 0], ![0, 10]]`. -/
def rankTwoPelSymmOp : (Fin 2 → ZMod 25) →ₗ[ZMod 25] (Fin 2 → ZMod 25) :=
  Matrix.toLin' (Matrix.of ![![(5 : ZMod 25), 0], ![0, 10]])
/-- Closed non-diagonal symmetric PEL-equivariant rank-`3` tangent operator
`![![5, 10, 0], ![10, 5, 0], ![0, 0, 15]]`. -/
def rankThreePelSymmOp : (Fin 3 → ZMod 125) →ₗ[ZMod 125] (Fin 3 → ZMod 125) :=
  Matrix.toLin' (Matrix.of ![![(5 : ZMod 125), 10, 0], ![10, 5, 0], ![0, 0, 15]])
private lemma rankTwoPelSymmOp_mem :
    rankTwoPelSymmOp ∈ pelTangentSubmodule zmodTwentyFivePDThickening.pdIdeal rankTwoPelAction := by
  rw [mem_pelTangentSubmodule_iff]
  refine ⟨?_, fun b ↦ LinearMap.ext fun v ↦ funext fun i ↦ ?_⟩
  · let hid := DividedPowers.DPMorphism.id zmodTwentyFivePDThickening.dpowStruct
    have hmat : Matrix.map (Matrix.of ![![(5 : ZMod 25), 0], ![0, 10]]) hid =
        Matrix.of ![![(5 : ZMod 25), 0], ![0, 10]] := Matrix.ext fun _ _ ↦ rfl
    rw [rankTwoPelSymmOp, ← hmat]
    refine toLin'_map_mem_idealTangentSubmodule hid fun i' j' ↦ ?_
    change Matrix.of ![![(5 : ZMod 25), 0], ![0, 10]] i' j' ∈ Ideal.span {(5 : ZMod 25)}
    rw [Ideal.mem_span_singleton]
    exact (by decide : ∀ a c : Fin 2,
      ∃ q : ZMod 25, Matrix.of ![![(5 : ZMod 25), 0], ![0, 10]] a c = 5 * q) i' j'
  · fin_cases i
    · dsimp [rankTwoPelAction]
      simp only [rankTwoPelSymmOp, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      dsimp
      ring
    · dsimp [rankTwoPelAction]
      simp only [rankTwoPelSymmOp, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      dsimp
      ring
private lemma rankThreePelSymmOp_mem :
    rankThreePelSymmOp ∈
      pelTangentSubmodule zmodOneTwentyFivePDThickening.pdIdeal rankThreePelAction := by
  rw [mem_pelTangentSubmodule_iff]
  refine ⟨?_, fun b ↦ LinearMap.ext fun v ↦ funext fun i ↦ ?_⟩
  · let hid := DividedPowers.DPMorphism.id zmodOneTwentyFivePDThickening.dpowStruct
    have hmat : Matrix.map (Matrix.of ![![(5 : ZMod 125), 10, 0], ![10, 5, 0], ![0, 0, 15]]) hid =
        Matrix.of ![![(5 : ZMod 125), 10, 0], ![10, 5, 0], ![0, 0, 15]] := Matrix.ext fun _ _ ↦ rfl
    rw [rankThreePelSymmOp, ← hmat]
    refine toLin'_map_mem_idealTangentSubmodule hid fun i' j' ↦ ?_
    simp only [zmodOneTwentyFivePDThickening, Ideal.mem_span_singleton]
    exact (by decide : ∀ a c : Fin 3, ∃ q : ZMod 125,
      Matrix.of ![![(5 : ZMod 125), 10, 0], ![10, 5, 0], ![0, 0, 15]] a c = 5 * q) i' j'
  · fin_cases i
    · dsimp [rankThreePelAction]
      simp only [Pi.mul_apply, RingHom.pi_apply, rankThreePelSymmOp, Matrix.toLin'_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      dsimp
      ring
    · dsimp [rankThreePelAction]
      simp only [Pi.mul_apply, RingHom.pi_apply, rankThreePelSymmOp, Matrix.toLin'_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      dsimp
      ring
    · dsimp [rankThreePelAction]
      simp only [Pi.mul_apply, RingHom.pi_apply, rankThreePelSymmOp, Matrix.toLin'_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      dsimp
      ring
/-- Closed `0`-binder rank-`2` ground realization of `IsPelAdmissibleLift`. -/
theorem isPelAdmissibleLift_rankTwo :
    IsPelAdmissibleLift zmodTwentyFivePDThickening rankTwoPelAction
      (LinearMap.graph rankTwoPelSymmOp) :=
  (isPelAdmissibleLift_graph_iff _ _ (mem_pelTangentSubmodule_iff.mp rankTwoPelSymmOp_mem).1).mpr
    rankTwoPelSymmOp_mem
/-- Closed `0`-binder rank-`3` ground realization of `IsPelAdmissibleLift`. -/
theorem isPelAdmissibleLift_rankThree :
    IsPelAdmissibleLift zmodOneTwentyFivePDThickening rankThreePelAction
      (LinearMap.graph rankThreePelSymmOp) :=
  (isPelAdmissibleLift_graph_iff _ _ (mem_pelTangentSubmodule_iff.mp rankThreePelSymmOp_mem).1).mpr
    rankThreePelSymmOp_mem
/-- Closed `0`-binder rank-`2` ground realization of `IsSelfAdjointOperator`. -/
theorem isSelfAdjointOperator_rankTwo :
    IsSelfAdjointOperator rankTwoSerreTatePairing.connPairing rankTwoPelSymmOp := fun w₁ w₂ ↦ by
  change ∑ i : Fin 2, w₁ i * (rankTwoPelSymmOp w₂ i) = ∑ i : Fin 2, w₂ i * (rankTwoPelSymmOp w₁ i)
  simp only [rankTwoPelSymmOp, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring
/-- Closed `0`-binder rank-`3` ground realization of `IsSelfAdjointOperator`. -/
theorem isSelfAdjointOperator_rankThree :
    IsSelfAdjointOperator rankThreeSerreTatePairing.connPairing rankThreePelSymmOp := fun w₁ w₂ ↦ by
  change ∑ i : Fin 3, w₁ i * (rankThreePelSymmOp w₂ i) =
    ∑ i : Fin 3, w₂ i * (rankThreePelSymmOp w₁ i)
  simp only [rankThreePelSymmOp, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring
/-- Closed `0`-binder rank-`2` ground realization of `IsIsotropicSubmodule`. -/
theorem isIsotropicSubmodule_rankTwo :
    IsIsotropicSubmodule (pelSymplecticForm rankTwoSerreTatePairing.connPairing)
      (LinearMap.graph rankTwoPelSymmOp) :=
  (isIsotropicSubmodule_graph_iff_selfAdjoint _ _).mpr isSelfAdjointOperator_rankTwo
/-- Closed `0`-binder rank-`3` ground realization of `IsIsotropicSubmodule`. -/
theorem isIsotropicSubmodule_rankThree :
    IsIsotropicSubmodule (pelSymplecticForm rankThreeSerreTatePairing.connPairing)
      (LinearMap.graph rankThreePelSymmOp) :=
  (isIsotropicSubmodule_graph_iff_selfAdjoint _ _).mpr isSelfAdjointOperator_rankThree
/-- Non-degeneracy of `rankTwoPelAction`, `rankThreePelAction`, `rankTwoSerreTatePairing`, and
`rankThreeSerreTatePairing`: both PEL actions admit nonzero symmetric `O_B`-equivariant tangent
operators, and `rankThreePelSymmOp` achieves the quadratic PD Serre-Tate value
`81 ∈ (ZMod 125)ˣ`. -/
theorem nontrivial_pel_and_serreTate_ground_producers :
    (∃ φ₂ : pelTangentSubmodule zmodTwentyFivePDThickening.pdIdeal rankTwoPelAction,
      φ₂.1 ≠ 0) ∧
    (∃ φ₃ : pelTangentSubmodule zmodOneTwentyFivePDThickening.pdIdeal rankThreePelAction,
      φ₃.1 ≠ 0 ∧
      ((serreTateCoord zmodOneTwentyFivePDThickening
          isNilpotentPDThickening_and_quadExp_zmodOneTwentyFive.1.2.1
          rankThreeSerreTatePairing ⟨φ₃.1, (mem_pelTangentSubmodule_iff.mp φ₃.2).1⟩
          (Pi.single 0 1) (Pi.single 0 1) : (ZMod 125)ˣ) : ZMod 125) = 81) := by
  refine ⟨⟨⟨rankTwoPelSymmOp, rankTwoPelSymmOp_mem⟩, fun h0 ↦ ?_⟩,
    ⟨⟨rankThreePelSymmOp, rankThreePelSymmOp_mem⟩, fun h0 ↦ ?_, ?_⟩⟩
  · have hv := congrFun (LinearMap.congr_fun h0 (Pi.single 0 1)) 0
    have h5 : rankTwoPelSymmOp (Pi.single 0 1) 0 = (5 : ZMod 25) := by
      rw [rankTwoPelSymmOp, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      decide
    exact (by decide : (5 : ZMod 25) ≠ 0) (h5.symm.trans hv)
  · have hv := congrFun (LinearMap.congr_fun h0 (Pi.single 0 1)) 0
    have h5 : rankThreePelSymmOp (Pi.single 0 1) 0 = (5 : ZMod 125) := by
      rw [rankThreePelSymmOp, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      decide
    exact (by decide : (5 : ZMod 125) ≠ 0) (h5.symm.trans hv)
  · rw [coe_serreTateCoord]
    let e₀ : Fin 3 → ZMod 125 := Pi.single 0 1
    have hpair : rankThreeSerreTatePairing.connPairing e₀ (rankThreePelSymmOp e₀) = 5 := by
      change ∑ i : Fin 3, e₀ i * (rankThreePelSymmOp e₀ i) = 5
      simp only [rankThreePelSymmOp, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three]
      decide
    rw [hpair]
    exact isNilpotentPDThickening_and_quadExp_zmodOneTwentyFive.2.1

/-- **Sharpness Counterexample 1 (Supersingular Slope-`1/2` Obstruction to Connected-Etale
Splitting)**: on the height-`4` (`g = 2`) supersingular Dieudonne module
`(ℤ × ℤ) × (ℤ × ℤ)` at `p = 5`, no `OrdinarySlopeSplitting` exists for any choice of summands
`D_conn` and `D_et`. -/
theorem no_ordinarySlopeSplitting_supersingular_rankTwo
    {D_conn D_et : Type*}
    [AddCommGroup D_conn] [Module ℤ D_conn]
    [AddCommGroup D_et] [Module ℤ D_et]
    (S : OrdinarySlopeSplitting (RingEquiv.refl ℤ) D_conn ((ℤ × ℤ) × (ℤ × ℤ)) D_et) :
    ¬ IsOrdinarySlopeSplitting (5 : ℤ)
        (DieudonneModule.semilinearProdMap
          (DieudonneModule.supersingularFrob (RingEquiv.refl ℤ) (5 : ℤ))
          (DieudonneModule.supersingularFrob (RingEquiv.refl ℤ) (5 : ℤ)))
        (DieudonneModule.semilinearProdMap
          (DieudonneModule.supersingularVerschiebung (RingEquiv.refl ℤ) (5 : ℤ))
          (DieudonneModule.supersingularVerschiebung (RingEquiv.refl ℤ) (5 : ℤ)))
        S := by
  intro hOrd
  let F₁ := DieudonneModule.supersingularFrob (RingEquiv.refl ℤ) (5 : ℤ)
  let V₁ := DieudonneModule.supersingularVerschiebung (RingEquiv.refl ℤ) (5 : ℤ)
  have hFV₁ : DieudonneModule.IsFrobVerschiebungPair (5 : ℤ) F₁ V₁ :=
    DieudonneModule.isFrobVerschiebungPair_supersingular (RingEquiv.refl ℤ) (5 : ℤ) rfl
  have hFV₂ :
      DieudonneModule.IsFrobVerschiebungPair (5 : ℤ)
        (DieudonneModule.semilinearProdMap F₁ F₁)
        (DieudonneModule.semilinearProdMap V₁ V₁) :=
    @DieudonneModule.instIsFrobVerschiebungPairProd ℤ _ (RingEquiv.refl ℤ) (5 : ℤ)
      (ℤ × ℤ) (ℤ × ℤ) _ _ _ _ F₁ V₁ F₁ V₁ hFV₁ hFV₁
  have hbot :
      @DieudonneModule.localLocalKernel ℤ _ (RingEquiv.refl ℤ) (5 : ℤ) ((ℤ × ℤ) × (ℤ × ℤ)) _ _
        (DieudonneModule.semilinearProdMap F₁ F₁)
        (DieudonneModule.semilinearProdMap V₁ V₁) hFV₂ = ⊥ :=
    @localLocalKernel_eq_bot_of_isOrdinarySlopeSplitting ℤ _ (RingEquiv.refl ℤ) (5 : ℤ)
      D_conn ((ℤ × ℤ) × (ℤ × ℤ)) D_et _ _ _ _ _ _
      (DieudonneModule.semilinearProdMap F₁ F₁)
      (DieudonneModule.semilinearProdMap V₁ V₁) hFV₂ S hOrd
  have hmem₁ :
      (Submodule.Quotient.mk (0, 1) :
        (ℤ × ℤ) ⧸ DieudonneModule.pSubmodule (5 : ℤ) (ℤ × ℤ)) ∈
      @DieudonneModule.localLocalKernel ℤ _ (RingEquiv.refl ℤ) (5 : ℤ) (ℤ × ℤ) _ _ F₁ V₁ hFV₁ :=
    DieudonneModule.mk_zero_one_mem_localLocalKernel_supersingular (RingEquiv.refl ℤ) (5 : ℤ) rfl
  let q_ss : ((ℤ × ℤ) × (ℤ × ℤ)) ⧸ DieudonneModule.pSubmodule (5 : ℤ) ((ℤ × ℤ) × (ℤ × ℤ)) :=
    Submodule.Quotient.mk ((0, 1), (0, 0))
  have hmem_prod : q_ss ∈
      @DieudonneModule.localLocalKernel ℤ _ (RingEquiv.refl ℤ) (5 : ℤ) ((ℤ × ℤ) × (ℤ × ℤ)) _ _
        (DieudonneModule.semilinearProdMap F₁ F₁)
        (DieudonneModule.semilinearProdMap V₁ V₁) hFV₂ := by
    refine (@DieudonneModule.mem_localLocalKernel_prod_iff ℤ _ (RingEquiv.refl ℤ) (5 : ℤ)
      (ℤ × ℤ) (ℤ × ℤ) _ _ _ _ F₁ V₁ F₁ V₁ hFV₁ hFV₁ q_ss).mpr ⟨?_, ?_⟩
    · simpa [q_ss] using hmem₁
    · simp [q_ss, Prod.mk_zero_zero]
  rw [hbot, Submodule.mem_bot] at hmem_prod
  have hfst := congrArg Prod.fst
    (congrArg (DieudonneModule.quotientPSubmoduleProdEquiv (5 : ℤ)) hmem_prod)
  simp only [q_ss, DieudonneModule.quotientPSubmoduleProdEquiv_mk, map_zero,
    Prod.fst_zero] at hfst
  have hnotunit : ¬ IsUnit (5 : ℤ) := fun hu ↦ by
    rcases Int.isUnit_iff.mp hu with h1 | h1
    · omega
    · omega
  exact DieudonneModule.mk_zero_one_ne_zero_of_not_isUnit hnotunit hfst

/-- **Sharpness Counterexample 2 (Non-Isotropic Graph and Asymmetric Serre-Tate Coordinate when
Operator Symmetry is Dropped)**: in rank `g = 2` over `zmodTwentyFivePDThickening`, there exists
`φ ∈ idealTangentSubmodule` whose graph is Grothendieck-Messing admissible, yet is not isotropic
for `pelSymplecticForm` and yields an asymmetric Serre-Tate coordinate `q_G(φ)(e₀, e₁) ≠
q_G(φ)(e₁, e₀)`. -/
theorem exists_admissible_not_isotropic_and_asymmetric_serreTate :
    ∃ φ : idealTangentSubmodule zmodTwentyFivePDThickening.pdIdeal
        (Fin 2 → ZMod 25) (Fin 2 → ZMod 25),
      IsAdmissibleFiltration zmodTwentyFivePDThickening (LinearMap.graph φ.1) ∧
      ¬ IsIsotropicSubmodule (pelSymplecticForm rankTwoSerreTatePairing.connPairing)
          (LinearMap.graph φ.1) ∧
      serreTateCoord zmodTwentyFivePDThickening isNilpotentPDThickening_zmodTwentyFive.2.1
        rankTwoSerreTatePairing φ (Pi.single 0 1) (Pi.single 1 1) ≠
      serreTateCoord zmodTwentyFivePDThickening isNilpotentPDThickening_zmodTwentyFive.2.1
        rankTwoSerreTatePairing φ (Pi.single 1 1) (Pi.single 0 1) := by
  let skewMat : Matrix (Fin 2) (Fin 2) (ZMod 25) := Matrix.of ![![0, 0], ![(5 : ZMod 25), 0]]
  have hmem : Matrix.toLin' skewMat ∈
      idealTangentSubmodule zmodTwentyFivePDThickening.pdIdeal
        (Fin 2 → ZMod 25) (Fin 2 → ZMod 25) := by
    let hid := DividedPowers.DPMorphism.id zmodTwentyFivePDThickening.dpowStruct
    have hmat : Matrix.map skewMat hid = skewMat := by
      ext i j
      rfl
    rw [← hmat]
    refine toLin'_map_mem_idealTangentSubmodule hid fun i j ↦ ?_
    change skewMat i j ∈ Ideal.span {(5 : ZMod 25)}
    rw [Ideal.mem_span_singleton]
    fin_cases i
    · fin_cases j
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
    · fin_cases j
      · exact ⟨1, by decide⟩
      · exact ⟨0, by decide⟩
  let φ : idealTangentSubmodule zmodTwentyFivePDThickening.pdIdeal
      (Fin 2 → ZMod 25) (Fin 2 → ZMod 25) := ⟨Matrix.toLin' skewMat, hmem⟩
  let e₀ : Fin 2 → ZMod 25 := Pi.single 0 1
  let e₁ : Fin 2 → ZMod 25 := Pi.single 1 1
  have hpair01 : rankTwoSerreTatePairing.connPairing e₁ (φ.1 e₀) = (5 : ZMod 25) := by
    change ∑ i : Fin 2, e₁ i * (Matrix.toLin' skewMat e₀ i) = 5
    rw [Fin.sum_univ_two]
    decide
  have hpair10 : rankTwoSerreTatePairing.connPairing e₀ (φ.1 e₁) = (0 : ZMod 25) := by
    change ∑ i : Fin 2, e₀ i * (Matrix.toLin' skewMat e₁ i) = 0
    rw [Fin.sum_univ_two]
    decide
  refine ⟨φ, isAdmissibleFiltration_graph zmodTwentyFivePDThickening φ.2, ?_, ?_⟩
  · rw [isIsotropicSubmodule_graph_iff_selfAdjoint]
    intro hself
    have h := hself e₁ e₀
    rw [hpair01, hpair10] at h
    exact (by decide : (5 : ZMod 25) ≠ 0) h
  · intro heq
    have hval := congrArg Units.val heq
    have h5_mem : (5 : ZMod 25) ∈ zmodTwentyFivePDThickening.pdIdeal := Ideal.subset_span rfl
    have h0_mem : (0 : ZMod 25) ∈ zmodTwentyFivePDThickening.pdIdeal :=
      zmodTwentyFivePDThickening.pdIdeal.zero_mem
    rw [coe_serreTateCoord, coe_serreTateCoord, hpair01, hpair10,
      pdExp_two_of_mem zmodTwentyFivePDThickening.dpowStruct h5_mem,
      pdExp_two_of_mem zmodTwentyFivePDThickening.dpowStruct h0_mem] at hval
    exact (by decide : (1 + 5 : ZMod 25) ≠ 1 + 0) hval

end GroundRealizationsAndSharpness

end NumberTheory.ShimuraVarieties
