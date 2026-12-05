module

public import PaperLib.AlgebraicTopology.Sphere.HopfHomotopy
public import TauCeti.AlgebraicTopology.EilenbergMacLane.Contractible
public import TauCeti.AlgebraicTopology.UniversalCover.Action
public import TauCeti.AlgebraicTopology.UniversalCover.Classification.Pointed
public import TauCeti.AlgebraicTopology.UniversalCover.LensSpace.FundamentalGroup
public import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.FundamentalGroup.Basic
public import TauCeti.Topology.CWComplex.Classical.RealProjective
public import TauCeti.Topology.Homotopy.HomotopyGroup.FundamentalGroupAction

import PaperLib.AlgebraicTopology.UniversalCover.Functoriality
import TauCeti.AlgebraicTopology.UniversalCover.Circle.HigherHomotopy
import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.Circle
import TauCeti.Geometry.Manifold.Instances.LensSpace
import TauCeti.Geometry.Manifold.Instances.Projectivization
import TauCeti.Geometry.Manifold.LocallyContractible

/-!
# Higher Homotopy Groups, Deck Equivariance, and Projective and Lens Spaces

Higher homotopy group isomorphisms induced by $p_{x_0} \colon \widetilde{X}_{x_0} \to X$ over
locally path-connected, semilocally simply connected spaces, the left action of $\pi_1(X, x_0)$ on
$\pi_N(\widetilde{X}_{x_0}, \tilde{x}_0)$ via deck homeomorphisms and path transport along the
unique homotopy class joining $g \bullet \tilde{x}_0$ to $\tilde{x}_0$, $\pi_1(X, x_0)$-equivariance
of $(p_{x_0})_*$, weak homotopy equivalence and Whitehead contractibility criteria for
$\widetilde{X}_{x_0}$, the canonical pointed homeomorphism identifying any simply connected,
locally path-connected covering space with $\widetilde{X}_{p(e_0)}$, and the universal covers and
higher homotopy groups of real projective spaces $\mathbb{RP}^n$ and lens spaces
$L(m; \ell_0, \dots, \ell_k)$.

## Main declarations

- Universal-cover higher homotopy (`TauCeti.UniversalCover`): `homotopyGroupMulEquiv`,
  `homotopyGroupPiMulEquiv`, `homotopyGroupBasepointMulEquiv`, `homotopyGroupPiBasepointMulEquiv`,
  `subsingleton_piOne`, `piOne_eq_one`.
- Deck homeomorphisms, basepoint transport, and equivariance (`TauCeti.UniversalCover`):
  `deckHomeomorph`, `deckBasepointPathClass`, `subsingleton_pathHomotopicQuotient_deckBasepoint`,
  `pathHomotopicQuotient_eq_deckBasepointPathClass`, `fromPath_map_proj_eq`,
  `map_proj_homotopyGroupTransport`, `map_proj_homotopyGroupTransport_eq_smul`, `deckHomotopyAct`,
  `deckHomotopyMulAut`, `map_proj_deckHomotopyAct`,
  `homotopyGroupBasepointMulEquiv_deckHomotopyAct`,
  `homotopyGroupPiBasepointMulEquiv_deckHomotopyAct`.
- Weak homotopy equivalence and CW contractibility (`TauCeti.UniversalCover`):
  `isWeakHomotopyEquivalence_proj_iff`, `projHomotopyEquiv`, `isAspherical_iff_contractibleSpace`,
  `exists_nontrivial_cwComplex_contractible_universalCover`,
  `exists_nontrivial_cwComplex_not_contractible_universalCover`.
- Simply connected cover identification (`TauCeti.UniversalCover`):
  `homeomorphOfSimplyConnected`, `eq_homeomorphOfSimplyConnected`.
- Real projective spaces (`TauCeti.RealProjectiveSpace`): `instStronglyLocallyContractibleSpace`,
  `instLocallyPathConnectedSpace`, `instSemilocallySimplyConnectedSpace`,
  `sphereHomeomorphUniversalCover`, `eq_sphereHomeomorphUniversalCover`, `mkHomotopyGroupMulEquiv`,
  `mkPiMulEquiv`, `isAspherical_zero`, `isAspherical_one`, `subsingleton_pi_of_le_one`,
  `subsingleton_pi_of_lt`, `piSuccAddEquiv`, `nontrivial_piSucc`, `not_isAspherical_succ`,
  `not_isAspherical_of_two_le`, `isAspherical_iff`, `piThreeTwoAddEquiv`, `piFourThreeMulEquiv`.
- Lens spaces (`TauCeti.LensSpace`): `instStronglyLocallyContractibleSpace`,
  `instLocallyPathConnectedSpace`, `instSemilocallySimplyConnectedSpace`,
  `sphereHomeomorphUniversalCover`, `eq_sphereHomeomorphUniversalCover`, `mkHomotopyGroupMulEquiv`,
  `mkPiMulEquiv`, `isAspherical_zero`, `subsingleton_pi_zero`, `subsingleton_pi_of_lt`,
  `piSuccTopAddEquiv`, `piTopAddEquiv`, `nontrivial_piTop`, `not_isAspherical_of_one_le`,
  `isAspherical_iff`, `subsingleton_piTwo_dimThree`, `piThreeDimThreeAddEquiv`.
-/

public section

noncomputable section

open Metric Module Set Topology
open scoped unitInterval Topology.Homotopy ContinuousMap LinearAlgebra.Projectivization

namespace TauCeti.UniversalCover

/-! ### 1. Higher homotopy isomorphisms, deck equivariance, and contractibility criteria -/

section HigherHomotopy

variable {X : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X]
  [SemilocallySimplyConnectedSpace X]

/-- For every nontrivial index type $N$ and $e \in \widetilde{X}_{x_0}$, $p_{x_0}$ induces a group
isomorphism $\pi_N(\widetilde{X}_{x_0}, e) \simeq^* \pi_N(X, p_{x_0}(e))$. -/
def homotopyGroupMulEquiv {x₀ : X} {N : Type*} [DecidableEq N] [Nontrivial N]
    (e : UniversalCover x₀) :
    HomotopyGroup N (UniversalCover x₀) e ≃* HomotopyGroup N X e.proj :=
  IsCoveringMap.homotopyGroupMulEquiv (isCoveringMap x₀) e

/-- Defining formula for `UniversalCover.homotopyGroupMulEquiv`. -/
theorem homotopyGroupMulEquiv_def {x₀ : X} {N : Type*} [DecidableEq N] [Nontrivial N]
    (e : UniversalCover x₀) :
    homotopyGroupMulEquiv (N := N) e = IsCoveringMap.homotopyGroupMulEquiv (isCoveringMap x₀) e :=
  (rfl)

/-- Forward evaluation of `UniversalCover.homotopyGroupMulEquiv e` as `HomotopyGroup.map proj`. -/
@[simp, grind =] theorem homotopyGroupMulEquiv_apply {x₀ : X} {N : Type*} [DecidableEq N]
    [Nontrivial N] (e : UniversalCover x₀) (a : HomotopyGroup N (UniversalCover x₀) e) :
    homotopyGroupMulEquiv e a =
      HomotopyGroup.map (⟨proj, continuous_proj x₀⟩ : C(UniversalCover x₀, X)) rfl a := by
  rw [homotopyGroupMulEquiv_def, IsCoveringMap.homotopyGroupMulEquiv_apply]

/-- For every $n \in \mathbb{N}$ and $e \in \widetilde{X}_{x_0}$, $p_{x_0}$ induces a group
isomorphism $\pi_{n+2}(\widetilde{X}_{x_0}, e) \simeq^* \pi_{n+2}(X, p_{x_0}(e))$. -/
def homotopyGroupPiMulEquiv {x₀ : X} (e : UniversalCover x₀) (n : ℕ) :
    π_ (n + 2) (UniversalCover x₀) e ≃* π_ (n + 2) X e.proj :=
  IsCoveringMap.homotopyGroupPiMulEquiv (isCoveringMap x₀) e n

/-- Defining formula for `UniversalCover.homotopyGroupPiMulEquiv`. -/
theorem homotopyGroupPiMulEquiv_def {x₀ : X} (e : UniversalCover x₀) (n : ℕ) :
    homotopyGroupPiMulEquiv e n = IsCoveringMap.homotopyGroupPiMulEquiv (isCoveringMap x₀) e n :=
  (rfl)

/-- Forward evaluation of `UniversalCover.homotopyGroupPiMulEquiv e n` as
`HomotopyGroup.map proj`. -/
@[simp, grind =] theorem homotopyGroupPiMulEquiv_apply {x₀ : X} (e : UniversalCover x₀) (n : ℕ)
    (a : π_ (n + 2) (UniversalCover x₀) e) :
    homotopyGroupPiMulEquiv e n a =
      HomotopyGroup.map (⟨proj, continuous_proj x₀⟩ : C(UniversalCover x₀, X)) rfl a := by
  rw [homotopyGroupPiMulEquiv_def, IsCoveringMap.homotopyGroupPiMulEquiv_apply]

/-- At the distinguished lift $\tilde{x}_0 \in \widetilde{X}_{x_0}$, $p_{x_0}$ induces a group
isomorphism $\pi_N(\widetilde{X}_{x_0}, \tilde{x}_0) \simeq^* \pi_N(X, x_0)$ for nontrivial $N$. -/
def homotopyGroupBasepointMulEquiv {N : Type*} [DecidableEq N] [Nontrivial N] (x₀ : X) :
    HomotopyGroup N (UniversalCover x₀) (basepointLift x₀ : UniversalCover x₀) ≃*
      HomotopyGroup N X x₀ :=
  (homotopyGroupMulEquiv (basepointLift x₀ : UniversalCover x₀)).trans
    (HomotopyGroup.homeomorphMulEquivOfEq (Homeomorph.refl X) (proj_basepointLift x₀))

/-- Defining formula for `UniversalCover.homotopyGroupBasepointMulEquiv`. -/
theorem homotopyGroupBasepointMulEquiv_def {N : Type*} [DecidableEq N] [Nontrivial N] (x₀ : X) :
    homotopyGroupBasepointMulEquiv (N := N) x₀ =
      (homotopyGroupMulEquiv (basepointLift x₀ : UniversalCover x₀)).trans
        (HomotopyGroup.homeomorphMulEquivOfEq (Homeomorph.refl X) (proj_basepointLift x₀)) := (rfl)

/-- Forward evaluation of `UniversalCover.homotopyGroupBasepointMulEquiv x₀` as
`HomotopyGroup.map proj`. -/
@[simp, grind =] theorem homotopyGroupBasepointMulEquiv_apply {N : Type*} [DecidableEq N]
    [Nontrivial N] (x₀ : X)
    (a : HomotopyGroup N (UniversalCover x₀) (basepointLift x₀ : UniversalCover x₀)) :
    homotopyGroupBasepointMulEquiv x₀ a =
      HomotopyGroup.map (⟨proj, continuous_proj x₀⟩ : C(UniversalCover x₀, X))
        (proj_basepointLift x₀) a := by
  rw [homotopyGroupBasepointMulEquiv_def, MulEquiv.trans_apply, homotopyGroupMulEquiv_apply]
  have hid := HomotopyGroup.homeomorphMulEquivOfEq_apply (N := N) (Homeomorph.refl X)
    (x := (basepointLift x₀ : UniversalCover x₀).proj) (y := x₀) (proj_basepointLift x₀)
    (HomotopyGroup.map (⟨proj, continuous_proj x₀⟩ : C(UniversalCover x₀, X)) rfl a)
  have hcomp := HomotopyGroup.map_comp_apply (N := N)
    ⟨Homeomorph.refl X, (Homeomorph.refl X).continuous⟩ (proj_basepointLift x₀)
    (⟨proj, continuous_proj x₀⟩ : C(UniversalCover x₀, X))
    (rfl : proj (basepointLift x₀ : UniversalCover x₀) =
      (basepointLift x₀ : UniversalCover x₀).proj) a
  exact hid.trans (hcomp.trans (HomotopyGroup.map_congr (ContinuousMap.ext fun _ ↦ rfl) _ _ a))

/-- At $\tilde{x}_0$, $p_{x_0}$ induces a group isomorphism
$\pi_{n+2}(\widetilde{X}_{x_0}, \tilde{x}_0) \simeq^* \pi_{n+2}(X, x_0)$ for every $n \in
\mathbb{N}$. -/
def homotopyGroupPiBasepointMulEquiv (x₀ : X) (n : ℕ) :
    π_ (n + 2) (UniversalCover x₀) (basepointLift x₀ : UniversalCover x₀) ≃* π_ (n + 2) X x₀ :=
  homotopyGroupBasepointMulEquiv x₀

/-- Defining formula for `UniversalCover.homotopyGroupPiBasepointMulEquiv`. -/
theorem homotopyGroupPiBasepointMulEquiv_def (x₀ : X) (n : ℕ) :
    homotopyGroupPiBasepointMulEquiv x₀ n = homotopyGroupBasepointMulEquiv (N := Fin (n + 2)) x₀ :=
  (rfl)

/-- Forward evaluation of `UniversalCover.homotopyGroupPiBasepointMulEquiv x₀ n` as
`HomotopyGroup.map proj`. -/
@[simp, grind =] theorem homotopyGroupPiBasepointMulEquiv_apply (x₀ : X) (n : ℕ)
    (a : π_ (n + 2) (UniversalCover x₀) (basepointLift x₀ : UniversalCover x₀)) :
    homotopyGroupPiBasepointMulEquiv x₀ n a =
      HomotopyGroup.map (⟨proj, continuous_proj x₀⟩ : C(UniversalCover x₀, X))
        (proj_basepointLift x₀) a :=
  homotopyGroupBasepointMulEquiv_apply x₀ a

/-- For every $e \in \widetilde{X}_{x_0}$, $\pi_1(\widetilde{X}_{x_0}, e)$ is trivial because
$\widetilde{X}_{x_0}$ is simply connected. -/
instance subsingleton_piOne {x₀ : X} (e : UniversalCover x₀) :
    Subsingleton (π_ 1 (UniversalCover x₀) e) :=
  HomotopyGroup.pi1EquivFundamentalGroup.subsingleton_congr.mpr inferInstance

/-- Every element of $\pi_1(\widetilde{X}_{x_0}, e)$ equals $1$. -/
theorem piOne_eq_one {x₀ : X} (e : UniversalCover x₀) (a : π_ 1 (UniversalCover x₀) e) : a = 1 :=
  Subsingleton.elim a 1

end HigherHomotopy

section DeckHomeomorph

variable {X : Type*} [TopologicalSpace X] {x₀ : X}

/-- The deck homeomorphism $d_g \colon \widetilde{X}_{x_0} \xrightarrow{\sim} \widetilde{X}_{x_0}$
given by $u \mapsto g \bullet u$, with inverse $u \mapsto g^{-1} \bullet u$. -/
def deckHomeomorph (g : FundamentalGroup X x₀) :
    UniversalCover x₀ ≃ₜ UniversalCover x₀ :=
  Homeomorph.smul g

/-- Defining formula for `UniversalCover.deckHomeomorph`. -/
theorem deckHomeomorph_def (g : FundamentalGroup X x₀) :
    deckHomeomorph g = Homeomorph.smul g := (rfl)

/-- Forward evaluation of `UniversalCover.deckHomeomorph g`. -/
@[simp, grind =] theorem deckHomeomorph_apply (g : FundamentalGroup X x₀) (u : UniversalCover x₀) :
    deckHomeomorph g u = g • u := (rfl)

/-- The inverse of `UniversalCover.deckHomeomorph g` is `UniversalCover.deckHomeomorph g⁻¹`. -/
@[simp, grind =] theorem deckHomeomorph_symm (g : FundamentalGroup X x₀) :
    (deckHomeomorph g).symm = deckHomeomorph g⁻¹ := Homeomorph.smul_symm

/-- Inverse evaluation of `UniversalCover.deckHomeomorph g`. -/
theorem deckHomeomorph_symm_apply (g : FundamentalGroup X x₀)
    (u : UniversalCover x₀) : (deckHomeomorph g).symm u = g⁻¹ • u := (rfl)

/-- `UniversalCover.deckHomeomorph g` commutes with the endpoint projection `proj`. -/
theorem proj_deckHomeomorph (g : FundamentalGroup X x₀) (u : UniversalCover x₀) :
    (deckHomeomorph g u).proj = u.proj := proj_smul g u

/-- At $\tilde{x}_0$, $d_g(\tilde{x}_0) = g \bullet \tilde{x}_0 = (x_0, [g^{-1}])$. -/
theorem deckHomeomorph_basepointLift (g : FundamentalGroup X x₀) :
    deckHomeomorph g (basepointLift x₀ : UniversalCover x₀) = mk x₀ g⁻¹.toPath := by
  rw [deckHomeomorph_apply, basepointLift_coe, smul_mk, Path.Homotopic.Quotient.trans_refl]

/-- The identity element of $\pi_1(X, x_0)$ acts as `Homeomorph.refl`. -/
@[simp, grind =] theorem deckHomeomorph_one :
    deckHomeomorph (1 : FundamentalGroup X x₀) = Homeomorph.refl (UniversalCover x₀) :=
  Homeomorph.ext fun u ↦ one_smul (FundamentalGroup X x₀) u

/-- Multiplicativity of `UniversalCover.deckHomeomorph` under composition of homeomorphisms. -/
theorem deckHomeomorph_mul (g h : FundamentalGroup X x₀) :
    deckHomeomorph (g * h) = (deckHomeomorph h).trans (deckHomeomorph g) :=
  Homeomorph.ext fun u ↦ mul_smul g h u

end DeckHomeomorph

section DeckTransportGeneral

variable {X : Type*} [TopologicalSpace X] {x₀ : X}

/-- The canonical path-homotopy class $\widetilde{\gamma}_g$ in $\widetilde{X}_{x_0}$ joining
$g \bullet \tilde{x}_0$ to $\tilde{x}_0$ (unique when $\widetilde{X}_{x_0}$ is simply connected). -/
def deckBasepointPathClass (g : FundamentalGroup X x₀) :
    Path.Homotopic.Quotient (g • (basepointLift x₀ : UniversalCover x₀))
      (basepointLift x₀ : UniversalCover x₀) :=
  Path.Homotopic.Quotient.mk
    (PathConnectedSpace.somePath (g • (basepointLift x₀ : UniversalCover x₀))
      (basepointLift x₀ : UniversalCover x₀))

/-- Defining formula for `UniversalCover.deckBasepointPathClass`. -/
theorem deckBasepointPathClass_def (g : FundamentalGroup X x₀) :
    deckBasepointPathClass g =
      Path.Homotopic.Quotient.mk
        (PathConnectedSpace.somePath (g • (basepointLift x₀ : UniversalCover x₀))
          (basepointLift x₀ : UniversalCover x₀)) := (rfl)

private noncomputable def deckPathOfRep {g : FundamentalGroup X x₀} (ω : Path x₀ x₀)
    (hω : Path.Homotopic.Quotient.mk ω = g.toPath) :
    Path (g • (basepointLift x₀ : UniversalCover x₀)) (basepointLift x₀ : UniversalCover x₀) :=
  ({ toFun := fun t ↦ ofBasedPath x₀ ((BasedPath.ofPath ω.symm).initialSegmentFamily t)
     continuous_toFun := by fun_prop
     source' := by
       rw [BasedPath.initialSegmentFamily_zero, ← BasedPath.ofPath_refl,
         ofBasedPath_ofPath, Path.Homotopic.Quotient.mk_refl, basepointLift_coe]
     target' := by
       rw [BasedPath.initialSegmentFamily_one, ofBasedPath_ofPath,
         basepointLift_coe, smul_mk, Path.Homotopic.Quotient.trans_refl,
         Path.Homotopic.Quotient.mk_symm, hω, FundamentalGroup.inv_def] } :
    Path (basepointLift x₀ : UniversalCover x₀) (g • (basepointLift x₀ : UniversalCover x₀))).symm

private theorem map_proj_deckPathOfRep {g : FundamentalGroup X x₀} (ω : Path x₀ x₀)
    (hω : Path.Homotopic.Quotient.mk ω = g.toPath) :
    ((deckPathOfRep ω hω).map (continuous_proj x₀)).cast
      ((proj_smul g (basepointLift x₀ : UniversalCover x₀)).trans (proj_basepointLift x₀)).symm
      (proj_basepointLift x₀).symm = ω := by
  ext t
  change proj (ofBasedPath x₀ ((BasedPath.ofPath ω.symm).initialSegmentFamily (σ t))) = ω t
  rw [proj_ofBasedPath, BasedPath.endpoint_initialSegmentFamily, BasedPath.ofPath_apply,
    Path.symm_apply, Function.comp_apply, unitInterval.symm_symm]

private lemma map_homotopyGroupTransport_of_eq {N A B : Type*} [Fintype N] [TopologicalSpace A]
    [TopologicalSpace B] {a b : A} {y₁ y₂ : B} (F : C(A, B)) (ha : F a = y₁) (hb : F b = y₂)
    (γ : Path a b) (u : HomotopyGroup N A a) :
    HomotopyGroup.map (x := b) (y := y₂) F hb (homotopyGroupTransport γ u) =
      homotopyGroupTransport ((γ.map F.continuous).cast ha.symm hb.symm)
        (HomotopyGroup.map (x := a) (y := y₁) F ha u) := by
  subst ha hb
  have hcast : (γ.map F.continuous).cast rfl rfl = γ.map F.continuous := by ext t; rfl
  rw [hcast]
  simpa only [homotopyGroupEquivOfPath_apply] using map_homotopyGroupEquivOfPath F γ u

/-- General path-transport naturality for $p_{x_0}$: for every finite $N$, $g \in \pi_1(X, x_0)$,
$u \in \pi_N(\widetilde{X}_{x_0}, g \bullet \tilde{x}_0)$, and path
$\Gamma \colon g \bullet \tilde{x}_0 \leadsto \tilde{x}_0$ in $\widetilde{X}_{x_0}$, pushing
$\Gamma_\#(u)$ along $p_{x_0}$ yields $[p_{x_0} \circ \Gamma] \cdot (p_{x_0})_*(u)$. -/
theorem map_proj_homotopyGroupTransport {N : Type*} [Fintype N] (g : FundamentalGroup X x₀)
    (u : HomotopyGroup N (UniversalCover x₀) (g • (basepointLift x₀ : UniversalCover x₀)))
    (Γ : Path (g • (basepointLift x₀ : UniversalCover x₀))
      (basepointLift x₀ : UniversalCover x₀)) :
    HomotopyGroup.map (x := (basepointLift x₀ : UniversalCover x₀)) (y := x₀)
        (⟨proj, continuous_proj x₀⟩ : C(UniversalCover x₀, X))
        (proj_basepointLift x₀) (homotopyGroupTransport Γ u) =
      (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk
          ((Γ.map (continuous_proj x₀)).cast
            ((proj_smul g (basepointLift x₀ : UniversalCover x₀)).trans
              (proj_basepointLift x₀)).symm
            (proj_basepointLift x₀).symm)) : FundamentalGroup X x₀) •
        HomotopyGroup.map (x := g • (basepointLift x₀ : UniversalCover x₀)) (y := x₀)
          (⟨proj, continuous_proj x₀⟩ : C(UniversalCover x₀, X))
          ((proj_smul g (basepointLift x₀ : UniversalCover x₀)).trans
            (proj_basepointLift x₀)) u := by
  rw [fundamentalGroup_smul_mk]
  exact map_homotopyGroupTransport_of_eq (a := g • (basepointLift x₀ : UniversalCover x₀))
    (b := (basepointLift x₀ : UniversalCover x₀)) ⟨proj, continuous_proj x₀⟩
    ((proj_smul g (basepointLift x₀ : UniversalCover x₀)).trans (proj_basepointLift x₀))
    (proj_basepointLift x₀) Γ u

/-- The left action of $\pi_1(X, x_0)$ on $\pi_N(\widetilde{X}_{x_0}, \tilde{x}_0)$ transporting
$(d_g)_*(\alpha)$ from $g \bullet \tilde{x}_0$ back to $\tilde{x}_0$ along
`deckBasepointPathClass g` (named to avoid overlapping `TauCeti.homotopyGroupSMul`). -/
def deckHomotopyAct {N : Type*} [Fintype N] (g : FundamentalGroup X x₀)
    (α : HomotopyGroup N (UniversalCover x₀) (basepointLift x₀ : UniversalCover x₀)) :
    HomotopyGroup N (UniversalCover x₀) (basepointLift x₀ : UniversalCover x₀) :=
  homotopyGroupTransportQuotient (deckBasepointPathClass g)
    (HomotopyGroup.map ⟨deckHomeomorph g, (deckHomeomorph g).continuous⟩
      (deckHomeomorph_apply g (basepointLift x₀ : UniversalCover x₀)) α)

/-- Defining formula for `UniversalCover.deckHomotopyAct`. -/
theorem deckHomotopyAct_def {N : Type*} [Fintype N] (g : FundamentalGroup X x₀)
    (α : HomotopyGroup N (UniversalCover x₀) (basepointLift x₀ : UniversalCover x₀)) :
    deckHomotopyAct g α =
      homotopyGroupTransportQuotient (deckBasepointPathClass g)
        (HomotopyGroup.map ⟨deckHomeomorph g, (deckHomeomorph g).continuous⟩
          (deckHomeomorph_apply g (basepointLift x₀ : UniversalCover x₀)) α) := (rfl)

end DeckTransportGeneral

section DeckEquivariance

variable {X : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X]
  [SemilocallySimplyConnectedSpace X] {x₀ : X}

/-- Because $\widetilde{X}_{x_0}$ is simply connected, there is at most one path-homotopy class
joining $g \bullet \tilde{x}_0$ to $\tilde{x}_0$. -/
theorem subsingleton_pathHomotopicQuotient_deckBasepoint (g : FundamentalGroup X x₀) :
    Subsingleton (Path.Homotopic.Quotient (g • (basepointLift x₀ : UniversalCover x₀))
      (basepointLift x₀ : UniversalCover x₀)) := inferInstance

/-- Every path-homotopy class in $\widetilde{X}_{x_0}$ from $g \bullet \tilde{x}_0$ to
$\tilde{x}_0$ equals `deckBasepointPathClass g`. -/
theorem pathHomotopicQuotient_eq_deckBasepointPathClass (g : FundamentalGroup X x₀)
    (q : Path.Homotopic.Quotient (g • (basepointLift x₀ : UniversalCover x₀))
      (basepointLift x₀ : UniversalCover x₀)) :
    q = deckBasepointPathClass g := Subsingleton.elim q (deckBasepointPathClass g)

/-- For every path $\Gamma \colon g \bullet \tilde{x}_0 \leadsto \tilde{x}_0$ in
$\widetilde{X}_{x_0}$, the projected loop $p_{x_0} \circ \Gamma$ represents $g \in
\pi_1(X, x_0)$. -/
theorem fromPath_map_proj_eq (g : FundamentalGroup X x₀)
    (Γ : Path (g • (basepointLift x₀ : UniversalCover x₀))
      (basepointLift x₀ : UniversalCover x₀)) :
    FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk
        ((Γ.map (continuous_proj x₀)).cast
          ((proj_smul g (basepointLift x₀ : UniversalCover x₀)).trans
            (proj_basepointLift x₀)).symm
          (proj_basepointLift x₀).symm)) = g := by
  obtain ⟨ω, hω⟩ := Quotient.exists_rep g.toPath
  have hhom : Γ.Homotopic (deckPathOfRep ω hω) :=
    SimplyConnectedSpace.paths_homotopic Γ (deckPathOfRep ω hω)
  have hmap : ((Γ.map (continuous_proj x₀)).cast
      ((proj_smul g (basepointLift x₀ : UniversalCover x₀)).trans (proj_basepointLift x₀)).symm
      (proj_basepointLift x₀).symm).Homotopic ω := by
    rw [← map_proj_deckPathOfRep ω hω]
    exact (hhom.map ⟨proj, continuous_proj x₀⟩).pathCast _ _
  apply CategoryTheory.End.ext
  exact (Path.Homotopic.Quotient.eq.mpr hmap).trans hω

private lemma map_injective_of_eq {M A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [Nonempty M] {p : A → B} (hp : IsCoveringMap p) {e : A} {b : B} (he : p e = b) :
    Function.Injective (HomotopyGroup.map (N := M) (x := e) ⟨p, hp.continuous⟩ he) := by
  subst he; exact HomotopyGroup.map_injective hp

private theorem injective_map_proj_basepointLift {M : Type*} :
    Function.Injective
      (HomotopyGroup.map (N := M) (x := (basepointLift x₀ : UniversalCover x₀)) (y := x₀)
        (⟨proj, continuous_proj x₀⟩ : C(UniversalCover x₀, X)) (proj_basepointLift x₀)) := by
  by_cases hM : Nonempty M
  · exact map_injective_of_eq (isCoveringMap x₀) (proj_basepointLift x₀)
  · have : IsEmpty M := not_nonempty_iff.mp hM
    have : Subsingleton
        (HomotopyGroup M (UniversalCover x₀) (basepointLift x₀ : UniversalCover x₀)) :=
      (homotopyGroupEquivZerothHomotopyOfIsEmpty M _).subsingleton_congr.mpr inferInstance
    exact Function.injective_of_subsingleton _

variable {N : Type*} [Fintype N]

/-- Transporting any $u \in \pi_N(\widetilde{X}_{x_0}, g \bullet \tilde{x}_0)$ along any path
$\Gamma \colon g \bullet \tilde{x}_0 \leadsto \tilde{x}_0$ in $\widetilde{X}_{x_0}$ maps under
$(p_{x_0})_*$ to $g \cdot (p_{x_0})_*(u)$. -/
theorem map_proj_homotopyGroupTransport_eq_smul (g : FundamentalGroup X x₀)
    (u : HomotopyGroup N (UniversalCover x₀) (g • (basepointLift x₀ : UniversalCover x₀)))
    (Γ : Path (g • (basepointLift x₀ : UniversalCover x₀))
      (basepointLift x₀ : UniversalCover x₀)) :
    HomotopyGroup.map (x := (basepointLift x₀ : UniversalCover x₀)) (y := x₀)
        (⟨proj, continuous_proj x₀⟩ : C(UniversalCover x₀, X))
        (proj_basepointLift x₀) (homotopyGroupTransport Γ u) =
      g • HomotopyGroup.map (x := g • (basepointLift x₀ : UniversalCover x₀)) (y := x₀)
        (⟨proj, continuous_proj x₀⟩ : C(UniversalCover x₀, X))
        ((proj_smul g (basepointLift x₀ : UniversalCover x₀)).trans
          (proj_basepointLift x₀)) u := by
  rw [map_proj_homotopyGroupTransport, fromPath_map_proj_eq]

/-- Along any path $\Gamma \colon g \bullet \tilde{x}_0 \leadsto \tilde{x}_0$ in
$\widetilde{X}_{x_0}$, `deckHomotopyAct g α` agrees with `homotopyGroupTransport Γ ((d_g)_*(α))`. -/
theorem deckHomotopyAct_eq_transport (g : FundamentalGroup X x₀)
    (α : HomotopyGroup N (UniversalCover x₀) (basepointLift x₀ : UniversalCover x₀))
    (Γ : Path (g • (basepointLift x₀ : UniversalCover x₀))
      (basepointLift x₀ : UniversalCover x₀)) :
    deckHomotopyAct g α =
      homotopyGroupTransport Γ
        (HomotopyGroup.map ⟨deckHomeomorph g, (deckHomeomorph g).continuous⟩
          (deckHomeomorph_apply g (basepointLift x₀ : UniversalCover x₀)) α) := by
  rw [deckHomotopyAct_def, ← pathHomotopicQuotient_eq_deckBasepointPathClass g (.mk Γ),
    homotopyGroupTransportQuotient_mk]

/-- Deck equivariance of $(p_{x_0})_*$: for every finite $N$, $g \in \pi_1(X, x_0)$, and
$\alpha \in \pi_N(\widetilde{X}_{x_0}, \tilde{x}_0)$,
$(p_{x_0})_*(\mathrm{deckHomotopyAct}\; g\; \alpha) = g \cdot (p_{x_0})_*(\alpha)$. -/
@[simp, grind =] theorem map_proj_deckHomotopyAct (g : FundamentalGroup X x₀)
    (α : HomotopyGroup N (UniversalCover x₀) (basepointLift x₀ : UniversalCover x₀)) :
    HomotopyGroup.map (x := (basepointLift x₀ : UniversalCover x₀)) (y := x₀)
        (⟨proj, continuous_proj x₀⟩ : C(UniversalCover x₀, X))
        (proj_basepointLift x₀) (deckHomotopyAct g α) =
      g • HomotopyGroup.map (x := (basepointLift x₀ : UniversalCover x₀)) (y := x₀)
        (⟨proj, continuous_proj x₀⟩ : C(UniversalCover x₀, X))
        (proj_basepointLift x₀) α := by
  obtain ⟨Γ, _⟩ := Path.Homotopic.Quotient.mk_surjective (deckBasepointPathClass g)
  rw [deckHomotopyAct_eq_transport g α Γ, map_proj_homotopyGroupTransport_eq_smul,
    HomotopyGroup.map_comp_apply]
  exact congrArg (g • ·) (HomotopyGroup.map_congr (ContinuousMap.ext (proj_deckHomeomorph g)) _ _ α)

/-- The identity element of $\pi_1(X, x_0)$ acts trivially under `deckHomotopyAct`. -/
@[simp, grind =] theorem deckHomotopyAct_one
    (α : HomotopyGroup N (UniversalCover x₀) (basepointLift x₀ : UniversalCover x₀)) :
    deckHomotopyAct (1 : FundamentalGroup X x₀) α = α := by
  apply injective_map_proj_basepointLift; rw [map_proj_deckHomotopyAct, one_smul]

/-- `deckHomotopyAct` is a left action of $\pi_1(X, x_0)$. -/
theorem deckHomotopyAct_mul (g h : FundamentalGroup X x₀)
    (α : HomotopyGroup N (UniversalCover x₀) (basepointLift x₀ : UniversalCover x₀)) :
    deckHomotopyAct (g * h) α = deckHomotopyAct g (deckHomotopyAct h α) := by
  apply injective_map_proj_basepointLift
  rw [map_proj_deckHomotopyAct, map_proj_deckHomotopyAct, map_proj_deckHomotopyAct, mul_smul]

/-- In positive dimensions (`[Nonempty N]`), `deckHomotopyAct g` preserves group multiplication. -/
@[simp, grind =] theorem deckHomotopyAct_mul_apply [Nonempty N] [DecidableEq N]
    (g : FundamentalGroup X x₀)
    (α β : HomotopyGroup N (UniversalCover x₀) (basepointLift x₀ : UniversalCover x₀)) :
    deckHomotopyAct g (α * β) = deckHomotopyAct g α * deckHomotopyAct g β := by
  apply injective_map_proj_basepointLift
  rw [map_proj_deckHomotopyAct, HomotopyGroup.map_mul, HomotopyGroup.map_mul,
    MulDistribMulAction.smul_mul, map_proj_deckHomotopyAct, map_proj_deckHomotopyAct]

/-- In positive dimensions (`[Nonempty N]`), `deckHomotopyAct g` preserves the identity element. -/
@[simp, grind =] theorem deckHomotopyAct_one_right [Nonempty N] [DecidableEq N]
    (g : FundamentalGroup X x₀) :
    deckHomotopyAct g
        (1 : HomotopyGroup N (UniversalCover x₀) (basepointLift x₀ : UniversalCover x₀)) = 1 := by
  apply injective_map_proj_basepointLift
  rw [map_proj_deckHomotopyAct, HomotopyGroup.map_one, MulDistribMulAction.smul_one]

/-- In positive dimensions (`[Nonempty N]`), `deckHomotopyAct` packages into a group homomorphism
$\pi_1(X, x_0) \to^* \mathrm{MulAut}(\pi_N(\widetilde{X}_{x_0}, \tilde{x}_0))$. -/
def deckHomotopyMulAut [Nonempty N] [DecidableEq N] (x₀ : X) :
    FundamentalGroup X x₀ →*
      MulAut (HomotopyGroup N (UniversalCover x₀) (basepointLift x₀ : UniversalCover x₀)) where
  toFun g :=
    { toFun := deckHomotopyAct g, invFun := deckHomotopyAct g⁻¹,
      left_inv := fun α ↦ by rw [← deckHomotopyAct_mul, inv_mul_cancel, deckHomotopyAct_one],
      right_inv := fun α ↦ by rw [← deckHomotopyAct_mul, mul_inv_cancel, deckHomotopyAct_one],
      map_mul' := deckHomotopyAct_mul_apply g }
  map_one' := MulEquiv.ext deckHomotopyAct_one
  map_mul' g h := MulEquiv.ext (deckHomotopyAct_mul g h)

/-- Defining formula for `UniversalCover.deckHomotopyMulAut`. -/
theorem deckHomotopyMulAut_def [Nonempty N] [DecidableEq N] (x₀ : X)
    (g : FundamentalGroup X x₀) :
    deckHomotopyMulAut (N := N) x₀ g =
      { toFun := deckHomotopyAct g, invFun := deckHomotopyAct g⁻¹,
        left_inv := fun α ↦ by rw [← deckHomotopyAct_mul, inv_mul_cancel, deckHomotopyAct_one],
        right_inv := fun α ↦ by rw [← deckHomotopyAct_mul, mul_inv_cancel, deckHomotopyAct_one],
        map_mul' := deckHomotopyAct_mul_apply g } := (rfl)

/-- Forward evaluation of `UniversalCover.deckHomotopyMulAut x₀ g`. -/
@[simp, grind =] theorem deckHomotopyMulAut_apply [Nonempty N] [DecidableEq N]
    (g : FundamentalGroup X x₀)
    (α : HomotopyGroup N (UniversalCover x₀) (basepointLift x₀ : UniversalCover x₀)) :
    deckHomotopyMulAut (N := N) x₀ g α = deckHomotopyAct g α := (rfl)

/-- Inverse evaluation of `UniversalCover.deckHomotopyMulAut x₀ g`. -/
@[simp, grind =] theorem deckHomotopyMulAut_symm_apply [Nonempty N] [DecidableEq N]
    (g : FundamentalGroup X x₀)
    (α : HomotopyGroup N (UniversalCover x₀) (basepointLift x₀ : UniversalCover x₀)) :
    (deckHomotopyMulAut (N := N) x₀ g).symm α = deckHomotopyAct g⁻¹ α := (rfl)

/-- For nontrivial $N$, `homotopyGroupBasepointMulEquiv x₀` is $\pi_1(X, x_0)$-equivariant. -/
theorem homotopyGroupBasepointMulEquiv_deckHomotopyAct [Nontrivial N]
    [DecidableEq N] (g : FundamentalGroup X x₀)
    (α : HomotopyGroup N (UniversalCover x₀) (basepointLift x₀ : UniversalCover x₀)) :
    homotopyGroupBasepointMulEquiv x₀ (deckHomotopyAct g α) =
      g • homotopyGroupBasepointMulEquiv x₀ α := by
  rw [homotopyGroupBasepointMulEquiv_apply, homotopyGroupBasepointMulEquiv_apply,
    map_proj_deckHomotopyAct]

/-- For every $n \in \mathbb{N}$, `homotopyGroupPiBasepointMulEquiv x₀ n` on $\pi_{n+2}$ is
$\pi_1(X, x_0)$-equivariant. -/
theorem homotopyGroupPiBasepointMulEquiv_deckHomotopyAct (n : ℕ)
    (g : FundamentalGroup X x₀)
    (α : π_ (n + 2) (UniversalCover x₀) (basepointLift x₀ : UniversalCover x₀)) :
    homotopyGroupPiBasepointMulEquiv x₀ n (deckHomotopyAct g α) =
      g • homotopyGroupPiBasepointMulEquiv x₀ n α :=
  homotopyGroupBasepointMulEquiv_deckHomotopyAct g α

end DeckEquivariance

section WeakEquivalenceAndContractibility

variable {X : Type*} [TopologicalSpace X] [PathConnectedSpace X] [LocallyPathConnectedSpace X]
  [SemilocallySimplyConnectedSpace X]

/-- Over a path-connected, locally path-connected, semilocally simply connected space $X$, the
projection $p_{x_0} \colon \widetilde{X}_{x_0} \to X$ is a weak homotopy equivalence iff $X$ is
simply connected. -/
@[simp, grind =] theorem isWeakHomotopyEquivalence_proj_iff (x₀ : X) :
    (⟨proj, continuous_proj x₀⟩ : C(UniversalCover x₀, X)).IsWeakHomotopyEquivalence ↔
      SimplyConnectedSpace X := by
  refine ⟨fun hf ↦ ?_, fun _ ↦ ?_⟩
  · have : Subsingleton (FundamentalGroup X x₀) :=
      (Equiv.ofBijective _ (hf.mapOfEq_bijective (proj_basepointLift x₀))).subsingleton_congr.mp
        inferInstance
    exact TauCeti.simplyConnectedSpace_of_subsingleton_fundamentalGroup x₀
  · have h : (⟨proj, continuous_proj x₀⟩ : C(UniversalCover x₀, X)) =
        (projHomeomorph x₀).toHomotopyEquiv.toFun :=
      ContinuousMap.ext fun e ↦ (projHomeomorph_apply x₀ e).symm
    rw [h]
    exact (projHomeomorph x₀).toHomotopyEquiv.isWeakHomotopyEquivalence

/-- For a path-connected, locally path-connected, semilocally simply connected Hausdorff CW complex
$X$ on `Set.univ`, $X$ is aspherical at $x_0$ iff $\widetilde{X}_{x_0}$ is contractible. -/
@[grind =] theorem isAspherical_iff_contractibleSpace [T2Space X]
    [CWComplex (univ : Set X)] (x₀ : X) :
    IsAspherical X x₀ ↔ ContractibleSpace (UniversalCover x₀) :=
  ⟨(isCoveringMap x₀).contractibleSpace_of_isAspherical (proj_basepointLift x₀),
    fun _ ↦ (isCoveringMap x₀).isAspherical_of_subsingleton_homotopyGroup proj_surjective
      (proj_basepointLift x₀) fun _ ↦ inferInstance⟩

end WeakEquivalenceAndContractibility

section SimplyConnectedCWType

variable {X : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X] [SimplyConnectedSpace X]
  [CWType X]

/-- When $X$ is simply connected, locally path-connected, and has CW type, $\widetilde{X}_{x_0}$
also has CW type. -/
theorem cwType_of_simplyConnectedSpace (x₀ : X) : CWType (UniversalCover x₀) :=
  (projHomeomorph x₀).cwType

/-- When $X$ is simply connected, locally path-connected, and has CW type,
$p_{x_0} \colon \widetilde{X}_{x_0} \to X$ upgrades to a homotopy equivalence
$\widetilde{X}_{x_0} \simeq_h X$ with forward map $p_{x_0}$. -/
def projHomotopyEquiv (x₀ : X) : UniversalCover x₀ ≃ₕ X :=
  have := cwType_of_simplyConnectedSpace x₀
  ((isWeakHomotopyEquivalence_proj_iff x₀).mpr inferInstance).homotopyEquiv

/-- Defining formula for `UniversalCover.projHomotopyEquiv`. -/
theorem projHomotopyEquiv_def (x₀ : X) :
    projHomotopyEquiv x₀ =
      (have := cwType_of_simplyConnectedSpace x₀
       ((isWeakHomotopyEquivalence_proj_iff x₀).mpr inferInstance).homotopyEquiv) := (rfl)

/-- Forward continuous map of `UniversalCover.projHomotopyEquiv x₀`. -/
@[simp, grind =] theorem projHomotopyEquiv_toFun (x₀ : X) :
    (projHomotopyEquiv x₀).toFun = (⟨proj, continuous_proj x₀⟩ : C(UniversalCover x₀, X)) := by
  have := cwType_of_simplyConnectedSpace x₀
  rw [projHomotopyEquiv_def, ContinuousMap.IsWeakHomotopyEquivalence.homotopyEquiv_toFun]

end SimplyConnectedCWType

section SimplyConnectedCover

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] [SimplyConnectedSpace E]
  [LocallyPathConnectedSpace E] [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X]
  {p : E → X}

/-- Any covering map $p \colon E \to X$ from a simply connected, locally path-connected space $E$
onto a locally path-connected, semilocally simply connected space $X$ identifies $E$ with the
based-path universal cover $\widetilde{X}_{p(e_0)}$ via a pointed homeomorphism over $X$ sending
$e_0$ to $\widetilde{p(e_0)}$. -/
def homeomorphOfSimplyConnected (hp : IsCoveringMap p) (e₀ : E) :
    E ≃ₜ UniversalCover (p e₀) :=
  IsCoveringMap.totalSpaceHomeomorphOfRangeEq hp (isCoveringMap (p e₀))
    (rfl : p e₀ = p e₀) (proj_basepointLift (p e₀))
    (by
      rw [TauCeti.FundamentalGroup.mapOfEq_range_eq_bot_of_subsingleton,
        TauCeti.FundamentalGroup.mapOfEq_range_eq_bot_of_subsingleton])

/-- Defining formula for `UniversalCover.homeomorphOfSimplyConnected`. -/
theorem homeomorphOfSimplyConnected_def (hp : IsCoveringMap p) (e₀ : E) :
    homeomorphOfSimplyConnected hp e₀ =
      IsCoveringMap.totalSpaceHomeomorphOfRangeEq hp (isCoveringMap (p e₀))
        (rfl : p e₀ = p e₀) (proj_basepointLift (p e₀))
        (by
          rw [TauCeti.FundamentalGroup.mapOfEq_range_eq_bot_of_subsingleton,
            TauCeti.FundamentalGroup.mapOfEq_range_eq_bot_of_subsingleton]) := (rfl)

/-- `UniversalCover.homeomorphOfSimplyConnected hp e₀` sends `e₀` to `basepointLift (p e₀)`. -/
@[simp, grind =] theorem homeomorphOfSimplyConnected_apply_self (hp : IsCoveringMap p) (e₀ : E) :
    homeomorphOfSimplyConnected hp e₀ e₀ = (basepointLift (p e₀) : UniversalCover (p e₀)) :=
  IsCoveringMap.totalSpaceHomeomorphOfRangeEq_apply_basepoint hp (isCoveringMap (p e₀))
    (rfl : p e₀ = p e₀) (proj_basepointLift (p e₀)) _

/-- `UniversalCover.homeomorphOfSimplyConnected hp e₀` covers `p` via `proj`. -/
@[simp, grind =] theorem proj_homeomorphOfSimplyConnected (hp : IsCoveringMap p) (e₀ e : E) :
    proj (homeomorphOfSimplyConnected hp e₀ e) = p e :=
  IsCoveringMap.comp_totalSpaceHomeomorphOfRangeEq_apply hp (isCoveringMap (p e₀))
    (rfl : p e₀ = p e₀) (proj_basepointLift (p e₀)) _ e

/-- The inverse of `UniversalCover.homeomorphOfSimplyConnected hp e₀` sends `basepointLift (p e₀)`
to `e₀`. -/
theorem homeomorphOfSimplyConnected_symm_basepointLift (hp : IsCoveringMap p) (e₀ : E) :
    (homeomorphOfSimplyConnected hp e₀).symm (basepointLift (p e₀) : UniversalCover (p e₀)) = e₀ :=
  IsCoveringMap.totalSpaceHomeomorphOfRangeEq_symm_apply_basepoint hp (isCoveringMap (p e₀))
    (rfl : p e₀ = p e₀) (proj_basepointLift (p e₀)) _

/-- The inverse of `UniversalCover.homeomorphOfSimplyConnected hp e₀` covers `proj` via `p`. -/
theorem apply_homeomorphOfSimplyConnected_symm (hp : IsCoveringMap p) (e₀ : E)
    (u : UniversalCover (p e₀)) :
    p ((homeomorphOfSimplyConnected hp e₀).symm u) = proj u :=
  IsCoveringMap.comp_totalSpaceHomeomorphOfRangeEq_symm_apply hp (isCoveringMap (p e₀))
    (rfl : p e₀ = p e₀) (proj_basepointLift (p e₀)) _ u

/-- Uniqueness of the pointed universal-cover homeomorphism `homeomorphOfSimplyConnected`: any
continuous map $f \colon E \to \widetilde{X}_{p(e_0)}$ sending $e_0$ to $\widetilde{p(e_0)}$ and
covering $p$ equals `homeomorphOfSimplyConnected hp e₀`. -/
theorem eq_homeomorphOfSimplyConnected (hp : IsCoveringMap p) (e₀ : E)
    {f : C(E, UniversalCover (p e₀))}
    (hf₀ : f e₀ = (basepointLift (p e₀) : UniversalCover (p e₀)))
    (hfc : proj ∘ f = p) :
    f = (homeomorphOfSimplyConnected hp e₀ : C(E, UniversalCover (p e₀))) :=
  IsCoveringMap.eq_totalSpaceHomeomorphOfRangeEq hp (isCoveringMap (p e₀))
    (rfl : p e₀ = p e₀) (proj_basepointLift (p e₀)) _ hf₀ hfc

end SimplyConnectedCover

end TauCeti.UniversalCover

namespace TauCeti

private theorem stronglyLocallyContractibleSpace_sphere {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (d : ℕ) [Fact (finrank ℝ E = d + 1)] :
    StronglyLocallyContractibleSpace (sphere (0 : E) 1) :=
  have := (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin d))).stronglyLocallyContractibleSpace
  have := EuclideanSpace.instChartedSpaceSphere (E := E) (n := d)
  ChartedSpace.stronglyLocallyContractibleSpace (EuclideanSpace ℝ (Fin d)) (sphere (0 : E) 1)

end TauCeti

/-! ### 2. Real projective spaces -/

namespace TauCeti.RealProjectiveSpace

/-- Real projective space $\mathbb{RP}^n$ is strongly locally contractible for every $n \in
\mathbb{N}$, via its homeomorphism with $\mathbb{P}_{\mathbb{R}}(\mathbb{R}^{n+1})$. -/
instance instStronglyLocallyContractibleSpace (n : ℕ) :
    StronglyLocallyContractibleSpace (RealProjectiveSpace n) :=
  have := (modelWithCornersSelf ℝ (Fin n → ℝ)).stronglyLocallyContractibleSpace
  have := ChartedSpace.stronglyLocallyContractibleSpace (Fin n → ℝ) (ℙ ℝ (Fin (n + 1) → ℝ))
  (homeomorphProjectivization n).isOpenEmbedding.stronglyLocallyContractibleSpace

/-- Real projective space $\mathbb{RP}^n$ is locally path-connected for every $n \in \mathbb{N}$. -/
instance instLocallyPathConnectedSpace (n : ℕ) :
    LocallyPathConnectedSpace (RealProjectiveSpace n) := inferInstance

/-- Real projective space $\mathbb{RP}^n$ is semilocally simply connected for every $n \in
\mathbb{N}$. -/
instance instSemilocallySimplyConnectedSpace (n : ℕ) :
    SemilocallySimplyConnectedSpace (RealProjectiveSpace n) := inferInstance

section UniversalCoverHomeomorph

variable {n : ℕ}

/-- The Euclidean unit sphere $S^n \subseteq \mathbb{R}^{n+1}$ is strongly locally contractible. -/
scoped instance instStronglyLocallyContractibleSpaceSphereReal (n : ℕ) :
    StronglyLocallyContractibleSpace (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  stronglyLocallyContractibleSpace_sphere n

/-- For $n \ge 2$ and $v \in S^n \subseteq \mathbb{R}^{n+1}$, the antipodal covering map
$q_n \colon S^n \to \mathbb{RP}^n$ identifies $S^n$ with $\widetilde{(\mathbb{RP}^n)}_{[v]}$ via a
pointed homeomorphism sending $v$ to $\widetilde{[v]}$ over $\mathbb{RP}^n$. -/
def sphereHomeomorphUniversalCover (hn : 2 ≤ n)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ≃ₜ UniversalCover (mk n v) :=
  have := simplyConnectedSpace_sphere_euclideanSpace hn
  UniversalCover.homeomorphOfSimplyConnected (isCoveringMap_mk n) v

/-- Defining formula for `RealProjectiveSpace.sphereHomeomorphUniversalCover`. -/
theorem sphereHomeomorphUniversalCover_def (hn : 2 ≤ n)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    sphereHomeomorphUniversalCover hn v =
      (have := simplyConnectedSpace_sphere_euclideanSpace hn
       UniversalCover.homeomorphOfSimplyConnected (isCoveringMap_mk n) v) := (rfl)

/-- `RealProjectiveSpace.sphereHomeomorphUniversalCover hn v` sends `v` to
`UniversalCover.basepointLift (mk n v)`. -/
@[simp, grind =] theorem sphereHomeomorphUniversalCover_apply_self (hn : 2 ≤ n)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    sphereHomeomorphUniversalCover hn v v =
      (UniversalCover.basepointLift (mk n v) : UniversalCover (mk n v)) :=
  have := simplyConnectedSpace_sphere_euclideanSpace hn
  UniversalCover.homeomorphOfSimplyConnected_apply_self (isCoveringMap_mk n) v

/-- `RealProjectiveSpace.sphereHomeomorphUniversalCover hn v` covers `mk n` via
`UniversalCover.proj`. -/
@[simp, grind =] theorem proj_sphereHomeomorphUniversalCover (hn : 2 ≤ n)
    (v w : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (sphereHomeomorphUniversalCover hn v w).proj = mk n w :=
  have := simplyConnectedSpace_sphere_euclideanSpace hn
  UniversalCover.proj_homeomorphOfSimplyConnected (isCoveringMap_mk n) v w

/-- The inverse of `RealProjectiveSpace.sphereHomeomorphUniversalCover hn v` sends
`UniversalCover.basepointLift (mk n v)` back to `v`. -/
theorem sphereHomeomorphUniversalCover_symm_basepointLift (hn : 2 ≤ n)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (sphereHomeomorphUniversalCover hn v).symm
        (UniversalCover.basepointLift (mk n v) : UniversalCover (mk n v)) = v :=
  have := simplyConnectedSpace_sphere_euclideanSpace hn
  UniversalCover.homeomorphOfSimplyConnected_symm_basepointLift (isCoveringMap_mk n) v

/-- The inverse of `RealProjectiveSpace.sphereHomeomorphUniversalCover hn v` covers
`UniversalCover.proj` via `mk n`. -/
@[simp, grind =] theorem mk_sphereHomeomorphUniversalCover_symm (hn : 2 ≤ n)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (u : UniversalCover (mk n v)) :
    mk n ((sphereHomeomorphUniversalCover hn v).symm u) = u.proj :=
  have := simplyConnectedSpace_sphere_euclideanSpace hn
  UniversalCover.apply_homeomorphOfSimplyConnected_symm (isCoveringMap_mk n) v u

/-- Uniqueness of the pointed universal-cover homeomorphism `sphereHomeomorphUniversalCover`. -/
theorem eq_sphereHomeomorphUniversalCover (hn : 2 ≤ n)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    {g : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, UniversalCover (mk n v))}
    (hg₀ : g v = (UniversalCover.basepointLift (mk n v) : UniversalCover (mk n v)))
    (hgc : UniversalCover.proj ∘ g = mk n) :
    g = (sphereHomeomorphUniversalCover hn v : C(_, _)) :=
  have := simplyConnectedSpace_sphere_euclideanSpace hn
  UniversalCover.eq_homeomorphOfSimplyConnected (isCoveringMap_mk n) v hg₀ hgc

end UniversalCoverHomeomorph

section HigherHomotopy

/-- For every $n \in \mathbb{N}$, nontrivial $N$, and $v \in S^n \subseteq \mathbb{R}^{n+1}$,
$q_n \colon S^n \to \mathbb{RP}^n$ induces a group isomorphism
$\pi_N(S^n, v) \simeq^* \pi_N(\mathbb{RP}^n, [v])$. -/
def mkHomotopyGroupMulEquiv (n : ℕ) {N : Type*} [DecidableEq N] [Nontrivial N]
    (v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    HomotopyGroup N (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) v ≃*
      HomotopyGroup N (RealProjectiveSpace n) (mk n v) :=
  IsCoveringMap.homotopyGroupMulEquiv (isCoveringMap_mk n) v

/-- Defining formula for `RealProjectiveSpace.mkHomotopyGroupMulEquiv`. -/
theorem mkHomotopyGroupMulEquiv_def (n : ℕ) {N : Type*} [DecidableEq N] [Nontrivial N]
    (v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    mkHomotopyGroupMulEquiv (N := N) n v =
      IsCoveringMap.homotopyGroupMulEquiv (isCoveringMap_mk n) v := (rfl)

/-- Forward evaluation of `RealProjectiveSpace.mkHomotopyGroupMulEquiv n v`. -/
@[simp, grind =] theorem mkHomotopyGroupMulEquiv_apply (n : ℕ) {N : Type*} [DecidableEq N]
    [Nontrivial N] (v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (a : HomotopyGroup N (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) v) :
    mkHomotopyGroupMulEquiv n v a =
      HomotopyGroup.map (⟨mk n, continuous_mk n⟩ : C(_, _)) rfl a := by
  rw [mkHomotopyGroupMulEquiv_def, IsCoveringMap.homotopyGroupMulEquiv_apply]

/-- For every $n, r \in \mathbb{N}$ and $v \in S^n$, $q_n$ induces a group isomorphism
$\pi_{r+2}(S^n, v) \simeq^* \pi_{r+2}(\mathbb{RP}^n, [v])$. -/
def mkPiMulEquiv (n r : ℕ) (v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    π_ (r + 2) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) v ≃*
      π_ (r + 2) (RealProjectiveSpace n) (mk n v) :=
  IsCoveringMap.homotopyGroupPiMulEquiv (isCoveringMap_mk n) v r

/-- Defining formula for `RealProjectiveSpace.mkPiMulEquiv`. -/
theorem mkPiMulEquiv_def (n r : ℕ) (v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    mkPiMulEquiv n r v = IsCoveringMap.homotopyGroupPiMulEquiv (isCoveringMap_mk n) v r := (rfl)

/-- Forward evaluation of `RealProjectiveSpace.mkPiMulEquiv n r v`. -/
@[simp, grind =] theorem mkPiMulEquiv_apply (n r : ℕ)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (a : π_ (r + 2) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) v) :
    mkPiMulEquiv n r v a = HomotopyGroup.map (⟨mk n, continuous_mk n⟩ : C(_, _)) rfl a := by
  rw [mkPiMulEquiv_def, IsCoveringMap.homotopyGroupPiMulEquiv_apply]

/-- Zero-dimensional real projective space $\mathbb{RP}^0$ is aspherical at every point. -/
theorem isAspherical_zero (x : RealProjectiveSpace 0) : IsAspherical (RealProjectiveSpace 0) x :=
  IsAspherical.mk inferInstance fun _ ↦ inferInstance

/-- The real projective line $\mathbb{RP}^1$ is aspherical at every point. -/
theorem isAspherical_one (x : RealProjectiveSpace 1) : IsAspherical (RealProjectiveSpace 1) x :=
  IsAspherical.mk inferInstance fun _ ↦
    (HomotopyGroup.homeomorphEquiv Line.homeomorphCircle x).subsingleton_congr.mpr inferInstance

/-- For $n \le 1$, every higher homotopy group $\pi_{r+2}(\mathbb{RP}^n, x)$ vanishes. -/
theorem subsingleton_pi_of_le_one {n : ℕ} (hn : n ≤ 1) (r : ℕ) (x : RealProjectiveSpace n) :
    Subsingleton (π_ (r + 2) (RealProjectiveSpace n) x) := by
  rcases n with _ | _ | m
  · exact (isAspherical_zero x).subsingleton_homotopyGroup r
  · exact (isAspherical_one x).subsingleton_homotopyGroup r
  · omega

/-- For $r + 2 < n$, $\pi_{r+2}(\mathbb{RP}^n, x)$ vanishes at every $x \in \mathbb{RP}^n$. -/
theorem subsingleton_pi_of_lt {n r : ℕ} (hr : r + 2 < n) (x : RealProjectiveSpace n) :
    Subsingleton (π_ (r + 2) (RealProjectiveSpace n) x) := by
  obtain ⟨v, rfl⟩ := mk_surjective n x
  have : Subsingleton (π_ (r + 2) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) v) :=
    subsingleton_homotopyGroup_sphere_of_lt (finrank_euclideanSpace_fin (n := n + 1))
      (by simpa using hr) v
  exact (mkPiMulEquiv n r v).toEquiv.subsingleton_congr.mp inferInstance

/-- For every $n \in \mathbb{N}$ and $x \in \mathbb{RP}^{n+2}$, $\pi_{n+2}(\mathbb{RP}^{n+2}, x)
\simeq^+ \mathbb{Z}$. -/
def piSuccAddEquiv (n : ℕ) (x : RealProjectiveSpace (n + 2)) :
    Additive (π_ (n + 2) (RealProjectiveSpace (n + 2)) x) ≃+ ℤ :=
  let v := (mk_surjective (n + 2) x).choose
  have hv : mk (n + 2) v = x := (mk_surjective (n + 2) x).choose_spec
  ((HomotopyGroup.homeomorphMulEquivOfEq (Homeomorph.refl _) hv.symm).trans
    (mkPiMulEquiv (n + 2) n v).symm).toAdditive.trans
    (homotopyGroupSphereAddEquiv (EuclideanSpace.basisFun (Fin (n + 3)) ℝ) v)

/-- Defining formula for `RealProjectiveSpace.piSuccAddEquiv`. -/
theorem piSuccAddEquiv_def (n : ℕ) (x : RealProjectiveSpace (n + 2)) :
    piSuccAddEquiv n x =
      (let v := (mk_surjective (n + 2) x).choose
       have hv : mk (n + 2) v = x := (mk_surjective (n + 2) x).choose_spec
       ((HomotopyGroup.homeomorphMulEquivOfEq (Homeomorph.refl _) hv.symm).trans
         (mkPiMulEquiv (n + 2) n v).symm).toAdditive.trans
         (homotopyGroupSphereAddEquiv (EuclideanSpace.basisFun (Fin (n + 3)) ℝ) v)) := (rfl)

/-- For every $n \in \mathbb{N}$ and $x \in \mathbb{RP}^{n+2}$, $\pi_{n+2}(\mathbb{RP}^{n+2}, x)$ is
nontrivial. -/
theorem nontrivial_piSucc (n : ℕ) (x : RealProjectiveSpace (n + 2)) :
    Nontrivial (π_ (n + 2) (RealProjectiveSpace (n + 2)) x) :=
  (Additive.ofMul.trans (piSuccAddEquiv n x).toEquiv).nontrivial

/-- Real projective space $\mathbb{RP}^{n+2}$ is not aspherical at any point. -/
theorem not_isAspherical_succ (n : ℕ) (x : RealProjectiveSpace (n + 2)) :
    ¬ IsAspherical (RealProjectiveSpace (n + 2)) x := by
  intro h
  have := h.subsingleton_homotopyGroup n
  have := nontrivial_piSucc n x
  exact false_of_nontrivial_of_subsingleton (π_ (n + 2) (RealProjectiveSpace (n + 2)) x)

/-- For $n \ge 2$, real projective space $\mathbb{RP}^n$ is not aspherical at any point. -/
theorem not_isAspherical_of_two_le {n : ℕ} (hn : 2 ≤ n) (x : RealProjectiveSpace n) :
    ¬ IsAspherical (RealProjectiveSpace n) x := by
  rcases n with _ | _ | m <;> [omega; omega; exact not_isAspherical_succ m x]

/-- Real projective space $\mathbb{RP}^n$ is aspherical at $x$ if and only if $n \le 1$. -/
@[simp, grind =] theorem isAspherical_iff {n : ℕ} (x : RealProjectiveSpace n) :
    IsAspherical (RealProjectiveSpace n) x ↔ n ≤ 1 := by
  rcases n with _ | _ | m
  · exact ⟨fun _ ↦ Nat.zero_le 1, fun _ ↦ isAspherical_zero x⟩
  · exact ⟨fun _ ↦ le_rfl, fun _ ↦ isAspherical_one x⟩
  · exact ⟨fun h ↦ False.elim (not_isAspherical_succ m x h), fun h ↦ by omega⟩

/-- Via the Hopf fibration and $S^2 \to \mathbb{RP}^2$, $\pi_3(\mathbb{RP}^2, x) \simeq^+
\mathbb{Z}$ for every $x \in \mathbb{RP}^2$. -/
def piThreeTwoAddEquiv (x : RealProjectiveSpace 2) :
    Additive (π_ 3 (RealProjectiveSpace 2) x) ≃+ ℤ :=
  let v := (mk_surjective 2 x).choose
  have hv : mk 2 v = x := (mk_surjective 2 x).choose_spec
  ((HomotopyGroup.homeomorphMulEquivOfEq (Homeomorph.refl _) hv.symm).trans
    (mkPiMulEquiv 2 1 v).symm).toAdditive.trans (piThreeSphereTwoAddEquiv v)

/-- Defining formula for `RealProjectiveSpace.piThreeTwoAddEquiv`. -/
theorem piThreeTwoAddEquiv_def (x : RealProjectiveSpace 2) :
    piThreeTwoAddEquiv x =
      (let v := (mk_surjective 2 x).choose
       have hv : mk 2 v = x := (mk_surjective 2 x).choose_spec
       ((HomotopyGroup.homeomorphMulEquivOfEq (Homeomorph.refl _) hv.symm).trans
         (mkPiMulEquiv 2 1 v).symm).toAdditive.trans (piThreeSphereTwoAddEquiv v)) := (rfl)

/-- Combining the antipodal covering isomorphisms for $\mathbb{RP}^3$ and $\mathbb{RP}^2$ with the
Hopf isomorphism $\pi_4(S^3) \simeq^* \pi_4(S^2)$ gives
$\pi_4(\mathbb{RP}^3, x) \simeq^* \pi_4(\mathbb{RP}^2, x')$. -/
def piFourThreeMulEquiv (x : RealProjectiveSpace 3) (x' : RealProjectiveSpace 2) :
    π_ 4 (RealProjectiveSpace 3) x ≃* π_ 4 (RealProjectiveSpace 2) x' :=
  have := simplyConnectedSpace_sphere_euclideanSpace (n := 2) (by decide)
  let w := (mk_surjective 3 x).choose
  have hw : mk 3 w = x := (mk_surjective 3 x).choose_spec
  let v := (mk_surjective 2 x').choose
  have hv : mk 2 v = x' := (mk_surjective 2 x').choose_spec
  ((((HomotopyGroup.homeomorphMulEquivOfEq (Homeomorph.refl _) hw.symm).trans
    (mkPiMulEquiv 3 2 w).symm).trans (sphere3ToSphere2PiMulEquiv 1 w)).trans
    (homotopyGroupMulEquivOfPath (PathConnectedSpace.somePath (euclideanHopfMap w) v))).trans
    ((mkPiMulEquiv 2 2 v).trans (HomotopyGroup.homeomorphMulEquivOfEq (Homeomorph.refl _) hv))

/-- Defining formula for `RealProjectiveSpace.piFourThreeMulEquiv`. -/
theorem piFourThreeMulEquiv_def (x : RealProjectiveSpace 3) (x' : RealProjectiveSpace 2) :
    piFourThreeMulEquiv x x' =
      (have := simplyConnectedSpace_sphere_euclideanSpace (n := 2) (by decide)
       let w := (mk_surjective 3 x).choose
       have hw : mk 3 w = x := (mk_surjective 3 x).choose_spec
       let v := (mk_surjective 2 x').choose
       have hv : mk 2 v = x' := (mk_surjective 2 x').choose_spec
       ((((HomotopyGroup.homeomorphMulEquivOfEq (Homeomorph.refl _) hw.symm).trans
         (mkPiMulEquiv 3 2 w).symm).trans (sphere3ToSphere2PiMulEquiv 1 w)).trans
         (homotopyGroupMulEquivOfPath (PathConnectedSpace.somePath (euclideanHopfMap w) v))).trans
         ((mkPiMulEquiv 2 2 v).trans
           (HomotopyGroup.homeomorphMulEquivOfEq (Homeomorph.refl _) hv))) := (rfl)

end HigherHomotopy

end TauCeti.RealProjectiveSpace

/-! ### 3. Lens spaces -/

namespace TauCeti.LensSpace

section LocalStructure

variable (m : ℕ) [NeZero m] {k : ℕ} (ℓ : Fin (k + 1) → (ZMod m)ˣ)

/-- Every lens space $L(m; \ell_0, \dots, \ell_k)$ is strongly locally contractible as a manifold
modelled on $\mathbb{R}^{2k+1}$. -/
instance instStronglyLocallyContractibleSpace :
    StronglyLocallyContractibleSpace (LensSpace m ℓ) :=
  have := (modelWithCornersSelf ℝ
    (EuclideanSpace ℝ (Fin (2 * k + 1)))).stronglyLocallyContractibleSpace
  ChartedSpace.stronglyLocallyContractibleSpace (EuclideanSpace ℝ (Fin (2 * k + 1)))
    (LensSpace m ℓ)

/-- Every lens space $L(m; \ell_0, \dots, \ell_k)$ is locally path-connected. -/
instance instLocallyPathConnectedSpace : LocallyPathConnectedSpace (LensSpace m ℓ) :=
  inferInstance

/-- Every lens space $L(m; \ell_0, \dots, \ell_k)$ is semilocally simply connected. -/
instance instSemilocallySimplyConnectedSpace : SemilocallySimplyConnectedSpace (LensSpace m ℓ) :=
  inferInstance

end LocalStructure

section UniversalCoverHomeomorph

variable (m : ℕ) [NeZero m] {k : ℕ} (ℓ : Fin (k + 1) → (ZMod m)ˣ)

/-- The odd-dimensional unit sphere $S^{2k+1} \subseteq \mathbb{C}^{k+1}$ is strongly locally
contractible. -/
scoped instance instStronglyLocallyContractibleSpaceSphereComplex (k : ℕ) :
    StronglyLocallyContractibleSpace (sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1) :=
  stronglyLocallyContractibleSpace_sphere (2 * k + 1)

/-- For $k \ge 1$ and $w \in S^{2k+1} \subseteq \mathbb{C}^{k+1}$, the cyclic quotient covering map
$\pi_{m, \ell} \colon S^{2k+1} \to L(m; \ell)$ identifies $S^{2k+1}$ with
$\widetilde{L(m; \ell)}_{[w]}$ via a pointed homeomorphism sending $w$ to $\widetilde{[w]}$. -/
def sphereHomeomorphUniversalCover (hk : 1 ≤ k)
    (w : sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1) :
    sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1 ≃ₜ UniversalCover (mk m ℓ w) :=
  have := simplyConnectedSpace_sphere_euclideanSpace_complex hk
  UniversalCover.homeomorphOfSimplyConnected (isCoveringMap_mk m ℓ) w

/-- Defining formula for `LensSpace.sphereHomeomorphUniversalCover`. -/
theorem sphereHomeomorphUniversalCover_def (hk : 1 ≤ k)
    (w : sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1) :
    sphereHomeomorphUniversalCover m ℓ hk w =
      (have := simplyConnectedSpace_sphere_euclideanSpace_complex hk
       UniversalCover.homeomorphOfSimplyConnected (isCoveringMap_mk m ℓ) w) := (rfl)

/-- `LensSpace.sphereHomeomorphUniversalCover m ℓ hk w` sends `w` to
`UniversalCover.basepointLift (mk m ℓ w)`. -/
@[simp, grind =] theorem sphereHomeomorphUniversalCover_apply_self (hk : 1 ≤ k)
    (w : sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1) :
    sphereHomeomorphUniversalCover m ℓ hk w w =
      (UniversalCover.basepointLift (mk m ℓ w) : UniversalCover (mk m ℓ w)) :=
  have := simplyConnectedSpace_sphere_euclideanSpace_complex hk
  UniversalCover.homeomorphOfSimplyConnected_apply_self (isCoveringMap_mk m ℓ) w

/-- `LensSpace.sphereHomeomorphUniversalCover m ℓ hk w` covers `mk m ℓ` via
`UniversalCover.proj`. -/
@[simp, grind =] theorem proj_sphereHomeomorphUniversalCover (hk : 1 ≤ k)
    (w z : sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1) :
    (sphereHomeomorphUniversalCover m ℓ hk w z).proj = mk m ℓ z :=
  have := simplyConnectedSpace_sphere_euclideanSpace_complex hk
  UniversalCover.proj_homeomorphOfSimplyConnected (isCoveringMap_mk m ℓ) w z

/-- The inverse of `LensSpace.sphereHomeomorphUniversalCover m ℓ hk w` sends
`UniversalCover.basepointLift (mk m ℓ w)` back to `w`. -/
theorem sphereHomeomorphUniversalCover_symm_basepointLift (hk : 1 ≤ k)
    (w : sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1) :
    (sphereHomeomorphUniversalCover m ℓ hk w).symm
        (UniversalCover.basepointLift (mk m ℓ w) : UniversalCover (mk m ℓ w)) = w :=
  have := simplyConnectedSpace_sphere_euclideanSpace_complex hk
  UniversalCover.homeomorphOfSimplyConnected_symm_basepointLift (isCoveringMap_mk m ℓ) w

/-- The inverse of `LensSpace.sphereHomeomorphUniversalCover m ℓ hk w` covers `UniversalCover.proj`
via `mk m ℓ`. -/
@[simp, grind =] theorem mk_sphereHomeomorphUniversalCover_symm (hk : 1 ≤ k)
    (w : sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1) (u : UniversalCover (mk m ℓ w)) :
    mk m ℓ ((sphereHomeomorphUniversalCover m ℓ hk w).symm u) = u.proj :=
  have := simplyConnectedSpace_sphere_euclideanSpace_complex hk
  UniversalCover.apply_homeomorphOfSimplyConnected_symm (isCoveringMap_mk m ℓ) w u

/-- Uniqueness of the pointed universal-cover homeomorphism `sphereHomeomorphUniversalCover` for
lens spaces. -/
theorem eq_sphereHomeomorphUniversalCover (hk : 1 ≤ k)
    (w : sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1)
    {g : C(sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1, UniversalCover (mk m ℓ w))}
    (hg₀ : g w = (UniversalCover.basepointLift (mk m ℓ w) : UniversalCover (mk m ℓ w)))
    (hgc : UniversalCover.proj ∘ g = mk m ℓ) :
    g = (sphereHomeomorphUniversalCover m ℓ hk w : C(_, _)) :=
  have := simplyConnectedSpace_sphere_euclideanSpace_complex hk
  UniversalCover.eq_homeomorphOfSimplyConnected (isCoveringMap_mk m ℓ) w hg₀ hgc

end UniversalCoverHomeomorph

section HigherHomotopy

variable (m : ℕ) [NeZero m]

/-- For every $k \in \mathbb{N}$, nontrivial $N$, and $w \in S^{2k+1} \subseteq \mathbb{C}^{k+1}$,
$\pi_{m, \ell} \colon S^{2k+1} \to L(m; \ell)$ induces a group isomorphism
$\pi_N(S^{2k+1}, w) \simeq^* \pi_N(L(m; \ell), [w])$. -/
def mkHomotopyGroupMulEquiv {k : ℕ} (ℓ : Fin (k + 1) → (ZMod m)ˣ)
    {N : Type*} [DecidableEq N] [Nontrivial N]
    (w : sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1) :
    HomotopyGroup N (sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1) w ≃*
      HomotopyGroup N (LensSpace m ℓ) (mk m ℓ w) :=
  IsCoveringMap.homotopyGroupMulEquiv (isCoveringMap_mk m ℓ) w

/-- Defining formula for `LensSpace.mkHomotopyGroupMulEquiv`. -/
theorem mkHomotopyGroupMulEquiv_def {k : ℕ} (ℓ : Fin (k + 1) → (ZMod m)ˣ)
    {N : Type*} [DecidableEq N] [Nontrivial N]
    (w : sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1) :
    mkHomotopyGroupMulEquiv (N := N) m ℓ w =
      IsCoveringMap.homotopyGroupMulEquiv (isCoveringMap_mk m ℓ) w := (rfl)

/-- Forward evaluation of `LensSpace.mkHomotopyGroupMulEquiv m ℓ w`. -/
@[simp, grind =] theorem mkHomotopyGroupMulEquiv_apply {k : ℕ} (ℓ : Fin (k + 1) → (ZMod m)ˣ)
    {N : Type*} [DecidableEq N] [Nontrivial N]
    (w : sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1)
    (a : HomotopyGroup N (sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1) w) :
    mkHomotopyGroupMulEquiv m ℓ w a =
      HomotopyGroup.map (⟨mk m ℓ, continuous_mk m ℓ⟩ : C(_, _)) rfl a := by
  rw [mkHomotopyGroupMulEquiv_def, IsCoveringMap.homotopyGroupMulEquiv_apply]

/-- For every $k, r \in \mathbb{N}$ and $w \in S^{2k+1}$, $\pi_{m, \ell}$ induces a group
isomorphism $\pi_{r+2}(S^{2k+1}, w) \simeq^* \pi_{r+2}(L(m; \ell), [w])$. -/
def mkPiMulEquiv {k : ℕ} (ℓ : Fin (k + 1) → (ZMod m)ˣ) (r : ℕ)
    (w : sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1) :
    π_ (r + 2) (sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1) w ≃*
      π_ (r + 2) (LensSpace m ℓ) (mk m ℓ w) :=
  IsCoveringMap.homotopyGroupPiMulEquiv (isCoveringMap_mk m ℓ) w r

/-- Defining formula for `LensSpace.mkPiMulEquiv`. -/
theorem mkPiMulEquiv_def {k : ℕ} (ℓ : Fin (k + 1) → (ZMod m)ˣ) (r : ℕ)
    (w : sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1) :
    mkPiMulEquiv m ℓ r w = IsCoveringMap.homotopyGroupPiMulEquiv (isCoveringMap_mk m ℓ) w r := (rfl)

/-- Forward evaluation of `LensSpace.mkPiMulEquiv m ℓ r w`. -/
@[simp, grind =] theorem mkPiMulEquiv_apply {k : ℕ} (ℓ : Fin (k + 1) → (ZMod m)ˣ) (r : ℕ)
    (w : sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1)
    (a : π_ (r + 2) (sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1) w) :
    mkPiMulEquiv m ℓ r w a =
      HomotopyGroup.map (⟨mk m ℓ, continuous_mk m ℓ⟩ : C(_, _)) rfl a := by
  rw [mkPiMulEquiv_def, IsCoveringMap.homotopyGroupPiMulEquiv_apply]

/-- One-dimensional lens spaces ($k = 0$) have vanishing higher homotopy groups
$\pi_{r+2}(L(m; \ell), x)$ for all $r \in \mathbb{N}$. -/
theorem subsingleton_pi_zero (ℓ : Fin 1 → (ZMod m)ˣ) (r : ℕ) (x : LensSpace m ℓ) :
    Subsingleton (π_ (r + 2) (LensSpace m ℓ) x) := by
  obtain ⟨w, rfl⟩ := mk_surjective m ℓ x
  have hfin : finrank ℝ (EuclideanSpace ℂ (Fin 1)) = finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [finrank_real_of_complex, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
  have : Subsingleton (π_ (r + 2) (sphere (0 : EuclideanSpace ℂ (Fin 1)) 1) w) :=
    (HomotopyGroup.homeomorphEquiv (sphereHomeomorphOfFinrankEq hfin) w).subsingleton_congr.mpr
      inferInstance
  exact (mkPiMulEquiv m ℓ r w).toEquiv.subsingleton_congr.mp inferInstance

/-- For $k = 0$, the lens space $L(m; \ell_0)$ is aspherical at every point. -/
theorem isAspherical_zero (ℓ : Fin 1 → (ZMod m)ˣ) (x : LensSpace m ℓ) :
    IsAspherical (LensSpace m ℓ) x :=
  IsAspherical.mk inferInstance fun r ↦ subsingleton_pi_zero m ℓ r x

/-- For $r + 2 < 2 k + 1$, $\pi_{r+2}(L(m; \ell), x)$ vanishes at every $x \in L(m; \ell)$. -/
theorem subsingleton_pi_of_lt {k r : ℕ} (ℓ : Fin (k + 1) → (ZMod m)ˣ) (hr : r + 2 < 2 * k + 1)
    (x : LensSpace m ℓ) :
    Subsingleton (π_ (r + 2) (LensSpace m ℓ) x) := by
  obtain ⟨w, rfl⟩ := mk_surjective m ℓ x
  have : Subsingleton (π_ (r + 2) (sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1) w) :=
    subsingleton_homotopyGroup_sphere_of_lt (factFinrankEuclideanSpaceComplex k).out
      (by simpa using hr) w
  exact (mkPiMulEquiv m ℓ r w).toEquiv.subsingleton_congr.mp inferInstance

/-- For every $d \in \mathbb{N}$, $\ell \colon \mathrm{Fin}\; (d + 2) \to
(\mathbb{Z}/m\mathbb{Z})^\times$, and $x \in L(m; \ell)$, $\pi_{2d+3}(L(m; \ell), x) \simeq^+
\mathbb{Z}$. -/
def piSuccTopAddEquiv {d : ℕ} (ℓ : Fin (d + 2) → (ZMod m)ˣ) (x : LensSpace m ℓ) :
    Additive (π_ (2 * d + 3) (LensSpace m ℓ) x) ≃+ ℤ :=
  let w := (mk_surjective m ℓ x).choose
  have hw : mk m ℓ w = x := (mk_surjective m ℓ x).choose_spec
  let b : OrthonormalBasis (Fin ((2 * d + 1) + 3)) ℝ (EuclideanSpace ℂ (Fin (d + 2))) :=
    (stdOrthonormalBasis ℝ (EuclideanSpace ℂ (Fin (d + 2)))).reindex
      (finCongr (by rw [finrank_real_of_complex, finrank_euclideanSpace_fin]; omega))
  ((HomotopyGroup.homeomorphMulEquivOfEq (Homeomorph.refl _) hw.symm).trans
    (mkPiMulEquiv m ℓ (2 * d + 1) w).symm).toAdditive.trans (homotopyGroupSphereAddEquiv b w)

/-- Defining formula for `LensSpace.piSuccTopAddEquiv`. -/
theorem piSuccTopAddEquiv_def {d : ℕ} (ℓ : Fin (d + 2) → (ZMod m)ˣ) (x : LensSpace m ℓ) :
    piSuccTopAddEquiv m ℓ x =
      (let w := (mk_surjective m ℓ x).choose
       have hw : mk m ℓ w = x := (mk_surjective m ℓ x).choose_spec
       let b : OrthonormalBasis (Fin ((2 * d + 1) + 3)) ℝ (EuclideanSpace ℂ (Fin (d + 2))) :=
         (stdOrthonormalBasis ℝ (EuclideanSpace ℂ (Fin (d + 2)))).reindex
           (finCongr (by rw [finrank_real_of_complex, finrank_euclideanSpace_fin]; omega))
       ((HomotopyGroup.homeomorphMulEquivOfEq (Homeomorph.refl _) hw.symm).trans
         (mkPiMulEquiv m ℓ (2 * d + 1) w).symm).toAdditive.trans
         (homotopyGroupSphereAddEquiv b w)) := (rfl)

/-- For $k \ge 1$ and every $x \in L(m; \ell_0, \dots, \ell_k)$, $\pi_{2k+1}(L(m; \ell), x) \simeq^+
\mathbb{Z}$. -/
def piTopAddEquiv {k : ℕ} (ℓ : Fin (k + 1) → (ZMod m)ˣ) (hk : 1 ≤ k) (x : LensSpace m ℓ) :
    Additive (π_ (2 * k + 1) (LensSpace m ℓ) x) ≃+ ℤ :=
  match k, ℓ, x, hk with
  | d + 1, ℓ', x', _ =>
    (HomotopyGroup.congrMulEquiv
      (finCongr (by omega : 2 * (d + 1) + 1 = 2 * d + 3))).toAdditive.trans
      (piSuccTopAddEquiv m ℓ' x')

/-- Evaluation of `LensSpace.piTopAddEquiv` at `k = d + 1` in terms of `piSuccTopAddEquiv`. -/
@[simp, grind =] theorem piTopAddEquiv_succ {d : ℕ} (ℓ : Fin (d + 2) → (ZMod m)ˣ)
    (hk : 1 ≤ d + 1) (x : LensSpace m ℓ) :
    piTopAddEquiv m ℓ hk x =
      (HomotopyGroup.congrMulEquiv
        (finCongr (by omega : 2 * (d + 1) + 1 = 2 * d + 3))).toAdditive.trans
        (piSuccTopAddEquiv m ℓ x) := (rfl)

/-- For $k \ge 1$ and every $x \in L(m; \ell_0, \dots, \ell_k)$, $\pi_{2k+1}(L(m; \ell), x)$ is
nontrivial. -/
theorem nontrivial_piTop {k : ℕ} (ℓ : Fin (k + 1) → (ZMod m)ˣ) (hk : 1 ≤ k)
    (x : LensSpace m ℓ) : Nontrivial (π_ (2 * k + 1) (LensSpace m ℓ) x) :=
  (Additive.ofMul.trans (piTopAddEquiv m ℓ hk x).toEquiv).nontrivial

/-- For $k \ge 1$, the lens space $L(m; \ell_0, \dots, \ell_k)$ is not aspherical at any point. -/
theorem not_isAspherical_of_one_le {k : ℕ} (ℓ : Fin (k + 1) → (ZMod m)ˣ) (hk : 1 ≤ k)
    (x : LensSpace m ℓ) : ¬ IsAspherical (LensSpace m ℓ) x := by
  rcases k with _ | d
  · omega
  · intro h
    have hdeg : 2 * (d + 1) + 1 = (2 * d + 1) + 2 := by omega
    have : Subsingleton (π_ (2 * (d + 1) + 1) (LensSpace m ℓ) x) :=
      (HomotopyGroup.congrEquiv (finCongr hdeg)).subsingleton_congr.mpr
        (h.subsingleton_homotopyGroup (2 * d + 1))
    have := nontrivial_piTop m ℓ hk x
    exact false_of_nontrivial_of_subsingleton (π_ (2 * (d + 1) + 1) (LensSpace m ℓ) x)

/-- A lens space $L(m; \ell_0, \dots, \ell_k)$ is aspherical at $x$ if and only if $k = 0$. -/
@[simp, grind =] theorem isAspherical_iff {k : ℕ} (ℓ : Fin (k + 1) → (ZMod m)ˣ)
    (x : LensSpace m ℓ) : IsAspherical (LensSpace m ℓ) x ↔ k = 0 := by
  rcases k with _ | d
  · exact ⟨fun _ ↦ rfl, fun _ ↦ isAspherical_zero m ℓ x⟩
  · exact ⟨fun h ↦ False.elim (not_isAspherical_of_one_le m ℓ (Nat.succ_pos d) x h),
      fun h ↦ by omega⟩

/-- Every three-dimensional lens space $L(m; \ell_0, \ell_1)$ ($k = 1$) has trivial second homotopy
group $\pi_2(L(m; \ell_0, \ell_1), x)$ at every basepoint $x$. -/
theorem subsingleton_piTwo_dimThree (ℓ : Fin 2 → (ZMod m)ˣ) (x : LensSpace m ℓ) :
    Subsingleton (π_ 2 (LensSpace m ℓ) x) :=
  subsingleton_pi_of_lt m (k := 1) (r := 0) ℓ (by decide) x

/-- Every three-dimensional lens space $L(m; \ell_0, \ell_1)$ ($k = 1$) has third homotopy group
$\pi_3(L(m; \ell_0, \ell_1), x) \simeq^+ \mathbb{Z}$ at every basepoint $x$. -/
def piThreeDimThreeAddEquiv (ℓ : Fin 2 → (ZMod m)ˣ) (x : LensSpace m ℓ) :
    Additive (π_ 3 (LensSpace m ℓ) x) ≃+ ℤ :=
  piSuccTopAddEquiv m (d := 0) ℓ x

/-- Defining formula for `LensSpace.piThreeDimThreeAddEquiv`. -/
theorem piThreeDimThreeAddEquiv_def (ℓ : Fin 2 → (ZMod m)ˣ) (x : LensSpace m ℓ) :
    piThreeDimThreeAddEquiv m ℓ x = piSuccTopAddEquiv m (d := 0) ℓ x := (rfl)

end HigherHomotopy

end TauCeti.LensSpace

/-! ### 4. Domain-authentic nontrivial witnesses for the CW contractibility criterion -/

namespace TauCeti.UniversalCover

private lemma nontrivial_realProjectiveSpace (n : ℕ) [NeZero n] :
    Nontrivial (RealProjectiveSpace n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne n)
  let e₀ : sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let e₁ : sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1 := ⟨EuclideanSpace.single 1 1, by simp⟩
  refine ⟨RealProjectiveSpace.mk (m + 1) e₀, RealProjectiveSpace.mk (m + 1) e₁, fun h ↦ ?_⟩
  rcases (RealProjectiveSpace.mk_eq_mk_iff (m + 1) e₀ e₁).mp h with h | h <;>
    { have := congrArg (fun v : sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1 ↦ v.1 0) h
      simp [e₀, e₁] at this }

/-- Positive `[Nontrivial]` witness for `isAspherical_iff_contractibleSpace`: the real projective
line $\mathbb{RP}^1$ is a nontrivial Hausdorff CW complex on `Set.univ` whose universal cover is
contractible. -/
theorem exists_nontrivial_cwComplex_contractible_universalCover :
    Nonempty (CWComplex (univ : Set (RealProjectiveSpace 1))) ∧
      Nontrivial (RealProjectiveSpace 1) ∧
      ∃ x₀ : RealProjectiveSpace 1,
        IsAspherical (RealProjectiveSpace 1) x₀ ∧ ContractibleSpace (UniversalCover x₀) := by
  let inst := RealProjectiveSpace.cwComplex 1
  exact ⟨⟨inst⟩, nontrivial_realProjectiveSpace 1, RealProjectiveSpace.Line.basepoint,
    RealProjectiveSpace.isAspherical_one _,
    (isAspherical_iff_contractibleSpace RealProjectiveSpace.Line.basepoint).mp
      (RealProjectiveSpace.isAspherical_one _)⟩

/-- Negative `[Nontrivial]` witness for `isAspherical_iff_contractibleSpace`: the real projective
plane $\mathbb{RP}^2$ is a nontrivial Hausdorff CW complex on `Set.univ` whose universal cover is
not contractible. -/
theorem exists_nontrivial_cwComplex_not_contractible_universalCover :
    Nonempty (CWComplex (univ : Set (RealProjectiveSpace 2))) ∧
      Nontrivial (RealProjectiveSpace 2) ∧
      ∀ x₀ : RealProjectiveSpace 2,
        ¬ IsAspherical (RealProjectiveSpace 2) x₀ ∧ ¬ ContractibleSpace (UniversalCover x₀) := by
  let inst := RealProjectiveSpace.cwComplex 2
  refine ⟨⟨inst⟩, nontrivial_realProjectiveSpace 2,
    fun x₀ ↦ ⟨RealProjectiveSpace.not_isAspherical_succ 0 x₀, ?_⟩⟩
  rw [← isAspherical_iff_contractibleSpace x₀]
  exact RealProjectiveSpace.not_isAspherical_succ 0 x₀

end TauCeti.UniversalCover

end
