/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.BorsukUlam.StolzFormula
public import PaperLib.Topology.Manifold.FourManifoldBounds
public import TauCeti.KnotTheory.TorusKnot
public import TauCeti.LowDimTopology.DehnSurgery.NontrivialKnot

import PaperLib.KnotTheory.FloerHomology.PropertyP.Basic
import PaperLib.KnotTheory.FloerHomology.PropertyP.TrefoilGroup
import PaperLib.Meta.Megatheorem
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# Kronheimer–Mrowka Monopole Floer Triads, Framed Instanton Surgery, and Bauer–Furuta Bounds

This module formalizes the algebraic and geometric-topological foundations of Kronheimer and
Mrowka's monopole Floer homology triad $(\check{\mathrm{HM}}_*, \hat{\mathrm{HM}}_*,
\overline{\mathrm{HM}}_*)$, framed $\mathrm{SO}(3)$ instanton surgery exact triangles, and
the Furuta and Bauer–Furuta $\mathrm{Pin}(2)$-equivariant stable cohomotopy $10/8$ bounds on spin
four-manifolds:

1. **Monopole Floer triads and reduced homology** (`MonopoleFloerTriad`): universe-polymorphic
   $R[U]$-module exact triangles $\overline{\mathrm{HM}}_* \xrightarrow{i_*}
   \check{\mathrm{HM}}_* \xrightarrow{j_*} \hat{\mathrm{HM}}_* \xrightarrow{p_*}
   \overline{\mathrm{HM}}_*$ (Kronheimer–Mrowka 2007, Theorem 3.1.1 Eq. (3.4) and Prop. 22.2.1)
   with invertible $U$-action on $\overline{\mathrm{HM}}_*$, reduced monopole Floer homology
   $\mathrm{HM}^{\mathrm{red}} = \ker(p_*) = \mathrm{im}(j_*) \subseteq \hat{\mathrm{HM}}_*$,
   the monopole $L$-space characterizations ($j_* = 0 \iff p_* \text{ injective} \iff i_*
   \text{ surjective} \iff \mathrm{HM}^{\mathrm{red}} = 0$), and linear equivalence transport.
2. **Concrete Laurent-tower models under standard Lean axioms**: the uncompleted $S^3$ Laurent
   model triad `sphereThreeMonopoleTriad` with $\check{\mathrm{HM}}_*(S^3; R) \cong
   R[T, T^{-1}]/R[T]$ (locally nilpotent $U$-action), $\hat{\mathrm{HM}}_*(S^3; R) \cong R[T]$
   (injective $U$-action), $\overline{\mathrm{HM}}_*(S^3; R) \cong R[T, T^{-1}]$, and $j_* = 0$,
   together with the non-$L$-space model `reducedRankOneMonopoleTriad`
   ($\mathrm{HM}^{\mathrm{red}} \cong R$).
3. **Framed instanton surgery exact triangles** (`FramedInstantonSurgeryTriangle`): exact triangles
   linking $I^\#(Y)$, $I^\#(Y_0(K))$, and $I^\#(Y_1(K))$, together with rank-nullity subadditivity
   and total-dimension evenness over division rings.
4. **Even unimodular lattice families $(-E_8)^{2k} \oplus H^m$ and $\mathrm{Pin}(2)$-equivariant
   $10/8$ bounds**: indefinite even unimodular lattices `negE8EvenPowPlusHyp`, K3 optimality at
   $k = 1, m = 3$, lattice witnesses on $4(-E_8) \oplus mH$ and $6(-E_8) \oplus mH$, and the
   atomic published `megatheorem` pillars of Kronheimer–Mrowka (2004) and Furuta (2001),
   Furuta–Kametani–Matsue (2001), Bauer–Furuta (2004), and Hopkins–Lin–Shi–Xu (2022) with their
   `@[megatheorem_corollary]` consequences.

## Main definitions

* `PaperLib.LowDimTopology.FourManifold.MonopoleFloerTriad`,
  `PaperLib.LowDimTopology.FourManifold.MonopoleFloerTriad.reducedFrom`,
  `PaperLib.LowDimTopology.FourManifold.MonopoleFloerTriad.uReduced`,
  `PaperLib.LowDimTopology.FourManifold.MonopoleFloerTriad.quotRangeIMapEquivReduced`,
  `PaperLib.LowDimTopology.FourManifold.MonopoleFloerTriad.IsMonopoleLSpace`,
  `PaperLib.LowDimTopology.FourManifold.MonopoleFloerTriad.transport`.
* `PaperLib.LowDimTopology.FourManifold.nonnegLaurentSubmodule`,
  `PaperLib.LowDimTopology.FourManifold.sphereThreeMonopoleTriad`,
  `PaperLib.LowDimTopology.FourManifold.reducedRankOneMonopoleTriad`,
  `PaperLib.LowDimTopology.FourManifold.reducedFromEquivRankOne`.
* `PaperLib.LowDimTopology.FourManifold.FramedInstantonSurgeryTriangle`.
* `PaperLib.LowDimTopology.FourManifold.negE8EvenPowPlusHyp`.

## Main results

* `PaperLib.LowDimTopology.FourManifold.MonopoleFloerTriad.isMonopoleLSpace_iff_injective_pMap`,
  `PaperLib.LowDimTopology.FourManifold.MonopoleFloerTriad.isMonopoleLSpace_iff_surjective_iMap`,
  `PaperLib.LowDimTopology.FourManifold.MonopoleFloerTriad.isMonopoleLSpace_iff_reducedFrom_eq_bot`.
* `PaperLib.LowDimTopology.FourManifold.isMonopoleLSpace_sphereThreeMonopoleTriad`,
  `PaperLib.LowDimTopology.FourManifold.injective_uFrom_sphereThreeMonopoleTriad`,
  `PaperLib.LowDimTopology.FourManifold.exists_uTo_pow_eq_zero_sphereThreeMonopoleTriad`,
  `PaperLib.LowDimTopology.FourManifold.not_isMonopoleLSpace_reducedRankOneMonopoleTriad`.
* `PaperLib.LowDimTopology.FourManifold.FramedInstantonSurgeryTriangle.finrank_iy_le_add`,
  `PaperLib.LowDimTopology.FourManifold.FramedInstantonSurgeryTriangle.even_sum_finrank`.
* `PaperLib.LowDimTopology.FourManifold.isEven_negE8EvenPowPlusHyp`,
  `PaperLib.LowDimTopology.FourManifold.isUnimodular_negE8EvenPowPlusHyp`,
  `PaperLib.LowDimTopology.FourManifold.signature_negE8EvenPowPlusHyp`.
* `PaperLib.LowDimTopology.FourManifold.kronheimer_mrowka_property_p`,
  `PaperLib.LowDimTopology.FourManifold.bauer_furuta_stolz_bound`,
  `PaperLib.LowDimTopology.FourManifold.hasPropertyP_rightHandedTrefoil`,
  `PaperLib.LowDimTopology.FourManifold.not_hasPropertyP_iff_smoothAmbientIsotopic_unknot`,
  `PaperLib.LowDimTopology.FourManifold.furuta_10_8_k3_optimality`,
  `PaperLib.LowDimTopology.FourManifold.bauer_ten_eighths_plus_four_of_mod_four_eq_two`,
  `PaperLib.LowDimTopology.FourManifold.ten_eighths_plus_four_of_mod_four_eq_three`,
  `PaperLib.LowDimTopology.FourManifold.kronheimer_mrowka_furuta_bauer`.

## Implementation notes

`PaperLib.KnotTheory.FloerHomology.PropertyP.Basic`,
`PaperLib.KnotTheory.FloerHomology.PropertyP.TrefoilGroup`, and
`PaperLib.Meta.Megatheorem` are imported privately for proofs and declarations. The $4$-manifold
megatheorems and corollaries pin `M : Type` / `X : Type` to universe `0` because upstream
`TauCeti.TopCat.integralCohomology` and `TauCeti.HomologicalOrientation.evalFundamentalClass` are
pinned to `TopCat.{0}` / `Type 0`.

## References

* P. B. Kronheimer and T. S. Mrowka, *Witten's conjecture and Property P*, Geom. Topol. 8 (2004),
  295–310, doi:10.2140/gt.2004.8.295.
* P. B. Kronheimer and T. S. Mrowka, *Monopoles and Three-Manifolds*, New Mathematical Monographs
  10, Cambridge University Press (2007), doi:10.1017/cbo9780511543111.
* P. B. Kronheimer and T. S. Mrowka, *Knot homology groups from instantons*, J. Topol. 4(4)
  (2011), 835–918, doi:10.1112/jtopol/jtr024.
* M. Furuta, *Monopole equation and the 11/8-conjecture*, Math. Res. Lett. 8(3) (2001), 279–291,
  doi:10.4310/mrl.2001.v8.n3.a5.
* M. Furuta, Y. Kametani, and H. Matsue, *Spin 4-manifolds with signature = -32*, Math. Res. Lett.
  8(3) (2001), 293–301, doi:10.4310/mrl.2001.v8.n3.a6.
* S. Bauer and M. Furuta, *A stable cohomotopy refinement of Seiberg–Witten invariants: I*,
  Invent. Math. 155(1) (2004), 1–19, doi:10.1007/s00222-003-0288-5.
* S. Stolz, *The level of real projective spaces*, Comment. Math. Helv. 64 (1989), 661–674,
  doi:10.1007/bf02564700.
* M. J. Hopkins, J. Lin, X. D. Shi, and Z. Xu, *Intersection forms of spin 4-manifolds and the
  $\mathrm{Pin}(2)$-equivariant Mahowald invariant*, Comm. Amer. Math. Soc. 2 (2022), 22–132,
  doi:10.1090/cams/4.
* C. W. Scaduto, *Instantons and odd Khovanov homology*, J. Topol. 8(3) (2015), 744–810,
  doi:10.1112/jtopol/jtv012.
* R. E. Gompf and A. I. Stipsicz, *4-Manifolds and Kirby Calculus*, Graduate Studies in
  Mathematics 20, AMS (1999), doi:10.1090/gsm/020, ISBN 0-8218-0994-6.
-/

public section

noncomputable section

open Module
open scoped ContDiff Manifold

namespace PaperLib.LowDimTopology.FourManifold

open PaperLib.Topology.BorsukUlam

/-! ### 1. Kronheimer–Mrowka Monopole Floer Triad and Exact Triangle Calculus -/

section MonopoleTriad

universe u v w

/-- **Kronheimer–Mrowka monopole Floer triad** $(\check{\mathrm{HM}}_*,
\hat{\mathrm{HM}}_*, \overline{\mathrm{HM}}_*)$ over a commutative ring $R$ (Kronheimer and
Mrowka 2007, *Monopoles and Three-Manifolds*, Theorem 3.1.1 Eq. (3.4) and Proposition 22.2.1):
three $R$-modules equipped with $U$-module endomorphisms (`uBar` invertible via `uBarInv`) and an
$R[U]$-equivariant exact triangle
$\overline{\mathrm{HM}}_* \xrightarrow{i_*} \check{\mathrm{HM}}_* \xrightarrow{j_*}
\hat{\mathrm{HM}}_* \xrightarrow{p_*} \overline{\mathrm{HM}}_*$. -/
@[ext]
structure MonopoleFloerTriad (R : Type u) [CommRing R]
    (MTo MFrom MBar : Type v) [AddCommGroup MTo] [Module R MTo]
    [AddCommGroup MFrom] [Module R MFrom] [AddCommGroup MBar] [Module R MBar] where
  /-- The $U$-action endomorphism on $\check{\mathrm{HM}}_*$. -/
  uTo : MTo →ₗ[R] MTo
  /-- The $U$-action endomorphism on $\hat{\mathrm{HM}}_*$. -/
  uFrom : MFrom →ₗ[R] MFrom
  /-- The $U$-action endomorphism on the localized Tate module $\overline{\mathrm{HM}}_*$. -/
  uBar : MBar →ₗ[R] MBar
  /-- Two-sided inverse $U^{-1}$ of `uBar` on $\overline{\mathrm{HM}}_*$. -/
  uBarInv : MBar →ₗ[R] MBar
  /-- Exact-triangle homomorphism $i_* \colon \overline{\mathrm{HM}}_* \to
  \check{\mathrm{HM}}_*$. -/
  iMap : MBar →ₗ[R] MTo
  /-- Exact-triangle homomorphism $j_* \colon \check{\mathrm{HM}}_* \to
  \hat{\mathrm{HM}}_*$. -/
  jMap : MTo →ₗ[R] MFrom
  /-- Exact-triangle homomorphism $p_* \colon \hat{\mathrm{HM}}_* \to
  \overline{\mathrm{HM}}_*$. -/
  pMap : MFrom →ₗ[R] MBar
  /-- Right-inverse law $U \circ U^{-1} = \mathrm{id}$ on $\overline{\mathrm{HM}}_*$. -/
  uBar_comp_uBarInv : uBar.comp uBarInv = LinearMap.id
  /-- Left-inverse law $U^{-1} \circ U = \mathrm{id}$ on $\overline{\mathrm{HM}}_*$. -/
  uBarInv_comp_uBar : uBarInv.comp uBar = LinearMap.id
  /-- Exactness at $\check{\mathrm{HM}}_*$: $\ker(j_*) = \mathrm{im}(i_*)$. -/
  exact_to : LinearMap.ker jMap = LinearMap.range iMap
  /-- Exactness at $\hat{\mathrm{HM}}_*$: $\ker(p_*) = \mathrm{im}(j_*)$. -/
  exact_from : LinearMap.ker pMap = LinearMap.range jMap
  /-- Exactness at $\overline{\mathrm{HM}}_*$: $\ker(i_*) = \mathrm{im}(p_*)$. -/
  exact_bar : LinearMap.ker iMap = LinearMap.range pMap
  /-- $U$-equivariance of $i_*$: $U \circ i_* = i_* \circ U$. -/
  comm_i : uTo.comp iMap = iMap.comp uBar
  /-- $U$-equivariance of $j_*$: $U \circ j_* = j_* \circ U$. -/
  comm_j : uFrom.comp jMap = jMap.comp uTo
  /-- $U$-equivariance of $p_*$: $U \circ p_* = p_* \circ U$. -/
  comm_p : uBar.comp pMap = pMap.comp uFrom

namespace MonopoleFloerTriad

/-- Trivial monopole Floer triad on `PUnit`. -/
@[expose] def zeroTriad (R : Type u) [CommRing R] :
    MonopoleFloerTriad R PUnit.{v + 1} PUnit.{v + 1} PUnit.{v + 1} where
  uTo := 0
  uFrom := 0
  uBar := 0
  uBarInv := 0
  iMap := 0
  jMap := 0
  pMap := 0
  uBar_comp_uBarInv := LinearMap.ext fun _ ↦ Subsingleton.elim _ _
  uBarInv_comp_uBar := LinearMap.ext fun _ ↦ Subsingleton.elim _ _
  exact_to := Subsingleton.elim _ _
  exact_from := Subsingleton.elim _ _
  exact_bar := Subsingleton.elim _ _
  comm_i := LinearMap.ext fun _ ↦ Subsingleton.elim _ _
  comm_j := LinearMap.ext fun _ ↦ Subsingleton.elim _ _
  comm_p := LinearMap.ext fun _ ↦ Subsingleton.elim _ _

instance instInhabitedPUnit (R : Type u) [CommRing R] :
    Inhabited (MonopoleFloerTriad R PUnit.{v + 1} PUnit.{v + 1} PUnit.{v + 1}) :=
  ⟨zeroTriad R⟩

section BasicAPI

variable {R : Type u} [CommRing R]
  {MTo MFrom MBar : Type v} [AddCommGroup MTo] [Module R MTo]
  [AddCommGroup MFrom] [Module R MFrom] [AddCommGroup MBar] [Module R MBar]
  (P : MonopoleFloerTriad R MTo MFrom MBar)

/-- Pointwise evaluation of $U(U^{-1} x) = x$ on $\overline{\mathrm{HM}}_*$. -/
@[simp, grind =]
theorem uBar_uBarInv (x : MBar) : P.uBar (P.uBarInv x) = x :=
  LinearMap.congr_fun P.uBar_comp_uBarInv x

/-- Pointwise evaluation of $U^{-1}(U x) = x$ on $\overline{\mathrm{HM}}_*$. -/
@[simp, grind =]
theorem uBarInv_uBar (x : MBar) : P.uBarInv (P.uBar x) = x :=
  LinearMap.congr_fun P.uBarInv_comp_uBar x

/-- The $R$-linear automorphism of $\overline{\mathrm{HM}}_*$ induced by `uBar` and
`uBarInv`. -/
def uBarEquiv : MBar ≃ₗ[R] MBar :=
  LinearEquiv.ofLinearMap P.uBar P.uBarInv P.uBar_comp_uBarInv P.uBarInv_comp_uBar

@[simp]
theorem uBarEquiv_apply (x : MBar) : P.uBarEquiv x = P.uBar x := by rfl

@[simp]
theorem uBarEquiv_symm_apply (x : MBar) : P.uBarEquiv.symm x = P.uBarInv x := by rfl

/-- The $U$-action on $\overline{\mathrm{HM}}_*$ is bijective. -/
theorem uBar_bijective : Function.Bijective P.uBar :=
  P.uBarEquiv.bijective

/-- Composite $j_* \circ i_* = 0$ in the monopole Floer exact triangle. -/
theorem jMap_comp_iMap : P.jMap.comp P.iMap = 0 := by
  ext x
  have hx : P.iMap x ∈ LinearMap.ker P.jMap := by
    rw [P.exact_to]
    exact LinearMap.mem_range_self P.iMap x
  exact hx

/-- Pointwise vanishing $j_*(i_* x) = 0$. -/
@[simp, grind =]
theorem jMap_iMap (x : MBar) : P.jMap (P.iMap x) = 0 :=
  LinearMap.congr_fun P.jMap_comp_iMap x

/-- Composite $p_* \circ j_* = 0$ in the monopole Floer exact triangle. -/
theorem pMap_comp_jMap : P.pMap.comp P.jMap = 0 := by
  ext x
  have hx : P.jMap x ∈ LinearMap.ker P.pMap := by
    rw [P.exact_from]
    exact LinearMap.mem_range_self P.jMap x
  exact hx

/-- Pointwise vanishing $p_*(j_* x) = 0$. -/
@[simp, grind =]
theorem pMap_jMap (x : MTo) : P.pMap (P.jMap x) = 0 :=
  LinearMap.congr_fun P.pMap_comp_jMap x

/-- Composite $i_* \circ p_* = 0$ in the monopole Floer exact triangle. -/
theorem iMap_comp_pMap : P.iMap.comp P.pMap = 0 := by
  ext x
  have hx : P.pMap x ∈ LinearMap.ker P.iMap := by
    rw [P.exact_bar]
    exact LinearMap.mem_range_self P.pMap x
  exact hx

/-- Pointwise vanishing $i_*(p_* x) = 0$. -/
@[simp, grind =]
theorem iMap_pMap (x : MFrom) : P.iMap (P.pMap x) = 0 :=
  LinearMap.congr_fun P.iMap_comp_pMap x

/-- Exactness criterion $j_* x = 0 \iff x \in \mathrm{im}(i_*)$. -/
theorem jMap_eq_zero_iff (x : MTo) : P.jMap x = 0 ↔ x ∈ LinearMap.range P.iMap := by
  rw [← LinearMap.mem_ker, P.exact_to]

/-- Exactness criterion $p_* x = 0 \iff x \in \mathrm{im}(j_*)$. -/
theorem pMap_eq_zero_iff (x : MFrom) : P.pMap x = 0 ↔ x ∈ LinearMap.range P.jMap := by
  rw [← LinearMap.mem_ker, P.exact_from]

/-- Exactness criterion $i_* x = 0 \iff x \in \mathrm{im}(p_*)$. -/
theorem iMap_eq_zero_iff (x : MBar) : P.iMap x = 0 ↔ x ∈ LinearMap.range P.pMap := by
  rw [← LinearMap.mem_ker, P.exact_bar]

/-- Pointwise $U$-equivariance of $i_*$. -/
theorem uTo_iMap (x : MBar) : P.uTo (P.iMap x) = P.iMap (P.uBar x) :=
  LinearMap.congr_fun P.comm_i x

/-- Pointwise $U$-equivariance of $j_*$. -/
theorem uFrom_jMap (x : MTo) : P.uFrom (P.jMap x) = P.jMap (P.uTo x) :=
  LinearMap.congr_fun P.comm_j x

/-- Pointwise $U$-equivariance of $p_*$. -/
theorem uBar_pMap (x : MFrom) : P.uBar (P.pMap x) = P.pMap (P.uFrom x) :=
  LinearMap.congr_fun P.comm_p x

/-- Iterated $U^n$-equivariance of $i_*$ for every $n \in \mathbb{N}$. -/
theorem uTo_pow_iMap (n : ℕ) (x : MBar) :
    (P.uTo ^ n) (P.iMap x) = P.iMap ((P.uBar ^ n) x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ']
    change P.uTo ((P.uTo ^ n) (P.iMap x)) = P.iMap (P.uBar ((P.uBar ^ n) x))
    rw [ih, P.uTo_iMap]

/-- Iterated $U^n$-equivariance of $j_*$ for every $n \in \mathbb{N}$. -/
theorem uFrom_pow_jMap (n : ℕ) (x : MTo) :
    (P.uFrom ^ n) (P.jMap x) = P.jMap ((P.uTo ^ n) x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ']
    change P.uFrom ((P.uFrom ^ n) (P.jMap x)) = P.jMap (P.uTo ((P.uTo ^ n) x))
    rw [ih, P.uFrom_jMap]

/-- Iterated $U^n$-equivariance of $p_*$ for every $n \in \mathbb{N}$. -/
theorem uBar_pow_pMap (n : ℕ) (x : MFrom) :
    (P.uBar ^ n) (P.pMap x) = P.pMap ((P.uFrom ^ n) x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ']
    change P.uBar ((P.uBar ^ n) (P.pMap x)) = P.pMap (P.uFrom ((P.uFrom ^ n) x))
    rw [ih, P.uBar_pMap]

/-- **Reduced monopole Floer homology** $\mathrm{HM}^{\mathrm{red}} \coloneqq \ker(p_*) =
\mathrm{im}(j_*) \subseteq \hat{\mathrm{HM}}_*$ (Kronheimer–Mrowka 2007, Definition 3.6.3). -/
def reducedFrom : Submodule R MFrom :=
  LinearMap.ker P.pMap

/-- Definitional unfolding of `reducedFrom`. -/
theorem reducedFrom_def : P.reducedFrom = LinearMap.ker P.pMap := by rfl

@[simp, grind =]
theorem mem_reducedFrom_iff (x : MFrom) : x ∈ P.reducedFrom ↔ P.pMap x = 0 :=
  Iff.rfl

/-- By exactness at $\hat{\mathrm{HM}}_*$, `reducedFrom` equals $\mathrm{im}(j_*)$. -/
theorem reducedFrom_eq_range_jMap : P.reducedFrom = LinearMap.range P.jMap :=
  P.exact_from

/-- `reducedFrom` is invariant under the $U$-action `uFrom`. -/
theorem uFrom_mem_reducedFrom {x : MFrom} (hx : x ∈ P.reducedFrom) : P.uFrom x ∈ P.reducedFrom := by
  rw [mem_reducedFrom_iff] at hx ⊢
  rw [← P.uBar_pMap, hx, map_zero]

/-- The induced $U$-endomorphism on reduced monopole Floer homology `reducedFrom`. -/
@[expose] def uReduced : P.reducedFrom →ₗ[R] P.reducedFrom :=
  P.uFrom.restrict fun _ hx ↦ P.uFrom_mem_reducedFrom hx

@[simp]
theorem coe_uReduced_apply (x : P.reducedFrom) : (P.uReduced x : MFrom) = P.uFrom x := rfl

/-- Canonical $R$-linear isomorphism $\mathrm{coker}(i_*) = \check{\mathrm{HM}}_* /
\mathrm{im}(i_*) \simeq_R \mathrm{HM}^{\mathrm{red}}$ induced by $j_*$. -/
def quotRangeIMapEquivReduced : (MTo ⧸ LinearMap.range P.iMap) ≃ₗ[R] P.reducedFrom :=
  (Submodule.quotEquivOfEq _ _ P.exact_to.symm).trans
    (P.jMap.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ P.exact_from.symm))

/-- Pointwise evaluation of `quotRangeIMapEquivReduced` on a quotient class. -/
@[simp]
theorem quotRangeIMapEquivReduced_apply (x : MTo) :
    (P.quotRangeIMapEquivReduced (Submodule.Quotient.mk x) : MFrom) = P.jMap x := by
  rfl

/-- A monopole Floer triad represents a **monopole $L$-space** (in a given $\mathrm{Spin}^c$
summand) when the map $j_* \colon \check{\mathrm{HM}}_* \to \hat{\mathrm{HM}}_*$ vanishes. -/
def IsMonopoleLSpace : Prop :=
  P.jMap = 0

@[simp, grind =]
theorem isMonopoleLSpace_iff : P.IsMonopoleLSpace ↔ P.jMap = 0 :=
  Iff.rfl

/-- **Monopole $L$-space injectivity characterization**: $j_* = 0$ if and only if
$p_* \colon \hat{\mathrm{HM}}_* \to \overline{\mathrm{HM}}_*$ is injective. -/
theorem isMonopoleLSpace_iff_injective_pMap :
    P.IsMonopoleLSpace ↔ Function.Injective P.pMap := by
  rw [isMonopoleLSpace_iff, ← LinearMap.ker_eq_bot, P.exact_from, LinearMap.range_eq_bot]

/-- **Monopole $L$-space surjectivity characterization**: $j_* = 0$ if and only if
$i_* \colon \overline{\mathrm{HM}}_* \to \check{\mathrm{HM}}_*$ is surjective. -/
theorem isMonopoleLSpace_iff_surjective_iMap :
    P.IsMonopoleLSpace ↔ Function.Surjective P.iMap := by
  rw [isMonopoleLSpace_iff, ← LinearMap.range_eq_top, ← P.exact_to, LinearMap.ker_eq_top]

/-- **Monopole $L$-space reduced-vanishing characterization**: $j_* = 0$ if and only if
$\mathrm{HM}^{\mathrm{red}} = 0$. -/
theorem isMonopoleLSpace_iff_reducedFrom_eq_bot :
    P.IsMonopoleLSpace ↔ P.reducedFrom = ⊥ := by
  rw [isMonopoleLSpace_iff, reducedFrom_eq_range_jMap, LinearMap.range_eq_bot]

/-- On a monopole $L$-space triad, $i_*$ induces an $R$-linear isomorphism
$\overline{\mathrm{HM}}_* / \mathrm{im}(p_*) \simeq_R \check{\mathrm{HM}}_*$. -/
def barQuotRangeEquivTo (hL : P.IsMonopoleLSpace) :
    (MBar ⧸ LinearMap.range P.pMap) ≃ₗ[R] MTo :=
  (Submodule.quotEquivOfEq _ _ P.exact_bar.symm).trans
    (LinearEquiv.ofBijective (Submodule.liftQ _ P.iMap le_rfl)
      ⟨LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl),
        fun y ↦ by
          obtain ⟨x, rfl⟩ := (P.isMonopoleLSpace_iff_surjective_iMap.mp hL) y
          exact ⟨Submodule.Quotient.mk x, rfl⟩⟩)

/-- Pointwise evaluation of `barQuotRangeEquivTo` on a quotient class. -/
@[simp]
theorem barQuotRangeEquivTo_apply (hL : P.IsMonopoleLSpace) (x : MBar) :
    P.barQuotRangeEquivTo hL (Submodule.Quotient.mk x) = P.iMap x := by
  rfl

/-- Transport a `MonopoleFloerTriad` across $R$-linear equivalences on all three modules. -/
def transport {MTo' MFrom' MBar' : Type w}
    [AddCommGroup MTo'] [Module R MTo']
    [AddCommGroup MFrom'] [Module R MFrom']
    [AddCommGroup MBar'] [Module R MBar']
    (eTo : MTo ≃ₗ[R] MTo') (eFrom : MFrom ≃ₗ[R] MFrom') (eBar : MBar ≃ₗ[R] MBar') :
    MonopoleFloerTriad R MTo' MFrom' MBar' where
  uTo := eTo.toLinearMap.comp (P.uTo.comp eTo.symm.toLinearMap)
  uFrom := eFrom.toLinearMap.comp (P.uFrom.comp eFrom.symm.toLinearMap)
  uBar := eBar.toLinearMap.comp (P.uBar.comp eBar.symm.toLinearMap)
  uBarInv := eBar.toLinearMap.comp (P.uBarInv.comp eBar.symm.toLinearMap)
  iMap := eTo.toLinearMap.comp (P.iMap.comp eBar.symm.toLinearMap)
  jMap := eFrom.toLinearMap.comp (P.jMap.comp eTo.symm.toLinearMap)
  pMap := eBar.toLinearMap.comp (P.pMap.comp eFrom.symm.toLinearMap)
  uBar_comp_uBarInv := by ext x; simp
  uBarInv_comp_uBar := by ext x; simp
  exact_to := by
    ext x
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.map_eq_zero_iff, P.jMap_eq_zero_iff, LinearMap.mem_range]
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨eBar y, by simp [hy]⟩,
      fun ⟨y', hy'⟩ ↦ ⟨eBar.symm y', eTo.injective (by simpa using hy')⟩⟩
  exact_from := by
    ext x
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.map_eq_zero_iff, P.pMap_eq_zero_iff, LinearMap.mem_range]
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨eTo y, by simp [hy]⟩,
      fun ⟨y', hy'⟩ ↦ ⟨eTo.symm y', eFrom.injective (by simpa using hy')⟩⟩
  exact_bar := by
    ext x
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.map_eq_zero_iff, P.iMap_eq_zero_iff, LinearMap.mem_range]
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨eFrom y, by simp [hy]⟩,
      fun ⟨y', hy'⟩ ↦ ⟨eFrom.symm y', eBar.injective (by simpa using hy')⟩⟩
  comm_i := by ext x; simp [P.uTo_iMap]
  comm_j := by ext x; simp [P.uFrom_jMap]
  comm_p := by ext x; simp [P.uBar_pMap]

section TransportAPI

variable {MTo' MFrom' MBar' : Type w}
  [AddCommGroup MTo'] [Module R MTo']
  [AddCommGroup MFrom'] [Module R MFrom']
  [AddCommGroup MBar'] [Module R MBar']
  (eTo : MTo ≃ₗ[R] MTo') (eFrom : MFrom ≃ₗ[R] MFrom') (eBar : MBar ≃ₗ[R] MBar')

@[simp]
theorem transport_uTo :
    (P.transport eTo eFrom eBar).uTo =
      eTo.toLinearMap.comp (P.uTo.comp eTo.symm.toLinearMap) := by
  rfl

@[simp]
theorem transport_uFrom :
    (P.transport eTo eFrom eBar).uFrom =
      eFrom.toLinearMap.comp (P.uFrom.comp eFrom.symm.toLinearMap) := by
  rfl

@[simp]
theorem transport_uBar :
    (P.transport eTo eFrom eBar).uBar =
      eBar.toLinearMap.comp (P.uBar.comp eBar.symm.toLinearMap) := by
  rfl

@[simp]
theorem transport_uBarInv :
    (P.transport eTo eFrom eBar).uBarInv =
      eBar.toLinearMap.comp (P.uBarInv.comp eBar.symm.toLinearMap) := by
  rfl

@[simp]
theorem transport_iMap :
    (P.transport eTo eFrom eBar).iMap =
      eTo.toLinearMap.comp (P.iMap.comp eBar.symm.toLinearMap) := by
  rfl

@[simp]
theorem transport_jMap :
    (P.transport eTo eFrom eBar).jMap =
      eFrom.toLinearMap.comp (P.jMap.comp eTo.symm.toLinearMap) := by
  rfl

@[simp]
theorem transport_pMap :
    (P.transport eTo eFrom eBar).pMap =
      eBar.toLinearMap.comp (P.pMap.comp eFrom.symm.toLinearMap) := by
  rfl

end TransportAPI

/-- `IsMonopoleLSpace` is preserved under linear equivalence transport. -/
theorem isMonopoleLSpace_transport_iff {MTo' MFrom' MBar' : Type w}
    [AddCommGroup MTo'] [Module R MTo']
    [AddCommGroup MFrom'] [Module R MFrom']
    [AddCommGroup MBar'] [Module R MBar']
    (eTo : MTo ≃ₗ[R] MTo') (eFrom : MFrom ≃ₗ[R] MFrom') (eBar : MBar ≃ₗ[R] MBar') :
    (P.transport eTo eFrom eBar).IsMonopoleLSpace ↔ P.IsMonopoleLSpace := by
  simp only [isMonopoleLSpace_iff, transport_jMap, LinearMap.ext_iff, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearMap.zero_apply, LinearEquiv.map_eq_zero_iff]
  exact ⟨fun h x ↦ by simpa using h (eTo x), fun h x' ↦ h (eTo.symm x')⟩

end BasicAPI

end MonopoleFloerTriad

end MonopoleTriad

/-! ### 2. Concrete Laurent-Tower $S^3$ ($L$-Space) and Non-$L$-Space Models -/

section LaurentTowerWitnesses

universe u

variable (R : Type u) [CommRing R]

/-- The $R$-submodule $R[T] \subseteq R[T; T^{-1}]$ of Laurent polynomials with vanishing negative
coefficients, modeling the uncompleted monopole Floer tower $\hat{\mathrm{HM}}_*(S^3; R)$. -/
def nonnegLaurentSubmodule : Submodule R (LaurentPolynomial R) where
  carrier := {f | ∀ n : ℤ, n < 0 → f.coeff n = 0}
  add_mem' {f g} hf hg n hn := by
    change (f + g).coeff n = 0
    simp [hf n hn, hg n hn]
  zero_mem' _ _ := rfl
  smul_mem' r {f} hf n hn := by
    change (r • f).coeff n = 0
    simp [hf n hn]

/-- Membership in `nonnegLaurentSubmodule R` means vanishing of all negative-degree
coefficients. -/
theorem mem_nonnegLaurentSubmodule_iff (f : LaurentPolynomial R) :
    f ∈ nonnegLaurentSubmodule R ↔ ∀ n : ℤ, n < 0 → f.coeff n = 0 :=
  Iff.rfl

private theorem mul_T_one_mem_nonnegLaurentSubmodule {f : LaurentPolynomial R}
    (hf : f ∈ nonnegLaurentSubmodule R) :
    LaurentPolynomial.T 1 * f ∈ nonnegLaurentSubmodule R := by
  intro n hn
  rw [LaurentPolynomial.coeff_T_mul, hf (n - 1) (by omega)]

/-- **Standard-axiom $S^3$ monopole $L$-space witness**: the uncompleted infinite Laurent-tower
triad $(\check{M}, \hat{M}, \overline{M}) = (R[T; T^{-1}] / R[T], R[T], R[T; T^{-1}])$ with
$U = T$, surjective $i_* \colon \overline{M} \twoheadrightarrow \check{M}$, injective
$p_* \colon \hat{M} \hookrightarrow \overline{M}$, and $j_* = 0$. -/
def sphereThreeMonopoleTriad :
    MonopoleFloerTriad R
      (LaurentPolynomial R ⧸ nonnegLaurentSubmodule R)
      (nonnegLaurentSubmodule R)
      (LaurentPolynomial R) where
  uTo := Submodule.mapQ (nonnegLaurentSubmodule R) (nonnegLaurentSubmodule R)
    (LinearMap.mulLeft R (LaurentPolynomial.T 1))
    fun _ hf ↦ mul_T_one_mem_nonnegLaurentSubmodule R hf
  uFrom := (LinearMap.mulLeft R (LaurentPolynomial.T 1)).restrict
    fun _ hf ↦ mul_T_one_mem_nonnegLaurentSubmodule R hf
  uBar := LinearMap.mulLeft R (LaurentPolynomial.T 1)
  uBarInv := LinearMap.mulLeft R (LaurentPolynomial.T (-1))
  iMap := (nonnegLaurentSubmodule R).mkQ
  jMap := 0
  pMap := (nonnegLaurentSubmodule R).subtype
  uBar_comp_uBarInv := by
    ext f
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.id_apply]
    rw [← mul_assoc, ← LaurentPolynomial.T_add]
    simp
  uBarInv_comp_uBar := by
    ext f
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.id_apply]
    rw [← mul_assoc, ← LaurentPolynomial.T_add]
    simp
  exact_to := by
    rw [LinearMap.ker_zero, Submodule.range_mkQ]
  exact_from := by simp
  exact_bar := by simp
  comm_i := LinearMap.ext fun _ ↦ rfl
  comm_j := by simp
  comm_p := LinearMap.ext fun _ ↦ rfl

@[simp]
theorem sphereThreeMonopoleTriad_jMap : (sphereThreeMonopoleTriad R).jMap = 0 := by
  rfl

/-- The $S^3$ Laurent-tower monopole triad is a monopole $L$-space ($j_* = 0$). -/
theorem isMonopoleLSpace_sphereThreeMonopoleTriad :
    (sphereThreeMonopoleTriad R).IsMonopoleLSpace := by rfl

/-- On $\hat{\mathrm{HM}}_*(S^3; R) \cong R[T]$, multiplication by $U = T$ is injective. -/
theorem injective_uFrom_sphereThreeMonopoleTriad :
    Function.Injective (sphereThreeMonopoleTriad R).uFrom := by
  intro f g hfg
  have hval : LaurentPolynomial.T 1 * (f : LaurentPolynomial R) =
      LaurentPolynomial.T 1 * (g : LaurentPolynomial R) := congrArg Subtype.val hfg
  have hmul := congrArg (LaurentPolynomial.T (-1) * ·) hval
  simp only [← mul_assoc, ← LaurentPolynomial.T_add] at hmul
  norm_num at hmul
  exact hmul

/-- On $\check{\mathrm{HM}}_*(S^3; R) \cong R[T, T^{-1}] / R[T]$, multiplication by $U = T$ is
locally nilpotent: every element is annihilated by a sufficiently large power of `uTo`. -/
theorem exists_uTo_pow_eq_zero_sphereThreeMonopoleTriad
    (x : LaurentPolynomial R ⧸ nonnegLaurentSubmodule R) :
    ∃ n : ℕ, ((sphereThreeMonopoleTriad R).uTo ^ n) x = 0 := by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have hpow : ∀ (n : ℕ) (g : LaurentPolynomial R),
      ((sphereThreeMonopoleTriad R).uTo ^ n) (Submodule.Quotient.mk g) =
        Submodule.Quotient.mk (LaurentPolynomial.T (n : ℤ) * g) := by
    intro n
    induction n with
    | zero =>
      intro g
      simp
    | succ n ih =>
      intro g
      rw [pow_succ']
      change (sphereThreeMonopoleTriad R).uTo
        (((sphereThreeMonopoleTriad R).uTo ^ n) (Submodule.Quotient.mk g)) = _
      rw [ih]
      change Submodule.Quotient.mk (LaurentPolynomial.T 1 * (LaurentPolynomial.T (n : ℤ) * g)) = _
      rw [← mul_assoc, ← LaurentPolynomial.T_add, Nat.cast_succ, add_comm]
  refine ⟨f.coeff.support.sup fun m ↦ (-m).toNat, ?_⟩
  rw [hpow, Submodule.Quotient.mk_eq_zero, mem_nonnegLaurentSubmodule_iff]
  intro k hk
  rw [LaurentPolynomial.coeff_T_mul]
  by_contra hne
  have hmem : k - ↑(f.coeff.support.sup fun m ↦ (-m).toNat) ∈ f.coeff.support :=
    Finsupp.mem_support_iff.mpr hne
  have hle : (-(k - ↑(f.coeff.support.sup fun m ↦ (-m).toNat))).toNat ≤
      f.coeff.support.sup fun m ↦ (-m).toNat :=
    Finset.le_sup (f := fun m : ℤ ↦ (-m).toNat) hmem
  omega

/-- Over any nontrivial commutative ring $R$, all three modules of `sphereThreeMonopoleTriad R`
are nontrivial and `uTo` is nonzero. -/
theorem nontrivial_sphereThreeMonopoleTriad [Nontrivial R] :
    Nontrivial (LaurentPolynomial R ⧸ nonnegLaurentSubmodule R) ∧
      Nontrivial (nonnegLaurentSubmodule R) ∧
      (sphereThreeMonopoleTriad R).uTo ≠ 0 := by
  have h1mem : (1 : LaurentPolynomial R) ∈ nonnegLaurentSubmodule R := by
    intro n hn
    change (Finsupp.single (0 : ℤ) (1 : R)) n = 0
    exact Finsupp.single_eq_of_ne (by omega)
  have hFrom : Nontrivial (nonnegLaurentSubmodule R) :=
    ⟨⟨1, h1mem⟩, 0, fun h ↦ one_ne_zero (congrArg Subtype.val h)⟩
  have hTm1_not : (LaurentPolynomial.T (-1) : LaurentPolynomial R) ∉ nonnegLaurentSubmodule R := by
    intro hm
    have hc := hm (-1) (by omega)
    change (Finsupp.single (-1 : ℤ) (1 : R)) (-1) = 0 at hc
    simp at hc
  have hTo : Nontrivial (LaurentPolynomial R ⧸ nonnegLaurentSubmodule R) :=
    ⟨Submodule.Quotient.mk (LaurentPolynomial.T (-1)), 0, fun h ↦
      hTm1_not ((Submodule.Quotient.mk_eq_zero _).mp h)⟩
  have huTo : (sphereThreeMonopoleTriad R).uTo ≠ 0 := by
    intro h0
    have happ := LinearMap.congr_fun h0 (Submodule.Quotient.mk (LaurentPolynomial.T (-2)))
    change Submodule.Quotient.mk (LaurentPolynomial.T 1 * LaurentPolynomial.T (-2)) = 0 at happ
    rw [← LaurentPolynomial.T_add, show (1 : ℤ) + (-2) = -1 by ring] at happ
    exact hTm1_not ((Submodule.Quotient.mk_eq_zero _).mp happ)
  exact ⟨hTo, hFrom, huTo⟩

/-- **Standard-axiom non-$L$-space witness**: extending the $S^3$ Laurent tower by a rank-$1$
reduced summand $R$ (with trivial $U$-action on $R$) yields a genuine `MonopoleFloerTriad`
whose reduced Floer homology has rank $1$ ($j_* \neq 0$). -/
def reducedRankOneMonopoleTriad :
    MonopoleFloerTriad R
      ((LaurentPolynomial R ⧸ nonnegLaurentSubmodule R) × R)
      (nonnegLaurentSubmodule R × R)
      (LaurentPolynomial R) where
  uTo := (sphereThreeMonopoleTriad R).uTo.prodMap 0
  uFrom := (sphereThreeMonopoleTriad R).uFrom.prodMap 0
  uBar := (sphereThreeMonopoleTriad R).uBar
  uBarInv := (sphereThreeMonopoleTriad R).uBarInv
  iMap := LinearMap.prod (nonnegLaurentSubmodule R).mkQ 0
  jMap := LinearMap.prod 0 (LinearMap.snd _ _ _)
  pMap := (nonnegLaurentSubmodule R).subtype.comp (LinearMap.fst _ _ _)
  uBar_comp_uBarInv := (sphereThreeMonopoleTriad R).uBar_comp_uBarInv
  uBarInv_comp_uBar := (sphereThreeMonopoleTriad R).uBarInv_comp_uBar
  exact_to := by
    ext ⟨q, r⟩
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro hj
      have hr : r = 0 := congrArg Prod.snd hj
      obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      exact ⟨f, Prod.ext rfl hr.symm⟩
    · rintro ⟨_, h⟩
      have hr : (0 : R) = r := congrArg Prod.snd h
      exact Prod.ext rfl hr.symm
  exact_from := by
    ext ⟨s, r⟩
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro hs
      have hs0 : s = 0 := Subtype.ext hs
      exact ⟨(0, r), Prod.ext hs0.symm rfl⟩
    · rintro ⟨⟨_, _⟩, h⟩
      have hs0 : (0 : nonnegLaurentSubmodule R) = s := congrArg Prod.fst h
      exact congrArg Subtype.val hs0.symm
  exact_bar := by
    ext f
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro hf
      have hq : (nonnegLaurentSubmodule R).mkQ f = 0 := congrArg Prod.fst hf
      have hmem : f ∈ nonnegLaurentSubmodule R := (Submodule.Quotient.mk_eq_zero _).mp hq
      exact ⟨(⟨f, hmem⟩, 0), rfl⟩
    · rintro ⟨⟨s, _⟩, rfl⟩
      exact Prod.ext ((Submodule.Quotient.mk_eq_zero _).mpr s.2) rfl
  comm_i := LinearMap.ext fun _ ↦ Prod.ext rfl rfl
  comm_j := LinearMap.ext fun ⟨_, _⟩ ↦ Prod.ext (by simp) (by simp)
  comm_p := LinearMap.ext fun ⟨_, _⟩ ↦ rfl

@[simp]
theorem reducedRankOneMonopoleTriad_jMap :
    (reducedRankOneMonopoleTriad R).jMap = LinearMap.prod 0 (LinearMap.snd _ _ _) := by
  rfl

/-- Over any nontrivial commutative ring $R$, `reducedRankOneMonopoleTriad R` is not a monopole
$L$-space (sharpness witness showing `MonopoleFloerTriad` admits $j_* \neq 0$). -/
theorem not_isMonopoleLSpace_reducedRankOneMonopoleTriad [Nontrivial R] :
    ¬ (reducedRankOneMonopoleTriad R).IsMonopoleLSpace := by
  rw [MonopoleFloerTriad.isMonopoleLSpace_iff]
  intro h0
  have happ := congrArg Prod.snd (LinearMap.congr_fun h0 (0, 1))
  simp [reducedRankOneMonopoleTriad_jMap] at happ

/-- The reduced Floer module of `reducedRankOneMonopoleTriad R` is canonically $R$-linearly
isomorphic to $R$. -/
def reducedFromEquivRankOne :
    (reducedRankOneMonopoleTriad R).reducedFrom ≃ₗ[R] R where
  toFun x := x.1.2
  invFun r := ⟨(0, r), by
    simp [MonopoleFloerTriad.mem_reducedFrom_iff, reducedRankOneMonopoleTriad]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by
    ext1
    have hx0 : (x.1.1 : LaurentPolynomial R) = 0 := by
      simpa [MonopoleFloerTriad.mem_reducedFrom_iff, reducedRankOneMonopoleTriad] using x.2
    have hx : x.1.1 = 0 := Subtype.ext hx0
    exact Prod.ext hx.symm rfl
  right_inv _ := rfl

@[simp]
theorem reducedFromEquivRankOne_apply (x : (reducedRankOneMonopoleTriad R).reducedFrom) :
    reducedFromEquivRankOne R x = x.1.2 := by
  rfl

end LaurentTowerWitnesses

/-! ### 3. Framed Instanton Floer Surgery Exact Triangles -/

section FramedInstantonSurgery

universe u v

/-- **Kronheimer–Mrowka framed instanton surgery exact triangle**: an exact triangle of $R$-modules
$I^\#(Y) \to I^\#(Y_0(K)) \to I^\#(Y_1(K)) \to I^\#(Y)$ induced by the elementary surgery
2-handle cobordisms. -/
@[ext]
structure FramedInstantonSurgeryTriangle (R : Type u) [CommRing R]
    (IY IY0 IY1 : Type v) [AddCommGroup IY] [Module R IY]
    [AddCommGroup IY0] [Module R IY0] [AddCommGroup IY1] [Module R IY1] where
  /-- Cobordism map $I^\#(Y) \to I^\#(Y_0(K))$. -/
  cobordismYToY0 : IY →ₗ[R] IY0
  /-- Cobordism map $I^\#(Y_0(K)) \to I^\#(Y_1(K))$. -/
  cobordismY0ToY1 : IY0 →ₗ[R] IY1
  /-- Cobordism map $I^\#(Y_1(K)) \to I^\#(Y)$. -/
  cobordismY1ToY : IY1 →ₗ[R] IY
  /-- Exactness at $I^\#(Y_0(K))$. -/
  exact_y0 : LinearMap.ker cobordismY0ToY1 = LinearMap.range cobordismYToY0
  /-- Exactness at $I^\#(Y_1(K))$. -/
  exact_y1 : LinearMap.ker cobordismY1ToY = LinearMap.range cobordismY0ToY1
  /-- Exactness at $I^\#(Y)$. -/
  exact_y : LinearMap.ker cobordismYToY0 = LinearMap.range cobordismY1ToY

namespace FramedInstantonSurgeryTriangle

section DivisionRingRankBounds

variable {K : Type u} [Field K]
  {IY IY0 IY1 : Type v} [AddCommGroup IY] [Module K IY] [FiniteDimensional K IY]
  [AddCommGroup IY0] [Module K IY0] [FiniteDimensional K IY0]
  [AddCommGroup IY1] [Module K IY1] [FiniteDimensional K IY1]
  (T : FramedInstantonSurgeryTriangle K IY IY0 IY1)

private theorem finrank_triad_eq :
    Module.finrank K IY =
        Module.finrank K (LinearMap.range T.cobordismYToY0) +
          Module.finrank K (LinearMap.range T.cobordismY1ToY) ∧
      Module.finrank K IY0 =
        Module.finrank K (LinearMap.range T.cobordismY0ToY1) +
          Module.finrank K (LinearMap.range T.cobordismYToY0) ∧
      Module.finrank K IY1 =
        Module.finrank K (LinearMap.range T.cobordismY1ToY) +
          Module.finrank K (LinearMap.range T.cobordismY0ToY1) := by
  have rnY := LinearMap.finrank_range_add_finrank_ker T.cobordismYToY0
  have rn0 := LinearMap.finrank_range_add_finrank_ker T.cobordismY0ToY1
  have rn1 := LinearMap.finrank_range_add_finrank_ker T.cobordismY1ToY
  rw [T.exact_y] at rnY
  rw [T.exact_y0] at rn0
  rw [T.exact_y1] at rn1
  exact ⟨rnY.symm, rn0.symm, rn1.symm⟩

/-- Total dimension identity for a finite-dimensional framed instanton surgery exact triangle:
$\dim I^\#(Y) + \dim I^\#(Y_0) + \dim I^\#(Y_1) = 2(\mathrm{rk}\,f + \mathrm{rk}\,g +
\mathrm{rk}\,h)$. -/
theorem sum_finrank_eq_two_mul_sum_range :
    Module.finrank K IY + Module.finrank K IY0 + Module.finrank K IY1 =
      2 * (Module.finrank K (LinearMap.range T.cobordismYToY0) +
        Module.finrank K (LinearMap.range T.cobordismY0ToY1) +
        Module.finrank K (LinearMap.range T.cobordismY1ToY)) := by
  obtain ⟨hY, h0, h1⟩ := T.finrank_triad_eq
  omega

/-- The sum of the three instanton Floer ranks in a surgery exact triangle is always even. -/
theorem even_sum_finrank (T : FramedInstantonSurgeryTriangle K IY IY0 IY1) :
    Even (Module.finrank K IY + Module.finrank K IY0 + Module.finrank K IY1) := by
  rw [T.sum_finrank_eq_two_mul_sum_range]
  exact even_two_mul _

/-- Framed instanton surgery rank subadditivity:
$\dim I^\#(Y) \le \dim I^\#(Y_0(K)) + \dim I^\#(Y_1(K))$. -/
theorem finrank_iy_le_add (T : FramedInstantonSurgeryTriangle K IY IY0 IY1) :
    Module.finrank K IY ≤ Module.finrank K IY0 + Module.finrank K IY1 := by
  obtain ⟨hY, h0, h1⟩ := T.finrank_triad_eq
  omega

/-- Framed instanton surgery rank subadditivity at $0$-surgery:
$\dim I^\#(Y_0(K)) \le \dim I^\#(Y) + \dim I^\#(Y_1(K))$. -/
theorem finrank_iy0_le_add (T : FramedInstantonSurgeryTriangle K IY IY0 IY1) :
    Module.finrank K IY0 ≤ Module.finrank K IY + Module.finrank K IY1 := by
  obtain ⟨hY, h0, h1⟩ := T.finrank_triad_eq
  omega

/-- Framed instanton surgery rank subadditivity at $1$-surgery:
$\dim I^\#(Y_1(K)) \le \dim I^\#(Y) + \dim I^\#(Y_0(K))$. -/
theorem finrank_iy1_le_add (T : FramedInstantonSurgeryTriangle K IY IY0 IY1) :
    Module.finrank K IY1 ≤ Module.finrank K IY + Module.finrank K IY0 := by
  obtain ⟨hY, h0, h1⟩ := T.finrank_triad_eq
  omega

end DivisionRingRankBounds

end FramedInstantonSurgeryTriangle

end FramedInstantonSurgery

/-! ### 4. Indefinite Spin Lattice Families $(-E_8)^{2k} \oplus H^m$ Under Standard Axioms -/

section SpinLatticeFamilies

open TauCeti

/-- The even unimodular lattice $(-E_8)^{\oplus 2k} \oplus H^{\oplus m}$ of signature $-16k$ and
rank $16k + 2m$, realized smoothly at $(k, m) = (1, 3)$ by $K3$ and at $(k, m) = (2, 6)$ by
$K3 \# K3$. -/
def negE8EvenPowPlusHyp (k m : ℕ) :
    IntegralLattice ((Fin k → (Fin 8 → ℚ) × (Fin 8 → ℚ)) × (Fin m → Fin 2 → ℚ)) :=
  (((-IntegralLattice.typeE₈RootLattice).orthogonalSum
    (-IntegralLattice.typeE₈RootLattice)).coordinatePower (Fin k)).orthogonalSum
    (PaperLib.IntegralLattice.hyperbolicPow m)

/-- Definitional unfolding of `negE8EvenPowPlusHyp k m`. -/
theorem negE8EvenPowPlusHyp_def (k m : ℕ) :
    negE8EvenPowPlusHyp k m =
      (((-IntegralLattice.typeE₈RootLattice).orthogonalSum
        (-IntegralLattice.typeE₈RootLattice)).coordinatePower (Fin k)).orthogonalSum
        (PaperLib.IntegralLattice.hyperbolicPow m) := by
  rfl

private noncomputable def negE8PairPowSuccIsometry (k : ℕ) :
    IntegralLattice.Isometry
      (((-IntegralLattice.typeE₈RootLattice).orthogonalSum
        (-IntegralLattice.typeE₈RootLattice)).coordinatePower (Fin (k + 1)))
      ((((-IntegralLattice.typeE₈RootLattice).orthogonalSum
        (-IntegralLattice.typeE₈RootLattice)).coordinatePower (Fin k)).orthogonalSum
        ((-IntegralLattice.typeE₈RootLattice).orthogonalSum
          (-IntegralLattice.typeE₈RootLattice))) where
  toIsometryEquiv :=
    { toFun := fun f ↦ (Fin.init f, f (Fin.last k))
      invFun := fun p ↦ Fin.snoc p.1 p.2
      left_inv := fun f ↦ Fin.snoc_init_self f
      right_inv := fun ⟨g, v⟩ ↦ Prod.ext (by simp) (by simp)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      map_app' := fun x y ↦ by
        simp only [IntegralLattice.pi_form,
          IntegralLattice.piForm_apply, IntegralLattice.orthogonalSum_form,
          LinearMap.BilinForm.prod_apply, Fin.sum_univ_castSucc]
        rfl }
  map_carrier := by
    ext ⟨g, v⟩
    simp only [Submodule.mem_map, Submodule.mem_prod,
      IntegralLattice.orthogonalSum_carrier, IntegralLattice.mem_pi_carrier_iff]
    constructor
    · rintro ⟨f, hf, hfv⟩
      have hg : Fin.init f = g := congrArg Prod.fst hfv
      have hv : f (Fin.last k) = v := congrArg Prod.snd hfv
      subst hg; subst hv
      exact ⟨fun i ↦ hf i.castSucc, hf (Fin.last k)⟩
    · rintro ⟨hg, hv⟩
      let f : Fin (k + 1) → (Fin 8 → ℚ) × (Fin 8 → ℚ) := Fin.snoc g v
      refine ⟨f, fun i ↦ ?_, Prod.ext (by change Fin.init f = g; simp [f])
        (by change f (Fin.last k) = v; simp [f])⟩
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa only [f, Fin.snoc_last] using hv
      · simpa only [f, Fin.snoc_castSucc] using hg j

/-- Every lattice `negE8EvenPowPlusHyp k m` is even. -/
theorem isEven_negE8EvenPowPlusHyp (k m : ℕ) : (negE8EvenPowPlusHyp k m).IsEven := by
  rw [negE8EvenPowPlusHyp_def, IntegralLattice.isEven_orthogonalSum_iff]
  have hpair : ((-IntegralLattice.typeE₈RootLattice).orthogonalSum
      (-IntegralLattice.typeE₈RootLattice)).IsEven := by
    rw [IntegralLattice.isEven_orthogonalSum_iff, IntegralLattice.isEven_neg_iff]
    exact ⟨IntegralLattice.isEven_typeE₈RootLattice, IntegralLattice.isEven_typeE₈RootLattice⟩
  exact ⟨hpair.coordinatePower (Fin k), PaperLib.IntegralLattice.isEven_hyperbolicPow m⟩

/-- Every lattice `negE8EvenPowPlusHyp k m` is unimodular. -/
theorem isUnimodular_negE8EvenPowPlusHyp (k m : ℕ) : (negE8EvenPowPlusHyp k m).IsUnimodular := by
  rw [negE8EvenPowPlusHyp_def, PaperLib.IntegralLattice.isUnimodular_orthogonalSum_iff]
  refine ⟨?_, PaperLib.IntegralLattice.isUnimodular_hyperbolicPow m⟩
  induction k with
  | zero =>
    rw [IntegralLattice.isUnimodular_iff_dualCarrier_le]
    intro x _
    rw [Subsingleton.elim x 0]
    exact (((-IntegralLattice.typeE₈RootLattice).orthogonalSum
      (-IntegralLattice.typeE₈RootLattice)).coordinatePower (Fin 0)).carrier.zero_mem
  | succ k ih =>
    rw [(negE8PairPowSuccIsometry k).isUnimodular_iff,
      PaperLib.IntegralLattice.isUnimodular_orthogonalSum_iff]
    refine ⟨ih, ?_⟩
    have hneg : (-IntegralLattice.typeE₈RootLattice).IsUnimodular := by
      rw [IntegralLattice.isUnimodular_iff_discriminant_eq_one,
        IntegralLattice.discriminant_neg,
        ← IntegralLattice.isUnimodular_iff_discriminant_eq_one]
      exact IntegralLattice.isUnimodular_typeE₈RootLattice
    exact (PaperLib.IntegralLattice.isUnimodular_orthogonalSum_iff _ _).mpr ⟨hneg, hneg⟩

/-- The positive index of inertia of `negE8EvenPowPlusHyp k m` is `m`. -/
@[simp]
theorem sigPos_negE8EvenPowPlusHyp (k m : ℕ) : (negE8EvenPowPlusHyp k m).sigPos = m := by
  rw [negE8EvenPowPlusHyp_def, IntegralLattice.sigPos_orthogonalSum,
    PaperLib.IntegralLattice.sigPos_hyperbolicPow]
  suffices h0 : (((-IntegralLattice.typeE₈RootLattice).orthogonalSum
      (-IntegralLattice.typeE₈RootLattice)).coordinatePower (Fin k)).sigPos = 0 by omega
  induction k with
  | zero =>
    have hsum := (((-IntegralLattice.typeE₈RootLattice).orthogonalSum
      (-IntegralLattice.typeE₈RootLattice)).coordinatePower (Fin 0)).signature_sum_eq_finrank
    have hfin : Module.finrank ℚ (Fin 0 → (Fin 8 → ℚ) × (Fin 8 → ℚ)) = 0 :=
      Module.finrank_zero_of_subsingleton
    omega
  | succ k ih =>
    rw [(negE8PairPowSuccIsometry k).sigPos_eq, IntegralLattice.sigPos_orthogonalSum, ih,
      IntegralLattice.sigPos_orthogonalSum, IntegralLattice.sigPos_neg,
      PaperLib.IntegralLattice.sigNeg_typeE₈RootLattice]

/-- The negative index of inertia of `negE8EvenPowPlusHyp k m` is `16 * k + m`. -/
@[simp]
theorem sigNeg_negE8EvenPowPlusHyp (k m : ℕ) :
    (negE8EvenPowPlusHyp k m).sigNeg = 16 * k + m := by
  rw [negE8EvenPowPlusHyp_def, IntegralLattice.sigNeg_orthogonalSum,
    PaperLib.IntegralLattice.sigNeg_hyperbolicPow]
  suffices h16 : (((-IntegralLattice.typeE₈RootLattice).orthogonalSum
      (-IntegralLattice.typeE₈RootLattice)).coordinatePower (Fin k)).sigNeg = 16 * k by omega
  induction k with
  | zero =>
    have hsum := (((-IntegralLattice.typeE₈RootLattice).orthogonalSum
      (-IntegralLattice.typeE₈RootLattice)).coordinatePower (Fin 0)).signature_sum_eq_finrank
    have hfin : Module.finrank ℚ (Fin 0 → (Fin 8 → ℚ) × (Fin 8 → ℚ)) = 0 :=
      Module.finrank_zero_of_subsingleton
    omega
  | succ k ih =>
    rw [(negE8PairPowSuccIsometry k).sigNeg_eq, IntegralLattice.sigNeg_orthogonalSum, ih,
      IntegralLattice.sigNeg_orthogonalSum, IntegralLattice.sigNeg_neg,
      PaperLib.IntegralLattice.sigPos_typeE₈RootLattice]
    omega

/-- The rank of `negE8EvenPowPlusHyp k m` over $\mathbb{Z}$ is `16 * k + 2 * m`. -/
@[simp]
theorem finrank_negE8EvenPowPlusHyp (k m : ℕ) :
    Module.finrank ℤ (negE8EvenPowPlusHyp k m) = 16 * k + 2 * m := by
  rw [negE8EvenPowPlusHyp_def, IntegralLattice.finrank_orthogonalSum,
    PaperLib.IntegralLattice.finrank_hyperbolicPow, IntegralLattice.finrank_pi]
  simp only [IntegralLattice.finrank_orthogonalSum, IntegralLattice.finrank_neg,
    PaperLib.IntegralLattice.finrank_typeE₈RootLattice, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  omega

/-- The integer signature of `negE8EvenPowPlusHyp k m` equals `-16 * k`. -/
theorem signature_negE8EvenPowPlusHyp (k m : ℕ) :
    PaperLib.LinearMap.BilinForm.signatureInt (negE8EvenPowPlusHyp k m).integralForm =
      -16 * (k : ℤ) := by
  rw [PaperLib.IntegralLattice.integralForm_signatureInt, sigPos_negE8EvenPowPlusHyp,
    sigNeg_negE8EvenPowPlusHyp]
  push_cast
  ring

/-- **Standard-axiom witness ($K3 \# K3$ vs $4(-E_8) \oplus 4H$ and $4(-E_8) \oplus 5H$)**:
at $k = 2$ ($|\sigma| = 32$, capped offset $\min(\delta_{\mathrm{Stolz}}(2), 2) = 2$), the even
unimodular lattice $4(-E_8) \oplus 4H$ violates Furuta's $10/8$ inequality ($320 < 336$),
$4(-E_8) \oplus 5H$ satisfies Furuta's $10/8$ inequality with equality ($336 = 336$) yet strictly
violates the $10/8 + 4$ refinement ($336 < 352$), and the $K3 \# K3$ lattice $4(-E_8) \oplus 6H$
($b_2^+ = 6, b_2 = 44$) attains exact equality ($352 = 352$) in the $k \equiv 2 \pmod 4$ bound
(Furuta–Kametani–Matsue 2001; Hopkins–Lin–Shi–Xu 2022, Theorem 1.2). -/
example :
    (negE8EvenPowPlusHyp 2 4).IsEven ∧ (negE8EvenPowPlusHyp 2 4).IsUnimodular ∧
      8 * (PaperLib.LinearMap.BilinForm.rankInt (negE8EvenPowPlusHyp 2 4).integralForm : ℤ) <
        10 * |PaperLib.LinearMap.BilinForm.signatureInt
          (negE8EvenPowPlusHyp 2 4).integralForm| + 16 ∧
      (negE8EvenPowPlusHyp 2 5).IsEven ∧ (negE8EvenPowPlusHyp 2 5).IsUnimodular ∧
      8 * (PaperLib.LinearMap.BilinForm.rankInt (negE8EvenPowPlusHyp 2 5).integralForm : ℤ) =
        10 * |PaperLib.LinearMap.BilinForm.signatureInt
          (negE8EvenPowPlusHyp 2 5).integralForm| + 16 ∧
      8 * (PaperLib.LinearMap.BilinForm.rankInt (negE8EvenPowPlusHyp 2 5).integralForm : ℤ) <
        10 * |PaperLib.LinearMap.BilinForm.signatureInt
          (negE8EvenPowPlusHyp 2 5).integralForm| +
          16 * min (stolzOffsetFour 2 : ℤ) 2 ∧
      (negE8EvenPowPlusHyp 2 6).IsEven ∧ (negE8EvenPowPlusHyp 2 6).IsUnimodular ∧
      (negE8EvenPowPlusHyp 2 6).sigPos = 6 ∧
      8 * (PaperLib.LinearMap.BilinForm.rankInt (negE8EvenPowPlusHyp 2 6).integralForm : ℤ) =
        10 * |PaperLib.LinearMap.BilinForm.signatureInt
          (negE8EvenPowPlusHyp 2 6).integralForm| +
          16 * min (stolzOffsetFour 2 : ℤ) 2 := by
  refine ⟨isEven_negE8EvenPowPlusHyp 2 4, isUnimodular_negE8EvenPowPlusHyp 2 4, ?_,
    isEven_negE8EvenPowPlusHyp 2 5, isUnimodular_negE8EvenPowPlusHyp 2 5, ?_, ?_,
    isEven_negE8EvenPowPlusHyp 2 6, isUnimodular_negE8EvenPowPlusHyp 2 6,
    sigPos_negE8EvenPowPlusHyp 2 6, ?_⟩ <;>
  · simp only [PaperLib.IntegralLattice.integralForm_rankInt, finrank_negE8EvenPowPlusHyp,
      signature_negE8EvenPowPlusHyp, stolzOffsetFour_two]
    norm_num

/-- **Standard-axiom witness ($6(-E_8) \oplus mH$ for $m \in \{7, 8, 9\}$ at $k = 3$)**:
at $k = 3$ ($|\sigma| = 48$, capped offset $\min(\delta_{\mathrm{Stolz}}(3), 2) = 2$), the even
unimodular lattice $6(-E_8) \oplus 7H$ ($b_2^+ = 7, b_2 = 62$) attains equality in Furuta's
$10/8$ inequality ($496 = 496$) yet strictly violates the $10/8 + 4$ bound ($496 < 512$) of
Hopkins–Lin–Shi–Xu (2022, Theorem 1.2); $6(-E_8) \oplus 8H$ ($b_2^+ = 8, b_2 = 64$) attains exact
equality ($512 = 512$) in the $10/8 + 4$ bound (its smoothability remains open and is not ruled
out by `bauer_furuta_stolz_bound`); and the $K3 \# K3 \# K3$ lattice $6(-E_8) \oplus 9H$
($b_2^+ = 9, b_2 = 66$) strictly satisfies the bound ($512 < 528$). -/
example :
    (negE8EvenPowPlusHyp 3 7).IsEven ∧ (negE8EvenPowPlusHyp 3 7).IsUnimodular ∧
      8 * (PaperLib.LinearMap.BilinForm.rankInt (negE8EvenPowPlusHyp 3 7).integralForm : ℤ) =
        10 * |PaperLib.LinearMap.BilinForm.signatureInt
          (negE8EvenPowPlusHyp 3 7).integralForm| + 16 ∧
      8 * (PaperLib.LinearMap.BilinForm.rankInt (negE8EvenPowPlusHyp 3 7).integralForm : ℤ) <
        10 * |PaperLib.LinearMap.BilinForm.signatureInt
          (negE8EvenPowPlusHyp 3 7).integralForm| +
          16 * min (stolzOffsetFour 3 : ℤ) 2 ∧
      (negE8EvenPowPlusHyp 3 8).IsEven ∧ (negE8EvenPowPlusHyp 3 8).IsUnimodular ∧
      (negE8EvenPowPlusHyp 3 8).sigPos = 8 ∧
      8 * (PaperLib.LinearMap.BilinForm.rankInt (negE8EvenPowPlusHyp 3 8).integralForm : ℤ) =
        10 * |PaperLib.LinearMap.BilinForm.signatureInt
          (negE8EvenPowPlusHyp 3 8).integralForm| +
          16 * min (stolzOffsetFour 3 : ℤ) 2 ∧
      (negE8EvenPowPlusHyp 3 9).IsEven ∧ (negE8EvenPowPlusHyp 3 9).IsUnimodular ∧
      (negE8EvenPowPlusHyp 3 9).sigPos = 9 ∧
      10 * |PaperLib.LinearMap.BilinForm.signatureInt (negE8EvenPowPlusHyp 3 9).integralForm| +
          16 * min (stolzOffsetFour 3 : ℤ) 2 <
        8 * (PaperLib.LinearMap.BilinForm.rankInt (negE8EvenPowPlusHyp 3 9).integralForm : ℤ) := by
  refine ⟨isEven_negE8EvenPowPlusHyp 3 7, isUnimodular_negE8EvenPowPlusHyp 3 7, ?_, ?_,
    isEven_negE8EvenPowPlusHyp 3 8, isUnimodular_negE8EvenPowPlusHyp 3 8,
    sigPos_negE8EvenPowPlusHyp 3 8, ?_,
    isEven_negE8EvenPowPlusHyp 3 9, isUnimodular_negE8EvenPowPlusHyp 3 9,
    sigPos_negE8EvenPowPlusHyp 3 9, ?_⟩ <;>
  · simp only [PaperLib.IntegralLattice.integralForm_rankInt, finrank_negE8EvenPowPlusHyp,
      signature_negE8EvenPowPlusHyp, stolzOffsetFour_three]
    norm_num

end SpinLatticeFamilies

/-! ### 5. Published Pillars and Smooth 4-Manifold Obstruction Corollaries -/

section PublishedPillars

open TauCeti

/-- **Kronheimer–Mrowka Property P Theorem** (Kronheimer and Mrowka 2004, *Geom. Topol.* 8,
295–310, Theorem 1.1; Kronheimer and Mrowka 2007, Chapter 42; Kronheimer and Mrowka 2011,
*Publ. Math. Inst. Hautes Études Sci.* 113, 97–208): every smooth knot $K \colon S^1 \hookrightarrow
S^3$ that is not smoothly ambient isotopic to `unknot` satisfies `TauCeti.HasPropertyP K`. -/
megatheorem kronheimer_mrowka_property_p
    (K : TauCeti.SmoothCircleEmbedding (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hK : ¬ TauCeti.SmoothEmbedding.SmoothAmbientIsotopic K TauCeti.unknot) :
    TauCeti.HasPropertyP K

/-- **$\mathrm{Pin}(2)$-Equivariant Stable Cohomotopy $10/8 + 4$ Refinement**
(M. Furuta, *Monopole equation and the $11/8$-conjecture*, *Math. Res. Lett.* **8** (2001),
no. 3, 279–291, Theorem 1, DOI `10.4310/mrl.2001.v8.n3.a5`;
M. Furuta, Y. Kametani, and H. Matsue, *Spin $4$-manifolds with signature $= -32$*,
*Math. Res. Lett.* **8** (2001), no. 3, 293–301, DOI `10.4310/mrl.2001.v8.n3.a6`;
S. Bauer and M. Furuta, *A stable cohomotopy refinement of Seiberg–Witten invariants: I*,
*Invent. Math.* **155** (2004), no. 1, 1–19, DOI `10.1007/s00222-003-0288-5`;
M. J. Hopkins, J. Lin, X. D. Shi, and Z. Xu, *Intersection forms of spin $4$-manifolds and the
$\mathrm{Pin}(2)$-equivariant Mahowald invariant*, *Comm. Amer. Math. Soc.* **2** (2022),
22–132, Theorem 1.2, DOI `10.1090/cams/4`):
every closed simply connected oriented smooth $4$-manifold $(M, o)$ with even intersection form
and $|\sigma(M, o)| = 16k$ ($k \ge 1$) satisfies
$10|\sigma(M, o)| + 16\,\min(\delta_{\mathrm{Stolz}}(k), 2) \le 8\,b_2(M, o)$, yielding Furuta's
$+16$ offset ($b_2 \ge \frac{10}{8}|\sigma| + 2$) for $k \equiv 0, 1 \pmod 4$ and the proved
$10/8 + 4$ offset $+32$ ($b_2 \ge \frac{10}{8}|\sigma| + 4$) for $k \equiv 2, 3 \pmod 4$.
(`M : Type` is fixed at universe `0` because `TauCeti.TopCat.integralCohomology` and
`TauCeti.HomologicalOrientation.evalFundamentalClass` are pinned to `TopCat.{0}` / `Type 0`.) -/
megatheorem bauer_furuta_stolz_bound
    {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [SimplyConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    [IsManifold (𝓡 4) ∞ M]
    (o : TauCeti.HomologicalOrientation M (EuclideanSpace ℝ (Fin 4)) 4)
    (heven : PaperLib.LinearMap.BilinForm.IsEvenInt
      (PaperLib.HomologicalOrientation.intersectionForm o))
    {k : ℕ} (hk : 1 ≤ k) (hsig : |PaperLib.HomologicalOrientation.signature o| = 16 * (k : ℤ)) :
    10 * |PaperLib.HomologicalOrientation.signature o| + 16 * min (stolzOffsetFour k : ℤ) 2 ≤
      8 * (PaperLib.HomologicalOrientation.b2 o : ℤ)

/-- The right-handed trefoil knot in $S^3$ satisfies Property P: no nontrivial Dehn surgery on
`TauCeti.rightHandedTrefoil` is simply connected. -/
@[megatheorem_corollary]
theorem hasPropertyP_rightHandedTrefoil :
    TauCeti.HasPropertyP TauCeti.rightHandedTrefoil :=
  kronheimer_mrowka_property_p TauCeti.rightHandedTrefoil
    TauCeti.not_smoothAmbientIsotopic_rightHandedTrefoil_unknot

/-- **Unknot detection by nontrivial Dehn surgery**: a smooth knot $K \subset S^3$ is smoothly
ambient isotopic to `unknot` if and only if it fails `TauCeti.HasPropertyP`. -/
@[megatheorem_corollary]
theorem not_hasPropertyP_iff_smoothAmbientIsotopic_unknot
    (K : TauCeti.SmoothCircleEmbedding (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ¬ TauCeti.HasPropertyP K ↔
      TauCeti.SmoothEmbedding.SmoothAmbientIsotopic K TauCeti.unknot :=
  ⟨fun hnotP ↦ by
    by_contra hne
    exact hnotP (kronheimer_mrowka_property_p K hne),
    TauCeti.not_hasPropertyP_of_smoothAmbientIsotopic_unknot K⟩

@[megatheorem_corollary]
private lemma isEmpty_isometryEquiv_of_lattice_bound
    {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [SimplyConnectedSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X]
    [IsManifold (𝓡 4) ∞ X]
    (o : TauCeti.HomologicalOrientation X (EuclideanSpace ℝ (Fin 4)) 4)
    {V : Type*} [AddCommGroup V] [Module ℚ V] (L : TauCeti.IntegralLattice V)
    (hevenL : L.IsEven) (k : ℕ) (hk : 1 ≤ k)
    (hsigL : ((L.sigPos : ℤ) - L.sigNeg) = -16 * (k : ℤ))
    (hviol : 8 * (Module.finrank ℤ L : ℤ) <
      10 * (16 * (k : ℤ)) + 16 * min (stolzOffsetFour k : ℤ) 2) :
    IsEmpty ((PaperLib.HomologicalOrientation.intersectionForm o).IsometryEquiv
      L.integralForm) := by
  refine ⟨fun e ↦ ?_⟩
  have heven : PaperLib.LinearMap.BilinForm.IsEvenInt
      (PaperLib.HomologicalOrientation.intersectionForm o) :=
    (PaperLib.LinearMap.BilinForm.IsometryEquiv.isEvenInt_iff e).mpr
      ((PaperLib.IntegralLattice.integralForm_isEvenInt_iff L).mpr hevenL)
  have hb2 : PaperLib.HomologicalOrientation.b2 o = Module.finrank ℤ L := by
    rw [PaperLib.HomologicalOrientation.b2_def,
      PaperLib.LinearMap.BilinForm.IsometryEquiv.rankInt_eq e,
      PaperLib.IntegralLattice.integralForm_rankInt]
  have hsig : |PaperLib.HomologicalOrientation.signature o| = 16 * (k : ℤ) := by
    rw [PaperLib.HomologicalOrientation.signature_def,
      PaperLib.LinearMap.BilinForm.IsometryEquiv.signatureInt_eq e,
      PaperLib.IntegralLattice.integralForm_signatureInt, hsigL, abs_of_nonpos (by omega)]
    ring
  have hbf := bauer_furuta_stolz_bound o heven hk hsig
  rw [hsig, hb2] at hbf
  omega

/-- **Furuta $10/8$ Inequality $b_2^+(X) \ge 2k + 1$ and $K3$ Optimality**:
(i) every closed simply connected oriented smooth $4$-manifold $(X, o)$ with even intersection form,
nondegenerate rational pairing ($b_2 = b_2^+ + b_2^-$), and $\sigma(X, o) = -16k$ ($k \ge 1$)
satisfies $b_2(X, o) \ge \frac{10}{8}|\sigma(X, o)| + 2$ and $b_2^+(X, o) \ge 2k + 1$;
(ii) no closed simply connected smooth $4$-manifold $(X, o)$ can have intersection form isometric
to $2(-E_8) \oplus mH$ for $m \in \{1, 2\}$ (including $2(-E_8) \oplus 2H$ at $b_2^+ = 2 < 3$);
(iii) the $K3$ lattice $2(-E_8) \oplus 3H$ ($m = 3$) achieves the minimal smooth value $b_2^+ = 3$
and $b_2 = 22$ at $|\sigma| = 16$. -/
@[megatheorem_corollary]
theorem furuta_10_8_k3_optimality :
    (∀ {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
        [SimplyConnectedSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X]
        [IsManifold (𝓡 4) ∞ X]
        (o : TauCeti.HomologicalOrientation X (EuclideanSpace ℝ (Fin 4)) 4)
        {k : ℕ},
      PaperLib.LinearMap.BilinForm.IsEvenInt
        (PaperLib.HomologicalOrientation.intersectionForm o) → 1 ≤ k →
        PaperLib.HomologicalOrientation.signature o = -16 * (k : ℤ) →
        PaperLib.HomologicalOrientation.b2 o =
          PaperLib.HomologicalOrientation.b2Pos o + PaperLib.HomologicalOrientation.b2Neg o →
        10 * |PaperLib.HomologicalOrientation.signature o| + 16 ≤
            8 * (PaperLib.HomologicalOrientation.b2 o : ℤ) ∧
          2 * k + 1 ≤ PaperLib.HomologicalOrientation.b2Pos o) ∧
    (∀ {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
        [SimplyConnectedSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X]
        [IsManifold (𝓡 4) ∞ X]
        (o : TauCeti.HomologicalOrientation X (EuclideanSpace ℝ (Fin 4)) 4)
        {m : ℕ},
      1 ≤ m → m ≤ 2 →
        IsEmpty ((PaperLib.HomologicalOrientation.intersectionForm o).IsometryEquiv
          (PaperLib.IntegralLattice.negE8TwicePlusHyp m).integralForm)) ∧
    ((PaperLib.IntegralLattice.negE8TwicePlusHyp 3).sigPos = 3 ∧
      Module.finrank ℤ (PaperLib.IntegralLattice.negE8TwicePlusHyp 3) = 22) := by
  refine ⟨?_, ?_, PaperLib.IntegralLattice.sigPos_negE8TwicePlusHyp 3,
    PaperLib.IntegralLattice.finrank_negE8TwicePlusHyp 3⟩
  · intro X _ _ _ _ _ _ o k heven hk hsig hb2
    have habs : |PaperLib.HomologicalOrientation.signature o| = 16 * (k : ℤ) := by
      rw [hsig, abs_of_neg (by omega)]
      ring
    have hbf := bauer_furuta_stolz_bound o heven hk habs
    have hst : (1 : ℤ) ≤ min (stolzOffsetFour k : ℤ) 2 :=
      le_min (by exact_mod_cast one_le_stolzOffsetFour k) (by norm_num)
    have hfur : 10 * |PaperLib.HomologicalOrientation.signature o| + 16 ≤
        8 * (PaperLib.HomologicalOrientation.b2 o : ℤ) := by linarith
    have hrel : PaperLib.HomologicalOrientation.signature o =
        (PaperLib.HomologicalOrientation.b2Pos o : ℤ) -
          PaperLib.HomologicalOrientation.b2Neg o :=
      PaperLib.HomologicalOrientation.signature_eq_b2Pos_sub_b2Neg o
    refine ⟨hfur, ?_⟩
    rw [habs, hb2] at hfur
    omega
  · intro X _ _ _ _ _ _ o m hm1 hm2
    exact isEmpty_isometryEquiv_of_lattice_bound o
      (PaperLib.IntegralLattice.negE8TwicePlusHyp m)
      (PaperLib.IntegralLattice.isEven_negE8TwicePlusHyp m) 1 (by decide) (by simp)
      (by
        rw [PaperLib.IntegralLattice.finrank_negE8TwicePlusHyp, stolzOffsetFour_one]
        norm_num
        omega)

/-- **$10/8 + 4$ Refinement for $k \equiv 2 \pmod 4$ and Non-Smoothability of
$4(-E_8) \oplus 5H$** (Furuta–Kametani–Matsue 2001 for $k = 2$; Hopkins–Lin–Shi–Xu 2022,
Theorem 1.2 for general $k \equiv 2 \pmod 4$): for $k \equiv 2 \pmod 4$ ($k \ge 1$), every closed
simply connected oriented smooth $4$-manifold $(X, o)$ with even intersection form and
$|\sigma(X, o)| = 16k$ satisfies $10|\sigma(X, o)| + 32 \le 8\,b_2(X, o)$ (so
$b_2^+(X, o) \ge 2k + 2$ when $\sigma(X, o) = -16k$ and $b_2 = b_2^+ + b_2^-$); in particular, no
closed simply connected smooth $4$-manifold can have intersection form isometric to
$4(-E_8) \oplus mH$ for any $m \le 5$. -/
@[megatheorem_corollary]
theorem bauer_ten_eighths_plus_four_of_mod_four_eq_two :
    (∀ {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
        [SimplyConnectedSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X]
        [IsManifold (𝓡 4) ∞ X]
        (o : TauCeti.HomologicalOrientation X (EuclideanSpace ℝ (Fin 4)) 4)
        {k : ℕ},
      PaperLib.LinearMap.BilinForm.IsEvenInt
        (PaperLib.HomologicalOrientation.intersectionForm o) → 1 ≤ k → k % 4 = 2 →
        |PaperLib.HomologicalOrientation.signature o| = 16 * (k : ℤ) →
        10 * |PaperLib.HomologicalOrientation.signature o| + 32 ≤
          8 * (PaperLib.HomologicalOrientation.b2 o : ℤ)) ∧
    (∀ {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
        [SimplyConnectedSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X]
        [IsManifold (𝓡 4) ∞ X]
        (o : TauCeti.HomologicalOrientation X (EuclideanSpace ℝ (Fin 4)) 4)
        {m : ℕ},
      m ≤ 5 →
        IsEmpty ((PaperLib.HomologicalOrientation.intersectionForm o).IsometryEquiv
          (negE8EvenPowPlusHyp 2 m).integralForm)) := by
  refine ⟨?_, ?_⟩
  · intro X _ _ _ _ _ _ o k heven hk hmod hsig
    have hbf := bauer_furuta_stolz_bound o heven hk hsig
    rw [stolzOffsetFour_of_mod_four_eq_two hmod] at hbf
    norm_num at hbf
    exact hbf
  · intro X _ _ _ _ _ _ o m hm
    exact isEmpty_isometryEquiv_of_lattice_bound o (negE8EvenPowPlusHyp 2 m)
      (isEven_negE8EvenPowPlusHyp 2 m) 2 (by decide)
      (by
        rw [sigPos_negE8EvenPowPlusHyp, sigNeg_negE8EvenPowPlusHyp]
        push_cast
        ring)
      (by
        rw [finrank_negE8EvenPowPlusHyp, stolzOffsetFour_two]
        norm_num
        omega)

/-- **Unified Kronheimer–Mrowka and $\mathrm{Pin}(2)$-Equivariant $10/8$ Pillar Interface**:
combines Property P knot nontriviality detection and the $\mathrm{Pin}(2)$-equivariant $10/8 + 4$
refinement into a single corollary summary. -/
@[megatheorem_corollary]
theorem kronheimer_mrowka_furuta_bauer :
    (∀ (K : TauCeti.SmoothCircleEmbedding (𝓡 3)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      ¬ TauCeti.SmoothEmbedding.SmoothAmbientIsotopic K TauCeti.unknot →
        TauCeti.HasPropertyP K) ∧
      (∀ {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
          [SimplyConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
          [IsManifold (𝓡 4) ∞ M]
          (o : TauCeti.HomologicalOrientation M (EuclideanSpace ℝ (Fin 4)) 4)
          {k : ℕ},
        PaperLib.LinearMap.BilinForm.IsEvenInt
          (PaperLib.HomologicalOrientation.intersectionForm o) → 1 ≤ k →
          |PaperLib.HomologicalOrientation.signature o| = 16 * (k : ℤ) →
          10 * |PaperLib.HomologicalOrientation.signature o| +
              16 * min (stolzOffsetFour k : ℤ) 2 ≤
            8 * (PaperLib.HomologicalOrientation.b2 o : ℤ)) := by
  refine ⟨kronheimer_mrowka_property_p, ?_⟩
  intro M _ _ _ _ _ _ o k heven hk hsig
  exact bauer_furuta_stolz_bound o heven hk hsig

/-- **$10/8 + 4$ Refinement for $k \equiv 3 \pmod 4$ and Non-Smoothability of
$6(-E_8) \oplus 7H$** (Hopkins–Lin–Shi–Xu 2022, *Comm. Amer. Math. Soc.* 2, 22–132,
Theorem 1.2): for $k \equiv 3 \pmod 4$, every closed simply connected oriented smooth $4$-manifold
$(X, o)$ with even intersection form and $|\sigma(X, o)| = 16k$ satisfies
$10|\sigma(X, o)| + 32 \le 8\,b_2(X, o)$ (so $b_2^+(X, o) \ge 2k + 2$ when
$\sigma(X, o) = -16k$ and $b_2 = b_2^+ + b_2^-$, while smoothability at equality
$b_2^+ = 2k + 2$ remains open); in particular, no closed simply connected smooth $4$-manifold can
have intersection form isometric to $6(-E_8) \oplus mH$ for any $m \le 7$. -/
@[megatheorem_corollary]
theorem ten_eighths_plus_four_of_mod_four_eq_three :
    (∀ {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
        [SimplyConnectedSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X]
        [IsManifold (𝓡 4) ∞ X]
        (o : TauCeti.HomologicalOrientation X (EuclideanSpace ℝ (Fin 4)) 4)
        {k : ℕ},
      PaperLib.LinearMap.BilinForm.IsEvenInt
        (PaperLib.HomologicalOrientation.intersectionForm o) → k % 4 = 3 →
        |PaperLib.HomologicalOrientation.signature o| = 16 * (k : ℤ) →
        10 * |PaperLib.HomologicalOrientation.signature o| + 32 ≤
          8 * (PaperLib.HomologicalOrientation.b2 o : ℤ)) ∧
    (∀ {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
        [SimplyConnectedSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X]
        [IsManifold (𝓡 4) ∞ X]
        (o : TauCeti.HomologicalOrientation X (EuclideanSpace ℝ (Fin 4)) 4)
        {m : ℕ},
      m ≤ 7 →
        IsEmpty ((PaperLib.HomologicalOrientation.intersectionForm o).IsometryEquiv
          (negE8EvenPowPlusHyp 3 m).integralForm)) := by
  refine ⟨?_, ?_⟩
  · intro X _ _ _ _ _ _ o k heven hmod hsig
    have hk : 1 ≤ k := by omega
    have hbf := bauer_furuta_stolz_bound o heven hk hsig
    rw [stolzOffsetFour_of_mod_four_eq_three hmod] at hbf
    norm_num at hbf
    exact hbf
  · intro X _ _ _ _ _ _ o m hm
    exact isEmpty_isometryEquiv_of_lattice_bound o (negE8EvenPowPlusHyp 3 m)
      (isEven_negE8EvenPowPlusHyp 3 m) 3 (by decide)
      (by
        rw [sigPos_negE8EvenPowPlusHyp, sigNeg_negE8EvenPowPlusHyp]
        push_cast
        ring)
      (by
        rw [finrank_negE8EvenPowPlusHyp, stolzOffsetFour_three]
        norm_num
        omega)

end PublishedPillars

end PaperLib.LowDimTopology.FourManifold
