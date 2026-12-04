/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.Cobordism.HandleTrading.Birth
public import PaperLib.AlgebraicTopology.Cobordism.HandleTrading.CancelSubcomplex

import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Elementary Morse Pair Cancellation and Smale Handle Trading

Building on `PaperLib.AlgebraicTopology.Cobordism.HandleTrading.Birth` and
`PaperLib.AlgebraicTopology.Cobordism.HandleTrading.CancelSubcomplex`, this module formalizes
elementary Morse pair cancellation (`PaperLib.ChainComplex.cancelPair`) and Smale's index-trading
operation (`PaperLib.ChainComplex.smaleTrade`) on Mathlib chain complexes
`ChainComplex (ModuleCat K) ℕ` over a division ring $K$ under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Elementary Morse pair cancellation** (`PaperLib.ChainComplex.cancelPair`): whenever
   $\partial_{k+1} \neq 0$, selects a witness pair `(cancelWitnessVec, cancelWitnessFunctional)`
   with $\varphi(\partial_{k+1}(v)) = 1$ and passes to `cancelSubcomplex`, yielding a canonical
   chain-homotopy equivalence (`PaperLib.ChainComplex.cancelPairHomotopyEquiv`), degreewise
   homology isomorphisms (`PaperLib.ChainComplex.cancelPairHomologyIso`), Betti invariance, and
   exact decrements of $c_k$, $c_{k+1}$, and $q_k$ by $1$ whenever $1 \le q_k(C)$.
2. **Smale's index-trading operation** (`PaperLib.ChainComplex.smaleTrade`): composes pair
   cancellation at index $k$ with Cerf elementary birth at index $k + 1$ to trade a generator of
   degree $k$ for a generator of degree $k + 2$ while preserving all homology groups, keeping
   $c_{k+1}$ unchanged, shifting unit-rank two-index $(k, k + 1)$ normal forms into $(k + 1, k + 2)$
   normal form (`PaperLib.ChainComplex.IsTwoIndexComplex.smaleTrade_of_chainRank_eq_one`), and
   providing concrete rational witnesses.

## Main definitions

- `PaperLib.ChainComplex.cancelWitnessVec`, `PaperLib.ChainComplex.cancelWitnessFunctional`:
  chosen cancellation witness vector and dual linear functional when $\partial_{k+1} \neq 0$.
- `PaperLib.ChainComplex.cancelPair`, `PaperLib.ChainComplex.cancelPairHomotopyEquiv`,
  `PaperLib.ChainComplex.cancelPairHomologyIso`: elementary Morse pair cancellation over a
  division ring $K$ and its canonical chain-homotopy equivalence and homology isomorphism.
- `PaperLib.ChainComplex.smaleTrade`, `PaperLib.ChainComplex.smaleTradeHomotopyEquiv`,
  `PaperLib.ChainComplex.smaleTradeHomologyIso`: Smale's index-trading operation composing
  degree-$k$ cancellation with degree-$(k + 1)$ Cerf birth, together with its homotopy equivalence
  and homology isomorphism.

## Main results

- `PaperLib.ChainComplex.cancelWitnessVec_spec`,
  `PaperLib.ChainComplex.cancelWitnessFunctional_spec`: nonvanishing and dual normalization
  $\varphi(\partial_{k+1}(v)) = 1$ for the chosen cancellation witness pair.
- `PaperLib.ChainComplex.cancelPair_of_d_ne_zero`,
  `PaperLib.ChainComplex.cancelPair_of_d_eq_zero`,
  `PaperLib.ChainComplex.d_hom_ne_zero_of_one_le_boundaryRank`,
  `PaperLib.ChainComplex.instModuleFiniteCancelPair`,
  `PaperLib.ChainComplex.bettiNumber_cancelPair`,
  `PaperLib.ChainComplex.chainRank_cancelPair_self`,
  `PaperLib.ChainComplex.chainRank_cancelPair_succ`,
  `PaperLib.ChainComplex.chainRank_cancelPair_of_ne`,
  `PaperLib.ChainComplex.boundaryRank_cancelPair_self`,
  `PaperLib.ChainComplex.boundaryRank_cancelPair_of_ne`: branch characterizations,
  nonvanishing differential criterion, finite-dimensionality, Betti invariance, and exact rank
  decrements of `cancelPair`.
- `PaperLib.ChainComplex.instModuleFiniteSmaleTrade`,
  `PaperLib.ChainComplex.smaleTrade_of_d_eq_zero`,
  `PaperLib.ChainComplex.bettiNumber_smaleTrade`,
  `PaperLib.ChainComplex.chainRank_smaleTrade_self`,
  `PaperLib.ChainComplex.chainRank_smaleTrade_self_add_one`,
  `PaperLib.ChainComplex.chainRank_smaleTrade_add_two`,
  `PaperLib.ChainComplex.chainRank_smaleTrade_of_ne`,
  `PaperLib.ChainComplex.boundaryRank_smaleTrade_self`,
  `PaperLib.ChainComplex.boundaryRank_smaleTrade_succ`,
  `PaperLib.ChainComplex.one_le_boundaryRank_smaleTrade_succ`,
  `PaperLib.ChainComplex.boundaryRank_smaleTrade_of_ne`,
  `PaperLib.ChainComplex.boundaryRank_smaleTrade_top`,
  `PaperLib.ChainComplex.IsTwoIndexComplex.smaleTrade_of_chainRank_eq_one`: finite-dimensionality,
  degenerate reduction, Betti invariance, exact chain/boundary rank transitions, and two-index
  normal-form shift under `smaleTrade`.
- `PaperLib.ChainComplex.chainRank_cerfBirth_two_three_rat`,
  `PaperLib.ChainComplex.chainRank_cancelPair_two_three_rat`,
  `PaperLib.ChainComplex.chainRank_smaleTrade_two_three_rat`,
  `PaperLib.ChainComplex.isTwoIndexComplex_smaleTrade_two_one_rat`: concrete rational witnesses.

## References

* [J. Milnor, *Lectures on the h-Cobordism Theorem*][milnor1965] (1965), Princeton University
  Press, DOI 10.1515/9781400878055.
* [J. Milnor, *Morse Theory*][milnor1963] (1963), Princeton University Press,
  DOI 10.1515/9781400881802.
* [S. Smale, *Generalized Poincaré's Conjecture in Dimensions Greater Than Four*][smale1961], Annals
  of Mathematics (1961), DOI 10.2307/1970239.
* [J. Cerf, *La stratification naturelle des espaces de fonctions différentiables réelles et le
  théorème de la pseudo-isotopie*][cerf1970], Publications Mathématiques de l'IHÉS (1970),
  DOI 10.1007/bf02684687.

## Tags

cobordism, handle trading, Morse cancellation, Smale handle trading, chain complex
-/

public section

section CancelPairAPI
open CategoryTheory
universe u
namespace PaperLib.ChainComplex
open _root_.ChainComplex

/-- Chosen chain element $v \in C_{k+1}$ with $\partial_{k+1}(v) \neq 0$ when
$\partial_{k+1} \neq 0$. -/
@[expose]
noncomputable def cancelWitnessVec {K : Type u} [DivisionRing K]
    {C : ChainComplex (ModuleCat.{u} K) ℕ} {k : ℕ} (h : (C.d (k + 1) k).hom ≠ 0) :
    C.X (k + 1) :=
  (DFunLike.ne_iff.mp h).choose

/-- Definitional unfolding of `cancelWitnessVec`. -/
lemma cancelWitnessVec_def {K : Type u} [DivisionRing K]
    {C : ChainComplex (ModuleCat.{u} K) ℕ} {k : ℕ} (h : (C.d (k + 1) k).hom ≠ 0) :
    cancelWitnessVec h = (DFunLike.ne_iff.mp h).choose := rfl

/-- The boundary image $\partial_{k+1}(\mathrm{cancelWitnessVec}(h))$ is nonzero. -/
theorem cancelWitnessVec_spec {K : Type u} [DivisionRing K]
    {C : ChainComplex (ModuleCat.{u} K) ℕ} {k : ℕ} (h : (C.d (k + 1) k).hom ≠ 0) :
    (C.d (k + 1) k).hom (cancelWitnessVec h) ≠ 0 :=
  (DFunLike.ne_iff.mp h).choose_spec

/-- Chosen $K$-linear functional $\varphi \colon C_k \to K$ sending
$\partial_{k+1}(\mathrm{cancelWitnessVec}(h))$ to $1$ when $\partial_{k+1} \neq 0$. -/
@[expose]
noncomputable def cancelWitnessFunctional {K : Type u} [DivisionRing K]
    {C : ChainComplex (ModuleCat.{u} K) ℕ} {k : ℕ} (h : (C.d (k + 1) k).hom ≠ 0) :
    C.X k →ₗ[K] K :=
  (LinearMap.exists_apply_eq_one (cancelWitnessVec_spec h)).choose

/-- Definitional unfolding of `cancelWitnessFunctional`. -/
lemma cancelWitnessFunctional_def {K : Type u} [DivisionRing K]
    {C : ChainComplex (ModuleCat.{u} K) ℕ} {k : ℕ} (h : (C.d (k + 1) k).hom ≠ 0) :
    cancelWitnessFunctional h =
      (LinearMap.exists_apply_eq_one (cancelWitnessVec_spec h)).choose := rfl

/-- Evaluation law $\varphi(\partial_{k+1}(v)) = 1$ for `cancelWitnessFunctional` and
`cancelWitnessVec`. -/
@[simp, grind =]
theorem cancelWitnessFunctional_spec {K : Type u} [DivisionRing K]
    {C : ChainComplex (ModuleCat.{u} K) ℕ} {k : ℕ} (h : (C.d (k + 1) k).hom ≠ 0) :
    cancelWitnessFunctional h ((C.d (k + 1) k).hom (cancelWitnessVec h)) = 1 :=
  (LinearMap.exists_apply_eq_one (cancelWitnessVec_spec h)).choose_spec

/-- Elementary Morse pair cancellation on a chain complex $C$ in `ModuleCat K` at index $k$: when
$\partial_{k+1} \colon C_{k+1} \to C_k$ is nonzero, passes to the cancellation subcomplex associated
with `(cancelWitnessVec h, cancelWitnessFunctional h)`; otherwise leaves $C$ unchanged. -/
@[expose]
noncomputable def cancelPair (K : Type u) [DivisionRing K]
    (C : ChainComplex (ModuleCat.{u} K) ℕ) (k : ℕ) : ChainComplex (ModuleCat.{u} K) ℕ :=
  let _ := Classical.propDecidable ((C.d (k + 1) k).hom ≠ 0)
  if h : (C.d (k + 1) k).hom ≠ 0 then
    cancelSubcomplex C k (cancelWitnessFunctional h)
  else C

/-- Definitional unfolding of `cancelPair`. -/
lemma cancelPair_def (K : Type u) [DivisionRing K]
    (C : ChainComplex (ModuleCat.{u} K) ℕ) (k : ℕ) :
    cancelPair K C k =
      let _ := Classical.propDecidable ((C.d (k + 1) k).hom ≠ 0)
      if h : (C.d (k + 1) k).hom ≠ 0 then
        cancelSubcomplex C k (cancelWitnessFunctional h)
      else C := rfl

/-- When $\partial_{k+1} \neq 0$, `cancelPair` equals `cancelSubcomplex` along
`cancelWitnessFunctional`. -/
lemma cancelPair_of_d_ne_zero {K : Type u} [DivisionRing K]
    (C : ChainComplex (ModuleCat.{u} K) ℕ) (k : ℕ) (h : (C.d (k + 1) k).hom ≠ 0) :
    cancelPair K C k = cancelSubcomplex C k (cancelWitnessFunctional h) := by
  rw [cancelPair_def, dite_eq_left h]

/-- When $\partial_{k+1} = 0$, `cancelPair` leaves the chain complex $C$ unchanged. -/
@[simp, grind =]
lemma cancelPair_of_d_eq_zero {K : Type u} [DivisionRing K]
    (C : ChainComplex (ModuleCat.{u} K) ℕ) (k : ℕ) (h : (C.d (k + 1) k).hom = 0) :
    cancelPair K C k = C := by
  rw [cancelPair_def, dite_eq_right (not_not.mpr h)]

/-- `cancelPair` preserves degreewise finite-dimensionality over a division ring $K$. -/
instance instModuleFiniteCancelPair (K : Type u) [DivisionRing K]
    (C : ChainComplex (ModuleCat.{u} K) ℕ) (k i : ℕ) [Module.Finite K (C.X i)] :
    Module.Finite K ((cancelPair K C k).X i) := by
  by_cases h : (C.d (k + 1) k).hom = 0
  · rw [cancelPair_of_d_eq_zero C k h]; infer_instance
  · rw [cancelPair_of_d_ne_zero C k h]; infer_instance

/-- Canonical chain-homotopy equivalence $\mathrm{Cancel}_k(C) \simeq C$. -/
noncomputable def cancelPairHomotopyEquiv (K : Type u) [DivisionRing K]
    (C : ChainComplex (ModuleCat.{u} K) ℕ) (k : ℕ) :
    HomotopyEquiv (cancelPair K C k) C := by
  classical
  exact if h : (C.d (k + 1) k).hom ≠ 0 then
    (HomotopyEquiv.ofIso (eqToIso (cancelPair_of_d_ne_zero C k h))).trans
      (cancelSubcomplexHomotopyEquiv C k (cancelWitnessVec h) (cancelWitnessFunctional h)
        (cancelWitnessFunctional_spec h))
  else
    HomotopyEquiv.ofIso (eqToIso (cancelPair_of_d_eq_zero C k (not_not.mp h)))

/-- Canonical homology isomorphism $H_i(\mathrm{Cancel}_k(C)) \cong H_i(C)$ in every degree
$i \in \mathbb{N}$. -/
@[expose]
noncomputable def cancelPairHomologyIso (K : Type u) [DivisionRing K]
    (C : ChainComplex (ModuleCat.{u} K) ℕ) (k i : ℕ) :
    (cancelPair K C k).homology i ≅ C.homology i :=
  (cancelPairHomotopyEquiv K C k).toHomologyIso i

/-- Definitional unfolding of `cancelPairHomologyIso`. -/
lemma cancelPairHomologyIso_def (K : Type u) [DivisionRing K]
    (C : ChainComplex (ModuleCat.{u} K) ℕ) (k i : ℕ) :
    cancelPairHomologyIso K C k i = (cancelPairHomotopyEquiv K C k).toHomologyIso i := rfl

/-- Elementary Morse pair cancellation preserves Betti numbers in every degree. -/
@[simp, grind =]
theorem bettiNumber_cancelPair {K : Type u} [DivisionRing K]
    (C : ChainComplex (ModuleCat.{u} K) ℕ) (k i : ℕ) :
    bettiNumber K (cancelPair K C k) i = bettiNumber K C i :=
  bettiNumber_eq_of_homotopyEquiv (cancelPairHomotopyEquiv K C k) i

/-- If the degree-$k$ boundary rank $q_k(C)$ is at least $1$, then the differential
$\partial_{k+1} \colon C_{k+1} \to C_k$ is nonzero. -/
theorem d_hom_ne_zero_of_one_le_boundaryRank {K : Type u} [DivisionRing K]
    {C : ChainComplex (ModuleCat.{u} K) ℕ} {k : ℕ} (hq : 1 ≤ boundaryRank K C k) :
    (C.d (k + 1) k).hom ≠ 0 := by
  intro h0
  rw [boundaryRank_def, h0, LinearMap.range_zero, finrank_bot] at hq
  omega

/-- When $1 \le q_k(C)$ and $C_k$ is finite-dimensional, `cancelPair` decrements $c_k(C)$ by $1$:
$c_k(\mathrm{Cancel}_k(C)) + 1 = c_k(C)$. -/
theorem chainRank_cancelPair_self {K : Type u} [DivisionRing K]
    {C : ChainComplex (ModuleCat.{u} K) ℕ} {k : ℕ} [Module.Finite K (C.X k)]
    (hq : 1 ≤ boundaryRank K C k) :
    chainRank K (cancelPair K C k) k + 1 = chainRank K C k := by
  have hd := d_hom_ne_zero_of_one_le_boundaryRank hq
  rw [cancelPair_of_d_ne_zero C k hd]
  exact chainRank_cancelSubcomplex_self (cancelWitnessFunctional_spec hd)

/-- When $1 \le q_k(C)$ and $C_{k+1}$ is finite-dimensional, `cancelPair` decrements $c_{k+1}(C)$
by $1$: $c_{k+1}(\mathrm{Cancel}_k(C)) + 1 = c_{k+1}(C)$. -/
theorem chainRank_cancelPair_succ {K : Type u} [DivisionRing K]
    {C : ChainComplex (ModuleCat.{u} K) ℕ} {k : ℕ} [Module.Finite K (C.X (k + 1))]
    (hq : 1 ≤ boundaryRank K C k) :
    chainRank K (cancelPair K C k) (k + 1) + 1 = chainRank K C (k + 1) := by
  have hd := d_hom_ne_zero_of_one_le_boundaryRank hq
  rw [cancelPair_of_d_ne_zero C k hd]
  exact chainRank_cancelSubcomplex_succ (cancelWitnessFunctional_spec hd)

/-- Outside degrees $k$ and $k + 1$, `cancelPair` leaves $c_i(C)$ unchanged. -/
@[simp, grind =]
theorem chainRank_cancelPair_of_ne {K : Type u} [DivisionRing K]
    (C : ChainComplex (ModuleCat.{u} K) ℕ) (k : ℕ) {i : ℕ} (hik : i ≠ k) (hik1 : i ≠ k + 1) :
    chainRank K (cancelPair K C k) i = chainRank K C i := by
  by_cases hd : (C.d (k + 1) k).hom = 0
  · rw [cancelPair_of_d_eq_zero C k hd]
  · rw [cancelPair_of_d_ne_zero C k hd, chainRank_cancelSubcomplex_of_ne C k _ hik hik1]

/-- When $1 \le q_k(C)$ and $C$ is degreewise finite-dimensional, `cancelPair` decrements $q_k(C)$
by $1$: $q_k(\mathrm{Cancel}_k(C)) + 1 = q_k(C)$. -/
theorem boundaryRank_cancelPair_self {K : Type u} [DivisionRing K]
    {C : ChainComplex (ModuleCat.{u} K) ℕ} [∀ j, Module.Finite K (C.X j)] {k : ℕ}
    (hq : 1 ≤ boundaryRank K C k) :
    boundaryRank K (cancelPair K C k) k + 1 = boundaryRank K C k := by
  have hd := d_hom_ne_zero_of_one_le_boundaryRank hq
  rw [cancelPair_of_d_ne_zero C k hd]
  exact boundaryRank_cancelSubcomplex_self (cancelWitnessFunctional_spec hd)

/-- Outside index $k$, `cancelPair` leaves every boundary rank $q_i(C)$ unchanged. -/
@[simp, grind =]
theorem boundaryRank_cancelPair_of_ne {K : Type u} [DivisionRing K]
    (C : ChainComplex (ModuleCat.{u} K) ℕ) [∀ j, Module.Finite K (C.X j)] (k : ℕ) {i : ℕ}
    (hik : i ≠ k) :
    boundaryRank K (cancelPair K C k) i = boundaryRank K C i := by
  by_cases hd : (C.d (k + 1) k).hom = 0
  · rw [cancelPair_of_d_eq_zero C k hd]
  · rw [cancelPair_of_d_ne_zero C k hd]
    exact boundaryRank_cancelSubcomplex_of_ne (cancelWitnessFunctional_spec hd) hik

end PaperLib.ChainComplex
end CancelPairAPI

section SmaleIndexTrading
open CategoryTheory
universe u
namespace PaperLib.ChainComplex
open _root_.ChainComplex

/-- Smale's index-trading operation on a chain complex $C$ in `ModuleCat K` at index $k$: cancels an
elementary pair in degrees $(k, k + 1)$ via `cancelPair` and adjoins a canceling pair in degrees
$(k + 1, k + 2)$ via `cerfBirth`, trading a generator of index $k$ for a generator of index $k + 2$
while preserving all homology groups. -/
@[expose]
noncomputable def smaleTrade (K : Type u) [DivisionRing K]
    (C : ChainComplex (ModuleCat.{u} K) ℕ) (k : ℕ) : ChainComplex (ModuleCat.{u} K) ℕ :=
  cerfBirth K (cancelPair K C k) (k + 1)

/-- Definitional unfolding of `smaleTrade` as `cerfBirth` after `cancelPair`. -/
lemma smaleTrade_def (K : Type u) [DivisionRing K]
    (C : ChainComplex (ModuleCat.{u} K) ℕ) (k : ℕ) :
    smaleTrade K C k = cerfBirth K (cancelPair K C k) (k + 1) := rfl

/-- `smaleTrade` preserves degreewise finite-dimensionality over a division ring $K$. -/
instance instModuleFiniteSmaleTrade (K : Type u) [DivisionRing K]
    (C : ChainComplex (ModuleCat.{u} K) ℕ) (k i : ℕ) [Module.Finite K (C.X i)] :
    Module.Finite K ((smaleTrade K C k).X i) := by
  rw [smaleTrade_def]
  infer_instance

/-- Canonical chain-homotopy equivalence $\mathrm{Trade}_k(C) \simeq C$. -/
@[expose]
noncomputable def smaleTradeHomotopyEquiv (K : Type u) [DivisionRing K]
    (C : ChainComplex (ModuleCat.{u} K) ℕ) (k : ℕ) :
    HomotopyEquiv (smaleTrade K C k) C :=
  (cerfBirthHomotopyEquiv K (cancelPair K C k) (k + 1)).trans (cancelPairHomotopyEquiv K C k)

/-- Definitional unfolding of `smaleTradeHomotopyEquiv`. -/
lemma smaleTradeHomotopyEquiv_def (K : Type u) [DivisionRing K]
    (C : ChainComplex (ModuleCat.{u} K) ℕ) (k : ℕ) :
    smaleTradeHomotopyEquiv K C k =
      (cerfBirthHomotopyEquiv K (cancelPair K C k) (k + 1)).trans
        (cancelPairHomotopyEquiv K C k) := rfl

/-- Canonical homology isomorphism $H_i(\mathrm{Trade}_k(C)) \cong H_i(C)$ in every degree
$i \in \mathbb{N}$. -/
@[expose]
noncomputable def smaleTradeHomologyIso (K : Type u) [DivisionRing K]
    (C : ChainComplex (ModuleCat.{u} K) ℕ) (k i : ℕ) :
    (smaleTrade K C k).homology i ≅ C.homology i :=
  cerfBirthHomologyIso K (cancelPair K C k) (k + 1) i ≪≫ cancelPairHomologyIso K C k i

/-- Definitional unfolding of `smaleTradeHomologyIso`. -/
lemma smaleTradeHomologyIso_def (K : Type u) [DivisionRing K]
    (C : ChainComplex (ModuleCat.{u} K) ℕ) (k i : ℕ) :
    smaleTradeHomologyIso K C k i =
      cerfBirthHomologyIso K (cancelPair K C k) (k + 1) i ≪≫ cancelPairHomologyIso K C k i := rfl

section DivisionRing
variable {K : Type u} [DivisionRing K]

/-- When $\partial_{k+1} = 0$, `smaleTrade` at index $k$ reduces to `cerfBirth` at index
$k + 1$. -/
@[simp, grind =]
theorem smaleTrade_of_d_eq_zero (C : ChainComplex (ModuleCat.{u} K) ℕ) (k : ℕ)
    (h : (C.d (k + 1) k).hom = 0) :
    smaleTrade K C k = cerfBirth K C (k + 1) := by
  rw [smaleTrade_def, cancelPair_of_d_eq_zero C k h]

/-- Smale's index-trading operation preserves Betti numbers in every degree. -/
@[simp, grind =]
theorem bettiNumber_smaleTrade (C : ChainComplex (ModuleCat.{u} K) ℕ) (k i : ℕ) :
    bettiNumber K (smaleTrade K C k) i = bettiNumber K C i := by
  rw [smaleTrade_def, bettiNumber_cerfBirth, bettiNumber_cancelPair]

/-- When $1 \le q_k(C)$ and $C_k$ is finite-dimensional, `smaleTrade` decrements $c_k(C)$ by $1$:
$c_k(\mathrm{Trade}_k(C)) + 1 = c_k(C)$. -/
theorem chainRank_smaleTrade_self {C : ChainComplex (ModuleCat.{u} K) ℕ} {k : ℕ}
    [Module.Finite K (C.X k)] (hq : 1 ≤ boundaryRank K C k) :
    chainRank K (smaleTrade K C k) k + 1 = chainRank K C k := by
  rw [smaleTrade_def, chainRank_cerfBirth_of_ne (cancelPair K C k) (k + 1) (by omega) (by omega)]
  exact chainRank_cancelPair_self hq

/-- When $1 \le q_k(C)$ and $C_{k+1}$ is finite-dimensional, `smaleTrade` leaves the intermediate
chain rank $c_{k+1}(C)$ unchanged. -/
theorem chainRank_smaleTrade_self_add_one {C : ChainComplex (ModuleCat.{u} K) ℕ} {k : ℕ}
    [Module.Finite K (C.X (k + 1))] (hq : 1 ≤ boundaryRank K C k) :
    chainRank K (smaleTrade K C k) (k + 1) = chainRank K C (k + 1) := by
  rw [smaleTrade_def, chainRank_cerfBirth_self]
  exact chainRank_cancelPair_succ hq

/-- `smaleTrade` at index $k$ increments the degree-$(k + 2)$ chain rank $c_{k+2}(C)$ by $1$. -/
@[simp, grind =]
theorem chainRank_smaleTrade_add_two (C : ChainComplex (ModuleCat.{u} K) ℕ) (k : ℕ)
    [Module.Finite K (C.X (k + 2))] :
    chainRank K (smaleTrade K C k) (k + 2) = chainRank K C (k + 2) + 1 := by
  rw [smaleTrade_def, show k + 2 = (k + 1) + 1 from rfl, chainRank_cerfBirth_succ,
    chainRank_cancelPair_of_ne C k (by omega) (by omega)]

/-- Outside indices $k$ and $k + 2$, when $1 \le q_k(C)$ and $C_i$ is finite-dimensional,
`smaleTrade` preserves $c_i(C)$. -/
theorem chainRank_smaleTrade_of_ne {C : ChainComplex (ModuleCat.{u} K) ℕ} {k i : ℕ}
    [Module.Finite K (C.X i)] (hq : 1 ≤ boundaryRank K C k) (hik : i ≠ k) (hik2 : i ≠ k + 2) :
    chainRank K (smaleTrade K C k) i = chainRank K C i := by
  by_cases hik1 : i = k + 1
  · subst hik1
    exact chainRank_smaleTrade_self_add_one hq
  · rw [smaleTrade_def, chainRank_cerfBirth_of_ne (cancelPair K C k) (k + 1) hik1 hik2,
      chainRank_cancelPair_of_ne C k hik hik1]

/-- When $1 \le q_k(C)$ and $C$ is degreewise finite-dimensional, `smaleTrade` decrements $q_k(C)$
by $1$: $q_k(\mathrm{Trade}_k(C)) + 1 = q_k(C)$. -/
theorem boundaryRank_smaleTrade_self {C : ChainComplex (ModuleCat.{u} K) ℕ}
    [∀ j, Module.Finite K (C.X j)] {k : ℕ} (hq : 1 ≤ boundaryRank K C k) :
    boundaryRank K (smaleTrade K C k) k + 1 = boundaryRank K C k := by
  rw [smaleTrade_def, boundaryRank_cerfBirth_of_ne (cancelPair K C k) (k + 1) (by omega)]
  exact boundaryRank_cancelPair_self hq

/-- `smaleTrade` at index $k$ increments the degree-$(k + 1)$ boundary rank $q_{k+1}(C)$ by $1$. -/
@[simp, grind =]
theorem boundaryRank_smaleTrade_succ (C : ChainComplex (ModuleCat.{u} K) ℕ)
    [∀ j, Module.Finite K (C.X j)] (k : ℕ) :
    boundaryRank K (smaleTrade K C k) (k + 1) = boundaryRank K C (k + 1) + 1 := by
  rw [smaleTrade_def, boundaryRank_cerfBirth_self,
    boundaryRank_cancelPair_of_ne C k (Nat.succ_ne_self k)]

/-- After `smaleTrade` at index $k$, the degree-$(k + 1)$ boundary rank is at least $1$,
enabling subsequent cancellation or trading at index $k + 1$. -/
theorem one_le_boundaryRank_smaleTrade_succ (C : ChainComplex (ModuleCat.{u} K) ℕ)
    [∀ j, Module.Finite K (C.X j)] (k : ℕ) :
    1 ≤ boundaryRank K (smaleTrade K C k) (k + 1) := by
  rw [boundaryRank_smaleTrade_succ]
  exact Nat.le_add_left 1 _

/-- Outside indices $k$ and $k + 1$, `smaleTrade` leaves every boundary rank $q_i(C)$ unchanged. -/
@[simp, grind =]
theorem boundaryRank_smaleTrade_of_ne (C : ChainComplex (ModuleCat.{u} K) ℕ)
    [∀ j, Module.Finite K (C.X j)] (k : ℕ) {i : ℕ} (hik : i ≠ k) (hik1 : i ≠ k + 1) :
    boundaryRank K (smaleTrade K C k) i = boundaryRank K C i := by
  rw [smaleTrade_def, boundaryRank_cerfBirth_of_ne (cancelPair K C k) (k + 1) hik1,
    boundaryRank_cancelPair_of_ne C k hik]

/-- If $k + 2 \le N$ and $q_N(C) = 0$, then `smaleTrade` at index $k$ preserves vanishing of the top
boundary rank $q_N$. -/
theorem boundaryRank_smaleTrade_top {C : ChainComplex (ModuleCat.{u} K) ℕ}
    [∀ j, Module.Finite K (C.X j)] {N k : ℕ} (hk : k + 2 ≤ N) (hqN : boundaryRank K C N = 0) :
    boundaryRank K (smaleTrade K C k) N = 0 := by
  rw [boundaryRank_smaleTrade_of_ne C k (by omega) (by omega), hqN]

/-- When $C$ is in two-index $(k, k + 1)$ normal form of cutoff dimension $N$ with $k + 2 \le N$ and
unit active chain rank $c_k(C) = 1$, a single application of `smaleTrade` shifts $C$ into two-index
$(k + 1, k + 2)$ normal form of cutoff dimension $N$. -/
theorem IsTwoIndexComplex.smaleTrade_of_chainRank_eq_one {C : ChainComplex (ModuleCat.{u} K) ℕ}
    [∀ j, Module.Finite K (C.X j)] {N k : ℕ} (hC : IsTwoIndexComplex K C N k) (hk : k + 2 ≤ N)
    (hc : chainRank K C k = 1) :
    IsTwoIndexComplex K (smaleTrade K C k) N (k + 1) where
  succ_le := hk
  boundaryRank_top := boundaryRank_smaleTrade_top hk hC.boundaryRank_top
  bettiNumber_eq_zero i hi := by rw [bettiNumber_smaleTrade, hC.bettiNumber_eq_zero i hi]
  chainRank_eq_zero_of_ne i hi hik1 hik2 := by
    have hq : 1 ≤ boundaryRank K C k := by
      rw [← hC.chainRank_self_eq_boundaryRank, hc]
    by_cases hik : i = k
    · subst hik
      have hck := chainRank_smaleTrade_self hq
      omega
    · rw [chainRank_smaleTrade_of_ne hq hik hik2]
      exact hC.chainRank_eq_zero_of_ne i hi hik hik1

end DivisionRing

/-- Concrete witness over $\mathbb{Q}$: Cerf birth at index $2$ on `twoIndexComplex ℚ 2 3`
increments $c_2$ from $3$ to $4$. -/
theorem chainRank_cerfBirth_two_three_rat :
    chainRank ℚ (cerfBirth ℚ (twoIndexComplex ℚ 2 3) 2) 2 = 4 := by
  simp

/-- Concrete witness over $\mathbb{Q}$: Morse pair cancellation at index $2$ on
`twoIndexComplex ℚ 2 3` decrements $c_2$ from $3$ to $2$. -/
theorem chainRank_cancelPair_two_three_rat :
    chainRank ℚ (cancelPair ℚ (twoIndexComplex ℚ 2 3) 2) 2 = 2 := by
  have hq : 1 ≤ boundaryRank ℚ (twoIndexComplex ℚ 2 3) 2 := by simp
  have hc := chainRank_cancelPair_self hq
  rw [chainRank_twoIndexComplex_self] at hc
  omega

/-- Concrete witness over $\mathbb{Q}$: Smale handle trading at index $2$ on `twoIndexComplex ℚ 2 3`
decrements $c_2$ from $3$ to $2$. -/
theorem chainRank_smaleTrade_two_three_rat :
    chainRank ℚ (smaleTrade ℚ (twoIndexComplex ℚ 2 3) 2) 2 = 2 := by
  have hq : 1 ≤ boundaryRank ℚ (twoIndexComplex ℚ 2 3) 2 := by simp
  have hc := chainRank_smaleTrade_self hq
  rw [chainRank_twoIndexComplex_self] at hc
  omega

/-- Concrete witness over $\mathbb{Q}$: Smale handle trading at index $2$ shifts the unit-rank
two-index $(2, 3)$ complex `twoIndexComplex ℚ 2 1` into two-index $(3, 4)$ normal form at cutoff
dimension $6$. -/
theorem isTwoIndexComplex_smaleTrade_two_one_rat :
    IsTwoIndexComplex ℚ (smaleTrade ℚ (twoIndexComplex ℚ 2 1) 2) 6 3 :=
  IsTwoIndexComplex.smaleTrade_of_chainRank_eq_one
    (isTwoIndexComplex_twoIndexComplex ℚ (by decide) 1) (by decide)
    (chainRank_twoIndexComplex_self ℚ 2 1)

end PaperLib.ChainComplex
end SmaleIndexTrading
