/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Regular.SMul
public import Mathlib.Data.ZMod.Basic
public import PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.BarBisimplicialModel
public import PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.PowerWeightAlgebra

import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.RingTheory.Flat.Localization
import Mathlib.Tactic.NormNum
import PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.BarSimplicialFunctor
import PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.BicomplexPageDiff
import PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.BicomplexPowerWeight
import PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.BicomplexSpectralNaturality
import PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.ClassifyingPowerWeight
import PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.CyclicPowerWeight
import PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.PureWeightResolution
import PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.SimplicialCrossEffect
import TauCeti.Algebra.Homology.SpectralSequence.Degeneration
import TauCeti.RepresentationTheory.Homological.GroupHomology.InfiniteCyclic

/-!
# Power-Map Eigenweight Theorem on Eilenberg–Mac Lane Spaces `K(A, m)`

For any abelian group `A` (written multiplicatively as a `CommGroup G` or additively as an
`AddCommGroup A`), integer `k : ℤ`, and `m ≥ 1`, let `emBarSSet G m` be the iterated simplicial
bar Kan complex model of `K(G, m)` (`BarBisimplicialModel`), and let
`ψ_k := emBarPowerHomologyMap R G m k q` be the induced endomorphism on homology
`H_q(K(G, m); R)` arising from `g ↦ g ^ k` (`a ↦ k • a`).

This module establishes the **Power-Map Eigenweight Theorem** completely without the Steenrod
algebra or Cartan's integral homology computation:

1. **Base case `m = 1` (`K(G, 1) = BG`)**:
   * On `H₁(K(G, 1); R)`: `(ψ_k)_* = k • 𝟙`.
   * On `H_{2j-1}(K(G, 1); R)` for finite cyclic `G` (`j ≥ 1`): `(ψ_k)_* = k^j • 𝟙`.
   * On `H_q(K(ℤ^d, 1); R)`: `(ψ_k)_* = k^q • 𝟙`.
   * For every abelian group `G`, every `q ≥ 2`, and every ring `R` in which nonzero naturals
     are non-zerodivisors (in particular `ℤ` and `ℤ_{(r)}`),
     `∏_{w=2}^q ((ψ_k)_* - k^w) = 0` on `H_q(K(G, 1); R)`.
2. **Higher Eilenberg–Mac Lane spaces `m ≥ 1` (`q > m`, prime `r > q`, and integral `ℤ`)**:
   * Combining the simplicial cross-effect degree bound (`SimplicialCrossEffect`), universal
     Lagrange weight projectors (`PowerWeightAlgebra`), and the row-filtration spectral sequence
     of the bar bisimplicial complex `doubleComplex (barBisimplicialChains ℤ_{(r)} (emBar G m))`
     (`BicomplexSpectralNaturality`, `BicomplexPowerWeight`), we prove that for EVERY abelian
     group `G`, EVERY `k : ℤ`, EVERY `m ≥ 1`, EVERY `q > m`, and EVERY prime `r > q`:
     `∏_{w=2}^q ((ψ_k)_* - k^w) = 0` on `H_q(K(G, m); ℤ_{(r)})`
     (in particular, **zero weight-`1` eigencomponent above degree `m` when `r > q`**).
   * Applying the bicomplex operator `∏_{w=2}^q (ψ_k - k^w)` directly to the integral bar
     bisimplicial complex `doubleComplex (barBisimplicialChains ℤ (emBar G m))` yields the
     unconditional **integral** power-weight theorem over `ℤ` (no prime localization and no
     finite-generation assumption): `(∏_{w=2}^q ((ψ_k)_* - k^w))^(q + 1) = 0` on
     `H_q(K(G, m); ℤ)` for every abelian group `G`, `k : ℤ`, `m ≥ 1`, and `q > m`.
3. **Concrete ground checks & sharpness**:
   * `K(ℤ, 1)`: `H₁(K(ℤ, 1); ℤ)` nontrivial with weight `1`, `H_{q+2}(K(ℤ, 1); ℤ) = 0`.
   * `K(ℤ/5, 1)` at `q = 3`: `H₃(K(ℤ/5, 1); ℤ)` nontrivial with pure weight `2`.
   * `K(ℤ, 2) = ℂP^∞` at `q = 4, r = 5`: `H₄(K(ℤ, 2); ℤ_{(5)})` nontrivial with pure weight `2`,
     detected via an explicit alternating determinant `2`-cocycle on `E³_{-6, 2}`.
   * Sharpness at `q = m` (`K(ℤ, 1)` in degree `1` and `K(ℤ, 2)` in degree `2`) and sharpness of
     the torsion-free / `r > q` hypothesis (`K(ℤ/5, 1)` over `ZMod 5` in degree `2`).

## Main results

* `emBarPowerHomologyMap_one_degOne`
* `emBarPowerHomologyMap_finiteCyclic_odd`
* `emBarPowerHomologyMap_freeAbelian`
* `aeval_weightAnnPoly_emBar_one_eq_zero`
* `aeval_weightAnnPoly_emBar_eq_zero`
* `aeval_weightAnnPoly_emBar_addCommGroup_eq_zero`
* `aeval_weightAnnPoly_emBar_int_pow_eq_zero`
* `aeval_weightAnnPoly_emBar_addCommGroup_int_pow_eq_zero`

## References

* S. Eilenberg and S. Mac Lane, *On the groups `H(Π, n)`, I*, Ann. of Math. **58** (1953), 55–106.
* J.-P. Serre, *Groupes d'homotopie et classes de groupes abéliens*, Ann. of Math. **58** (1953),
  258–294.
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994, §5.6.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite AlgebraicTopology HomologicalComplex
open ComplexShape (down)
open scoped TensorProduct Simplicial

universe u

open PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.BarBisimplicialModel
open PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.BarSimplicialFunctor
open PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.ClassifyingPowerWeight
open PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.CyclicPowerWeight
open PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.PowerWeightAlgebra
open PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.PureWeightResolution
open PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.SimplicialCrossEffect

namespace PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz

/-! ### 1. Transport helpers and base case `m = 1` (`K(G, 1) = BG`) -/

private theorem emBarPowerHomologyMap_one_eq_smul_of_groupHomology {R G : Type u} [CommRing R]
    [CommGroup G] (k : ℤ) (q : ℕ) (c : R)
    (hG : groupHomologyZpowMap R G k q = c • 𝟙 _) :
    emBarPowerHomologyMap R G 1 k q = c • 𝟙 _ := by
  have hnat := emBarOneHomologyIsoGroupHomology_naturality R G k q
  rw [hG, Linear.comp_smul, Category.comp_id,
    ← Category.id_comp (emBarOneHomologyIsoGroupHomology R G q).hom, ← Linear.smul_comp] at hnat
  exact (cancel_mono (emBarOneHomologyIsoGroupHomology R G q).hom).1 hnat

/-- On `H₁(K(G, 1); R)` for every commutative group `G` and commutative ring `R`,
`(ψ_k)_* = k • 𝟙`. -/
theorem emBarPowerHomologyMap_one_degOne (R : Type u) [CommRing R] (G : Type u) [CommGroup G]
    (k : ℤ) :
    emBarPowerHomologyMap R G 1 k 1 = (k : R) • 𝟙 _ := by
  refine emBarPowerHomologyMap_one_eq_smul_of_groupHomology k 1 (k : R) ?_
  simpa [Int.cast_smul_eq_zsmul] using groupHomologyZpowMap_one R G k

/-- On `H_{2j-1}(K(G, 1); R)` (`j ≥ 1`) for a finite cyclic group `G` generated by `g` (in
particular `G = Multiplicative (ZMod (r ^ a))`), `(ψ_k)_* = k^j • 𝟙`. -/
theorem emBarPowerHomologyMap_finiteCyclic_odd (R : Type u) [CommRing R] {G : Type u}
    [CommGroup G] [Finite G] (g : G) (hg : ∀ x : G, x ∈ Subgroup.zpowers g) (k : ℤ)
    (j : ℕ) (hj : 1 ≤ j) :
    emBarPowerHomologyMap R G 1 k (2 * j - 1) = (k : R) ^ j • 𝟙 _ :=
  emBarPowerHomologyMap_one_eq_smul_of_groupHomology k (2 * j - 1) ((k : R) ^ j)
    (groupHomologyZpowMap_finiteCyclic_odd R g hg k j hj)

/-- On `H_q(K(ℤ^d, 1); R)` for every `d, q : ℕ` and commutative ring `R`, `(ψ_k)_* = k^q • 𝟙`. -/
theorem emBarPowerHomologyMap_freeAbelian (R : Type) [CommRing R] (d : ℕ) (k : ℤ) (q : ℕ) :
    emBarPowerHomologyMap R (Fin d → Multiplicative ℤ) 1 k q = (k : R) ^ q • 𝟙 _ :=
  emBarPowerHomologyMap_one_eq_smul_of_groupHomology k q ((k : R) ^ q)
    (groupHomologyZpowMap_freeAbelian R d k q)

/-- **Base case `m = 1` of the Power-Map Eigenweight Theorem**: for every commutative group `G`,
integer `k : ℤ`, `q ≥ 2`, and commutative ring `R` in which nonzero naturals are non-zerodivisors
(in particular `ℤ` and `IntLocalizedAt r hr`), `∏_{w=2}^q ((ψ_k)_* - k^w) = 0` on
`H_q(K(G, 1); R)`. -/
theorem aeval_weightAnnPoly_emBar_one_eq_zero (R : Type u) [CommRing R]
    (hreg : ∀ n : ℕ, n ≠ 0 → IsSMulRegular R (n : R))
    (G : Type u) [CommGroup G] (k : ℤ) {q : ℕ} (hq : 2 ≤ q) :
    Polynomial.aeval (emBarPowerHomologyMap R G 1 k q).hom (weightAnnPoly R k q) = 0 := by
  let iso := emBarOneHomologyIsoGroupHomology R G q
  have hnat := emBarOneHomologyIsoGroupHomology_naturality R G k q
  have hcomm : iso.hom.hom.comp (emBarPowerHomologyMap R G 1 k q).hom =
      (groupHomologyZpowMap R G k q).hom.comp iso.hom.hom :=
    (ModuleCat.hom_comp _ _).symm.trans
      ((congrArg ModuleCat.Hom.hom hnat).trans (ModuleCat.hom_comp _ _))
  have hc := comp_aeval_of_comm (R := R) iso.hom.hom hcomm (weightAnnPoly R k q)
  rw [aeval_weightAnnPoly_groupHomology_eq_zero R hreg G k hq, LinearMap.zero_comp] at hc
  refine LinearMap.ext fun x ↦ ?_
  apply (ModuleCat.mono_iff_injective iso.hom).1 inferInstance
  exact (LinearMap.congr_fun hc x).trans (map_zero _).symm

/-- Specialization of `aeval_weightAnnPoly_emBar_one_eq_zero` to integral domains of
characteristic zero (in particular `ℤ`, `ℚ`, and `IntLocalizedAt r hr`). -/
theorem aeval_weightAnnPoly_emBar_one_eq_zero_of_charZero (R : Type u) [CommRing R]
    [IsDomain R] [CharZero R] (G : Type u) [CommGroup G] (k : ℤ) {q : ℕ} (hq : 2 ≤ q) :
    Polynomial.aeval (emBarPowerHomologyMap R G 1 k q).hom (weightAnnPoly R k q) = 0 :=
  aeval_weightAnnPoly_emBar_one_eq_zero R
    (fun _ hn ↦ IsSMulRegular.of_ne_zero (Nat.cast_ne_zero.2 hn)) G k hq

/-! ### 2. Multiplicativity of `emBarPowerHomologyMap` and spectral-sequence annihilation -/

private theorem emBarPowerHomologyMap_one (R : Type u) [CommRing R] (G : Type u) [CommGroup G]
    (m q : ℕ) :
    emBarPowerHomologyMap R G m 1 q = 𝟙 _ := by
  change homologyMap (SSet.chainComplexMap (simplicialPowerMap (emBar G m) 1)
    (ModuleCat.of R R)) q = 𝟙 _
  rw [simplicialPowerMap_one]
  change (homologyFunctor (ModuleCat.{u} R) (down ℕ) q).map
    (((SSet.chainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).map (𝟙 _)) = 𝟙 _
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]

private theorem emBarPowerHomologyMap_mul (R : Type u) [CommRing R] (G : Type u) [CommGroup G]
    (m : ℕ) (k l : ℤ) (q : ℕ) :
    emBarPowerHomologyMap R G m (k * l) q =
      emBarPowerHomologyMap R G m l q ≫ emBarPowerHomologyMap R G m k q := by
  change homologyMap (SSet.chainComplexMap (simplicialPowerMap (emBar G m) (k * l))
    (ModuleCat.of R R)) q = _
  rw [simplicialPowerMap_mul]
  change (homologyFunctor (ModuleCat.{u} R) (down ℕ) q).map
    (((SSet.chainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).map (_ ≫ _)) = _
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
  rfl

private theorem aeval_weightAnnPoly_barSSet_eq_zero {r : ℕ} (hr : r.Prime)
    (M : ModuleCat.{0} ℤ) (k : ℤ) {p : ℕ} (hp : 2 ≤ p) :
    Polynomial.aeval
        (homologyMap (SSet.chainComplexMap (simplicialPowerMap (barObj.obj M) k)
          (ModuleCat.of (IntLocalizedAt r hr) (IntLocalizedAt r hr))) p).hom
        (weightAnnPoly (IntLocalizedAt r hr) k p) = 0 := by
  let R := IntLocalizedAt r hr
  let iso := homologyMapIso (barChainsIsoInhomogeneousChains R M) p
  have hnat := barChainsIsoInhomogeneousChains_homology_zpow R M k p
  have hcomm : iso.hom.hom.comp
      (homologyMap (SSet.chainComplexMap (simplicialPowerMap (barObj.obj M) k)
        (ModuleCat.of R R)) p).hom =
      (groupHomologyZpowMap R (Multiplicative M) k p).hom.comp iso.hom.hom :=
    (ModuleCat.hom_comp _ _).symm.trans
      ((congrArg ModuleCat.Hom.hom hnat).trans (ModuleCat.hom_comp _ _))
  have hc := comp_aeval_of_comm (R := R) iso.hom.hom hcomm (weightAnnPoly R k p)
  rw [aeval_weightAnnPoly_groupHomology_eq_zero R
      (fun n hn ↦ isSMulRegular_natCast_intLocalizedAt hr hn) (Multiplicative M) k hp,
    LinearMap.zero_comp] at hc
  refine LinearMap.ext fun x ↦ ?_
  apply (ModuleCat.mono_iff_injective iso.hom).1 inferInstance
  exact (LinearMap.congr_fun hc x).trans (map_zero _).symm

private theorem flat_int_of_isLocalization {S : Type*} [CommRing S] [Algebra ℤ S]
    (p : Submonoid ℤ) [IsLocalization p S] : Module.Flat ℤ S := by
  have hf := IsLocalization.flat (R := ℤ) S p
  convert hf
  exact Subsingleton.elim _ _

private theorem flat_intLocalizedAt {r : ℕ} (hr : r.Prime) :
    @Module.Flat ℤ (IntLocalizedAt r hr) _
      (CommRing.toCommSemiring.toAddCommMonoid) (AddCommGroup.toIntModule _) := by
  let _ : (Ideal.span {(r : ℤ)}).IsPrime := isPrime_intPrimeIdeal hr
  exact flat_int_of_isLocalization (S := IntLocalizedAt r hr) (Ideal.span {(r : ℤ)}).primeCompl

/-- **Power-Map Eigenweight Theorem on Eilenberg–Mac Lane Spaces `K(G, m)`**:
for every commutative group `G`, every integer `k : ℤ`, every `m ≥ 1`, every degree `q > m`, and
every prime `r > q`, the polynomial operator `∏_{w=2}^q ((ψ_k)_* - k^w)` annihilates
`H_q(emBarSSet G m; ℤ_{(r)})` (so the weight-`1` eigencomponent vanishes completely above degree
`m` whenever `r > q`). -/
theorem aeval_weightAnnPoly_emBar_eq_zero (G : Type) [CommGroup G] (k : ℤ)
    {m q r : ℕ} (hm : 1 ≤ m) (hmg : m < q) (hr : r.Prime) (hqr : q < r) :
    Polynomial.aeval (emBarPowerHomologyMap (IntLocalizedAt r hr) G m k q).hom
      (weightAnnPoly (IntLocalizedAt r hr) k q) = 0 := by
  let R := IntLocalizedAt r hr
  have : Module.Flat ℤ R := flat_intLocalizedAt hr
  rcases m with _ | m'
  · omega
  · rcases m' with _ | m''
    · exact aeval_weightAnnPoly_emBar_one_eq_zero R
        (fun n hn ↦ isSMulRegular_natCast_intLocalizedAt hr hn) G k (by omega)
    · let m₁ : ℕ := m'' + 1
      have : NeZero m₁ := ⟨Nat.succ_ne_zero m''⟩
      let S := emBar G m₁
      let K := (SimplicialObject.doubleComplex (ModuleCat.{0} R)).obj (barBisimplicialChains R S)
      have hq_unit : IsUnit (q.factorial : R) := isUnit_factorial_intLocalizedAt hr hqr
      let P₁ : K ⟶ K :=
        ∑ i ∈ Finset.range (q + 1),
          weightCoeff R q hq_unit 1 i •
            (SimplicialObject.doubleComplex (ModuleCat.{0} R)).map
              (barBisimplicialChainsPowerMap R S (i : ℤ))
      have hvan : ∀ s : ℕ, s ≤ q →
          homologyMap (((eval (ModuleCat.{0} R) (down ℕ) s).mapHomologicalComplex
            (down ℕ)).map P₁) (q - s) = 0 ∨
          IsZero (((bicomplexRowSS K).page 3).X (-(q : ℤ) - s, s)) := by
        intro s hs
        by_cases hp0 : q - s = 0
        · right
          obtain rfl : q = s := by omega
          have heq : (-(q : ℤ) - q, (q : ℤ)) =
              (-(2 * ((q - 1) + 1 : ℕ) : ℤ), (((q - 1) + 1 : ℕ) : ℤ)) := by
            exact Prod.ext (by omega) (by omega)
          rw [heq]
          exact isZero_barBisimplicial_pageThree_zero R S (q - 1)
        · by_cases hp1 : q - s = 1
          · right
            have hs_ge : 1 ≤ s := by omega
            have hs_ne : s ≠ m₁ := by omega
            have heq : (-(q : ℤ) - s, (s : ℤ)) =
                (-(1 : ℤ) - 2 * ((s - 1) + 1 : ℕ), (((s - 1) + 1 : ℕ) : ℤ)) := by
              exact Prod.ext (by omega) (by omega)
            rw [heq]
            refine isZero_barBisimplicial_pageThree_one R S (s - 1) ?_
            have hsm : s - 1 + 1 = s := by omega
            rw [hsm]
            exact isZero_homology_emBar G m₁ hs_ne
          · left
            have hp2 : 2 ≤ q - s := by omega
            let eRow := homologyMapIso (barBisimplicialRowIso R S s) (q - s)
            let M := S _⦋s⦌
            let ψ : ℤ → Module.End R
                (((barSSet M).chainComplex (ModuleCat.of R R)).homology (q - s)) :=
              fun a ↦ (homologyMap (SSet.chainComplexMap
                (simplicialPowerMap (barObj.obj M) a) (ModuleCat.of R R)) (q - s)).hom
            have hrow_map :
                homologyMap (((eval (ModuleCat.{0} R) (down ℕ) s).mapHomologicalComplex
                    (down ℕ)).map P₁) (q - s) ≫ eRow.hom =
                  eRow.hom ≫
                    ∑ i ∈ Finset.range (q + 1), weightCoeff R q hq_unit 1 i •
                      homologyMap (SSet.chainComplexMap
                        (simplicialPowerMap (barObj.obj M) (i : ℤ))
                        (ModuleCat.of R R)) (q - s) := by
              have hF : ((eval (ModuleCat.{0} R) (down ℕ) s).mapHomologicalComplex (down ℕ)).map
                    P₁ ≫ (barBisimplicialRowIso R S s).hom =
                  (barBisimplicialRowIso R S s).hom ≫
                    ∑ i ∈ Finset.range (q + 1), weightCoeff R q hq_unit 1 i •
                      SSet.chainComplexMap (simplicialPowerMap (barObj.obj M) (i : ℤ))
                        (ModuleCat.of R R) := by
                dsimp only [P₁]
                rw [Functor.map_sum, Preadditive.sum_comp, Preadditive.comp_sum]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                have hsm : ((eval (ModuleCat.{0} R) (down ℕ) s).mapHomologicalComplex
                      (down ℕ)).map (weightCoeff R q hq_unit 1 i •
                        (SimplicialObject.doubleComplex (ModuleCat.{0} R)).map
                          (barBisimplicialChainsPowerMap R S (i : ℤ))) =
                    weightCoeff R q hq_unit 1 i •
                      ((eval (ModuleCat.{0} R) (down ℕ) s).mapHomologicalComplex (down ℕ)).map
                        ((SimplicialObject.doubleComplex (ModuleCat.{0} R)).map
                          (barBisimplicialChainsPowerMap R S (i : ℤ))) := by
                  ext p
                  rfl
                rw [hsm, Linear.smul_comp, Linear.comp_smul,
                  barBisimplicialRowIso_powerMap R S (i : ℤ) s]
              have hH := congrArg (fun f ↦ homologyMap f (q - s)) hF
              rw [homologyMap_comp, homologyMap_comp] at hH
              refine hH.trans ?_
              congr 1
              change (homologyFunctor (ModuleCat.{0} R) (down ℕ) (q - s)).map _ = _
              rw [Functor.map_sum]
              exact Finset.sum_congr rfl fun i _ ↦ homologyMap_smul _ _ (q - s)
            have hproj0 : weightProj q hq_unit ψ 1 = 0 := by
              refine weightProj_one_eq_zero_of_aeval_weightAnnPoly hr hqr (by omega : q - s ≤ q)
                (by omega : q - s ≤ q) (by omega : 1 ≤ q) ?_ ?_ ?_
              · intro a b
                dsimp only [ψ]
                rw [barPowerHomologyMap_mul R M a b (q - s), ModuleCat.hom_comp]
                rfl
              · intro a
                have hd := finiteDiff_homologyMap_simplicialPowerMap_eq_zero (R := R)
                  (barObj.obj M) (m := 1) le_rfl (fun j hj ↦ by
                    obtain rfl : j = 0 := by omega
                    exact instSubsingletonBarObjZero M) (q - s) a
                simpa [ψ, Nat.div_one] using hd
              · intro a
                exact aeval_weightAnnPoly_barSSet_eq_zero hr M a hp2
            have hsum0 : (∑ i ∈ Finset.range (q + 1), weightCoeff R q hq_unit 1 i •
                homologyMap (SSet.chainComplexMap
                  (simplicialPowerMap (barObj.obj M) (i : ℤ)) (ModuleCat.of R R)) (q - s)) = 0 := by
              have hproj0' : (∑ i ∈ Finset.range (q + 1),
                  weightCoeff R q hq_unit 1 i • ψ (i : ℤ)) = 0 := hproj0
              apply ModuleCat.hom_ext
              simpa [ModuleCat.hom_sum, ModuleCat.hom_smul, ψ] using hproj0'
            rw [hsum0, comp_zero] at hrow_map
            exact (cancel_mono eRow.hom).1 (hrow_map.trans zero_comp.symm)
      have hpow_tot :
          (homologyMap (HomologicalComplex₂.total.map P₁ (down ℕ)) q).hom ^ (q + 1) = 0 :=
        pow_homologyMap_total_eq_zero_of_row_or_pageThree K P₁ q hvan
      let eTot := emBarSuccHomologyIsoTotal R G m₁ q
      let φ : ℤ → Module.End R
          (((emBarSSet G (m₁ + 1)).chainComplex (ModuleCat.of R R)).homology q) :=
        fun a ↦ (emBarPowerHomologyMap R G (m₁ + 1) a q).hom
      have hP1_conj :
          (∑ i ∈ Finset.range (q + 1), weightCoeff R q hq_unit 1 i •
              emBarPowerHomologyMap R G (m₁ + 1) (i : ℤ) q) ≫ eTot.hom =
            eTot.hom ≫ homologyMap (HomologicalComplex₂.total.map P₁ (down ℕ)) q := by
        have htot_sum : HomologicalComplex₂.total.map P₁ (down ℕ) =
            ∑ i ∈ Finset.range (q + 1), weightCoeff R q hq_unit 1 i •
              HomologicalComplex₂.total.map
                ((SimplicialObject.doubleComplex (ModuleCat.{0} R)).map
                  (barBisimplicialChainsPowerMap R S (i : ℤ))) (down ℕ) :=
          total_map_sum_smul (Finset.range (q + 1)) _ _
        have hH_sum : homologyMap (HomologicalComplex₂.total.map P₁ (down ℕ)) q =
            ∑ i ∈ Finset.range (q + 1), weightCoeff R q hq_unit 1 i •
              homologyMap (HomologicalComplex₂.total.map
                ((SimplicialObject.doubleComplex (ModuleCat.{0} R)).map
                  (barBisimplicialChainsPowerMap R S (i : ℤ))) (down ℕ)) q := by
          rw [htot_sum]
          change (homologyFunctor (ModuleCat.{0} R) (down ℕ) q).map _ = _
          rw [Functor.map_sum]
          exact Finset.sum_congr rfl fun i _ ↦ homologyMap_smul _ _ q
        rw [hH_sum, Preadditive.sum_comp, Preadditive.comp_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Linear.smul_comp, Linear.comp_smul,
          emBarSuccHomologyIsoTotal_naturality R G m₁ (i : ℤ) q]
      have hP1_lin :
          (homologyMap (HomologicalComplex₂.total.map P₁ (down ℕ)) q).hom.comp eTot.hom.hom =
            eTot.hom.hom.comp (weightProj q hq_unit φ 1) := by
        have h := (ModuleCat.hom_comp _ _).symm.trans
          ((congrArg ModuleCat.Hom.hom hP1_conj.symm).trans (ModuleCat.hom_comp _ _))
        have h' : (homologyMap (HomologicalComplex₂.total.map P₁ (down ℕ)) q).hom.comp
            eTot.hom.hom = eTot.hom.hom.comp
              (∑ i ∈ Finset.range (q + 1), weightCoeff R q hq_unit 1 i • φ (i : ℤ)) := by
          simpa [ModuleCat.hom_sum, ModuleCat.hom_smul, φ] using h
        exact h'
      have hP1_pow_comm : ∀ n : ℕ,
          ((homologyMap (HomologicalComplex₂.total.map P₁ (down ℕ)) q).hom ^ n).comp eTot.hom.hom =
            eTot.hom.hom.comp (weightProj q hq_unit φ 1 ^ n) := by
        intro n
        induction n with
        | zero =>
          rw [pow_zero, pow_zero, Module.End.one_eq_id, Module.End.one_eq_id,
            LinearMap.id_comp, LinearMap.comp_id]
        | succ n ihn =>
          calc ((homologyMap (HomologicalComplex₂.total.map P₁ (down ℕ)) q).hom ^ (n + 1)).comp
                  eTot.hom.hom
              = ((homologyMap (HomologicalComplex₂.total.map P₁ (down ℕ)) q).hom ^ n).comp
                  ((homologyMap (HomologicalComplex₂.total.map P₁ (down ℕ)) q).hom.comp
                    eTot.hom.hom) := by rw [pow_succ, Module.End.mul_eq_comp, LinearMap.comp_assoc]
            _ = (((homologyMap (HomologicalComplex₂.total.map P₁ (down ℕ)) q).hom ^ n).comp
                  eTot.hom.hom).comp (weightProj q hq_unit φ 1) := by
                rw [hP1_lin, LinearMap.comp_assoc]
            _ = eTot.hom.hom.comp (weightProj q hq_unit φ 1 ^ (n + 1)) := by
                rw [ihn, pow_succ, Module.End.mul_eq_comp, LinearMap.comp_assoc]
      have hpow_phi : weightProj q hq_unit φ 1 ^ (q + 1) = 0 := by
        have h0 := hP1_pow_comm (q + 1)
        rw [hpow_tot, LinearMap.zero_comp] at h0
        refine LinearMap.ext fun x ↦ ?_
        apply (ModuleCat.mono_iff_injective eTot.hom).1 inferInstance
        exact (LinearMap.congr_fun h0 x).symm.trans (map_zero _).symm
      have hres := aeval_weightAnnPoly_eq_zero_of_weightProj_one_pow
        (R := R) (q := q) (d := q) (N := q + 1) hq_unit le_rfl (by omega)
        (by
          dsimp only [φ]
          rw [emBarPowerHomologyMap_one R G (m₁ + 1) q]
          rfl)
        (fun a b ↦ by
          dsimp only [φ]
          rw [emBarPowerHomologyMap_mul R G (m₁ + 1) a b q, ModuleCat.hom_comp]
          rfl)
        (fun a ↦ by
          have hd := finiteDiff_homologyMap_simplicialPowerMap_eq_zero (R := R)
            (emBar G (m₁ + 1)) (m := 1) le_rfl (fun j hj ↦ by
              obtain rfl : j = 0 := by omega
              exact instSubsingletonEmBarZero G (m₁ + 1)) q a
          rw [Nat.div_one] at hd
          exact hd)
        (by
          change (homologyMap (SSet.chainComplexMap (simplicialPowerMap (emBar G (m₁ + 1)) 0)
            (ModuleCat.of R R)) q).hom = 0
          rw [homologyMap_simplicialPowerMap_zero (emBar G (m₁ + 1)) (by omega)]
          rfl)
        hpow_phi
      exact hres.2 k

/-- Additive-group wrapper for `aeval_weightAnnPoly_emBar_eq_zero`: for every additive abelian
group `A`, integer `k : ℤ`, `m ≥ 1`, `q > m`, and prime `r > q`, `∏_{w=2}^q ((ψ_k)_* - k^w) = 0`
on `H_q(K(A, m); ℤ_{(r)})`. -/
theorem aeval_weightAnnPoly_emBar_addCommGroup_eq_zero (A : Type) [AddCommGroup A] (k : ℤ)
    {m q r : ℕ} (hm : 1 ≤ m) (hmg : m < q) (hr : r.Prime) (hqr : q < r) :
    Polynomial.aeval (emBarPowerHomologyMap (IntLocalizedAt r hr) (Multiplicative A) m k q).hom
      (weightAnnPoly (IntLocalizedAt r hr) k q) = 0 :=
  aeval_weightAnnPoly_emBar_eq_zero (Multiplicative A) k hm hmg hr hqr

/-! ### 2b. Unconditional integral (`ℤ`) power-weight annihilation on `emBarSSet G m` -/

private def prodLinearEnd {C : Type*} [Category* C] [Preadditive C] {X : C}
    (f : X ⟶ X) : List ℤ → (X ⟶ X) :=
  List.rec (𝟙 X) fun c _ acc ↦ acc ≫ (f - c • 𝟙 X)

private theorem prodLinearEnd_nil {C : Type*} [Category* C] [Preadditive C] {X : C}
    (f : X ⟶ X) : prodLinearEnd f [] = 𝟙 X := rfl

private theorem prodLinearEnd_cons {C : Type*} [Category* C] [Preadditive C] {X : C}
    (f : X ⟶ X) (c : ℤ) (L : List ℤ) :
    prodLinearEnd f (c :: L) = prodLinearEnd f L ≫ (f - c • 𝟙 X) := rfl

private theorem prodLinearEnd_comp_eq {C : Type*} [Category* C] [Preadditive C] {X Y : C}
    (f : X ⟶ X) (g : Y ⟶ Y) (e : X ⟶ Y) (h : f ≫ e = e ≫ g) (L : List ℤ) :
    prodLinearEnd f L ≫ e = e ≫ prodLinearEnd g L := by
  induction L with
  | nil => simp [prodLinearEnd_nil]
  | cons c L ih =>
    simp only [prodLinearEnd_cons, Category.assoc, Preadditive.sub_comp, Preadditive.comp_sub,
      Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.comp_id, h, ih, reassoc_of% ih]

private theorem map_prodLinearEnd {C D : Type*} [Category* C] [Category* D] [Preadditive C]
    [Preadditive D] (F : C ⥤ D) [F.Additive] {X : C} (f : X ⟶ X) (L : List ℤ) :
    F.map (prodLinearEnd f L) = prodLinearEnd (F.map f) L := by
  induction L with
  | nil => simp [prodLinearEnd_nil]
  | cons c L ih =>
    simp only [prodLinearEnd_cons, F.map_comp, F.map_sub, F.map_zsmul, F.map_id, ih]

private theorem total_map_prodLinearEnd {C : Type*} [Category* C] [Abelian C]
    {K : HomologicalComplex₂ C (down ℕ) (down ℕ)} (f : K ⟶ K) (L : List ℤ) :
    HomologicalComplex₂.total.map (prodLinearEnd f L) (down ℕ) =
      prodLinearEnd (HomologicalComplex₂.total.map f (down ℕ)) L := by
  induction L with
  | nil =>
    ext n : 1
    refine HomologicalComplex₂.total.hom_ext _ fun p q h ↦ ?_
    simp [prodLinearEnd_nil]
  | cons c L ih =>
    have hcomp : ∀ u v : K ⟶ K,
        HomologicalComplex₂.total.map (u ≫ v) (down ℕ) =
          HomologicalComplex₂.total.map u (down ℕ) ≫
            HomologicalComplex₂.total.map v (down ℕ) := fun u v ↦ by
      ext n : 1
      refine HomologicalComplex₂.total.hom_ext _ fun p q h ↦ ?_
      simp
    have hsub : HomologicalComplex₂.total.map (f - c • 𝟙 K) (down ℕ) =
        HomologicalComplex₂.total.map f (down ℕ) - c • 𝟙 (K.total (down ℕ)) := by
      ext n : 1
      refine HomologicalComplex₂.total.hom_ext _ fun p q h ↦ ?_
      simp [Preadditive.comp_sub, Preadditive.sub_comp]
    simp only [prodLinearEnd_cons, hcomp, ih, hsub]

private theorem prodLinearEnd_moduleCat_hom {M : ModuleCat.{0} ℤ} (f : M ⟶ M) (L : List ℤ) :
    (prodLinearEnd f L).hom =
      Polynomial.aeval f.hom (L.map fun c ↦ Polynomial.X - Polynomial.C c).prod := by
  induction L with
  | nil =>
    simp only [prodLinearEnd_nil, List.map_nil, List.prod_nil, map_one, ModuleCat.hom_id]
    rfl
  | cons c L ih =>
    simp only [prodLinearEnd_cons, List.map_cons, List.prod_cons, map_mul, map_sub,
      Polynomial.aeval_X, Polynomial.aeval_C, ModuleCat.hom_comp, ModuleCat.hom_sub,
      ModuleCat.hom_zsmul, ModuleCat.hom_id, ih]
    ext x
    simp

private theorem list_prod_weightAnnPoly_int (k : ℤ) (q : ℕ) :
    (((Finset.Icc 2 q).toList.map (k ^ ·)).map
      fun c ↦ Polynomial.X - Polynomial.C c).prod = weightAnnPoly ℤ k q := by
  change _ = ∏ w ∈ Finset.Icc 2 q, (Polynomial.X - Polynomial.C (k ^ w))
  rw [Finset.prod_eq_multiset_prod, ← Finset.coe_toList, Multiset.map_coe, Multiset.prod_coe]
  simp only [List.map_map]
  rfl

private theorem aeval_int_eq_zero_of_algebra {A : Type*} [Ring A]
    {inst1 inst2 : Algebra ℤ A} {f : A} {p : Polynomial ℤ}
    (h : @Polynomial.aeval ℤ A _ _ inst2 f p = 0) :
    @Polynomial.aeval ℤ A _ _ inst1 f p = 0 := by
  have hmap : @algebraMap ℤ A _ _ inst1 = @algebraMap ℤ A _ _ inst2 :=
    RingHom.ext fun n ↦ (map_intCast _ n).trans (map_intCast _ n).symm
  simpa only [Polynomial.aeval_def, hmap] using h

private theorem aeval_int_eq_zero_of_comp_eq_zero {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module ℤ M] [Module ℤ N] {inst1 inst2 : Algebra ℤ (M →ₗ[ℤ] M)} {f : M →ₗ[ℤ] M}
    {g : M →ₗ[ℤ] N} (hg : Function.Injective g) {p : Polynomial ℤ}
    (h : g.comp (@Polynomial.aeval ℤ (M →ₗ[ℤ] M) _ _ inst2 f p) = 0) :
    @Polynomial.aeval ℤ (M →ₗ[ℤ] M) _ _ inst1 f p = 0 := by
  refine aeval_int_eq_zero_of_algebra (inst2 := inst2) ?_
  refine LinearMap.ext fun x ↦ ?_
  exact hg (by simpa only [LinearMap.comp_apply, LinearMap.zero_apply, map_zero] using
    LinearMap.congr_fun h x)

private theorem aeval_weightAnnPoly_barSSet_int_eq_zero (M : ModuleCat.{0} ℤ) (k : ℤ)
    {p : ℕ} (hp : 2 ≤ p) :
    Polynomial.aeval
        (homologyMap (SSet.chainComplexMap (simplicialPowerMap (barObj.obj M) k)
          (ModuleCat.of ℤ ℤ)) p).hom
        (weightAnnPoly ℤ k p) = 0 := by
  let iso := homologyMapIso (barChainsIsoInhomogeneousChains ℤ M) p
  have hnat := barChainsIsoInhomogeneousChains_homology_zpow ℤ M k p
  have hcomm : iso.hom.hom.comp
      (homologyMap (SSet.chainComplexMap (simplicialPowerMap (barObj.obj M) k)
        (ModuleCat.of ℤ ℤ)) p).hom =
      (groupHomologyZpowMap ℤ (Multiplicative M) k p).hom.comp iso.hom.hom :=
    (ModuleCat.hom_comp _ _).symm.trans
      ((congrArg ModuleCat.Hom.hom hnat).trans (ModuleCat.hom_comp _ _))
  have hc := comp_aeval_of_comm (R := ℤ) iso.hom.hom hcomm (weightAnnPoly ℤ k p)
  rw [aeval_weightAnnPoly_groupHomology_eq_zero ℤ
      (fun n hn ↦ IsSMulRegular.of_ne_zero (Nat.cast_ne_zero.2 hn)) (Multiplicative M) k hp,
    LinearMap.zero_comp] at hc
  exact aeval_int_eq_zero_of_comp_eq_zero
    ((ModuleCat.mono_iff_injective iso.hom).1 inferInstance) hc

/-- **Unconditional Integral Power-Map Eigenweight Theorem on `emBarSSet G m`**:
for every commutative group `G` (not necessarily finitely generated), every integer `k : ℤ`,
every `m ≥ 1`, and every degree `q > m`, the `(q + 1)`-st power of the eigenweight polynomial
operator `∏_{w=2}^q ((ψ_k)_* - k^w)` annihilates the integral homology
`H_q(emBarSSet G m; ℤ)`. -/
theorem aeval_weightAnnPoly_emBar_int_pow_eq_zero (G : Type) [CommGroup G] (k : ℤ)
    {m q : ℕ} (hm : 1 ≤ m) (hmg : m < q) :
    (Polynomial.aeval (emBarPowerHomologyMap ℤ G m k q).hom
      (weightAnnPoly ℤ k q)) ^ (q + 1) = 0 := by
  rcases m with _ | m'
  · omega
  · rcases m' with _ | m''
    · change (Polynomial.aeval (emBarPowerHomologyMap ℤ G 1 k q).hom
        (weightAnnPoly ℤ k q)) ^ (q + 1) = 0
      have h0 : Polynomial.aeval (emBarPowerHomologyMap ℤ G 1 k q).hom
          (weightAnnPoly ℤ k q) = 0 :=
        aeval_int_eq_zero_of_algebra
          (aeval_weightAnnPoly_emBar_one_eq_zero_of_charZero ℤ G k (q := q) (by omega))
      exact (congrArg (· ^ (q + 1)) h0).trans (zero_pow (Nat.succ_ne_zero q))
    · let m₁ : ℕ := m'' + 1
      have : NeZero m₁ := ⟨Nat.succ_ne_zero m''⟩
      let S := emBar G m₁
      let K := (SimplicialObject.doubleComplex (ModuleCat.{0} ℤ)).obj (barBisimplicialChains ℤ S)
      let Fk : K ⟶ K :=
        (SimplicialObject.doubleComplex (ModuleCat.{0} ℤ)).map
          (barBisimplicialChainsPowerMap ℤ S k)
      let L : List ℤ := (Finset.Icc 2 q).toList.map (k ^ ·)
      let Wk : K ⟶ K := prodLinearEnd Fk L
      have hvan : ∀ s : ℕ, s ≤ q →
          homologyMap (((eval (ModuleCat.{0} ℤ) (down ℕ) s).mapHomologicalComplex
            (down ℕ)).map Wk) (q - s) = 0 ∨
          IsZero (((bicomplexRowSS K).page 3).X (-(q : ℤ) - s, s)) := by
        intro s hs
        by_cases hp0 : q - s = 0
        · right
          obtain rfl : q = s := by omega
          have heq : (-(q : ℤ) - q, (q : ℤ)) =
              (-(2 * ((q - 1) + 1 : ℕ) : ℤ), (((q - 1) + 1 : ℕ) : ℤ)) := by
            exact Prod.ext (by omega) (by omega)
          rw [heq]
          exact isZero_barBisimplicial_pageThree_zero ℤ S (q - 1)
        · by_cases hp1 : q - s = 1
          · right
            have hs_ne : s ≠ m₁ := by omega
            have heq : (-(q : ℤ) - s, (s : ℤ)) =
                (-(1 : ℤ) - 2 * ((s - 1) + 1 : ℕ), (((s - 1) + 1 : ℕ) : ℤ)) := by
              exact Prod.ext (by omega) (by omega)
            rw [heq]
            refine isZero_barBisimplicial_pageThree_one ℤ S (s - 1) ?_
            have hsm : s - 1 + 1 = s := by omega
            rw [hsm]
            exact isZero_homology_emBar G m₁ hs_ne
          · left
            have hp2 : 2 ≤ q - s := by omega
            let eRow := homologyMapIso (barBisimplicialRowIso ℤ S s) (q - s)
            let ψRow := homologyMap (SSet.chainComplexMap
              (simplicialPowerMap (barObj.obj (S _⦋s⦌)) k) (ModuleCat.of ℤ ℤ)) (q - s)
            have hrow_map :
                homologyMap (((eval (ModuleCat.{0} ℤ) (down ℕ) s).mapHomologicalComplex
                    (down ℕ)).map Wk) (q - s) ≫ eRow.hom =
                  eRow.hom ≫ prodLinearEnd ψRow L := by
              have hF : ((eval (ModuleCat.{0} ℤ) (down ℕ) s).mapHomologicalComplex (down ℕ)).map
                    Wk ≫ (barBisimplicialRowIso ℤ S s).hom =
                  (barBisimplicialRowIso ℤ S s).hom ≫
                    prodLinearEnd (SSet.chainComplexMap
                      (simplicialPowerMap (barObj.obj (S _⦋s⦌)) k) (ModuleCat.of ℤ ℤ)) L := by
                have heval :
                    ((eval (ModuleCat.{0} ℤ) (down ℕ) s).mapHomologicalComplex (down ℕ)).map Wk =
                      prodLinearEnd
                        (((eval (ModuleCat.{0} ℤ) (down ℕ) s).mapHomologicalComplex (down ℕ)).map
                          Fk) L := by
                  have hsub : ∀ u : K ⟶ K, ∀ c : ℤ,
                      ((eval (ModuleCat.{0} ℤ) (down ℕ) s).mapHomologicalComplex (down ℕ)).map
                          (u - c • 𝟙 K) =
                        ((eval (ModuleCat.{0} ℤ) (down ℕ) s).mapHomologicalComplex (down ℕ)).map u -
                          c • 𝟙 _ := fun _ _ ↦ by
                          ext p
                          rfl
                  dsimp only [Wk]
                  induction L with
                  | nil =>
                    exact ((eval (ModuleCat.{0} ℤ) (down ℕ) s).mapHomologicalComplex
                      (down ℕ)).map_id K
                  | cons c L' ih =>
                    simp only [prodLinearEnd_cons, Functor.map_comp, ih, hsub]
                rw [heval]
                exact prodLinearEnd_comp_eq _ _ (barBisimplicialRowIso ℤ S s).hom
                  (barBisimplicialRowIso_powerMap ℤ S k s) L
              have hH := congrArg (fun f ↦ homologyMap f (q - s)) hF
              rw [homologyMap_comp, homologyMap_comp] at hH
              refine hH.trans ?_
              congr 1
              exact map_prodLinearEnd
                (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (down ℕ) (q - s)) _ L
            have hprod0 : prodLinearEnd ψRow L = 0 := by
              apply ModuleCat.hom_ext
              rw [prodLinearEnd_moduleCat_hom, list_prod_weightAnnPoly_int, ModuleCat.hom_zero]
              have hdvd : weightAnnPoly ℤ k (q - s) ∣ weightAnnPoly ℤ k q :=
                Finset.prod_dvd_prod_of_subset _ _ _ (Finset.Icc_subset_Icc le_rfl (by omega))
              obtain ⟨R, hR⟩ := hdvd
              rw [hR, map_mul, aeval_weightAnnPoly_barSSet_int_eq_zero (S _⦋s⦌) k hp2, zero_mul]
            rw [hprod0, comp_zero] at hrow_map
            exact (cancel_mono eRow.hom).1 (hrow_map.trans zero_comp.symm)
      have hpow_tot :
          (homologyMap (HomologicalComplex₂.total.map Wk (down ℕ)) q).hom ^ (q + 1) = 0 :=
        pow_homologyMap_total_eq_zero_of_row_or_pageThree K Wk q hvan
      let eTot := emBarSuccHomologyIsoTotal ℤ G m₁ q
      have hWk_conj :
          prodLinearEnd (emBarPowerHomologyMap ℤ G (m₁ + 1) k q) L ≫ eTot.hom =
            eTot.hom ≫ homologyMap (HomologicalComplex₂.total.map Wk (down ℕ)) q := by
        rw [total_map_prodLinearEnd,
          show homologyMap (prodLinearEnd (HomologicalComplex₂.total.map Fk (down ℕ)) L) q =
              prodLinearEnd (homologyMap (HomologicalComplex₂.total.map Fk (down ℕ)) q) L from
            map_prodLinearEnd
              (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (down ℕ) q) _ L]
        exact prodLinearEnd_comp_eq _ _ eTot.hom
          (emBarSuccHomologyIsoTotal_naturality ℤ G m₁ k q) L
      have hWk_lin :
          (homologyMap (HomologicalComplex₂.total.map Wk (down ℕ)) q).hom.comp eTot.hom.hom =
            eTot.hom.hom.comp
              (Polynomial.aeval (emBarPowerHomologyMap ℤ G (m₁ + 1) k q).hom
                (weightAnnPoly ℤ k q)) := by
        have h := (ModuleCat.hom_comp _ _).symm.trans
          ((congrArg ModuleCat.Hom.hom hWk_conj.symm).trans (ModuleCat.hom_comp _ _))
        rwa [prodLinearEnd_moduleCat_hom, list_prod_weightAnnPoly_int] at h
      have hWk_pow_comm : ∀ n : ℕ,
          ((homologyMap (HomologicalComplex₂.total.map Wk (down ℕ)) q).hom ^ n).comp eTot.hom.hom =
            eTot.hom.hom.comp
              ((Polynomial.aeval (emBarPowerHomologyMap ℤ G (m₁ + 1) k q).hom
                (weightAnnPoly ℤ k q)) ^ n) := by
        intro n
        induction n with
        | zero =>
          rw [pow_zero, pow_zero, Module.End.one_eq_id, Module.End.one_eq_id,
            LinearMap.id_comp, LinearMap.comp_id]
        | succ n ihn =>
          calc ((homologyMap (HomologicalComplex₂.total.map Wk (down ℕ)) q).hom ^ (n + 1)).comp
                  eTot.hom.hom
              = ((homologyMap (HomologicalComplex₂.total.map Wk (down ℕ)) q).hom ^ n).comp
                  ((homologyMap (HomologicalComplex₂.total.map Wk (down ℕ)) q).hom.comp
                    eTot.hom.hom) := by rw [pow_succ, Module.End.mul_eq_comp, LinearMap.comp_assoc]
            _ = (((homologyMap (HomologicalComplex₂.total.map Wk (down ℕ)) q).hom ^ n).comp
                  eTot.hom.hom).comp
                  (Polynomial.aeval (emBarPowerHomologyMap ℤ G (m₁ + 1) k q).hom
                    (weightAnnPoly ℤ k q)) := by
                rw [hWk_lin, LinearMap.comp_assoc]
            _ = eTot.hom.hom.comp _ := by
                rw [ihn, pow_succ, Module.End.mul_eq_comp, LinearMap.comp_assoc]
      have h0 := hWk_pow_comm (q + 1)
      rw [hpow_tot, LinearMap.zero_comp] at h0
      refine LinearMap.ext fun x ↦ ?_
      apply (ModuleCat.mono_iff_injective eTot.hom).1 inferInstance
      exact (LinearMap.congr_fun h0 x).symm.trans (map_zero _).symm

/-- Additive-group wrapper for `aeval_weightAnnPoly_emBar_int_pow_eq_zero`: for every additive
abelian group `A`, integer `k : ℤ`, `m ≥ 1`, and `q > m`, `(∏_{w=2}^q ((ψ_k)_* - k^w))^(q + 1) = 0`
on the integral homology `H_q(K(A, m); ℤ)`. -/
theorem aeval_weightAnnPoly_emBar_addCommGroup_int_pow_eq_zero (A : Type) [AddCommGroup A] (k : ℤ)
    {m q : ℕ} (hm : 1 ≤ m) (hmg : m < q) :
    (Polynomial.aeval (emBarPowerHomologyMap ℤ (Multiplicative A) m k q).hom
      (weightAnnPoly ℤ k q)) ^ (q + 1) = 0 :=
  aeval_weightAnnPoly_emBar_int_pow_eq_zero (Multiplicative A) k hm hmg

/-! ### 3. Concrete ground checks (`K(ℤ, 1)`, `K(ℤ/5, 1)`, `K(ℤ, 2) = ℂP^∞`) and sharpness -/

/-- **Ground check 1 (`K(ℤ, 1) ≃ S¹`)**: `H₁(K(ℤ, 1); ℤ)` is nontrivial with `(ψ_k)_* = k • 𝟙`,
while `H_{q+2}(K(ℤ, 1); ℤ) = 0` for every `q : ℕ`. -/
theorem emBar_int_one_ground :
    Nontrivial (((emBarSSet (Multiplicative ℤ) 1).chainComplex (ModuleCat.of ℤ ℤ)).homology 1) ∧
    (∀ k : ℤ, emBarPowerHomologyMap ℤ (Multiplicative ℤ) 1 k 1 = k • 𝟙 _) ∧
    (∀ q : ℕ, IsZero (((emBarSSet (Multiplicative ℤ) 1).chainComplex
      (ModuleCat.of ℤ ℤ)).homology (q + 2))) := by
  obtain ⟨hnt, -, hvan⟩ := groupHomologyZpowMap_int_ground
  let iso1 := emBarOneHomologyIsoGroupHomology ℤ (Multiplicative ℤ) 1
  refine ⟨?_, fun k ↦ by
      have h := emBarPowerHomologyMap_one_degOne ℤ (Multiplicative ℤ) k
      refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
      have hx := congrArg
        (fun φ : ((emBarSSet (Multiplicative ℤ) 1).chainComplex
          (ModuleCat.of ℤ ℤ)).homology 1 ⟶ _ ↦ φ.hom x) h
      simp only [ModuleCat.hom_smul, ModuleCat.hom_id, LinearMap.smul_apply,
        LinearMap.id_apply] at hx ⊢
      convert hx
      exact Subsingleton.elim _ _,
    fun q ↦ (hvan q).of_iso (emBarOneHomologyIsoGroupHomology ℤ (Multiplicative ℤ) (q + 2))⟩
  obtain ⟨x, y, hxy⟩ := hnt
  exact ⟨⟨iso1.inv.hom x, iso1.inv.hom y, fun h ↦
    hxy ((ModuleCat.mono_iff_injective iso1.inv).1 inferInstance h)⟩⟩

private theorem int_algebra_eq_em {A : Type*} [Ring A] (a₁ a₂ : Algebra ℤ A) : a₁ = a₂ :=
  Algebra.algebra_ext a₁ a₂ fun r ↦ DFunLike.congr_fun (RingHom.ext_int _ _) r

/-- **Ground check 2 (`K(ℤ/5, 1)` at `q = 3`)**: `H₃(K(ℤ/5, 1); ℤ)` is nontrivial,
`(ψ_k)_* = k² • 𝟙` has pure weight `2`, `(ψ_2)_* - 2 • 𝟙 ≠ 0`, and `weightAnnPoly ℤ 2 3`
annihilates `(ψ_2)_*`. -/
theorem emBar_zmod_five_one_three_ground :
    Nontrivial (((emBarSSet (Multiplicative (ZMod 5)) 1).chainComplex
      (ModuleCat.of ℤ ℤ)).homology 3) ∧
    (∀ k : ℤ, emBarPowerHomologyMap ℤ (Multiplicative (ZMod 5)) 1 k 3 = (k ^ 2 : ℤ) • 𝟙 _) ∧
    emBarPowerHomologyMap ℤ (Multiplicative (ZMod 5)) 1 2 3 -
      (2 : ℤ) • 𝟙 _ ≠ 0 ∧
    Polynomial.aeval (emBarPowerHomologyMap ℤ (Multiplicative (ZMod 5)) 1 2 3).hom
      (weightAnnPoly ℤ 2 3) = 0 := by
  obtain ⟨hnt, hact, hne, _⟩ := groupHomologyZpowMap_zmod_five_three_ground
  let iso3 := emBarOneHomologyIsoGroupHomology ℤ (Multiplicative (ZMod 5)) 3
  have hact' : ∀ k : ℤ, emBarPowerHomologyMap ℤ (Multiplicative (ZMod 5)) 1 k 3 =
      (k ^ 2 : ℤ) • 𝟙 _ := fun k ↦ by
    have h := emBarPowerHomologyMap_one_eq_smul_of_groupHomology (R := ℤ)
      (G := Multiplicative (ZMod 5)) k 3 (k ^ 2 : ℤ) (by
        have hh := hact k
        refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
        have hx := congrArg
          (fun φ : groupHomology (Rep.trivial ℤ (Multiplicative (ZMod 5)) ℤ) 3 ⟶ _ ↦ φ.hom x) hh
        simp only [ModuleCat.hom_smul, ModuleCat.hom_id,
          LinearMap.smul_apply, LinearMap.id_apply] at hx ⊢
        convert hx
        exact Subsingleton.elim _ _)
    refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    have hx := congrArg
      (fun φ : ((emBarSSet (Multiplicative (ZMod 5)) 1).chainComplex
        (ModuleCat.of ℤ ℤ)).homology 3 ⟶ _ ↦ φ.hom x) h
    simp only [ModuleCat.hom_smul, ModuleCat.hom_id,
      LinearMap.smul_apply, LinearMap.id_apply] at hx ⊢
    convert hx
    exact Subsingleton.elim _ _
  have hann : Polynomial.aeval (emBarPowerHomologyMap ℤ (Multiplicative (ZMod 5)) 1 2 3).hom
      (weightAnnPoly ℤ 2 3) = 0 := by
    convert aeval_weightAnnPoly_emBar_one_eq_zero_of_charZero ℤ (Multiplicative (ZMod 5)) 2
      (q := 3) (by omega)
    all_goals exact int_algebra_eq_em _ _
  refine ⟨?_, hact', ?_, hann⟩
  · obtain ⟨x, y, hxy⟩ := hnt
    exact ⟨⟨iso3.inv.hom x, iso3.inv.hom y, fun h ↦
      hxy ((ModuleCat.mono_iff_injective iso3.inv).1 inferInstance h)⟩⟩
  · intro hsub
    apply hne
    have hnat := emBarOneHomologyIsoGroupHomology_naturality ℤ (Multiplicative (ZMod 5)) 2 3
    have h1 : (emBarPowerHomologyMap ℤ (Multiplicative (ZMod 5)) 1 2 3 - (2 : ℤ) • 𝟙 _) ≫
        iso3.hom = iso3.hom ≫ (groupHomologyZpowMap ℤ (Multiplicative (ZMod 5)) 2 3 -
          (2 : ℤ) • 𝟙 _) := by
      rw [Preadditive.sub_comp, Preadditive.comp_sub, Preadditive.zsmul_comp,
        Preadditive.comp_zsmul, Category.id_comp, Category.comp_id, hnat]
    rw [hsub, zero_comp] at h1
    exact (cancel_epi iso3.hom).1 (h1.symm.trans comp_zero.symm)

private theorem isZero_barSSet_homology_of_subsingleton (R : Type u) [CommRing R]
    (M : ModuleCat.{u} ℤ) [Subsingleton M] {q : ℕ} (hq : 1 ≤ q) :
    IsZero (((barSSet M).chainComplex (ModuleCat.of R R)).homology q) := by
  have h01 : simplicialPowerMap (barObj.obj M) 1 = simplicialPowerMap (barObj.obj M) 0 := by
    ext n x
    funext i
    exact Subsingleton.elim _ _
  have hid : 𝟙 (((barSSet M).chainComplex (ModuleCat.of R R)).homology q) = 0 := by
    rw [← barPowerHomologyMap_one R M q, h01,
      homologyMap_simplicialPowerMap_zero (barObj.obj M) hq]
  exact Limits.IsZero.iff_id_eq_zero _ |>.2 hid

private theorem isZero_barSSet_finOneInt_homology_add_two (R : Type) [CommRing R] (q : ℕ) :
    IsZero (((barSSet ((emBar (Multiplicative ℤ) 1) _⦋1⦌)).chainComplex
      (ModuleCat.of R R)).homology (q + 2)) := by
  let M := (emBar (Multiplicative ℤ) 1) _⦋1⦌
  let e1 : Multiplicative M ≃* Multiplicative ℤ :=
    { toFun x := Multiplicative.ofAdd (Additive.toMul ((Multiplicative.toAdd x : Fin 1 →
        Additive (Multiplicative ℤ)) 0) |> Multiplicative.toAdd)
      invFun z := Multiplicative.ofAdd (fun _ : Fin 1 ↦ Additive.ofMul z)
      left_inv x := by
        apply Multiplicative.toAdd.injective
        funext i
        obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.1 i.2)
        rfl
      right_inv _ := rfl
      map_mul' _ _ := rfl }
  let g : Multiplicative ℤ := Multiplicative.ofAdd (1 : ℤ)
  have hg : ∀ x : Multiplicative ℤ, x ∈ Subgroup.zpowers g := fun x ↦ ⟨Multiplicative.toAdd x, by
    change (Multiplicative.ofAdd (1 : ℤ)) ^ (Multiplicative.toAdd x) = x
    rw [← ofAdd_zsmul, zsmul_eq_mul, Int.cast_id, mul_one, ofAdd_toAdd]⟩
  have hinf : ¬IsOfFinOrder g := by
    rw [isOfFinOrder_iff_pow_eq_one]
    rintro ⟨n, hn, hpow⟩
    have h2 : n • (1 : ℤ) = 0 := by simpa [g, ← ofAdd_nsmul] using hpow
    rw [nsmul_eq_mul, mul_one] at h2
    omega
  let isoG := groupHomology.mapIso (A := Rep.trivial R (Multiplicative M) R)
    (B := Rep.trivial R (Multiplicative ℤ) R) e1 (LinearEquiv.refl R R)
    (fun _ ↦ LinearMap.ext fun _ ↦ rfl) (q + 2)
  exact (Rep.InfiniteCyclicGroup.isZero_groupHomology_add_two (Rep.trivial R (Multiplicative ℤ) R)
    hg hinf q).of_iso (homologyMapIso (barChainsIsoInhomogeneousChains R M) (q + 2) ≪≫ isoG)

private theorem emBar_int_two_four_pageThree_nontrivial :
    let R := IntLocalizedAt 5 Nat.prime_five
    let S := emBar (Multiplicative ℤ) 1
    let K := (SimplicialObject.doubleComplex (ModuleCat.{0} R)).obj (barBisimplicialChains R S)
    Nontrivial (((bicomplexRowSS K).page 3).X (-6, 2)) := by
  intro R S K
  let M2 := S _⦋2⦌
  let M3 := S _⦋3⦌
  let C2 := (barSSet M2).chainComplex (ModuleCat.of R R)
  let C3 := (barSSet M3).chainComplex (ModuleCat.of R R)
  let toZ : Additive (Multiplicative ℤ) → ℤ := fun x ↦ Multiplicative.toAdd (Additive.toMul x)
  have htoZ_add : ∀ x y : Additive (Multiplicative ℤ), toZ (x + y) = toZ x + toZ y :=
    fun _ _ ↦ rfl
  let det2 : (Fin 2 → M2) → R := fun v ↦
    ((toZ (v 0 0) * toZ (v 1 1) - toZ (v 0 1) * toZ (v 1 0) : ℤ) : R)
  let ω : C2.X 2 ⟶ ModuleCat.of R R :=
    ModuleCat.ofHom
      ((Finsupp.linearCombination R fun v : (barSSet M2) _⦋2⦌ ↦ det2 v).comp
        ((barSSet M2).chainsLinearEquivFinsupp R 2).toLinearMap)
  have hω_ι : ∀ (v : (barSSet M2) _⦋2⦌) (r : R),
      ω.hom ((barSSet M2).ιChainComplex (R := ModuleCat.of R R) (n := 2) v r) = r * det2 v := by
    intro v r
    change (Finsupp.linearCombination R _)
      (((barSSet M2).chainsLinearEquivFinsupp R 2)
        ((barSSet M2).ιChainComplex (R := ModuleCat.of R R) (n := 2) v r)) = _
    erw [SSet.chainsLinearEquivFinsupp_ιChainComplex, Finsupp.linearCombination_single]
    simp [smul_eq_mul]
  have hd3_ω : C2.d 3 2 ≫ ω = 0 := by
    apply ModuleCat.hom_ext
    refine (barSSet M2).chainComplex_linearMap_ext fun v r ↦ ?_
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply]
    change ω.hom (((barSSet M2).ιChainComplex (R := ModuleCat.of R R) v ≫ C2.d 3 2) r) = 0
    rw [SSet.ιChainComplex_d, Fin.sum_univ_four]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 by rfl,
      pow_zero, pow_one, show (-1 : ℤ) ^ (2 : ℕ) = 1 by norm_num,
      show (-1 : ℤ) ^ (3 : ℕ) = -1 by norm_num, ModuleCat.hom_add, ModuleCat.hom_neg,
      LinearMap.add_apply, LinearMap.neg_apply, map_add, map_neg, one_zsmul, neg_zsmul, hω_ι]
    have hM2_add : ∀ (x y : M2) (i : Fin 2), (x + y) i = x i + y i := fun _ _ _ ↦ rfl
    have h0 : ∀ a, ((barSSet M2).δ (0 : Fin 4) v : Fin 2 → M2) a = (v : Fin 3 → M2) a.succ :=
      fun a ↦ barMap_delta_zero v a
    have h10 : ((barSSet M2).δ (1 : Fin 4) v : Fin 2 → M2) 0 = (v : Fin 3 → M2) 0 + v 1 :=
      (barMap_delta_succ (0 : Fin 3) v 0).trans (by simp [Fin.contractNth])
    have h11 : ((barSSet M2).δ (1 : Fin 4) v : Fin 2 → M2) 1 = (v : Fin 3 → M2) 2 :=
      (barMap_delta_succ (0 : Fin 3) v 1).trans (by simp [Fin.contractNth])
    have h20 : ((barSSet M2).δ (2 : Fin 4) v : Fin 2 → M2) 0 = (v : Fin 3 → M2) 0 :=
      (barMap_delta_succ (1 : Fin 3) v 0).trans (by simp [Fin.contractNth])
    have h21 : ((barSSet M2).δ (2 : Fin 4) v : Fin 2 → M2) 1 = (v : Fin 3 → M2) 1 + v 2 :=
      (barMap_delta_succ (1 : Fin 3) v 1).trans (by simp [Fin.contractNth])
    have h30 : ((barSSet M2).δ (3 : Fin 4) v : Fin 2 → M2) 0 = (v : Fin 3 → M2) 0 :=
      (barMap_delta_succ (2 : Fin 3) v 0).trans (by simp [Fin.contractNth])
    have h31 : ((barSSet M2).δ (3 : Fin 4) v : Fin 2 → M2) 1 = (v : Fin 3 → M2) 1 :=
      (barMap_delta_succ (2 : Fin 3) v 1).trans (by simp [Fin.contractNth])
    simp only [det2, h0, h10, h11, h20, h21, h30, h31, hM2_add, htoZ_add]
    push_cast
    ring
  let ωH : C2.homology 2 ⟶ ModuleCat.of R R :=
    C2.homologyι 2 ≫ C2.descOpcycles ω 3 (by simp) hd3_ω
  let e0 : M2 := fun i ↦ if i = 0 then Additive.ofMul (Multiplicative.ofAdd (1 : ℤ)) else 0
  let e1 : M2 := fun i ↦ if i = 1 then Additive.ofMul (Multiplicative.ofAdd (1 : ℤ)) else 0
  let v01 : (barSSet M2) _⦋2⦌ := fun j ↦ if j = 0 then e0 else e1
  let v10 : (barSSet M2) _⦋2⦌ := fun j ↦ if j = 0 then e1 else e0
  let z2 : C2.X 2 :=
    (barSSet M2).ιChainComplex (R := ModuleCat.of R R) (n := 2) v01 1 -
      (barSSet M2).ιChainComplex (R := ModuleCat.of R R) (n := 2) v10 1
  have hz2_cyc : (C2.d 2 1).hom z2 = 0 := by
    have hd_ι : ∀ v : (barSSet M2) _⦋2⦌,
        (C2.d 2 1).hom ((barSSet M2).ιChainComplex (R := ModuleCat.of R R) (n := 2) v 1) =
          (barSSet M2).ιChainComplex (R := ModuleCat.of R R) (n := 1)
            ((barSSet M2).δ (0 : Fin 3) v) 1 -
          (barSSet M2).ιChainComplex (R := ModuleCat.of R R) (n := 1)
            ((barSSet M2).δ (1 : Fin 3) v) 1 +
          (barSSet M2).ιChainComplex (R := ModuleCat.of R R) (n := 1)
            ((barSSet M2).δ (2 : Fin 3) v) 1 := by
      intro v
      change (((barSSet M2).ιChainComplex (R := ModuleCat.of R R) v ≫ C2.d 2 1) 1) = _
      rw [SSet.ιChainComplex_d, Fin.sum_univ_three]
      simp [sub_eq_add_neg, add_assoc]
    have h0a : (barSSet M2).δ (0 : Fin 3) v01 = (barSSet M2).δ (2 : Fin 3) v10 := by
      funext i
      obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.1 i.2)
      exact ((barMap_delta_zero v01 0).trans (show v01 1 = e1 by rfl)).trans
        ((barMap_delta_succ (1 : Fin 2) v10 0).trans
          (show Fin.contractNth (1 : Fin 2) (· + ·) v10 0 = e1 by simp [Fin.contractNth, v10])).symm
    have h2a : (barSSet M2).δ (2 : Fin 3) v01 = (barSSet M2).δ (0 : Fin 3) v10 := by
      funext i
      obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.1 i.2)
      exact ((barMap_delta_succ (1 : Fin 2) v01 0).trans
        (show Fin.contractNth (1 : Fin 2) (· + ·) v01 0 = e0 by simp [Fin.contractNth, v01])).trans
        ((barMap_delta_zero v10 0).trans (show v10 1 = e0 by rfl)).symm
    have h1a : (barSSet M2).δ (1 : Fin 3) v01 = (barSSet M2).δ (1 : Fin 3) v10 := by
      funext i
      obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.1 i.2)
      exact ((barMap_delta_succ (0 : Fin 2) v01 0).trans (by simp [Fin.contractNth, v01])).trans
        ((add_comm e0 e1).trans
          ((barMap_delta_succ (0 : Fin 2) v10 0).trans (by simp [Fin.contractNth, v10])).symm)
    dsimp only [z2]
    rw [map_sub, hd_ι v01, hd_ι v10, h0a, h1a, h2a]
    abel
  let z2Map : ModuleCat.of R R ⟶ C2.X 2 :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton R (C2.X 2) z2)
  have hz2Map_d : z2Map ≫ C2.d 2 1 = 0 := by
    refine ModuleCat.hom_ext (LinearMap.ext fun r ↦ ?_)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, z2Map, ModuleCat.hom_ofHom,
      LinearMap.toSpanSingleton_apply, map_smul, hz2_cyc, smul_zero, ModuleCat.hom_zero,
      LinearMap.zero_apply]
  let z2H : ModuleCat.of R R ⟶ C2.homology 2 :=
    C2.liftCycles z2Map 1 (by simp) hz2Map_d ≫ C2.homologyπ 2
  have hz2H_ω : (z2H ≫ ωH).hom (1 : R) = (2 : R) := by
    have h1 : z2H ≫ ωH = z2Map ≫ ω := by
      dsimp only [z2H, ωH]
      rw [Category.assoc,
        show C2.homologyπ 2 ≫ C2.homologyι 2 ≫ C2.descOpcycles ω 3 (by simp) hd3_ω =
            C2.iCycles 2 ≫ C2.pOpcycles 2 ≫ C2.descOpcycles ω 3 (by simp) hd3_ω from
          ShortComplex.homology_π_ι_assoc (C2.sc 2) _,
        p_descOpcycles, liftCycles_i_assoc]
    rw [h1, ModuleCat.hom_comp, LinearMap.comp_apply]
    dsimp only [z2Map, z2]
    simp only [ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply, one_smul, map_sub]
    rw [hω_ι v01 1, hω_ι v10 1]
    simp only [one_mul, det2, v01, v10, e0, e1, toZ]
    change ((1 : ℤ) * 1 - 0 * 0 : ℤ) - ((0 : ℤ) * 0 - 1 * 1 : ℤ) = (2 : R)
    norm_num
  let vertSum : C3 ⟶ C2 :=
    ∑ i : Fin 4, (-1 : ℤ) ^ (i : ℕ) •
      SSet.chainComplexMap
        (Functor.whiskerRight (barObj.map (S.δ i)) (CategoryTheory.forget (ModuleCat.{0} ℤ)) :
          barSSet M3 ⟶ barSSet M2) (ModuleCat.of R R)
  have hvert_ω : vertSum.f 2 ≫ ω = 0 := by
    have hvert_f : vertSum.f 2 =
        ∑ i : Fin 4, (-1 : ℤ) ^ (i : ℕ) •
          (SSet.chainComplexMap
            (Functor.whiskerRight (barObj.map (S.δ i)) (CategoryTheory.forget (ModuleCat.{0} ℤ)) :
              barSSet M3 ⟶ barSSet M2) (ModuleCat.of R R)).f 2 := by
      dsimp only [vertSum]
      rw [show (∑ i : Fin 4, (-1 : ℤ) ^ (i : ℕ) •
            SSet.chainComplexMap (Functor.whiskerRight (barObj.map (S.δ i))
              (CategoryTheory.forget (ModuleCat.{0} ℤ)) : barSSet M3 ⟶ barSSet M2)
              (ModuleCat.of R R)).f 2 =
          (eval (ModuleCat.{0} R) (down ℕ) 2).map (∑ i : Fin 4, (-1 : ℤ) ^ (i : ℕ) •
            SSet.chainComplexMap (Functor.whiskerRight (barObj.map (S.δ i))
              (CategoryTheory.forget (ModuleCat.{0} ℤ)) : barSSet M3 ⟶ barSSet M2)
              (ModuleCat.of R R)) from rfl, Functor.map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Functor.map_zsmul (eval (ModuleCat.{0} R) (down ℕ) 2)
    rw [hvert_f]
    apply ModuleCat.hom_ext
    refine (barSSet M3).chainComplex_linearMap_ext fun v r ↦ ?_
    rw [Preadditive.sum_comp, ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.hom_zero,
      LinearMap.zero_apply]
    have hι : ∀ i : Fin 4,
        ω.hom (((SSet.chainComplexMap
            (Functor.whiskerRight (barObj.map (S.δ i)) (CategoryTheory.forget (ModuleCat.{0} ℤ)) :
              barSSet M3 ⟶ barSSet M2) (ModuleCat.of R R)).f 2).hom
          ((barSSet M3).ιChainComplex (R := ModuleCat.of R R) v r)) =
          r * det2 (fun a ↦ ((S.δ i).hom (v a))) := fun i ↦ by
      rw [show ((SSet.chainComplexMap _ (ModuleCat.of R R)).f 2).hom
            ((barSSet M3).ιChainComplex (R := ModuleCat.of R R) v r) =
          (barSSet M2).ιChainComplex (R := ModuleCat.of R R) (fun a ↦ (S.δ i).hom (v a)) r from
        congrArg (fun g : ModuleCat.of R R ⟶ _ ↦ g.hom r)
          (SSet.ι_chainComplexMap_f _ _ _ (ModuleCat.of R R) v)]
      exact hω_ι _ r
    have hterm : ∀ i : Fin 4,
        (((-1 : ℤ) ^ (i : ℕ) • (SSet.chainComplexMap
            (Functor.whiskerRight (barObj.map (S.δ i)) (CategoryTheory.forget (ModuleCat.{0} ℤ)) :
              barSSet M3 ⟶ barSSet M2) (ModuleCat.of R R)).f 2) ≫ ω).hom
          ((barSSet M3).ιChainComplex (R := ModuleCat.of R R) v r) =
          (-1 : ℤ) ^ (i : ℕ) • (r * det2 (fun a ↦ ((S.δ i).hom (v a)))) := fun i ↦ by
      rw [Preadditive.zsmul_comp, ModuleCat.hom_zsmul, ModuleCat.hom_comp]
      fin_cases i
      · simpa [LinearMap.comp_apply] using hι 0
      · simpa [LinearMap.neg_apply, LinearMap.comp_apply] using congrArg Neg.neg (hι 1)
      · simpa [show (-1 : ℤ) ^ (2 : ℕ) = 1 by norm_num, LinearMap.comp_apply] using hι 2
      · simpa [show ((3 : Fin 4) : ℕ) = 3 by rfl, show (-1 : ℤ) ^ (3 : ℕ) = -1 by norm_num,
          LinearMap.neg_apply, LinearMap.comp_apply] using congrArg Neg.neg (hι 3)
    simp_rw [hterm]
    rw [Fin.sum_univ_four]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 by rfl,
      pow_zero, pow_one, show (-1 : ℤ) ^ (2 : ℕ) = 1 by norm_num,
      show (-1 : ℤ) ^ (3 : ℕ) = -1 by norm_num, one_zsmul, neg_zsmul]
    have hs0 : ∀ (x : M3) (b : Fin 2), ((S.δ (0 : Fin 4)).hom x) b = x b.succ :=
      fun x b ↦ barMap_delta_zero x b
    have hs10 : ∀ x : M3, ((S.δ (1 : Fin 4)).hom x) 0 = x 0 + x 1 :=
      fun x ↦ (barMap_delta_succ (0 : Fin 3) x 0).trans (by simp [Fin.contractNth])
    have hs11 : ∀ x : M3, ((S.δ (1 : Fin 4)).hom x) 1 = x 2 :=
      fun x ↦ (barMap_delta_succ (0 : Fin 3) x 1).trans (by simp [Fin.contractNth])
    have hs20 : ∀ x : M3, ((S.δ (2 : Fin 4)).hom x) 0 = x 0 :=
      fun x ↦ (barMap_delta_succ (1 : Fin 3) x 0).trans (by simp [Fin.contractNth])
    have hs21 : ∀ x : M3, ((S.δ (2 : Fin 4)).hom x) 1 = x 1 + x 2 :=
      fun x ↦ (barMap_delta_succ (1 : Fin 3) x 1).trans (by simp [Fin.contractNth])
    have hs30 : ∀ x : M3, ((S.δ (3 : Fin 4)).hom x) 0 = x 0 :=
      fun x ↦ (barMap_delta_succ (2 : Fin 3) x 0).trans (by simp [Fin.contractNth])
    have hs31 : ∀ x : M3, ((S.δ (3 : Fin 4)).hom x) 1 = x 1 :=
      fun x ↦ (barMap_delta_succ (2 : Fin 3) x 1).trans (by simp [Fin.contractNth])
    simp only [det2, hs0, hs10, hs11, hs20, hs21, hs30, hs31, htoZ_add]
    push_cast
    ring
  have hvert_ωH : homologyMap vertSum 2 ≫ ωH = 0 := by
    apply (cancel_epi (C3.homologyπ 2)).1
    dsimp only [ωH]
    rw [comp_zero, homologyπ_naturality_assoc,
      show C2.homologyπ 2 ≫ C2.homologyι 2 ≫ C2.descOpcycles ω 3 (by simp) hd3_ω =
          C2.iCycles 2 ≫ C2.pOpcycles 2 ≫ C2.descOpcycles ω 3 (by simp) hd3_ω from
        ShortComplex.homology_π_ι_assoc (C2.sc 2) _,
      p_descOpcycles, HomologicalComplex.cyclesMap_i_assoc, hvert_ω, comp_zero]
  let p2 := (bicomplexRowSS K).page 2
  let e2 := bicomplexRowFirstPageXIso K (-6) 2 2 (by omega) ≪≫
    homologyMapIso (barBisimplicialRowIso R S 2) 2
  let e3 := bicomplexRowFirstPageXIso K (-8) 3 2 (by omega) ≪≫
    homologyMapIso (barBisimplicialRowIso R S 3) 2
  have hd_out : p2.d (-6, 2) (-4, 1) = 0 := by
    have hz1 : IsZero (p2.X (-4, 1)) :=
      (isZero_barSSet_finOneInt_homology_add_two R 0).of_iso
        (bicomplexRowFirstPageXIso K (-4) 1 2 (by omega) ≪≫
          homologyMapIso (barBisimplicialRowIso R S 1) 2)
    exact hz1.eq_of_tgt _ _
  have hd_in_ω : p2.d (-8, 3) (-6, 2) ≫ e2.hom ≫ ωH = 0 := by
    have hpage := bicomplexRow_pageTwo_d_eq K 2 2
    have hrow := barBisimplicialRowIso_rowVertDiff R S 2
    have h1 : e3.inv ≫ p2.d (-8, 3) (-6, 2) ≫ e2.hom =
        ComplexShape.ε₂ (down ℕ) (down ℕ) (down ℕ) (2, 3) • homologyMap vertSum 2 := by
      have hpage' : (bicomplexRowFirstPageXIso K (-8) 3 2 (by omega)).inv ≫
          p2.d (-8, 3) (-6, 2) ≫ (bicomplexRowFirstPageXIso K (-6) 2 2 (by omega)).hom =
          ComplexShape.ε₂ (down ℕ) (down ℕ) (down ℕ) (2, 3) •
            homologyMap (rowVertDiff K 2) 2 := by
        simpa [p2] using hpage
      simp only [e3, e2, Iso.trans_inv, Iso.trans_hom, Category.assoc]
      rw [reassoc_of% hpage', Linear.units_smul_comp, Linear.comp_units_smul,
        homologyMapIso_hom, ← homologyMap_comp, hrow, homologyMap_comp, homologyMapIso_inv,
        ← homologyMap_comp_assoc, Iso.inv_hom_id, homologyMap_id, Category.id_comp]
    apply (cancel_epi e3.inv).1
    rw [comp_zero, reassoc_of% h1, Linear.units_smul_comp, hvert_ωH, smul_zero]
  let sc := p2.sc' (-8, 3) (-6, 2) (-4, 1)
  have hiso3 : ((bicomplexRowSS K).page 3).X (-6, 2) ≅ sc.homology :=
    ((bicomplexRowSS K).iso 2 3 (-6, 2) rfl (by omega)).symm ≪≫
      p2.homologyIsoSc' (-8, 3) (-6, 2) (-4, 1)
        ((ComplexShape.up' ((2 : ℤ), 1 - 2)).prev_eq' (by rfl))
        ((ComplexShape.up' ((2 : ℤ), 1 - 2)).next_eq' (by rfl))
  let eIso : sc.homology ≅ sc.opcycles :=
    have : IsIso sc.homologyι := ShortComplex.isIso_homologyι sc hd_out
    asIso sc.homologyι
  have hω_desc : ∃ ψ : sc.homology ⟶ ModuleCat.of R R,
      sc.pOpcycles ≫ eIso.inv ≫ ψ = e2.hom ≫ ωH := by
    let ψop : sc.opcycles ⟶ ModuleCat.of R R := sc.descOpcycles (e2.hom ≫ ωH) hd_in_ω
    refine ⟨eIso.hom ≫ ψop, ?_⟩
    rw [Iso.inv_hom_id_assoc, ShortComplex.p_descOpcycles]
  obtain ⟨ψ, hψ⟩ := hω_desc
  let x : ((bicomplexRowSS K).page 3).X (-6, 2) :=
    hiso3.inv.hom (eIso.inv.hom (sc.pOpcycles.hom (e2.inv.hom (z2H.hom 1))))
  refine ⟨⟨x, 0, fun hx ↦ ?_⟩⟩
  have hval : (hiso3.hom ≫ ψ).hom x = (2 : R) := by
    dsimp only [x]
    rw [ModuleCat.hom_comp, LinearMap.comp_apply]
    change ψ.hom ((hiso3.inv ≫ hiso3.hom).hom
      (eIso.inv.hom (sc.pOpcycles.hom (e2.inv.hom (z2H.hom 1))))) = _
    rw [Iso.inv_hom_id, ModuleCat.hom_id, LinearMap.id_apply]
    change (e2.inv ≫ sc.pOpcycles ≫ eIso.inv ≫ ψ).hom (z2H.hom 1) = _
    rw [hψ, Iso.inv_hom_id_assoc]
    exact hz2H_ω
  rw [hx, map_zero] at hval
  have h2ne : (2 : R) ≠ 0 :=
    (isUnit_natCast_intLocalizedAt (r := 5) Nat.prime_five (n := 2) (by omega) (by omega)).ne_zero
  exact h2ne hval.symm

private theorem groupHomologyZpowMap_eq_of_mulEquiv_em (R : Type u) [CommRing R] {G H : Type u}
    [CommGroup G] [CommGroup H] (e : G ≃* H) (k : ℤ) (q : ℕ) (c : R)
    (hH : groupHomologyZpowMap R H k q = c • 𝟙 _) :
    groupHomologyZpowMap R G k q = c • 𝟙 _ := by
  let iso := groupHomology.mapIso (A := Rep.trivial R G R) (B := Rep.trivial R H R) e
    (LinearEquiv.refl R R) (fun _ ↦ LinearMap.ext fun _ ↦ rfl) q
  have hnat : groupHomologyZpowMap R G k q ≫ iso.hom = iso.hom ≫ groupHomologyZpowMap R H k q :=
    groupHomologyZpowMap_naturality R (e : G →* H) k q
  rw [hH, Linear.comp_smul, Category.comp_id, ← Category.id_comp iso.hom,
    ← Linear.smul_comp] at hnat
  exact (cancel_mono iso.hom).1 hnat

private theorem barPowerHomologyMap_eq_of_groupHomology (R : Type u) [CommRing R]
    (M : ModuleCat.{u} ℤ) (k : ℤ) (q : ℕ) (c : R)
    (hG : groupHomologyZpowMap R (Multiplicative M) k q = c • 𝟙 _) :
    homologyMap (SSet.chainComplexMap (simplicialPowerMap (barObj.obj M) k)
      (ModuleCat.of R R)) q = c • 𝟙 _ := by
  let iso := homologyMapIso (barChainsIsoInhomogeneousChains R M) q
  have h1 := barChainsIsoInhomogeneousChains_homology_zpow R M k q
  rw [hG, Linear.comp_smul] at h1
  have h2 : iso.hom ≫ 𝟙 (groupHomology (Rep.trivial R (Multiplicative M) R) q) = iso.hom :=
    Category.comp_id _
  rw [h2, ← Category.id_comp iso.hom, ← Linear.smul_comp] at h1
  exact (cancel_mono iso.hom).1 h1

/-- **Ground check 3 (`K(ℤ, 2) ≃ ℂP^∞` at `q = 4, r = 5`)**:
`H₄(K(ℤ, 2); ℤ_{(5)})` is nontrivial, `(ψ_k)_* = k² • 𝟙` has pure weight `2`,
`(ψ_2)_* - 2 • 𝟙 ≠ 0`, and `weightAnnPoly ℤ_{(5)} k 4` annihilates `(ψ_k)_*` for every `k`. -/
theorem emBar_int_two_four_ground :
    let R := IntLocalizedAt 5 Nat.prime_five
    Nontrivial (((emBarSSet (Multiplicative ℤ) 2).chainComplex
      (ModuleCat.of R R)).homology 4) ∧
    (∀ k : ℤ, emBarPowerHomologyMap R (Multiplicative ℤ) 2 k 4 = (k : R) ^ 2 • 𝟙 _) ∧
    emBarPowerHomologyMap R (Multiplicative ℤ) 2 2 4 - (2 : R) • 𝟙 _ ≠ 0 ∧
    (∀ k : ℤ, Polynomial.aeval (emBarPowerHomologyMap R (Multiplicative ℤ) 2 k 4).hom
      (weightAnnPoly R k 4) = 0) := by
  intro R
  have : Module.Flat ℤ R := flat_intLocalizedAt Nat.prime_five
  let S := emBar (Multiplicative ℤ) 1
  let K := (SimplicialObject.doubleComplex (ModuleCat.{0} R)).obj (barBisimplicialChains R S)
  have hvan4 : ∀ s : ℕ, s ≤ 4 → s ≠ 2 →
      IsZero (((bicomplexRowSS K).page 3).X (-(4 : ℤ) - s, s)) := by
    intro s hs hne
    have hcases : s = 0 ∨ s = 1 ∨ s = 3 ∨ s = 4 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · have hz2 : IsZero (((bicomplexRowSS K).page 2).X (-4, 0)) :=
        (isZero_barSSet_homology_of_subsingleton R (S _⦋0⦌) (by omega)).of_iso
          (bicomplexRowFirstPageXIso K (-4) 0 4 (by omega) ≪≫
            homologyMapIso (barBisimplicialRowIso R S 0) 4)
      exact (bicomplexRowSS K).isZero_page_X_of_le (r := 2) le_rfl hz2 3 (by omega)
    · have hz2 : IsZero (((bicomplexRowSS K).page 2).X (-5, 1)) :=
        (isZero_barSSet_finOneInt_homology_add_two R 1).of_iso
          (bicomplexRowFirstPageXIso K (-5) 1 3 (by omega) ≪≫
            homologyMapIso (barBisimplicialRowIso R S 1) 3)
      exact (bicomplexRowSS K).isZero_page_X_of_le (r := 2) le_rfl hz2 3 (by omega)
    · simpa using isZero_barBisimplicial_pageThree_one R S 2
        (isZero_homology_emBar (Multiplicative ℤ) 1 (by omega : 3 ≠ 1))
    · simpa using isZero_barBisimplicial_pageThree_zero R S 3
  have hact : ∀ k : ℤ, emBarPowerHomologyMap R (Multiplicative ℤ) 2 k 4 = (k : R) ^ 2 • 𝟙 _ := by
    intro k
    have htot := homologyMap_total_eq_smul_of_single_survivor K
      ((SimplicialObject.doubleComplex (ModuleCat.{0} R)).map (barBisimplicialChainsPowerMap R S k))
      4 2 (by omega) ((k : R) ^ 2) hvan4 (by
        let eRow := homologyMapIso (barBisimplicialRowIso R S 2) 2
        have hnat : homologyMap (((eval (ModuleCat.{0} R) (down ℕ) 2).mapHomologicalComplex
              (down ℕ)).map ((SimplicialObject.doubleComplex (ModuleCat.{0} R)).map
                (barBisimplicialChainsPowerMap R S k))) 2 ≫ eRow.hom =
            eRow.hom ≫ homologyMap (SSet.chainComplexMap
              (simplicialPowerMap (barObj.obj (S _⦋2⦌)) k) (ModuleCat.of R R)) 2 := by
          rw [homologyMapIso_hom, ← homologyMap_comp, barBisimplicialRowIso_powerMap,
            homologyMap_comp]
        have hbar2 : homologyMap (SSet.chainComplexMap
            (simplicialPowerMap (barObj.obj (S _⦋2⦌)) k) (ModuleCat.of R R)) 2 =
            (k : R) ^ 2 • 𝟙 _ := by
          let e2 : Multiplicative (S _⦋2⦌) ≃* (Fin 2 → Multiplicative ℤ) :=
            { toFun x i := Additive.toMul ((Multiplicative.toAdd x : Fin 2 →
                Additive (Multiplicative ℤ)) i)
              invFun f := Multiplicative.ofAdd (fun i ↦ Additive.ofMul (f i))
              left_inv _ := rfl
              right_inv _ := rfl
              map_mul' _ _ := rfl }
          exact barPowerHomologyMap_eq_of_groupHomology R (S _⦋2⦌) k 2 ((k : R) ^ 2)
            (groupHomologyZpowMap_eq_of_mulEquiv_em R e2 k 2 ((k : R) ^ 2)
              (groupHomologyZpowMap_freeAbelian R 2 k 2))
        rw [hbar2, Linear.comp_smul, Category.comp_id, ← Category.id_comp eRow.hom,
          ← Linear.smul_comp] at hnat
        exact (cancel_mono eRow.hom).1 hnat)
    have hnat := emBarSuccHomologyIsoTotal_naturality R (Multiplicative ℤ) 1 k 4
    rw [htot, Linear.comp_smul, Category.comp_id,
      ← Category.id_comp (emBarSuccHomologyIsoTotal R (Multiplicative ℤ) 1 4).hom,
      ← Linear.smul_comp] at hnat
    exact (cancel_mono (emBarSuccHomologyIsoTotal R (Multiplicative ℤ) 1 4).hom).1 hnat
  have hpage53 : ((bicomplexRowSS K).page 5).X (-6, 2) ≅ ((bicomplexRowSS K).page 3).X (-6, 2) :=
    (bicomplexRowSS K).pageXIsoOfLEOfIsZero (r := 3) (by omega) (fun r' hr' pq' hrel ↦ by
      rcases hrel with hout | hin
      · simp only [ComplexShape.up', Prod.mk_add_mk, Prod.ext_iff] at hout
        rcases hout with ⟨hp', hq'⟩
        by_cases hr3 : r' = 3
        · subst hr3
          have heq : pq' = (-3, 0) := Prod.ext (by omega) (by omega)
          rw [heq]
          have hz2 : IsZero (((bicomplexRowSS K).page 2).X (-3, 0)) :=
            (isZero_barSSet_homology_of_subsingleton R (S _⦋0⦌) (by omega)).of_iso
              (bicomplexRowFirstPageXIso K (-3) 0 3 (by omega) ≪≫
                homologyMapIso (barBisimplicialRowIso R S 0) 3)
          exact (bicomplexRowSS K).isZero_page_X_of_le (r := 2) le_rfl hz2 3 (by omega)
        · have hz2 := isZero_bicomplexRowSS_page_two_X_of_neg K pq'.1 pq'.2 (by omega)
          exact (bicomplexRowSS K).isZero_page_X_of_le (r := 2) le_rfl hz2 3 (by omega)
      · simp only [ComplexShape.up', Prod.ext_iff, Prod.fst_add, Prod.snd_add] at hin
        rcases hin with ⟨hp', hq'⟩
        by_cases hr3 : r' = 3
        · subst hr3
          have heq : pq' = (-9, 4) := Prod.ext (by omega) (by omega)
          rw [heq]
          simpa using isZero_barBisimplicial_pageThree_one R S 3
            (isZero_homology_emBar (Multiplicative ℤ) 1 (by omega : 4 ≠ 1))
        · by_cases hr4 : r' = 4
          · subst hr4
            have heq : pq' = (-10, 5) := Prod.ext (by omega) (by omega)
            rw [heq]
            simpa using isZero_barBisimplicial_pageThree_zero R S 4
          · obtain ⟨t, ht⟩ : ∃ t : ℕ, pq'.2 = t := ⟨pq'.2.toNat, by omega⟩
            have heq : pq' = (pq'.1, (t : ℤ)) := Prod.ext rfl ht
            rw [heq]
            have hz2 := isZero_bicomplexRowSS_page_two_X_of_pos K pq'.1 t (by omega)
            exact (bicomplexRowSS K).isZero_page_X_of_le (r := 2) le_rfl hz2 3 (by omega))
      5 (by omega)
  let eAll := emBarSuccHomologyIsoTotal R (Multiplicative ℤ) 1 4 ≪≫
    bicomplexRowSingleSurvivorIso K 4 2 (by omega) 5 (by omega) (by omega) (by omega) hvan4 ≪≫
    hpage53
  have hnt : Nontrivial (((emBarSSet (Multiplicative ℤ) 2).chainComplex
      (ModuleCat.of R R)).homology 4) := by
    obtain ⟨x, y, hxy⟩ := emBar_int_two_four_pageThree_nontrivial
    exact ⟨⟨eAll.inv.hom x, eAll.inv.hom y, fun h ↦
      hxy ((ModuleCat.mono_iff_injective eAll.inv).1 inferInstance h)⟩⟩
  refine ⟨hnt, hact, ?_, fun k ↦
    aeval_weightAnnPoly_emBar_eq_zero (Multiplicative ℤ) k (by omega) (by omega)
      Nat.prime_five (by omega)⟩
  intro hsub
  obtain ⟨x, y, hxy⟩ := hnt
  rw [hact 2] at hsub
  have hsub' : (((2 : R) ^ 2) - (2 : R)) •
      𝟙 (((emBarSSet (Multiplicative ℤ) 2).chainComplex (ModuleCat.of R R)).homology 4) = 0 := by
    exact (sub_smul _ _ _).trans hsub
  have h0 := congrArg
    (fun f : ((emBarSSet (Multiplicative ℤ) 2).chainComplex (ModuleCat.of R R)).homology 4 ⟶ _ ↦
      f.hom (x - y)) hsub'
  simp only [ModuleCat.hom_smul, ModuleCat.hom_id, LinearMap.smul_apply, LinearMap.id_apply,
    ModuleCat.hom_zero, LinearMap.zero_apply] at h0
  have hunit : IsUnit (((2 : R) ^ 2) - (2 : R)) := by
    have heq : ((2 : R) ^ 2) - (2 : R) = ((2 : ℕ) : R) := by norm_num
    rw [heq]
    exact isUnit_natCast_intLocalizedAt (r := 5) Nat.prime_five (n := 2) (by omega) (by omega)
  have hxy0 : x - y = 0 := by
    have h1 := congrArg (fun z ↦ hunit.unit⁻¹.val • z) h0
    simpa [smul_smul, hunit.unit.inv_mul] using h1
  exact hxy (sub_eq_zero.1 hxy0)

/-- **Sharpness 1 (`q = m` cannot be relaxed)**: on `H₂(K(ℤ, 2); ℤ_{(5)})`, `q = m = 2` is
nontrivial with exact weight `1` (`(ψ_k)_* = k • 𝟙`), and `weightAnnPoly ℤ_{(5)} 2 2 = X - 4`
does not annihilate `(ψ_2)_*`. -/
theorem emBar_int_two_two_sharp :
    let R := IntLocalizedAt 5 Nat.prime_five
    Nontrivial (((emBarSSet (Multiplicative ℤ) 2).chainComplex
      (ModuleCat.of R R)).homology 2) ∧
    (∀ k : ℤ, emBarPowerHomologyMap R (Multiplicative ℤ) 2 k 2 = (k : R) • 𝟙 _) ∧
    Polynomial.aeval (emBarPowerHomologyMap R (Multiplicative ℤ) 2 2 2).hom
      (weightAnnPoly R 2 2) ≠ 0 := by
  intro R
  have : Module.Flat ℤ R := flat_intLocalizedAt Nat.prime_five
  let S := emBar (Multiplicative ℤ) 1
  let K := (SimplicialObject.doubleComplex (ModuleCat.{0} R)).obj (barBisimplicialChains R S)
  have hvan2 : ∀ s : ℕ, s ≤ 2 → s ≠ 1 →
      IsZero (((bicomplexRowSS K).page 3).X (-(2 : ℤ) - s, s)) := by
    intro s hs hne
    have hcases : s = 0 ∨ s = 2 := by omega
    rcases hcases with rfl | rfl
    · have hz2 : IsZero (((bicomplexRowSS K).page 2).X (-2, 0)) :=
        (isZero_barSSet_homology_of_subsingleton R (S _⦋0⦌) (by omega)).of_iso
          (bicomplexRowFirstPageXIso K (-2) 0 2 (by omega) ≪≫
            homologyMapIso (barBisimplicialRowIso R S 0) 2)
      exact (bicomplexRowSS K).isZero_page_X_of_le (r := 2) le_rfl hz2 3 (by omega)
    · simpa using isZero_barBisimplicial_pageThree_zero R S 1
  have hact : ∀ k : ℤ, emBarPowerHomologyMap R (Multiplicative ℤ) 2 k 2 = (k : R) • 𝟙 _ := by
    intro k
    have htot := homologyMap_total_eq_smul_of_single_survivor K
      ((SimplicialObject.doubleComplex (ModuleCat.{0} R)).map (barBisimplicialChainsPowerMap R S k))
      2 1 (by omega) (k : R) hvan2 (by
        let eRow := homologyMapIso (barBisimplicialRowIso R S 1) 1
        have hnat : homologyMap (((eval (ModuleCat.{0} R) (down ℕ) 1).mapHomologicalComplex
              (down ℕ)).map ((SimplicialObject.doubleComplex (ModuleCat.{0} R)).map
                (barBisimplicialChainsPowerMap R S k))) 1 ≫ eRow.hom =
            eRow.hom ≫ homologyMap (SSet.chainComplexMap
              (simplicialPowerMap (barObj.obj (S _⦋1⦌)) k) (ModuleCat.of R R)) 1 := by
          rw [homologyMapIso_hom, ← homologyMap_comp, barBisimplicialRowIso_powerMap,
            homologyMap_comp]
        have hbar1 : homologyMap (SSet.chainComplexMap
            (simplicialPowerMap (barObj.obj (S _⦋1⦌)) k) (ModuleCat.of R R)) 1 = (k : R) • 𝟙 _ :=
          barPowerHomologyMap_eq_of_groupHomology R (S _⦋1⦌) k 1 (k : R)
            (by simpa [Int.cast_smul_eq_zsmul] using
              groupHomologyZpowMap_one R (Multiplicative (S _⦋1⦌)) k)
        rw [hbar1, Linear.comp_smul, Category.comp_id, ← Category.id_comp eRow.hom,
          ← Linear.smul_comp] at hnat
        exact (cancel_mono eRow.hom).1 hnat)
    have hnat := emBarSuccHomologyIsoTotal_naturality R (Multiplicative ℤ) 1 k 2
    rw [htot, Linear.comp_smul, Category.comp_id,
      ← Category.id_comp (emBarSuccHomologyIsoTotal R (Multiplicative ℤ) 1 2).hom,
      ← Linear.smul_comp] at hnat
    exact (cancel_mono (emBarSuccHomologyIsoTotal R (Multiplicative ℤ) 1 2).hom).1 hnat
  have hpage43 : ((bicomplexRowSS K).page 4).X (-3, 1) ≅ ((bicomplexRowSS K).page 3).X (-3, 1) :=
    (bicomplexRowSS K).pageXIsoOfLEOfIsZero (r := 3) (by omega) (fun r' hr' pq' hrel ↦ by
      rcases hrel with hout | hin
      · simp only [ComplexShape.up', Prod.mk_add_mk, Prod.ext_iff] at hout
        have hz2 := isZero_bicomplexRowSS_page_two_X_of_neg K pq'.1 pq'.2 (by omega)
        exact (bicomplexRowSS K).isZero_page_X_of_le (r := 2) le_rfl hz2 3 (by omega)
      · simp only [ComplexShape.up', Prod.ext_iff, Prod.fst_add, Prod.snd_add] at hin
        rcases hin with ⟨hp', hq'⟩
        by_cases hr3 : r' = 3
        · subst hr3
          have heq : pq' = (-6, 3) := Prod.ext (by omega) (by omega)
          rw [heq]
          simpa using isZero_barBisimplicial_pageThree_zero R S 2
        · obtain ⟨t, ht⟩ : ∃ t : ℕ, pq'.2 = t := ⟨pq'.2.toNat, by omega⟩
          have heq : pq' = (pq'.1, (t : ℤ)) := Prod.ext rfl ht
          rw [heq]
          have hz2 := isZero_bicomplexRowSS_page_two_X_of_pos K pq'.1 t (by omega)
          exact (bicomplexRowSS K).isZero_page_X_of_le (r := 2) le_rfl hz2 3 (by omega))
      4 (by omega)
  let eTen := barBisimplicialPageThreeOneOneIso R S
    (barObj_d_two_one_zero (ModuleCat.of ℤ (Additive (Multiplicative ℤ))))
    (barObj_d_one_zero_zero (ModuleCat.of ℤ (Additive (Multiplicative ℤ))))
  let toIntLin : ∀ {A B : Type} [AddCommGroup A] [AddCommGroup B]
      [Module ℤ A] [Module ℤ B], (A →+ B) → (A →ₗ[ℤ] B) :=
    fun {_ _ _ _ mA mB} f ↦
      { toFun := f
        map_add' := f.map_add
        map_smul' c x := by
          obtain rfl : mA = AddCommGroup.toIntModule _ := Subsingleton.elim _ _
          obtain rfl : mB = AddCommGroup.toIntModule _ := Subsingleton.elim _ _
          exact f.toIntLinearMap.map_smul c x }
  let toZ : Additive (Multiplicative ℤ) → ℤ := fun x ↦ Multiplicative.toAdd (Additive.toMul x)
  let bilR : R →ₗ[ℤ] ((S _⦋1⦌ : Type) →ₗ[ℤ] R) :=
    toIntLin
      { toFun r := toIntLin
          { toFun (v : S _⦋1⦌) := r * (toZ ((v : Fin 1 → Additive (Multiplicative ℤ)) 0) : R)
            map_zero' := by
              change r * ((0 : ℤ) : R) = 0
              rw [Int.cast_zero, mul_zero]
            map_add' v₁ v₂ := by
              change r * ((toZ ((v₁ : Fin 1 → Additive (Multiplicative ℤ)) 0) +
                  toZ ((v₂ : Fin 1 → Additive (Multiplicative ℤ)) 0) : ℤ) : R) =
                r * (toZ ((v₁ : Fin 1 → Additive (Multiplicative ℤ)) 0) : R) +
                r * (toZ ((v₂ : Fin 1 → Additive (Multiplicative ℤ)) 0) : R)
              push_cast
              ring }
        map_zero' := LinearMap.ext fun _ ↦ zero_mul _
        map_add' r₁ r₂ := by
          ext v
          change (r₁ + r₂) * (toZ ((v : Fin 1 → Additive (Multiplicative ℤ)) 0) : R) =
            r₁ * (toZ ((v : Fin 1 → Additive (Multiplicative ℤ)) 0) : R) +
            r₂ * (toZ ((v : Fin 1 → Additive (Multiplicative ℤ)) 0) : R)
          rw [add_mul] }
  have hntTen : Nontrivial (ModuleCat.of R (R ⊗[ℤ] ((S _⦋1⦌) : Type))) := by
    let v1 : S _⦋1⦌ := fun _ ↦ Additive.ofMul (Multiplicative.ofAdd (1 : ℤ))
    refine ⟨⟨(1 : R) ⊗ₜ[ℤ] v1, 0, fun h ↦ ?_⟩⟩
    have h1 := congrArg (TensorProduct.lift bilR) h
    rw [map_zero, TensorProduct.lift.tmul] at h1
    change (1 : R) * ((1 : ℤ) : R) = 0 at h1
    simp at h1
  let eAll := emBarSuccHomologyIsoTotal R (Multiplicative ℤ) 1 2 ≪≫
    bicomplexRowSingleSurvivorIso K 2 1 (by omega) 4 (by omega) (by omega) (by omega) hvan2 ≪≫
    hpage43 ≪≫ eTen
  have hnt : Nontrivial (((emBarSSet (Multiplicative ℤ) 2).chainComplex
      (ModuleCat.of R R)).homology 2) := by
    obtain ⟨x, y, hxy⟩ := hntTen
    exact ⟨⟨eAll.inv.hom x, eAll.inv.hom y, fun h ↦
      hxy ((ModuleCat.mono_iff_injective eAll.inv).1 inferInstance h)⟩⟩
  refine ⟨hnt, hact, fun hann ↦ ?_⟩
  have hpoly : weightAnnPoly R 2 2 = Polynomial.X - Polynomial.C ((2 : R) ^ 2) := by
    change ∏ w ∈ Finset.Icc 2 2, (Polynomial.X - Polynomial.C (((2 : ℤ) : R) ^ w)) = _
    simp only [Finset.Icc_self, Finset.prod_singleton, Int.cast_ofNat]
  rw [hpoly, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, hact 2] at hann
  obtain ⟨x, y, hxy⟩ := hnt
  have h0 := LinearMap.congr_fun hann (x - y)
  simp only [LinearMap.sub_apply, ModuleCat.hom_smul, ModuleCat.hom_id, LinearMap.smul_apply,
    LinearMap.id_apply, Algebra.algebraMap_eq_smul_one, one_apply_eq_self,
    LinearMap.zero_apply, ← sub_smul] at h0
  have hunit : IsUnit ((2 : R) - (2 : R) ^ 2) := by
    have heq : (2 : R) - (2 : R) ^ 2 = -((2 : ℕ) : R) := by norm_num
    rw [heq]
    exact (isUnit_natCast_intLocalizedAt (r := 5) Nat.prime_five (n := 2) (by omega) (by omega)).neg
  have hxy0 : x - y = 0 := by
    have h1 := congrArg (fun z ↦ hunit.unit⁻¹.val • z) h0
    simpa [smul_smul, hunit.unit.inv_mul] using h1
  exact hxy (sub_eq_zero.1 hxy0)

/-- **Sharpness 2 (torsion-free / `r > q` necessity)**: over `ZMod 5`, `H₂(K(ℤ/5, 1); ZMod 5)` is
nontrivial with pure weight `1` (`(ψ_k)_* = k • 𝟙`), and `weightAnnPoly (ZMod 5) 2 2` does not
annihilate `(ψ_2)_*`. -/
theorem emBar_zmod_five_one_two_sharp :
    Nontrivial (((emBarSSet (Multiplicative (ZMod 5)) 1).chainComplex
      (ModuleCat.of (ZMod 5) (ZMod 5))).homology 2) ∧
    (∀ k : ℤ, emBarPowerHomologyMap (ZMod 5) (Multiplicative (ZMod 5)) 1 k 2 =
      (k : ZMod 5) • 𝟙 _) ∧
    Polynomial.aeval (emBarPowerHomologyMap (ZMod 5) (Multiplicative (ZMod 5)) 1 2 2).hom
      (weightAnnPoly (ZMod 5) 2 2) ≠ 0 := by
  obtain ⟨hnt, hact, hne⟩ := groupHomologyZpowMap_zmod_five_two_sharp
  let iso2 := emBarOneHomologyIsoGroupHomology (ZMod 5) (Multiplicative (ZMod 5)) 2
  refine ⟨?_, fun k ↦ emBarPowerHomologyMap_one_eq_smul_of_groupHomology k 2 (k : ZMod 5) (hact k),
    fun hann ↦ ?_⟩
  · obtain ⟨x, y, hxy⟩ := hnt
    exact ⟨⟨iso2.inv.hom x, iso2.inv.hom y, fun h ↦
      hxy ((ModuleCat.mono_iff_injective iso2.inv).1 inferInstance h)⟩⟩
  · apply hne
    have hnat := emBarOneHomologyIsoGroupHomology_naturality (ZMod 5)
      (Multiplicative (ZMod 5)) 2 2
    have hcomm : iso2.hom.hom.comp
          (emBarPowerHomologyMap (ZMod 5) (Multiplicative (ZMod 5)) 1 2 2).hom =
        (groupHomologyZpowMap (ZMod 5) (Multiplicative (ZMod 5)) 2 2).hom.comp
          iso2.hom.hom :=
      (ModuleCat.hom_comp _ _).symm.trans
        ((congrArg ModuleCat.Hom.hom hnat).trans (ModuleCat.hom_comp _ _))
    have hc := comp_aeval_of_comm (R := ZMod 5) iso2.hom.hom hcomm (weightAnnPoly (ZMod 5) 2 2)
    rw [hann, LinearMap.comp_zero] at hc
    refine LinearMap.ext fun y ↦ ?_
    obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective iso2.hom).1 inferInstance y
    exact (LinearMap.congr_fun hc x).symm.trans (by rfl)

end PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz
