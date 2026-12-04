/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import PaperLib.NumberTheory.EulerSystems.Kato.BettiModularRegulator
public import PaperLib.NumberTheory.EulerSystems.Kato.SchollMotiveCohomology.EichlerShimuraParabolicIso
public import PaperLib.NumberTheory.EulerSystems.Kato.SchollMotiveCohomology.LeraySymmetricPower
public import PaperLib.NumberTheory.GaloisDeformation.FontaineLaffaille.FilteredPhiModule
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.Defs
public import PaperLib.NumberTheory.GaloisRepresentation.WeilDeligneRep.WeilDeligneModule

import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Faltings–Tsuji Hodge–Tate Decomposition, Deligne Congruence, and Crystalline Filtered `φ`-Module

This module formalizes the Hodge–Tate weight decomposition, Deligne's Eichler–Shimura congruence
relation, and the crystalline filtered `φ`-module / unramified Weil–Deligne realization on the
Scholl motive $\varepsilon_{k-2} H^{k-1}_{\text{ét}}(W_{k-2}, \mathbb{Q}_p)$ ($k \ge 2$,
$N \mid L$, $L \ge 4$, $p \nmid L$) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Hodge–Tate Weight Spaces and Distinct-Weight Linear Independence**: defines the weight-$r$
   Hodge–Tate space $W_{\mathrm{HT}, r} = \{w \in W \mid \forall g, \rho(g) w = \chi(g)^{-r} w\}$
   and Tate twist action $U(n)$ (which sits in Hodge–Tate weight $-n$), proves full
   `iSupIndep` linear independence across all $r \in \mathbb{Z}$ whenever $\chi$ has infinite order
   (`HasInfiniteOrder χ`), proves equivariant transport along linear maps/equivalences, and records
   a sharp finite-order weight-collision counterexample.
2. **Faltings–Tsuji Hodge–Tate Decomposition on the Scholl Motive**: encodes the Galois-equivariant
   decomposition
   $\varepsilon_{k-2} H^{k-1}_{\text{ét}}(W_{k-2}, \mathbb{Q}_p) \otimes_{\mathbb{Q}_p}
   \mathbb{C}_p \cong S_k(\Gamma_1(L))_{\mathbb{C}_p}(0) \oplus
   \overline{S_k(\Gamma_1(L))}_{\mathbb{C}_p}(1 - k)$ via `SchollHodgeTateDecomp`, proving exact
   weight-space identifications $M_{\mathrm{HT}, 0} \simeq S_k$,
   $M_{\mathrm{HT}, k - 1} \simeq \overline{S_k}$, $M_{\mathrm{HT}, r} = 0$ for
   $r \notin \{0, k - 1\}$, complementary splitting $M = M_{\mathrm{HT}, 0} \oplus
   M_{\mathrm{HT}, k - 1}$, exact agreement with `EichlerShimuraHodgeSeq.hodgeFiltration`, and
   explicit non-vanishing Hodge–Tate weights $\{0, k - 1\}$ on the 2-dimensional quotient $\pi_E$.
3. **Deligne's Eichler–Shimura Congruence Relation on $W_{k-2}$**: proves that
   $\mathrm{Fr}_p + V_p = T_p$ and $\mathrm{Fr}_p \circ V_p = p \langle p \rangle_{\mathrm{KS}}$
   ($\langle p \rangle_{\mathrm{KS}} = p^{k-2} \langle p \rangle$) force the quadratic identity
   $\mathrm{Fr}_p^2 - T_p \mathrm{Fr}_p + p^{k-1} \langle p \rangle = 0$ on $W_{k-2}$, which
   descends along $\pi_E$ to $\mathrm{Fr}_p^2 - a_p(f) \mathrm{Fr}_p + \chi_f(p) p^{k-1} = 0$,
   matching the reciprocal of `BettiModularRegulator.heckeEulerPoly f hk p`.
4. **Crystalline Filtered `φ`-Module $D_{\mathrm{cris}}(V_{f,\mathfrak{p}}^*)$ and Unramified
   Weil–Deligne Representation**: constructs the companion divided-Frobenius matrix
   $U = \bigl(\begin{smallmatrix} a_p & -\chi_p \\ 1 & 0 \end{smallmatrix}\bigr)$ and Frobenius
   $M_{\mathrm{Fr}} = U \cdot \mathrm{diag}(1, p^{k-1})$, instantiating
   `FontaineLaffaille.FilteredPhiMod`, `FontaineLaffaille.StronglyDivisibleLattice` (with exact
   Mazur endpoint equality $t_N = t_H = k - 1$ and unconditional weak-admissibility filtration
   transversality $\mathrm{Fil}^{k-1} \cap L = 0$ for every 1D $\varphi$-stable line $L$), and the
   unramified `WeilDeligneRep.WDRep` ($N = 0$) with matching characteristic polynomial.

## Main definitions

* `hodgeTateWeightSpace`, `tateTwistAction`, `HasInfiniteOrder`, `SchollHodgeTateDecomp`,
  `canonicalSchollHodgeTateDecomp`.
* `DeligneCongruenceOp`, `kugaSatoFrobUnitMatrix`, `kugaSatoFrobMatrix`.
* `kugaSatoFilteredPhiMod`, `kugaSatoStronglyDivisibleLattice`, `unramifiedNormChar`,
  `kugaSatoUnramifiedWDRep`.

## Main results

* `hodgeTateWeightSpace_tateTwist_self`, `hodgeTateWeightSpace_tateTwist_eq_bot_of_ne`,
  `iSupIndep_hodgeTateWeightSpace`, `hasInfiniteOrder_of_natCast_image`,
  `finiteOrder_hodgeTateWeight_collision_counterexample`.
* `SchollHodgeTateDecomp.weightSpaceZeroEquiv`,
  `SchollHodgeTateDecomp.weightSpaceKSubOneEquiv`,
  `SchollHodgeTateDecomp.weightSpace_eq_bot_of_ne`,
  `SchollHodgeTateDecomp.isCompl_weightSpace_zero_kSubOne`,
  `SchollHodgeTateDecomp.hodgeTateWeights_nonvanishing`,
  `SchollHodgeTateDecomp.hodgeTate_matches_eichlerShimura_hodgeFiltration`,
  `piE_hodgeTate_weights_zero_kSubOne`.
* `DeligneCongruenceOp.frob_sq_sub_hecke_add_ksDiamond`,
  `DeligneCongruenceOp.frob_sq_sub_hecke_add_diamond`,
  `deligne_congruence_descends_via_piE`, `charpoly_kugaSatoFrobMatrix`,
  `kugaSatoFrobMatrix_reverse_eq_heckeEulerPoly`.
* `kugaSatoFilteredPhiMod_hodgeMult_and_range`,
  `kugaSatoFilteredPhiMod_fil_inter_line_eq_bot`,
  `kugaSatoStronglyDivisibleLattice_endpoint_eq`,
  `kugaSatoUnramifiedWDRep_monodromy_and_charpoly`.

## References

* G. Faltings, *$p$-adic Hodge theory*, J. Amer. Math. Soc. **1** (1988), 255–299.
* T. Tsuji, *$p$-adic étale cohomology and crystalline cohomology in the semi-stable reduction
  case*, Invent. Math. **137** (1999), 233–411.
* P. Deligne, *Formes modulaires et représentations $\ell$-adiques*, Sém. Bourbaki **355**,
  LNM **179**, Springer (1971), 139–172.
* A. J. Scholl, *Motives for modular forms*, Invent. Math. **100** (1990), 419–430, §1.
* K. Kato, *$p$-adic Hodge theory and values of zeta functions of modular forms*, Astérisque
  **295** (2004), 117–290, §§6 & 11.
-/

public noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix Polynomial
open PaperLib.GaloisRepresentation.ModularNewform
open PaperLib.NumberTheory.EulerSystems.Kato.BettiModularRegulator
open PaperLib.NumberTheory.GaloisDeformation.FontaineLaffaille
open PaperLib.NumberTheory.GaloisRepresentation.WeilDeligneRep
open scoped BigOperators NumberField Polynomial

namespace PaperLib.NumberTheory.EulerSystems.Kato.SchollMotiveCohomology

/-! ### 1. Hodge–Tate Weight Spaces and Distinct-Weight Linear Independence -/

section HodgeTateWeights

/-- The weight-`r` **Hodge–Tate weight space** of a linear representation `ρ : G →* GL_C(W)`
relative to the cyclotomic character `χ : G →* Cˣ`:
$W_{\mathrm{HT}, r} = \{w \in W \mid \forall g \in G,\; \rho(g) w = \chi(g)^{-r} w\}$.
Under this convention, the $n$-th Tate twist $U(n)$ (where $g$ acts by $\chi(g)^n$) has
Hodge–Tate weight $-n$. -/
@[expose] def hodgeTateWeightSpace {G C W : Type*} [Group G] [Field C] [AddCommGroup W]
    [Module C W] (ρ : G →* (W ≃ₗ[C] W)) (χ : G →* Cˣ) (r : ℤ) : Submodule C W where
  carrier := {w | ∀ g : G, ρ g w = ((χ g : C) ^ (-r)) • w}
  add_mem' {x y} hx hy g := by rw [map_add, hx g, hy g, smul_add]
  zero_mem' g := by rw [map_zero, smul_zero]
  smul_mem' c {x} hx g := by rw [map_smul, hx g, smul_comm]

theorem mem_hodgeTateWeightSpace_iff {G C W : Type*} [Group G] [Field C] [AddCommGroup W]
    [Module C W] {ρ : G →* (W ≃ₗ[C] W)} {χ : G →* Cˣ} {r : ℤ} {w : W} :
    w ∈ hodgeTateWeightSpace ρ χ r ↔ ∀ g : G, ρ g w = ((χ g : C) ^ (-r)) • w :=
  Iff.rfl

/-- The `n`-th **Tate twist representation** $U(n)$ where `g ∈ G` acts by scalar multiplication
by $\chi(g)^n$. -/
@[expose] def tateTwistAction {G C : Type*} [Group G] [Field C] (χ : G →* Cˣ) (n : ℤ)
    (U : Type*) [AddCommGroup U] [Module C U] : G →* (U ≃ₗ[C] U) where
  toFun g := LinearEquiv.smulOfUnit ((χ g) ^ n)
  map_one' := by ext u; simp [LinearEquiv.smulOfUnit]
  map_mul' g₁ g₂ := by
    ext u
    change ((χ (g₁ * g₂)) ^ n) • u = ((χ g₁) ^ n) • (((χ g₂) ^ n) • u)
    rw [map_mul, mul_zpow, Units.smul_def, Units.smul_def, Units.smul_def, Units.val_mul, smul_smul]

@[simp]
theorem tateTwistAction_apply {G C : Type*} [Group G] [Field C] (χ : G →* Cˣ) (n : ℤ)
    (U : Type*) [AddCommGroup U] [Module C U] (g : G) (u : U) :
    tateTwistAction χ n U g u = ((χ g : C) ^ n) • u := by
  simp [tateTwistAction, LinearEquiv.smulOfUnit, Units.smul_def]

/-- Predicate that `χ : G →* Cˣ` takes at least one infinite-order value in `Cˣ` (satisfied by the
$p$-adic cyclotomic character on `Gal(ℚ̄_p / ℚ_p)` and `Gal(ℚ̄ / ℚ)`). -/
@[expose] def HasInfiniteOrder {G C : Type*} [Group G] [Field C] (χ : G →* Cˣ) : Prop :=
  ∃ g : G, ∀ m : ℕ, 1 ≤ m → (χ g : C) ^ m ≠ 1

/-- Distinct integer powers of an infinite-order element `u : Cˣ` are distinct in `C`. -/
theorem zpow_ne_of_infiniteOrder {C : Type*} [Field C] {u : Cˣ}
    (hu : ∀ m : ℕ, 1 ≤ m → (u : C) ^ m ≠ 1) {a b : ℤ} (hab : a ≠ b) :
    (u : C) ^ a ≠ (u : C) ^ b := by
  intro heq
  have h1 : (u : C) ^ (a - b) = 1 := by
    rw [zpow_sub₀ u.ne_zero, heq, div_self (zpow_ne_zero b u.ne_zero)]
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · have hpos : (u : C) ^ (b - a) = 1 := by
      rw [show b - a = -(a - b) by ring, _root_.zpow_neg, h1, inv_one]
    have hm : 1 ≤ (b - a).toNat := by omega
    have hpow : (u : C) ^ (b - a).toNat = 1 := by
      have hc : ((b - a).toNat : ℤ) = b - a := by omega
      rwa [← zpow_natCast, hc]
    exact hu (b - a).toNat hm hpow
  · have hm : 1 ≤ (a - b).toNat := by omega
    have hpow : (u : C) ^ (a - b).toNat = 1 := by
      have hc : ((a - b).toNat : ℤ) = a - b := by omega
      rwa [← zpow_natCast, hc]
    exact hu (a - b).toNat hm hpow

/-- In characteristic `0`, any character taking an integer value `q ≥ 2` (or `q⁻¹`) has infinite
order. -/
theorem hasInfiniteOrder_of_natCast_image {G C : Type*} [Group G] [Field C] [CharZero C]
    {χ : G →* Cˣ} {g : G} {q : ℕ} (hq : 2 ≤ q) (hg : (χ g : C) = (q : C)) :
    HasInfiniteOrder χ := by
  refine ⟨g, fun m hm hpow ↦ ?_⟩
  rw [hg] at hpow
  have hqpow : q ^ m = 1 := Nat.cast_inj.mp (by simpa [Nat.cast_pow] using hpow :
    ((q ^ m : ℕ) : C) = ((1 : ℕ) : C))
  have hge : 2 ≤ q ^ m := le_trans hq (by simpa using Nat.pow_le_pow_right (by omega) hm)
  omega

/-- Every Tate twist $U(n)$ is supported entirely in Hodge–Tate weight `-n`. -/
@[simp]
theorem hodgeTateWeightSpace_tateTwist_self {G C U : Type*} [Group G] [Field C]
    [AddCommGroup U] [Module C U] (χ : G →* Cˣ) (n : ℤ) :
    hodgeTateWeightSpace (tateTwistAction χ n U) χ (-n) = ⊤ := by
  rw [eq_top_iff]; intro u _ g
  simp [tateTwistAction_apply]

/-- Under `HasInfiniteOrder χ`, the Tate twist $U(n)$ has zero Hodge–Tate weight space at every
weight `r ≠ -n`. -/
theorem hodgeTateWeightSpace_tateTwist_eq_bot_of_ne {G C U : Type*} [Group G] [Field C]
    [AddCommGroup U] [Module C U] {χ : G →* Cˣ} (hInf : HasInfiniteOrder χ) (n : ℤ) {r : ℤ}
    (hr : r ≠ -n) :
    hodgeTateWeightSpace (tateTwistAction χ n U) χ r = ⊥ := by
  obtain ⟨g, hg⟩ := hInf
  rw [eq_bot_iff]; intro u hu
  rw [Submodule.mem_bot]
  have hgu := hu g
  rw [tateTwistAction_apply] at hgu
  have hsub : ((χ g : C) ^ n - (χ g : C) ^ (-r)) • u = 0 := by
    rw [sub_smul, hgu, sub_self]
  have hne : (χ g : C) ^ n - (χ g : C) ^ (-r) ≠ 0 :=
    sub_ne_zero.mpr (zpow_ne_of_infiniteOrder hg (by omega))
  exact (smul_eq_zero.mp hsub).resolve_left hne

/-- **Linear Independence of Distinct Hodge–Tate Weight Spaces**: whenever `χ` has infinite order,
the family `{hodgeTateWeightSpace ρ χ r}_{r : ℤ}` is `iSupIndep` (forms an internal direct sum).
-/
theorem iSupIndep_hodgeTateWeightSpace {G C W : Type*} [Group G] [Field C]
    [AddCommGroup W] [Module C W] (ρ : G →* (W ≃ₗ[C] W)) {χ : G →* Cˣ}
    (hInf : HasInfiniteOrder χ) :
    iSupIndep (hodgeTateWeightSpace ρ χ) := by
  obtain ⟨g₀, hg₀⟩ := hInf
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s v hv hsum i hi
  classical
  have haux : ∀ (n : ℕ) (t : Finset ℤ) (w : ℤ → W), t.card = n →
      (∀ j ∈ t, w j ∈ hodgeTateWeightSpace ρ χ j) → ∑ j ∈ t, w j = 0 →
      ∀ j ∈ t, w j = 0 := by
    intro n
    induction n with
    | zero =>
      intro t _ hcard _ _ j hj
      exact absurd (Finset.card_eq_zero.mp hcard ▸ hj) (Finset.notMem_empty j)
    | succ n ih =>
      intro t w hcard hw htot j hj
      let t' := t.erase j
      have hcard' : t'.card = n := by rw [Finset.card_erase_of_mem hj, hcard]; omega
      let c : ℤ → C := fun k ↦ (χ g₀ : C) ^ (-k) - (χ g₀ : C) ^ (-j)
      have htot' : ∑ k ∈ t', c k • w k = 0 := by
        have h1 : ρ g₀ (∑ k ∈ t, w k) = 0 := by rw [htot, map_zero]
        rw [map_sum] at h1
        have h2 : ∑ k ∈ t, ((χ g₀ : C) ^ (-k)) • w k = 0 := by
          simpa [Finset.sum_congr rfl fun k hk ↦ hw k hk g₀] using h1
        have h3 : ∑ k ∈ t, ((χ g₀ : C) ^ (-j)) • w k = 0 := by
          rw [← Finset.smul_sum, htot, smul_zero]
        have hdiff : ∑ k ∈ t, c k • w k = 0 := by
          calc ∑ k ∈ t, c k • w k
              = ∑ k ∈ t, (((χ g₀ : C) ^ (-k)) • w k - ((χ g₀ : C) ^ (-j)) • w k) :=
                Finset.sum_congr rfl fun k _ ↦ sub_smul _ _ _
            _ = (∑ k ∈ t, ((χ g₀ : C) ^ (-k)) • w k) - (∑ k ∈ t, ((χ g₀ : C) ^ (-j)) • w k) :=
                Finset.sum_sub_distrib _ _
            _ = 0 := by rw [h2, h3, sub_zero]
        rw [← Finset.add_sum_erase t (fun k ↦ c k • w k) hj] at hdiff
        have hcj : c j = 0 := sub_self _
        simpa [hcj] using hdiff
      have hw' : ∀ k ∈ t', c k • w k ∈ hodgeTateWeightSpace ρ χ k := fun k hk ↦
        Submodule.smul_mem _ _ (hw k (Finset.mem_of_mem_erase hk))
      have hzero' : ∀ k ∈ t', w k = 0 := fun k hk ↦ by
        have hck : c k • w k = 0 := ih t' (fun r ↦ c r • w r) hcard' hw' htot' k hk
        have hne : c k ≠ 0 :=
          sub_ne_zero.mpr (zpow_ne_of_infiniteOrder hg₀ (by
            have hkj := Finset.ne_of_mem_erase hk; omega))
        exact (smul_eq_zero.mp hck).resolve_left hne
      rw [← Finset.add_sum_erase t w hj] at htot
      have hsum' : ∑ k ∈ t', w k = 0 := Finset.sum_eq_zero hzero'
      simpa [t', hsum'] using htot
  exact haux s.card s v rfl hv hsum i hi

/-- Equivariant linear maps preserve every Hodge–Tate weight space. -/
theorem hodgeTateWeightSpace_map_le {G C W₁ W₂ : Type*} [Group G] [Field C]
    [AddCommGroup W₁] [Module C W₁] [AddCommGroup W₂] [Module C W₂]
    {ρ₁ : G →* (W₁ ≃ₗ[C] W₁)} {ρ₂ : G →* (W₂ ≃ₗ[C] W₂)} {χ : G →* Cˣ}
    (φ : W₁ →ₗ[C] W₂) (hφ : ∀ g w, φ (ρ₁ g w) = ρ₂ g (φ w)) (r : ℤ) :
    Submodule.map φ (hodgeTateWeightSpace ρ₁ χ r) ≤ hodgeTateWeightSpace ρ₂ χ r := by
  rintro _ ⟨w, hw, rfl⟩ g
  rw [← hφ g w, hw g, map_smul]

/-- Equivariant linear equivalences induce `C`-linear equivalences on every Hodge–Tate weight space.
-/
@[expose] def hodgeTateWeightSpaceEquiv {G C W₁ W₂ : Type*} [Group G] [Field C]
    [AddCommGroup W₁] [Module C W₁] [AddCommGroup W₂] [Module C W₂]
    {ρ₁ : G →* (W₁ ≃ₗ[C] W₁)} {ρ₂ : G →* (W₂ ≃ₗ[C] W₂)} {χ : G →* Cˣ}
    (e : W₁ ≃ₗ[C] W₂) (he : ∀ g w, e (ρ₁ g w) = ρ₂ g (e w)) (r : ℤ) :
    hodgeTateWeightSpace ρ₁ χ r ≃ₗ[C] hodgeTateWeightSpace ρ₂ χ r :=
  e.submoduleMap (hodgeTateWeightSpace ρ₁ χ r) ≪≫ₗ LinearEquiv.ofEq _ _ (by
    apply le_antisymm
    · exact hodgeTateWeightSpace_map_le e.toLinearMap he r
    · intro y hy
      refine ⟨e.symm y, fun g ↦ ?_, e.apply_symm_apply y⟩
      apply e.injective
      rw [he g, e.apply_symm_apply, hy g, map_smul, e.apply_symm_apply])

/-- **Sharp Counterexample (Finite-Order Character Weight Collision)**: for the order-`2`
sign character `ℤˣ →* ℚˣ`, distinct weights `0` and `2` collide (`W_0 = W_2 = ⊤`). -/
theorem finiteOrder_hodgeTateWeight_collision_counterexample :
    let χ : ℤˣ →* ℚˣ := Units.map (Int.castRingHom ℚ).toMonoidHom
    ¬ HasInfiniteOrder χ ∧
    hodgeTateWeightSpace (tateTwistAction χ 0 ℚ) χ 0 =
      hodgeTateWeightSpace (tateTwistAction χ 0 ℚ) χ 2 := by
  intro χ
  have hsq : ∀ g : ℤˣ, (χ g : ℚ) ^ 2 = 1 := fun g ↦ by
    rcases Int.units_eq_one_or g with rfl | rfl <;> norm_num [χ]
  refine ⟨fun ⟨g, hg⟩ ↦ hg 2 (by decide) (hsq g), ?_⟩
  have htop0 : hodgeTateWeightSpace (tateTwistAction χ 0 ℚ) χ 0 = ⊤ := by
    simpa using hodgeTateWeightSpace_tateTwist_self (U := ℚ) χ 0
  rw [htop0, eq_comm, eq_top_iff]
  intro q _ g
  rw [tateTwistAction_apply, zpow_zero, one_smul, show (-2 : ℤ) = -(2 : ℕ) by rfl, _root_.zpow_neg,
    zpow_natCast, hsq g, inv_one, one_smul]

end HodgeTateWeights

/-! ### 2. Faltings–Tsuji Hodge–Tate Decomposition on the Scholl Motive -/

section SchollHodgeTate

/-- **Faltings–Tsuji Hodge–Tate Decomposition on the Scholl Motive**: encodes the canonical
$G$-equivariant isomorphism
$\varepsilon_{k-2} H^{k-1}_{\text{ét}}(W_{k-2}, \mathbb{Q}_p) \otimes_{\mathbb{Q}_p} \mathbb{C}_p
\cong S_k(\Gamma_1(L))_{\mathbb{C}_p}(0) \oplus \overline{S_k(\Gamma_1(L))}_{\mathbb{C}_p}(1-k)$
for weight `k ≥ 2` over a field `C` with cyclotomic character `χ : G →* Cˣ`. -/
structure SchollHodgeTateDecomp (C : Type*) [Field C] {G : Type*} [Group G] (χ : G →* Cˣ) (k : ℕ)
    (M S Sbar : Type*)
    [AddCommGroup M] [Module C M]
    [AddCommGroup S] [Module C S]
    [AddCommGroup Sbar] [Module C Sbar] where
  /-- Modular weight `k ≥ 2`. -/
  weight_ge_two : 2 ≤ k
  /-- Semilinear/linear `G`-action on the $\mathbb{C}_p$-base-changed Scholl motive `M`. -/
  galAction : G →* (M ≃ₗ[C] M)
  /-- The Faltings–Tsuji comparison isomorphism $M \simeq_C S \times \overline{S}$. -/
  htIso : M ≃ₗ[C] (S × Sbar)
  /-- Exact Galois equivariance with Tate twists $S(0) \oplus \overline{S}(1 - k)$. -/
  htIso_equivariant : ∀ (g : G) (m : M),
    htIso (galAction g m) =
      (tateTwistAction χ 0 S g (htIso m).1,
       tateTwistAction χ (1 - (k : ℤ)) Sbar g (htIso m).2)

namespace SchollHodgeTateDecomp

/-- Direct-sum Tate twist action $S(0) \oplus \overline{S}(1 - k)$ on `S × Sbar`. -/
@[expose] def targetAction {C : Type*} [Field C] {G : Type*} [Group G] (χ : G →* Cˣ) (k : ℕ)
    (S Sbar : Type*) [AddCommGroup S] [Module C S] [AddCommGroup Sbar] [Module C Sbar] :
    G →* ((S × Sbar) ≃ₗ[C] (S × Sbar)) where
  toFun g := (tateTwistAction χ 0 S g).prodCongr (tateTwistAction χ (1 - (k : ℤ)) Sbar g)
  map_one' := by ext ⟨x, y⟩ <;> simp
  map_mul' g₁ g₂ := by ext ⟨x, y⟩ <;> simp

@[simp]
theorem targetAction_apply {C : Type*} [Field C] {G : Type*} [Group G] (χ : G →* Cˣ) (k : ℕ)
    (S Sbar : Type*) [AddCommGroup S] [Module C S] [AddCommGroup Sbar] [Module C Sbar]
    (g : G) (x : S) (y : Sbar) :
    targetAction (C := C) χ k S Sbar g (x, y) =
      (x, ((χ g : C) ^ (1 - (k : ℤ))) • y) := by
  simp [targetAction, tateTwistAction_apply]

section DecompAPI

variable {C : Type*} [Field C] {G : Type*} [Group G] {χ : G →* Cˣ} {k : ℕ}
  {M S Sbar : Type*} [AddCommGroup M] [Module C M]
  [AddCommGroup S] [Module C S] [AddCommGroup Sbar] [Module C Sbar]

theorem htIso_intertwines (D : SchollHodgeTateDecomp C χ k M S Sbar) (g : G) (m : M) :
    D.htIso (D.galAction g m) = targetAction (C := C) χ k S Sbar g (D.htIso m) := by
  rcases h : D.htIso m with ⟨x, y⟩
  have h1 := D.htIso_equivariant g m
  rw [h] at h1
  simpa [targetAction, tateTwistAction_apply] using h1

/-- Weight-`0` Hodge–Tate subspace of `M` is canonically isomorphic to $S_k(\Gamma_1(L))_C$. -/
@[expose] def weightSpaceZeroEquiv (D : SchollHodgeTateDecomp C χ k M S Sbar)
    (hInf : HasInfiniteOrder χ) :
    hodgeTateWeightSpace D.galAction χ 0 ≃ₗ[C] S := by
  have hk : (k : ℤ) - 1 ≠ 0 := by have := D.weight_ge_two; omega
  let e1 := hodgeTateWeightSpaceEquiv (χ := χ) D.htIso D.htIso_intertwines 0
  let e2 : hodgeTateWeightSpace (targetAction (C := C) χ k S Sbar) χ 0 ≃ₗ[C] S :=
    LinearEquiv.ofLinearMap
      ((LinearMap.fst C S Sbar).comp (Submodule.subtype _))
      (LinearMap.codRestrict _ (LinearMap.inl C S Sbar) fun x g ↦ by
        simp [targetAction_apply])
      (by ext x; rfl)
      (by
        apply LinearMap.ext; rintro ⟨⟨x, y⟩, hxy⟩; apply Subtype.ext
        have hy0 : y = 0 := by
          have hy : y ∈ hodgeTateWeightSpace (tateTwistAction χ (1 - (k : ℤ)) Sbar) χ 0 :=
            fun g ↦ by
              have hg := congrArg Prod.snd (hxy g)
              simpa [targetAction_apply, tateTwistAction_apply] using hg
          rw [hodgeTateWeightSpace_tateTwist_eq_bot_of_ne hInf (1 - (k : ℤ))
            (by omega : (0 : ℤ) ≠ -(1 - (k : ℤ))), Submodule.mem_bot] at hy
          exact hy
        exact Prod.ext rfl hy0.symm)
  exact e1.trans e2

/-- Weight-`(k - 1)` Hodge–Tate subspace of `M` is canonically isomorphic to
$\overline{S_k(\Gamma_1(L))}_C$. -/
@[expose] def weightSpaceKSubOneEquiv (D : SchollHodgeTateDecomp C χ k M S Sbar)
    (hInf : HasInfiniteOrder χ) :
    hodgeTateWeightSpace D.galAction χ ((k : ℤ) - 1) ≃ₗ[C] Sbar := by
  have hk : (k : ℤ) - 1 ≠ 0 := by have := D.weight_ge_two; omega
  let e1 := hodgeTateWeightSpaceEquiv (χ := χ) D.htIso D.htIso_intertwines ((k : ℤ) - 1)
  let e2 : hodgeTateWeightSpace (targetAction (C := C) χ k S Sbar) χ ((k : ℤ) - 1) ≃ₗ[C] Sbar :=
    LinearEquiv.ofLinearMap
      ((LinearMap.snd C S Sbar).comp (Submodule.subtype _))
      (LinearMap.codRestrict _ (LinearMap.inr C S Sbar) fun y g ↦ by
        simp [targetAction_apply, show -((k : ℤ) - 1) = 1 - (k : ℤ) by ring])
      (by ext y; rfl)
      (by
        apply LinearMap.ext; rintro ⟨⟨x, y⟩, hxy⟩; apply Subtype.ext
        have hx0 : x = 0 := by
          have hx : x ∈ hodgeTateWeightSpace (tateTwistAction χ 0 S) χ ((k : ℤ) - 1) :=
            fun g ↦ by
              have hg := congrArg Prod.fst (hxy g)
              simpa [targetAction_apply, tateTwistAction_apply] using hg
          rw [hodgeTateWeightSpace_tateTwist_eq_bot_of_ne hInf 0 (by omega),
            Submodule.mem_bot] at hx
          exact hx
        exact Prod.ext hx0.symm rfl)
  exact e1.trans e2

/-- Every Hodge–Tate weight outside `{0, k - 1}` vanishes identically on the Scholl motive `M`. -/
theorem weightSpace_eq_bot_of_ne (D : SchollHodgeTateDecomp C χ k M S Sbar)
    (hInf : HasInfiniteOrder χ) {r : ℤ} (hr0 : r ≠ 0) (hrk : r ≠ (k : ℤ) - 1) :
    hodgeTateWeightSpace D.galAction χ r = ⊥ := by
  rw [eq_bot_iff]; intro m hm; rw [Submodule.mem_bot]
  apply D.htIso.injective; rw [map_zero]
  rcases h : D.htIso m with ⟨x, y⟩
  have hxy : (x, y) ∈ hodgeTateWeightSpace (targetAction (C := C) χ k S Sbar) χ r := fun g ↦ by
    have := congrArg D.htIso (hm g)
    rw [D.htIso_intertwines, map_smul, h] at this; exact this
  have hx : x ∈ hodgeTateWeightSpace (tateTwistAction χ 0 S) χ r := fun g ↦ by
    simpa [targetAction_apply, tateTwistAction_apply] using congrArg Prod.fst (hxy g)
  have hy : y ∈ hodgeTateWeightSpace (tateTwistAction χ (1 - (k : ℤ)) Sbar) χ r := fun g ↦ by
    simpa [targetAction_apply, tateTwistAction_apply] using congrArg Prod.snd (hxy g)
  rw [hodgeTateWeightSpace_tateTwist_eq_bot_of_ne hInf 0 (by omega), Submodule.mem_bot] at hx
  rw [hodgeTateWeightSpace_tateTwist_eq_bot_of_ne hInf (1 - (k : ℤ)) (by omega),
    Submodule.mem_bot] at hy
  exact Prod.ext hx hy

/-- **Direct-Sum Hodge–Tate Splitting**: $M = M_{\mathrm{HT}, 0} \oplus M_{\mathrm{HT}, k - 1}$.
-/
theorem isCompl_weightSpace_zero_kSubOne (D : SchollHodgeTateDecomp C χ k M S Sbar)
    (hInf : HasInfiniteOrder χ) :
    IsCompl (hodgeTateWeightSpace D.galAction χ 0)
      (hodgeTateWeightSpace D.galAction χ ((k : ℤ) - 1)) := by
  have hk := D.weight_ge_two
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  constructor
  · rw [eq_bot_iff]; intro m ⟨h0, hk1⟩; rw [Submodule.mem_bot]
    obtain ⟨g, hg⟩ := hInf
    have h1 := (h0 g).symm.trans (hk1 g)
    have hsub : ((χ g : C) ^ (-(0 : ℤ)) - (χ g : C) ^ (-((k : ℤ) - 1))) • m = 0 := by
      rw [sub_smul, h1, sub_self]
    have hne : (χ g : C) ^ (-(0 : ℤ)) - (χ g : C) ^ (-((k : ℤ) - 1)) ≠ 0 :=
      sub_ne_zero.mpr (zpow_ne_of_infiniteOrder hg (by omega))
    exact (smul_eq_zero.mp hsub).resolve_left hne
  · rw [eq_top_iff]; intro m _
    let m0 : M := D.htIso.symm ((D.htIso m).1, 0)
    let m1 : M := D.htIso.symm (0, (D.htIso m).2)
    have hm0 : m0 ∈ hodgeTateWeightSpace D.galAction χ 0 := fun g ↦ by
      apply D.htIso.injective
      rw [D.htIso_intertwines, map_smul, D.htIso.apply_symm_apply]
      simp [targetAction_apply]
    have hm1 : m1 ∈ hodgeTateWeightSpace D.galAction χ ((k : ℤ) - 1) := fun g ↦ by
      apply D.htIso.injective
      rw [D.htIso_intertwines, map_smul, D.htIso.apply_symm_apply]
      simp [targetAction_apply, show -((k : ℤ) - 1) = 1 - (k : ℤ) by ring]
    have hsum : m = m0 + m1 := by
      apply D.htIso.injective
      rw [map_add, D.htIso.apply_symm_apply, D.htIso.apply_symm_apply]
      exact Prod.ext (by simp) (by simp)
    rw [hsum]; exact Submodule.add_mem_sup hm0 hm1

theorem finrank_weightSpace_zero (D : SchollHodgeTateDecomp C χ k M S Sbar)
    (hInf : HasInfiniteOrder χ) :
    Module.finrank C (hodgeTateWeightSpace D.galAction χ 0) = Module.finrank C S :=
  (D.weightSpaceZeroEquiv hInf).finrank_eq

theorem finrank_weightSpace_kSubOne (D : SchollHodgeTateDecomp C χ k M S Sbar)
    (hInf : HasInfiniteOrder χ) :
    Module.finrank C (hodgeTateWeightSpace D.galAction χ ((k : ℤ) - 1)) = Module.finrank C Sbar :=
  (D.weightSpaceKSubOneEquiv hInf).finrank_eq

/-- **Non-Vanishing Hodge–Tate Weights `{0, k - 1}`**: whenever both $S$ and $\overline{S}$ are
nonzero (e.g. any newform $f \in S_k^{\mathrm{new}}(\Gamma_1(N))$), the Hodge–Tate weights of `M`
are strictly `{0, k - 1}` with non-vanishing weight spaces and zero multiplicity outside. -/
theorem hodgeTateWeights_nonvanishing (D : SchollHodgeTateDecomp C χ k M S Sbar)
    (hInf : HasInfiniteOrder χ) (hS : 0 < Module.finrank C S) (hSbar : 0 < Module.finrank C Sbar) :
    0 < Module.finrank C (hodgeTateWeightSpace D.galAction χ 0) ∧
    0 < Module.finrank C (hodgeTateWeightSpace D.galAction χ ((k : ℤ) - 1)) ∧
    (0 : ℤ) ≠ (k : ℤ) - 1 ∧
    ∀ r : ℤ, r ≠ 0 → r ≠ (k : ℤ) - 1 → hodgeTateWeightSpace D.galAction χ r = ⊥ :=
  ⟨by rwa [D.finrank_weightSpace_zero hInf],
   by rwa [D.finrank_weightSpace_kSubOne hInf],
   by have := D.weight_ge_two; omega,
   fun _ hr0 hrk ↦ D.weightSpace_eq_bot_of_ne hInf hr0 hrk⟩

/-- **Exact Agreement Between Faltings–Tsuji Hodge–Tate Weights and Eichler–Shimura Hodge
Filtration**: when $\dim_C S = \dim_C \overline{S}$ (as holds for $S_k(\Gamma_1(L))$ and
$\overline{S_k(\Gamma_1(L))}$), for every $r \in \mathbb{Z}$ the dimension of the Hodge–Tate
weight-$r$ space equals `E.hodgeFiltration.hodgeMult r`. -/
theorem hodgeTate_matches_eichlerShimura_hodgeFiltration
    (D : SchollHodgeTateDecomp C χ k M S Sbar) (hInf : HasInfiniteOrder χ)
    {Hdr : Type*} [AddCommGroup Hdr] [Module C Hdr] [FiniteDimensional C Hdr]
    (E : EichlerShimuraHodgeSeq C k S Hdr Sbar) (heq : Module.finrank C S = Module.finrank C Sbar)
    (r : ℤ) :
    Module.finrank C (hodgeTateWeightSpace D.galAction χ r) = E.hodgeFiltration.hodgeMult r := by
  by_cases hr0 : r = 0
  · subst hr0; rw [D.finrank_weightSpace_zero hInf, E.hodgeMult_zero, heq]
  · by_cases hrk : r = (k : ℤ) - 1
    · subst hrk; rw [D.finrank_weightSpace_kSubOne hInf, E.hodgeMult_kSubOne, heq]
    · rw [D.weightSpace_eq_bot_of_ne hInf hr0 hrk, E.hodgeMult_eq_zero_of_ne hr0 hrk, finrank_bot]

end DecompAPI

end SchollHodgeTateDecomp

/-- Canonical Faltings–Tsuji Hodge–Tate decomposition on `S × Sbar` for any `k ≥ 2`. -/
@[expose] def canonicalSchollHodgeTateDecomp (C : Type*) [Field C] {G : Type*} [Group G]
    (χ : G →* Cˣ) {k : ℕ} (hk : 2 ≤ k) (S Sbar : Type*)
    [AddCommGroup S] [Module C S] [AddCommGroup Sbar] [Module C Sbar] :
    SchollHodgeTateDecomp C χ k (S × Sbar) S Sbar where
  weight_ge_two := hk
  galAction := SchollHodgeTateDecomp.targetAction (C := C) χ k S Sbar
  htIso := LinearEquiv.refl C (S × Sbar)
  htIso_equivariant g m := by
    rcases m with ⟨x, y⟩; simp [SchollHodgeTateDecomp.targetAction_apply, tateTwistAction_apply]

/-- **Explicit Non-Vanishing Hodge–Tate Weights `{0, k - 1}` on the 2-Dimensional Quotient
$\pi_E$**: given a $G$-equivariant surjective quotient $\pi_E : M \twoheadrightarrow V$ with
$\dim_C V = 2$ from a `SchollHodgeTateDecomp` whose images of $M_{\mathrm{HT}, 0}$ and
$M_{\mathrm{HT}, k - 1}$ are both nonzero, $V$ splits as $V_{\mathrm{HT}, 0} \oplus
V_{\mathrm{HT}, k - 1}$ with $\dim V_{\mathrm{HT}, 0} = \dim V_{\mathrm{HT}, k - 1} = 1$ and
$V_{\mathrm{HT}, r} = \bot$ for all $r \notin \{0, k - 1\}$. -/
theorem piE_hodgeTate_weights_zero_kSubOne {C : Type*} [Field C] {G : Type*} [Group G]
    {χ : G →* Cˣ} {k : ℕ} {M S Sbar V : Type*}
    [AddCommGroup M] [Module C M] [AddCommGroup S] [Module C S]
    [AddCommGroup Sbar] [Module C Sbar] [AddCommGroup V] [Module C V] [FiniteDimensional C V]
    (D : SchollHodgeTateDecomp C χ k M S Sbar) (hInf : HasInfiniteOrder χ)
    (ρV : G →* (V ≃ₗ[C] V)) (π : M →ₗ[C] V)
    (hπ_surj : Function.Surjective π) (hπ_eq : ∀ g m, π (D.galAction g m) = ρV g (π m))
    (hdimV : Module.finrank C V = 2)
    (h0_ne : ∃ m ∈ hodgeTateWeightSpace D.galAction χ 0, π m ≠ 0)
    (hk_ne : ∃ m ∈ hodgeTateWeightSpace D.galAction χ ((k : ℤ) - 1), π m ≠ 0) :
    Module.finrank C (hodgeTateWeightSpace ρV χ 0) = 1 ∧
    Module.finrank C (hodgeTateWeightSpace ρV χ ((k : ℤ) - 1)) = 1 ∧
    IsCompl (hodgeTateWeightSpace ρV χ 0) (hodgeTateWeightSpace ρV χ ((k : ℤ) - 1)) ∧
    ∀ r : ℤ, r ≠ 0 → r ≠ (k : ℤ) - 1 → hodgeTateWeightSpace ρV χ r = ⊥ := by
  have hk2 := D.weight_ge_two
  let W0 := hodgeTateWeightSpace ρV χ 0
  let Wk := hodgeTateWeightSpace ρV χ ((k : ℤ) - 1)
  have hdisj : Disjoint W0 Wk := by
    rw [disjoint_iff, eq_bot_iff]; intro v ⟨h0, hk1⟩; rw [Submodule.mem_bot]
    obtain ⟨g, hg⟩ := hInf
    have hsub : ((χ g : C) ^ (-(0 : ℤ)) - (χ g : C) ^ (-((k : ℤ) - 1))) • v = 0 := by
      rw [sub_smul, (h0 g).symm.trans (hk1 g), sub_self]
    exact (smul_eq_zero.mp hsub).resolve_left
      (sub_ne_zero.mpr (zpow_ne_of_infiniteOrder hg (by omega)))
  have hcodisj : Codisjoint W0 Wk := by
    rw [codisjoint_iff, eq_top_iff]; intro v _
    obtain ⟨m, rfl⟩ := hπ_surj v
    have hM := (D.isCompl_weightSpace_zero_kSubOne hInf).codisjoint
    rw [codisjoint_iff, eq_top_iff] at hM
    obtain ⟨m0, hm0, m1, hm1, hm_eq⟩ := Submodule.mem_sup.mp (hM (Submodule.mem_top : m ∈ ⊤))
    rw [← hm_eq, map_add]
    exact Submodule.add_mem_sup
      (hodgeTateWeightSpace_map_le π hπ_eq 0 ⟨m0, hm0, rfl⟩)
      (hodgeTateWeightSpace_map_le π hπ_eq ((k : ℤ) - 1) ⟨m1, hm1, rfl⟩)
  have hcompl : IsCompl W0 Wk := ⟨hdisj, hcodisj⟩
  have hsum_dim : Module.finrank C W0 + Module.finrank C Wk = 2 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq W0 Wk
    rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot, add_zero, hdimV] at h
    exact h.symm
  have hpos0 : 0 < Module.finrank C W0 := by
    obtain ⟨m, hm, hne⟩ := h0_ne
    have hmem : π m ∈ W0 := hodgeTateWeightSpace_map_le π hπ_eq 0 ⟨m, hm, rfl⟩
    exact Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨π m, hmem⟩, fun h0 ↦ hne (congrArg Subtype.val h0)⟩
  have hposk : 0 < Module.finrank C Wk := by
    obtain ⟨m, hm, hne⟩ := hk_ne
    have hmem : π m ∈ Wk := hodgeTateWeightSpace_map_le π hπ_eq ((k : ℤ) - 1) ⟨m, hm, rfl⟩
    exact Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨π m, hmem⟩, fun h0 ↦ hne (congrArg Subtype.val h0)⟩
  change Module.finrank C W0 = 1 ∧ Module.finrank C Wk = 1 ∧ IsCompl W0 Wk ∧ _
  refine ⟨by omega, by omega, hcompl, fun r hr0 hrk ↦ ?_⟩
  rw [eq_bot_iff]; intro v hv; rw [Submodule.mem_bot]
  have htop : v ∈ W0 ⊔ Wk := hcompl.sup_eq_top.symm ▸ Submodule.mem_top
  obtain ⟨v0, hv0, v1, hv1, hv_eq⟩ := Submodule.mem_sup.mp htop
  obtain ⟨g, hg⟩ := hInf
  -- Cancel v0 and v1 via `(ρV g - χ(g)^0)(ρV g - χ(g)^{1-k}) v = 0`:
  have hkill0 : ρV g v0 - ((χ g : C) ^ (-(0 : ℤ))) • v0 = 0 := by rw [hv0 g, sub_self]
  have hkill1 : ρV g v1 - ((χ g : C) ^ (-((k : ℤ) - 1))) • v1 = 0 := by rw [hv1 g, sub_self]
  have hstep : ρV g v - ((χ g : C) ^ (-(0 : ℤ))) • v =
      (((χ g : C) ^ (-((k : ℤ) - 1))) - ((χ g : C) ^ (-(0 : ℤ)))) • v1 := by
    rw [← hv_eq, map_add, smul_add, hv0 g, hv1 g, sub_smul]; abel
  have hstep' : ρV g v - ((χ g : C) ^ (-(0 : ℤ))) • v =
      (((χ g : C) ^ (-r)) - ((χ g : C) ^ (-(0 : ℤ)))) • v := by
    rw [hv g, sub_smul]
  have hstep2 : ρV g (ρV g v - ((χ g : C) ^ (-(0 : ℤ))) • v) -
      ((χ g : C) ^ (-((k : ℤ) - 1))) • (ρV g v - ((χ g : C) ^ (-(0 : ℤ))) • v) = 0 := by
    rw [hstep, map_smul, hv1 g, smul_comm, sub_self]
  rw [hstep', map_smul, hv g, smul_comm, ← sub_smul, smul_smul] at hstep2
  have hne1 : (χ g : C) ^ (-r) - (χ g : C) ^ (-((k : ℤ) - 1)) ≠ 0 :=
    sub_ne_zero.mpr (zpow_ne_of_infiniteOrder hg (by omega))
  have hne2 : (χ g : C) ^ (-r) - (χ g : C) ^ (-(0 : ℤ)) ≠ 0 :=
    sub_ne_zero.mpr (zpow_ne_of_infiniteOrder hg (by omega))
  exact (smul_eq_zero.mp hstep2).resolve_left (mul_ne_zero hne1 hne2)

end SchollHodgeTate

/-! ### 3. Deligne's Eichler–Shimura Congruence Relation on $W_{k-2}$ -/

section DeligneCongruence

/-- Operators carrying **Deligne's Eichler–Shimura congruence relation** at a good prime `p ∤ L`
on the Kuga–Sato cohomology space $H = \varepsilon_{k-2} H^{k-1}_{\text{ét}}(W_{k-2}, \mathbb{Q}_p)
\otimes E$: $\mathrm{Fr}_p + V_p = T_p$ and $\mathrm{Fr}_p \circ V_p = V_p \circ \mathrm{Fr}_p =
p \cdot \langle p \rangle_{\mathrm{KS}}$ with $\langle p \rangle_{\mathrm{KS}} =
p^{k-2} \langle p \rangle$. -/
structure DeligneCongruenceOp (E : Type*) [Field E] (p k : ℕ)
    (H : Type*) [AddCommGroup H] [Module E H] where
  /-- Modular weight `k ≥ 2`. -/
  weight_ge_two : 2 ≤ k
  /-- Geometric Frobenius correspondence $\mathrm{Fr}_p$ on $W_{k-2, \mathbb{F}_p}$. -/
  frob : Module.End E H
  /-- Verschiebung correspondence $V_p$ on $W_{k-2, \mathbb{F}_p}$. -/
  verschiebung : Module.End E H
  /-- Hecke correspondence $T_p$. -/
  heckeTp : Module.End E H
  /-- Classical diamond operator $\langle p \rangle$. -/
  diamondP : Module.End E H
  /-- Kuga–Sato diamond operator $\langle p \rangle_{\mathrm{KS}}$. -/
  ksDiamondP : Module.End E H
  /-- Exact fiber scaling $\langle p \rangle_{\mathrm{KS}} = p^{k - 2} \langle p \rangle$. -/
  ksDiamondP_eq : ksDiamondP = ((p : E) ^ (k - 2)) • diamondP
  /-- Eichler–Shimura congruence additive relation $\mathrm{Fr}_p + V_p = T_p$. -/
  frob_add_ver : frob + verschiebung = heckeTp
  /-- Multiplicative relation $\mathrm{Fr}_p \circ V_p = p \cdot \langle p \rangle_{\mathrm{KS}}$.
  -/
  frob_comp_ver : frob ∘ₗ verschiebung = (p : E) • ksDiamondP
  /-- Commuting multiplicative relation $V_p \circ \mathrm{Fr}_p =
  p \cdot \langle p \rangle_{\mathrm{KS}}$. -/
  ver_comp_frob : verschiebung ∘ₗ frob = (p : E) • ksDiamondP

namespace DeligneCongruenceOp

variable {E : Type*} [Field E] {p k : ℕ} {H : Type*} [AddCommGroup H] [Module E H]

/-- **Deligne's Quadratic Eichler–Shimura Congruence on $W_{k-2}$** (Kuga–Sato diamond form):
$\mathrm{Fr}_p^2 - T_p \circ \mathrm{Fr}_p + p \cdot \langle p \rangle_{\mathrm{KS}} = 0$. -/
theorem frob_sq_sub_hecke_add_ksDiamond (D : DeligneCongruenceOp E p k H) :
    D.frob ∘ₗ D.frob - D.heckeTp ∘ₗ D.frob + (p : E) • D.ksDiamondP = 0 := by
  rw [← D.frob_add_ver, LinearMap.add_comp, ← D.ver_comp_frob]
  abel

/-- **Deligne's Quadratic Eichler–Shimura Congruence on $W_{k-2}$** (classical diamond form):
$\mathrm{Fr}_p^2 - T_p \circ \mathrm{Fr}_p + p^{k-1} \cdot \langle p \rangle = 0$. -/
theorem frob_sq_sub_hecke_add_diamond (D : DeligneCongruenceOp E p k H) :
    D.frob ∘ₗ D.frob - D.heckeTp ∘ₗ D.frob + ((p : E) ^ (k - 1)) • D.diamondP = 0 := by
  have h := D.frob_sq_sub_hecke_add_ksDiamond
  rw [D.ksDiamondP_eq, smul_smul, ← pow_succ', show (k - 2) + 1 = k - 1 by
    have := D.weight_ge_two; omega] at h
  exact h

/-- Commutativity of Frobenius with Hecke $T_p$:
$\mathrm{Fr}_p \circ T_p = T_p \circ \mathrm{Fr}_p$. -/
theorem frob_comp_heckeTp (D : DeligneCongruenceOp E p k H) :
    D.frob ∘ₗ D.heckeTp = D.heckeTp ∘ₗ D.frob := by
  rw [← D.frob_add_ver, LinearMap.comp_add, LinearMap.add_comp, D.frob_comp_ver, D.ver_comp_frob]

end DeligneCongruenceOp

/-- **Descent of Deligne's Congruence Relation along the 2-Dimensional $f$-Isotypic Quotient
$\pi_E$**: whenever $\mathrm{Fr}_p$ descends along `Q.piE` to `frobV : Module.End E V`, `frobV`
satisfies the exact Hecke–Euler quadratic polynomial
$\mathrm{frob}_V^2 - a_p(f) \cdot \mathrm{frob}_V + (\chi_f(p) p^{k-1}) \cdot \mathrm{id}_V = 0$.
-/
theorem deligne_congruence_descends_via_piE {E : Type*} [Field E] {L p k : ℕ}
    (hp : p.Prime) (hpL : ¬ (p ∣ L))
    {HEt V : Type*} [AddCommGroup HEt] [Module E HEt] [AddCommGroup V] [Module E V]
    (Q : NewformIsotypicQuotient E L k HEt V) (D : DeligneCongruenceOp E p k HEt)
    (hTp : D.heckeTp = Q.heckeOp p hp hpL)
    (hDiam : D.diamondP = Q.diamondOp p (hp.coprime_iff_not_dvd.mpr hpL))
    (frobV : Module.End E V) (hfrob : Q.piE ∘ₗ D.frob = frobV ∘ₗ Q.piE) :
    frobV ∘ₗ frobV - Q.heckeVal p hp hpL • frobV +
      (Q.charVal p (hp.coprime_iff_not_dvd.mpr hpL) * (p : E) ^ (k - 1)) • LinearMap.id = 0 := by
  apply LinearMap.ext; intro v
  obtain ⟨x, rfl⟩ := Q.piE_surjective v
  have hrel : D.frob (D.frob x) - D.heckeTp (D.frob x) + ((p : E) ^ (k - 1)) • D.diamondP x = 0 :=
    LinearMap.congr_fun D.frob_sq_sub_hecke_add_diamond x
  have hpi := congrArg Q.piE hrel
  rw [map_zero, map_add, map_sub, map_smul] at hpi
  have hf1 : ∀ y : HEt, Q.piE (D.frob y) = frobV (Q.piE y) := LinearMap.congr_fun hfrob
  have hT1 : ∀ y : HEt, Q.piE (D.heckeTp y) = Q.heckeVal p hp hpL • Q.piE y := by
    intro y; rw [hTp]; exact LinearMap.congr_fun (Q.piE_hecke p hp hpL) y
  have hD1 : Q.piE (D.diamondP x) = Q.charVal p (hp.coprime_iff_not_dvd.mpr hpL) • Q.piE x := by
    rw [hDiam]; exact LinearMap.congr_fun (Q.piE_diamond p (hp.coprime_iff_not_dvd.mpr hpL)) x
  rw [hf1, hf1, hT1, hf1, hD1, smul_smul, mul_comm ((p : E) ^ (k - 1))] at hpi
  simpa only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.id_apply, LinearMap.zero_apply] using hpi

/-- Companion divided-Frobenius matrix $U = \begin{pmatrix} a_p & -\chi_p \\ 1 & 0 \end{pmatrix}$
over any commutative ring `R`. -/
@[expose] def kugaSatoFrobUnitMatrix (R : Type*) [CommRing R] (a_p χ_p : R) :
    Matrix (Fin 2) (Fin 2) R :=
  !![a_p, -χ_p; 1, 0]

/-- Companion Frobenius matrix
$M_{\mathrm{Fr}} = \begin{pmatrix} a_p & -\chi_p p^{k-1} \\ 1 & 0 \end{pmatrix}$ over `R`. -/
@[expose] def kugaSatoFrobMatrix (R : Type*) [CommRing R] (p k : ℕ) (a_p χ_p : R) :
    Matrix (Fin 2) (Fin 2) R :=
  !![a_p, -χ_p * (p : R) ^ (k - 1); 1, 0]

@[simp]
theorem det_kugaSatoFrobUnitMatrix (R : Type*) [CommRing R] (a_p χ_p : R) :
    (kugaSatoFrobUnitMatrix R a_p χ_p).det = χ_p := by
  simp [kugaSatoFrobUnitMatrix, Matrix.det_fin_two]

@[simp]
theorem trace_kugaSatoFrobMatrix (R : Type*) [CommRing R] (p k : ℕ) (a_p χ_p : R) :
    (kugaSatoFrobMatrix R p k a_p χ_p).trace = a_p := by
  simp [kugaSatoFrobMatrix, Matrix.trace_fin_two]

@[simp]
theorem det_kugaSatoFrobMatrix (R : Type*) [CommRing R] (p k : ℕ) (a_p χ_p : R) :
    (kugaSatoFrobMatrix R p k a_p χ_p).det = χ_p * (p : R) ^ (k - 1) := by
  simp [kugaSatoFrobMatrix, Matrix.det_fin_two]

/-- Factorization $M_{\mathrm{Fr}} = U \cdot \mathrm{diag}(1, p^{k-1})$ connecting the companion
Frobenius matrix to `FontaineLaffaille.frobMatrixOf`. -/
theorem kugaSatoFrobMatrix_eq_mul_diagonal (R : Type*) [CommRing R] (p k : ℕ) (a_p χ_p : R) :
    kugaSatoFrobMatrix R p k a_p χ_p =
      kugaSatoFrobUnitMatrix R a_p χ_p * Matrix.diagonal ![(1 : R), (p : R) ^ (k - 1)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [kugaSatoFrobMatrix, kugaSatoFrobUnitMatrix, Matrix.mul_diagonal]

/-- Exact characteristic polynomial of `kugaSatoFrobMatrix`:
$\det(X I_2 - M_{\mathrm{Fr}}) = X^2 - a_p X + \chi_p p^{k-1}$. -/
theorem charpoly_kugaSatoFrobMatrix (R : Type*) [CommRing R] (p k : ℕ) (a_p χ_p : R) :
    (kugaSatoFrobMatrix R p k a_p χ_p).charpoly =
      X ^ 2 - C a_p * X + C (χ_p * (p : R) ^ (k - 1)) := by
  rw [Matrix.charpoly, Matrix.det_fin_two]
  simp only [Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0), kugaSatoFrobMatrix,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, map_zero, map_one, map_mul, map_neg, map_pow, map_natCast,
    sub_zero, neg_mul, sub_neg_eq_add]
  ring

/-- Cayley–Hamilton / Deligne congruence identity on `kugaSatoFrobMatrix`:
$M_{\mathrm{Fr}}^2 - a_p M_{\mathrm{Fr}} + \chi_p p^{k-1} I_2 = 0$. -/
theorem kugaSatoFrobMatrix_annihilated (R : Type*) [CommRing R] (p k : ℕ) (a_p χ_p : R) :
    kugaSatoFrobMatrix R p k a_p χ_p * kugaSatoFrobMatrix R p k a_p χ_p -
      a_p • kugaSatoFrobMatrix R p k a_p χ_p +
      (χ_p * (p : R) ^ (k - 1)) • (1 : Matrix (Fin 2) (Fin 2) R) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [kugaSatoFrobMatrix]

/-- **Exact Match with `BettiModularRegulator.heckeEulerPoly`**: for every cuspidal newform
`f : HeckeRing.GL2.Newform N (k : ℤ)` (`k ≥ 2`, `N ∣ L`, prime `p ∤ L`) and height-one prime `𝔭`,
the reciprocal Euler polynomial $1 - a_p(f) X + \chi_f(p) p^{k-1} X^2$ of
`kugaSatoFrobMatrix` equals the image of `heckeEulerPoly f hk p` in $K_{f,\mathfrak{p}}[X]$. -/
theorem kugaSatoFrobMatrix_reverse_eq_heckeEulerPoly {N L : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k) (hNL : N ∣ L)
    (𝔭 : HeightOneSpectrum (𝓞 (TauCeti.CoefficientField f)))
    {p : ℕ} (hp : p.Prime) (hpL : ¬ (p ∣ L)) :
    let _ : NumberField (TauCeti.CoefficientField f) :=
      TauCeti.numberField_CoefficientField f (by exact_mod_cast hk)
    let E := 𝔭.adicCompletion (TauCeti.CoefficientField f)
    let a_p := newformHeckeEigenval f hk 𝔭 p
    let χ_p : E :=
      newformLevelLChar f hk hNL 𝔭 (ZMod.unitOfCoprime p (hp.coprime_iff_not_dvd.mpr hpL))
    let M := kugaSatoFrobMatrix E p k a_p χ_p
    (1 - C M.trace * X + C M.det * X ^ 2) =
      (heckeEulerPoly f hk p hp (fun h ↦ hpL (dvd_trans h hNL))).map
        (algebraMap (TauCeti.CoefficientField f) E) := by
  intro _ E a_p χ_p M
  have hχ : χ_p = algebraMap (TauCeti.CoefficientField f) E
      (Matrix.GeneralLinearGroup.newformCharInt f
        (ZMod.unitOfCoprime p (hp.coprime_iff_not_dvd.mpr (fun h ↦ hpL (dvd_trans h hNL)))) :
        TauCeti.CoefficientField f) :=
    newformLevelLChar_unitOfCoprime_eq f hk hNL 𝔭 (hp.coprime_iff_not_dvd.mpr hpL)
  rw [show M.trace = a_p from trace_kugaSatoFrobMatrix E p k a_p χ_p,
    show M.det = χ_p * (p : E) ^ (k - 1) from det_kugaSatoFrobMatrix E p k a_p χ_p]
  change 1 - C a_p * X + C (χ_p * (p : E) ^ (k - 1)) * X ^ 2 =
    (1 - C (Matrix.GeneralLinearGroup.newformCoeffInt f hk p : TauCeti.CoefficientField f) * X +
      C ((Matrix.GeneralLinearGroup.newformCharInt f
        (ZMod.unitOfCoprime p (hp.coprime_iff_not_dvd.mpr (fun h ↦ hpL (dvd_trans h hNL)))) :
        TauCeti.CoefficientField f) *
        (p : TauCeti.CoefficientField f) ^ (k - 1)) * X ^ 2).map
      (algebraMap (TauCeti.CoefficientField f) E)
  have hap : a_p = algebraMap (TauCeti.CoefficientField f) E
      (Matrix.GeneralLinearGroup.newformCoeffInt f hk p : TauCeti.CoefficientField f) := rfl
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X, map_pow, map_natCast, map_mul,
    Polynomial.map_natCast, hχ, hap]

end DeligneCongruence

/-! ### 4. Crystalline Filtered `φ`-Module $D_{\mathrm{cris}}(V_{f,\mathfrak{p}}^*)$ and Unramified
Weil–Deligne Representation -/

section CrystallineFilteredPhiAndWD

/-- **Crystalline Filtered `φ`-Module $D_{\mathrm{cris}}(V_{f,\mathfrak{p}}^*)$**: explicit
2-dimensional admissible `FontaineLaffaille.FilteredPhiMod` on `Fin 2 → R` with Hodge filtration
weights `![0, k - 1]` and divided Frobenius matrix `kugaSatoFrobUnitMatrix R a_p χ_p` (whose
`φ_0` is `kugaSatoFrobMatrix R p k a_p χ_p`). -/
@[expose] def kugaSatoFilteredPhiMod (R : Type*) [CommRing R] (p k : ℕ) (a_p χ_p : R)
    (hχ : IsUnit χ_p) : FilteredPhiMod R p (Fin 2 → R) :=
  mkMatrixFilteredPhiMod R p ![0, (k : ℤ) - 1] (kugaSatoFrobUnitMatrix R a_p χ_p)
    (by rw [det_kugaSatoFrobUnitMatrix]; exact hχ)

/-- On `Fil^0 = ⊤`, the Frobenius `phi 0` of `kugaSatoFilteredPhiMod` is multiplication by
`kugaSatoFrobMatrix R p k a_p χ_p`. -/
theorem kugaSatoFilteredPhiMod_phi_zero (R : Type*) [CommRing R] (p : ℕ) {k : ℕ} (hk : 2 ≤ k)
    (a_p χ_p : R) (hχ : IsUnit χ_p) (v : (kugaSatoFilteredPhiMod R p k a_p χ_p hχ).fil 0) :
    (kugaSatoFilteredPhiMod R p k a_p χ_p hχ).phi 0 v =
      (kugaSatoFrobMatrix R p k a_p χ_p).mulVec v.1 := by
  change (kugaSatoFrobUnitMatrix R a_p χ_p).mulVec
      (fun j ↦ if (0 : ℤ) ≤ ![(0 : ℤ), (k : ℤ) - 1] j then
        (p : R) ^ ((![(0 : ℤ), (k : ℤ) - 1] j - 0).toNat) * v.1 j else 0) =
    (kugaSatoFrobMatrix R p k a_p χ_p).mulVec v.1
  rw [kugaSatoFrobMatrix_eq_mul_diagonal, ← Matrix.mulVec_mulVec]
  congr 1; funext j
  fin_cases j
  · simp [Matrix.mulVec_diagonal]
  · have hk0 : k ≠ 0 := by omega
    simp [Matrix.mulVec_diagonal, hk0]

/-- Exact Hodge multiplicities, regularity, Hodge number `t_H = k - 1`, and Fontaine–Laffaille
range (`2 ≤ k ≤ p - 1`) of `kugaSatoFilteredPhiMod`. -/
theorem kugaSatoFilteredPhiMod_hodgeMult_and_range (K : Type*) [Field K] (p : ℕ) {k : ℕ}
    (hk : 2 ≤ k) (a_p χ_p : K) (hχ : IsUnit χ_p) :
    let D := kugaSatoFilteredPhiMod K p k a_p χ_p hχ
    D.hodgeMult 0 = 1 ∧
    D.hodgeMult ((k : ℤ) - 1) = 1 ∧
    D.IsRegular ∧
    D.hodgeNumber 0 ((k : ℤ) - 1) = (k : ℤ) - 1 ∧
    (2 ≤ p → k ≤ p - 1 → D.InFontaineLaffailleRange p) := by
  intro D
  have hw_inj : Function.Injective (![(0 : ℤ), (k : ℤ) - 1] : Fin 2 → ℤ) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all <;> omega
  have hw_bds : ∀ j : Fin 2, (0 : ℤ) ≤ ![0, (k : ℤ) - 1] j ∧ ![0, (k : ℤ) - 1] j ≤ (k : ℤ) - 1 :=
    fun j ↦ by fin_cases j <;> simp <;> omega
  refine ⟨?_, ?_, ?_, ?_, fun hp hkp ↦ ?_⟩
  · have h := coordWeightFiltration_hodgeMult K ![0, (k : ℤ) - 1] 0
    have hcard : ((Finset.univ : Finset (Fin 2)).filter
        (fun j : Fin 2 ↦ ![(0 : ℤ), (k : ℤ) - 1] j = 0)).card = 1 := by
      rw [show (Finset.univ : Finset (Fin 2)).filter
          (fun j : Fin 2 ↦ ![(0 : ℤ), (k : ℤ) - 1] j = 0) = {0} by
        ext j; fin_cases j <;> simp; omega]
      rfl
    exact h.trans hcard
  · have h := coordWeightFiltration_hodgeMult K ![0, (k : ℤ) - 1] ((k : ℤ) - 1)
    have hcard : ((Finset.univ : Finset (Fin 2)).filter
        (fun j : Fin 2 ↦ ![(0 : ℤ), (k : ℤ) - 1] j = (k : ℤ) - 1)).card = 1 := by
      rw [show (Finset.univ : Finset (Fin 2)).filter
          (fun j : Fin 2 ↦ ![(0 : ℤ), (k : ℤ) - 1] j = (k : ℤ) - 1) = {1} by
        ext j; fin_cases j <;> simp; omega]
      rfl
    exact h.trans hcard
  · exact coordWeightFiltration_isRegular_of_injective K hw_inj
  · change (coordWeightFiltration K ![0, (k : ℤ) - 1]).hodgeNumber 0 ((k : ℤ) - 1) = (k : ℤ) - 1
    have h := coordWeightFiltration_hodgeNumber K ![0, (k : ℤ) - 1] hw_bds
    simpa [Fin.sum_univ_two] using h
  · exact (D.inFontaineLaffailleRange_iff_hasWeightBounds hp).mpr
      (coordWeightFiltration_hasWeightBounds K ![0, (k : ℤ) - 1] (by omega)
        fun j ↦ by fin_cases j <;> simp <;> omega)

/-- **Unconditional Filtration Transversality for Weak Admissibility**: whenever
$\chi_p \cdot p^{k-1} \ne 0$ in a field $K$, the Hodge line $\mathrm{Fil}^{k-1} D = K e_1$ is
never $\varphi$-stable; consequently EVERY 1-dimensional $\varphi$-stable subspace $L \le K^2$
satisfies $L \cap \mathrm{Fil}^{k-1} D = \{0\}$ (so $t_H(L) = 0 \le v_p(\alpha) = t_N(L)$). -/
theorem kugaSatoFilteredPhiMod_fil_inter_line_eq_bot (K : Type*) [Field K] (p : ℕ) {k : ℕ}
    (hk : 2 ≤ k) (a_p χ_p : K) (hχ : IsUnit χ_p) (hpK : (p : K) ≠ 0)
    (L : Submodule K (Fin 2 → K)) (hL_dim : Module.finrank K L = 1)
    (hL_stable : Submodule.map (Matrix.toLin' (kugaSatoFrobMatrix K p k a_p χ_p)) L ≤ L) :
    L ⊓ (kugaSatoFilteredPhiMod K p k a_p χ_p hχ).fil ((k : ℤ) - 1) = ⊥ := by
  have hfil_le : (kugaSatoFilteredPhiMod K p k a_p χ_p hχ).fil ((k : ℤ) - 1) ≤
      Submodule.span K ({![(0 : K), 1]} : Set (Fin 2 → K)) := by
    intro v hv
    have hv0 : v 0 = 0 := hv 0 (by simp; omega)
    have hveq : v = v 1 • ![(0 : K), 1] := by
      ext i; fin_cases i <;> simp [hv0]
    rw [hveq]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  rw [eq_bot_iff]; intro v ⟨hvL, hvFil⟩; rw [Submodule.mem_bot]
  by_contra hvne
  have hv0 : v 0 = 0 := hvFil 0 (by simp; omega)
  have hv1 : v 1 ≠ 0 := fun h1 ↦ hvne (by ext i; fin_cases i <;> simp [hv0, h1])
  have he1 : ![(0 : K), 1] ∈ L := by
    have hsc : (v 1)⁻¹ • v = ![(0 : K), 1] := by
      ext i; fin_cases i <;> simp [hv0, inv_mul_cancel₀ hv1]
    rw [← hsc]; exact Submodule.smul_mem _ _ hvL
  have hfe1 : Matrix.toLin' (kugaSatoFrobMatrix K p k a_p χ_p) ![(0 : K), 1] ∈ L :=
    hL_stable ⟨![0, 1], he1, rfl⟩
  have hfe1_val : Matrix.toLin' (kugaSatoFrobMatrix K p k a_p χ_p) ![(0 : K), 1] =
      (-χ_p * (p : K) ^ (k - 1)) • ![(1 : K), 0] := by
    ext i; fin_cases i <;>
      simp [Matrix.toLin'_apply, kugaSatoFrobMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hcoef : -χ_p * (p : K) ^ (k - 1) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr hχ.ne_zero) (pow_ne_zero _ hpK)
  have he0 : ![(1 : K), 0] ∈ L := by
    have hsc : (-χ_p * (p : K) ^ (k - 1))⁻¹ •
        Matrix.toLin' (kugaSatoFrobMatrix K p k a_p χ_p) ![(0 : K), 1] = ![(1 : K), 0] := by
      rw [hfe1_val, smul_smul, inv_mul_cancel₀ hcoef, one_smul]
    rw [← hsc]; exact Submodule.smul_mem _ _ hfe1
  have hLtop : L = ⊤ := by
    rw [eq_top_iff]; intro w _
    have hweq : w = w 0 • ![(1 : K), 0] + w 1 • ![(0 : K), 1] := by
      ext i; fin_cases i <;> simp
    rw [hweq]; exact Submodule.add_mem _ (Submodule.smul_mem _ _ he0) (Submodule.smul_mem _ _ he1)
  rw [hLtop, finrank_top, Module.finrank_fin_fun] at hL_dim
  omega

/-- **Integral Strongly Divisible Lattice over `ℤ_[p]`** attached to `(a_p, χ_p, k)` with
Hodge–Tate weights `![0, k - 1]` and unit divided-Frobenius matrix
`kugaSatoFrobUnitMatrix ℤ_[p] a_p χ_p`. -/
@[expose] def kugaSatoStronglyDivisibleLattice (p : ℕ) [Fact p.Prime] (k : ℕ)
    (a_p χ_p : ℤ_[p]) (hχ : IsUnit χ_p) : StronglyDivisibleLattice p 2 where
  weights := ![0, k - 1]
  weights_mono := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  unitMatrix := kugaSatoFrobUnitMatrix ℤ_[p] a_p χ_p
  isUnit_det := by rw [det_kugaSatoFrobUnitMatrix]; exact hχ

/-- **Exact Mazur Endpoint Equality ($t_N = t_H = k - 1$) and Frobenius Matrix Identification** on
`kugaSatoStronglyDivisibleLattice`. -/
theorem kugaSatoStronglyDivisibleLattice_endpoint_eq (p : ℕ) [Fact p.Prime] (k : ℕ)
    (a_p χ_p : ℤ_[p]) (hχ : IsUnit χ_p) :
    let L := kugaSatoStronglyDivisibleLattice p k a_p χ_p hχ
    L.frobMatrix = kugaSatoFrobMatrix ℤ_[p] p k a_p χ_p ∧
    hodgePolygon L.weights 2 = k - 1 ∧
    L.frobMatrix.det.valuation = k - 1 := by
  intro L
  have hfrob : L.frobMatrix = kugaSatoFrobMatrix ℤ_[p] p k a_p χ_p := by
    rw [kugaSatoFrobMatrix_eq_mul_diagonal]
    change kugaSatoFrobUnitMatrix ℤ_[p] a_p χ_p *
        Matrix.diagonal (fun j : Fin 2 ↦ (p : ℤ_[p]) ^ (![0, k - 1] j)) = _
    congr 1; ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
  have hpoly : hodgePolygon L.weights 2 = k - 1 := by
    rw [hodgePolygon_self, Fin.sum_univ_two]
    change 0 + (k - 1) = k - 1; omega
  exact ⟨hfrob, hpoly, (L.valuation_det_eq_hodgeNumber).trans hpoly⟩

/-- Unramified local norm character `ν : Multiplicative ℤ →* Eˣ`, `n ↦ p^{-n}` on the unramified
Weil group $W_{\mathbb{Q}_p} / I_{\mathbb{Q}_p} \cong \mathbb{Z}$. -/
@[expose] def unramifiedNormChar (E : Type*) [Field E] (p : ℕ) (hpE : (p : E) ≠ 0) :
    Multiplicative ℤ →* Eˣ where
  toFun n := (Units.mk0 (p : E) hpE) ^ (-(Multiplicative.toAdd n))
  map_one' := by simp
  map_mul' a b := by
    change (Units.mk0 (p : E) hpE) ^ (-(Multiplicative.toAdd (a * b))) = _
    rw [toAdd_mul, neg_add_rev, _root_.zpow_add, mul_comm]

@[simp]
theorem unramifiedNormChar_ofAdd_one (E : Type*) [Field E] (p : ℕ) (hpE : (p : E) ≠ 0) :
    (unramifiedNormChar E p hpE (Multiplicative.ofAdd (1 : ℤ)) : E) = (p : E)⁻¹ := by
  simp [unramifiedNormChar]

/-- **Unramified 2-Dimensional Weil–Deligne Representation** attached to the Scholl motive at a
good prime `p ∤ L`: monodromy $N = 0$ (crystalline / good reduction) and geometric Frobenius acting
by `kugaSatoFrobMatrix E p k a_p χ_p`. -/
@[expose] def kugaSatoUnramifiedWDRep (E : Type*) [Field E] (p k : ℕ)
    (hpE : (p : E) ≠ 0) (a_p χ_p : E) (hχ : IsUnit χ_p) :
    WDRep E (unramifiedNormChar E p hpE) (Fin 2 → E) :=
  let M := kugaSatoFrobMatrix E p k a_p χ_p
  have hdet : IsUnit M.det := by
    rw [det_kugaSatoFrobMatrix]; exact hχ.mul ((IsUnit.mk0 (p : E) hpE).pow (k - 1))
  let frobEquiv : (Fin 2 → E) ≃ₗ[E] (Fin 2 → E) :=
    LinearEquiv.ofLinearMap (Matrix.toLin' M) (Matrix.toLin' M⁻¹)
      (by rw [← Matrix.toLin'_mul, Matrix.mul_nonsing_inv M hdet, Matrix.toLin'_one])
      (by rw [← Matrix.toLin'_mul, Matrix.nonsing_inv_mul M hdet, Matrix.toLin'_one])
  let rho : Multiplicative ℤ →* ((Fin 2 → E) ≃ₗ[E] (Fin 2 → E)) :=
    { toFun := fun n ↦ frobEquiv ^ (Multiplicative.toAdd n)
      map_one' := by simp
      map_mul' := fun a b ↦ by
        change frobEquiv ^ (Multiplicative.toAdd (a * b)) = _
        rw [toAdd_mul, _root_.zpow_add] }
  ⟨rho, 0, fun _ ↦ by simp, IsNilpotent.zero⟩

/-- Good-reduction properties of `kugaSatoUnramifiedWDRep`: vanishing monodromy $N = 0$,
Frobenius characteristic polynomial $X^2 - a_p X + \chi_p p^{k-1}$, trace $a_p$, and determinant
$\chi_p p^{k-1}$. -/
theorem kugaSatoUnramifiedWDRep_monodromy_and_charpoly (E : Type*) [Field E] (p k : ℕ)
    (hpE : (p : E) ≠ 0) (a_p χ_p : E) (hχ : IsUnit χ_p) :
    let W := kugaSatoUnramifiedWDRep E p k hpE a_p χ_p hχ
    W.monodromy = 0 ∧
    ((W.rho (Multiplicative.ofAdd (1 : ℤ))).toLinearMap.charpoly =
      X ^ 2 - C a_p * X + C (χ_p * (p : E) ^ (k - 1))) ∧
    LinearMap.trace E (Fin 2 → E) (W.rho (Multiplicative.ofAdd (1 : ℤ))).toLinearMap = a_p ∧
    LinearMap.det (W.rho (Multiplicative.ofAdd (1 : ℤ))).toLinearMap =
      χ_p * (p : E) ^ (k - 1) := by
  intro W
  have h1 : (W.rho (Multiplicative.ofAdd (1 : ℤ))).toLinearMap =
      Matrix.toLin' (kugaSatoFrobMatrix E p k a_p χ_p) := by
    ext v i; simp [W, kugaSatoUnramifiedWDRep]
  refine ⟨rfl, ?_, ?_, ?_⟩
  · rw [h1, Matrix.charpoly_toLin', charpoly_kugaSatoFrobMatrix]
  · rw [h1, Matrix.trace_toLin'_eq, trace_kugaSatoFrobMatrix]
  · rw [h1, LinearMap.det_toLin', det_kugaSatoFrobMatrix]

end CrystallineFilteredPhiAndWD

end PaperLib.NumberTheory.EulerSystems.Kato.SchollMotiveCohomology
