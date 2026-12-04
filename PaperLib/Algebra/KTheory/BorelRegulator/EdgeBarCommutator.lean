/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.GroupTheory.Abelianization.Defs
public import PaperLib.Algebra.KTheory.KaroubiVillamayor.BarMooreHurewicz
public import PaperLib.Algebra.KTheory.KaroubiVillamayor.SimplexDetSplit
public import PaperLib.Algebra.KTheory.KaroubiVillamayor.SimplicialBarHurewicz

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Edge Bar Commutator Annihilation, Abelianized Simplex Chains, and Special-Linear Bar Homology

Following M. Karoubi and O. Villamayor (*Math. Z.* **121** (1971), 248–258), D. W. Anderson
(*Lecture Notes in Math.* **341**, Springer, 1973, 71–84), and C. A. Weibel (*The K-Book*, GSM
**145**, AMS, 2013, Chapter IV.11), this module develops under standard Lean axioms
(`[propext, Classical.choice, Quot.sound]`, `0` megatheorems) the exact homological distinction
between the bisimplicial spectral-sequence edge group `EdgeBarHomology R n` and total classifying
bar homology `SimplicialBarHomology (deltaGroup R) (n + 2)`, together with special-linear
classifying bar functoriality:

## Main definitions

* `PaperLib.Algebra.KTheory.BorelRegulator.EdgeBarCommutator.commutatorBarTwoChain`: explicit
  six-term inhomogeneous `2`-bar chain witnessing vertical boundary annihilation of group
  commutators.
* `PaperLib.Algebra.KTheory.BorelRegulator.EdgeBarCommutator.vertBarKerSubgroup`: normal subgroup
  of `(deltaGroup R).obj p` consisting of elements `g` with `[g] - [1] ∈ (vertBarDiff R p).range`.
* `PaperLib.Algebra.KTheory.BorelRegulator.EdgeBarCommutator.vertQuotEquivAbelianization`:
  canonical additive isomorphism identifying `((deltaGroup R).obj p →₀ ℤ) ⧸ (vertBarDiff R p).range`
  with `Additive (Group.Abelianization ((deltaGroup R).obj p))`.
* `PaperLib.Algebra.KTheory.BorelRegulator.EdgeBarCommutator.shear01`,
  `PaperLib.Algebra.KTheory.BorelRegulator.EdgeBarCommutator.shear10`, and
  `PaperLib.Algebra.KTheory.BorelRegulator.EdgeBarCommutator.steinbergPolyLoop`: explicit
  elementary `3 × 3` shears and degree-`1` Milnor–Steinberg polynomial loop in
  `GL (Fin 3) (MvPolynomial (Fin 1) R)`.

## Main results

* `vertBarDiff_commutatorBarTwoChain`, `commutator_le_vertBarKerSubgroup`, and
  `kvEdgeHurewicz_mk_eq_zero_of_mem_commutator`: every commutator (and hence the entire derived
  subgroup `[G, G]`) vanishes in `EdgeBarHomology R n`, proving that `EdgeBarHomology R n` computes
  the $E^2_{n+1, 1} = H_{n+1}(K_1(\Delta^\bullet(R)))$ spectral-sequence edge term rather than total
  bar homology $H_{n+2}(\overline{W}\,\mathrm{GL}_\infty(\Delta^\bullet(R)), \mathbb{Z})$.
* `steinbergPolyLoop_baryHom_zero_and_one`, `steinbergPolyLoop_mem_commutator`,
  `steinbergPolyLoop_ne_one_int`, and `kvEdgeHurewicz_eq_zero_of_intertwining_loop`: the explicit
  Milnor–Steinberg polynomial loop is a nontrivial commutator loop over `ℤ` killed by
  `kvEdgeHurewicz`.
* `hasFaceLaw_slDeltaGroup` and `mapBarHomology_slDeltaIncl_mooreBarHurewicz`: face coherence on
  `slDeltaGroup R` and exact intertwining of `slMooreHomotopyAddEquiv` with `algebraicKBarHurewicz`.

## References

* D. W. Anderson, *Relationship among K-theories*, Lecture Notes in Math. **341**, Springer (1973),
  71–84.
* A. Borel, *Stable real cohomology of arithmetic groups*, Ann. Sci. Éc. Norm. Supér. (4) **7**
  (1974), 235–272.
* C. A. Weibel, *The K-Book: An Introduction to Algebraic K-Theory*, GSM **145**, AMS (2013).
-/

public noncomputable section

open CategoryTheory Matrix NumberField
open PaperLib.Algebra.KTheory.KaroubiVillamayor.MooreHomotopy
open PaperLib.Algebra.KTheory.KaroubiVillamayor.DeltaSimplicialGroup
open PaperLib.Algebra.KTheory.KaroubiVillamayor.SimplexDetSplit
open PaperLib.Algebra.KTheory.KaroubiVillamayor.BarMooreHurewicz
open PaperLib.Algebra.KTheory.KaroubiVillamayor.SimplicialBarHurewicz
open scoped BigOperators NumberField

namespace PaperLib.Algebra.KTheory.BorelRegulator.EdgeBarCommutator

universe u

/-! ### 1. Six-Term Vertical Bar Commutator Chain and Derived Subgroup Annihilation -/

/-- Explicit six-term inhomogeneous vertical `2`-bar chain
`[1 | 1] + [a | a⁻¹] + [b | b⁻¹] - [a | b] - [ab | a⁻¹] - [aba⁻¹ | b⁻¹]` whose vertical bar
boundary equals `[aba⁻¹b⁻¹] - [1]` (`\label{def:br-ebc-commchain}`). -/
@[expose] def commutatorBarTwoChain (R : Type u) [CommRing R] (p : ℕ)
    (a b : (deltaGroup R).obj p) :
    ((deltaGroup R).obj p × (deltaGroup R).obj p) →₀ ℤ :=
  Finsupp.single (1, 1) 1 +
    Finsupp.single (a, a⁻¹) 1 +
    Finsupp.single (b, b⁻¹) 1 -
    Finsupp.single (a, b) 1 -
    Finsupp.single (a * b, a⁻¹) 1 -
    Finsupp.single (a * b * a⁻¹, b⁻¹) 1

/-- Vertical bar boundary identity `vertBarDiff R p (commutatorBarTwoChain R p a b) =
[a * b * a⁻¹ * b⁻¹] - [1]` (`\label{thm:br-ebc-commutator}`). -/
theorem vertBarDiff_commutatorBarTwoChain (R : Type u) [CommRing R] (p : ℕ)
    (a b : (deltaGroup R).obj p) :
    vertBarDiff R p (commutatorBarTwoChain R p a b) =
      Finsupp.single (a * b * a⁻¹ * b⁻¹) (1 : ℤ) - Finsupp.single 1 (1 : ℤ) := by
  unfold commutatorBarTwoChain
  rw [map_sub, map_sub, map_sub, map_add, map_add]
  rw [vertBarDiff_single, vertBarDiff_single, vertBarDiff_single,
    vertBarDiff_single, vertBarDiff_single, vertBarDiff_single]
  rw [mul_one, mul_inv_cancel, mul_inv_cancel]
  abel

/-- Every group commutator `a * b * a⁻¹ * b⁻¹` in `(deltaGroup R).obj p` satisfies
`[a * b * a⁻¹ * b⁻¹] - [1] ∈ (vertBarDiff R p).range` (`\label{thm:br-ebc-commutator}`). -/
theorem commutator_single_sub_one_mem_vertRange (R : Type u) [CommRing R] (p : ℕ)
    (a b : (deltaGroup R).obj p) :
    Finsupp.single (a * b * a⁻¹ * b⁻¹) (1 : ℤ) - Finsupp.single 1 (1 : ℤ) ∈
      (vertBarDiff R p).range :=
  ⟨commutatorBarTwoChain R p a b, vertBarDiff_commutatorBarTwoChain R p a b⟩

/-- Identity basis element `Finsupp.single 1 1` lies in `(vertBarDiff R p).range` via `[1 | 1]`
(`\label{thm:br-ebc-commutator}`). -/
theorem single_one_mem_vertRange (R : Type u) [CommRing R] (p : ℕ) :
    Finsupp.single (1 : (deltaGroup R).obj p) (1 : ℤ) ∈ (vertBarDiff R p).range := by
  refine ⟨Finsupp.single (1, 1) (1 : ℤ), ?_⟩
  rw [vertBarDiff_single, mul_one, sub_self, zero_add]

/-- Closure of reduced `1`-bar chains in `(vertBarDiff R p).range` under group multiplication
(`\label{thm:br-ebc-commutator}`). -/
theorem mul_sub_one_mem_vertRange {R : Type u} [CommRing R] {p : ℕ}
    {x y : (deltaGroup R).obj p}
    (hx : Finsupp.single x (1 : ℤ) - Finsupp.single 1 (1 : ℤ) ∈ (vertBarDiff R p).range)
    (hy : Finsupp.single y (1 : ℤ) - Finsupp.single 1 (1 : ℤ) ∈ (vertBarDiff R p).range) :
    Finsupp.single (x * y) (1 : ℤ) - Finsupp.single 1 (1 : ℤ) ∈ (vertBarDiff R p).range := by
  have hrel : Finsupp.single y (1 : ℤ) - Finsupp.single (x * y) (1 : ℤ) +
      Finsupp.single x (1 : ℤ) ∈ (vertBarDiff R p).range :=
    ⟨Finsupp.single (x, y) (1 : ℤ), vertBarDiff_single R p x y⟩
  have h1 : Finsupp.single (1 : (deltaGroup R).obj p) (1 : ℤ) ∈ (vertBarDiff R p).range :=
    single_one_mem_vertRange R p
  have hsum : (Finsupp.single x (1 : ℤ) - Finsupp.single 1 (1 : ℤ)) +
      (Finsupp.single y (1 : ℤ) - Finsupp.single 1 (1 : ℤ)) +
      Finsupp.single 1 (1 : ℤ) -
      (Finsupp.single y (1 : ℤ) - Finsupp.single (x * y) (1 : ℤ) +
        Finsupp.single x (1 : ℤ)) =
      Finsupp.single (x * y) (1 : ℤ) - Finsupp.single 1 (1 : ℤ) := by
    abel
  rw [← hsum]
  exact sub_mem (add_mem (add_mem hx hy) h1) hrel

/-- Closure of reduced `1`-bar chains in `(vertBarDiff R p).range` under group inversion
(`\label{thm:br-ebc-commutator}`). -/
theorem inv_sub_one_mem_vertRange {R : Type u} [CommRing R] {p : ℕ}
    {x : (deltaGroup R).obj p}
    (hx : Finsupp.single x (1 : ℤ) - Finsupp.single 1 (1 : ℤ) ∈ (vertBarDiff R p).range) :
    Finsupp.single x⁻¹ (1 : ℤ) - Finsupp.single 1 (1 : ℤ) ∈ (vertBarDiff R p).range := by
  have hrel : Finsupp.single x⁻¹ (1 : ℤ) - Finsupp.single (x * x⁻¹) (1 : ℤ) +
      Finsupp.single x (1 : ℤ) ∈ (vertBarDiff R p).range :=
    ⟨Finsupp.single (x, x⁻¹) (1 : ℤ), vertBarDiff_single R p x x⁻¹⟩
  rw [mul_inv_cancel] at hrel
  have h1 : Finsupp.single (1 : (deltaGroup R).obj p) (1 : ℤ) ∈ (vertBarDiff R p).range :=
    single_one_mem_vertRange R p
  have hdiff : (Finsupp.single x⁻¹ (1 : ℤ) - Finsupp.single 1 (1 : ℤ) +
      Finsupp.single x (1 : ℤ)) -
      (Finsupp.single x (1 : ℤ) - Finsupp.single 1 (1 : ℤ)) -
      Finsupp.single 1 (1 : ℤ) =
      Finsupp.single x⁻¹ (1 : ℤ) - Finsupp.single 1 (1 : ℤ) := by
    abel
  rw [← hdiff]
  exact sub_mem (sub_mem hrel hx) h1

/-- Normal subgroup of `(deltaGroup R).obj p` consisting of elements `g` whose reduced `1`-bar chain
`[g] - [1]` lies in `(vertBarDiff R p).range` (`\label{def:br-ebc-commchain}`). -/
@[expose] def vertBarKerSubgroup (R : Type u) [CommRing R] (p : ℕ) :
    Subgroup ((deltaGroup R).obj p) where
  carrier := {g | Finsupp.single g (1 : ℤ) - Finsupp.single 1 (1 : ℤ) ∈ (vertBarDiff R p).range}
  one_mem' := by
    change Finsupp.single (1 : (deltaGroup R).obj p) (1 : ℤ) - Finsupp.single 1 (1 : ℤ) ∈
      (vertBarDiff R p).range
    rw [sub_self]
    exact zero_mem _
  mul_mem' hx hy := mul_sub_one_mem_vertRange hx hy
  inv_mem' hx := inv_sub_one_mem_vertRange hx

/-- `vertBarKerSubgroup R p` is a normal subgroup of `(deltaGroup R).obj p`
(`\label{thm:br-ebc-commutator}`). -/
instance instNormalVertBarKerSubgroup (R : Type u) [CommRing R] (p : ℕ) :
    (vertBarKerSubgroup R p).Normal where
  conj_mem x hx g := by
    have hcomm : g * x * g⁻¹ * x⁻¹ ∈ vertBarKerSubgroup R p :=
      commutator_single_sub_one_mem_vertRange R p g x
    have hprod : (g * x * g⁻¹ * x⁻¹) * x = g * x * g⁻¹ := by
      rw [mul_assoc (g * x * g⁻¹) x⁻¹ x, inv_mul_cancel, mul_one]
    rw [← hprod]
    exact (vertBarKerSubgroup R p).mul_mem hcomm hx

/-- The commutator subgroup `commutator ((deltaGroup R).obj p)` is contained in
`vertBarKerSubgroup R p` (`\label{thm:br-ebc-commutator}`). -/
theorem commutator_le_vertBarKerSubgroup (R : Type u) [CommRing R] (p : ℕ) :
    commutator ((deltaGroup R).obj p) ≤ vertBarKerSubgroup R p := by
  rw [commutator_eq_normalClosure]
  refine Subgroup.normalClosure_le_normal ?_
  rintro c ⟨a, b, hab⟩
  rw [← hab, commutatorElement_def]
  exact commutator_single_sub_one_mem_vertRange R p a b

/-- Every Moore cycle `z : mooreCycles (deltaGroup R) n` lying in the commutator subgroup
`commutator ((deltaGroup R).obj (n + 1))` maps to `0` under `kvEdgeHurewicz R n`
(`\label{thm:br-ebc-commutator}`). -/
theorem kvEdgeHurewicz_mk_eq_zero_of_mem_commutator (R : Type u) [CommRing R] (n : ℕ)
    (z : mooreCycles (deltaGroup R) n)
    (hz : z.1 ∈ commutator ((deltaGroup R).obj (n + 1))) :
    kvEdgeHurewicz R n (Additive.ofMul (QuotientGroup.mk z)) = 0 := by
  change edgeMk R n
      ⟨PaperLib.Algebra.KTheory.KaroubiVillamayor.BarMooreHurewicz.mooreBarChain R n z,
        PaperLib.Algebra.KTheory.KaroubiVillamayor.BarMooreHurewicz.mooreBarChain_mem_ker R n z⟩ =
    0
  rw [edgeMk_eq_zero_iff]
  exact AddSubgroup.mem_sup_right (commutator_le_vertBarKerSubgroup R (n + 1) hz)

/-! ### 2. Canonical Abelianization Identification of Vertical Bar Quotients -/

/-- Group-ring augmentation-quotient map `((deltaGroup R).obj p →₀ ℤ) →+
Additive (Group.Abelianization ((deltaGroup R).obj p))` sending `Finsupp.single g c` to
`c • ofMul (Group.Abelianization.of g)` (`\label{def:br-ebc-ab}`). -/
@[expose] def chainToAbelianization (R : Type u) [CommRing R] (p : ℕ) :
    ((deltaGroup R).obj p →₀ ℤ) →+ Additive (Group.Abelianization ((deltaGroup R).obj p)) :=
  Finsupp.liftAddHom fun g ↦
    zsmulAddHom (Additive.ofMul (Group.Abelianization.of g))

/-- Evaluation of `chainToAbelianization R p` on `Finsupp.single g c`
(`\label{def:br-ebc-ab}`). -/
@[simp]
theorem chainToAbelianization_single (R : Type u) [CommRing R] (p : ℕ)
    (g : (deltaGroup R).obj p) (c : ℤ) :
    chainToAbelianization R p (Finsupp.single g c) =
      c • Additive.ofMul (Group.Abelianization.of g) := by
  unfold chainToAbelianization
  rw [Finsupp.liftAddHom_apply_single]
  rfl

/-- `(vertBarDiff R p).range` lies in the kernel of `chainToAbelianization R p`
(`\label{thm:br-ebc-e2-edge}`). -/
theorem vertBarDiff_range_le_ker_chainToAbelianization (R : Type u) [CommRing R] (p : ℕ) :
    (vertBarDiff R p).range ≤ (chainToAbelianization R p).ker := by
  rintro _ ⟨w, rfl⟩
  rw [AddMonoidHom.mem_ker]
  refine Finsupp.induction_linear w (by rw [map_zero, map_zero])
    (fun u v hu hv ↦ by rw [map_add, map_add, hu, hv, add_zero]) fun pair c ↦ ?_
  have h1 : vertBarDiff R p (Finsupp.single pair c) =
      c • vertBarDiff R p (Finsupp.single (pair.1, pair.2) (1 : ℤ)) := by
    have hsmul : Finsupp.single pair c = c • Finsupp.single (pair.1, pair.2) (1 : ℤ) := by
      rw [Prod.mk.eta, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hsmul, map_zsmul]
  rw [h1, map_zsmul, vertBarDiff_single, map_add, map_sub,
    chainToAbelianization_single, chainToAbelianization_single, chainToAbelianization_single,
    one_smul, one_smul, one_smul, map_mul, ofMul_mul]
  have hzero : Additive.ofMul (Group.Abelianization.of pair.2) -
      (Additive.ofMul (Group.Abelianization.of pair.1) +
        Additive.ofMul (Group.Abelianization.of pair.2)) +
      Additive.ofMul (Group.Abelianization.of pair.1) = 0 := by
    abel
  rw [hzero, smul_zero]

/-- Multiplicative group homomorphism sending `g : (deltaGroup R).obj p` to the vertical bar
quotient class of `Finsupp.single g 1` (`\label{def:br-ebc-ab}`). -/
@[expose] def groupToVertQuotMulHom (R : Type u) [CommRing R] (p : ℕ) :
    (deltaGroup R).obj p →*
      Multiplicative (((deltaGroup R).obj p →₀ ℤ) ⧸ (vertBarDiff R p).range) where
  toFun g := Multiplicative.ofAdd
    (QuotientAddGroup.mk' (vertBarDiff R p).range (Finsupp.single g (1 : ℤ)))
  map_one' := by
    change Multiplicative.ofAdd _ = Multiplicative.ofAdd 0
    refine congrArg Multiplicative.ofAdd ?_
    exact (QuotientAddGroup.eq_zero_iff (Finsupp.single 1 (1 : ℤ))).mpr
      (single_one_mem_vertRange R p)
  map_mul' g₁ g₂ := by
    rw [← ofAdd_add, ← map_add]
    refine congrArg Multiplicative.ofAdd ?_
    rw [← sub_eq_zero, ← map_sub]
    refine (QuotientAddGroup.eq_zero_iff _).mpr ⟨-Finsupp.single (g₁, g₂) (1 : ℤ), ?_⟩
    rw [map_neg, vertBarDiff_single]
    abel

/-- Canonical additive isomorphism identifying the vertical bar quotient
`((deltaGroup R).obj p →₀ ℤ) ⧸ (vertBarDiff R p).range` with the abelianization
`Additive (Group.Abelianization ((deltaGroup R).obj p))` (`\label{thm:br-ebc-e2-edge}`). -/
@[expose] def vertQuotEquivAbelianization (R : Type u) [CommRing R] (p : ℕ) :
    (((deltaGroup R).obj p →₀ ℤ) ⧸ (vertBarDiff R p).range) ≃+
      Additive (Group.Abelianization ((deltaGroup R).obj p)) :=
  let fwd : (((deltaGroup R).obj p →₀ ℤ) ⧸ (vertBarDiff R p).range) →+
      Additive (Group.Abelianization ((deltaGroup R).obj p)) :=
    QuotientAddGroup.lift (vertBarDiff R p).range (chainToAbelianization R p)
      (vertBarDiff_range_le_ker_chainToAbelianization R p)
  let bwd : Additive (Group.Abelianization ((deltaGroup R).obj p)) →+
      (((deltaGroup R).obj p →₀ ℤ) ⧸ (vertBarDiff R p).range) :=
    MonoidHom.toAdditive (Group.Abelianization.lift (groupToVertQuotMulHom R p))
  { toFun := fwd
    invFun := bwd
    left_inv := fun q ↦ by
      refine QuotientAddGroup.induction_on q fun c ↦ ?_
      change bwd (fwd (QuotientAddGroup.mk' (vertBarDiff R p).range c)) =
        QuotientAddGroup.mk' (vertBarDiff R p).range c
      refine Finsupp.induction_linear c (by rw [map_zero, map_zero, map_zero])
        (fun u v hu hv ↦ by rw [map_add, map_add, map_add, hu, hv]) fun g k ↦ ?_
      have hsmul : Finsupp.single g k = k • Finsupp.single g (1 : ℤ) := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hsmul, map_zsmul, map_zsmul, map_zsmul]
      congr 1
      have hfwd : fwd (QuotientAddGroup.mk' (vertBarDiff R p).range (Finsupp.single g (1 : ℤ))) =
          Additive.ofMul (Group.Abelianization.of g) := by
        change chainToAbelianization R p (Finsupp.single g (1 : ℤ)) = _
        rw [chainToAbelianization_single, one_smul]
      rw [hfwd]
      rfl
    right_inv := fun q ↦ by
      let m : Group.Abelianization ((deltaGroup R).obj p) := Additive.toMul q
      have hq : q = Additive.ofMul m := rfl
      rw [hq]
      refine QuotientGroup.induction_on m fun g ↦ ?_
      change chainToAbelianization R p (Finsupp.single g (1 : ℤ)) =
        Additive.ofMul (Group.Abelianization.of g)
      rw [chainToAbelianization_single, one_smul]
    map_add' := map_add fwd }

/-! ### 3. Explicit Milnor–Steinberg Polynomial Loop Witness Annihilated in `EdgeBarHomology` -/

/-- Elementary `3 × 3` upper `(0, 1)` shear `I + a E_{0, 1}` over a commutative ring `A`
(`\label{def:br-ebc-loop}`). -/
@[expose] def shear01 {A : Type u} [CommRing A] (a : A) : GL (Fin 3) A where
  val := Matrix.of ![![1, a, 0], ![0, 1, 0], ![0, 0, 1]]
  inv := Matrix.of ![![1, -a, 0], ![0, 1, 0], ![0, 0, 1]]
  val_inv := Matrix.ext fun i j ↦ by
    fin_cases i
    all_goals fin_cases j
    all_goals simp [Matrix.mul_apply, Fin.sum_univ_three]
  inv_val := Matrix.ext fun i j ↦ by
    fin_cases i
    all_goals fin_cases j
    all_goals simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- Elementary `3 × 3` lower `(1, 0)` shear `I + a E_{1, 0}` over a commutative ring `A`
(`\label{def:br-ebc-loop}`). -/
@[expose] def shear10 {A : Type u} [CommRing A] (a : A) : GL (Fin 3) A where
  val := Matrix.of ![![1, 0, 0], ![a, 1, 0], ![0, 0, 1]]
  inv := Matrix.of ![![1, 0, 0], ![-a, 1, 0], ![0, 0, 1]]
  val_inv := Matrix.ext fun i j ↦ by
    fin_cases i
    all_goals fin_cases j
    all_goals simp [Matrix.mul_apply, Fin.sum_univ_three]
  inv_val := Matrix.ext fun i j ↦ by
    fin_cases i
    all_goals fin_cases j
    all_goals simp [Matrix.mul_apply, Fin.sum_univ_three]

private def shear02 {A : Type u} [CommRing A] (a : A) : GL (Fin 3) A where
  val := Matrix.of ![![1, 0, a], ![0, 1, 0], ![0, 0, 1]]
  inv := Matrix.of ![![1, 0, -a], ![0, 1, 0], ![0, 0, 1]]
  val_inv := Matrix.ext fun i j ↦ by
    fin_cases i
    all_goals fin_cases j
    all_goals simp [Matrix.mul_apply, Fin.sum_univ_three]
  inv_val := Matrix.ext fun i j ↦ by
    fin_cases i
    all_goals fin_cases j
    all_goals simp [Matrix.mul_apply, Fin.sum_univ_three]

private def shear21 {A : Type u} [CommRing A] (a : A) : GL (Fin 3) A where
  val := Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, a, 1]]
  inv := Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, -a, 1]]
  val_inv := Matrix.ext fun i j ↦ by
    fin_cases i
    all_goals fin_cases j
    all_goals simp [Matrix.mul_apply, Fin.sum_univ_three]
  inv_val := Matrix.ext fun i j ↦ by
    fin_cases i
    all_goals fin_cases j
    all_goals simp [Matrix.mul_apply, Fin.sum_univ_three]

private def shear12 {A : Type u} [CommRing A] (a : A) : GL (Fin 3) A where
  val := Matrix.of ![![1, 0, 0], ![0, 1, a], ![0, 0, 1]]
  inv := Matrix.of ![![1, 0, 0], ![0, 1, -a], ![0, 0, 1]]
  val_inv := Matrix.ext fun i j ↦ by
    fin_cases i
    all_goals fin_cases j
    all_goals simp [Matrix.mul_apply, Fin.sum_univ_three]
  inv_val := Matrix.ext fun i j ↦ by
    fin_cases i
    all_goals fin_cases j
    all_goals simp [Matrix.mul_apply, Fin.sum_univ_three]

private def shear20 {A : Type u} [CommRing A] (a : A) : GL (Fin 3) A where
  val := Matrix.of ![![1, 0, 0], ![0, 1, 0], ![a, 0, 1]]
  inv := Matrix.of ![![1, 0, 0], ![0, 1, 0], ![-a, 0, 1]]
  val_inv := Matrix.ext fun i j ↦ by
    fin_cases i
    all_goals fin_cases j
    all_goals simp [Matrix.mul_apply, Fin.sum_univ_three]
  inv_val := Matrix.ext fun i j ↦ by
    fin_cases i
    all_goals fin_cases j
    all_goals simp [Matrix.mul_apply, Fin.sum_univ_three]

private theorem shear01_eq_commutator {A : Type u} [CommRing A] (a : A) :
    shear01 a = shear02 a * shear21 1 * (shear02 a)⁻¹ * (shear21 1)⁻¹ :=
  Units.ext <| Matrix.ext fun i j ↦ by
    fin_cases i
    all_goals fin_cases j
    all_goals
      simp [shear01, shear02, shear21, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_three]

private theorem shear10_eq_commutator {A : Type u} [CommRing A] (a : A) :
    shear10 a = shear12 a * shear20 1 * (shear12 a)⁻¹ * (shear20 1)⁻¹ :=
  Units.ext <| Matrix.ext fun i j ↦ by
    fin_cases i
    all_goals fin_cases j
    all_goals
      simp [shear10, shear12, shear20, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_three]

/-- Explicit Milnor–Steinberg polynomial loop `(e_{0,1}(X_0) e_{1,0}(-X_0) e_{0,1}(X_0))^4` in
`GL (Fin 3) (MvPolynomial (Fin 1) R)` (`\label{def:br-ebc-loop}`). -/
@[expose] def steinbergPolyLoop (R : Type u) [CommRing R] :
    GL (Fin 3) (MvPolynomial (Fin 1) R) :=
  (shear01 (MvPolynomial.X 0) * shear10 (-MvPolynomial.X 0) * shear01 (MvPolynomial.X 0)) ^ 4

private theorem map_steinbergPolyLoop {R : Type u} [CommRing R] {B : Type u} [CommRing B]
    (φ : MvPolynomial (Fin 1) R →+* B) :
    Units.map (φ.mapMatrix (m := Fin 3)).toMonoidHom (steinbergPolyLoop R) =
      (shear01 (φ (MvPolynomial.X 0)) * shear10 (-φ (MvPolynomial.X 0)) *
        shear01 (φ (MvPolynomial.X 0))) ^ 4 := by
  unfold steinbergPolyLoop
  rw [map_pow, map_mul, map_mul]
  congr 1
  congr 1
  · congr 1
    · exact Units.ext <| Matrix.ext fun i j ↦ by
        fin_cases i
        all_goals fin_cases j
        all_goals simp [shear01]
    · exact Units.ext <| Matrix.ext fun i j ↦ by
        fin_cases i
        all_goals fin_cases j
        all_goals simp [shear10]
  · exact Units.ext <| Matrix.ext fun i j ↦ by
      fin_cases i
      all_goals fin_cases j
      all_goals simp [shear01]

private theorem weylWord_pow_four_one {B : Type u} [CommRing B] :
    (shear01 (1 : B) * shear10 (-1 : B) * shear01 (1 : B)) ^ 4 = 1 :=
  Units.ext <| Matrix.ext fun i j ↦ by
    fin_cases i
    all_goals fin_cases j
    all_goals
      simp [pow_succ, shear01, shear10, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_three]

private theorem weylWord_pow_four_zero {B : Type u} [CommRing B] :
    (shear01 (0 : B) * shear10 (-0 : B) * shear01 (0 : B)) ^ 4 = 1 :=
  Units.ext <| Matrix.ext fun i j ↦ by
    fin_cases i
    all_goals fin_cases j
    all_goals
      simp [pow_succ, shear01, shear10, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_three]

/-- `steinbergPolyLoop R` evaluates to `1` along both `cofaceOrder 0 0` (`X_0 ↦ 1`) and
`cofaceOrder 0 1` (`X_0 ↦ 0`) (`\label{prop:br-ebc-loop}`). -/
theorem steinbergPolyLoop_baryHom_zero_and_one (R : Type u) [CommRing R] :
    Units.map ((baryHom R (cofaceOrder 0 0)).mapMatrix (m := Fin 3)).toMonoidHom
        (steinbergPolyLoop R) = 1 ∧
      Units.map ((baryHom R (cofaceOrder 0 1)).mapMatrix (m := Fin 3)).toMonoidHom
        (steinbergPolyLoop R) = 1 := by
  obtain ⟨hx0, hx1⟩ := baryHom_coface_zero_and_one R
  refine ⟨?_, ?_⟩
  · rw [map_steinbergPolyLoop, hx0, weylWord_pow_four_one]
  · rw [map_steinbergPolyLoop, hx1, weylWord_pow_four_zero]

/-- `steinbergPolyLoop R` lies in the commutator subgroup of `GL (Fin 3) (MvPolynomial (Fin 1) R)`
(`\label{prop:br-ebc-loop}`). -/
theorem steinbergPolyLoop_mem_commutator (R : Type u) [CommRing R] :
    steinbergPolyLoop R ∈ commutator (GL (Fin 3) (MvPolynomial (Fin 1) R)) := by
  unfold steinbergPolyLoop
  have h01 : shear01 (MvPolynomial.X 0) ∈ commutator (GL (Fin 3) (MvPolynomial (Fin 1) R)) := by
    rw [shear01_eq_commutator]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have h10 : shear10 (-MvPolynomial.X 0) ∈ commutator (GL (Fin 3) (MvPolynomial (Fin 1) R)) := by
    rw [shear10_eq_commutator]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  exact pow_mem (mul_mem (mul_mem h01 h10) h01) 4

/-- Over `ℤ`, `steinbergPolyLoop ℤ` is strictly non-identity in
`GL (Fin 3) (MvPolynomial (Fin 1) ℤ)` (`\label{prop:br-ebc-loop}`). -/
theorem steinbergPolyLoop_ne_one_int :
    steinbergPolyLoop ℤ ≠ 1 := by
  intro h1
  let evalTwo : MvPolynomial (Fin 1) ℤ →+* ℤ := MvPolynomial.eval (fun _ ↦ (2 : ℤ))
  have heval :
      Units.map (evalTwo.mapMatrix (m := Fin 3)).toMonoidHom (steinbergPolyLoop ℤ) = 1 := by
    rw [h1, map_one]
  rw [map_steinbergPolyLoop] at heval
  have hx2 : evalTwo (MvPolynomial.X 0) = 2 := MvPolynomial.eval_X (f := fun _ : Fin 1 ↦ (2 : ℤ)) 0
  rw [hx2] at heval
  have h00 := congrArg (fun u : GL (Fin 3) ℤ ↦ (u : Matrix (Fin 3) (Fin 3) ℤ) 0 0) heval
  simp [pow_succ, shear01, shear10, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_three] at h00

/-- Along any face-compatible group homomorphisms `ι₁ : GL (Fin 3) (MvPolynomial (Fin 1) R) →*
(deltaGroup R).obj 1` and `ι₀ : GL (Fin 3) (MvPolynomial (Fin 0) R) →* (deltaGroup R).obj 0`, the
image of `steinbergPolyLoop R` is a degree-`0` Moore cycle killed by `kvEdgeHurewicz R 0`
(`\label{prop:br-ebc-loop}`). -/
theorem kvEdgeHurewicz_eq_zero_of_intertwining_loop (R : Type u) [CommRing R]
    (ι₁ : GL (Fin 3) (MvPolynomial (Fin 1) R) →* (deltaGroup R).obj 1)
    (ι₀ : GL (Fin 3) (MvPolynomial (Fin 0) R) →* (deltaGroup R).obj 0)
    (hface : ∀ j : Fin 2,
      (deltaGroup R).face 0 j (ι₁ (steinbergPolyLoop R)) =
        ι₀ (Units.map ((baryHom R (cofaceOrder 0 j)).mapMatrix (m := Fin 3)).toMonoidHom
          (steinbergPolyLoop R))) :
    ∃ hcyc : ι₁ (steinbergPolyLoop R) ∈ mooreCycles (deltaGroup R) 0,
      kvEdgeHurewicz R 0
        (Additive.ofMul (QuotientGroup.mk ⟨ι₁ (steinbergPolyLoop R), hcyc⟩)) = 0 := by
  obtain ⟨hb0, hb1⟩ := steinbergPolyLoop_baryHom_zero_and_one R
  have hcyc : ι₁ (steinbergPolyLoop R) ∈ mooreCycles (deltaGroup R) 0 := by
    rw [mem_mooreCycles]
    intro j
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
    · rw [hface 0, hb0, map_one]
    · rw [hface 1, hb1, map_one]
  refine ⟨hcyc, kvEdgeHurewicz_mk_eq_zero_of_mem_commutator R 0 ⟨_, hcyc⟩ ?_⟩
  let N := commutator ((deltaGroup R).obj 1)
  have hN : N.Normal := inferInstance
  have _ : (N.comap ι₁).Normal :=
    ⟨fun x hx g ↦ by
      change ι₁ (g * x * g⁻¹) ∈ N
      rw [map_mul, map_mul, map_inv]
      exact hN.conj_mem (ι₁ x) hx (ι₁ g)⟩
  have hmap : (commutator (GL (Fin 3) (MvPolynomial (Fin 1) R))).map ι₁ ≤ N := by
    rw [commutator_eq_normalClosure, Subgroup.map_le_iff_le_comap]
    refine Subgroup.normalClosure_le_normal ?_
    rintro c ⟨a, b, hab⟩
    change ι₁ c ∈ N
    rw [← hab, commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv]
    change ι₁ a * ι₁ b * (ι₁ a)⁻¹ * (ι₁ b)⁻¹ ∈ commutator ((deltaGroup R).obj 1)
    rw [commutator_eq_normalClosure]
    exact Subgroup.subset_normalClosure ⟨ι₁ a, ι₁ b, commutatorElement_def (ι₁ a) (ι₁ b)⟩
  exact hmap (Subgroup.mem_map_of_mem ι₁ (steinbergPolyLoop_mem_commutator R))

/-! ### 4. Special-Linear Classifying Bar Complex and Hurewicz Intertwining -/

/-- Unconditional simplicial face-face coherence `HasFaceLaw (slDeltaGroup R)` for every commutative
ring `R` (`\label{thm:br-ebc-sl-bar}`). -/
theorem hasFaceLaw_slDeltaGroup (R : Type u) [CommRing R] :
    HasFaceLaw (slDeltaGroup R) := by
  intro k i j x hij
  exact Subtype.ext (hasFaceLaw_deltaGroup R k i j x.1 hij)

/-- Over any integral domain `R`, pushing `mooreBarHurewicz (slDeltaGroup R) n` forward along
`slDeltaIncl R` coincides with `algebraicKBarHurewicz R (n + 2) ∘ slMooreHomotopyAddEquiv R n`
(`\label{thm:br-ebc-sl-bar}`). -/
theorem mapBarHomology_slDeltaIncl_mooreBarHurewicz (R : Type u) [CommRing R] [IsDomain R]
    (n : ℕ) :
    (mapBarHomology (slDeltaIncl R) (n + 2)).comp (mooreBarHurewicz (slDeltaGroup R) n) =
      (algebraicKBarHurewicz R (n + 2)).comp
        (slMooreHomotopyAddEquiv R n).toAddMonoidHom := by
  ext q
  obtain ⟨m, rfl⟩ :
      ∃ m : mooreCycles (slDeltaGroup R) n ⧸ mooreRels (slDeltaGroup R) n,
        (Additive.ofMul m : mooreHomotopy (slDeltaGroup R) n) = q :=
    ⟨Additive.toMul q, rfl⟩
  refine QuotientGroup.induction_on m fun x ↦ ?_
  let qx : mooreHomotopy (slDeltaGroup R) n := Additive.ofMul (QuotientGroup.mk x)
  change mapBarHomology (slDeltaIncl R) (n + 2) (mooreBarHurewicz (slDeltaGroup R) n qx) =
    algebraicKBarHurewicz R (n + 2) (slMooreHomotopyAddEquiv R n qx)
  obtain ⟨hx, hnat⟩ :=
    mapBarHomology_mooreBarHurewicz (slDeltaGroup R) (deltaGroup R) (slDeltaIncl R) n x
  have hqx : mooreBarHurewicz (slDeltaGroup R) n qx =
      mooreBarHurewicz (slDeltaGroup R) n (Additive.ofMul (QuotientGroup.mk x)) :=
    rfl
  rw [hqx, hnat]
  rfl

/-- Concrete ground producer exercising `commutatorBarTwoChain`, `vertQuotEquivAbelianization`,
`steinbergPolyLoop_ne_one_int`, `steinbergPolyLoop_mem_commutator`, `hasFaceLaw_slDeltaGroup`, and
`mapBarHomology_slDeltaIncl_mooreBarHurewicz` over `ℤ` (`\label{prop:br-ebc-ground}`). -/
theorem ground_edge_bar_commutator :
    vertBarDiff ℤ 1 (commutatorBarTwoChain ℤ 1 1 1) = 0 ∧
      vertQuotEquivAbelianization ℤ 1 0 = 0 ∧
      steinbergPolyLoop ℤ ≠ 1 ∧
      steinbergPolyLoop ℤ ∈ commutator (GL (Fin 3) (MvPolynomial (Fin 1) ℤ)) ∧
      HasFaceLaw (slDeltaGroup ℤ) ∧
      ((mapBarHomology (slDeltaIncl ℤ) 2).comp (mooreBarHurewicz (slDeltaGroup ℤ) 0)) 0 = 0 := by
  refine ⟨?_, map_zero _, steinbergPolyLoop_ne_one_int, steinbergPolyLoop_mem_commutator ℤ,
    hasFaceLaw_slDeltaGroup ℤ, map_zero _⟩
  rw [vertBarDiff_commutatorBarTwoChain]
  simp

end PaperLib.Algebra.KTheory.BorelRegulator.EdgeBarCommutator
