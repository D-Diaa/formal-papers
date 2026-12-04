/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.Homotopy.SamelsonProduct.Pointwise
public import Mathlib.Analysis.Complex.Circle
public import TauCeti.Topology.Algebra.Group.Perm

import TauCeti.GroupTheory.Perm.Inversion
import TauCeti.Topology.Homotopy.HomotopyGroup.TransAt
import TauCeti.Topology.PathComponent

/-!
# The Samelson Bracket, Graded Samelson Product, and Non-Abelian Witnesses

Two generalized loops `p : Ω^ M G 1` and `q : Ω^ N G 1` in a topological group `G` determine the
Samelson commutator loop
`t ↦ p (t ∘ Sum.inl) * q (t ∘ Sum.inr) * (p (t ∘ Sum.inl))⁻¹ * (q (t ∘ Sum.inr))⁻¹` in
`Ω^ (M ⊕ N) G 1`, descending to `PaperLib.HomotopyGroup.samelsonBracket` and, via
`finSumFinEquiv`, the graded Samelson product
`PaperLib.HomotopyGroup.samelsonProduct (p q : ℕ) : π_ p G 1 → π_ q G 1 → π_ (p + q) G 1`.

Combining the cube-coordinate permutation sign law from
`PaperLib.AlgebraicTopology.Homotopy.SamelsonProduct.Pointwise` with indexed skew-symmetry and
the `(-1) ^ (p * q)` sign of the `(p, q)` block-swap permutation yields graded anticommutativity in
positive degrees, alongside bilinearity, naturality, vanishing under strict or free homotopy
commutativity of `G`, the degree-zero commutator formula on path components, and an explicit
non-vanishing witness on `Equiv.Perm (Fin 3)` obstructing free homotopy commutativity.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.GenLoop.samelsonLoop`: the Samelson commutator loop in `Ω^ (M ⊕ N) G 1`.
* `PaperLib.HomotopyGroup.samelsonBracket`: the indexed Samelson commutator bracket on
  `HomotopyGroup M G 1 × HomotopyGroup N G 1 → HomotopyGroup (M ⊕ N) G 1`.
* `PaperLib.HomotopyGroup.samelsonProduct`: the graded Samelson product
  `π_ p G 1 → π_ q G 1 → π_ (p + q) G 1`.
* `PaperLib.HomotopyGroup.samelsonProductAddHom`: the positive-degree graded Samelson product
  packaged as a bilinear `AddMonoidHom` on `Additive (π_ p G 1)`.

## Main results

* `PaperLib.GenLoop.Homotopic.samelsonLoop`, `PaperLib.GenLoop.map_samelsonLoop`,
  `PaperLib.GenLoop.congr_sumComm_samelsonLoop`, `PaperLib.GenLoop.samelsonLoop_transAt_left`,
  `PaperLib.GenLoop.samelsonLoop_transAt_right`: homotopy invariance, naturality, coordinate-swap
  inversion, and strict directional concatenation distributivity for `samelsonLoop`.
* `PaperLib.HomotopyGroup.map_samelsonBracket`, `PaperLib.HomotopyGroup.map_samelsonProduct`,
  `PaperLib.HomotopyGroup.samelsonBracket_eq_const_of_mul_comm`,
  `PaperLib.HomotopyGroup.samelsonBracket_eq_const_of_mul_homotopic`,
  `PaperLib.HomotopyGroup.samelsonProduct_eq_const_of_mul_homotopic`: naturality and vanishing
  under strict or free homotopy commutativity of `G`.
* `PaperLib.HomotopyGroup.samelsonBracket_mul_left`,
  `PaperLib.HomotopyGroup.samelsonBracket_mul_right`,
  `PaperLib.HomotopyGroup.samelsonProduct_mul_left`,
  `PaperLib.HomotopyGroup.samelsonProduct_mul_right`: positive-degree multiplicativity in both
  arguments.
* `PaperLib.HomotopyGroup.congrEquiv_sumComm_samelsonBracket`,
  `PaperLib.HomotopyGroup.congrEquiv_samelsonProduct_comm`: indexed skew-symmetry and graded
  anticommutativity with sign exponent `(-1 : ℤ) ^ (p * q + 1)`.
* `PaperLib.HomotopyGroup.pi0EquivZerothHomotopy_samelsonProduct`,
  `PaperLib.HomotopyGroup.samelsonProduct_circle_eq_const`,
  `PaperLib.HomotopyGroup.samelsonProduct_multiplicative_int_eq_const`,
  `PaperLib.HomotopyGroup.samelsonProduct_zero_perm_fin3_ne_const`,
  `PaperLib.HomotopyGroup.not_mul_homotopic_perm_fin3`: degree-zero commutator formula, vanishing
  on `Circle` and `Multiplicative ℤ`, and non-abelian obstruction on `Equiv.Perm (Fin 3)`.

## References

* [A. Hatcher, *Algebraic topology*][hatcher02] (2002), Cambridge: Cambridge University Press, Ch.
  4, §4.1, ISBN 0-521-79540-0, Zbl 1044.55001.
* G. W. Whitehead, *Elements of Homotopy Theory*, Graduate Texts in Mathematics **61**, Springer
  (1978), Chapter X, §5.
* H. Samelson, *A connection between the Whitehead and the Pontryagin products*, Amer. J. Math.
  **75** (1953), 744–752.

## Tags

Samelson product, Samelson bracket, homotopy groups, topological group, graded Lie algebra
-/

public section

open scoped unitInterval Topology Topology.Homotopy commutatorElement
open Topology.Homotopy

/-! ### The Samelson commutator loop, indexed bracket, and graded Samelson product -/

namespace PaperLib.GenLoop

open _root_.GenLoop

section Samelson

variable {M N G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- The Samelson commutator loop `sam(p, q) ∈ Ω^ (M ⊕ N) G 1` of generalized loops
`p ∈ Ω^ M G 1` and `q ∈ Ω^ N G 1`, sending `t ∈ I^(M ⊕ N)` to the group commutator
`p (t ∘ Sum.inl) * q (t ∘ Sum.inr) * (p (t ∘ Sum.inl))⁻¹ * (q (t ∘ Sum.inr))⁻¹`. -/
def samelsonLoop (p : Ω^ M G 1) (q : Ω^ N G 1) : Ω^ (M ⊕ N) G 1 :=
  ⟨⟨fun t ↦ p (t ∘ Sum.inl) * q (t ∘ Sum.inr) * (p (t ∘ Sum.inl))⁻¹ * (q (t ∘ Sum.inr))⁻¹,
    by
      have hp : Continuous (fun t : I^(M ⊕ N) ↦ p (t ∘ Sum.inl)) :=
        p.1.continuous.comp (continuous_pi fun m ↦ continuous_apply (Sum.inl m))
      have hq : Continuous (fun t : I^(M ⊕ N) ↦ q (t ∘ Sum.inr)) :=
        q.1.continuous.comp (continuous_pi fun n ↦ continuous_apply (Sum.inr n))
      exact ((hp.mul hq).mul hp.inv).mul hq.inv⟩,
   fun t ht ↦ by
     change p (t ∘ Sum.inl) * q (t ∘ Sum.inr) * (p (t ∘ Sum.inl))⁻¹ * (q (t ∘ Sum.inr))⁻¹ = 1
     rcases Cube.boundary_sum_iff.mp ht with hM | hN
     · rw [_root_.GenLoop.boundary p (t ∘ Sum.inl) hM]; simp
     · rw [_root_.GenLoop.boundary q (t ∘ Sum.inr) hN]; simp⟩

/-- Explicit pointwise function formula for `PaperLib.GenLoop.samelsonLoop p q`. -/
theorem samelsonLoop_def (p : Ω^ M G 1) (q : Ω^ N G 1) :
    (samelsonLoop p q : (I^(M ⊕ N)) → G) =
      fun t ↦ p (t ∘ Sum.inl) * q (t ∘ Sum.inr) * (p (t ∘ Sum.inl))⁻¹ * (q (t ∘ Sum.inr))⁻¹ := by
  ext t; rw [samelsonLoop]; rfl

/-- Pointwise evaluation of `PaperLib.GenLoop.samelsonLoop p q` at `t : I^(M ⊕ N)`. -/
@[simp, grind =]
theorem samelsonLoop_apply (p : Ω^ M G 1) (q : Ω^ N G 1) (t : I^(M ⊕ N)) :
    samelsonLoop p q t =
      p (t ∘ Sum.inl) * q (t ∘ Sum.inr) * (p (t ∘ Sum.inl))⁻¹ * (q (t ∘ Sum.inr))⁻¹ := by
  rw [samelsonLoop]; rfl

/-- Pointwise commutator form `⁅p (t ∘ Sum.inl), q (t ∘ Sum.inr)⁆` of
`PaperLib.GenLoop.samelsonLoop p q`. -/
theorem samelsonLoop_apply_eq_commutatorElement (p : Ω^ M G 1) (q : Ω^ N G 1) (t : I^(M ⊕ N)) :
    samelsonLoop p q t = ⁅p (t ∘ Sum.inl), q (t ∘ Sum.inr)⁆ := by
  rw [samelsonLoop_apply, commutatorElement_def]

/-- `PaperLib.GenLoop.samelsonLoop` vanishes on the left constant loop `const`. -/
@[simp, grind =]
theorem samelsonLoop_const_left (q : Ω^ N G 1) :
    samelsonLoop (const : Ω^ M G 1) q = const := by ext t; simp

/-- `PaperLib.GenLoop.samelsonLoop` vanishes on the right constant loop `const`. -/
@[simp, grind =]
theorem samelsonLoop_const_right (p : Ω^ M G 1) :
    samelsonLoop p (const : Ω^ N G 1) = const := by ext t; simp

/-- The Samelson commutator loop respects homotopy relative to the cube boundary in both
arguments. -/
theorem Homotopic.samelsonLoop {p₁ p₂ : Ω^ M G 1} {q₁ q₂ : Ω^ N G 1}
    (hp : _root_.GenLoop.Homotopic p₁ p₂) (hq : _root_.GenLoop.Homotopic q₁ q₂) :
    _root_.GenLoop.Homotopic (samelsonLoop p₁ q₁) (samelsonLoop p₂ q₂) := by
  obtain ⟨Hp⟩ := hp; obtain ⟨Hq⟩ := hq
  have hp_cont : Continuous (fun sz : I × (I^(M ⊕ N)) ↦ Hp (sz.1, sz.2 ∘ Sum.inl)) :=
    Hp.continuous.comp (continuous_fst.prodMk
      (continuous_pi fun m ↦ (continuous_apply (Sum.inl m)).comp continuous_snd))
  have hq_cont : Continuous (fun sz : I × (I^(M ⊕ N)) ↦ Hq (sz.1, sz.2 ∘ Sum.inr)) :=
    Hq.continuous.comp (continuous_fst.prodMk
      (continuous_pi fun n ↦ (continuous_apply (Sum.inr n)).comp continuous_snd))
  refine homotopic_of_continuousMap
    ⟨fun sz : I × (I^(M ⊕ N)) ↦
      Hp (sz.1, sz.2 ∘ Sum.inl) * Hq (sz.1, sz.2 ∘ Sum.inr) *
        (Hp (sz.1, sz.2 ∘ Sum.inl))⁻¹ * (Hq (sz.1, sz.2 ∘ Sum.inr))⁻¹,
     ((hp_cont.mul hq_cont).mul hp_cont.inv).mul hq_cont.inv⟩
    (fun z ↦ by simp [Hp.apply_zero, Hq.apply_zero])
    (fun z ↦ by simp [Hp.apply_one, Hq.apply_one])
    (fun s z hz ↦ ?_)
  dsimp
  rcases Cube.boundary_sum_iff.mp hz with hM | hN
  · rw [Hp.eq_fst s hM, p₁.2 (z ∘ Sum.inl) hM]; simp
  · rw [Hq.eq_fst s hN, q₁.2 (z ∘ Sum.inr) hN]; simp

/-- Postcomposing `samelsonLoop p q` with a continuous group homomorphism `φ : G →* H` equals the
Samelson loop of the mapped generalized loops. -/
@[simp]
theorem map_samelsonLoop (φ : G →* H) (hφ : Continuous φ) (p : Ω^ M G 1) (q : Ω^ N G 1) :
    map ⟨φ, hφ⟩ φ.map_one (samelsonLoop p q) =
      samelsonLoop (map ⟨φ, hφ⟩ φ.map_one p) (map ⟨φ, hφ⟩ φ.map_one q) := by
  ext t; simp [map_mul, map_inv]

/-- Reindexing `samelsonLoop p q` along `Equiv.sumComm M N` yields the pointwise inverse of
`samelsonLoop q p`. -/
@[simp]
theorem congr_sumComm_samelsonLoop (p : Ω^ M G 1) (q : Ω^ N G 1) :
    congr (1 : G) (Equiv.sumComm M N) (samelsonLoop p q) = pointwiseInv (samelsonLoop q p) := by
  ext t
  rw [congr_apply, pointwiseInv_apply]
  change samelsonLoop p q (t ∘ Equiv.sumComm M N) = (samelsonLoop q p t)⁻¹
  rw [samelsonLoop_apply, samelsonLoop_apply,
    show (t ∘ Equiv.sumComm M N) ∘ Sum.inl = t ∘ Sum.inr from rfl,
    show (t ∘ Equiv.sumComm M N) ∘ Sum.inr = t ∘ Sum.inl from rfl]
  simp [mul_inv_rev, mul_assoc]

private lemma coe_projIcc_two_mul {x : I} (hx : (x : ℝ) ≤ 1 / 2) :
    (Set.projIcc 0 1 zero_le_one (2 * (x : ℝ)) : ℝ) = 2 * x := by
  rw [Set.coe_projIcc, min_eq_right (by linarith), max_eq_right (by linarith [x.2.1])]

private lemma coe_projIcc_two_mul_sub_one {x : I} (hx : 1 / 2 < (x : ℝ)) :
    (Set.projIcc 0 1 zero_le_one (2 * (x : ℝ) - 1) : ℝ) = 2 * x - 1 := by
  rw [Set.coe_projIcc, min_eq_right (by linarith [x.2.2]), max_eq_right (by linarith)]

/-- Strict left distributivity of `samelsonLoop` over cubical concatenation `GenLoop.transAt i`
along direction `Sum.inl i`. -/
@[simp]
theorem samelsonLoop_transAt_left [DecidableEq M] [DecidableEq N]
    (i : M) (p₁ p₂ : Ω^ M G 1) (q : Ω^ N G 1) :
    samelsonLoop (transAt i p₁ p₂) q =
      transAt (Sum.inl i) (samelsonLoop p₁ q) (samelsonLoop p₂ q) := by
  ext t
  have hinl (a : I) :
      Function.update t (Sum.inl i) a ∘ Sum.inl = Function.update (t ∘ Sum.inl) i a := by
    funext m; simp [Function.update_apply]
  have hinr (a : I) : Function.update t (Sum.inl i) a ∘ Sum.inr = t ∘ Sum.inr := by funext n; simp
  by_cases h : (t (Sum.inl i) : ℝ) ≤ 1 / 2
  · rw [samelsonLoop_apply, transAt_apply_of_le i p₁ p₂ h (coe_projIcc_two_mul h),
      transAt_apply_of_le (Sum.inl i) (samelsonLoop p₁ q) (samelsonLoop p₂ q) h
        (coe_projIcc_two_mul h),
      samelsonLoop_apply, hinl, hinr]; rfl
  · have hlt : 1 / 2 < (t (Sum.inl i) : ℝ) := lt_of_not_ge h
    rw [samelsonLoop_apply, transAt_apply_of_lt i p₁ p₂ hlt (coe_projIcc_two_mul_sub_one hlt),
      transAt_apply_of_lt (Sum.inl i) (samelsonLoop p₁ q) (samelsonLoop p₂ q) hlt
        (coe_projIcc_two_mul_sub_one hlt),
      samelsonLoop_apply, hinl, hinr]; rfl

/-- Strict right distributivity of `samelsonLoop` over cubical concatenation `GenLoop.transAt j`
along direction `Sum.inr j`. -/
@[simp]
theorem samelsonLoop_transAt_right [DecidableEq M] [DecidableEq N]
    (j : N) (p : Ω^ M G 1) (q₁ q₂ : Ω^ N G 1) :
    samelsonLoop p (transAt j q₁ q₂) =
      transAt (Sum.inr j) (samelsonLoop p q₁) (samelsonLoop p q₂) := by
  ext t
  have hinl (a : I) : Function.update t (Sum.inr j) a ∘ Sum.inl = t ∘ Sum.inl := by funext m; simp
  have hinr (a : I) :
      Function.update t (Sum.inr j) a ∘ Sum.inr = Function.update (t ∘ Sum.inr) j a := by
    funext n; simp [Function.update_apply]
  by_cases h : (t (Sum.inr j) : ℝ) ≤ 1 / 2
  · rw [samelsonLoop_apply, transAt_apply_of_le j q₁ q₂ h (coe_projIcc_two_mul h),
      transAt_apply_of_le (Sum.inr j) (samelsonLoop p q₁) (samelsonLoop p q₂) h
        (coe_projIcc_two_mul h),
      samelsonLoop_apply, hinl, hinr]; rfl
  · have hlt : 1 / 2 < (t (Sum.inr j) : ℝ) := lt_of_not_ge h
    rw [samelsonLoop_apply, transAt_apply_of_lt j q₁ q₂ hlt (coe_projIcc_two_mul_sub_one hlt),
      transAt_apply_of_lt (Sum.inr j) (samelsonLoop p q₁) (samelsonLoop p q₂) hlt
        (coe_projIcc_two_mul_sub_one hlt),
      samelsonLoop_apply, hinl, hinr]; rfl

end Samelson

end PaperLib.GenLoop

namespace PaperLib.HomotopyGroup

open _root_.HomotopyGroup PaperLib.GenLoop

section Samelson

variable {M N G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- The indexed Samelson commutator bracket
`⟨α, β⟩_{M, N} : HomotopyGroup (M ⊕ N) G 1` on homotopy groups of a topological group `G`. -/
def samelsonBracket :
    _root_.HomotopyGroup M G 1 → _root_.HomotopyGroup N G 1 → _root_.HomotopyGroup (M ⊕ N) G 1 :=
  Quotient.map₂ samelsonLoop fun {_ _} hp {_ _} hq ↦ Homotopic.samelsonLoop hp hq

/-- Definitional unfolding of `PaperLib.HomotopyGroup.samelsonBracket`. -/
theorem samelsonBracket_def
    (α : _root_.HomotopyGroup M G 1) (β : _root_.HomotopyGroup N G 1) :
    samelsonBracket α β =
      Quotient.map₂ samelsonLoop
        (fun {_ _} hp {_ _} hq ↦ Homotopic.samelsonLoop hp hq) α β := by
  rw [samelsonBracket]

/-- Quotient representative formula for `PaperLib.HomotopyGroup.samelsonBracket`. -/
@[simp, grind =]
theorem samelsonBracket_mk (p : Ω^ M G 1) (q : Ω^ N G 1) :
    samelsonBracket (⟦p⟧ : _root_.HomotopyGroup M G 1) (⟦q⟧ : _root_.HomotopyGroup N G 1) =
      ⟦samelsonLoop p q⟧ := by
  rw [samelsonBracket]; rfl

/-- The graded Samelson product `⟨α, β⟩_{p, q} : π_ (p + q) G 1` obtained by reindexing
`samelsonBracket` along `finSumFinEquiv : Fin p ⊕ Fin q ≃ Fin (p + q)`. -/
def samelsonProduct (p q : ℕ) (α : π_ p G 1) (β : π_ q G 1) : π_ (p + q) G 1 :=
  congrEquiv finSumFinEquiv (samelsonBracket α β)

/-- Definitional unfolding of `PaperLib.HomotopyGroup.samelsonProduct`. -/
theorem samelsonProduct_def (p q : ℕ) (α : π_ p G 1) (β : π_ q G 1) :
    samelsonProduct p q α β = congrEquiv finSumFinEquiv (samelsonBracket α β) := by
  rw [samelsonProduct]

/-- Quotient representative formula for `PaperLib.HomotopyGroup.samelsonProduct`. -/
@[simp, grind =]
theorem samelsonProduct_mk (p q : ℕ) (f : Ω^ (Fin p) G 1) (g : Ω^ (Fin q) G 1) :
    samelsonProduct p q (⟦f⟧ : π_ p G 1) (⟦g⟧ : π_ q G 1) =
      ⟦_root_.GenLoop.congr 1 finSumFinEquiv (samelsonLoop f g)⟧ := by
  rw [samelsonProduct_def p q (⟦f⟧ : π_ p G 1) (⟦g⟧ : π_ q G 1), samelsonBracket_mk,
    congrEquiv_mk]

/-! ### Naturality, basepoint annihilation, and commutative vanishing -/

/-- Naturality of the indexed Samelson bracket under a continuous group homomorphism
`φ : G →* H`. -/
theorem map_samelsonBracket (φ : G →* H) (hφ : Continuous φ)
    (α : _root_.HomotopyGroup M G 1) (β : _root_.HomotopyGroup N G 1) :
    map ⟨φ, hφ⟩ φ.map_one (samelsonBracket α β) =
      samelsonBracket (map ⟨φ, hφ⟩ φ.map_one α) (map ⟨φ, hφ⟩ φ.map_one β) := by
  refine Quotient.inductionOn₂ α β fun p q ↦ ?_
  simp only [samelsonBracket_mk, map_mk, map_samelsonLoop]; rfl

/-- Naturality of the graded Samelson product under a continuous group homomorphism `φ : G →* H`. -/
theorem map_samelsonProduct (φ : G →* H) (hφ : Continuous φ) (p q : ℕ)
    (α : π_ p G 1) (β : π_ q G 1) :
    map ⟨φ, hφ⟩ φ.map_one (samelsonProduct p q α β) =
      samelsonProduct p q (map ⟨φ, hφ⟩ φ.map_one α) (map ⟨φ, hφ⟩ φ.map_one β) := by
  rw [samelsonProduct_def, map_congrEquiv, map_samelsonBracket, ← samelsonProduct_def]

/-- Left basepoint annihilation for `samelsonBracket` in arbitrary degrees. -/
@[simp, grind =]
theorem samelsonBracket_const_left (β : _root_.HomotopyGroup N G 1) :
    samelsonBracket (⟦_root_.GenLoop.const⟧ : _root_.HomotopyGroup M G 1) β =
      ⟦_root_.GenLoop.const⟧ :=
  Quotient.inductionOn β fun q ↦ by rw [samelsonBracket_mk, samelsonLoop_const_left]

/-- Right basepoint annihilation for `samelsonBracket` in arbitrary degrees. -/
@[simp, grind =]
theorem samelsonBracket_const_right (α : _root_.HomotopyGroup M G 1) :
    samelsonBracket α (⟦_root_.GenLoop.const⟧ : _root_.HomotopyGroup N G 1) =
      ⟦_root_.GenLoop.const⟧ :=
  Quotient.inductionOn α fun p ↦ by rw [samelsonBracket_mk, samelsonLoop_const_right]

/-- Left basepoint annihilation for `samelsonProduct` in arbitrary degrees `p, q : ℕ`. -/
@[simp, grind =]
theorem samelsonProduct_const_left (p q : ℕ) (β : π_ q G 1) :
    samelsonProduct p q (⟦_root_.GenLoop.const⟧ : π_ p G 1) β = ⟦_root_.GenLoop.const⟧ := by
  rw [samelsonProduct_def p q (⟦_root_.GenLoop.const⟧ : π_ p G 1) β,
    samelsonBracket_const_left, congrEquiv_const]

/-- Right basepoint annihilation for `samelsonProduct` in arbitrary degrees `p, q : ℕ`. -/
@[simp, grind =]
theorem samelsonProduct_const_right (p q : ℕ) (α : π_ p G 1) :
    samelsonProduct p q α (⟦_root_.GenLoop.const⟧ : π_ q G 1) = ⟦_root_.GenLoop.const⟧ := by
  rw [samelsonProduct_def p q α (⟦_root_.GenLoop.const⟧ : π_ q G 1),
    samelsonBracket_const_right, congrEquiv_const]

/-- Left identity annihilation for `samelsonProduct` when `1 ≤ p`. -/
@[simp]
theorem samelsonProduct_one_left (p q : ℕ) [NeZero p] (β : π_ q G 1) :
    samelsonProduct p q 1 β = 1 := by
  rw [← mk_const_eq_one, samelsonProduct_const_left, mk_const_eq_one]

/-- Right identity annihilation for `samelsonProduct` when `1 ≤ q`. -/
@[simp]
theorem samelsonProduct_one_right (p q : ℕ) [NeZero q] (α : π_ p G 1) :
    samelsonProduct p q α 1 = 1 := by
  rw [← mk_const_eq_one, samelsonProduct_const_right, mk_const_eq_one]

/-- If multiplication in `G` is commutative (`∀ g₁ g₂ : G, g₁ * g₂ = g₂ * g₁`), every indexed
Samelson bracket vanishes. -/
theorem samelsonBracket_eq_const_of_mul_comm (hcomm : ∀ g₁ g₂ : G, g₁ * g₂ = g₂ * g₁)
    (α : _root_.HomotopyGroup M G 1) (β : _root_.HomotopyGroup N G 1) :
    samelsonBracket α β = ⟦_root_.GenLoop.const⟧ :=
  Quotient.inductionOn₂ α β fun p q ↦ by
    rw [samelsonBracket_mk]
    exact congrArg _ (_root_.GenLoop.ext _ _ fun t ↦ by
      rw [samelsonLoop_apply_eq_commutatorElement, _root_.GenLoop.const_apply]
      exact commutatorElement_eq_one_iff_mul_comm.mpr (hcomm _ _))

/-- In a commutative topological group `K`, every indexed Samelson bracket vanishes. -/
theorem samelsonBracket_eq_const_of_commGroup {K : Type*} [CommGroup K] [TopologicalSpace K]
    [IsTopologicalGroup K] (α : _root_.HomotopyGroup M K 1) (β : _root_.HomotopyGroup N K 1) :
    samelsonBracket α β = ⟦_root_.GenLoop.const⟧ :=
  samelsonBracket_eq_const_of_mul_comm mul_comm α β

/-- In a commutative topological group `K`, every graded Samelson product vanishes. -/
theorem samelsonProduct_eq_const_of_commGroup {K : Type*} [CommGroup K] [TopologicalSpace K]
    [IsTopologicalGroup K] (p q : ℕ) (α : π_ p K 1) (β : π_ q K 1) :
    samelsonProduct p q α β = ⟦_root_.GenLoop.const⟧ := by
  rw [samelsonProduct_def, samelsonBracket_eq_const_of_commGroup, congrEquiv_const]

/-- In a commutative topological group `K`, every positive-total-degree graded Samelson product
equals `1`. -/
theorem samelsonProduct_eq_one_of_commGroup {K : Type*} [CommGroup K] [TopologicalSpace K]
    [IsTopologicalGroup K] (p q : ℕ) [NeZero (p + q)] (α : π_ p K 1) (β : π_ q K 1) :
    samelsonProduct p q α β = 1 :=
  (samelsonProduct_eq_const_of_commGroup p q α β).trans mk_const_eq_one

/-- If the multiplication map `(x, y) ↦ x * y` on `G × G` is freely homotopic to `(x, y) ↦ y * x`,
then every indexed Samelson bracket `samelsonBracket α β` vanishes. -/
theorem samelsonBracket_eq_const_of_mul_homotopic
    (hmul : ContinuousMap.Homotopic
      ⟨fun xy : G × G ↦ xy.1 * xy.2, continuous_mul⟩
      ⟨fun xy : G × G ↦ xy.2 * xy.1, continuous_mul.comp continuous_swap⟩)
    (α : _root_.HomotopyGroup M G 1) (β : _root_.HomotopyGroup N G 1) :
    samelsonBracket α β = ⟦_root_.GenLoop.const⟧ := by
  refine Quotient.inductionOn₂ α β fun p q ↦ ?_
  rw [samelsonBracket_mk]; symm; apply Quotient.sound
  obtain ⟨H⟩ := hmul
  -- Step 1: Assemble the four continuous factors of the null-homotopy
  -- `K(s, u, v) = H(s, q v, p u) * H(s, 1, p u)⁻¹ * H(s, 1, 1) * H(s, q v, 1)⁻¹`.
  have hp : Continuous (fun sz : I × (I^(M ⊕ N)) ↦ p (sz.2 ∘ Sum.inl)) :=
    p.1.continuous.comp (continuous_pi fun m ↦ (continuous_apply (Sum.inl m)).comp continuous_snd)
  have hq : Continuous (fun sz : I × (I^(M ⊕ N)) ↦ q (sz.2 ∘ Sum.inr)) :=
    q.1.continuous.comp (continuous_pi fun n ↦ (continuous_apply (Sum.inr n)).comp continuous_snd)
  have h1 : Continuous (fun sz : I × (I^(M ⊕ N)) ↦
      H (sz.1, q (sz.2 ∘ Sum.inr), p (sz.2 ∘ Sum.inl))) :=
    H.continuous.comp (continuous_fst.prodMk (hq.prodMk hp))
  have h2 : Continuous (fun sz : I × (I^(M ⊕ N)) ↦ H (sz.1, 1, p (sz.2 ∘ Sum.inl))) :=
    H.continuous.comp (continuous_fst.prodMk (continuous_const.prodMk hp))
  have h3 : Continuous (fun sz : I × (I^(M ⊕ N)) ↦ H (sz.1, 1, 1)) :=
    H.continuous.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_const))
  have h4 : Continuous (fun sz : I × (I^(M ⊕ N)) ↦ H (sz.1, q (sz.2 ∘ Sum.inr), 1)) :=
    H.continuous.comp (continuous_fst.prodMk (hq.prodMk continuous_const))
  -- Step 2: Verify endpoints (`const` at `s = 0`, `samelsonLoop p q` at `s = 1`) and boundary.
  refine _root_.GenLoop.homotopic_of_continuousMap
    ⟨fun sz : I × (I^(M ⊕ N)) ↦
      H (sz.1, q (sz.2 ∘ Sum.inr), p (sz.2 ∘ Sum.inl)) *
        (H (sz.1, 1, p (sz.2 ∘ Sum.inl)))⁻¹ * H (sz.1, 1, 1) *
        (H (sz.1, q (sz.2 ∘ Sum.inr), 1))⁻¹,
     ((h1.mul h2.inv).mul h3).mul h4.inv⟩
    (fun z ↦ by simp [H.apply_zero, mul_assoc])
    (fun z ↦ by simp [H.apply_one, mul_assoc])
    (fun s z hz ↦ ?_)
  dsimp
  rcases Cube.boundary_sum_iff.mp hz with hM | hN
  · rw [show p (z ∘ Sum.inl) = 1 from p.2 (z ∘ Sum.inl) hM]; simp
  · rw [show q (z ∘ Sum.inr) = 1 from q.2 (z ∘ Sum.inr) hN]; simp

/-- Free homotopy commutativity of the multiplication map `(x, y) ↦ x * y` on `G × G` forces all
graded Samelson products to vanish (including degree `p = q = 0`). -/
theorem samelsonProduct_eq_const_of_mul_homotopic
    (hmul : ContinuousMap.Homotopic
      ⟨fun xy : G × G ↦ xy.1 * xy.2, continuous_mul⟩
      ⟨fun xy : G × G ↦ xy.2 * xy.1, continuous_mul.comp continuous_swap⟩)
    (p q : ℕ) (α : π_ p G 1) (β : π_ q G 1) :
    samelsonProduct p q α β = ⟦_root_.GenLoop.const⟧ := by
  rw [samelsonProduct_def, samelsonBracket_eq_const_of_mul_homotopic hmul, congrEquiv_const]

/-! ### Bilinearity in positive degrees and graded anticommutativity -/

/-- Multiplicativity of `samelsonBracket` in the left argument when `M` is nonempty. -/
theorem samelsonBracket_mul_left [DecidableEq M] [DecidableEq N] [Nonempty M]
    (α₁ α₂ : _root_.HomotopyGroup M G 1) (β : _root_.HomotopyGroup N G 1) :
    samelsonBracket (α₁ * α₂) β = samelsonBracket α₁ β * samelsonBracket α₂ β := by
  let i : M := Classical.arbitrary M
  let clM : Ω^ M G 1 → _root_.HomotopyGroup M G 1 := fun r ↦ ⟦r⟧
  let clN : Ω^ N G 1 → _root_.HomotopyGroup N G 1 := fun r ↦ ⟦r⟧
  let clS : Ω^ (M ⊕ N) G 1 → _root_.HomotopyGroup (M ⊕ N) G 1 := fun r ↦ ⟦r⟧
  obtain ⟨p₁, hp₁⟩ := Quotient.exists_rep α₁; obtain ⟨p₂, hp₂⟩ := Quotient.exists_rep α₂
  obtain ⟨q, hq⟩ := Quotient.exists_rep β
  rw [show α₁ = clM p₁ from hp₁.symm, show α₂ = clM p₂ from hp₂.symm,
    show β = clN q from hq.symm]
  have hmulM : clM p₁ * clM p₂ = clM (_root_.GenLoop.transAt i p₂ p₁) :=
    _root_.HomotopyGroup.mul_spec (i := i)
  have hmulS : ∀ r s : Ω^ (M ⊕ N) G 1,
      clS r * clS s = clS (_root_.GenLoop.transAt (Sum.inl i) s r) :=
    fun r s ↦ _root_.HomotopyGroup.mul_spec (i := Sum.inl i) (p := r) (q := s)
  have hsb : ∀ (r : Ω^ M G 1) (s : Ω^ N G 1),
      samelsonBracket (clM r) (clN s) = clS (samelsonLoop r s) := samelsonBracket_mk
  rw [hmulM, hsb, hsb, hsb, hmulS, samelsonLoop_transAt_left]

/-- Multiplicativity of `samelsonBracket` in the right argument when `N` is nonempty. -/
theorem samelsonBracket_mul_right [DecidableEq M] [DecidableEq N] [Nonempty N]
    (α : _root_.HomotopyGroup M G 1) (β₁ β₂ : _root_.HomotopyGroup N G 1) :
    samelsonBracket α (β₁ * β₂) = samelsonBracket α β₁ * samelsonBracket α β₂ := by
  let j : N := Classical.arbitrary N
  let clM : Ω^ M G 1 → _root_.HomotopyGroup M G 1 := fun r ↦ ⟦r⟧
  let clN : Ω^ N G 1 → _root_.HomotopyGroup N G 1 := fun r ↦ ⟦r⟧
  let clS : Ω^ (M ⊕ N) G 1 → _root_.HomotopyGroup (M ⊕ N) G 1 := fun r ↦ ⟦r⟧
  obtain ⟨p, hp⟩ := Quotient.exists_rep α; obtain ⟨q₁, hq₁⟩ := Quotient.exists_rep β₁
  obtain ⟨q₂, hq₂⟩ := Quotient.exists_rep β₂
  rw [show α = clM p from hp.symm, show β₁ = clN q₁ from hq₁.symm,
    show β₂ = clN q₂ from hq₂.symm]
  have hmulN : clN q₁ * clN q₂ = clN (_root_.GenLoop.transAt j q₂ q₁) :=
    _root_.HomotopyGroup.mul_spec (i := j)
  have hmulS : ∀ r s : Ω^ (M ⊕ N) G 1,
      clS r * clS s = clS (_root_.GenLoop.transAt (Sum.inr j) s r) :=
    fun r s ↦ _root_.HomotopyGroup.mul_spec (i := Sum.inr j) (p := r) (q := s)
  have hsb : ∀ (r : Ω^ M G 1) (s : Ω^ N G 1),
      samelsonBracket (clM r) (clN s) = clS (samelsonLoop r s) := samelsonBracket_mk
  rw [hmulN, hsb, hsb, hsb, hmulS, samelsonLoop_transAt_right]

/-- Compatibility of `samelsonBracket` with inversion in the left argument when `M` is nonempty. -/
@[simp]
theorem samelsonBracket_inv_left [DecidableEq M] [DecidableEq N] [Nonempty M]
    (α : _root_.HomotopyGroup M G 1) (β : _root_.HomotopyGroup N G 1) :
    samelsonBracket α⁻¹ β = (samelsonBracket α β)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by
    rw [← samelsonBracket_mul_left, inv_mul_cancel, ← mk_const_eq_one, samelsonBracket_const_left,
      mk_const_eq_one])

/-- Compatibility of `samelsonBracket` with inversion in the right argument when `N` is nonempty. -/
@[simp]
theorem samelsonBracket_inv_right [DecidableEq M] [DecidableEq N] [Nonempty N]
    (α : _root_.HomotopyGroup M G 1) (β : _root_.HomotopyGroup N G 1) :
    samelsonBracket α β⁻¹ = (samelsonBracket α β)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by
    rw [← samelsonBracket_mul_right, inv_mul_cancel, ← mk_const_eq_one, samelsonBracket_const_right,
      mk_const_eq_one])

/-- Left multiplicativity of `samelsonProduct` in positive left degree `[NeZero p]`. -/
theorem samelsonProduct_mul_left (p q : ℕ) [NeZero p] (α₁ α₂ : π_ p G 1) (β : π_ q G 1) :
    samelsonProduct p q (α₁ * α₂) β =
      samelsonProduct p q α₁ β * samelsonProduct p q α₂ β := by
  rw [samelsonProduct_def, samelsonBracket_mul_left, ← congrMulEquiv_apply, MulEquiv.map_mul,
    congrMulEquiv_apply, congrMulEquiv_apply, ← samelsonProduct_def, ← samelsonProduct_def]

/-- Right multiplicativity of `samelsonProduct` in positive right degree `[NeZero q]`. -/
theorem samelsonProduct_mul_right (p q : ℕ) [NeZero q] (α : π_ p G 1) (β₁ β₂ : π_ q G 1) :
    samelsonProduct p q α (β₁ * β₂) =
      samelsonProduct p q α β₁ * samelsonProduct p q α β₂ := by
  rw [samelsonProduct_def, samelsonBracket_mul_right, ← congrMulEquiv_apply, MulEquiv.map_mul,
    congrMulEquiv_apply, congrMulEquiv_apply, ← samelsonProduct_def, ← samelsonProduct_def]

/-- Left inversion compatibility of `samelsonProduct` in positive left degree `[NeZero p]`. -/
@[simp]
theorem samelsonProduct_inv_left (p q : ℕ) [NeZero p] (α : π_ p G 1) (β : π_ q G 1) :
    samelsonProduct p q α⁻¹ β = (samelsonProduct p q α β)⁻¹ := by
  rw [samelsonProduct_def, samelsonBracket_inv_left, ← congrMulEquiv_apply, MulEquiv.map_inv,
    congrMulEquiv_apply, ← samelsonProduct_def]

/-- Right inversion compatibility of `samelsonProduct` in positive right degree `[NeZero q]`. -/
@[simp]
theorem samelsonProduct_inv_right (p q : ℕ) [NeZero q] (α : π_ p G 1) (β : π_ q G 1) :
    samelsonProduct p q α β⁻¹ = (samelsonProduct p q α β)⁻¹ := by
  rw [samelsonProduct_def, samelsonBracket_inv_right, ← congrMulEquiv_apply, MulEquiv.map_inv,
    congrMulEquiv_apply, ← samelsonProduct_def]

/-- In positive degrees `[NeZero p] [NeZero q]`, `Fin (p + q)` has at least two elements, so
`π_ (p + q) G 1` inherits Mathlib's `CommGroup` instance directly. -/
local instance instNontrivialFinAddOfNeZero (p q : ℕ) [NeZero p] [NeZero q] :
    Nontrivial (Fin (p + q)) :=
  have hp : 0 < p := NeZero.pos p
  have hq : 0 < q := NeZero.pos q
  ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩

/-- In positive degrees `[NeZero p] [NeZero q]`, the graded Samelson product packaged as a bundled
bilinear `AddMonoidHom`
`Additive (π_ p G 1) →+ Additive (π_ q G 1) →+ Additive (π_ (p + q) G 1)`. -/
noncomputable def samelsonProductAddHom (p q : ℕ) [NeZero p] [NeZero q] :
    Additive (π_ p G 1) →+ Additive (π_ q G 1) →+ Additive (π_ (p + q) G 1) :=
  AddMonoidHom.mk'
    (fun a ↦
      { toFun := fun b ↦ Additive.ofMul (samelsonProduct p q (Additive.toMul a) (Additive.toMul b))
        map_zero' := by
          change Additive.ofMul (samelsonProduct p q (Additive.toMul a) 1) = 0
          rw [samelsonProduct_one_right, ofMul_one]
        map_add' := fun b₁ b₂ ↦ by
          change Additive.ofMul (samelsonProduct p q (Additive.toMul a)
            (Additive.toMul b₁ * Additive.toMul b₂)) = _
          rw [samelsonProduct_mul_right, ofMul_mul] })
    (fun a₁ a₂ ↦ AddMonoidHom.ext fun b ↦ by
      rw [AddMonoidHom.add_apply]
      change Additive.ofMul (samelsonProduct p q (Additive.toMul a₁ * Additive.toMul a₂)
        (Additive.toMul b)) =
        Additive.ofMul (samelsonProduct p q (Additive.toMul a₁) (Additive.toMul b)) +
          Additive.ofMul (samelsonProduct p q (Additive.toMul a₂) (Additive.toMul b))
      rw [samelsonProduct_mul_left, ofMul_mul])

/-- Evaluation of `samelsonProductAddHom p q` in terms of `samelsonProduct`. -/
@[simp, grind =]
theorem samelsonProductAddHom_apply (p q : ℕ) [NeZero p] [NeZero q]
    (a : Additive (π_ p G 1)) (b : Additive (π_ q G 1)) :
    samelsonProductAddHom p q a b =
      Additive.ofMul (samelsonProduct p q (Additive.toMul a) (Additive.toMul b)) := by
  rw [samelsonProductAddHom]; rfl

/-- Indexed skew-symmetry of `samelsonBracket` in arbitrary degrees: swapping `M` and `N` via
`Equiv.sumComm M N` yields the pointwise inverse `pointwiseInv (samelsonBracket β α)`. -/
theorem congrEquiv_sumComm_samelsonBracket
    (α : _root_.HomotopyGroup M G 1) (β : _root_.HomotopyGroup N G 1) :
    congrEquiv (Equiv.sumComm M N) (samelsonBracket α β) = pointwiseInv (samelsonBracket β α) :=
  Quotient.inductionOn₂ α β fun p q ↦ by
    rw [samelsonBracket_mk, congrEquiv_mk, congr_sumComm_samelsonLoop, ← pointwiseInv_mk,
      samelsonBracket_mk]

/-- Indexed skew-symmetry of `samelsonBracket` for nonempty `N ⊕ M`: swapping `M` and `N` via
`Equiv.sumComm M N` sends `samelsonBracket α β` to `(samelsonBracket β α)⁻¹`. -/
theorem congrEquiv_sumComm_samelsonBracket_eq_inv [DecidableEq M] [DecidableEq N]
    [Nonempty (N ⊕ M)] (α : _root_.HomotopyGroup M G 1) (β : _root_.HomotopyGroup N G 1) :
    congrEquiv (Equiv.sumComm M N) (samelsonBracket α β) = (samelsonBracket β α)⁻¹ :=
  (congrEquiv_sumComm_samelsonBracket α β).trans (pointwiseInv_eq_inv _)

/-- Graded anticommutativity of the Samelson product in positive degrees `[NeZero p] [NeZero q]`:
reindexing `samelsonProduct q p β α` along `finCongr (Nat.add_comm q p)` raises
`samelsonProduct p q α β` to the graded sign `(-1 : ℤ) ^ (p * q + 1)`. -/
theorem congrEquiv_samelsonProduct_comm (p q : ℕ) [NeZero p] [NeZero q]
    (α : π_ p G 1) (β : π_ q G 1) :
    congrEquiv (finCongr (Nat.add_comm q p)) (samelsonProduct q p β α) =
      (samelsonProduct p q α β) ^ ((-1 : ℤ) ^ (p * q + 1)) := by
  -- Step 1: Factor the `(p, q)` block swap through `Equiv.sumComm (Fin p) (Fin q)`.
  have hperm :
      congrEquiv (finAddFlip.trans (finCongr (Nat.add_comm q p))) (samelsonProduct p q α β) =
        congrEquiv (finCongr (Nat.add_comm q p))
          (congrEquiv finSumFinEquiv
            (congrEquiv (Equiv.sumComm (Fin p) (Fin q)) (samelsonBracket α β))) := by
    simp only [finAddFlip, samelsonProduct_def, congrEquiv_trans]
    rw [← congrEquiv_trans finSumFinEquiv finSumFinEquiv.symm, Equiv.self_trans_symm,
      congrEquiv_refl]
  -- Step 2: Apply indexed skew-symmetry and the block-swap permutation sign `(-1) ^ (p * q)`.
  rw [congrEquiv_sumComm_samelsonBracket_eq_inv] at hperm
  have hinv_congr :
      congrEquiv (finCongr (Nat.add_comm q p))
        (congrEquiv finSumFinEquiv (samelsonBracket β α)⁻¹) =
        (congrEquiv (finCongr (Nat.add_comm q p)) (samelsonProduct q p β α))⁻¹ := by
    rw [← congrMulEquiv_apply, ← congrMulEquiv_apply, MulEquiv.map_inv, MulEquiv.map_inv,
      congrMulEquiv_apply, congrMulEquiv_apply, samelsonProduct_def]
  rw [hinv_congr, congrEquiv_perm, TauCeti.sign_finAddFlip_trans_finCongr,
    show (((-1 : ℤˣ) ^ (p * q) : ℤˣ) : ℤ) = (-1 : ℤ) ^ (p * q) by simp] at hperm
  have h1 := inv_eq_iff_eq_inv.mp hperm.symm
  rwa [← zpow_neg, show -((-1 : ℤ) ^ (p * q)) = (-1 : ℤ) ^ (p * q + 1) by
    rw [pow_succ, mul_neg_one]] at h1

/-! ### Degree-zero commutator formula and non-abelian witness on `Equiv.Perm (Fin 3)` -/

/-- For empty index types `M` and `N`, `homotopyGroupEquivZerothHomotopyOfIsEmpty` identifies
`samelsonBracket α β` with the path component of the commutator of representatives in `G`. -/
theorem homotopyGroupEquivZerothHomotopyOfIsEmpty_samelsonBracket
    [IsEmpty M] [IsEmpty N] (p : Ω^ M G 1) (q : Ω^ N G 1) :
    homotopyGroupEquivZerothHomotopyOfIsEmpty (M ⊕ N) (1 : G)
        (samelsonBracket (⟦p⟧ : _root_.HomotopyGroup M G 1) (⟦q⟧ : _root_.HomotopyGroup N G 1)) =
      ZerothHomotopy.mk ⁅p 0, q 0⁆ := by
  rw [samelsonBracket_mk, homotopyGroupEquivZerothHomotopyOfIsEmpty_mk,
    samelsonLoop_apply_eq_commutatorElement,
    Subsingleton.elim ((0 : I^(M ⊕ N)) ∘ Sum.inl) 0,
    Subsingleton.elim ((0 : I^(M ⊕ N)) ∘ Sum.inr) 0]

/-- In degree `p = q = 0`, `HomotopyGroup.pi0EquivZerothHomotopy` sends the Samelson product of
the path components of `g₁, g₂ : G` to the path component `ZerothHomotopy.mk ⁅g₁, g₂⁆` of their
group commutator `g₁ * g₂ * g₁⁻¹ * g₂⁻¹`. -/
@[simp]
theorem pi0EquivZerothHomotopy_samelsonProduct (g₁ g₂ : G) :
    pi0EquivZerothHomotopy
        (samelsonProduct 0 0
          (pi0EquivZerothHomotopy.symm (ZerothHomotopy.mk g₁))
          (pi0EquivZerothHomotopy.symm (ZerothHomotopy.mk g₂))) =
      ZerothHomotopy.mk ⁅g₁, g₂⁆ := by
  let p₁ : Ω^ (Fin 0) G 1 := (genLoopHomeoOfIsEmpty (Fin 0) (1 : G)).symm g₁
  let p₂ : Ω^ (Fin 0) G 1 := (genLoopHomeoOfIsEmpty (Fin 0) (1 : G)).symm g₂
  rw [show pi0EquivZerothHomotopy.symm (ZerothHomotopy.mk g₁) = ⟦p₁⟧ from rfl,
    show pi0EquivZerothHomotopy.symm (ZerothHomotopy.mk g₂) = ⟦p₂⟧ from rfl, samelsonProduct_mk]
  change ZerothHomotopy.mk (_root_.GenLoop.congr 1 finSumFinEquiv (samelsonLoop p₁ p₂) 0) = _
  rw [_root_.GenLoop.congr_apply, samelsonLoop_apply_eq_commutatorElement,
    Subsingleton.elim
      ((fun m : Fin 0 ⊕ Fin 0 ↦ (0 : I^(Fin (0 + 0))) (finSumFinEquiv m)) ∘ Sum.inl) 0,
    Subsingleton.elim
      ((fun m : Fin 0 ⊕ Fin 0 ↦ (0 : I^(Fin (0 + 0))) (finSumFinEquiv m)) ∘ Sum.inr) 0]
  rfl

/-- All graded Samelson products on the compact Lie group `Circle` vanish identically. -/
theorem samelsonProduct_circle_eq_const (p q : ℕ) (α : π_ p Circle 1) (β : π_ q Circle 1) :
    samelsonProduct p q α β = ⟦_root_.GenLoop.const⟧ :=
  samelsonProduct_eq_const_of_commGroup p q α β

/-- All graded Samelson products on the discrete infinite cyclic group `Multiplicative ℤ` vanish
identically. -/
theorem samelsonProduct_multiplicative_int_eq_const (p q : ℕ)
    (α : π_ p (Multiplicative ℤ) 1) (β : π_ q (Multiplicative ℤ) 1) :
    samelsonProduct p q α β = ⟦_root_.GenLoop.const⟧ :=
  samelsonProduct_eq_const_of_commGroup p q α β

end Samelson

section NonAbelianWitness

/-- In degree `0` on the discrete non-abelian topological group `Equiv.Perm (Fin 3)`, the Samelson
product of the transpositions `Equiv.swap 0 1` and `Equiv.swap 1 2` is nontrivial
(`≠ ⟦GenLoop.const⟧`). -/
theorem samelsonProduct_zero_perm_fin3_ne_const :
    samelsonProduct 0 0
        (pi0EquivZerothHomotopy.symm (ZerothHomotopy.mk (Equiv.swap (0 : Fin 3) 1)))
        (pi0EquivZerothHomotopy.symm (ZerothHomotopy.mk (Equiv.swap (1 : Fin 3) 2))) ≠
      (⟦_root_.GenLoop.const⟧ : π_ 0 (Equiv.Perm (Fin 3)) 1) := by
  intro h
  have h0 := congrArg pi0EquivZerothHomotopy h
  rw [pi0EquivZerothHomotopy_samelsonProduct,
    show pi0EquivZerothHomotopy (⟦_root_.GenLoop.const⟧ : π_ 0 (Equiv.Perm (Fin 3)) 1) =
      ZerothHomotopy.mk 1 from rfl] at h0
  exact (by decide : ⁅Equiv.swap (0 : Fin 3) 1, Equiv.swap (1 : Fin 3) 2⁆ ≠
    (1 : Equiv.Perm (Fin 3))) (ZerothHomotopy.mk_injective_of_totallyDisconnectedSpace h0)

/-- Non-vanishing of the degree-zero Samelson product obstructs free homotopy commutativity of the
group multiplication map `(x, y) ↦ x * y` on `Equiv.Perm (Fin 3)`. -/
theorem not_mul_homotopic_perm_fin3 :
    ¬ ContinuousMap.Homotopic
        (⟨fun xy : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) ↦ xy.1 * xy.2, continuous_mul⟩)
        (⟨fun xy : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) ↦ xy.2 * xy.1,
          continuous_mul.comp continuous_swap⟩) :=
  fun hmul ↦ samelsonProduct_zero_perm_fin3_ne_const
    (samelsonProduct_eq_const_of_mul_homotopic hmul 0 0 _ _)

end NonAbelianWitness

end PaperLib.HomotopyGroup
