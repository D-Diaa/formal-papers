/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Topology.Homotopy.IteratedLoopSpace.Homeomorph

/-!
# Iterated Topological Double Loop Spaces and Cube Middle-Four Interchange

For a pointed topological space `(X, x₀)`, Mathlib models `N`-dimensional cube loops as
`GenLoop N X x₀` (`Ω^ N X x₀`) and based path loops as `LoopSpace X x₀` (`Path x₀ x₀`), while
`TauCeti` upgrades Mathlib's singleton-index bijection `genLoopEquivOfUnique` to the compact-open
homeomorphism `GenLoop.homeomorphOfUnique`, provides continuous loop postcomposition
`ContinuousMap.loopMap`, and constructs the iterated loop-space homeomorphism
`TauCeti.BasedTopologicalSpace.iteratedLoopSpaceHomeomorph`.

This module develops, unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):
- concatenation compatibility of `GenLoop.homeomorphOfUnique` along singleton coordinates;
- the basepoint-preserving loop-space homeomorphism congruence
  `PaperLib.AlgebraicTopology.LoopSpace.loopSpaceCongr`;
- the explicit curried double-loop homeomorphism
  `PaperLib.AlgebraicTopology.LoopSpace.finTwoHomeoIteratedLoop` from `GenLoop (Fin 2) X x₀` to
  `LoopSpace (LoopSpace X x₀) (Path.refl x₀)`, bridged strictly to
  `TauCeti.BasedTopologicalSpace.iteratedLoopSpaceHomeomorph 2`;
- the strict point-set middle-four interchange law on `2`-dimensional cube loops, unreversed
  coordinate concatenation formulas for multiplication in `π_N(X, x₀)` (`[Nontrivial N]`) and
  `π_2(X, x₀)`, and a nonconstant `2`-loop on `(ℝ, 0)`.

## Main definitions

* `PaperLib.AlgebraicTopology.LoopSpace.loopSpaceCongr`: functorial loop-space homeomorphism
  congruence `LoopSpace Y y₀ ≃ₜ LoopSpace Z z₀` induced by `e : Y ≃ₜ Z` with `e y₀ = z₀`.
* `PaperLib.AlgebraicTopology.LoopSpace.instUniqueFinTwoNeZero`: canonical unique nonzero
  coordinate in `{ j : Fin 2 // j ≠ 0 }`.
* `PaperLib.AlgebraicTopology.LoopSpace.finTwoHomeoIteratedLoop`: canonical double-loop currying
  homeomorphism `GenLoop (Fin 2) X x₀ ≃ₜ LoopSpace (LoopSpace X x₀) (Path.refl x₀)`.

## Main results

* `PaperLib.AlgebraicTopology.LoopSpace.homeomorphOfUnique_eq_genLoopEquivOfUnique`,
  `PaperLib.AlgebraicTopology.LoopSpace.homeomorphOfUnique_transAt`,
  `PaperLib.AlgebraicTopology.LoopSpace.homeomorphOfUnique_symm_refl`,
  `PaperLib.AlgebraicTopology.LoopSpace.homeomorphOfUnique_symm_trans`: singleton cube
  homeomorphism compatibility with `GenLoop.transAt default` and `Path.trans`.
* `PaperLib.AlgebraicTopology.LoopSpace.loopSpaceCongr_def`,
  `PaperLib.AlgebraicTopology.LoopSpace.loopSpaceCongr_apply`,
  `PaperLib.AlgebraicTopology.LoopSpace.loopSpaceCongr_symm_apply`,
  `PaperLib.AlgebraicTopology.LoopSpace.loopSpaceCongr_refl_path`,
  `PaperLib.AlgebraicTopology.LoopSpace.loopSpaceCongr_symm_refl_path`,
  `PaperLib.AlgebraicTopology.LoopSpace.loopSpaceCongr_trans`,
  `PaperLib.AlgebraicTopology.LoopSpace.loopSpaceCongr_symm_trans`,
  `PaperLib.AlgebraicTopology.LoopSpace.loopSpaceCongr_refl`,
  `PaperLib.AlgebraicTopology.LoopSpace.loopSpaceCongr_symm`,
  `PaperLib.AlgebraicTopology.LoopSpace.loopSpaceCongr_trans_homeomorph`: evaluation, algebraic,
  and functorial laws for `loopSpaceCongr`.
* `PaperLib.AlgebraicTopology.LoopSpace.coe_default_finTwoNeZero`,
  `PaperLib.AlgebraicTopology.LoopSpace.toLoop_const`,
  `PaperLib.AlgebraicTopology.LoopSpace.loopHomeo_const`,
  `PaperLib.AlgebraicTopology.LoopSpace.toLoop_transAt`,
  `PaperLib.AlgebraicTopology.LoopSpace.loopHomeo_transAt`,
  `PaperLib.AlgebraicTopology.LoopSpace.loopHomeo_transAt_ne`: transport of `GenLoop.const` and
  `GenLoop.transAt` under cube currying.
* `PaperLib.AlgebraicTopology.LoopSpace.finTwoHomeoIteratedLoop_def`,
  `PaperLib.AlgebraicTopology.LoopSpace.finTwoHomeoIteratedLoop_apply`,
  `PaperLib.AlgebraicTopology.LoopSpace.finTwoHomeoIteratedLoop_symm_apply`,
  `PaperLib.AlgebraicTopology.LoopSpace.finTwoHomeoIteratedLoop_const`,
  `PaperLib.AlgebraicTopology.LoopSpace.finTwoHomeoIteratedLoop_symm_refl`,
  `PaperLib.AlgebraicTopology.LoopSpace.finTwoHomeoIteratedLoop_transAt_zero`,
  `PaperLib.AlgebraicTopology.LoopSpace.finTwoHomeoIteratedLoop_transAt_one`: evaluation and
  outer/inner concatenation laws for `finTwoHomeoIteratedLoop`.
* Strict bridge to `TauCeti.BasedTopologicalSpace.iteratedLoopSpaceHomeomorph 2` (in
  `PaperLib.AlgebraicTopology.LoopSpace`):
  `iteratedLoopSpaceHomeomorph_two_eq_finTwoHomeoIteratedLoop_symm` and
  `iteratedLoopSpaceHomeomorph_two_symm_eq_finTwoHomeoIteratedLoop`.
* `PaperLib.AlgebraicTopology.LoopSpace.finTwo_transAt_interchange`,
  `PaperLib.AlgebraicTopology.LoopSpace.mul_mk_of_nontrivial`,
  `PaperLib.AlgebraicTopology.LoopSpace.piTwo_mul_mk`,
  `PaperLib.AlgebraicTopology.LoopSpace.piTwo_transAt_zero_eq_transAt_one`,
  `PaperLib.AlgebraicTopology.LoopSpace.exists_ne_const_finTwo_real`: strict middle-four
  interchange, unreversed multiplication in `π_2(X, x₀)`, and nontriviality on `ℝ`.

## References

* [A. Hatcher, *Algebraic topology*][hatcher02] (2002), Cambridge: Cambridge University Press,
  Section 4.1 and Appendix (Proposition A.13), ISBN 0-521-79540-0, Zbl 1044.55001.
* B. Eckmann and P. J. Hilton, *Group-like structures in general categories. I. Multiplications and
  comultiplications*, Math. Ann. 145 (1962), 227–255.

## Tags

loop space, double loop space, homotopy group, Eckmann–Hilton, middle-four interchange
-/

public section

namespace PaperLib.AlgebraicTopology.LoopSpace

universe u v w

open scoped unitInterval Topology Topology.Homotopy

section SingletonCube

/-- For any singleton index type `N`, the homeomorphism `GenLoop.homeomorphOfUnique N` agrees
pointwise with the underlying bijection `genLoopEquivOfUnique N`. -/
theorem homeomorphOfUnique_eq_genLoopEquivOfUnique (N : Type v) [Unique N]
    {X : Type u} [TopologicalSpace X] {x₀ : X} (p : GenLoop N X x₀) :
    GenLoop.homeomorphOfUnique N p = genLoopEquivOfUnique N p := by
  ext t
  rw [GenLoop.homeomorphOfUnique_apply, GenLoop.genLoopEquivOfUnique_apply]

/-- For any singleton index type `N`, `GenLoop.homeomorphOfUnique N` carries coordinate
concatenation `GenLoop.transAt default p q` to path concatenation without order reversal. -/
@[scoped simp, scoped grind =]
theorem homeomorphOfUnique_transAt (N : Type v) [DecidableEq N] [Unique N]
    {X : Type u} [TopologicalSpace X] {x₀ : X} (p q : GenLoop N X x₀) :
    GenLoop.homeomorphOfUnique N (GenLoop.transAt default p q) =
      (GenLoop.homeomorphOfUnique N p).trans (GenLoop.homeomorphOfUnique N q) := by
  simp only [homeomorphOfUnique_eq_genLoopEquivOfUnique]
  exact HomotopyGroup.genLoopEquivOfUnique_transAt N q p

/-- The inverse of `GenLoop.homeomorphOfUnique N` sends `Path.refl x₀` to `GenLoop.const`. -/
@[scoped simp, scoped grind =]
theorem homeomorphOfUnique_symm_refl (N : Type v) [Unique N]
    {X : Type u} [TopologicalSpace X] {x₀ : X} :
    (GenLoop.homeomorphOfUnique N).symm (Path.refl x₀) = (GenLoop.const : GenLoop N X x₀) :=
  (GenLoop.homeomorphOfUnique N).symm_apply_eq.mpr (GenLoop.homeomorphOfUnique_const N).symm

/-- The inverse of `GenLoop.homeomorphOfUnique N` sends path concatenation `γ.trans δ` to
coordinate concatenation `GenLoop.transAt default` along `default : N`. -/
@[scoped simp, scoped grind =]
theorem homeomorphOfUnique_symm_trans (N : Type v) [DecidableEq N] [Unique N]
    {X : Type u} [TopologicalSpace X] {x₀ : X} (γ δ : LoopSpace X x₀) :
    (GenLoop.homeomorphOfUnique N).symm (γ.trans δ) =
      GenLoop.transAt default ((GenLoop.homeomorphOfUnique N).symm γ)
        ((GenLoop.homeomorphOfUnique N).symm δ) := by
  apply (GenLoop.homeomorphOfUnique N).symm_apply_eq.mpr
  rw [homeomorphOfUnique_transAt, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]

end SingletonCube

section LoopSpaceCongr

variable {Y : Type u} {Z : Type v} [TopologicalSpace Y] [TopologicalSpace Z] {y₀ : Y} {z₀ : Z}

/-- A basepoint-preserving homeomorphism `e : Y ≃ₜ Z` (`e y₀ = z₀`) induces a homeomorphism
`LoopSpace Y y₀ ≃ₜ LoopSpace Z z₀` of based path loop spaces by postcomposition via
`ContinuousMap.loopMap`. -/
def loopSpaceCongr (e : Y ≃ₜ Z) (he : e y₀ = z₀) : LoopSpace Y y₀ ≃ₜ LoopSpace Z z₀ where
  toFun := ContinuousMap.loopMap ⟨e, e.continuous⟩ he
  invFun := ContinuousMap.loopMap ⟨e.symm, e.symm.continuous⟩ (e.symm_apply_eq.mpr he.symm)
  left_inv p := by
    ext t
    simp only [ContinuousMap.loopMap_apply, ContinuousMap.coe_mk, Homeomorph.symm_apply_apply]
  right_inv q := by
    ext t
    simp only [ContinuousMap.loopMap_apply, ContinuousMap.coe_mk, Homeomorph.apply_symm_apply]
  continuous_toFun := (ContinuousMap.loopMap ⟨e, e.continuous⟩ he).continuous
  continuous_invFun :=
    (ContinuousMap.loopMap ⟨e.symm, e.symm.continuous⟩ (e.symm_apply_eq.mpr he.symm)).continuous

/-- Forward evaluation of `loopSpaceCongr` as `ContinuousMap.loopMap`. -/
theorem loopSpaceCongr_def (e : Y ≃ₜ Z) (he : e y₀ = z₀) (p : LoopSpace Y y₀) :
    loopSpaceCongr e he p = ContinuousMap.loopMap ⟨e, e.continuous⟩ he p := by
  rfl

/-- Evaluating `loopSpaceCongr e he p` at `t : I` postcomposes `p` with `e`. -/
@[simp, grind =]
theorem loopSpaceCongr_apply (e : Y ≃ₜ Z) (he : e y₀ = z₀) (p : LoopSpace Y y₀) (t : I) :
    loopSpaceCongr e he p t = e (p t) :=
  ContinuousMap.loopMap_apply ⟨e, e.continuous⟩ he p t

/-- Evaluating `(loopSpaceCongr e he).symm q` at `t : I` postcomposes `q` with `e.symm`. -/
@[simp, grind =]
theorem loopSpaceCongr_symm_apply (e : Y ≃ₜ Z) (he : e y₀ = z₀) (q : LoopSpace Z z₀) (t : I) :
    (loopSpaceCongr e he).symm q t = e.symm (q t) :=
  ContinuousMap.loopMap_apply ⟨e.symm, e.symm.continuous⟩ (e.symm_apply_eq.mpr he.symm) q t

/-- `loopSpaceCongr` sends the constant loop `Path.refl y₀` to `Path.refl z₀`. -/
@[simp, grind =]
theorem loopSpaceCongr_refl_path (e : Y ≃ₜ Z) (he : e y₀ = z₀) :
    loopSpaceCongr e he (Path.refl y₀) = Path.refl z₀ :=
  ContinuousMap.loopMap_refl ⟨e, e.continuous⟩ he

/-- The inverse `(loopSpaceCongr e he).symm` sends `Path.refl z₀` to `Path.refl y₀`. -/
@[simp, grind =]
theorem loopSpaceCongr_symm_refl_path (e : Y ≃ₜ Z) (he : e y₀ = z₀) :
    (loopSpaceCongr e he).symm (Path.refl z₀) = Path.refl y₀ :=
  ContinuousMap.loopMap_refl ⟨e.symm, e.symm.continuous⟩ (e.symm_apply_eq.mpr he.symm)

/-- `loopSpaceCongr` commutes with path concatenation `Path.trans`. -/
@[simp, grind =]
theorem loopSpaceCongr_trans (e : Y ≃ₜ Z) (he : e y₀ = z₀) (p q : LoopSpace Y y₀) :
    loopSpaceCongr e he (p.trans q) =
      (loopSpaceCongr e he p).trans (loopSpaceCongr e he q) :=
  ContinuousMap.loopMap_trans ⟨e, e.continuous⟩ he p q

/-- The inverse `(loopSpaceCongr e he).symm` commutes with path concatenation `Path.trans`. -/
@[simp, grind =]
theorem loopSpaceCongr_symm_trans (e : Y ≃ₜ Z) (he : e y₀ = z₀) (p q : LoopSpace Z z₀) :
    (loopSpaceCongr e he).symm (p.trans q) =
      ((loopSpaceCongr e he).symm p).trans ((loopSpaceCongr e he).symm q) :=
  ContinuousMap.loopMap_trans ⟨e.symm, e.symm.continuous⟩ (e.symm_apply_eq.mpr he.symm) p q

/-- `loopSpaceCongr` sends `Homeomorph.refl Y` to `Homeomorph.refl (LoopSpace Y y₀)`. -/
@[simp, grind =]
theorem loopSpaceCongr_refl {he : Homeomorph.refl Y y₀ = y₀} :
    loopSpaceCongr (Homeomorph.refl Y) he =
      Homeomorph.refl (LoopSpace Y y₀) := by
  ext p t
  rw [loopSpaceCongr_apply]
  rfl

/-- The inverse of `loopSpaceCongr e he` is `loopSpaceCongr e.symm` for the symmetric basepoint
equality. -/
theorem loopSpaceCongr_symm (e : Y ≃ₜ Z) (he : e y₀ = z₀) :
    (loopSpaceCongr e he).symm = loopSpaceCongr e.symm (e.symm_apply_eq.mpr he.symm) := by
  ext q t
  rw [loopSpaceCongr_symm_apply, loopSpaceCongr_apply]

end LoopSpaceCongr

/-- Functoriality of `loopSpaceCongr` under composition `e₁.trans e₂` of basepoint-preserving
homeomorphisms. -/
theorem loopSpaceCongr_trans_homeomorph {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {x₀ : X} {y₀ : Y} {z₀ : Z}
    (e₁ : X ≃ₜ Y) (he₁ : e₁ x₀ = y₀) (e₂ : Y ≃ₜ Z) (he₂ : e₂ y₀ = z₀) :
    loopSpaceCongr (e₁.trans e₂)
        ((e₁.trans_apply e₂ x₀).trans ((congrArg e₂ he₁).trans he₂)) =
      (loopSpaceCongr e₁ he₁).trans (loopSpaceCongr e₂ he₂) := by
  ext p t
  rw [loopSpaceCongr_apply, Homeomorph.trans_apply, Homeomorph.trans_apply, loopSpaceCongr_apply,
    loopSpaceCongr_apply]

section LoopHomeoTransport

variable {N : Type v} [DecidableEq N] {X : Type u} [TopologicalSpace X] {x₀ : X}

/-- Currying `GenLoop.const` via `GenLoop.toLoop` along coordinate `i` yields
`Path.refl GenLoop.const`. -/
@[scoped simp, scoped grind =]
theorem toLoop_const (i : N) :
    GenLoop.toLoop i (GenLoop.const : GenLoop N X x₀) = Path.refl GenLoop.const := by
  ext s tn
  rfl

/-- Currying `GenLoop.const` along coordinate `i` yields `Path.refl GenLoop.const`. -/
@[scoped grind =]
theorem loopHomeo_const (i : N) :
    GenLoop.loopHomeo i (GenLoop.const : GenLoop N X x₀) = Path.refl GenLoop.const :=
  toLoop_const i

/-- Currying via `GenLoop.toLoop` along coordinate `i` carries `GenLoop.transAt i p q` to outer
path concatenation. -/
@[scoped simp, scoped grind =]
theorem toLoop_transAt (i : N) (p q : GenLoop N X x₀) :
    GenLoop.toLoop i (GenLoop.transAt i p q) =
      (GenLoop.toLoop i p).trans (GenLoop.toLoop i q) := by
  rw [← GenLoop.fromLoop_trans_toLoop]
  exact GenLoop.to_from i ((GenLoop.toLoop i p).trans (GenLoop.toLoop i q))

/-- Currying along coordinate `i` carries `GenLoop.transAt i p q` to outer path concatenation. -/
@[scoped grind =]
theorem loopHomeo_transAt (i : N) (p q : GenLoop N X x₀) :
    GenLoop.loopHomeo i (GenLoop.transAt i p q) =
      (GenLoop.loopHomeo i p).trans (GenLoop.loopHomeo i q) :=
  toLoop_transAt i p q

/-- Currying along coordinate `i` carries `GenLoop.transAt j p q` in a distinct direction `j ≠ i`
to pointwise coordinate concatenation along `⟨j, hij⟩` in the slice cube. -/
theorem loopHomeo_transAt_ne {i j : N} (hij : j ≠ i) (p q : GenLoop N X x₀) (s : I) :
    GenLoop.loopHomeo i (GenLoop.transAt j p q) s =
      GenLoop.transAt ⟨j, hij⟩ (GenLoop.loopHomeo i p s) (GenLoop.loopHomeo i q s) := by
  ext tn
  have hins_j : Cube.insertAt i (s, tn) j = tn ⟨j, hij⟩ := by
    simp [Cube.insertAt, hij]
  have hupd : ∀ u : I, Function.update (Cube.insertAt i (s, tn)) j u =
      Cube.insertAt i (s, Function.update tn ⟨j, hij⟩ u) := by
    intro u
    ext k
    by_cases hk : k = i
    · subst hk
      simp [Cube.insertAt, hij.symm]
    · simp [Cube.insertAt, hk, Function.update_apply, Subtype.ext_iff]
  simp only [GenLoop.loopHomeo_apply, GenLoop.toLoop_apply, GenLoop.transAt, GenLoop.coe_copy,
    hins_j, hupd]

end LoopHomeoTransport

section FinTwo

/-- The nonzero complement `{ j : Fin 2 // j ≠ 0 }` in `Fin 2` has unique element `1`. -/
scoped instance instUniqueFinTwoNeZero : Unique { j : Fin 2 // j ≠ 0 } where
  default := ⟨1, by decide⟩
  uniq := fun ⟨j, hj⟩ ↦ by
    fin_cases j
    · exact False.elim (hj rfl)
    · rfl

/-- The default element of `{ j : Fin 2 // j ≠ 0 }` has underlying index `1 : Fin 2`. -/
@[scoped simp, scoped grind =]
theorem coe_default_finTwoNeZero : ((default : { j : Fin 2 // j ≠ 0 }) : Fin 2) = 1 :=
  rfl

variable {X : Type u} [TopologicalSpace X] {x₀ : X}

/-- Canonical homeomorphism `Ω^(Fin 2) X x₀ ≃ₜ Ω (Ω X x₀) (Path.refl x₀)` from `2`-dimensional
cube loops to the iterated based path loop space, obtained by currying coordinate `0 : Fin 2` via
`GenLoop.loopHomeo 0` and identifying the singleton slice `{ j : Fin 2 // j ≠ 0 }` with
`LoopSpace X x₀` via `GenLoop.homeomorphOfUnique` and `loopSpaceCongr`. -/
noncomputable def finTwoHomeoIteratedLoop :
    GenLoop (Fin 2) X x₀ ≃ₜ LoopSpace (LoopSpace X x₀) (Path.refl x₀) :=
  (GenLoop.loopHomeo (0 : Fin 2)).trans
    (loopSpaceCongr
      (GenLoop.homeomorphOfUnique { j : Fin 2 // j ≠ 0 })
      (GenLoop.homeomorphOfUnique_const { j : Fin 2 // j ≠ 0 }))

/-- Definitional decomposition of `finTwoHomeoIteratedLoop` as `GenLoop.loopHomeo 0` followed by
`loopSpaceCongr` of `GenLoop.homeomorphOfUnique`. -/
theorem finTwoHomeoIteratedLoop_def :
    (finTwoHomeoIteratedLoop :
        GenLoop (Fin 2) X x₀ ≃ₜ LoopSpace (LoopSpace X x₀) (Path.refl x₀)) =
      (GenLoop.loopHomeo (0 : Fin 2)).trans
        (loopSpaceCongr
          (GenLoop.homeomorphOfUnique { j : Fin 2 // j ≠ 0 })
          (GenLoop.homeomorphOfUnique_const { j : Fin 2 // j ≠ 0 })) := by
  rfl

/-- Evaluating `finTwoHomeoIteratedLoop p` at outer parameter `s : I` and inner parameter `t : I`
evaluates `p` at `![s, t]`. -/
@[simp, grind =]
theorem finTwoHomeoIteratedLoop_apply (p : GenLoop (Fin 2) X x₀) (s t : I) :
    finTwoHomeoIteratedLoop p s t = p ![s, t] := by
  rw [finTwoHomeoIteratedLoop_def, Homeomorph.trans_apply, loopSpaceCongr_apply,
    GenLoop.homeomorphOfUnique_apply, GenLoop.loopHomeo_apply, GenLoop.toLoop_apply]
  congr 1
  ext i
  fin_cases i <;> simp [Cube.insertAt]

/-- Evaluating `finTwoHomeoIteratedLoop.symm q` at `c : Fin 2 → I` evaluates `q` at outer
coordinate `c 0` and inner coordinate `c 1`. -/
@[simp, grind =]
theorem finTwoHomeoIteratedLoop_symm_apply
    (q : LoopSpace (LoopSpace X x₀) (Path.refl x₀)) (c : Fin 2 → I) :
    finTwoHomeoIteratedLoop.symm q c = q (c 0) (c 1) := by
  have hc : c = ![c 0, c 1] := by
    ext i
    fin_cases i <;> rfl
  nth_rw 1 [hc]
  rw [← finTwoHomeoIteratedLoop_apply, Homeomorph.apply_symm_apply]

/-- `finTwoHomeoIteratedLoop` sends `GenLoop.const` to `Path.refl (Path.refl x₀)`. -/
@[simp, grind =]
theorem finTwoHomeoIteratedLoop_const :
    finTwoHomeoIteratedLoop (GenLoop.const : GenLoop (Fin 2) X x₀) =
      Path.refl (Path.refl x₀) := by
  rw [finTwoHomeoIteratedLoop_def, Homeomorph.trans_apply, loopHomeo_const,
    loopSpaceCongr_refl_path]

/-- `finTwoHomeoIteratedLoop.symm` sends `Path.refl (Path.refl x₀)` to `GenLoop.const`. -/
@[simp, grind =]
theorem finTwoHomeoIteratedLoop_symm_refl :
    finTwoHomeoIteratedLoop.symm (Path.refl (Path.refl x₀)) =
      (GenLoop.const : GenLoop (Fin 2) X x₀) :=
  finTwoHomeoIteratedLoop.symm_apply_eq.mpr finTwoHomeoIteratedLoop_const.symm

/-- `finTwoHomeoIteratedLoop` carries coordinate-`0` concatenation `GenLoop.transAt 0 p q` to
outer path concatenation of iterated loops. -/
@[simp, grind =]
theorem finTwoHomeoIteratedLoop_transAt_zero (p q : GenLoop (Fin 2) X x₀) :
    finTwoHomeoIteratedLoop (GenLoop.transAt 0 p q) =
      (finTwoHomeoIteratedLoop p).trans (finTwoHomeoIteratedLoop q) := by
  rw [finTwoHomeoIteratedLoop_def, Homeomorph.trans_apply, loopHomeo_transAt,
    loopSpaceCongr_trans]
  rfl

/-- `finTwoHomeoIteratedLoop` carries coordinate-`1` concatenation `GenLoop.transAt 1 p q` at each
outer parameter `s : I` to inner path concatenation
`(finTwoHomeoIteratedLoop p s).trans (finTwoHomeoIteratedLoop q s)`. -/
@[simp, grind =]
theorem finTwoHomeoIteratedLoop_transAt_one (p q : GenLoop (Fin 2) X x₀) (s : I) :
    finTwoHomeoIteratedLoop (GenLoop.transAt 1 p q) s =
      (finTwoHomeoIteratedLoop p s).trans (finTwoHomeoIteratedLoop q s) := by
  have hdef : (⟨1, by decide⟩ : { j : Fin 2 // j ≠ 0 }) = default :=
    Unique.eq_default _
  ext t
  have hslice := congrArg
    (fun r ↦ GenLoop.homeomorphOfUnique { j : Fin 2 // j ≠ 0 } r t)
    (loopHomeo_transAt_ne (by decide : (1 : Fin 2) ≠ 0) p q s)
  rw [hdef, homeomorphOfUnique_transAt] at hslice
  simpa only [finTwoHomeoIteratedLoop_def, Homeomorph.trans_apply, loopSpaceCongr_apply] using
    hslice

/-- Strict point-set middle-four interchange on `Ω^(Fin 2) X x₀`:
`(a *_1 b) *_0 (c *_1 d) = (a *_0 c) *_1 (b *_0 d)`. -/
theorem finTwo_transAt_interchange (a b c d : GenLoop (Fin 2) X x₀) :
    GenLoop.transAt 0 (GenLoop.transAt 1 a b) (GenLoop.transAt 1 c d) =
      GenLoop.transAt 1 (GenLoop.transAt 0 a c) (GenLoop.transAt 0 b d) :=
  GenLoop.transAt_distrib (by decide : (0 : Fin 2) ≠ 1) a b c d

end FinTwo

/-- Nontriviality witness: on `ℝ` based at `0`, the interior bubble
`c ↦ c₀(1 - c₀) c₁(1 - c₁)` vanishes on `Cube.boundary (Fin 2)` and differs from `GenLoop.const`
at `(1/2, 1/2)`. -/
theorem exists_ne_const_finTwo_real :
    ∃ p : GenLoop (Fin 2) ℝ 0, p ≠ GenLoop.const := by
  refine ⟨⟨⟨fun c ↦ (c 0 : ℝ) * (1 - (c 0 : ℝ)) * ((c 1 : ℝ) * (1 - (c 1 : ℝ))), by fun_prop⟩,
    ?_⟩, ?_⟩
  · rintro c ⟨i, hi | hi⟩ <;> fin_cases i <;> simp_all
  · intro h
    have heval := congrArg (fun p : GenLoop (Fin 2) ℝ 0 ↦
      p (fun _ ↦ ⟨1 / 2, by constructor <;> norm_num⟩)) h
    change (1 / 2 : ℝ) * (1 - 1 / 2) * ((1 / 2 : ℝ) * (1 - 1 / 2)) = 0 at heval
    norm_num at heval

section IteratedLoopSpaceBridge

open TauCeti (BasedTopologicalSpace)

/-- For any based topological space `X`, `TauCeti`'s `X.iteratedLoopSpaceHomeomorph 2` coincides
strictly with `finTwoHomeoIteratedLoop.symm`. -/
theorem iteratedLoopSpaceHomeomorph_two_eq_finTwoHomeoIteratedLoop_symm
    (X : BasedTopologicalSpace.{u}) :
    X.iteratedLoopSpaceHomeomorph 2 =
      (finTwoHomeoIteratedLoop (X := X.carrier) (x₀ := X.basepoint)).symm := by
  ext q c
  exact (TauCeti.BasedTopologicalSpace.iteratedLoopSpaceHomeomorph_two_apply X q c).trans
    (finTwoHomeoIteratedLoop_symm_apply q c).symm

/-- The inverse `(X.iteratedLoopSpaceHomeomorph 2).symm` coincides strictly with
`finTwoHomeoIteratedLoop`. -/
theorem iteratedLoopSpaceHomeomorph_two_symm_eq_finTwoHomeoIteratedLoop
    (X : BasedTopologicalSpace.{u}) :
    (X.iteratedLoopSpaceHomeomorph 2).symm =
      finTwoHomeoIteratedLoop (X := X.carrier) (x₀ := X.basepoint) :=
  (congrArg Homeomorph.symm
    (iteratedLoopSpaceHomeomorph_two_eq_finTwoHomeoIteratedLoop_symm X)).trans
    (Homeomorph.symm_symm _)

end IteratedLoopSpaceBridge

section HomotopyGroupMul

/-- Whenever the cube index type `N` is nontrivial, Eckmann–Hilton commutativity of
`HomotopyGroup N X x₀` eliminates the operand reversal in `HomotopyGroup.mul_spec`, giving
`⟦p⟧ * ⟦q⟧ = ⟦GenLoop.transAt i p q⟧` along every coordinate `i : N`. -/
theorem mul_mk_of_nontrivial {N : Type v} [DecidableEq N] [Nontrivial N]
    {X : Type u} [TopologicalSpace X] {x₀ : X} (i : N) (p q : GenLoop N X x₀) :
    HMul.hMul (α := HomotopyGroup N X x₀) (β := HomotopyGroup N X x₀) ⟦p⟧ ⟦q⟧ =
      ⟦GenLoop.transAt i p q⟧ := by
  let a : HomotopyGroup N X x₀ := ⟦p⟧
  let b : HomotopyGroup N X x₀ := ⟦q⟧
  exact (mul_comm a b).trans (HomotopyGroup.mul_spec (i := i))

/-- In the second homotopy group `π_2(X, x₀) = HomotopyGroup.Pi 2 X x₀`, group multiplication is
represented without reversal by coordinate concatenation along either `i = 0` or `i = 1`:
`⟦p⟧ * ⟦q⟧ = ⟦GenLoop.transAt i p q⟧`. -/
theorem piTwo_mul_mk {X : Type u} [TopologicalSpace X] {x₀ : X}
    (i : Fin 2) (p q : GenLoop (Fin 2) X x₀) :
    HMul.hMul (α := HomotopyGroup.Pi 2 X x₀) (β := HomotopyGroup.Pi 2 X x₀) ⟦p⟧ ⟦q⟧ =
      ⟦GenLoop.transAt i p q⟧ :=
  mul_mk_of_nontrivial i p q

/-- Horizontal and vertical `2`-loop concatenations define the same homotopy class in
`π_2(X, x₀)`: `⟦GenLoop.transAt 0 p q⟧ = ⟦GenLoop.transAt 1 p q⟧`. -/
theorem piTwo_transAt_zero_eq_transAt_one {X : Type u} [TopologicalSpace X] {x₀ : X}
    (p q : GenLoop (Fin 2) X x₀) :
    (⟦GenLoop.transAt 0 p q⟧ : HomotopyGroup.Pi 2 X x₀) = ⟦GenLoop.transAt 1 p q⟧ := by
  rw [← piTwo_mul_mk 0 p q, piTwo_mul_mk 1 p q]

end HomotopyGroupMul

end PaperLib.AlgebraicTopology.LoopSpace
