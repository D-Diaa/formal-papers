/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Invertible.Defs
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.SymmDiff

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.InjSurj
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Basic.Finite.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rank-2 Torus Weights, Partial Algebraic Shifts, Companion Reflections, and Breuil's Slope Bound

This module develops the combinatorial weight and slope infrastructure for rank-2 ($\mathrm{GL}_2$)
$p$-adic automorphic eigencurves and eigenvarieties over an embedding index set $\iota$:

* **Rank-2 diagonal torus character weights** (`PaperLib.AutomorphicForm.TorusCharacterWeight`):
  pairs $(\mathrm{wt}_1, \mathrm{wt}_2) \in (\iota \to R)^2$ with pointwise abelian-group and module
  structures, total weight $\mathrm{wt}_{\mathrm{tot}}(w, \sigma) = \mathrm{wt}_1(\sigma) +
  \mathrm{wt}_2(\sigma)$, and relative weight $\mathrm{wt}_{\mathrm{rel}}(w, \sigma) =
  \mathrm{wt}_1(\sigma) - \mathrm{wt}_2(\sigma)$.
* **Partial algebraic weight shifts and Hodge–Tate pairs**
  (`PaperLib.AutomorphicForm.partialWeightShift`,
  `PaperLib.AutomorphicForm.hodgeTateWeightPair`): defined without integer-division truncation over
  any commutative ring $R$ with $2$ invertible, together with their exact integral
  parity-compatibility predicate `PaperLib.AutomorphicForm.IsCompatibleParityWeight`
  ($k_\sigma \equiv w \pmod 2$ on $J$ and $w$ even off $J$) and integral lifts
  `PaperLib.AutomorphicForm.intPartialWeightShift` and
  `PaperLib.AutomorphicForm.intHodgeTateWeightPair`.
* **Dominant weights and $S$-companion reflections**
  (`PaperLib.AutomorphicForm.dominantEmbeddingSet`, `PaperLib.AutomorphicForm.IsDominantWeight`,
  `PaperLib.AutomorphicForm.companionWeight`, `PaperLib.AutomorphicForm.companionWeightEquiv`):
  the Weyl dot-action reflection $(\mathrm{wt}_1, \mathrm{wt}_2) \mapsto (\mathrm{wt}_2 - 1,
  \mathrm{wt}_1 + 1)$ on $S \subseteq \iota$, symmetric-difference composition law, total-weight
  invariance, and compatibility with $k_\sigma \mapsto 2 - k_\sigma$ on partial algebraic weight
  shifts.
* **Breuil's numerical $U_\wp$-slope companion-exclusion inequality**
  (`PaperLib.AutomorphicForm.HasCompanionPoint`,
  `PaperLib.AutomorphicForm.SatisfiesBreuilSlopeBound`,
  `PaperLib.AutomorphicForm.not_hasCompanionPoint_of_breuilSlopeBound`): proved over any ordered
  ring $R$ (such as $\mathbb{Z}$, $\mathbb{Q}$, or $\mathbb{R}$) under standard Lean axioms.

## Main declarations

- `PaperLib.AutomorphicForm.TorusCharacterWeight`,
  `PaperLib.AutomorphicForm.TorusCharacterWeight.equivProd`,
  `PaperLib.AutomorphicForm.TorusCharacterWeight.map`,
  `PaperLib.AutomorphicForm.TorusCharacterWeight.totalWeight`,
  `PaperLib.AutomorphicForm.TorusCharacterWeight.relWeight`
- `PaperLib.AutomorphicForm.partialWeightShift`,
  `PaperLib.AutomorphicForm.hodgeTateWeightPair`,
  `PaperLib.AutomorphicForm.IsCompatibleParityWeight`,
  `PaperLib.AutomorphicForm.intPartialWeightShift`,
  `PaperLib.AutomorphicForm.intHodgeTateWeightPair`
- `PaperLib.AutomorphicForm.dominantEmbeddingSet`,
  `PaperLib.AutomorphicForm.IsDominantWeight`,
  `PaperLib.AutomorphicForm.companionWeight`,
  `PaperLib.AutomorphicForm.companionWeightEquiv`,
  `PaperLib.AutomorphicForm.companionWeight_symmDiff`,
  `PaperLib.AutomorphicForm.companionWeight_partialWeightShift_of_subset`
- `PaperLib.AutomorphicForm.HasCompanionPoint`,
  `PaperLib.AutomorphicForm.SatisfiesBreuilSlopeBound`,
  `PaperLib.AutomorphicForm.not_hasCompanionPoint_of_breuilSlopeBound`

## References

- R. Coleman and B. Mazur, *The Eigencurve*, in *Galois Representations in Arithmetic Algebraic
  Geometry* (Cambridge Univ. Press, 1998), `doi:10.1017/cbo9780511662010.003`.
- G. Chenevier, *Familles $p$-adiques de formes automorphes pour $\mathrm{GL}_n$*, J. Reine Angew.
  Math. **570** (2004), 143–217, `doi:10.1515/crll.2004.031`.
- M. Emerton, *On the interpolation of systems of eigenvalues attached to automorphic Hecke
  eigenforms*, Invent. Math. **164** (2006), 1–84, `doi:10.1007/s00222-005-0448-x`.
- K. Buzzard, *Eigenvarieties*, in *L-Functions and Galois Representations* (Cambridge Univ. Press,
  2007), `doi:10.1017/cbo9780511721267.004`.
- J. Bellaïche and G. Chenevier, *Families of Galois representations and Selmer groups*,
  Astérisque **324** (2009), `doi:10.24033/ast.782`.
-/

public section

namespace PaperLib.AutomorphicForm

section TorusCharacterWeights

/-- Rank-2 ($\mathrm{GL}_2$) diagonal torus character weight $(\mathrm{wt}_1, \mathrm{wt}_2) \in
(\iota \to R)^2$ indexed by an embedding set $\iota$ with values in $R$. -/
@[ext]
structure TorusCharacterWeight (ι : Type*) (R : Type*) where
  /-- First diagonal torus weight component $\sigma \mapsto \mathrm{wt}_1(\sigma)$. -/
  wt1 : ι → R
  /-- Second diagonal torus weight component $\sigma \mapsto \mathrm{wt}_2(\sigma)$. -/
  wt2 : ι → R

namespace TorusCharacterWeight

variable {ι R S : Type*}

/-- First component of `TorusCharacterWeight.mk wt1 wt2`. -/
@[simp] lemma mk_wt1 (wt1 wt2 : ι → R) : (mk wt1 wt2).wt1 = wt1 := rfl

/-- Second component of `TorusCharacterWeight.mk wt1 wt2`. -/
@[simp] lemma mk_wt2 (wt1 wt2 : ι → R) : (mk wt1 wt2).wt2 = wt2 := rfl

/-- Coordinate equivalence `TorusCharacterWeight ι R ≃ (ι → R) × (ι → R)`. -/
@[expose] def equivProd : TorusCharacterWeight ι R ≃ (ι → R) × (ι → R) :=
  ⟨fun u ↦ (u.wt1, u.wt2), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- First projection of `TorusCharacterWeight.equivProd u`. -/
@[simp, grind =] lemma equivProd_fst (u : TorusCharacterWeight ι R) : (equivProd u).1 = u.wt1 := rfl

/-- Second projection of `TorusCharacterWeight.equivProd u`. -/
@[simp, grind =] lemma equivProd_snd (u : TorusCharacterWeight ι R) : (equivProd u).2 = u.wt2 := rfl

/-- First weight component of `TorusCharacterWeight.equivProd.symm p`. -/
@[simp, grind =]
lemma equivProd_symm_wt1 (p : (ι → R) × (ι → R)) : (equivProd.symm p).wt1 = p.1 := rfl

/-- Second weight component of `TorusCharacterWeight.equivProd.symm p`. -/
@[simp, grind =]
lemma equivProd_symm_wt2 (p : (ι → R) × (ι → R)) : (equivProd.symm p).wt2 = p.2 := rfl

/-- Pushforward of a rank-2 torus character weight along a coefficient map `f : R → S`. -/
@[expose] def map (f : R → S) (w : TorusCharacterWeight ι R) : TorusCharacterWeight ι S :=
  ⟨fun σ ↦ f (w.wt1 σ), fun σ ↦ f (w.wt2 σ)⟩

/-- First component of `TorusCharacterWeight.map f w`. -/
@[simp, grind =] lemma map_wt1 (f : R → S) (w : TorusCharacterWeight ι R) (σ : ι) :
    (w.map f).wt1 σ = f (w.wt1 σ) := rfl

/-- Second component of `TorusCharacterWeight.map f w`. -/
@[simp, grind =] lemma map_wt2 (f : R → S) (w : TorusCharacterWeight ι R) (σ : ι) :
    (w.map f).wt2 σ = f (w.wt2 σ) := rfl

/-- Mapping along `id` fixes every torus character weight. -/
@[simp] lemma map_id (w : TorusCharacterWeight ι R) : w.map id = w := rfl

/-- Functoriality of `TorusCharacterWeight.map` under function composition. -/
lemma map_comp {T : Type*} (g : S → T) (f : R → S) (w : TorusCharacterWeight ι R) :
    w.map (g ∘ f) = (w.map f).map g := rfl

/-- Zero torus character weight. -/
instance instZero [Zero R] : Zero (TorusCharacterWeight ι R) := ⟨⟨0, 0⟩⟩

/-- First weight component of `0 : TorusCharacterWeight ι R`. -/
@[simp, grind =] lemma zero_wt1 [Zero R] (σ : ι) : (0 : TorusCharacterWeight ι R).wt1 σ = 0 := rfl

/-- Second weight component of `0 : TorusCharacterWeight ι R`. -/
@[simp, grind =] lemma zero_wt2 [Zero R] (σ : ι) : (0 : TorusCharacterWeight ι R).wt2 σ = 0 := rfl

/-- Pointwise addition of torus character weights. -/
instance instAdd [Add R] : Add (TorusCharacterWeight ι R) :=
  ⟨fun u v ↦ ⟨u.wt1 + v.wt1, u.wt2 + v.wt2⟩⟩

/-- First weight component of `u + v`. -/
@[simp, grind =] lemma add_wt1 [Add R] (u v : TorusCharacterWeight ι R) (σ : ι) :
    (u + v).wt1 σ = u.wt1 σ + v.wt1 σ := rfl

/-- Second weight component of `u + v`. -/
@[simp, grind =] lemma add_wt2 [Add R] (u v : TorusCharacterWeight ι R) (σ : ι) :
    (u + v).wt2 σ = u.wt2 σ + v.wt2 σ := rfl

/-- Pointwise negation of torus character weights. -/
instance instNeg [Neg R] : Neg (TorusCharacterWeight ι R) :=
  ⟨fun u ↦ ⟨-u.wt1, -u.wt2⟩⟩

/-- First weight component of `-u`. -/
@[simp, grind =] lemma neg_wt1 [Neg R] (u : TorusCharacterWeight ι R) (σ : ι) :
    (-u).wt1 σ = -u.wt1 σ := rfl

/-- Second weight component of `-u`. -/
@[simp, grind =] lemma neg_wt2 [Neg R] (u : TorusCharacterWeight ι R) (σ : ι) :
    (-u).wt2 σ = -u.wt2 σ := rfl

/-- Pointwise subtraction of torus character weights. -/
instance instSub [Sub R] : Sub (TorusCharacterWeight ι R) :=
  ⟨fun u v ↦ ⟨u.wt1 - v.wt1, u.wt2 - v.wt2⟩⟩

/-- First weight component of `u - v`. -/
@[simp, grind =] lemma sub_wt1 [Sub R] (u v : TorusCharacterWeight ι R) (σ : ι) :
    (u - v).wt1 σ = u.wt1 σ - v.wt1 σ := rfl

/-- Second weight component of `u - v`. -/
@[simp, grind =] lemma sub_wt2 [Sub R] (u v : TorusCharacterWeight ι R) (σ : ι) :
    (u - v).wt2 σ = u.wt2 σ - v.wt2 σ := rfl

/-- Pointwise scalar action on torus character weights. -/
instance instSMul [SMul S R] : SMul S (TorusCharacterWeight ι R) :=
  ⟨fun c u ↦ ⟨c • u.wt1, c • u.wt2⟩⟩

/-- First weight component of `c • u`. -/
@[simp, grind =] lemma smul_wt1 [SMul S R] (c : S) (u : TorusCharacterWeight ι R)
    (σ : ι) : (c • u).wt1 σ = c • u.wt1 σ := rfl

/-- Second weight component of `c • u`. -/
@[simp, grind =] lemma smul_wt2 [SMul S R] (c : S) (u : TorusCharacterWeight ι R)
    (σ : ι) : (c • u).wt2 σ = c • u.wt2 σ := rfl

/-- Pointwise additive commutative monoid structure on `TorusCharacterWeight`. -/
instance instAddCommMonoid [AddCommMonoid R] :
    AddCommMonoid (TorusCharacterWeight ι R) :=
  equivProd.injective.addCommMonoid equivProd rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Pointwise additive commutative group structure on `TorusCharacterWeight`. -/
instance instAddCommGroup [AddCommGroup R] :
    AddCommGroup (TorusCharacterWeight ι R) :=
  equivProd.injective.addCommGroup equivProd rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Pointwise $S$-module structure on `TorusCharacterWeight`. -/
instance instModule [Semiring S] [AddCommMonoid R] [Module S R] :
    Module S (TorusCharacterWeight ι R) where
  one_smul u := by ext <;> simp
  mul_smul c₁ c₂ u := by ext <;> simp [mul_smul]
  smul_zero c := by ext <;> simp
  smul_add c u v := by ext <;> simp [smul_add]
  add_smul c₁ c₂ u := by ext <;> simp [add_smul]
  zero_smul u := by ext <;> simp

/-- Total weight $\mathrm{wt}_1(\sigma) + \mathrm{wt}_2(\sigma)$ at $\sigma \in \iota$. -/
@[expose] def totalWeight [Add R] (w : TorusCharacterWeight ι R) (σ : ι) : R := w.wt1 σ + w.wt2 σ

/-- Evaluation formula for `TorusCharacterWeight.totalWeight`. -/
@[simp, grind =] lemma totalWeight_apply [Add R] (w : TorusCharacterWeight ι R) (σ : ι) :
    w.totalWeight σ = w.wt1 σ + w.wt2 σ := rfl

/-- Relative weight $\mathrm{wt}_1(\sigma) - \mathrm{wt}_2(\sigma)$ at $\sigma \in \iota$. -/
@[expose] def relWeight [Sub R] (w : TorusCharacterWeight ι R) (σ : ι) : R := w.wt1 σ - w.wt2 σ

/-- Evaluation formula for `TorusCharacterWeight.relWeight`. -/
@[simp, grind =] lemma relWeight_apply [Sub R] (w : TorusCharacterWeight ι R) (σ : ι) :
    w.relWeight σ = w.wt1 σ - w.wt2 σ := rfl

/-- Total weight commutes with a ring homomorphism pushforward. -/
@[simp] lemma totalWeight_map [Ring R] [Ring S] (f : R →+* S) (w : TorusCharacterWeight ι R)
    (σ : ι) : (w.map f).totalWeight σ = f (w.totalWeight σ) := by
  simp [map_add]

/-- Relative weight commutes with a ring homomorphism pushforward. -/
@[simp] lemma relWeight_map [Ring R] [Ring S] (f : R →+* S) (w : TorusCharacterWeight ι R)
    (σ : ι) : (w.map f).relWeight σ = f (w.relWeight σ) := by
  simp [map_sub]

end TorusCharacterWeight

end TorusCharacterWeights

section PartialWeightShifts

section OverInvertibleTwo

variable {ι R : Type*} [CommRing R] [Invertible (2 : R)]

/-- Partial algebraic weight shift $\chi(\underline{k}_J, w)$ over any commutative ring $R$ with
$2$ invertible: at $\sigma \in J$ it equals
$(\frac{1}{2}(k_\sigma - w - 2), \frac{1}{2}(2 - k_\sigma - w))$, and at $\sigma \notin J$ it
equals $(-\frac{1}{2}w, -\frac{1}{2}w)$. -/
noncomputable def partialWeightShift (J : Set ι) (k : ι → R) (w : R) :
    TorusCharacterWeight ι R := by
  classical exact
    ⟨fun σ ↦ if σ ∈ J then ⅟(2 : R) * (k σ - w - 2) else -(⅟(2 : R) * w),
     fun σ ↦ if σ ∈ J then ⅟(2 : R) * (2 - k σ - w) else -(⅟(2 : R) * w)⟩

/-- First component of `partialWeightShift` at $\sigma \in J$. -/
@[simp, grind =] lemma partialWeightShift_wt1_of_mem {J : Set ι} (k : ι → R) (w : R) {σ : ι}
    (hσ : σ ∈ J) : (partialWeightShift J k w).wt1 σ = ⅟(2 : R) * (k σ - w - 2) := by
  simp [partialWeightShift, hσ]

/-- First component of `partialWeightShift` at $\sigma \notin J$. -/
@[simp, grind =] lemma partialWeightShift_wt1_of_notMem {J : Set ι} (k : ι → R) (w : R) {σ : ι}
    (hσ : σ ∉ J) : (partialWeightShift J k w).wt1 σ = -(⅟(2 : R) * w) := by
  simp [partialWeightShift, hσ]

/-- Second component of `partialWeightShift` at $\sigma \in J$. -/
@[simp, grind =] lemma partialWeightShift_wt2_of_mem {J : Set ι} (k : ι → R) (w : R) {σ : ι}
    (hσ : σ ∈ J) : (partialWeightShift J k w).wt2 σ = ⅟(2 : R) * (2 - k σ - w) := by
  simp [partialWeightShift, hσ]

/-- Second component of `partialWeightShift` at $\sigma \notin J$. -/
@[simp, grind =] lemma partialWeightShift_wt2_of_notMem {J : Set ι} (k : ι → R) (w : R) {σ : ι}
    (hσ : σ ∉ J) : (partialWeightShift J k w).wt2 σ = -(⅟(2 : R) * w) := by
  simp [partialWeightShift, hσ]

/-- Hodge–Tate weight pair $\underline{h}(k, w) = (\frac{1}{2}(w - k_\sigma + 2),
\frac{1}{2}(w + k_\sigma))$ over any commutative ring $R$ with $2$ invertible. -/
@[expose] def hodgeTateWeightPair (k : ι → R) (w : R) : TorusCharacterWeight ι R :=
  ⟨fun σ ↦ ⅟(2 : R) * (w - k σ + 2), fun σ ↦ ⅟(2 : R) * (w + k σ)⟩

/-- First component of `hodgeTateWeightPair`. -/
@[simp, grind =] lemma hodgeTateWeightPair_wt1 (k : ι → R) (w : R) (σ : ι) :
    (hodgeTateWeightPair k w).wt1 σ = ⅟(2 : R) * (w - k σ + 2) := rfl

/-- Second component of `hodgeTateWeightPair`. -/
@[simp, grind =] lemma hodgeTateWeightPair_wt2 (k : ι → R) (w : R) (σ : ι) :
    (hodgeTateWeightPair k w).wt2 σ = ⅟(2 : R) * (w + k σ) := rfl

/-- Off $J$, the relative weight of `partialWeightShift` vanishes. -/
theorem relWeight_partialWeightShift_of_notMem (J : Set ι) (k : ι → R) (w : R) {σ : ι}
    (hσ : σ ∉ J) : (partialWeightShift J k w).relWeight σ = 0 := by
  simp [hσ]

/-- For $\sigma \in J$, $\mathrm{wt}_{\mathrm{tot}}(\chi(\underline{k}_J, w), \sigma) = -w$. -/
theorem totalWeight_partialWeightShift_of_mem (J : Set ι) (k : ι → R) (w : R) {σ : ι}
    (hσ : σ ∈ J) : (partialWeightShift J k w).totalWeight σ = -w := by
  simp only [TorusCharacterWeight.totalWeight_apply, partialWeightShift_wt1_of_mem _ _ hσ,
    partialWeightShift_wt2_of_mem _ _ hσ]
  calc
    ⅟(2 : R) * (k σ - w - 2) + ⅟(2 : R) * (2 - k σ - w) = -(⅟(2 : R) * 2 * w) := by ring
    _ = -w := by rw [invOf_mul_self, one_mul]

/-- For $\sigma \notin J$, $\mathrm{wt}_{\mathrm{tot}}(\chi(\underline{k}_J, w), \sigma) = -w$. -/
theorem totalWeight_partialWeightShift_of_notMem (J : Set ι) (k : ι → R) (w : R) {σ : ι}
    (hσ : σ ∉ J) : (partialWeightShift J k w).totalWeight σ = -w := by
  simp only [TorusCharacterWeight.totalWeight_apply, partialWeightShift_wt1_of_notMem _ _ hσ,
    partialWeightShift_wt2_of_notMem _ _ hσ]
  calc
    -(⅟(2 : R) * w) + -(⅟(2 : R) * w) = -(⅟(2 : R) * 2 * w) := by ring
    _ = -w := by rw [invOf_mul_self, one_mul]

/-- Total weight $\chi(\underline{k}_J, w).\mathrm{totalWeight}\, \sigma = -w$ for all $\sigma$. -/
theorem totalWeight_partialWeightShift (J : Set ι) (k : ι → R) (w : R) (σ : ι) :
    (partialWeightShift J k w).totalWeight σ = -w := by
  by_cases hσ : σ ∈ J
  · exact totalWeight_partialWeightShift_of_mem J k w hσ
  · exact totalWeight_partialWeightShift_of_notMem J k w hσ

/-- Relative weight $\chi(\underline{k}_J, w).\mathrm{relWeight}\, \sigma = k_\sigma - 2$ on
$J$. -/
theorem relWeight_partialWeightShift_of_mem (J : Set ι) (k : ι → R) (w : R) {σ : ι}
    (hσ : σ ∈ J) : (partialWeightShift J k w).relWeight σ = k σ - 2 := by
  simp only [TorusCharacterWeight.relWeight_apply, partialWeightShift_wt1_of_mem _ _ hσ,
    partialWeightShift_wt2_of_mem _ _ hσ]
  calc
    ⅟(2 : R) * (k σ - w - 2) - ⅟(2 : R) * (2 - k σ - w) =
        ⅟(2 : R) * 2 * (k σ - 2) := by ring
    _ = k σ - 2 := by rw [invOf_mul_self, one_mul]

/-- Total Hodge–Tate weight $h_{1,\sigma} + h_{2,\sigma} = w + 1$ for every $\sigma \in \iota$. -/
theorem totalWeight_hodgeTateWeightPair (k : ι → R) (w : R) (σ : ι) :
    (hodgeTateWeightPair k w).totalWeight σ = w + 1 := by
  simp only [TorusCharacterWeight.totalWeight_apply, hodgeTateWeightPair_wt1,
    hodgeTateWeightPair_wt2]
  calc
    ⅟(2 : R) * (w - k σ + 2) + ⅟(2 : R) * (w + k σ) = ⅟(2 : R) * 2 * (w + 1) := by ring
    _ = w + 1 := by rw [invOf_mul_self, one_mul]

/-- Hodge–Tate weight spread $h_{2,\sigma} - h_{1,\sigma} = k_\sigma - 1$ for every
$\sigma \in \iota$. -/
theorem hodgeTateWeightPair_wt2_sub_wt1 (k : ι → R) (w : R) (σ : ι) :
    (hodgeTateWeightPair k w).wt2 σ - (hodgeTateWeightPair k w).wt1 σ = k σ - 1 := by
  simp only [hodgeTateWeightPair_wt1, hodgeTateWeightPair_wt2]
  calc
    ⅟(2 : R) * (w + k σ) - ⅟(2 : R) * (w - k σ + 2) = ⅟(2 : R) * 2 * (k σ - 1) := by ring
    _ = k σ - 1 := by rw [invOf_mul_self, one_mul]

/-- On $J$, the first component of `partialWeightShift` equals $-h_{1, \sigma}$. -/
theorem partialWeightShift_wt1_eq_neg_hodgeTate_of_mem {J : Set ι} (k : ι → R) (w : R) {σ : ι}
    (hσ : σ ∈ J) : (partialWeightShift J k w).wt1 σ = -(hodgeTateWeightPair k w).wt1 σ := by
  simp only [partialWeightShift_wt1_of_mem _ _ hσ, hodgeTateWeightPair_wt1]; ring

/-- On $J$, the second component of `partialWeightShift` equals $1 - h_{2, \sigma}$. -/
theorem partialWeightShift_wt2_eq_one_sub_hodgeTate_of_mem {J : Set ι} (k : ι → R) (w : R) {σ : ι}
    (hσ : σ ∈ J) :
    (partialWeightShift J k w).wt2 σ = 1 - (hodgeTateWeightPair k w).wt2 σ := by
  simp only [partialWeightShift_wt2_of_mem _ _ hσ, hodgeTateWeightPair_wt2]
  calc
    ⅟(2 : R) * (2 - k σ - w) = ⅟(2 : R) * 2 - ⅟(2 : R) * (w + k σ) := by ring
    _ = 1 - ⅟(2 : R) * (w + k σ) := by rw [invOf_mul_self]

end OverInvertibleTwo

section IntegralParity

variable {ι : Type*}

/-- Exact parity compatibility for integrality of the partial weight shift
$\chi(\underline{k}_J, w)$: $k_\sigma \equiv w \pmod{2}$ for every $\sigma \in J$, and $w$ is
even whenever $J \neq \iota$ (i.e., at any $\sigma \notin J$). -/
@[expose] def IsCompatibleParityWeight (J : Set ι) (k : ι → ℤ) (w : ℤ) : Prop :=
  (∀ σ ∈ J, k σ ≡ w [ZMOD 2]) ∧ (∀ σ ∉ J, Even w)

/-- Unpacked characterization of `IsCompatibleParityWeight`. -/
@[grind =] lemma isCompatibleParityWeight_iff {J : Set ι} {k : ι → ℤ} {w : ℤ} :
    IsCompatibleParityWeight J k w ↔ (∀ σ ∈ J, k σ ≡ w [ZMOD 2]) ∧ (∀ σ ∉ J, Even w) := Iff.rfl

private lemma two_dvd_sub_of_modEq {a b : ℤ} (h : a ≡ b [ZMOD 2]) : (2 : ℤ) ∣ a - b :=
  Int.modEq_iff_dvd.mp h.symm

/-- Exact divisibility $(2 : \mathbb{Z}) \mid k - w - 2$ when $k \equiv w \pmod 2$. -/
theorem two_dvd_sub_sub_two_of_modEq {k w : ℤ} (h : k ≡ w [ZMOD 2]) : (2 : ℤ) ∣ k - w - 2 := by
  rcases two_dvd_sub_of_modEq h with ⟨q, hq⟩
  refine ⟨q - 1, ?_⟩
  omega

/-- Exact divisibility $(2 : \mathbb{Z}) \mid 2 - k - w$ when $k \equiv w \pmod 2$. -/
theorem two_dvd_two_sub_sub_of_modEq {k w : ℤ} (h : k ≡ w [ZMOD 2]) : (2 : ℤ) ∣ 2 - k - w := by
  rcases two_dvd_sub_of_modEq h with ⟨q, hq⟩
  refine ⟨1 - q - w, ?_⟩
  omega

/-- Exact divisibility $(2 : \mathbb{Z}) \mid w - k + 2$ when $k \equiv w \pmod 2$. -/
theorem two_dvd_sub_add_two_of_modEq {k w : ℤ} (h : k ≡ w [ZMOD 2]) : (2 : ℤ) ∣ w - k + 2 := by
  rcases two_dvd_sub_of_modEq h with ⟨q, hq⟩
  refine ⟨1 - q, ?_⟩
  omega

/-- Exact divisibility $(2 : \mathbb{Z}) \mid w + k$ when $k \equiv w \pmod 2$. -/
theorem two_dvd_add_of_modEq {k w : ℤ} (h : k ≡ w [ZMOD 2]) : (2 : ℤ) ∣ w + k := by
  rcases two_dvd_sub_of_modEq h with ⟨q, hq⟩
  refine ⟨w + q, ?_⟩
  omega

/-- Integral partial algebraic weight shift $\chi(\underline{k}_J, w) \in (\iota \to \mathbb{Z})^2$
guarded by exact parity compatibility `IsCompatibleParityWeight J k w` (no division truncation). -/
noncomputable def intPartialWeightShift (J : Set ι) (k : ι → ℤ) (w : ℤ)
    (_h : IsCompatibleParityWeight J k w) : TorusCharacterWeight ι ℤ := by
  classical exact
    ⟨fun σ ↦ if σ ∈ J then (k σ - w - 2) / 2 else -(w / 2),
     fun σ ↦ if σ ∈ J then (2 - k σ - w) / 2 else -(w / 2)⟩

/-- First component of `intPartialWeightShift` at $\sigma \in J$. -/
@[simp, grind =] lemma intPartialWeightShift_wt1_of_mem {J : Set ι} {k : ι → ℤ} {w : ℤ}
    (h : IsCompatibleParityWeight J k w) {σ : ι} (hσ : σ ∈ J) :
    (intPartialWeightShift J k w h).wt1 σ = (k σ - w - 2) / 2 := by
  simp [intPartialWeightShift, hσ]

/-- First component of `intPartialWeightShift` at $\sigma \notin J$. -/
@[simp, grind =] lemma intPartialWeightShift_wt1_of_notMem {J : Set ι} {k : ι → ℤ} {w : ℤ}
    (h : IsCompatibleParityWeight J k w) {σ : ι} (hσ : σ ∉ J) :
    (intPartialWeightShift J k w h).wt1 σ = -(w / 2) := by
  simp [intPartialWeightShift, hσ]

/-- Second component of `intPartialWeightShift` at $\sigma \in J$. -/
@[simp, grind =] lemma intPartialWeightShift_wt2_of_mem {J : Set ι} {k : ι → ℤ} {w : ℤ}
    (h : IsCompatibleParityWeight J k w) {σ : ι} (hσ : σ ∈ J) :
    (intPartialWeightShift J k w h).wt2 σ = (2 - k σ - w) / 2 := by
  simp [intPartialWeightShift, hσ]

/-- Second component of `intPartialWeightShift` at $\sigma \notin J$. -/
@[simp, grind =] lemma intPartialWeightShift_wt2_of_notMem {J : Set ι} {k : ι → ℤ} {w : ℤ}
    (h : IsCompatibleParityWeight J k w) {σ : ι} (hσ : σ ∉ J) :
    (intPartialWeightShift J k w h).wt2 σ = -(w / 2) := by
  simp [intPartialWeightShift, hσ]

/-- Total weight of `intPartialWeightShift` equals $-w$ everywhere on $\iota$. -/
theorem totalWeight_intPartialWeightShift {J : Set ι} {k : ι → ℤ} {w : ℤ}
    (h : IsCompatibleParityWeight J k w) (σ : ι) :
    (intPartialWeightShift J k w h).totalWeight σ = -w := by
  by_cases hσ : σ ∈ J
  · rcases two_dvd_sub_of_modEq (h.1 σ hσ) with ⟨q, hq⟩
    simp only [TorusCharacterWeight.totalWeight_apply, intPartialWeightShift_wt1_of_mem h hσ,
      intPartialWeightShift_wt2_of_mem h hσ]
    omega
  · rcases h.2 σ hσ with ⟨w₀, rfl⟩
    simp only [TorusCharacterWeight.totalWeight_apply, intPartialWeightShift_wt1_of_notMem h hσ,
      intPartialWeightShift_wt2_of_notMem h hσ]
    omega

/-- Relative weight of `intPartialWeightShift` equals $k_\sigma - 2$ on $J$. -/
theorem relWeight_intPartialWeightShift_of_mem {J : Set ι} {k : ι → ℤ} {w : ℤ}
    (h : IsCompatibleParityWeight J k w) {σ : ι} (hσ : σ ∈ J) :
    (intPartialWeightShift J k w h).relWeight σ = k σ - 2 := by
  rcases two_dvd_sub_of_modEq (h.1 σ hσ) with ⟨q, hq⟩
  simp only [TorusCharacterWeight.relWeight_apply, intPartialWeightShift_wt1_of_mem h hσ,
    intPartialWeightShift_wt2_of_mem h hσ]
  omega

/-- Relative weight of `intPartialWeightShift` vanishes off $J$. -/
theorem relWeight_intPartialWeightShift_of_notMem {J : Set ι} {k : ι → ℤ} {w : ℤ}
    (h : IsCompatibleParityWeight J k w) {σ : ι} (hσ : σ ∉ J) :
    (intPartialWeightShift J k w h).relWeight σ = 0 := by
  simp [hσ]

/-- Pushing forward `intPartialWeightShift` to any commutative ring $R$ with $2$ invertible agrees
with `partialWeightShift`. -/
theorem map_intPartialWeightShift {R : Type*} [CommRing R] [Invertible (2 : R)]
    {J : Set ι} {k : ι → ℤ} {w : ℤ} (h : IsCompatibleParityWeight J k w) :
    (intPartialWeightShift J k w h).map (Int.cast : ℤ → R) =
      partialWeightShift J (fun σ ↦ (k σ : R)) (w : R) := by
  ext σ <;> by_cases hσ : σ ∈ J
  · simp only [TorusCharacterWeight.map_wt1, intPartialWeightShift_wt1_of_mem h hσ,
      partialWeightShift_wt1_of_mem _ _ hσ]
    rcases two_dvd_sub_sub_two_of_modEq (h.1 σ hσ) with ⟨q, hq⟩
    have hdiv : (k σ - w - 2) / 2 = q := by omega
    have hqR := congrArg (Int.cast : ℤ → R) hq
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat] at hqR
    rw [hdiv, hqR, ← mul_assoc, invOf_mul_self, one_mul]
  · simp only [TorusCharacterWeight.map_wt1, intPartialWeightShift_wt1_of_notMem h hσ,
      partialWeightShift_wt1_of_notMem _ _ hσ]
    rcases h.2 σ hσ with ⟨w₀, hw₀⟩
    have hdiv : -(w / 2) = -w₀ := by omega
    have hw : w = 2 * w₀ := by omega
    have hwR := congrArg (Int.cast : ℤ → R) hw
    simp only [Int.cast_mul, Int.cast_ofNat] at hwR
    rw [hdiv, hwR, ← mul_assoc, invOf_mul_self, one_mul, Int.cast_neg]
  · simp only [TorusCharacterWeight.map_wt2, intPartialWeightShift_wt2_of_mem h hσ,
      partialWeightShift_wt2_of_mem _ _ hσ]
    rcases two_dvd_two_sub_sub_of_modEq (h.1 σ hσ) with ⟨q, hq⟩
    have hdiv : (2 - k σ - w) / 2 = q := by omega
    have hqR := congrArg (Int.cast : ℤ → R) hq
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat] at hqR
    rw [hdiv, hqR, ← mul_assoc, invOf_mul_self, one_mul]
  · simp only [TorusCharacterWeight.map_wt2, intPartialWeightShift_wt2_of_notMem h hσ,
      partialWeightShift_wt2_of_notMem _ _ hσ]
    rcases h.2 σ hσ with ⟨w₀, hw₀⟩
    have hdiv : -(w / 2) = -w₀ := by omega
    have hw : w = 2 * w₀ := by omega
    have hwR := congrArg (Int.cast : ℤ → R) hw
    simp only [Int.cast_mul, Int.cast_ofNat] at hwR
    rw [hdiv, hwR, ← mul_assoc, invOf_mul_self, one_mul, Int.cast_neg]

/-- Integral Hodge–Tate weight pair $\underline{h}(k, w) \in (\iota \to \mathbb{Z})^2$ guarded by
the exact congruence $k_\sigma \equiv w \pmod{2}$ (no division truncation). -/
@[expose] def intHodgeTateWeightPair (k : ι → ℤ) (w : ℤ) (_h : ∀ σ : ι, k σ ≡ w [ZMOD 2]) :
    TorusCharacterWeight ι ℤ :=
  ⟨fun σ ↦ (w - k σ + 2) / 2, fun σ ↦ (w + k σ) / 2⟩

/-- First component of `intHodgeTateWeightPair`. -/
@[simp, grind =] lemma intHodgeTateWeightPair_wt1 {k : ι → ℤ} {w : ℤ}
    (h : ∀ σ : ι, k σ ≡ w [ZMOD 2]) (σ : ι) :
    (intHodgeTateWeightPair k w h).wt1 σ = (w - k σ + 2) / 2 := rfl

/-- Second component of `intHodgeTateWeightPair`. -/
@[simp, grind =] lemma intHodgeTateWeightPair_wt2 {k : ι → ℤ} {w : ℤ}
    (h : ∀ σ : ι, k σ ≡ w [ZMOD 2]) (σ : ι) :
    (intHodgeTateWeightPair k w h).wt2 σ = (w + k σ) / 2 := rfl

/-- Total weight of `intHodgeTateWeightPair` equals $w + 1$. -/
theorem totalWeight_intHodgeTateWeightPair {k : ι → ℤ} {w : ℤ}
    (h : ∀ σ : ι, k σ ≡ w [ZMOD 2]) (σ : ι) :
    (intHodgeTateWeightPair k w h).totalWeight σ = w + 1 := by
  rcases two_dvd_sub_of_modEq (h σ) with ⟨q, hq⟩
  simp only [TorusCharacterWeight.totalWeight_apply, intHodgeTateWeightPair_wt1,
    intHodgeTateWeightPair_wt2]
  omega

/-- Spread $h_{2,\sigma} - h_{1,\sigma}$ of `intHodgeTateWeightPair` equals $k_\sigma - 1$. -/
theorem intHodgeTateWeightPair_wt2_sub_wt1 {k : ι → ℤ} {w : ℤ}
    (h : ∀ σ : ι, k σ ≡ w [ZMOD 2]) (σ : ι) :
    (intHodgeTateWeightPair k w h).wt2 σ - (intHodgeTateWeightPair k w h).wt1 σ = k σ - 1 := by
  rcases two_dvd_sub_of_modEq (h σ) with ⟨q, hq⟩
  simp only [intHodgeTateWeightPair_wt1, intHodgeTateWeightPair_wt2]
  omega

/-- Pushing forward `intHodgeTateWeightPair` to any commutative ring $R$ with $2$ invertible agrees
with `hodgeTateWeightPair`. -/
theorem map_intHodgeTateWeightPair {R : Type*} [CommRing R] [Invertible (2 : R)]
    {k : ι → ℤ} {w : ℤ} (h : ∀ σ : ι, k σ ≡ w [ZMOD 2]) :
    (intHodgeTateWeightPair k w h).map (Int.cast : ℤ → R) =
      hodgeTateWeightPair (fun σ ↦ (k σ : R)) (w : R) := by
  ext σ
  · simp only [TorusCharacterWeight.map_wt1, intHodgeTateWeightPair_wt1, hodgeTateWeightPair_wt1]
    rcases two_dvd_sub_add_two_of_modEq (h σ) with ⟨q, hq⟩
    have hdiv : (w - k σ + 2) / 2 = q := by omega
    have hqR := congrArg (Int.cast : ℤ → R) hq
    simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat] at hqR
    rw [hdiv, hqR, ← mul_assoc, invOf_mul_self, one_mul]
  · simp only [TorusCharacterWeight.map_wt2, intHodgeTateWeightPair_wt2, hodgeTateWeightPair_wt2]
    rcases two_dvd_add_of_modEq (h σ) with ⟨q, hq⟩
    have hdiv : (w + k σ) / 2 = q := by omega
    have hqR := congrArg (Int.cast : ℤ → R) hq
    simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat] at hqR
    rw [hdiv, hqR, ← mul_assoc, invOf_mul_self, one_mul]

example : IsCompatibleParityWeight (Set.univ : Set Bool) (fun b ↦ if b then 3 else 1) 1 :=
  ⟨fun b _ ↦ by cases b <;> decide, fun _ h ↦ (h trivial).elim⟩

example : ¬ IsCompatibleParityWeight (Set.univ : Set Bool) (fun _ ↦ 3) 2 := by
  intro h; exact absurd (h.1 true trivial) (by decide)

end IntegralParity

end PartialWeightShifts

section CompanionWeights

variable {ι R : Type*}

/-- Dominant embedding locus $C(w) = \{\sigma \in \iota : 0 \le w.\mathrm{relWeight}\, \sigma\}$. -/
@[expose] def dominantEmbeddingSet [Sub R] [Zero R] [LE R] (w : TorusCharacterWeight ι R) :
    Set ι :=
  {σ : ι | 0 ≤ w.relWeight σ}

/-- Membership criterion for `dominantEmbeddingSet`. -/
@[simp, grind =] lemma mem_dominantEmbeddingSet_iff [Sub R] [Zero R] [LE R]
    {w : TorusCharacterWeight ι R} {σ : ι} :
    σ ∈ dominantEmbeddingSet w ↔ 0 ≤ w.relWeight σ := Iff.rfl

/-- Dominance predicate $0 \le \mathrm{wt}_{\mathrm{rel}}(w, \sigma)$ for all $\sigma \in \iota$. -/
@[expose] def IsDominantWeight [Sub R] [Zero R] [LE R] (w : TorusCharacterWeight ι R) : Prop :=
  ∀ σ : ι, 0 ≤ w.relWeight σ

/-- Characterization of `IsDominantWeight`. -/
@[grind =] lemma isDominantWeight_iff [Sub R] [Zero R] [LE R] {w : TorusCharacterWeight ι R} :
    IsDominantWeight w ↔ ∀ σ : ι, 0 ≤ w.relWeight σ := Iff.rfl

/-- Equivalence $w$ dominant $\iff C(w) = \iota$. -/
theorem isDominantWeight_iff_dominantEmbeddingSet_eq_univ [Sub R] [Zero R] [LE R]
    (w : TorusCharacterWeight ι R) :
    IsDominantWeight w ↔ dominantEmbeddingSet w = Set.univ := by
  simp [isDominantWeight_iff, Set.eq_univ_iff_forall]

section AddCommGroupOne

variable [AddCommGroup R] [One R]

/-- $S$-companion weight reflection $w_S^c$ sending $(\mathrm{wt}_1(\sigma), \mathrm{wt}_2(\sigma))$
to $(\mathrm{wt}_2(\sigma) - 1, \mathrm{wt}_1(\sigma) + 1)$ on $S$ and fixing $\sigma \notin S$. -/
noncomputable def companionWeight (S : Set ι) (w : TorusCharacterWeight ι R) :
    TorusCharacterWeight ι R := by
  classical exact
    ⟨fun σ ↦ if σ ∈ S then w.wt2 σ - 1 else w.wt1 σ,
     fun σ ↦ if σ ∈ S then w.wt1 σ + 1 else w.wt2 σ⟩

/-- First component of `companionWeight` at $\sigma \in S$. -/
@[simp, grind =] lemma companionWeight_wt1_of_mem {S : Set ι} (w : TorusCharacterWeight ι R)
    {σ : ι} (hσ : σ ∈ S) : (companionWeight S w).wt1 σ = w.wt2 σ - 1 := by
  simp [companionWeight, hσ]

/-- First component of `companionWeight` at $\sigma \notin S$. -/
@[simp, grind =] lemma companionWeight_wt1_of_notMem {S : Set ι} (w : TorusCharacterWeight ι R)
    {σ : ι} (hσ : σ ∉ S) : (companionWeight S w).wt1 σ = w.wt1 σ := by
  simp [companionWeight, hσ]

/-- Second component of `companionWeight` at $\sigma \in S$. -/
@[simp, grind =] lemma companionWeight_wt2_of_mem {S : Set ι} (w : TorusCharacterWeight ι R)
    {σ : ι} (hσ : σ ∈ S) : (companionWeight S w).wt2 σ = w.wt1 σ + 1 := by
  simp [companionWeight, hσ]

/-- Second component of `companionWeight` at $\sigma \notin S$. -/
@[simp, grind =] lemma companionWeight_wt2_of_notMem {S : Set ι} (w : TorusCharacterWeight ι R)
    {σ : ι} (hσ : σ ∉ S) : (companionWeight S w).wt2 σ = w.wt2 σ := by
  simp [companionWeight, hσ]

/-- At $S = \emptyset$, `companionWeight` is the identity. -/
@[simp, grind =] theorem companionWeight_empty (w : TorusCharacterWeight ι R) :
    companionWeight (∅ : Set ι) w = w := by
  ext σ <;> simp

/-- Composition law $w_{S_1, S_2} \mapsto w_{S_1 \triangle S_2}$ for `companionWeight`. -/
theorem companionWeight_symmDiff (S₁ S₂ : Set ι) (w : TorusCharacterWeight ι R) :
    companionWeight S₁ (companionWeight S₂ w) = companionWeight (symmDiff S₁ S₂) w := by
  ext σ <;> by_cases h₁ : σ ∈ S₁ <;> by_cases h₂ : σ ∈ S₂ <;>
    simp [Set.mem_symmDiff, h₁, h₂, sub_add_cancel, add_sub_cancel_right]

/-- Commutativity of $S$-companion reflections for arbitrary subsets $S_1, S_2 \subseteq \iota$. -/
theorem companionWeight_comm (S₁ S₂ : Set ι) (w : TorusCharacterWeight ι R) :
    companionWeight S₁ (companionWeight S₂ w) = companionWeight S₂ (companionWeight S₁ w) := by
  rw [companionWeight_symmDiff, companionWeight_symmDiff, symmDiff_comm]

/-- Involution law $(w_S^c)_S^c = w$ of `companionWeight`. -/
@[simp, grind =] theorem companionWeight_companionWeight (S : Set ι)
    (w : TorusCharacterWeight ι R) : companionWeight S (companionWeight S w) = w := by
  rw [companionWeight_symmDiff, symmDiff_self, Set.bot_eq_empty, companionWeight_empty]

/-- Self-inverse equivalence $w \mapsto w_S^c$ on `TorusCharacterWeight`. -/
@[expose] noncomputable def companionWeightEquiv (S : Set ι) :
    TorusCharacterWeight ι R ≃ TorusCharacterWeight ι R :=
  ⟨companionWeight S, companionWeight S,
    companionWeight_companionWeight S, companionWeight_companionWeight S⟩

/-- Forward evaluation formula for `companionWeightEquiv`. -/
@[simp, grind =] theorem companionWeightEquiv_apply (S : Set ι) (w : TorusCharacterWeight ι R) :
    companionWeightEquiv S w = companionWeight S w := rfl

/-- Inverse evaluation formula for `companionWeightEquiv`. -/
@[simp, grind =] theorem companionWeightEquiv_symm_apply (S : Set ι)
    (w : TorusCharacterWeight ι R) : (companionWeightEquiv S).symm w = companionWeight S w := rfl

/-- Total-weight invariance of `companionWeight` at every embedding $\sigma$. -/
theorem totalWeight_companionWeight (S : Set ι) (w : TorusCharacterWeight ι R) (σ : ι) :
    (companionWeight S w).totalWeight σ = w.totalWeight σ := by
  by_cases hσ : σ ∈ S <;> simp only [TorusCharacterWeight.totalWeight_apply, hσ,
    companionWeight_wt1_of_mem, companionWeight_wt2_of_mem,
    companionWeight_wt1_of_notMem, companionWeight_wt2_of_notMem, not_false_eq_true]
  abel

end AddCommGroupOne

section Ring

variable [Ring R]

/-- On $S$, $(w_S^c).\mathrm{relWeight}\, \sigma = -w.\mathrm{relWeight}\, \sigma - 2$. -/
theorem relWeight_companionWeight_of_mem (S : Set ι) (w : TorusCharacterWeight ι R) {σ : ι}
    (hσ : σ ∈ S) : (companionWeight S w).relWeight σ = -w.relWeight σ - 2 := by
  simp only [TorusCharacterWeight.relWeight_apply, companionWeight_wt1_of_mem w hσ,
    companionWeight_wt2_of_mem w hσ, ← one_add_one_eq_two]
  abel

/-- For $\sigma \in S$, $\mathrm{wt}_{\mathrm{rel}}(w_S^c, \sigma) + 1 =
-(\mathrm{wt}_{\mathrm{rel}}(w, \sigma) + 1)$. -/
theorem relWeight_companionWeight_add_one_of_mem (S : Set ι) (w : TorusCharacterWeight ι R)
    {σ : ι} (hσ : σ ∈ S) : (companionWeight S w).relWeight σ + 1 = -(w.relWeight σ + 1) := by
  rw [relWeight_companionWeight_of_mem S w hσ, ← one_add_one_eq_two]
  abel

/-- Off $S$, $(w_S^c).\mathrm{relWeight}\, \sigma = w.\mathrm{relWeight}\, \sigma$. -/
theorem relWeight_companionWeight_of_notMem (S : Set ι) (w : TorusCharacterWeight ι R) {σ : ι}
    (hσ : σ ∉ S) : (companionWeight S w).relWeight σ = w.relWeight σ := by
  simp [hσ]

end Ring

section StrictOrderedRing

variable [Ring R] [PartialOrder R] [IsStrictOrderedRing R]

/-- Whenever $S \subseteq C(w)$, $w_S^c = w \iff S = \emptyset$. -/
theorem companionWeight_eq_self_iff_of_subset_dominantEmbeddingSet (S : Set ι)
    {w : TorusCharacterWeight ι R} (hS : S ⊆ dominantEmbeddingSet w) :
    companionWeight S w = w ↔ S = ∅ := by
  refine ⟨fun heq ↦ Set.eq_empty_iff_forall_notMem.mpr fun σ hσ ↦ ?_,
    fun h ↦ h ▸ companionWeight_empty w⟩
  have hdom : 0 ≤ w.relWeight σ := hS hσ
  have hpos : 0 < w.relWeight σ + 1 := add_pos_of_nonneg_of_pos hdom zero_lt_one
  have hrel : (companionWeight S w).relWeight σ + 1 = w.relWeight σ + 1 := by rw [heq]
  rw [relWeight_companionWeight_add_one_of_mem S w hσ] at hrel
  have hneg : w.relWeight σ + 1 < 0 := neg_pos.mp (by rw [hrel]; exact hpos)
  exact lt_asymm hpos hneg

/-- Reflecting a dominant weight along any non-empty subset $S \subseteq \iota$ yields a
non-dominant weight. -/
theorem not_isDominantWeight_companionWeight {S : Set ι} (hS : S.Nonempty)
    {w : TorusCharacterWeight ι R} (hw : IsDominantWeight w) :
    ¬ IsDominantWeight (companionWeight S w) := by
  intro hdom'
  obtain ⟨σ, hσ⟩ := hS
  have h0 : 0 ≤ w.relWeight σ := hw σ
  have h1 : 0 ≤ (companionWeight S w).relWeight σ := hdom' σ
  have hpos : 0 < w.relWeight σ + 1 := add_pos_of_nonneg_of_pos h0 zero_lt_one
  have hpos' : 0 < (companionWeight S w).relWeight σ + 1 := add_pos_of_nonneg_of_pos h1 zero_lt_one
  rw [relWeight_companionWeight_add_one_of_mem S w hσ] at hpos'
  exact lt_asymm hpos (neg_pos.mp hpos')

end StrictOrderedRing

/-- On partial algebraic weight shifts over a commutative ring $R$ with $2$ invertible,
$S$-companion reflection for $S \subseteq J$ acts by $k_\sigma \mapsto 2 - k_\sigma$ on $S$. -/
theorem companionWeight_partialWeightShift_of_subset [CommRing R] [Invertible (2 : R)]
    {S J : Set ι} (hSJ : S ⊆ J) (k : ι → R) (w : R) :
    companionWeight S (partialWeightShift J k w) =
      partialWeightShift J (fun σ ↦ by classical exact if σ ∈ S then 2 - k σ else k σ) w := by
  ext σ <;> by_cases hσS : σ ∈ S
  · have hσJ : σ ∈ J := hSJ hσS
    simp only [companionWeight_wt1_of_mem _ hσS, partialWeightShift_wt2_of_mem _ _ hσJ,
      partialWeightShift_wt1_of_mem _ _ hσJ, hσS, ↓reduceIte]
    calc
      ⅟(2 : R) * (2 - k σ - w) - 1 = ⅟(2 : R) * (2 - k σ - w) - ⅟(2 : R) * 2 := by
        rw [invOf_mul_self]
      _ = ⅟(2 : R) * (2 - k σ - w - 2) := by ring
  · by_cases hσJ : σ ∈ J
    · simp [hσS, hσJ]
    · simp [hσS, hσJ]
  · have hσJ : σ ∈ J := hSJ hσS
    simp only [companionWeight_wt2_of_mem _ hσS, partialWeightShift_wt1_of_mem _ _ hσJ,
      partialWeightShift_wt2_of_mem _ _ hσJ, hσS, ↓reduceIte]
    calc
      ⅟(2 : R) * (k σ - w - 2) + 1 = ⅟(2 : R) * (k σ - w - 2) + ⅟(2 : R) * 2 := by
        rw [invOf_mul_self]
      _ = ⅟(2 : R) * (2 - (2 - k σ) - w) := by ring
  · by_cases hσJ : σ ∈ J
    · simp [hσS, hσJ]
    · simp [hσS, hσJ]

end CompanionWeights

section BreuilSlopeExclusion

variable {ι P H R : Type*}

/-- $S$-companion point: $\exists z'$, $w(z') = w(z)_S^c \land \lambda(z') = \lambda(z)$. -/
@[expose] def HasCompanionPoint [AddCommGroup R] [One R]
    (pointWeight : P → TorusCharacterWeight ι R) (heckeEigenvalue : P → H)
    (S : Set ι) (z : P) : Prop :=
  ∃ z' : P, pointWeight z' = companionWeight S (pointWeight z) ∧
    heckeEigenvalue z' = heckeEigenvalue z

/-- Characterization of `HasCompanionPoint`. -/
@[grind =] lemma hasCompanionPoint_iff [AddCommGroup R] [One R]
    {pointWeight : P → TorusCharacterWeight ι R} {heckeEigenvalue : P → H}
    {S : Set ι} {z : P} :
    HasCompanionPoint pointWeight heckeEigenvalue S z ↔
      ∃ z' : P, pointWeight z' = companionWeight S (pointWeight z) ∧
        heckeEigenvalue z' = heckeEigenvalue z := Iff.rfl

/-- Every point is trivially its own $\emptyset$-companion point. -/
theorem hasCompanionPoint_empty [AddCommGroup R] [One R]
    (pointWeight : P → TorusCharacterWeight ι R) (heckeEigenvalue : P → H) (z : P) :
    HasCompanionPoint pointWeight heckeEigenvalue ∅ z :=
  ⟨z, (companionWeight_empty (pointWeight z)).symm, rfl⟩

/-- Symmetry of $S$-companion witnesses between $z$ and $z'$. -/
theorem hasCompanionPoint_symm_of_eq [AddCommGroup R] [One R]
    {pointWeight : P → TorusCharacterWeight ι R} {heckeEigenvalue : P → H}
    {S : Set ι} {z z' : P}
    (hw : pointWeight z' = companionWeight S (pointWeight z))
    (hlam : heckeEigenvalue z' = heckeEigenvalue z) :
    HasCompanionPoint pointWeight heckeEigenvalue S z' :=
  ⟨z, by rw [hw, companionWeight_companionWeight], hlam.symm⟩

/-- Breuil's numerical $U_\wp$-slope bound: $w(z)$ is dominant and
$s(z) < \mathrm{wt}_{\mathrm{rel}}(w(z), \sigma) + 1$ for all $\sigma \in \iota \setminus J$. -/
@[expose] def SatisfiesBreuilSlopeBound [Ring R] [PartialOrder R]
    (pointWeight : P → TorusCharacterWeight ι R) (fixedEmbeddings : Set ι)
    (upSlope : P → R) (z : P) : Prop :=
  IsDominantWeight (pointWeight z) ∧
    ∀ σ ∈ fixedEmbeddingsᶜ, upSlope z < (pointWeight z).relWeight σ + 1

/-- Characterization of `SatisfiesBreuilSlopeBound`. -/
@[grind =] lemma satisfiesBreuilSlopeBound_iff [Ring R] [PartialOrder R]
    {pointWeight : P → TorusCharacterWeight ι R} {fixedEmbeddings : Set ι}
    {upSlope : P → R} {z : P} :
    SatisfiesBreuilSlopeBound pointWeight fixedEmbeddings upSlope z ↔
      IsDominantWeight (pointWeight z) ∧
        ∀ σ ∈ fixedEmbeddingsᶜ, upSlope z < (pointWeight z).relWeight σ + 1 := Iff.rfl

/-- **Breuil's numerical slope companion-exclusion theorem**: over finite $\iota$ and any ordered
ring $R$ (such as $\mathbb{Z}$, $\mathbb{Q}$, or $\mathbb{R}$), under $s \ge 0$ and the
companion slope-shift relation, any point $z$ satisfying Breuil's slope bound admits no
$S$-companion point for any non-empty $S \subseteq \iota \setminus J$. -/
theorem not_hasCompanionPoint_of_breuilSlopeBound [Finite ι]
    [Ring R] [PartialOrder R] [IsOrderedRing R]
    {pointWeight : P → TorusCharacterWeight ι R} {heckeEigenvalue : P → H}
    {fixedEmbeddings : Set ι} {upSlope : P → R} (hnonneg : ∀ z' : P, 0 ≤ upSlope z')
    (hshift : ∀ (z z' : P) (S : Finset ι), (S : Set ι) ⊆ fixedEmbeddingsᶜ →
      pointWeight z' = companionWeight (S : Set ι) (pointWeight z) →
      heckeEigenvalue z' = heckeEigenvalue z →
      upSlope z' + ∑ σ ∈ S, ((pointWeight z).relWeight σ + 1) = upSlope z)
    {z : P} (hsl : SatisfiesBreuilSlopeBound pointWeight fixedEmbeddings upSlope z)
    {S : Set ι} (hS_ne : S.Nonempty) (hSJ : S ⊆ fixedEmbeddingsᶜ) :
    ¬ HasCompanionPoint pointWeight heckeEigenvalue S z := by
  rintro ⟨z', hw', hlam'⟩
  classical
  cases nonempty_fintype ι
  obtain ⟨σ₀, hσ₀⟩ := hS_ne
  obtain ⟨hdom, hlt⟩ := hsl
  let Sfin : Finset ι := Finset.univ.filter (· ∈ S)
  have hSfin_coe : (Sfin : Set ι) = S := by ext τ; simp [Sfin]
  have hsh := hshift z z' Sfin (hSfin_coe.symm ▸ hSJ) (by rw [hSfin_coe, hw']) hlam'
  have hmem₀ : σ₀ ∈ Sfin := Finset.mem_filter.mpr ⟨Finset.mem_univ σ₀, hσ₀⟩
  have hterm_nonneg : ∀ τ ∈ Sfin, 0 ≤ (pointWeight z).relWeight τ + 1 := fun τ _ ↦
    add_nonneg (hdom τ) zero_le_one
  have hsingle_le : (pointWeight z).relWeight σ₀ + 1 ≤
      ∑ σ ∈ Sfin, ((pointWeight z).relWeight σ + 1) :=
    Finset.single_le_sum hterm_nonneg hmem₀
  have hle_sum : (pointWeight z).relWeight σ₀ + 1 ≤
      upSlope z' + ∑ σ ∈ Sfin, ((pointWeight z).relWeight σ + 1) :=
    le_add_of_nonneg_of_le (hnonneg z') hsingle_le
  rw [hsh] at hle_sum
  exact not_le_of_gt (hlt σ₀ (hSJ hσ₀)) hle_sum

example :
    let w : Unit → TorusCharacterWeight Bool ℚ := fun _ ↦ ⟨fun _ ↦ 3 / 2, fun _ ↦ 1 / 2⟩
    let s : Unit → ℚ := fun _ ↦ 1 / 2
    SatisfiesBreuilSlopeBound w ({false} : Set Bool) s () ∧
      ¬ HasCompanionPoint w (fun _ ↦ (0 : ℤ)) ({true} : Set Bool) () := by
  intro w s
  refine ⟨⟨fun _ ↦ by norm_num [w], fun σ hσ ↦ ?_⟩, ?_⟩
  · cases σ
    · exact absurd rfl hσ
    · norm_num [w, s]
  · apply not_hasCompanionPoint_of_breuilSlopeBound
      (pointWeight := w) (heckeEigenvalue := fun _ ↦ (0 : ℤ))
      (fixedEmbeddings := {false}) (upSlope := s)
    · intro _; norm_num [s]
    · intro z z' S hSJ hw _
      have hf : false ∉ S := fun hmem ↦ hSJ hmem rfl
      by_cases ht : true ∈ S
      · have h0 := congrFun (congrArg TorusCharacterWeight.wt1 hw) true
        simp [w, ht] at h0
        norm_num at h0
      · have hS0 : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun b hb ↦ by
          cases b <;> [exact hf hb; exact ht hb]
        subst hS0; simp
    · refine ⟨fun _ ↦ by norm_num [w], fun σ hσ ↦ ?_⟩
      cases σ
      · exact absurd rfl hσ
      · norm_num [w, s]
    · exact ⟨true, rfl⟩
    · intro b hb
      simp only [Set.mem_singleton_iff] at hb
      subst hb
      exact fun h ↦ Bool.noConfusion h

example :
    let w : Bool → TorusCharacterWeight Bool ℚ := fun b ↦
      if b then ⟨fun σ ↦ if σ then 3 / 2 else 0, fun σ ↦ if σ then 1 / 2 else 0⟩
      else ⟨fun σ ↦ if σ then -1 / 2 else 0, fun σ ↦ if σ then 5 / 2 else 0⟩
    IsDominantWeight (w true) ∧
      HasCompanionPoint w (fun _ ↦ (0 : ℤ)) ({true} : Set Bool) true := by
  intro w
  refine ⟨fun σ ↦ by cases σ <;> norm_num [w], ⟨false, ?_, rfl⟩⟩
  ext σ <;> cases σ <;> norm_num [w]

end BreuilSlopeExclusion

end PaperLib.AutomorphicForm
