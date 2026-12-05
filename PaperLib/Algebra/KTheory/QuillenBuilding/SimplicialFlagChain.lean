module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Data.Fin.SuccPred
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finsupp.ToDFinsupp
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Order.Hom.Basic

/-!
# Order-Complex Simplicial Chains and Quillen Poset Homotopy

For a preordered or partially ordered set `P`, the order complex has `p`-simplices given by strict
chains `v₀ < v₁ < ⋯ < vₚ` (`StrictChain P p`), alongside ordered chains `v₀ ≤ v₁ ≤ ⋯ ≤ vₚ`
(`MonotoneChain P p`). This module develops the integral chain complex `PosetChain P p`, its
alternating boundary `boundary`, augmentation `augment`, reduced cycles `ReducedCycle P p`,
boundaries `PosetBoundary P p`, and reduced homology `ReducedPosetHomology P p`.

Over partial orders, `toStrictChainOrZero` annihilates degenerate monotone simplices and commutes
with the boundary. Order-preserving maps `f : P →o Q` induce chain maps `mapOrderHom f` and
homology maps `mapHomology f`. Whenever `∀ x, f x ≤ g x`, Quillen's prism operator `prismHomotopy`
gives a chain homotopy showing `mapHomology f = mapHomology g`, implying contractibility for upper
cones, lower cones, and two-step star contractions. For downward-closed `S : Set P` with maximal
complement `Sᶜ`, `RelativePosetChain P S` decomposes as the direct sum over `m ∈ Sᶜ` of shifted
lower-link complexes `PosetChain (LowerLink P m.1)`. Ground instances on `Fin 3`, `Bool × Bool`,
and `DiscreteTwo` witness contractibility and disconnectedness sharpness under standard Lean axioms.

## Main declarations

* `AlgebraicKTheory.SimplicialPoset.StrictChain`, `AlgebraicKTheory.SimplicialPoset.MonotoneChain`,
  `AlgebraicKTheory.SimplicialPoset.StrictChain.face_face`,
  `AlgebraicKTheory.SimplicialPoset.MonotoneChain.degen`
* `AlgebraicKTheory.SimplicialPoset.PosetChain`, `AlgebraicKTheory.SimplicialPoset.boundary`,
  `AlgebraicKTheory.SimplicialPoset.boundary_comp_boundary`,
  `AlgebraicKTheory.SimplicialPoset.augment_comp_boundary`,
  `AlgebraicKTheory.SimplicialPoset.ReducedPosetHomology`
* `AlgebraicKTheory.SimplicialPoset.toStrictChainOrZero`,
  `AlgebraicKTheory.SimplicialPoset.boundary_comp_toStrictChainOrZero`,
  `AlgebraicKTheory.SimplicialPoset.mapOrderHom`, `AlgebraicKTheory.SimplicialPoset.mapHomology`
* `AlgebraicKTheory.SimplicialPoset.prismHomotopy`,
  `AlgebraicKTheory.SimplicialPoset.mapHomology_eq_of_le`,
  `AlgebraicKTheory.SimplicialPoset.subsingleton_reducedPosetHomology_of_star_contraction`,
  `AlgebraicKTheory.SimplicialPoset.subsingleton_reducedPosetHomology_of_upper_cone`,
  `AlgebraicKTheory.SimplicialPoset.subsingleton_reducedPosetHomology_of_lower_cone`
* `AlgebraicKTheory.SimplicialPoset.RelativePosetChain`,
  `AlgebraicKTheory.SimplicialPoset.relativeChainEquivDirectSum`,
  `AlgebraicKTheory.SimplicialPoset.relativeChainEquivDirectSum_relativeBoundary_succ`,
  `AlgebraicKTheory.SimplicialPoset.relativeChainZeroEquiv_relativeBoundary_zero`
* `AlgebraicKTheory.SimplicialPoset.subsingleton_reducedPosetHomology_fin_three`,
  `AlgebraicKTheory.SimplicialPoset.subsingleton_reducedPosetHomology_bool_prod`,
  `AlgebraicKTheory.SimplicialPoset.DiscreteTwo`,
  `AlgebraicKTheory.SimplicialPoset.reducedPosetHomologyDiscreteTwoZeroEquivInt`,
  `AlgebraicKTheory.SimplicialPoset.nontrivial_reducedPosetHomology_discreteTwo_zero`

## References

* D. Quillen, *Higher algebraic K-theory: I* and *Finite generation of the groups K_i of rings of
  algebraic integers*, Lecture Notes in Mathematics, vol. 341, Springer, 1973, pp. 85–147, 179–198.
* V. Srinivas, *Algebraic K-Theory*, 2nd ed., Progress in Mathematics, vol. 90, Birkhäuser, 1996,
  Chapters 2 and 9.
-/

public section

noncomputable section

namespace PaperLib.AlgebraicKTheory.SimplicialPoset

open DirectSum

private lemma val_succAbove {n : ℕ} (p : Fin (n + 1)) (y : Fin n) :
    (p.succAbove y).val = if y.val < p.val then y.val else y.val + 1 := by
  rcases lt_or_ge y.castSucc p with h | h
  · rw [Fin.succAbove_of_castSucc_lt p y h, Fin.val_castSucc,
      ite_eq_left (show y.val < p.val from h)]
  · rw [Fin.succAbove_of_le_castSucc p y h, Fin.val_succ,
      ite_eq_right (not_lt_of_ge (show p.val ≤ y.val from h))]

private lemma val_predAbove {n : ℕ} (p : Fin n) (x : Fin (n + 1)) :
    (p.predAbove x).val = if x.val ≤ p.val then x.val else x.val - 1 := by
  rcases le_or_gt x p.castSucc with h | h
  · rw [Fin.predAbove_of_le_castSucc p x h, Fin.coe_castPred,
      ite_eq_left (show x.val ≤ p.val from h)]
  · have hx0 : x ≠ 0 := Fin.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le p.val) h)
    rw [Fin.predAbove_of_castSucc_lt p x h, Fin.val_pred x hx0,
      ite_eq_right (not_le_of_gt (show p.val < x.val from h))]

/-! ### Non-degenerate and monotone simplices in the order complex -/

/-- A non-degenerate `p`-simplex in `P`, given by a strictly monotone map `Fin (p + 1) → P`. -/
@[ext]
structure StrictChain (P : Type*) [Preorder P] (p : ℕ) where
  /-- Underlying vertex tuple `Fin (p + 1) → P` of the strict chain. -/
  toFun : Fin (p + 1) → P
  /-- Strict monotonicity across vertices. -/
  strictMono' : StrictMono toFun

/-- An ordered `p`-simplex in `P`, represented as a monotone map `Fin (p + 1) → P`. -/
@[ext]
structure MonotoneChain (P : Type*) [Preorder P] (p : ℕ) where
  /-- Underlying vertex tuple `Fin (p + 1) → P` of the monotone chain. -/
  toFun : Fin (p + 1) → P
  /-- Monotonicity across vertices. -/
  monotone' : Monotone toFun

section PreorderSimplices
variable {P : Type*} [Preorder P]

/-- Function coercion evaluating a strict `p`-chain on vertex indices in `Fin (p + 1)`. -/
scoped instance instCoeFunStrictChain {p : ℕ} :
    CoeFun (StrictChain P p) (fun _ ↦ Fin (p + 1) → P) := ⟨StrictChain.toFun⟩

/-- Function coercion evaluating a monotone `p`-chain on vertex indices in `Fin (p + 1)`. -/
scoped instance instCoeFunMonotoneChain {p : ℕ} :
    CoeFun (MonotoneChain P p) (fun _ ↦ Fin (p + 1) → P) := ⟨MonotoneChain.toFun⟩

/-- Forgetting strictness embeds `StrictChain P p` into `MonotoneChain P p`. -/
def StrictChain.toMonotoneChain {p : ℕ} (σ : StrictChain P p) : MonotoneChain P p :=
  ⟨σ, σ.strictMono'.monotone⟩

/-- The `i`-th simplicial face of a strict `(p + 1)`-chain, omitting vertex `i`. -/
def StrictChain.face {p : ℕ} (i : Fin (p + 2)) (σ : StrictChain P (p + 1)) : StrictChain P p :=
  ⟨σ ∘ i.succAbove, σ.strictMono'.comp (Fin.strictMono_succAbove i)⟩

/-- The `i`-th simplicial face of a monotone `(p + 1)`-chain, omitting vertex `i`. -/
def MonotoneChain.face {p : ℕ} (i : Fin (p + 2)) (σ : MonotoneChain P (p + 1)) :
    MonotoneChain P p := ⟨σ ∘ i.succAbove, σ.monotone'.comp (Fin.strictMono_succAbove i).monotone⟩

private lemma succAbove_succ_succAbove_eq {p : ℕ} {i j : Fin (p + 2)} (hij : i ≤ j)
    (k : Fin (p + 1)) :
    j.succ.succAbove (i.succAbove k) = i.castSucc.succAbove (j.succAbove k) := by
  have hlt : i.castSucc < j.succ := Fin.castSucc_lt_succ_iff.mpr hij
  have hswap := Fin.succAbove_succAbove_succAbove_predAbove j.succ i k
  rw [Fin.succAbove_of_castSucc_lt j.succ i hlt, Fin.predAbove_of_castSucc_lt i j.succ hlt,
    Fin.pred_succ] at hswap
  exact hswap.symm

/-- Simplicial face identity `∂_i (∂_{j+1} σ) = ∂_j (∂_i σ)` for `i ≤ j` on `StrictChain`. -/
theorem StrictChain.face_face {p : ℕ} {i j : Fin (p + 2)} (hij : i ≤ j)
    (σ : StrictChain P (p + 2)) : (σ.face j.succ).face i = (σ.face i.castSucc).face j :=
  StrictChain.ext (funext fun k ↦ congrArg σ (succAbove_succ_succAbove_eq hij k))

/-- Simplicial face identity `∂_i (∂_{j+1} σ) = ∂_j (∂_i σ)` for `i ≤ j` on `MonotoneChain`. -/
theorem MonotoneChain.face_face {p : ℕ} {i j : Fin (p + 2)} (hij : i ≤ j)
    (σ : MonotoneChain P (p + 2)) : (σ.face j.succ).face i = (σ.face i.castSucc).face j :=
  MonotoneChain.ext (funext fun k ↦ congrArg σ (succAbove_succ_succAbove_eq hij k))

/-- The `i`-th simplicial degeneracy map on `MonotoneChain P p`, repeating vertex `i`. -/
def MonotoneChain.degen {p : ℕ} (i : Fin (p + 1)) (σ : MonotoneChain P p) :
    MonotoneChain P (p + 1) := ⟨σ ∘ i.predAbove, σ.monotone'.comp (Fin.predAbove_right_monotone i)⟩

/-- Simplicial identity `∂_i (s_i σ) = σ` on `MonotoneChain`. -/
@[scoped simp]
theorem MonotoneChain.face_castSucc_degen {p : ℕ} (i : Fin (p + 1)) (σ : MonotoneChain P p) :
    (σ.degen i).face i.castSucc = σ :=
  MonotoneChain.ext (funext fun k ↦ congrArg σ (Fin.predAbove_succAbove i k))

/-- Simplicial identity `∂_{i+1} (s_i σ) = σ` on `MonotoneChain`. -/
@[scoped simp]
theorem MonotoneChain.face_succ_degen {p : ℕ} (i : Fin (p + 1)) (σ : MonotoneChain P p) :
    (σ.degen i).face i.succ = σ :=
  MonotoneChain.ext (funext fun _ ↦ congrArg σ (Fin.ext <| by
    simp only [val_predAbove, val_succAbove, Fin.val_succ]
    split_ifs
    all_goals omega))

/-- A monotone `p`-chain is degenerate when two adjacent vertices are equal. -/
def MonotoneChain.IsDegenerate {p : ℕ} (σ : MonotoneChain P p) : Prop :=
  ∃ i : Fin p, σ i.castSucc = σ i.succ

/-- Adjacent vertex equality `(σ.degen i) i.castSucc = (σ.degen i) i.succ`. -/
theorem MonotoneChain.degen_castSucc_eq_succ {p : ℕ} (i : Fin (p + 1)) (σ : MonotoneChain P p) :
    σ.degen i i.castSucc = σ.degen i i.succ :=
  congrArg σ (Fin.ext <| by
    simp only [val_predAbove, Fin.val_castSucc, Fin.val_succ]
    split_ifs
    all_goals omega)

/-- A monotone `(p + 1)`-chain is degenerate iff it lies in the image of `MonotoneChain.degen`. -/
theorem MonotoneChain.isDegenerate_iff_exists_degen {p : ℕ} (σ : MonotoneChain P (p + 1)) :
    σ.IsDegenerate ↔ ∃ (i : Fin (p + 1)) (τ : MonotoneChain P p), τ.degen i = σ := by
  refine ⟨fun ⟨i, hi⟩ ↦ ⟨i, σ.face i.castSucc, MonotoneChain.ext (funext fun k ↦ ?_)⟩,
    fun ⟨i, τ, h⟩ ↦ h ▸ ⟨i, τ.degen_castSucc_eq_succ i⟩⟩
  change σ (i.castSucc.succAbove (i.predAbove k)) = σ k
  by_cases hk : k = i.castSucc
  · subst hk
    rw [Fin.predAbove_of_le_castSucc i i.castSucc (le_refl _), Fin.castPred_castSucc,
      Fin.succAbove_of_le_castSucc i.castSucc i (le_refl _), hi]
  · rw [Fin.succAbove_predAbove hk]

end PreorderSimplices

/-- Over a partial order, a monotone chain is non-degenerate iff it is strictly monotone. -/
theorem MonotoneChain.not_isDegenerate_iff_strictMono {P : Type*} [PartialOrder P] {p : ℕ}
    (σ : MonotoneChain P p) : ¬ σ.IsDegenerate ↔ StrictMono σ := by
  refine ⟨fun hnd a b hab ↦ ?_, fun hsm ⟨i, hi⟩ ↦ absurd hi (ne_of_lt (hsm i.castSucc_lt_succ))⟩
  have hab' : a.val < b.val := hab
  have hb_lt : b.val < p + 1 := b.isLt
  let i : Fin p := ⟨a.val, by omega⟩
  have hlt : σ i.castSucc < σ i.succ :=
    lt_of_le_of_ne (σ.monotone' (le_of_lt i.castSucc_lt_succ)) (fun heq ↦ hnd ⟨i, heq⟩)
  exact lt_of_lt_of_le (show σ a < σ i.succ from hlt) (σ.monotone' (Fin.le_def.mpr hab'))

/-! ### Free `ℤ`-chain modules, alternating boundary, projection, and reduced homology -/

/-- Free `ℤ`-module of non-degenerate `p`-chains in the order complex of `P`. -/
abbrev PosetChain (P : Type*) [Preorder P] (p : ℕ) : Type _ := StrictChain P p →₀ ℤ

/-- Free `ℤ`-module of ordered (possibly degenerate) `p`-chains in `P`. -/
abbrev MonotonePosetChain (P : Type*) [Preorder P] (p : ℕ) : Type _ := MonotoneChain P p →₀ ℤ

private lemma lhom_ext_single {α M : Type*} [AddCommGroup M] {f g : (α →₀ ℤ) →ₗ[ℤ] M}
    (h : ∀ a : α, f (Finsupp.single a 1) = g (Finsupp.single a 1)) : f = g :=
  Finsupp.lhom_ext' fun a ↦ LinearMap.ext_ring (h a)

section PreorderChains
variable {P : Type*} [Preorder P]

/-- Canonical `ℤ`-linear inclusion of `PosetChain P p` into `MonotonePosetChain P p`. -/
def chainInclusion (p : ℕ) : PosetChain P p →ₗ[ℤ] MonotonePosetChain P p :=
  Finsupp.linearCombination ℤ (fun σ : StrictChain P p ↦ Finsupp.single σ.toMonotoneChain 1)

private lemma chainInclusion_single (p : ℕ) (σ : StrictChain P p) (n : ℤ) :
    chainInclusion p (Finsupp.single σ n) = Finsupp.single σ.toMonotoneChain n := by
  simp only [chainInclusion, Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul,
    mul_one]

/-- Alternating simplicial boundary `∂_p : PosetChain P (p + 1) →ₗ[ℤ] PosetChain P p`. -/
def boundary (p : ℕ) : PosetChain P (p + 1) →ₗ[ℤ] PosetChain P p :=
  Finsupp.linearCombination ℤ fun σ : StrictChain P (p + 1) ↦
    ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (σ.face i) 1

/-- Alternating boundary formula on a basis strict `(p + 1)`-chain. -/
@[scoped simp]
theorem boundary_single (p : ℕ) (σ : StrictChain P (p + 1)) (n : ℤ) :
    boundary p (Finsupp.single σ n) =
      n • ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (σ.face i) 1 := by
  simp only [boundary, Finsupp.linearCombination_single]

/-- Alternating simplicial boundary on `MonotonePosetChain`. -/
def monotoneBoundary (p : ℕ) : MonotonePosetChain P (p + 1) →ₗ[ℤ] MonotonePosetChain P p :=
  Finsupp.linearCombination ℤ fun σ : MonotoneChain P (p + 1) ↦
    ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (σ.face i) 1

private lemma monotoneBoundary_single (p : ℕ) (σ : MonotoneChain P (p + 1)) (n : ℤ) :
    monotoneBoundary p (Finsupp.single σ n) =
      n • ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (σ.face i) 1 := by
  simp only [monotoneBoundary, Finsupp.linearCombination_single]

/-- Compatibility of `chainInclusion` with the alternating boundary operators. -/
theorem chainInclusion_comp_boundary (p : ℕ) :
    (chainInclusion (P := P) p).comp (boundary p) =
      (monotoneBoundary p).comp (chainInclusion (p + 1)) := lhom_ext_single fun σ ↦ by
    simp only [LinearMap.coe_comp, Function.comp_apply, boundary_single, one_smul, map_sum,
      map_smul, chainInclusion_single, monotoneBoundary_single]
    rfl

private def doubleFaceSwap (p : ℕ) : Fin (p + 2) × Fin (p + 1) ≃ Fin (p + 2) × Fin (p + 1) where
  toFun q := (q.1.succAbove q.2, q.2.predAbove q.1)
  invFun q := (q.1.succAbove q.2, q.2.predAbove q.1)
  left_inv q := Prod.ext (Fin.succAbove_succAbove_predAbove q.1 q.2)
    (Fin.predAbove_predAbove_succAbove q.1 q.2)
  right_inv q := Prod.ext (Fin.succAbove_succAbove_predAbove q.1 q.2)
    (Fin.predAbove_predAbove_succAbove q.1 q.2)

private lemma neg_one_pow_doubleFaceSwap (p : ℕ) (q : Fin (p + 2) × Fin (p + 1)) :
    ((-1 : ℤ) ^ (q.1.succAbove q.2 : ℕ) * (-1 : ℤ) ^ (q.2.predAbove q.1 : ℕ)) =
      -((-1 : ℤ) ^ (q.1 : ℕ) * (-1 : ℤ) ^ (q.2 : ℕ)) := by
  rw [val_succAbove, val_predAbove, ← pow_add, ← pow_add]
  split_ifs with h1 h2 h2
  · omega
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q.1.val ≠ 0)
    rw [hm, show q.2.val + (m + 1 - 1) = q.2.val + m by omega,
      show m + 1 + q.2.val = (q.2.val + m) + 1 by omega, pow_succ]
    ring
  · rw [show q.2.val + 1 + q.1.val = (q.1.val + q.2.val) + 1 by omega, pow_succ]
    ring
  · omega

/-- Fundamental chain-complex identity `∂_p ∘ ∂_{p+1} = 0` on `PosetChain`. -/
@[scoped simp]
theorem boundary_comp_boundary (p : ℕ) : (boundary (P := P) p).comp (boundary (p + 1)) = 0 :=
  lhom_ext_single fun σ ↦ by
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.zero_apply, boundary_single,
      one_smul, map_sum, map_smul]
    suffices h : ∀ x : PosetChain P p, x = -x → x = 0 from h _ <| by
      simp only [Finset.smul_sum, smul_smul]
      rw [← Fintype.sum_prod_type', ← Finset.sum_neg_distrib]
      refine Fintype.sum_equiv (doubleFaceSwap (p + 1)) _ _ fun q ↦ ?_
      dsimp only [doubleFaceSwap, Equiv.coe_fn_mk]
      rw [show (σ.face (q.1.succAbove q.2)).face (q.2.predAbove q.1) = (σ.face q.1).face q.2 from
          StrictChain.ext (funext fun k ↦
            congrArg σ (Fin.succAbove_succAbove_succAbove_predAbove q.1 q.2 k)),
        neg_one_pow_doubleFaceSwap, neg_smul, neg_neg]
    intro x hx
    ext a
    have ha : x a = -(x a) := by
      simpa only [Finsupp.coe_neg, Pi.neg_apply] using congrArg (fun f : PosetChain P p ↦ f a) hx
    change x a = 0
    omega

/-- Augmentation homomorphism `ε : PosetChain P 0 →ₗ[ℤ] ℤ` summing all vertex coefficients. -/
def augment : PosetChain P 0 →ₗ[ℤ] ℤ :=
  Finsupp.linearCombination ℤ (fun _ : StrictChain P 0 ↦ (1 : ℤ))

/-- Value of `augment` on a single `0`-chain generator. -/
@[scoped simp]
theorem augment_single (σ : StrictChain P 0) (n : ℤ) : augment (Finsupp.single σ n) = n := by
  simp only [augment, Finsupp.linearCombination_single, smul_eq_mul, mul_one]

/-- The augmentation annihilates every `0`-boundary: `ε ∘ ∂_0 = 0`. -/
@[scoped simp]
theorem augment_comp_boundary : (augment (P := P)).comp (boundary 0) = 0 :=
  lhom_ext_single fun σ ↦ by
    simp only [LinearMap.coe_comp, Function.comp_apply, boundary_single, one_smul,
      LinearMap.zero_apply]
    rw [Fin.sum_univ_succ, Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, zero_add, pow_one, neg_one_smul,
      map_add, map_neg, augment_single, add_neg_cancel]

end PreorderChains

/-- Submodule of reduced `p`-cycles (`ker augment` at `0` and `ker (boundary q)` at `q + 1`). -/
def ReducedCycle (P : Type*) [Preorder P] : (p : ℕ) → Submodule ℤ (PosetChain P p)
  | 0 => LinearMap.ker (augment (P := P))
  | q + 1 => LinearMap.ker (boundary (P := P) q)

/-- Submodule of `p`-boundaries `im(∂_p)` inside `PosetChain P p`. -/
abbrev PosetBoundary (P : Type*) [Preorder P] (p : ℕ) : Submodule ℤ (PosetChain P p) :=
  LinearMap.range (boundary (P := P) p)

/-- Reduced simplicial homology `ℤ`-module `H̃_p(P; ℤ)` of the order complex of `P`. -/
abbrev ReducedPosetHomology (P : Type*) [Preorder P] (p : ℕ) : Type _ :=
  ReducedCycle P p ⧸ (PosetBoundary P p).comap (ReducedCycle P p).subtype

section HomologyAPI
variable {P : Type*} [Preorder P]

/-- Every `p`-boundary is a reduced `p`-cycle. -/
theorem posetBoundary_le_reducedCycle (p : ℕ) : PosetBoundary P p ≤ ReducedCycle P p := by
  rintro z ⟨c, rfl⟩
  cases p with
  | zero => exact LinearMap.congr_fun augment_comp_boundary c
  | succ q => exact LinearMap.congr_fun (boundary_comp_boundary q) c

/-- Canonical homology class `[z] ∈ ReducedPosetHomology P p` of a reduced cycle `z`. -/
def mkHomology {p : ℕ} (z : PosetChain P p) (hz : z ∈ ReducedCycle P p) :
    ReducedPosetHomology P p := Submodule.Quotient.mk ⟨z, hz⟩

private lemma homology_lhom_ext {p : ℕ} {M : Type*} [AddCommGroup M]
    {f g : ReducedPosetHomology P p →ₗ[ℤ] M}
    (h : ∀ (z : PosetChain P p) (hz : z ∈ ReducedCycle P p),
      f (mkHomology z hz) = g (mkHomology z hz)) : f = g := LinearMap.ext fun x ↦ by
    obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact h z hz

/-- A reduced cycle represents `0` in `ReducedPosetHomology P p` iff it lies in `PosetBoundary`. -/
@[scoped simp]
theorem mkHomology_eq_zero_iff {p : ℕ} (z : PosetChain P p) (hz : z ∈ ReducedCycle P p) :
    mkHomology z hz = 0 ↔ z ∈ PosetBoundary P p := by
  rw [mkHomology, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype]

/-- `ReducedPosetHomology P p` is `Subsingleton` iff every reduced `p`-cycle is a `p`-boundary. -/
theorem subsingleton_reducedPosetHomology_iff {p : ℕ} :
    Subsingleton (ReducedPosetHomology P p) ↔
      ∀ z ∈ ReducedCycle P p, ∃ c : PosetChain P (p + 1), boundary p c = z := by
  refine ⟨fun _ z hz ↦ (mkHomology_eq_zero_iff z hz).mp (Subsingleton.elim _ _), fun hsurj ↦ ⟨?_⟩⟩
  intro x y
  obtain ⟨⟨z₁, hz₁⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨⟨z₂, hz₂⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  exact ((mkHomology_eq_zero_iff z₁ hz₁).mpr (hsurj z₁ hz₁)).trans
    ((mkHomology_eq_zero_iff z₂ hz₂).mpr (hsurj z₂ hz₂)).symm

end HomologyAPI

section DegenerateProjection
variable {P : Type*} [PartialOrder P]

/-- Projection `MonotonePosetChain P p →ₗ[ℤ] PosetChain P p` killing degenerate simplices. -/
def toStrictChainOrZero (p : ℕ) : MonotonePosetChain P p →ₗ[ℤ] PosetChain P p :=
  Finsupp.linearCombination ℤ fun σ : MonotoneChain P p ↦
    @dite _ σ.IsDegenerate (Classical.propDecidable _)
      (fun _ ↦ 0) (fun h ↦ Finsupp.single ⟨σ, (σ.not_isDegenerate_iff_strictMono).mp h⟩ 1)

/-- `toStrictChainOrZero` annihilates any degenerate monotone simplex. -/
@[scoped simp]
theorem toStrictChainOrZero_single_of_isDegenerate {p : ℕ} {σ : MonotoneChain P p}
    (h : σ.IsDegenerate) (n : ℤ) : toStrictChainOrZero p (Finsupp.single σ n) = 0 := by
  rw [toStrictChainOrZero, Finsupp.linearCombination_single, dite_eq_left h, smul_zero]

/-- `toStrictChainOrZero` maps a strictly monotone simplex to its generator in `PosetChain P p`. -/
theorem toStrictChainOrZero_single_of_strictMono {p : ℕ} (σ : MonotoneChain P p)
    (h : StrictMono σ) (n : ℤ) :
    toStrictChainOrZero p (Finsupp.single σ n) = Finsupp.single ⟨σ, h⟩ n := by
  rw [toStrictChainOrZero, Finsupp.linearCombination_single,
    dite_eq_right ((σ.not_isDegenerate_iff_strictMono).mpr h), Finsupp.smul_single, smul_eq_mul,
    mul_one]

/-- `toStrictChainOrZero` is a left inverse to `chainInclusion`. -/
@[scoped simp]
theorem toStrictChainOrZero_comp_chainInclusion (p : ℕ) :
    (toStrictChainOrZero (P := P) p).comp (chainInclusion p) = LinearMap.id :=
  lhom_ext_single fun σ ↦ by
    rw [LinearMap.comp_apply, chainInclusion_single,
      toStrictChainOrZero_single_of_strictMono σ.toMonotoneChain σ.strictMono' 1]
    rfl

private lemma face_castSucc_eq_face_succ_of_eq {p : ℕ} {σ : MonotoneChain P (p + 1)}
    {k : Fin (p + 1)} (hk : σ k.castSucc = σ k.succ) : σ.face k.castSucc = σ.face k.succ := by
  ext j
  change σ (k.castSucc.succAbove j) = σ (k.succ.succAbove j)
  by_cases hjk : j = k
  · subst hjk
    rw [Fin.succAbove_of_le_castSucc j.castSucc j (le_refl _),
      Fin.succAbove_of_castSucc_lt j.succ j j.castSucc_lt_succ, hk.symm]
  · have hne : j.val ≠ k.val := fun h ↦ hjk (Fin.ext h)
    refine congrArg σ (Fin.ext ?_)
    simp only [val_succAbove, Fin.val_castSucc, Fin.val_succ]
    split_ifs
    all_goals omega

private lemma isDegenerate_face_of_ne {p : ℕ} {σ : MonotoneChain P (p + 1)} {k : Fin (p + 1)}
    (hk : σ k.castSucc = σ k.succ) {i : Fin (p + 2)} (hi1 : i ≠ k.castSucc) (hi2 : i ≠ k.succ) :
    (σ.face i).IsDegenerate := by
  have hk_lt : k.val < p + 1 := k.isLt
  have hi_lt : i.val < p + 2 := i.isLt
  have hne1 : i.val ≠ k.val := fun h ↦ hi1 (Fin.ext h)
  have hne2 : i.val ≠ k.val + 1 := fun h ↦ hi2 (Fin.ext h)
  let m : Fin p := ⟨if i.val < k.val then k.val - 1 else k.val, by
    split_ifs
    all_goals omega⟩
  have e1 : i.succAbove m.castSucc = k.castSucc := Fin.ext <| by
    simp only [m, val_succAbove, Fin.val_castSucc]
    split_ifs
    all_goals omega
  have e2 : i.succAbove m.succ = k.succ := Fin.ext <| by
    simp only [m, val_succAbove, Fin.val_succ]
    split_ifs
    all_goals omega
  exact ⟨m, show σ (i.succAbove m.castSucc) = σ (i.succAbove m.succ) by rw [e1, e2, hk]⟩

/-- Over a partial order, `toStrictChainOrZero` commutes with the alternating boundary. -/
theorem boundary_comp_toStrictChainOrZero (p : ℕ) :
    (boundary (P := P) p).comp (toStrictChainOrZero (p + 1)) =
      (toStrictChainOrZero p).comp (monotoneBoundary p) := lhom_ext_single fun σ ↦ by
    simp only [LinearMap.coe_comp, Function.comp_apply]
    by_cases hdeg : σ.IsDegenerate
    · rw [toStrictChainOrZero_single_of_isDegenerate hdeg 1, map_zero, monotoneBoundary_single,
        one_smul, map_sum]
      obtain ⟨k, hk⟩ := hdeg
      have hkk : Fin.succAbove k.castSucc k = k.succ :=
        Fin.succAbove_of_le_castSucc k.castSucc k (le_refl _)
      symm
      rw [Fin.sum_univ_succAbove _ k.castSucc, Fin.sum_univ_succAbove _ k, hkk]
      have hrest : ∑ s : Fin p, toStrictChainOrZero p
          ((-1 : ℤ) ^ (Fin.succAbove k.castSucc (k.succAbove s) : ℕ) •
            Finsupp.single (σ.face (Fin.succAbove k.castSucc (k.succAbove s))) 1) = 0 :=
        Finset.sum_eq_zero fun s _ ↦ by
          have hi1 := Fin.succAbove_ne k.castSucc (k.succAbove s)
          have hi2 : Fin.succAbove k.castSucc (k.succAbove s) ≠ k.succ :=
            hkk ▸ (Fin.strictMono_succAbove k.castSucc).injective.ne (Fin.succAbove_ne k s)
          rw [map_smul,
            toStrictChainOrZero_single_of_isDegenerate (isDegenerate_face_of_ne hk hi1 hi2),
            smul_zero]
      rw [hrest, add_zero, map_smul, map_smul, face_castSucc_eq_face_succ_of_eq hk, Fin.val_succ,
        Fin.val_castSucc, pow_succ, mul_neg, mul_one, neg_smul, add_neg_cancel]
    · have hsm : StrictMono σ := (σ.not_isDegenerate_iff_strictMono).mp hdeg
      rw [toStrictChainOrZero_single_of_strictMono σ hsm 1, boundary_single,
        monotoneBoundary_single, one_smul, one_smul, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, toStrictChainOrZero_single_of_strictMono (σ.face i)
        (hsm.comp (Fin.strictMono_succAbove i)) 1]
      rfl

end DegenerateProjection

/-! ### Functoriality and Quillen's prism homotopy / conical contraction theory -/

section PreorderFunctoriality
variable {P Q : Type*} [Preorder P] [Preorder Q]

/-- Pushforward of a strict `p`-chain along a strictly monotone map `φ : P → Q`. -/
def StrictChain.map {p : ℕ} (φ : P → Q) (hφ : StrictMono φ) (σ : StrictChain P p) :
    StrictChain Q p := ⟨φ ∘ σ, hφ.comp σ.strictMono'⟩

/-- Covariant chain map induced on `PosetChain` by a strictly monotone map `φ : P → Q`. -/
def mapStrictMono (φ : P → Q) (hφ : StrictMono φ) (p : ℕ) : PosetChain P p →ₗ[ℤ] PosetChain Q p :=
  Finsupp.linearCombination ℤ (fun σ : StrictChain P p ↦ Finsupp.single (σ.map φ hφ) 1)

private lemma mapStrictMono_single (φ : P → Q) (hφ : StrictMono φ) (p : ℕ) (σ : StrictChain P p)
    (n : ℤ) : mapStrictMono φ hφ p (Finsupp.single σ n) = Finsupp.single (σ.map φ hφ) n := by
  simp only [mapStrictMono, Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul,
    mul_one]

/-- `mapStrictMono` commutes with `boundary`. -/
theorem boundary_comp_mapStrictMono (φ : P → Q) (hφ : StrictMono φ) (p : ℕ) :
    (boundary p).comp (mapStrictMono φ hφ (p + 1)) = (mapStrictMono φ hφ p).comp (boundary p) :=
  lhom_ext_single fun σ ↦ by
    simp only [LinearMap.coe_comp, Function.comp_apply, mapStrictMono_single, boundary_single,
      one_smul, map_sum, map_smul]
    rfl

/-- `mapStrictMono` preserves the augmentation at degree `0`. -/
theorem augment_comp_mapStrictMono (φ : P → Q) (hφ : StrictMono φ) :
    augment.comp (mapStrictMono φ hφ 0) = augment := lhom_ext_single fun σ ↦ by
    simp only [LinearMap.coe_comp, Function.comp_apply, mapStrictMono_single, augment_single]

/-- Pushforward of a monotone `p`-chain along an order-preserving map `f : P →o Q`. -/
def MonotoneChain.map {p : ℕ} (f : P →o Q) (σ : MonotoneChain P p) : MonotoneChain Q p :=
  ⟨f ∘ σ, f.monotone.comp σ.monotone'⟩

/-- Covariant chain map induced on `MonotonePosetChain` by an order-preserving map `f : P →o Q`. -/
def monotoneMapOrderHom (f : P →o Q) (p : ℕ) :
    MonotonePosetChain P p →ₗ[ℤ] MonotonePosetChain Q p :=
  Finsupp.linearCombination ℤ (fun σ : MonotoneChain P p ↦ Finsupp.single (σ.map f) 1)

private lemma monotoneMapOrderHom_single (f : P →o Q) (p : ℕ) (σ : MonotoneChain P p) (n : ℤ) :
    monotoneMapOrderHom f p (Finsupp.single σ n) = Finsupp.single (σ.map f) n := by
  simp only [monotoneMapOrderHom, Finsupp.linearCombination_single, Finsupp.smul_single,
    smul_eq_mul, mul_one]

/-- `monotoneMapOrderHom` commutes with `monotoneBoundary`. -/
theorem monotoneBoundary_comp_monotoneMapOrderHom (f : P →o Q) (p : ℕ) :
    (monotoneBoundary p).comp (monotoneMapOrderHom f (p + 1)) =
      (monotoneMapOrderHom f p).comp (monotoneBoundary p) := lhom_ext_single fun σ ↦ by
    simp only [LinearMap.coe_comp, Function.comp_apply, monotoneMapOrderHom_single,
      monotoneBoundary_single, one_smul, map_sum, map_smul]
    rfl

/-- The `k`-th `(p + 1)`-simplex `(f(v₀), ..., f(v_k), g(v_k), ..., g(v_p))` of Quillen's prism. -/
def prismSimplex {f g : P →o Q} (hfg : ∀ x : P, f x ≤ g x) {p : ℕ} (k : Fin (p + 1))
    (σ : MonotoneChain P p) : MonotoneChain Q (p + 1) where
  toFun m := if m ≤ k.castSucc then f (σ.degen k m) else g (σ.degen k m)
  monotone' a b hab := by
    dsimp only
    split_ifs with ha hb hb
    · exact f.monotone ((σ.degen k).monotone' hab)
    · have h2 : f (σ.degen k k.castSucc) ≤ g (σ.degen k k.succ) :=
        σ.degen_castSucc_eq_succ k ▸ hfg _
      exact le_trans (f.monotone ((σ.degen k).monotone' ha))
        (le_trans h2 (g.monotone ((σ.degen k).monotone' (Fin.not_le.mp hb))))
    · exact absurd (le_trans hab hb) ha
    · exact g.monotone ((σ.degen k).monotone' hab)

private lemma prismSimplex_face_zero_zero {f g : P →o Q} (hfg : ∀ x : P, f x ≤ g x) {p : ℕ}
    (σ : MonotoneChain P p) : (prismSimplex hfg 0 σ).face 0 = σ.map g := by
  ext m
  have hlt : (0 : Fin (p + 1)).castSucc < m.succ := Fin.castSucc_lt_succ_iff.mpr (Fin.zero_le m)
  change prismSimplex hfg 0 σ (Fin.succAbove 0 m) = g (σ m)
  rw [Fin.succAbove_zero]
  dsimp only [prismSimplex, MonotoneChain.degen]
  rw [ite_eq_right (not_le_of_gt hlt), Function.comp_apply,
    Fin.predAbove_of_castSucc_lt 0 m.succ hlt, Fin.pred_succ]

private lemma prismSimplex_face_last_last {f g : P →o Q} (hfg : ∀ x : P, f x ≤ g x) {p : ℕ}
    (σ : MonotoneChain P p) :
    (prismSimplex hfg (Fin.last p) σ).face (Fin.last (p + 1)) = σ.map f := by
  ext m
  have hm : m.castSucc ≤ (Fin.last p).castSucc := Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last m)
  change prismSimplex hfg (Fin.last p) σ (Fin.succAbove (Fin.last (p + 1)) m) = f (σ m)
  rw [Fin.succAbove_last]
  dsimp only [prismSimplex, MonotoneChain.degen]
  rw [ite_eq_left hm, Function.comp_apply, Fin.predAbove_of_le_castSucc _ _ hm,
    Fin.castPred_castSucc]

private lemma prismSimplex_face_succ_eq_face_castSucc {f g : P →o Q} (hfg : ∀ x : P, f x ≤ g x)
    {p : ℕ} (j : Fin p) (σ : MonotoneChain P p) :
    (prismSimplex hfg j.castSucc σ).face j.castSucc.succ =
      (prismSimplex hfg j.succ σ).face j.succ.castSucc := by
  ext m
  have hj_lt : j.val < p := j.isLt
  have hm_lt : m.val < p + 1 := m.isLt
  have hpred : j.castSucc.predAbove (j.castSucc.succ.succAbove m) =
      j.succ.predAbove (j.succ.castSucc.succAbove m) := Fin.ext <| by
    simp only [val_predAbove, val_succAbove, Fin.val_castSucc, Fin.val_succ]
    split_ifs
    all_goals omega
  have hcond : (j.castSucc.succ.succAbove m ≤ j.castSucc.castSucc) ↔
      (j.succ.castSucc.succAbove m ≤ j.succ.castSucc) := by
    simp only [Fin.le_def, val_succAbove, Fin.val_castSucc, Fin.val_succ]
    split_ifs
    all_goals omega
  change prismSimplex hfg j.castSucc σ (j.castSucc.succ.succAbove m) =
    prismSimplex hfg j.succ σ (j.succ.castSucc.succAbove m)
  dsimp only [prismSimplex, MonotoneChain.degen, Function.comp_apply]
  rw [hpred]
  by_cases hm : j.succ.castSucc.succAbove m ≤ j.succ.castSucc
  · rw [ite_eq_left (hcond.mpr hm), ite_eq_left hm]
  · rw [ite_eq_right (mt hcond.mp hm), ite_eq_right hm]

private lemma prismSimplex_face_offDiag {f g : P →o Q} (hfg : ∀ x : P, f x ≤ g x) {q : ℕ}
    (k : Fin (q + 2)) (s : Fin (q + 1)) (σ : MonotoneChain P (q + 1)) :
    (prismSimplex hfg k σ).face (Fin.succAbove k.castSucc (k.succAbove s)) =
      prismSimplex hfg (s.predAbove k) (σ.face (k.succAbove s)) := by
  ext m
  have hm_lt : m.val < q + 2 := m.isLt
  have hk_lt : k.val < q + 2 := k.isLt
  have hs_lt : s.val < q + 1 := s.isLt
  have hpred : k.predAbove ((Fin.succAbove k.castSucc (k.succAbove s)).succAbove m) =
      (k.succAbove s).succAbove ((s.predAbove k).predAbove m) := Fin.ext <| by
    simp only [val_predAbove, val_succAbove, Fin.val_castSucc]
    split_ifs
    all_goals omega
  have hcond : ((Fin.succAbove k.castSucc (k.succAbove s)).succAbove m ≤ k.castSucc) ↔
      (m ≤ (s.predAbove k).castSucc) := by
    simp only [Fin.le_def, val_succAbove, val_predAbove, Fin.val_castSucc]
    split_ifs
    all_goals omega
  change prismSimplex hfg k σ ((Fin.succAbove k.castSucc (k.succAbove s)).succAbove m) =
    prismSimplex hfg (s.predAbove k) (σ.face (k.succAbove s)) m
  dsimp only [prismSimplex, MonotoneChain.degen, MonotoneChain.face, Function.comp_apply]
  rw [hpred]
  by_cases hm : m ≤ (s.predAbove k).castSucc
  · rw [ite_eq_left (hcond.mpr hm), ite_eq_left hm]
  · rw [ite_eq_right (mt hcond.mp hm), ite_eq_right hm]

private lemma neg_one_pow_prism_offDiag (q : ℕ) (k : Fin (q + 2)) (s : Fin (q + 1)) :
    ((-1 : ℤ) ^ (k : ℕ) * (-1 : ℤ) ^ (Fin.succAbove k.castSucc (k.succAbove s) : ℕ)) =
      -((-1 : ℤ) ^ (k.succAbove s : ℕ) * (-1 : ℤ) ^ (s.predAbove k : ℕ)) := by
  have hswap := neg_one_pow_doubleFaceSwap q (k, s)
  dsimp only at hswap
  rw [hswap]
  rcases lt_or_ge s.castSucc k with hsk | hks
  · rw [Fin.succAbove_of_castSucc_lt k s hsk,
      Fin.succAbove_of_castSucc_lt k.castSucc s.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hsk),
      neg_neg]
    rfl
  · rw [Fin.succAbove_of_le_castSucc k s hks,
      Fin.succAbove_of_le_castSucc k.castSucc s.succ
        (le_trans (Fin.castSucc_le_castSucc_iff.mpr hks) (le_of_lt s.castSucc.castSucc_lt_succ)),
      neg_neg, Fin.val_succ, Fin.val_succ, ← pow_add, ← pow_add,
      show (k : ℕ) + ((s : ℕ) + 1 + 1) = ((k : ℕ) + (s : ℕ)) + 2 by omega,
      pow_add, neg_one_sq, mul_one]

/-- Quillen's prism operator on `MonotonePosetChain` for `f, g : P →o Q` with `∀ x, f x ≤ g x`. -/
def monotonePrismHomotopy {f g : P →o Q} (hfg : ∀ x : P, f x ≤ g x) (p : ℕ) :
    MonotonePosetChain P p →ₗ[ℤ] MonotonePosetChain Q (p + 1) :=
  Finsupp.linearCombination ℤ fun σ : MonotoneChain P p ↦
    ∑ k : Fin (p + 1), (-1 : ℤ) ^ (k : ℕ) • Finsupp.single (prismSimplex hfg k σ) 1

private lemma monotonePrismHomotopy_single {f g : P →o Q} (hfg : ∀ x : P, f x ≤ g x) (p : ℕ)
    (σ : MonotoneChain P p) (n : ℤ) : monotonePrismHomotopy hfg p (Finsupp.single σ n) =
      n • ∑ k : Fin (p + 1), (-1 : ℤ) ^ (k : ℕ) • Finsupp.single (prismSimplex hfg k σ) 1 := by
  simp only [monotonePrismHomotopy, Finsupp.linearCombination_single]

/-- Degree-`0` prism homotopy identity `∂_0 ∘ h_0 = g_* - f_*` on `MonotonePosetChain`. -/
theorem monotoneBoundary_comp_monotonePrismHomotopy_zero {f g : P →o Q}
    (hfg : ∀ x : P, f x ≤ g x) : (monotoneBoundary 0).comp (monotonePrismHomotopy hfg 0) =
      monotoneMapOrderHom g 0 - monotoneMapOrderHom f 0 := lhom_ext_single fun σ ↦ by
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.sub_apply,
      monotonePrismHomotopy_single, monotoneMapOrderHom_single, one_smul]
    rw [Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_smul, monotoneBoundary_single]
    rw [Fin.sum_univ_succ, Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, zero_add, pow_one, neg_one_smul]
    rw [prismSimplex_face_zero_zero hfg σ, show (0 : Fin 1).succ = Fin.last 1 from rfl,
      show (0 : Fin 1) = Fin.last 0 from rfl, prismSimplex_face_last_last hfg σ, sub_eq_add_neg]

private lemma prism_diag_telescoping {M : Type*} [AddCommGroup M] (q : ℕ)
    (D : Fin (q + 2) → Fin (q + 3) → M)
    (htel : ∀ j : Fin (q + 1), D j.castSucc j.castSucc.succ = D j.succ j.succ.castSucc) :
    ∑ k : Fin (q + 2), ((-1 : ℤ) ^ (k : ℕ) * (-1 : ℤ) ^ (k.castSucc : ℕ)) • D k k.castSucc +
      ∑ k : Fin (q + 2), ((-1 : ℤ) ^ (k : ℕ) * (-1 : ℤ) ^ (k.succ : ℕ)) • D k k.succ =
        D 0 0 - D (Fin.last (q + 1)) (Fin.last (q + 2)) := by
  have hpow_eq : ∀ k : Fin (q + 2), (-1 : ℤ) ^ (k : ℕ) * (-1 : ℤ) ^ (k.castSucc : ℕ) = 1 := fun k ↦
    by rw [Fin.val_castSucc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hpow_succ : ∀ k : Fin (q + 2), (-1 : ℤ) ^ (k : ℕ) * (-1 : ℤ) ^ (k.succ : ℕ) = -1 := fun k ↦
    by rw [Fin.val_succ, pow_succ, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
      one_mul]
  simp only [hpow_eq, one_smul, hpow_succ, neg_one_smul, Finset.sum_neg_distrib]
  rw [Fin.sum_univ_succ (fun k : Fin (q + 2) ↦ D k k.castSucc),
    Fin.sum_univ_castSucc (fun k : Fin (q + 2) ↦ D k k.succ),
    Finset.sum_congr rfl fun j _ ↦ (htel j).symm,
    show (0 : Fin (q + 2)).castSucc = (0 : Fin (q + 3)) from rfl,
    show (Fin.last (q + 1)).succ = Fin.last (q + 2) from Fin.ext rfl]
  abel

/-- Positive-degree prism homotopy identity `∂_{q+1} ∘ h_{q+1} + h_q ∘ ∂_q = g_* - f_*` on
`MonotonePosetChain`. -/
theorem monotoneBoundary_comp_monotonePrismHomotopy_succ {f g : P →o Q}
    (hfg : ∀ x : P, f x ≤ g x) (q : ℕ) :
    (monotoneBoundary (q + 1)).comp (monotonePrismHomotopy hfg (q + 1)) +
      (monotonePrismHomotopy hfg q).comp (monotoneBoundary q) =
        monotoneMapOrderHom g (q + 1) - monotoneMapOrderHom f (q + 1) := by
  refine lhom_ext_single fun σ ↦ ?_
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.coe_comp, Function.comp_apply,
    monotonePrismHomotopy_single, monotoneBoundary_single, monotoneMapOrderHom_single, map_sum,
    map_smul, Finset.smul_sum, smul_smul, one_mul]
  let term : Fin (q + 2) → Fin (q + 3) → MonotonePosetChain Q (q + 1) := fun k i ↦
    ((-1 : ℤ) ^ (k : ℕ) * (-1 : ℤ) ^ (i : ℕ)) • Finsupp.single ((prismSimplex hfg k σ).face i) 1
  have hlhs : (∑ k : Fin (q + 2), ∑ i : Fin (q + 3), term k i) =
      ((∑ k : Fin (q + 2), term k k.castSucc) + (∑ k : Fin (q + 2), term k k.succ)) +
        ∑ k : Fin (q + 2), ∑ s : Fin (q + 1),
          term k (Fin.succAbove k.castSucc (k.succAbove s)) := by
    rw [Finset.sum_congr rfl fun k _ ↦ by
      rw [Fin.sum_univ_succAbove _ k.castSucc, Fin.sum_univ_succAbove _ k,
        Fin.succAbove_of_le_castSucc k.castSucc k (le_refl _), ← add_assoc],
      Finset.sum_add_distrib, Finset.sum_add_distrib]
  change (∑ k : Fin (q + 2), ∑ i : Fin (q + 3), term k i) +
    (∑ r : Fin (q + 2), ∑ s : Fin (q + 1), ((-1 : ℤ) ^ (r : ℕ) * (-1 : ℤ) ^ (s : ℕ)) •
      Finsupp.single (prismSimplex hfg s (σ.face r)) 1) = _
  have hdiag : (∑ k : Fin (q + 2), term k k.castSucc) + (∑ k : Fin (q + 2), term k k.succ) =
      Finsupp.single (σ.map g) 1 - Finsupp.single (σ.map f) 1 := by
    have htel := prism_diag_telescoping q
      (fun k i ↦ Finsupp.single ((prismSimplex hfg k σ).face i) (1 : ℤ))
      (fun j ↦ by rw [prismSimplex_face_succ_eq_face_castSucc hfg j σ])
    rw [prismSimplex_face_zero_zero hfg σ, prismSimplex_face_last_last hfg σ] at htel
    exact htel
  have hoff : (∑ k : Fin (q + 2), ∑ s : Fin (q + 1),
        term k (Fin.succAbove k.castSucc (k.succAbove s))) =
      -(∑ r : Fin (q + 2), ∑ s : Fin (q + 1), ((-1 : ℤ) ^ (r : ℕ) * (-1 : ℤ) ^ (s : ℕ)) •
          Finsupp.single (prismSimplex hfg s (σ.face r)) 1) := by
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv (doubleFaceSwap q) _ _ fun p ↦ ?_
    dsimp only [doubleFaceSwap, Equiv.coe_fn_mk, term]
    rw [prismSimplex_face_offDiag hfg p.1 p.2 σ, neg_one_pow_prism_offDiag q p.1 p.2, neg_smul]
  rw [hlhs, hdiag, hoff]
  abel

end PreorderFunctoriality

section PartialOrderHomotopy
variable {P Q R : Type*} [PartialOrder P] [PartialOrder Q] [PartialOrder R]

/-- Covariant chain map induced on `PosetChain` by `f : P →o Q` modulo degenerate chains. -/
def mapOrderHom (f : P →o Q) (p : ℕ) : PosetChain P p →ₗ[ℤ] PosetChain Q p :=
  (toStrictChainOrZero p).comp ((monotoneMapOrderHom f p).comp (chainInclusion p))

private lemma mapOrderHom_single (f : P →o Q) (p : ℕ) (σ : StrictChain P p) (n : ℤ) :
    mapOrderHom f p (Finsupp.single σ n) =
      toStrictChainOrZero p (Finsupp.single (σ.toMonotoneChain.map f) n) := by
  simp only [mapOrderHom, LinearMap.coe_comp, Function.comp_apply, chainInclusion_single,
    monotoneMapOrderHom_single]

private lemma toStrictChainOrZero_comp_monotoneMapOrderHom (f : P →o Q) (p : ℕ) :
    (toStrictChainOrZero p).comp (monotoneMapOrderHom f p) =
      (mapOrderHom f p).comp (toStrictChainOrZero p) := lhom_ext_single fun σ ↦ by
    simp only [LinearMap.coe_comp, Function.comp_apply, monotoneMapOrderHom_single]
    by_cases hdeg : σ.IsDegenerate
    · obtain ⟨i, hi⟩ := hdeg
      rw [toStrictChainOrZero_single_of_isDegenerate ⟨i, hi⟩ 1, map_zero,
        toStrictChainOrZero_single_of_isDegenerate ⟨i, congrArg f hi⟩ 1]
    · rw [toStrictChainOrZero_single_of_strictMono σ
          ((σ.not_isDegenerate_iff_strictMono).mp hdeg) 1, mapOrderHom_single]
      rfl

/-- Identity functoriality of `mapOrderHom`. -/
@[scoped simp]
theorem mapOrderHom_id (p : ℕ) : mapOrderHom (OrderHom.id : P →o P) p = LinearMap.id :=
  lhom_ext_single fun σ ↦ by
    rw [mapOrderHom_single, LinearMap.id_coe, id_eq,
      show σ.toMonotoneChain.map OrderHom.id = σ.toMonotoneChain from
        MonotoneChain.ext (funext fun _ ↦ rfl),
      toStrictChainOrZero_single_of_strictMono σ.toMonotoneChain σ.strictMono' 1]
    rfl

/-- Composition functoriality of `mapOrderHom`. -/
theorem mapOrderHom_comp (g : Q →o R) (f : P →o Q) (p : ℕ) :
    mapOrderHom (g.comp f) p = (mapOrderHom g p).comp (mapOrderHom f p) := LinearMap.ext fun c ↦ by
    have h1 := LinearMap.congr_fun (toStrictChainOrZero_comp_monotoneMapOrderHom g p)
      (monotoneMapOrderHom f p (chainInclusion p c))
    have h2 : monotoneMapOrderHom (g.comp f) p =
        (monotoneMapOrderHom g p).comp (monotoneMapOrderHom f p) := lhom_ext_single fun σ ↦ by
        simp only [LinearMap.coe_comp, Function.comp_apply, monotoneMapOrderHom_single]
        rfl
    simp only [mapOrderHom, LinearMap.coe_comp, Function.comp_apply] at h1 ⊢
    rw [h2, LinearMap.comp_apply, h1]

/-- `mapOrderHom` commutes with `boundary`. -/
theorem boundary_comp_mapOrderHom (f : P →o Q) (p : ℕ) :
    (boundary p).comp (mapOrderHom f (p + 1)) = (mapOrderHom f p).comp (boundary p) :=
  LinearMap.ext fun c ↦ by
    have h1 := LinearMap.congr_fun (boundary_comp_toStrictChainOrZero (P := Q) p)
      (monotoneMapOrderHom f (p + 1) (chainInclusion (p + 1) c))
    have h2 := LinearMap.congr_fun (monotoneBoundary_comp_monotoneMapOrderHom f p)
      (chainInclusion (p + 1) c)
    have h3 := LinearMap.congr_fun (chainInclusion_comp_boundary (P := P) p) c
    simp only [mapOrderHom, LinearMap.coe_comp, Function.comp_apply] at h1 h2 h3 ⊢
    rw [h1, h2, ← h3]

/-- `mapOrderHom` preserves `augment` at degree `0`. -/
@[scoped simp]
theorem augment_comp_mapOrderHom (f : P →o Q) : augment.comp (mapOrderHom f 0) = augment :=
  lhom_ext_single fun σ ↦ by
    have hsm : StrictMono (σ.toMonotoneChain.map f) := fun a b hab ↦
      absurd ((Fin.eq_zero a).trans (Fin.eq_zero b).symm) (ne_of_lt hab)
    rw [LinearMap.comp_apply, mapOrderHom_single, toStrictChainOrZero_single_of_strictMono _ hsm 1,
      augment_single, augment_single]

/-- `mapOrderHom f p` carries `ReducedCycle P p` into `ReducedCycle Q p`. -/
theorem mapOrderHom_mem_reducedCycle (f : P →o Q) {p : ℕ} {z : PosetChain P p}
    (hz : z ∈ ReducedCycle P p) : mapOrderHom f p z ∈ ReducedCycle Q p := by
  cases p with
  | zero => exact (LinearMap.congr_fun (augment_comp_mapOrderHom f) z).trans hz
  | succ q =>
    have hq : boundary q z = 0 := hz
    have h := LinearMap.congr_fun (boundary_comp_mapOrderHom f q) z
    simp only [LinearMap.coe_comp, Function.comp_apply] at h
    change boundary q (mapOrderHom f (q + 1) z) = 0
    rw [h, hq, map_zero]

/-- Induced `ℤ`-linear map on `ReducedPosetHomology` associated to `f : P →o Q`. -/
def mapHomology (f : P →o Q) (p : ℕ) : ReducedPosetHomology P p →ₗ[ℤ] ReducedPosetHomology Q p :=
  Submodule.mapQ ((PosetBoundary P p).comap (ReducedCycle P p).subtype)
    ((PosetBoundary Q p).comap (ReducedCycle Q p).subtype)
    ((mapOrderHom f p).restrict fun _ hz ↦ mapOrderHom_mem_reducedCycle f hz)
    (by
      rintro ⟨z, hz⟩ ⟨c, rfl⟩
      exact ⟨mapOrderHom f (p + 1) c, LinearMap.congr_fun (boundary_comp_mapOrderHom f p) c⟩)

private lemma mapHomology_mkHomology (f : P →o Q) {p : ℕ} (z : PosetChain P p)
    (hz : z ∈ ReducedCycle P p) : mapHomology f p (mkHomology z hz) =
      mkHomology (mapOrderHom f p z) (mapOrderHom_mem_reducedCycle f hz) := rfl

/-- Identity functoriality on `ReducedPosetHomology`. -/
@[scoped simp]
theorem mapHomology_id (p : ℕ) : mapHomology (OrderHom.id : P →o P) p = LinearMap.id :=
  homology_lhom_ext fun z hz ↦ by
    simp only [mapHomology_mkHomology, mapOrderHom_id, LinearMap.id_coe, id_eq]

/-- Composition functoriality on `ReducedPosetHomology`. -/
theorem mapHomology_comp (g : Q →o R) (f : P →o Q) (p : ℕ) :
    mapHomology (g.comp f) p = (mapHomology g p).comp (mapHomology f p) :=
  homology_lhom_ext fun z hz ↦ by
    simp only [LinearMap.coe_comp, Function.comp_apply, mapHomology_mkHomology, mapOrderHom_comp]

/-- Quillen's prism chain homotopy on `PosetChain` for `f, g : P →o Q` with `∀ x, f x ≤ g x`. -/
def prismHomotopy {f g : P →o Q} (hfg : ∀ x : P, f x ≤ g x) (p : ℕ) :
    PosetChain P p →ₗ[ℤ] PosetChain Q (p + 1) :=
  (toStrictChainOrZero (p + 1)).comp ((monotonePrismHomotopy hfg p).comp (chainInclusion p))

/-- Degree-`0` prism homotopy identity `∂_0 ∘ prismHomotopy_0 = g_* - f_*` on `PosetChain`. -/
theorem boundary_comp_prismHomotopy_zero {f g : P →o Q} (hfg : ∀ x : P, f x ≤ g x) :
    (boundary 0).comp (prismHomotopy hfg 0) = mapOrderHom g 0 - mapOrderHom f 0 :=
  LinearMap.ext fun c ↦ by
    have h1 := LinearMap.congr_fun (boundary_comp_toStrictChainOrZero (P := Q) 0)
      (monotonePrismHomotopy hfg 0 (chainInclusion 0 c))
    have h2 := LinearMap.congr_fun (monotoneBoundary_comp_monotonePrismHomotopy_zero hfg)
      (chainInclusion 0 c)
    simp only [prismHomotopy, mapOrderHom, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.sub_apply] at h1 h2 ⊢
    rw [h1, h2, map_sub]

/-- Positive-degree prism homotopy identity on `PosetChain`. -/
theorem boundary_comp_prismHomotopy_succ {f g : P →o Q} (hfg : ∀ x : P, f x ≤ g x) (q : ℕ) :
    (boundary (q + 1)).comp (prismHomotopy hfg (q + 1)) +
      (prismHomotopy hfg q).comp (boundary q) = mapOrderHom g (q + 1) - mapOrderHom f (q + 1) :=
  LinearMap.ext fun c ↦ by
    have h1 := LinearMap.congr_fun (boundary_comp_toStrictChainOrZero (P := Q) (q + 1))
      (monotonePrismHomotopy hfg (q + 1) (chainInclusion (q + 1) c))
    have h2 := LinearMap.congr_fun (chainInclusion_comp_boundary (P := P) q) c
    have h3 := LinearMap.congr_fun (monotoneBoundary_comp_monotonePrismHomotopy_succ hfg q)
      (chainInclusion (q + 1) c)
    simp only [prismHomotopy, mapOrderHom, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.coe_comp, Function.comp_apply] at h1 h2 h3 ⊢
    rw [h1, h2, ← map_add, h3, map_sub]

/-- Action of `prismHomotopy` on a reduced `p`-cycle realizes `g_* z - f_* z` as a boundary. -/
theorem boundary_prismHomotopy_of_mem_reducedCycle {f g : P →o Q} (hfg : ∀ x : P, f x ≤ g x)
    {p : ℕ} {z : PosetChain P p} (hz : z ∈ ReducedCycle P p) :
    boundary p (prismHomotopy hfg p z) = mapOrderHom g p z - mapOrderHom f p z := by
  cases p with
  | zero => exact LinearMap.congr_fun (boundary_comp_prismHomotopy_zero hfg) z
  | succ q =>
    have hq : boundary q z = 0 := hz
    have hid := LinearMap.congr_fun (boundary_comp_prismHomotopy_succ hfg q) z
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.coe_comp, Function.comp_apply,
      hq, map_zero, add_zero] at hid
    exact hid

/-- Quillen's Poset Homotopy Theorem: if `∀ x, f x ≤ g x`, then `mapHomology f = mapHomology g`. -/
theorem mapHomology_eq_of_le {f g : P →o Q} (hfg : ∀ x : P, f x ≤ g x) (p : ℕ) :
    mapHomology f p = mapHomology g p := homology_lhom_ext fun z hz ↦ by
    rw [mapHomology_mkHomology, mapHomology_mkHomology, eq_comm, mkHomology, mkHomology,
      Submodule.Quotient.eq, Submodule.mem_comap, Submodule.coe_subtype, AddSubgroupClass.coe_sub]
    exact ⟨prismHomotopy hfg p z, boundary_prismHomotopy_of_mem_reducedCycle hfg hz⟩

/-- Constant `0`-simplex `(c)` in `StrictChain X 0`. -/
def constStrictChainZero {X : Type*} [Preorder X] (c : X) : StrictChain X 0 :=
  ⟨fun _ ↦ c, fun a b hab ↦ absurd ((Fin.eq_zero a).trans (Fin.eq_zero b).symm) (ne_of_lt hab)⟩

private lemma mapOrderHom_const_eq_zero_of_mem_reducedCycle (c : Q) {p : ℕ} {z : PosetChain P p}
    (hz : z ∈ ReducedCycle P p) : mapOrderHom (OrderHom.const P c) p z = 0 := by
  cases p with
  | zero =>
    have hconst : mapOrderHom (OrderHom.const P c) 0 =
        (LinearMap.id.smulRight (Finsupp.single (constStrictChainZero c) 1)).comp augment :=
      lhom_ext_single fun σ ↦ by
        simp only [LinearMap.coe_comp, Function.comp_apply, mapOrderHom_single, augment_single,
          LinearMap.smulRight_apply, LinearMap.id_coe, id_eq, one_smul]
        exact toStrictChainOrZero_single_of_strictMono _ (constStrictChainZero c).strictMono' 1
    have hz0 : augment z = 0 := hz
    rw [hconst, LinearMap.comp_apply, hz0, map_zero]
  | succ q =>
    have hzero : mapOrderHom (OrderHom.const P c) (q + 1) = 0 := lhom_ext_single fun σ ↦ by
        rw [mapOrderHom_single, LinearMap.zero_apply]
        exact toStrictChainOrZero_single_of_isDegenerate ⟨0, rfl⟩ 1
    rw [hzero, LinearMap.zero_apply]

/-- A constant order homomorphism induces the zero map on `ReducedPosetHomology`. -/
@[scoped simp]
theorem mapHomology_const (c : Q) (p : ℕ) : mapHomology (OrderHom.const P c) p = 0 :=
  homology_lhom_ext fun z hz ↦ by
    rw [mapHomology_mkHomology, LinearMap.zero_apply, mkHomology_eq_zero_iff,
      mapOrderHom_const_eq_zero_of_mem_reducedCycle c hz]
    exact Submodule.zero_mem _

/-- Explicit two-step star boundary formula realizing every reduced cycle `z` as a boundary. -/
theorem boundary_star_contraction_of_mem_reducedCycle {c : P} {r : P →o P}
    (hxr : ∀ x : P, OrderHom.id x ≤ r x) (hcr : ∀ x : P, OrderHom.const P c x ≤ r x) {p : ℕ}
    {z : PosetChain P p} (hz : z ∈ ReducedCycle P p) :
    boundary p (prismHomotopy hcr p z - prismHomotopy hxr p z) = z := by
  rw [map_sub, boundary_prismHomotopy_of_mem_reducedCycle hcr hz,
    boundary_prismHomotopy_of_mem_reducedCycle hxr hz,
    mapOrderHom_const_eq_zero_of_mem_reducedCycle c hz, mapOrderHom_id, LinearMap.id_coe, id_eq]
  abel

/-- Quillen's two-step star contraction: `∃ c r, ∀ x, x ≤ r x ∧ c ≤ r x` kills reduced homology. -/
theorem subsingleton_reducedPosetHomology_of_star_contraction
    (hstar : ∃ (c : P) (r : P →o P), ∀ x : P, x ≤ r x ∧ c ≤ r x) (p : ℕ) :
    Subsingleton (ReducedPosetHomology P p) :=
  let ⟨_, _, hr⟩ := hstar
  subsingleton_reducedPosetHomology_iff.mpr fun z hz ↦
    ⟨prismHomotopy (fun x ↦ (hr x).2) p z - prismHomotopy (fun x ↦ (hr x).1) p z,
      boundary_star_contraction_of_mem_reducedCycle (fun x ↦ (hr x).1) (fun x ↦ (hr x).2) hz⟩

/-- Upper-cone contractibility: `∃ c : P, ∀ x, x ≤ c` implies `Subsingleton` reduced homology. -/
theorem subsingleton_reducedPosetHomology_of_upper_cone (hcone : ∃ c : P, ∀ x : P, x ≤ c)
    (p : ℕ) : Subsingleton (ReducedPosetHomology P p) :=
  let ⟨c, hc⟩ := hcone
  subsingleton_reducedPosetHomology_of_star_contraction
    ⟨c, OrderHom.const P c, fun x ↦ ⟨hc x, le_refl c⟩⟩ p

/-- Lower-cone contractibility: `∃ c : P, ∀ x, c ≤ x` implies `Subsingleton` reduced homology. -/
theorem subsingleton_reducedPosetHomology_of_lower_cone (hcone : ∃ c : P, ∀ x : P, c ≤ x)
    (p : ℕ) : Subsingleton (ReducedPosetHomology P p) :=
  let ⟨c, hc⟩ := hcone
  subsingleton_reducedPosetHomology_of_star_contraction
    ⟨c, OrderHom.id, fun x ↦ ⟨le_refl x, hc x⟩⟩ p

end PartialOrderHomotopy

/-! ### Relative quotient chain complex for downward-closed subposets with maximal complement -/

/-- Strictly smaller lower link `{x : P // x < m}` of an element `m : P`. -/
abbrev LowerLink (P : Type*) [Preorder P] (m : P) : Type _ := {x : P // x < m}

/-- Submodule of `PosetChain P p` spanned by strict `p`-chains supported in `S : Set P`. -/
abbrev SubposetChainSubmodule {P : Type*} [PartialOrder P] (S : Set P) (p : ℕ) :
    Submodule ℤ (PosetChain P p) :=
  LinearMap.range (mapStrictMono (Subtype.val : ↥S → P) (Subtype.strictMono_coe _) p)

/-- Relative quotient `ℤ`-module `PosetChain P p ⧸ SubposetChainSubmodule S p`. -/
abbrev RelativePosetChain (P : Type*) [PartialOrder P] (S : Set P) (p : ℕ) : Type _ :=
  PosetChain P p ⧸ SubposetChainSubmodule S p

section RelativeQuotient
variable {P : Type*} [PartialOrder P]

/-- Any strict `p`-chain supported in `S` defines an element of `SubposetChainSubmodule S p`. -/
theorem single_mem_subposetChainSubmodule {S : Set P} {p : ℕ} {σ : StrictChain P p}
    (hσ : ∀ i : Fin (p + 1), σ i ∈ S) (n : ℤ) : Finsupp.single σ n ∈ SubposetChainSubmodule S p :=
  let τ : StrictChain ↥S p := ⟨fun i ↦ ⟨σ i, hσ i⟩, fun _ _ hab ↦ σ.strictMono' hab⟩
  ⟨Finsupp.single τ n, mapStrictMono_single Subtype.val (Subtype.strictMono_coe _) p τ n⟩

/-- Induced relative boundary `RelativePosetChain P S (p + 1) →ₗ[ℤ] RelativePosetChain P S p`. -/
def relativeBoundary (S : Set P) (p : ℕ) :
    RelativePosetChain P S (p + 1) →ₗ[ℤ] RelativePosetChain P S p :=
  Submodule.mapQ (SubposetChainSubmodule S (p + 1)) (SubposetChainSubmodule S p) (boundary p)
    (by
      rintro _ ⟨c, rfl⟩
      exact ⟨boundary p c, (LinearMap.congr_fun
        (boundary_comp_mapStrictMono Subtype.val (Subtype.strictMono_coe _) p) c).symm⟩)

/-- For downward-closed `S`, a strict chain lies in `S` iff its top vertex `σ (Fin.last p) ∈ S`. -/
theorem forall_mem_iff_last_mem {S : Set P} (hS : ∀ ⦃x y : P⦄, x ≤ y → y ∈ S → x ∈ S) {p : ℕ}
    (σ : StrictChain P p) : (∀ i : Fin (p + 1), σ i ∈ S) ↔ σ (Fin.last p) ∈ S :=
  ⟨fun h ↦ h (Fin.last p), fun hlast i ↦ hS (σ.strictMono'.monotone (Fin.le_last i)) hlast⟩

private lemma mem_of_lt_notMem {S : Set P} (hMax : ∀ m ∈ Sᶜ, ∀ y : P, m ≤ y → y = m)
    {x y : P} (hlt : x < y) : x ∈ S :=
  Classical.byContradiction fun hx ↦ (ne_of_lt hlt) (hMax x hx y (le_of_lt hlt)).symm

/-- Every `(p + 1)`-chain outside downward-closed `S` with maximal complement `Sᶜ` has top vertex
in `Sᶜ` and remaining prefix strictly below it inside `S`. -/
theorem prefix_mem_of_not_forall_mem {S : Set P} (hS : ∀ ⦃x y : P⦄, x ≤ y → y ∈ S → x ∈ S)
    (hMax : ∀ m ∈ Sᶜ, ∀ y : P, m ≤ y → y = m) {p : ℕ} {σ : StrictChain P (p + 1)}
    (hnot : ¬ ∀ i : Fin (p + 2), σ i ∈ S) :
    σ (Fin.last (p + 1)) ∈ Sᶜ ∧
      ∀ i : Fin (p + 1), σ i.castSucc < σ (Fin.last (p + 1)) ∧ σ i.castSucc ∈ S :=
  ⟨fun hl ↦ hnot ((forall_mem_iff_last_mem hS σ).mpr hl), fun i ↦
    ⟨σ.strictMono' (Fin.castSucc_lt_last i),
      mem_of_lt_notMem hMax (σ.strictMono' (Fin.castSucc_lt_last i))⟩⟩

/-- Prefix of a strict `(p + 1)`-chain `σ` viewed in `LowerLink P (σ (Fin.last (p + 1)))`. -/
def prefixLowerLink {p : ℕ} (σ : StrictChain P (p + 1)) :
    StrictChain (LowerLink P (σ (Fin.last (p + 1)))) p where
  toFun i := ⟨σ i.castSucc, σ.strictMono' (Fin.castSucc_lt_last i)⟩
  strictMono' _ _ hab := σ.strictMono' (Fin.castSucc_lt_castSucc_iff.mpr hab)

/-- Appending a top element `m : P` to a strict `p`-chain `τ` in `LowerLink P m`. -/
def coneTop (m : P) {p : ℕ} (τ : StrictChain (LowerLink P m) p) : StrictChain P (p + 1) where
  toFun k := if hk : k.val < p + 1 then (τ ⟨k.val, hk⟩).1 else m
  strictMono' a b hab := by
    have hab' : a.val < b.val := hab
    have hb_lt : b.val < p + 2 := b.isLt
    dsimp only
    split_ifs with ha hb hb
    · exact τ.strictMono' (Fin.lt_def.mpr hab')
    · exact (τ ⟨a.val, ha⟩).2
    · omega
    · omega

/-- Top vertex of `coneTop m τ` is `m`. -/
@[scoped simp]
theorem coneTop_last (m : P) {p : ℕ} (τ : StrictChain (LowerLink P m) p) :
    coneTop m τ (Fin.last (p + 1)) = m := dite_eq_right (Nat.lt_irrefl _)

/-- Prefix evaluation of `coneTop m τ` at `i.castSucc`. -/
@[scoped simp]
theorem coneTop_castSucc (m : P) {p : ℕ} (τ : StrictChain (LowerLink P m) p) (i : Fin (p + 1)) :
    coneTop m τ i.castSucc = (τ i).1 := dite_eq_left i.isLt

/-- Coning `prefixLowerLink σ` with `σ (Fin.last (p + 1))` recovers `σ`. -/
@[scoped simp]
theorem coneTop_prefixLowerLink {p : ℕ} (σ : StrictChain P (p + 1)) :
    coneTop (σ (Fin.last (p + 1))) (prefixLowerLink σ) = σ := by
  ext k
  by_cases hk : k.val < p + 1
  · rw [← show (⟨k.val, hk⟩ : Fin (p + 1)).castSucc = k from Fin.ext rfl, coneTop_castSucc]
    rfl
  · have hk_lt : k.val < p + 2 := k.isLt
    have hkl : k = Fin.last (p + 1) := Fin.ext <| by
      rw [Fin.val_last]
      omega
    rw [hkl, coneTop_last]

private lemma coneTop_face_castSucc (m : P) {p : ℕ} (τ : StrictChain (LowerLink P m) (p + 1))
    (j : Fin (p + 2)) : (coneTop m τ).face j.castSucc = coneTop m (τ.face j) := by
  ext k
  by_cases hk : k.val < p + 1
  · let k₀ : Fin (p + 1) := ⟨k.val, hk⟩
    have hja : j.castSucc.succAbove k₀.castSucc = (j.succAbove k₀).castSucc := Fin.ext <| by
      simp only [val_succAbove, Fin.val_castSucc]
    rw [← show k₀.castSucc = k from Fin.ext rfl]
    change coneTop m τ (j.castSucc.succAbove k₀.castSucc) = coneTop m (τ.face j) k₀.castSucc
    rw [hja, coneTop_castSucc, coneTop_castSucc]
    rfl
  · have hk_lt : k.val < p + 2 := k.isLt
    have hkl : k = Fin.last (p + 1) := Fin.ext <| by
      rw [Fin.val_last]
      omega
    rw [hkl]
    change coneTop m τ (j.castSucc.succAbove (Fin.last (p + 1))) =
      coneTop m (τ.face j) (Fin.last (p + 1))
    rw [Fin.succAbove_of_le_castSucc j.castSucc (Fin.last (p + 1))
        (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last j)),
      Fin.succ_last, coneTop_last, coneTop_last]

/-- Linear equivalence `RelativePosetChain P S p ≃ₗ[ℤ] (γ →₀ ℤ)` from a bijection outside `S`. -/
def relativeChainBasisEquiv {S : Set P} {p : ℕ} {γ : Type*} (Q : StrictChain P p → Prop)
    (hQS : ∀ τ : StrictChain ↥S p, Q (τ.map Subtype.val (Subtype.strictMono_coe _)))
    (hQmem : ∀ σ : StrictChain P p, Q σ → ∀ i : Fin (p + 1), σ i ∈ S)
    (φ : ∀ σ : StrictChain P p, ¬ Q σ → γ) (ψ : γ → StrictChain P p) (hψ : ∀ g : γ, ¬ Q (ψ g))
    (hφψ : ∀ g : γ, φ (ψ g) (hψ g) = g)
    (hψφ : ∀ (σ : StrictChain P p) (h : ¬ Q σ), ψ (φ σ h) = σ) :
    RelativePosetChain P S p ≃ₗ[ℤ] (γ →₀ ℤ) :=
  let raw : PosetChain P p →ₗ[ℤ] (γ →₀ ℤ) := Finsupp.linearCombination ℤ fun σ : StrictChain P p ↦
    @dite _ (Q σ) (Classical.propDecidable _) (fun _ ↦ 0) (fun h ↦ Finsupp.single (φ σ h) 1)
  let fwd : RelativePosetChain P S p →ₗ[ℤ] (γ →₀ ℤ) :=
    Submodule.liftQ (SubposetChainSubmodule S p) raw (by
      rintro _ ⟨c, rfl⟩
      rw [LinearMap.mem_ker]
      induction c using Finsupp.induction_linear with
      | zero => simp only [map_zero]
      | add _ _ h1 h2 => simp only [map_add, h1, h2, add_zero]
      | single τ n =>
        simp only [raw, mapStrictMono, Finsupp.linearCombination_single, Finsupp.smul_single,
          smul_eq_mul, mul_one]
        rw [dite_eq_left (hQS τ), smul_zero])
  let bwd : (γ →₀ ℤ) →ₗ[ℤ] RelativePosetChain P S p :=
    Finsupp.linearCombination ℤ fun g : γ ↦ Submodule.Quotient.mk (Finsupp.single (ψ g) 1)
  LinearEquiv.ofLinearMap fwd bwd (Finsupp.lhom_ext fun g n ↦ by
      rw [LinearMap.comp_apply, LinearMap.id_apply]
      dsimp only [bwd, fwd]
      rw [Finsupp.linearCombination_single, map_smul, Submodule.liftQ_apply]
      dsimp only [raw]
      rw [Finsupp.linearCombination_single, one_smul, dite_eq_right (hψ g), hφψ g,
        Finsupp.smul_single, smul_eq_mul, mul_one])
    (LinearMap.ext fun x ↦ by
      obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      induction c using Finsupp.induction_linear with
      | zero => simp only [Submodule.Quotient.mk_zero, map_zero]
      | add _ _ h1 h2 =>
        rw [Submodule.Quotient.mk_add, LinearMap.comp_apply, map_add, map_add, LinearMap.id_apply]
        exact congrArg₂ (· + ·) h1 h2
      | single σ n =>
        rw [LinearMap.comp_apply, LinearMap.id_apply]
        dsimp only [fwd]
        rw [Submodule.liftQ_apply]
        dsimp only [raw, bwd]
        rw [Finsupp.linearCombination_single]
        by_cases h : Q σ
        · rw [dite_eq_left h, smul_zero, map_zero, eq_comm, Submodule.Quotient.mk_eq_zero]
          exact single_mem_subposetChainSubmodule (hQmem σ h) n
        · rw [dite_eq_right h, map_smul, Finsupp.linearCombination_single, one_smul, hψφ σ h,
            ← Submodule.mkQ_apply, ← map_smul, Submodule.mkQ_apply, Finsupp.smul_single,
            smul_eq_mul, mul_one])

/-- Canonical degree-`0` isomorphism `RelativePosetChain P S 0 ≃ₗ[ℤ] (↥Sᶜ →₀ ℤ)`. -/
def relativeChainZeroEquiv (S : Set P) : RelativePosetChain P S 0 ≃ₗ[ℤ] (↥Sᶜ →₀ ℤ) :=
  relativeChainBasisEquiv (fun σ ↦ σ 0 ∈ S) (fun τ ↦ (τ 0).2)
    (fun _ h i ↦ Fin.eq_zero i ▸ h) (fun σ h ↦ ⟨σ 0, h⟩) (fun m ↦ constStrictChainZero m.1)
    (fun m ↦ m.2) (fun _ ↦ rfl)
    (fun σ _ ↦ StrictChain.ext (funext fun i ↦ (congrArg σ (Fin.eq_zero i)).symm))

/-- Canonical direct-sum decomposition of `RelativePosetChain P S (p + 1)` over `m : ↥Sᶜ`. -/
def relativeChainEquivDirectSum {S : Set P} (hS : ∀ ⦃x y : P⦄, x ≤ y → y ∈ S → x ∈ S) (p : ℕ) :
    RelativePosetChain P S (p + 1) ≃ₗ[ℤ] ⨁ m : ↥Sᶜ, PosetChain (LowerLink P m.1) p :=
  (relativeChainBasisEquiv (fun σ ↦ σ (Fin.last (p + 1)) ∈ S)
    (fun τ ↦ (τ (Fin.last (p + 1))).2) (fun σ h ↦ (forall_mem_iff_last_mem hS σ).mpr h)
    (fun σ h ↦ (⟨⟨σ (Fin.last (p + 1)), h⟩, prefixLowerLink σ⟩ :
      Σ m : ↥Sᶜ, StrictChain (LowerLink P m.1) p))
    (fun s ↦ coneTop s.1.1 s.2)
    (fun s ↦ by
      rw [coneTop_last]
      exact s.1.2)
    (fun ⟨m, τ⟩ ↦ by
      refine Sigma.ext (Subtype.ext (coneTop_last m.1 τ)) ?_
      suffices h : ∀ (x : P) (_ : x = m.1) (ρ : StrictChain (LowerLink P x) p),
          (∀ i, (ρ i).1 = (τ i).1) → HEq ρ τ from
        h _ (coneTop_last m.1 τ) _ fun i ↦ coneTop_castSucc m.1 τ i
      rintro _ rfl ρ hρ
      exact heq_of_eq (StrictChain.ext (funext fun i ↦ Subtype.ext (hρ i))))
    (fun σ _ ↦ coneTop_prefixLowerLink σ)).trans (sigmaFinsuppLequivDFinsupp (R := ℤ))

private lemma split_single_apply {ι : Type*} {η : ι → Type*} (i j : ι) (x : η i) (n : ℤ) :
    Finsupp.split (Finsupp.single (⟨i, x⟩ : Σ k, η k) n) j =
      @dite _ (i = j) (Classical.propDecidable _) (fun h ↦ h ▸ Finsupp.single x n) (fun _ ↦ 0) := by
  ext y
  rw [Finsupp.split_apply]
  by_cases hij : i = j
  · subst hij
    rw [dite_eq_left rfl]
    by_cases hxy : x = y
    · subst hxy
      rw [Finsupp.single_eq_same, Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne (fun h ↦ hxy (eq_of_heq (Sigma.mk.inj h).2).symm),
        Finsupp.single_eq_of_ne (Ne.symm hxy)]
  · rw [dite_eq_right hij, Finsupp.coe_zero, Pi.zero_apply,
      Finsupp.single_eq_of_ne (fun h ↦ hij (Sigma.mk.inj h).1.symm)]

private lemma mk_coneTop_eq_symm {S : Set P} (hS : ∀ ⦃x y : P⦄, x ≤ y → y ∈ S → x ∈ S) {p : ℕ}
    (m₀ : ↥Sᶜ) (τ : StrictChain (LowerLink P m₀.1) p) (n : ℤ) :
    (Submodule.Quotient.mk (Finsupp.single (coneTop m₀.1 τ) n) : RelativePosetChain P S (p + 1)) =
      (relativeChainEquivDirectSum hS p).symm (sigmaFinsuppLequivDFinsupp (R := ℤ)
        (Finsupp.single (⟨m₀, τ⟩ : Σ k : ↥Sᶜ, StrictChain (LowerLink P k.1) p) n)) := by
  symm
  change Finsupp.linearCombination ℤ _ ((sigmaFinsuppLequivDFinsupp (R := ℤ)).symm
    (sigmaFinsuppLequivDFinsupp (R := ℤ)
      (Finsupp.single (⟨m₀, τ⟩ : Σ k : ↥Sᶜ, StrictChain (LowerLink P k.1) p) n))) = _
  rw [(sigmaFinsuppLequivDFinsupp (R := ℤ)).symm_apply_apply, Finsupp.linearCombination_single,
    ← Submodule.mkQ_apply, ← map_smul, Submodule.mkQ_apply, Finsupp.smul_single, smul_eq_mul,
    mul_one]

/-- Positive-degree relative boundary intertwining: `relativeBoundary S (p + 1)` acts componentwise
as `boundary p` on each lower-link complex `PosetChain (LowerLink P m.1)`. -/
theorem relativeChainEquivDirectSum_relativeBoundary_succ {S : Set P}
    (hS : ∀ ⦃x y : P⦄, x ≤ y → y ∈ S → x ∈ S) (hMax : ∀ m ∈ Sᶜ, ∀ y : P, m ≤ y → y = m) (p : ℕ)
    (x : RelativePosetChain P S (p + 2)) (m : ↥Sᶜ) :
    relativeChainEquivDirectSum hS p (relativeBoundary S (p + 1) x) m =
      boundary p (relativeChainEquivDirectSum hS (p + 1) x m) := by
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  induction c using Finsupp.induction_linear with
  | zero => simp only [Submodule.Quotient.mk_zero, map_zero, DFinsupp.zero_apply]
  | add _ _ h1 h2 =>
    rw [Submodule.Quotient.mk_add, map_add, map_add, DFinsupp.add_apply, map_add,
      DFinsupp.add_apply, map_add, h1, h2]
  | single σ n =>
    by_cases hmS : σ (Fin.last (p + 2)) ∈ S
    · rw [(Submodule.Quotient.mk_eq_zero _).mpr
        (single_mem_subposetChainSubmodule ((forall_mem_iff_last_mem hS σ).mpr hmS) n)]
      simp only [map_zero, DFinsupp.zero_apply]
    · let m₀ : ↥Sᶜ := ⟨σ (Fin.last (p + 2)), hmS⟩
      let τ : StrictChain (LowerLink P m₀.1) (p + 1) := prefixLowerLink σ
      rw [← coneTop_prefixLowerLink σ]
      change relativeChainEquivDirectSum hS p
          (Submodule.Quotient.mk (boundary (p + 1) (Finsupp.single (coneTop m₀.1 τ) n))) m =
        boundary p (relativeChainEquivDirectSum hS (p + 1)
          (Submodule.Quotient.mk (Finsupp.single (coneTop m₀.1 τ) n)) m)
      rw [mk_coneTop_eq_symm hS m₀ τ n, (relativeChainEquivDirectSum hS (p + 1)).apply_symm_apply,
        boundary_single, Fin.sum_univ_castSucc, smul_add, Submodule.Quotient.mk_add, map_add,
        DFinsupp.add_apply]
      have hlast_S : ∀ i : Fin (p + 2), ((coneTop m₀.1 τ).face (Fin.last (p + 2))) i ∈ S :=
        fun i ↦ by
          change coneTop m₀.1 τ ((Fin.last (p + 2)).succAbove i) ∈ S
          rw [Fin.succAbove_last, coneTop_castSucc]
          exact mem_of_lt_notMem hMax (τ i).2
      have hkill : (Submodule.Quotient.mk (n • (-1 : ℤ) ^ (Fin.last (p + 2) : ℕ) •
          Finsupp.single ((coneTop m₀.1 τ).face (Fin.last (p + 2))) 1) :
            RelativePosetChain P S (p + 1)) = 0 := by
        rw [smul_smul, Finsupp.smul_single, Submodule.Quotient.mk_eq_zero]
        exact single_mem_subposetChainSubmodule hlast_S _
      have hsum : (Submodule.Quotient.mk (n • ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i.castSucc : ℕ) •
          Finsupp.single ((coneTop m₀.1 τ).face i.castSucc) 1) : RelativePosetChain P S (p + 1)) =
            (relativeChainEquivDirectSum hS p).symm (sigmaFinsuppLequivDFinsupp (R := ℤ)
              (∑ i : Fin (p + 2), Finsupp.single
                (⟨m₀, τ.face i⟩ : Σ k : ↥Sᶜ, StrictChain (LowerLink P k.1) p)
                (n * (-1 : ℤ) ^ (i : ℕ)))) := by
        rw [Finset.smul_sum, ← Submodule.mkQ_apply, map_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_smul, Finsupp.smul_single, smul_eq_mul, mul_one, Submodule.mkQ_apply,
          coneTop_face_castSucc, Fin.val_castSucc, mk_coneTop_eq_symm hS m₀ (τ.face i)]
      rw [hkill, map_zero, DFinsupp.zero_apply, add_zero, hsum,
        (relativeChainEquivDirectSum hS p).apply_symm_apply, map_sum,
        ← DFinsupp.lapply_apply (R := ℤ) m, map_sum]
      change (∑ i : Fin (p + 2), Finsupp.split (Finsupp.single
          (⟨m₀, τ.face i⟩ : Σ k : ↥Sᶜ, StrictChain (LowerLink P k.1) p)
          (n * (-1 : ℤ) ^ (i : ℕ))) m) =
        boundary p (Finsupp.split (Finsupp.single
          (⟨m₀, τ⟩ : Σ k : ↥Sᶜ, StrictChain (LowerLink P k.1) (p + 1)) n) m)
      rw [split_single_apply]
      by_cases hm_eq : m₀ = m
      · subst hm_eq
        rw [dite_eq_left rfl, boundary_single, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [split_single_apply, dite_eq_left rfl, smul_smul, Finsupp.smul_single, smul_eq_mul,
          mul_one]
      · rw [dite_eq_right hm_eq, map_zero]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [split_single_apply, dite_eq_right hm_eq]

/-- Degree-`0` relative boundary intertwining: `relativeBoundary S 0` acts via `augment`. -/
theorem relativeChainZeroEquiv_relativeBoundary_zero {S : Set P}
    (hS : ∀ ⦃x y : P⦄, x ≤ y → y ∈ S → x ∈ S) (hMax : ∀ m ∈ Sᶜ, ∀ y : P, m ≤ y → y = m)
    (x : RelativePosetChain P S 1) (m : ↥Sᶜ) :
    relativeChainZeroEquiv S (relativeBoundary S 0 x) m =
      augment (relativeChainEquivDirectSum hS 0 x m) := by
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  induction c using Finsupp.induction_linear with
  | zero => simp only [Submodule.Quotient.mk_zero, map_zero, Finsupp.coe_zero,
      DFinsupp.zero_apply, Pi.zero_apply]
  | add _ _ h1 h2 =>
    rw [Submodule.Quotient.mk_add, map_add, map_add, Finsupp.add_apply, map_add,
      DFinsupp.add_apply, map_add, h1, h2]
  | single σ n =>
    by_cases hmS : σ (Fin.last 1) ∈ S
    · rw [(Submodule.Quotient.mk_eq_zero _).mpr
        (single_mem_subposetChainSubmodule ((forall_mem_iff_last_mem hS σ).mpr hmS) n)]
      simp only [map_zero, Finsupp.coe_zero, DFinsupp.zero_apply, Pi.zero_apply]
    · let m₀ : ↥Sᶜ := ⟨σ (Fin.last 1), hmS⟩
      let τ : StrictChain (LowerLink P m₀.1) 0 := prefixLowerLink σ
      rw [← coneTop_prefixLowerLink σ]
      change relativeChainZeroEquiv S
          (Submodule.Quotient.mk (boundary 0 (Finsupp.single (coneTop m₀.1 τ) n))) m =
        augment (relativeChainEquivDirectSum hS 0
          (Submodule.Quotient.mk (Finsupp.single (coneTop m₀.1 τ) n)) m)
      rw [mk_coneTop_eq_symm hS m₀ τ n, (relativeChainEquivDirectSum hS 0).apply_symm_apply,
        boundary_single, Fin.sum_univ_succ, Fin.sum_univ_one]
      simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, zero_add, pow_one, neg_one_smul,
        smul_add, smul_neg, Submodule.Quotient.mk_add, Submodule.Quotient.mk_neg, map_add, map_neg,
        Finsupp.add_apply, Finsupp.neg_apply]
      have hf1_S : ∀ i : Fin 1, ((coneTop m₀.1 τ).face ((0 : Fin 1).succ)) i ∈ S := fun i ↦ by
        rw [Fin.eq_zero i]
        change coneTop m₀.1 τ ((Fin.last 1).succAbove 0) ∈ S
        rw [Fin.succAbove_last, coneTop_castSucc]
        exact mem_of_lt_notMem hMax (τ 0).2
      have hkill : (Submodule.Quotient.mk
          (n • Finsupp.single ((coneTop m₀.1 τ).face ((0 : Fin 1).succ)) 1) :
            RelativePosetChain P S 0) = 0 := by
        rw [Finsupp.smul_single, Submodule.Quotient.mk_eq_zero]
        exact single_mem_subposetChainSubmodule hf1_S _
      have hf0 : (coneTop m₀.1 τ).face 0 = constStrictChainZero m₀.1 :=
        StrictChain.ext (funext fun i ↦ by
          rw [Fin.eq_zero i]
          change coneTop m₀.1 τ (Fin.succAbove 0 0) = m₀.1
          rw [Fin.succAbove_zero, show Fin.succ (0 : Fin 1) = Fin.last 1 from rfl, coneTop_last])
      have hbwd0 : (Submodule.Quotient.mk (Finsupp.single (constStrictChainZero m₀.1) n) :
          RelativePosetChain P S 0) = (relativeChainZeroEquiv S).symm (Finsupp.single m₀ n) := by
        symm
        change Finsupp.linearCombination ℤ _ (Finsupp.single m₀ n) = _
        rw [Finsupp.linearCombination_single, ← Submodule.mkQ_apply, ← map_smul,
          Submodule.mkQ_apply, Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hkill, map_zero, Finsupp.coe_zero, Pi.zero_apply, neg_zero, add_zero, hf0,
        Finsupp.smul_single, smul_eq_mul, mul_one, hbwd0,
        (relativeChainZeroEquiv S).apply_symm_apply]
      change Finsupp.single m₀ n m = augment (Finsupp.split
        (Finsupp.single (⟨m₀, τ⟩ : Σ k : ↥Sᶜ, StrictChain (LowerLink P k.1) 0) n) m)
      rw [split_single_apply]
      by_cases hm_eq : m₀ = m
      · subst hm_eq
        rw [dite_eq_left rfl, Finsupp.single_eq_same, augment_single]
      · rw [dite_eq_right hm_eq, Finsupp.single_eq_of_ne (Ne.symm hm_eq), map_zero]

end RelativeQuotient

/-! ### Concrete ground producers and discrete disconnected sharpness counterexample -/

/-- Non-degenerate `2`-simplex `0 < 1 < 2` in the linear poset `Fin 3`. -/
def finThreeTopFlag : StrictChain (Fin 3) 2 := ⟨id, strictMono_id⟩

/-- Producer 1: `ReducedPosetHomology (Fin 3) p` is `Subsingleton` for all `p : ℕ`. -/
theorem subsingleton_reducedPosetHomology_fin_three (p : ℕ) :
    Subsingleton (ReducedPosetHomology (Fin 3) p) :=
  subsingleton_reducedPosetHomology_of_upper_cone ⟨Fin.last 2, Fin.le_last⟩ p

/-- Non-linearity witness on `Bool × Bool`: `(false, true)` and `(true, false)` are incomparable. -/
theorem bool_prod_incomparable :
    ¬ ((false, true) ≤ (true, false)) ∧ ¬ ((true, false) ≤ (false, true)) :=
  ⟨fun ⟨_, h⟩ ↦ Bool.noConfusion (le_antisymm h (Bool.false_le true)),
    fun ⟨h, _⟩ ↦ Bool.noConfusion (le_antisymm h (Bool.false_le true))⟩

/-- Explicit star-join endomorphism `x ↦ (true, x.2)` on `Bool × Bool`. -/
def boolDiamondStarHom : (Bool × Bool) →o (Bool × Bool) where
  toFun x := (true, x.2)
  monotone' _ _ hab := ⟨le_refl true, hab.2⟩

/-- Producer 2: `ReducedPosetHomology (Bool × Bool) p` is `Subsingleton` for all `p : ℕ`. -/
theorem subsingleton_reducedPosetHomology_bool_prod (p : ℕ) :
    Subsingleton (ReducedPosetHomology (Bool × Bool) p) :=
  subsingleton_reducedPosetHomology_of_star_contraction
    ⟨(true, false), boolDiamondStarHom, fun x ↦ ⟨⟨Bool.le_true x.1, le_refl x.2⟩,
      ⟨le_refl true, Bool.false_le x.2⟩⟩⟩ p

/-- Discrete two-element carrier equipped with the equality partial order `x ≤ y ↔ x = y`. -/
inductive DiscreteTwo : Type
  /-- First isolated element of `DiscreteTwo`. -/
  | zero : DiscreteTwo
  /-- Second isolated element of `DiscreteTwo`. -/
  | one : DiscreteTwo

/-- Equality partial order `x ≤ y ↔ x = y` on `DiscreteTwo`. -/
scoped instance instPartialOrderDiscreteTwo : PartialOrder DiscreteTwo where
  le x y := x = y
  lt _ _ := False
  le_refl _ := rfl
  le_trans _ _ _ h1 h2 := h1.trans h2
  lt_iff_le_not_ge _ _ := ⟨False.elim, fun ⟨h1, h2⟩ ↦ h2 h1.symm⟩
  le_antisymm _ _ h1 _ := h1

/-- Every positive-dimensional simplex type `StrictChain DiscreteTwo (p + 1)` is empty. -/
theorem isEmpty_strictChain_discreteTwo_succ (p : ℕ) : IsEmpty (StrictChain DiscreteTwo (p + 1)) :=
  ⟨fun σ ↦ σ.strictMono' (Fin.lt_def.mpr Nat.zero_lt_one : (0 : Fin (p + 2)) < 1)⟩

/-- In particular, `StrictChain DiscreteTwo 1` has no edges. -/
theorem isEmpty_strictChain_discreteTwo_one : IsEmpty (StrictChain DiscreteTwo 1) :=
  isEmpty_strictChain_discreteTwo_succ 0

/-- All `0`-boundaries on `DiscreteTwo` vanish (`PosetBoundary DiscreteTwo 0 = ⊥`). -/
theorem posetBoundary_discreteTwo_zero_eq_bot : PosetBoundary DiscreteTwo 0 = ⊥ := by
  rw [eq_bot_iff]
  rintro _ ⟨c, rfl⟩
  rw [show c = 0 from Finsupp.ext fun σ ↦ (isEmpty_strictChain_discreteTwo_one.false σ).elim,
    map_zero]
  exact Submodule.zero_mem ⊥

/-- Canonical `ℤ`-linear isomorphism `ReducedCycle DiscreteTwo 0 ≃ₗ[ℤ] ℤ`. -/
def reducedCycleDiscreteTwoZeroEquivInt : ReducedCycle DiscreteTwo 0 ≃ₗ[ℤ] ℤ :=
  let s0 : StrictChain DiscreteTwo 0 := constStrictChainZero DiscreteTwo.zero
  let s1 : StrictChain DiscreteTwo 0 := constStrictChainZero DiscreteTwo.one
  let hne : s1 ≠ s0 := fun h ↦ DiscreteTwo.noConfusion
    (congrArg (fun c : StrictChain DiscreteTwo 0 ↦ c 0) h)
  let fwd : ReducedCycle DiscreteTwo 0 →ₗ[ℤ] ℤ :=
    { toFun := fun z ↦ z.1 s0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let bwd : ℤ →ₗ[ℤ] ReducedCycle DiscreteTwo 0 :=
    { toFun := fun n ↦ ⟨n • (Finsupp.single s0 (1 : ℤ) - Finsupp.single s1 (1 : ℤ)), by
        change augment _ = 0
        rw [map_smul, map_sub, augment_single, augment_single, sub_self, smul_zero]⟩
      map_add' := fun a b ↦ Subtype.ext (add_smul a b _)
      map_smul' := fun r a ↦ Subtype.ext (mul_smul r a _) }
  LinearEquiv.ofLinearMap fwd bwd (LinearMap.ext fun n ↦ by
      change (n • (Finsupp.single s0 (1 : ℤ) - Finsupp.single s1 (1 : ℤ))) s0 = n
      rw [Finsupp.smul_apply, Finsupp.sub_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne hne.symm, sub_zero, smul_eq_mul, mul_one])
    (LinearMap.ext fun ⟨z, hz⟩ ↦ Subtype.ext <| by
      change z s0 • (Finsupp.single s0 (1 : ℤ) - Finsupp.single s1 (1 : ℤ)) = z
      have hdecomp : z = z s0 • Finsupp.single s0 (1 : ℤ) + z s1 • Finsupp.single s1 (1 : ℤ) := by
        ext σ
        cases h : σ 0 with
        | zero =>
          have hσ : σ = s0 := StrictChain.ext (funext fun i ↦ (congrArg σ (Fin.eq_zero i)).trans h)
          rw [hσ, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne hne.symm, smul_eq_mul, mul_one, smul_eq_mul, mul_zero, add_zero]
        | one =>
          have hσ : σ = s1 := StrictChain.ext (funext fun i ↦ (congrArg σ (Fin.eq_zero i)).trans h)
          rw [hσ, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
            Finsupp.single_eq_of_ne hne, Finsupp.single_eq_same, smul_eq_mul, mul_zero,
            smul_eq_mul, mul_one, zero_add]
      have haug : augment z = z s0 + z s1 := by
        conv_lhs => rw [hdecomp]
        simp only [map_add, map_smul, augment_single, smul_eq_mul, mul_one]
      have hz0 : augment z = 0 := hz
      conv_rhs => rw [hdecomp]
      rw [show z s1 = -z s0 by omega, smul_sub, neg_smul, sub_eq_add_neg])

/-- Canonical `ℤ`-linear isomorphism `ReducedPosetHomology DiscreteTwo 0 ≃ₗ[ℤ] ℤ`. -/
def reducedPosetHomologyDiscreteTwoZeroEquivInt : ReducedPosetHomology DiscreteTwo 0 ≃ₗ[ℤ] ℤ :=
  (Submodule.quotEquivOfEqBot _ (by
    rw [posetBoundary_discreteTwo_zero_eq_bot, Submodule.comap_bot,
      Submodule.ker_subtype])).trans reducedCycleDiscreteTwoZeroEquivInt

/-- Producer 3 (Sharpness): `ReducedPosetHomology DiscreteTwo 0` is `Nontrivial` (`≅ ℤ`). -/
theorem nontrivial_reducedPosetHomology_discreteTwo_zero :
    Nontrivial (ReducedPosetHomology DiscreteTwo 0) :=
  reducedPosetHomologyDiscreteTwoZeroEquivInt.toEquiv.nontrivial

end PaperLib.AlgebraicKTheory.SimplicialPoset
