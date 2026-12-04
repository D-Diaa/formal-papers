module

public import PaperLib.Combinatorics.Permutation.RubikCube.Basic
public import Mathlib.GroupTheory.SpecificGroups.Alternating

import PaperLib.Combinatorics.SlidingPuzzle.ThreeCycle
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Legal Invariants, Commutator Generators, and the Fundamental Theorem of the Rubik's Cube

This module establishes the Fundamental Theorem of the $3 \times 3 \times 3$ Rubik's cube and the
$2 \times 2 \times 2$ Pocket cube inside the ambient wreath-product model of
`PaperLib.Combinatorics.Permutation.RubikCube.Basic`.

Three global invariants constrain every reachable configuration in `rubikCubeGroup`:
1. The **total corner twist** `cornerTwistSumHom : CornerWreath →* Multiplicative (ZMod 3)` (whose
   additive value is `cornerTwistSum (w : CornerWreath) : ZMod 3`).
2. The **total edge flip** `edgeFlipSumHom : EdgeWreath →* Multiplicative (ZMod 2)` (whose additive
   value is `edgeFlipSum (w : EdgeWreath) : ZMod 2`).
3. The **joint permutation sign** `jointSignHom : AmbientCube →* ℤˣ` multiplying the corner and
   edge permutation signs.

Assembling these into `ambientInvariantHom` gives a surjective homomorphism onto
`Multiplicative (ZMod 3) × Multiplicative (ZMod 2) × ℤˣ` (index `12`) containing `rubikCubeGroup`
in its kernel, while `cornerTwistSumHom` (index `3`) contains `pocketCubeGroup` in its kernel.
Constructing explicit pure edge `3`-cycles, pure corner `3`-cycles, pure two-corner opposite
twists, and pure two-edge double flips inside `rubikCubeGroup` establishes the reverse inclusions
and yields exact memberships, computable `DecidablePred` and `Fintype` instances, exact group
orders (`43252003274489856000` and `88179840`), pocket-cube rigid-symmetry stabilizer order
(`3674160`), permutation surjectivity, and sharp unsolvable-configuration witnesses.

## Main definitions

- `PaperLib.RubikCube.cornerTwistSum`, `PaperLib.RubikCube.cornerTwistSumHom`,
  `PaperLib.RubikCube.edgeFlipSum`, `PaperLib.RubikCube.edgeFlipSumHom`,
  `PaperLib.RubikCube.jointSignHom`, `PaperLib.RubikCube.ambientInvariantHom`: global legal
  invariants on `CornerWreath`, `EdgeWreath`, and `AmbientCube`.
- `PaperLib.RubikCube.zeroEdgeFlipSubgroup`, `PaperLib.RubikCube.pureEdgeCycleWord`,
  `PaperLib.RubikCube.pureCornerCycleWord`, `PaperLib.RubikCube.pureCornerTwistWord`,
  `PaperLib.RubikCube.pureEdgeFlipWord`: zero-edge-flip subgroup and explicit commutator words.
- `PaperLib.RubikCube.instDecidablePredMemRubikCubeGroup`,
  `PaperLib.RubikCube.instDecidablePredMemPocketCubeGroup`,
  `PaperLib.RubikCube.instFintypeRubikCubeGroup`,
  `PaperLib.RubikCube.instFintypePocketCubeGroup`: computable membership and finiteness
  instances.
- `PaperLib.RubikCube.singleCornerTwist`, `PaperLib.RubikCube.singleEdgeFlip`,
  `PaperLib.RubikCube.singleCornerSwap`, `PaperLib.RubikCube.singleEdgeSwap`: independent
  unsolvable-configuration witnesses.

## Main results

- `PaperLib.RubikCube.ambientInvariantHom_surjective`,
  `PaperLib.RubikCube.ambientInvariantHom_faceGen`,
  `PaperLib.RubikCube.cornerTwistSumHom_faceCornerGen`,
  `PaperLib.RubikCube.rubikCubeGroup_le_ker`, `PaperLib.RubikCube.pocketCubeGroup_le_ker`:
  invariant surjectivity and kernel inclusions.
- `PaperLib.RubikCube.alternatingGroup_le_of_twoTransitive`,
  `PaperLib.RubikCube.pureEdgePerm_mem_rubikCubeGroup`,
  `PaperLib.RubikCube.pureCornerTwist_mem_rubikCubeGroup`,
  `PaperLib.RubikCube.pureCornerPerm_mem_rubikCubeGroup`,
  `PaperLib.RubikCube.purePerm_mem_rubikCubeGroup_of_sign_eq`,
  `PaperLib.RubikCube.pureEdgeFlip_mem_rubikCubeGroup`: explicit commutator generators and
  alternating / zero-sum subgroup generation.
- `PaperLib.RubikCube.rubikCubeGroup_eq_ker`, `PaperLib.RubikCube.mem_rubikCubeGroup_iff`,
  `PaperLib.RubikCube.pocketCubeGroup_eq_ker`, `PaperLib.RubikCube.mem_pocketCubeGroup_iff`,
  `PaperLib.RubikCube.natCard_rubikCubeGroup`, `PaperLib.RubikCube.card_rubikCubeGroup`,
  `PaperLib.RubikCube.natCard_pocketCubeGroup`, `PaperLib.RubikCube.card_pocketCubeGroup`,
  `PaperLib.RubikCube.natCard_stabilizer_pocketCubeGroup`,
  `PaperLib.RubikCube.rubikCornerPermHom_surjective`,
  `PaperLib.RubikCube.pocketCornerPermHom_surjective`: Fundamental Theorem of both cubes, exact
  orders, and surjectivity onto `Equiv.Perm (Fin 8)`.
- `PaperLib.RubikCube.singleCornerTwist_not_mem_rubikCubeGroup`,
  `PaperLib.RubikCube.singleCornerTwist_not_mem_pocketCubeGroup`,
  `PaperLib.RubikCube.singleEdgeFlip_not_mem_rubikCubeGroup`,
  `PaperLib.RubikCube.singleCornerSwap_not_mem_rubikCubeGroup`,
  `PaperLib.RubikCube.singleEdgeSwap_not_mem_rubikCubeGroup`: non-membership proofs for the
  unsolvable-configuration witnesses.

## References

* D. Joyner, *Adventures in Group Theory: Rubik's Cube, Merlin's Machine, and Other Mathematical
  Toys*, Johns Hopkins University Press, 2008, `doi:10.56021/9780801890123`.
* J. D. Dixon and B. Mortimer, *Permutation Groups*, Graduate Texts in Mathematics 163, Springer,
  1996, `doi:10.1007/978-1-4612-0731-3`.
* T. Rokicki, H. Kociemba, M. Davidson, and J. Dethridge, "The Diameter of the Rubik's Cube Group
  Is Twenty", *SIAM Review* 56 (2014), no. 4, 645–670, `doi:10.1137/140973499`.
* D. Kunkle and G. Cooperman, "Twenty-six moves suffice for Rubik's cube", *Proc. ISSAC 2007*,
  ACM, 2007, `doi:10.1145/1277548.1277581`.
-/

public section

namespace PaperLib.RubikCube

section Invariants

/-- Total additive corner twist in `ZMod 3` of an element `w : CornerWreath`. -/
@[expose] def cornerTwistSum (w : CornerWreath) : ZMod 3 :=
  ∑ c : Fin 8, Multiplicative.toAdd (w.left c)

/-- Definitional expansion of `cornerTwistSum`. -/
lemma cornerTwistSum_def (w : CornerWreath) :
    cornerTwistSum w = ∑ c : Fin 8, Multiplicative.toAdd (w.left c) := rfl

/-- The identity element of `CornerWreath` has zero total corner twist. -/
@[simp] theorem cornerTwistSum_one : cornerTwistSum (1 : CornerWreath) = 0 := by
  simp [cornerTwistSum_def]

/-- Total corner twist is additive under multiplication in `CornerWreath`. -/
@[simp] theorem cornerTwistSum_mul (w₁ w₂ : CornerWreath) :
    cornerTwistSum (w₁ * w₂) = cornerTwistSum w₁ + cornerTwistSum w₂ := by
  simp only [cornerTwistSum_def, TauCeti.PermutationWreathProduct.mul_left, toAdd_mul,
    Finset.sum_add_distrib, Equiv.Perm.smul_def]
  congr 1
  exact Equiv.sum_comp w₁.right⁻¹ (fun c ↦ Multiplicative.toAdd (w₂.left c))

/-- Inverting an element of `CornerWreath` negates its total corner twist. -/
@[simp] theorem cornerTwistSum_inv (w : CornerWreath) :
    cornerTwistSum w⁻¹ = -cornerTwistSum w :=
  eq_neg_of_add_eq_zero_left (by rw [← cornerTwistSum_mul, inv_mul_cancel, cornerTwistSum_one])

/-- Multiplicative homomorphism `CornerWreath →* Multiplicative (ZMod 3)` computing the total
corner twist. -/
@[expose] def cornerTwistSumHom : CornerWreath →* Multiplicative (ZMod 3) where
  toFun w := ∏ c : Fin 8, w.left c
  map_one' := by simp
  map_mul' w₁ w₂ := by
    simp only [TauCeti.PermutationWreathProduct.mul_left, Finset.prod_mul_distrib,
      Equiv.Perm.smul_def]
    congr 1
    exact Equiv.prod_comp w₁.right⁻¹ (fun c ↦ w₂.left c)

/-- Definitional expansion of `cornerTwistSumHom`. -/
lemma cornerTwistSumHom_def (w : CornerWreath) :
    cornerTwistSumHom w = ∏ c : Fin 8, w.left c := rfl

/-- Evaluation of `cornerTwistSumHom` via `cornerTwistSum`. -/
@[simp, grind =] theorem cornerTwistSumHom_apply (w : CornerWreath) :
    cornerTwistSumHom w = Multiplicative.ofAdd (cornerTwistSum w) := by
  rw [cornerTwistSumHom_def, cornerTwistSum_def, ofAdd_sum]
  rfl

/-- `cornerTwistSumHom w = 1` if and only if `cornerTwistSum w = 0`. -/
theorem cornerTwistSumHom_eq_one_iff (w : CornerWreath) :
    cornerTwistSumHom w = 1 ↔ cornerTwistSum w = 0 := by
  rw [cornerTwistSumHom_apply, ofAdd_eq_one]

/-- `cornerTwistSumHom` is surjective onto `Multiplicative (ZMod 3)`. -/
theorem cornerTwistSumHom_surjective : Function.Surjective cornerTwistSumHom := by
  intro a
  refine ⟨⟨Pi.mulSingle 0 a, 1⟩, ?_⟩
  rw [cornerTwistSumHom_def]
  exact Finset.prod_eq_single (0 : Fin 8)
    (fun c _ hc ↦ by simp [hc]) (fun h ↦ absurd (Finset.mem_univ 0) h)

/-- Total additive edge flip in `ZMod 2` of an element `w : EdgeWreath`. -/
@[expose] def edgeFlipSum (w : EdgeWreath) : ZMod 2 :=
  ∑ e : Fin 12, Multiplicative.toAdd (w.left e)

/-- Definitional expansion of `edgeFlipSum`. -/
lemma edgeFlipSum_def (w : EdgeWreath) :
    edgeFlipSum w = ∑ e : Fin 12, Multiplicative.toAdd (w.left e) := rfl

/-- The identity element of `EdgeWreath` has zero total edge flip. -/
@[simp] theorem edgeFlipSum_one : edgeFlipSum (1 : EdgeWreath) = 0 := by
  simp [edgeFlipSum_def]

/-- Total edge flip is additive under multiplication in `EdgeWreath`. -/
@[simp] theorem edgeFlipSum_mul (w₁ w₂ : EdgeWreath) :
    edgeFlipSum (w₁ * w₂) = edgeFlipSum w₁ + edgeFlipSum w₂ := by
  simp only [edgeFlipSum_def, TauCeti.PermutationWreathProduct.mul_left, toAdd_mul,
    Finset.sum_add_distrib, Equiv.Perm.smul_def]
  congr 1
  exact Equiv.sum_comp w₁.right⁻¹ (fun e ↦ Multiplicative.toAdd (w₂.left e))

/-- Inverting an element of `EdgeWreath` negates its total edge flip. -/
@[simp] theorem edgeFlipSum_inv (w : EdgeWreath) :
    edgeFlipSum w⁻¹ = -edgeFlipSum w :=
  eq_neg_of_add_eq_zero_left (by rw [← edgeFlipSum_mul, inv_mul_cancel, edgeFlipSum_one])

/-- Multiplicative homomorphism `EdgeWreath →* Multiplicative (ZMod 2)` computing the total edge
flip. -/
@[expose] def edgeFlipSumHom : EdgeWreath →* Multiplicative (ZMod 2) where
  toFun w := ∏ e : Fin 12, w.left e
  map_one' := by simp
  map_mul' w₁ w₂ := by
    simp only [TauCeti.PermutationWreathProduct.mul_left, Finset.prod_mul_distrib,
      Equiv.Perm.smul_def]
    congr 1
    exact Equiv.prod_comp w₁.right⁻¹ (fun e ↦ w₂.left e)

/-- Definitional expansion of `edgeFlipSumHom`. -/
lemma edgeFlipSumHom_def (w : EdgeWreath) :
    edgeFlipSumHom w = ∏ e : Fin 12, w.left e := rfl

/-- Evaluation of `edgeFlipSumHom` via `edgeFlipSum`. -/
@[simp, grind =] theorem edgeFlipSumHom_apply (w : EdgeWreath) :
    edgeFlipSumHom w = Multiplicative.ofAdd (edgeFlipSum w) := by
  rw [edgeFlipSumHom_def, edgeFlipSum_def, ofAdd_sum]
  rfl

/-- `edgeFlipSumHom w = 1` if and only if `edgeFlipSum w = 0`. -/
theorem edgeFlipSumHom_eq_one_iff (w : EdgeWreath) :
    edgeFlipSumHom w = 1 ↔ edgeFlipSum w = 0 := by
  rw [edgeFlipSumHom_apply, ofAdd_eq_one]

/-- `edgeFlipSumHom` is surjective onto `Multiplicative (ZMod 2)`. -/
theorem edgeFlipSumHom_surjective : Function.Surjective edgeFlipSumHom := by
  intro b
  refine ⟨⟨Pi.mulSingle 0 b, 1⟩, ?_⟩
  rw [edgeFlipSumHom_def]
  exact Finset.prod_eq_single (0 : Fin 12)
    (fun e _ he ↦ by simp [he]) (fun h ↦ absurd (Finset.mem_univ 0) h)

/-- Joint permutation sign homomorphism `AmbientCube →* ℤˣ` multiplying the corner and edge
permutation signs. -/
@[expose] def jointSignHom : AmbientCube →* ℤˣ where
  toFun g := Equiv.Perm.sign g.1.right * Equiv.Perm.sign g.2.right
  map_one' := by simp
  map_mul' g₁ g₂ := by
    simp only [Prod.fst_mul, Prod.snd_mul, SemidirectProduct.mul_right, map_mul]
    rw [mul_assoc, mul_left_comm (Equiv.Perm.sign g₂.1.right), ← mul_assoc]

/-- Definitional expansion of `jointSignHom`. -/
lemma jointSignHom_def (g : AmbientCube) :
    jointSignHom g = Equiv.Perm.sign g.1.right * Equiv.Perm.sign g.2.right := rfl

/-- Evaluation of `jointSignHom` on `g : AmbientCube`. -/
@[simp, grind =] theorem jointSignHom_apply (g : AmbientCube) :
    jointSignHom g = Equiv.Perm.sign g.1.right * Equiv.Perm.sign g.2.right := rfl

/-- `jointSignHom g = 1` if and only if the corner and edge permutations of `g` share the same
sign. -/
theorem jointSignHom_eq_one_iff (g : AmbientCube) :
    jointSignHom g = 1 ↔ Equiv.Perm.sign g.1.right = Equiv.Perm.sign g.2.right := by
  rw [jointSignHom_apply]
  rcases Int.units_eq_one_or (Equiv.Perm.sign g.1.right) with h1 | h1 <;>
    rcases Int.units_eq_one_or (Equiv.Perm.sign g.2.right) with h2 | h2 <;> simp [h1, h2]

/-- Combined global invariant homomorphism `AmbientCube →* Multiplicative (ZMod 3) ×
Multiplicative (ZMod 2) × ℤˣ`. -/
@[expose] def ambientInvariantHom :
    AmbientCube →* Multiplicative (ZMod 3) × Multiplicative (ZMod 2) × ℤˣ where
  toFun g := (cornerTwistSumHom g.1, edgeFlipSumHom g.2, jointSignHom g)
  map_one' := by simp
  map_mul' g₁ g₂ := by simp only [Prod.fst_mul, Prod.snd_mul, map_mul, Prod.mk_mul_mk]

/-- Definitional expansion of `ambientInvariantHom`. -/
lemma ambientInvariantHom_def (g : AmbientCube) :
    ambientInvariantHom g = (cornerTwistSumHom g.1, edgeFlipSumHom g.2, jointSignHom g) := rfl

/-- Evaluation of `ambientInvariantHom` on `g : AmbientCube`. -/
@[simp, grind =] theorem ambientInvariantHom_apply (g : AmbientCube) :
    ambientInvariantHom g = (cornerTwistSumHom g.1, edgeFlipSumHom g.2, jointSignHom g) := rfl

/-- Membership characterization of `ambientInvariantHom.ker`. -/
theorem mem_ambientInvariantHom_ker_iff (g : AmbientCube) :
    g ∈ ambientInvariantHom.ker ↔
      cornerTwistSum g.1 = 0 ∧ edgeFlipSum g.2 = 0 ∧
        Equiv.Perm.sign g.1.right = Equiv.Perm.sign g.2.right := by
  rw [MonoidHom.mem_ker, ambientInvariantHom_apply, Prod.ext_iff, Prod.ext_iff, Prod.fst_one,
    Prod.snd_one, Prod.fst_one, Prod.snd_one, cornerTwistSumHom_eq_one_iff,
    edgeFlipSumHom_eq_one_iff, jointSignHom_eq_one_iff]

/-- `ambientInvariantHom` is surjective onto `Multiplicative (ZMod 3) × Multiplicative (ZMod 2) ×
ℤˣ`. -/
theorem ambientInvariantHom_surjective : Function.Surjective ambientInvariantHom := by
  rintro ⟨a, b, ε⟩
  let σ : Equiv.Perm (Fin 8) := if ε = 1 then 1 else Equiv.swap 0 1
  refine ⟨(⟨Pi.mulSingle 0 a, σ⟩, ⟨Pi.mulSingle 0 b, 1⟩), ?_⟩
  rw [ambientInvariantHom_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rw [cornerTwistSumHom_def]
    exact Finset.prod_eq_single (0 : Fin 8)
      (fun c _ hc ↦ by simp [hc]) (fun h ↦ absurd (Finset.mem_univ 0) h)
  · rw [edgeFlipSumHom_def]
    exact Finset.prod_eq_single (0 : Fin 12)
      (fun e _ he ↦ by simp [he]) (fun h ↦ absurd (Finset.mem_univ 0) h)
  · rw [jointSignHom_apply, map_one, mul_one]
    rcases Int.units_eq_one_or ε with rfl | rfl
    · simp [σ]
    · simp [σ, Equiv.Perm.sign_swap (by decide : (0 : Fin 8) ≠ 1)]

/-- The kernel `ambientInvariantHom.ker` has index `12` in `AmbientCube`. -/
theorem index_ambientInvariantHom_ker : ambientInvariantHom.ker.index = 12 := by
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr ambientInvariantHom_surjective,
    Subgroup.card_top, Nat.card_eq_fintype_card]
  decide

/-- The kernel `cornerTwistSumHom.ker` has index `3` in `CornerWreath`. -/
theorem index_cornerTwistSumHom_ker : cornerTwistSumHom.ker.index = 3 := by
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr cornerTwistSumHom_surjective,
    Subgroup.card_top, Nat.card_eq_fintype_card]
  decide

/-- The kernel `ambientInvariantHom.ker` has cardinality `43252003274489856000`. -/
theorem card_ambientInvariantHom_ker :
    Nat.card ambientInvariantHom.ker = 43252003274489856000 := by
  have hmul := Subgroup.card_mul_index ambientInvariantHom.ker
  have hc : Nat.card CornerWreath = 3 ^ 8 * Nat.factorial 8 := by
    rw [Nat.card_eq_fintype_card, card_cornerWreath]
  have he : Nat.card EdgeWreath = 2 ^ 12 * Nat.factorial 12 := by
    rw [Nat.card_eq_fintype_card, card_edgeWreath]
  rw [index_ambientInvariantHom_ker, Nat.card_prod, hc, he] at hmul
  have hdiv : Nat.card ambientInvariantHom.ker * 12 = 43252003274489856000 * 12 := by
    rw [hmul]; norm_num [Nat.factorial]
  exact Nat.eq_of_mul_eq_mul_right (by decide) hdiv

/-- The kernel `cornerTwistSumHom.ker` has cardinality `88179840`. -/
theorem card_cornerTwistSumHom_ker : Nat.card cornerTwistSumHom.ker = 88179840 := by
  have hmul := Subgroup.card_mul_index cornerTwistSumHom.ker
  have hc : Nat.card CornerWreath = 3 ^ 8 * Nat.factorial 8 := by
    rw [Nat.card_eq_fintype_card, card_cornerWreath]
  rw [index_cornerTwistSumHom_ker, hc] at hmul
  have hdiv : Nat.card cornerTwistSumHom.ker * 3 = 88179840 * 3 := by
    rw [hmul]; norm_num [Nat.factorial]
  exact Nat.eq_of_mul_eq_mul_right (by decide) hdiv

/-- Every corner face generator has zero total corner twist. -/
theorem cornerTwistSum_faceCornerGen (f : CubeFace) : cornerTwistSum (faceCornerGen f) = 0 := by
  rw [cornerTwistSum_def]; simp only [faceCornerGen_left]; cases f <;> decide

/-- Every corner face generator lies in `cornerTwistSumHom.ker`. -/
theorem cornerTwistSumHom_faceCornerGen (f : CubeFace) :
    cornerTwistSumHom (faceCornerGen f) = 1 :=
  (cornerTwistSumHom_eq_one_iff _).mpr (cornerTwistSum_faceCornerGen f)

/-- Every edge face generator has zero total edge flip. -/
theorem edgeFlipSum_faceEdgeGen (f : CubeFace) : edgeFlipSum (faceEdgeGen f) = 0 := by
  rw [edgeFlipSum_def]; simp only [faceEdgeGen_left]; cases f <;> decide

/-- Every edge face generator lies in `edgeFlipSumHom.ker`. -/
theorem edgeFlipSumHom_faceEdgeGen (f : CubeFace) : edgeFlipSumHom (faceEdgeGen f) = 1 :=
  (edgeFlipSumHom_eq_one_iff _).mpr (edgeFlipSum_faceEdgeGen f)

/-- Every ambient face generator has joint permutation sign `1`. -/
theorem jointSignHom_faceGen (f : CubeFace) : jointSignHom (faceGen f) = 1 := by
  simp [jointSignHom_apply, sign_faceCornerPerm, sign_faceEdgePerm]

/-- Every ambient face generator lies in `ambientInvariantHom.ker`. -/
theorem ambientInvariantHom_faceGen (f : CubeFace) : ambientInvariantHom (faceGen f) = 1 := by
  rw [ambientInvariantHom_apply, faceGen_fst, faceGen_snd, cornerTwistSumHom_faceCornerGen,
    edgeFlipSumHom_faceEdgeGen, jointSignHom_faceGen]
  rfl

/-- Every reachable configuration of the $3 \times 3 \times 3$ Rubik's cube satisfies all three
global invariants. -/
theorem rubikCubeGroup_le_ker : rubikCubeGroup ≤ ambientInvariantHom.ker := by
  rw [rubikCubeGroup_def, Subgroup.closure_le]
  rintro _ ⟨f, rfl⟩
  exact ambientInvariantHom_faceGen f

/-- Every reachable configuration of the $2 \times 2 \times 2$ Pocket cube has zero total corner
twist. -/
theorem pocketCubeGroup_le_ker : pocketCubeGroup ≤ cornerTwistSumHom.ker := by
  rw [pocketCubeGroup_def, Subgroup.closure_le]
  rintro _ ⟨f, rfl⟩
  exact cornerTwistSumHom_faceCornerGen f

end Invariants

section TwoTransitivityAndCommutators

/-- **Two-transitive alternating normal closure**: if `G ≤ Equiv.Perm α` acts `2`-transitively on a
finite type `α`, `N ≤ G` is normal in `G`, and `N` contains a `3`-cycle `Equiv.swap a b *
Equiv.swap b c`, then `alternatingGroup α ≤ N`. -/
theorem alternatingGroup_le_of_twoTransitive {α : Type*} [Fintype α] [DecidableEq α]
    {G N : Subgroup (Equiv.Perm α)} (hNG : N ≤ G)
    (h2 : ∀ u₁ u₂ v₁ v₂ : α, u₁ ≠ u₂ → v₁ ≠ v₂ → ∃ g ∈ G, g u₁ = v₁ ∧ g u₂ = v₂)
    (hN_norm : ∀ g ∈ G, ∀ n ∈ N, g * n * g⁻¹ ∈ N)
    {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hmem : Equiv.swap a b * Equiv.swap b c ∈ N) :
    alternatingGroup α ≤ N := by
  rw [← Equiv.Perm.closure_pivotThreeCycles_eq_alternatingGroup hab, Subgroup.closure_le]
  rintro _ ⟨d, hda, hdb, rfl⟩
  by_cases hdc : d = c
  · exact hdc ▸ hmem
  · obtain ⟨g, hgG, hga, hgb⟩ := h2 a b a d hab hda.symm
    let e := g c
    have hea : e ≠ a := by rw [← hga]; exact g.injective.ne hac.symm
    have hed : e ≠ d := by rw [← hgb]; exact g.injective.ne hbc.symm
    have hconj : Equiv.swap a d * Equiv.swap d e ∈ N := by
      rw [← hga, ← hgb, ← Equiv.Perm.conj_threeCycle g a b c]
      exact hN_norm g hgG _ hmem
    by_cases heb : e = b
    · subst heb
      rw [← Equiv.Perm.threeCycle_inv_eq hda.symm hdb hab]
      exact N.inv_mem hconj
    · let γ : Equiv.Perm α := Equiv.swap a b * Equiv.swap b c
      have hconj' : γ * (Equiv.swap a d * Equiv.swap d e) * γ⁻¹ ∈ N :=
        hN_norm _ (hNG hmem) _ hconj
      rw [Equiv.Perm.conj_threeCycle] at hconj'
      have hga' : γ a = b := by
        simp [γ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hab hac]
      have hgd' : γ d = d := by
        simp [γ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hda hdb,
          Equiv.swap_apply_of_ne_of_ne hdb hdc]
      by_cases hec : e = c
      · have hgc' : γ e = a := by
          rw [hec]
          simp [γ, Equiv.Perm.mul_apply]
        rwa [hga', hgd', hgc', ← Equiv.Perm.threeCycle_rot_left hab hdb.symm hda.symm] at hconj'
      · have hge' : γ e = e := by
          simp [γ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hea heb,
            Equiv.swap_apply_of_ne_of_ne heb hec]
        rw [hga', hgd', hge'] at hconj'
        have hprod := N.mul_mem hconj' (N.inv_mem hconj)
        rw [Equiv.Perm.threeCycle_inv_eq hda.symm hed.symm hea.symm,
          Equiv.Perm.threeCycle_rot_left hea.symm hed hda.symm,
          mul_assoc, ← mul_assoc (Equiv.swap d e), Equiv.swap_comm d e, Equiv.swap_mul_self,
          one_mul, ← Equiv.Perm.threeCycle_rot_left hab hdb.symm hda.symm] at hprod
        exact hprod

private def cyc4 {n : ℕ} (a b c d x : Fin n) : Fin n :=
  if x = a then b else if x = b then c else if x = c then d else if x = d then a else x

private def cornerStepPerm : CubeFace × Bool → Fin 8 → Fin 8
  | (.B, true) => cyc4 2 6 7 3  | (.B, false) => cyc4 3 7 6 2
  | (.D, true) => cyc4 0 3 7 5  | (.D, false) => cyc4 5 7 3 0
  | (.F, true) => cyc4 0 5 4 1  | (.F, false) => cyc4 1 4 5 0
  | (.L, true) => cyc4 4 5 7 6  | (.L, false) => cyc4 6 7 5 4
  | (.R, true) => cyc4 0 1 2 3  | (.R, false) => cyc4 3 2 1 0
  | (.U, true) => cyc4 1 4 6 2  | (.U, false) => cyc4 2 6 4 1

private def cornerStepTwist : CubeFace → Fin 8 → Multiplicative (ZMod 3)
  | .B, c =>
    if c = 2 ∨ c = 7 then Multiplicative.ofAdd 1
    else if c = 3 ∨ c = 6 then Multiplicative.ofAdd 2 else 1
  | .D, _ => 1
  | .F, c =>
    if c = 0 ∨ c = 4 then Multiplicative.ofAdd 1
    else if c = 1 ∨ c = 5 then Multiplicative.ofAdd 2 else 1
  | .L, c =>
    if c = 4 ∨ c = 7 then Multiplicative.ofAdd 2
    else if c = 5 ∨ c = 6 then Multiplicative.ofAdd 1 else 1
  | .R, c =>
    if c = 0 ∨ c = 2 then Multiplicative.ofAdd 2
    else if c = 1 ∨ c = 3 then Multiplicative.ofAdd 1 else 1
  | .U, _ => 1

private def edgeStepPerm : CubeFace × Bool → Fin 12 → Fin 12
  | (.B, true) => cyc4 0 1 3 2   | (.B, false) => cyc4 2 3 1 0
  | (.D, true) => cyc4 1 4 9 6   | (.D, false) => cyc4 6 9 4 1
  | (.F, true) => cyc4 8 10 11 9 | (.F, false) => cyc4 9 11 10 8
  | (.L, true) => cyc4 0 5 8 4   | (.L, false) => cyc4 4 8 5 0
  | (.R, true) => cyc4 3 6 11 7  | (.R, false) => cyc4 7 11 6 3
  | (.U, true) => cyc4 2 7 10 5  | (.U, false) => cyc4 5 10 7 2

private def edgeStepFlip : CubeFace → Fin 12 → Multiplicative (ZMod 2)
  | .B, e => if e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 then Multiplicative.ofAdd 1 else 1
  | .F, e => if e = 8 ∨ e = 9 ∨ e = 10 ∨ e = 11 then Multiplicative.ofAdd 1 else 1
  | _, _ => 1

private lemma faceCornerPerm_eq_step (f : CubeFace) (c : Fin 8) :
    faceCornerPerm f c = cornerStepPerm (f, true) c := by
  cases f <;> fin_cases c <;> decide

private lemma faceCornerPerm_symm_eq_step (f : CubeFace) (c : Fin 8) :
    (faceCornerPerm f).symm c = cornerStepPerm (f, false) c := by
  rw [Equiv.symm_apply_eq]; cases f <;> fin_cases c <;> decide

private lemma faceCornerTwist_eq_step (f : CubeFace) (c : Fin 8) :
    faceCornerTwist f c = cornerStepTwist f c := by
  cases f <;> fin_cases c <;> decide

private lemma faceEdgePerm_eq_step (f : CubeFace) (e : Fin 12) :
    faceEdgePerm f e = edgeStepPerm (f, true) e := by
  cases f <;> fin_cases e <;> decide

private lemma faceEdgePerm_symm_eq_step (f : CubeFace) (e : Fin 12) :
    (faceEdgePerm f).symm e = edgeStepPerm (f, false) e := by
  rw [Equiv.symm_apply_eq]; cases f <;> fin_cases e <;> decide

private lemma faceEdgeFlip_eq_step (f : CubeFace) (e : Fin 12) :
    faceEdgeFlip f e = edgeStepFlip f e := by
  cases f <;> fin_cases e <;> decide

private def faceStep : CubeFace × Bool → AmbientCube
  | (f, true) => faceGen f | (f, false) => (faceGen f)⁻¹

private def evalWord : List (CubeFace × Bool) → AmbientCube
  | [] => 1 | s :: xs => faceStep s * evalWord xs

private lemma evalWord_mem_rubikCubeGroup (xs : List (CubeFace × Bool)) :
    evalWord xs ∈ rubikCubeGroup := by
  induction xs with
  | nil => exact rubikCubeGroup.one_mem
  | cons s xs ih =>
    rcases s with ⟨f, b⟩; cases b
    · exact rubikCubeGroup.mul_mem (rubikCubeGroup.inv_mem (faceGen_mem_rubikCubeGroup f)) ih
    · exact rubikCubeGroup.mul_mem (faceGen_mem_rubikCubeGroup f) ih

private def evalCornerRight : List (CubeFace × Bool) → Fin 8 → Fin 8
  | [], c => c | s :: xs, c => cornerStepPerm s (evalCornerRight xs c)

private def evalCornerLeft : List (CubeFace × Bool) → Fin 8 → Multiplicative (ZMod 3)
  | [], _ => 1
  | (f, true) :: xs, c => cornerStepTwist f c * evalCornerLeft xs (cornerStepPerm (f, false) c)
  | (f, false) :: xs, c =>
    (cornerStepTwist f (cornerStepPerm (f, true) c))⁻¹ *
      evalCornerLeft xs (cornerStepPerm (f, true) c)

private def evalEdgeRight : List (CubeFace × Bool) → Fin 12 → Fin 12
  | [], e => e | s :: xs, e => edgeStepPerm s (evalEdgeRight xs e)

private def evalEdgeLeft : List (CubeFace × Bool) → Fin 12 → Multiplicative (ZMod 2)
  | [], _ => 1
  | (f, true) :: xs, e => edgeStepFlip f e * evalEdgeLeft xs (edgeStepPerm (f, false) e)
  | (f, false) :: xs, e =>
    (edgeStepFlip f (edgeStepPerm (f, true) e))⁻¹ * evalEdgeLeft xs (edgeStepPerm (f, true) e)

private lemma evalWord_fst_right (xs : List (CubeFace × Bool)) (c : Fin 8) :
    (evalWord xs).1.right c = evalCornerRight xs c := by
  induction xs with
  | nil => rfl
  | cons s xs ih =>
    rcases s with ⟨f, b⟩
    cases b <;> simp only [evalWord, faceStep, Prod.fst_mul, Prod.fst_inv, faceGen_fst,
      SemidirectProduct.mul_right, SemidirectProduct.inv_right, faceCornerGen_right,
      Equiv.Perm.coe_mul, Equiv.Perm.coe_inv, Function.comp_apply, ih, evalCornerRight]
    · exact faceCornerPerm_symm_eq_step f _
    · exact faceCornerPerm_eq_step f _

private lemma evalWord_fst_left (xs : List (CubeFace × Bool)) (c : Fin 8) :
    (evalWord xs).1.left c = evalCornerLeft xs c := by
  induction xs generalizing c with
  | nil => rfl
  | cons s xs ih =>
    rcases s with ⟨f, b⟩
    cases b <;> simp only [evalWord, faceStep, Prod.fst_mul, Prod.fst_inv, faceGen_fst,
      TauCeti.PermutationWreathProduct.mul_left, TauCeti.PermutationWreathProduct.inv_left,
      SemidirectProduct.inv_right, faceCornerGen_left, faceCornerGen_right,
      Equiv.Perm.smul_def, Equiv.Perm.coe_inv, inv_inv, ih, evalCornerLeft]
    · rw [faceCornerPerm_eq_step, faceCornerTwist_eq_step]
    · rw [faceCornerPerm_symm_eq_step, faceCornerTwist_eq_step]

private lemma evalWord_snd_right (xs : List (CubeFace × Bool)) (e : Fin 12) :
    (evalWord xs).2.right e = evalEdgeRight xs e := by
  induction xs with
  | nil => rfl
  | cons s xs ih =>
    rcases s with ⟨f, b⟩
    cases b <;> simp only [evalWord, faceStep, Prod.snd_mul, Prod.snd_inv, faceGen_snd,
      SemidirectProduct.mul_right, SemidirectProduct.inv_right, faceEdgeGen_right,
      Equiv.Perm.coe_mul, Equiv.Perm.coe_inv, Function.comp_apply, ih, evalEdgeRight]
    · exact faceEdgePerm_symm_eq_step f _
    · exact faceEdgePerm_eq_step f _

private lemma evalWord_snd_left (xs : List (CubeFace × Bool)) (e : Fin 12) :
    (evalWord xs).2.left e = evalEdgeLeft xs e := by
  induction xs generalizing e with
  | nil => rfl
  | cons s xs ih =>
    rcases s with ⟨f, b⟩
    cases b <;> simp only [evalWord, faceStep, Prod.snd_mul, Prod.snd_inv, faceGen_snd,
      TauCeti.PermutationWreathProduct.mul_left, TauCeti.PermutationWreathProduct.inv_left,
      SemidirectProduct.inv_right, faceEdgeGen_left, faceEdgeGen_right,
      Equiv.Perm.smul_def, Equiv.Perm.coe_inv, inv_inv, ih, evalEdgeLeft]
    · rw [faceEdgePerm_eq_step, faceEdgeFlip_eq_step]
    · rw [faceEdgePerm_symm_eq_step, faceEdgeFlip_eq_step]

private lemma faceMove_two (f : CubeFace) : faceMove f 2 = faceGen f * faceGen f := by
  rw [faceMove_def, show (2 : ZMod 4).val = 2 from rfl, pow_two]

private lemma exists_mem_alternatingGroup_map_two {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : 4 ≤ Fintype.card α) {a b c d : α} (hab : a ≠ b) (hcd : c ≠ d) :
    ∃ σ ∈ alternatingGroup α, σ a = c ∧ σ b = d := by
  let τ : Equiv.Perm α := Equiv.swap (Equiv.swap a c b) d * Equiv.swap a c
  have hbc' : Equiv.swap a c b ≠ c := by
    have hne : Equiv.swap a c b ≠ Equiv.swap a c a := (Equiv.swap a c).injective.ne hab.symm
    simpa using hne
  have hτa : τ a = c := by
    simp only [τ, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    exact Equiv.swap_apply_of_ne_of_ne hbc'.symm hcd
  have hτb : τ b = d := by simp [τ]
  have hcompl : 2 ≤ (Finset.univ \ ({c, d} : Finset α)).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    have hcd_le : ({c, d} : Finset α).card ≤ 2 := Finset.card_le_two
    omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by decide) hcompl)
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
    not_or, true_and] at hx hy
  by_cases hsign : Equiv.Perm.sign τ = 1
  · exact ⟨τ, Equiv.Perm.mem_alternatingGroup.mpr hsign, hτa, hτb⟩
  · refine ⟨Equiv.swap x y * τ, ?_, ?_, ?_⟩
    · rw [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap hxy]
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hs | hs
      · exact absurd hs hsign
      · simp [hs]
    · simp [hτa, Equiv.swap_apply_of_ne_of_ne (Ne.symm hx.1) (Ne.symm hy.1)]
    · simp [hτb, Equiv.swap_apply_of_ne_of_ne (Ne.symm hx.2) (Ne.symm hy.2)]

private def elemBase {ι D : Type*} [DecidableEq ι] [Zero ι] [Group D] (i : ι) (a : D) : ι → D :=
  fun x ↦ if x = i then a else if x = 0 then a⁻¹ else 1

private lemma prod_elemBase_eq_of_prod_eq_one {ι D : Type*} [Fintype ι] [DecidableEq ι]
    [CommGroup D] [Zero ι] {f : ι → D} (hf : ∏ x : ι, f x = 1) :
    ∏ i ∈ Finset.univ.erase (0 : ι), elemBase i (f i) = f := by
  ext x
  rw [Finset.prod_apply]
  by_cases hx : x = 0
  · subst hx
    have hterms : ∀ i ∈ Finset.univ.erase (0 : ι), elemBase i (f i) 0 = (f i)⁻¹ := by
      intro i hi
      have hi0 : (0 : ι) ≠ i := (Finset.ne_of_mem_erase hi).symm
      simp [elemBase, hi0]
    rw [Finset.prod_congr rfl hterms, Finset.prod_inv_distrib]
    apply inv_eq_of_mul_eq_one_right
    rw [mul_comm, Finset.mul_prod_erase Finset.univ f (Finset.mem_univ 0), hf]
  · rw [Finset.prod_eq_single x
        (fun i _ hix ↦ by simp [elemBase, hix.symm, hx])
        (fun hnot ↦ absurd (Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩) hnot)]
    simp [elemBase]

private lemma subgroup_mem_of_elemBase {ι D : Type*} [Fintype ι] [DecidableEq ι] [Zero ι]
    [CommGroup D] (H : Subgroup (ι → D)) (d₀ : D)
    (hd₀ : ∀ x : D, x = 1 ∨ x = d₀ ∨ x = d₀⁻¹)
    (helem : ∀ i : ι, i ≠ 0 → elemBase i d₀ ∈ H) {f : ι → D} (hf : ∏ x : ι, f x = 1) :
    f ∈ H := by
  have hall : ∀ i ∈ Finset.univ.erase (0 : ι), elemBase i (f i) ∈ H := by
    intro i hi
    have hi0 : i ≠ 0 := Finset.ne_of_mem_erase hi
    rcases hd₀ (f i) with h | h | h
    · rw [h]
      have h1 : elemBase i (1 : D) = 1 := by
        funext x; simp only [elemBase, Pi.one_apply, inv_one]; split_ifs <;> rfl
      exact h1 ▸ H.one_mem
    · exact h ▸ helem i hi0
    · rw [h]
      have hinv : elemBase i d₀⁻¹ = (elemBase i d₀)⁻¹ := by
        funext x; simp only [elemBase, Pi.inv_apply]; split_ifs <;> simp
      exact hinv ▸ H.inv_mem (helem i hi0)
  have hmem := H.prod_mem hall
  rwa [prod_elemBase_eq_of_prod_eq_one hf] at hmem

private lemma conj_twoSpot_base {ι D : Type*} [DecidableEq ι] [Zero ι]
    [CommGroup D] (w₀ g : TauCeti.WreathProduct D ι) {a b i : ι} {d₀ : D}
    (hi0 : i ≠ 0) (hr : w₀.right = 1)
    (hl : ∀ x, w₀.left x = if x = a then d₀ else if x = b then d₀⁻¹ else 1)
    (hga : g.right a = i) (hgb : g.right b = 0) :
    g * w₀ * g⁻¹ = SemidirectProduct.inl (elemBase i d₀) := by
  apply SemidirectProduct.ext
  · funext x
    simp only [TauCeti.PermutationWreathProduct.mul_left,
      TauCeti.PermutationWreathProduct.inv_left, SemidirectProduct.mul_right, hr, mul_one,
      Equiv.Perm.smul_def, SemidirectProduct.left_inl, elemBase]
    have happly : g.right (g.right⁻¹ x) = x := g.right.apply_symm_apply x
    rw [happly, mul_inv_cancel_comm, hl]
    by_cases hxi : x = i
    · subst hxi
      have hinv : g.right⁻¹ (g.right a) = a := g.right.symm_apply_apply a
      rw [← hga, hinv]; simp
    · by_cases hx0 : x = 0
      · subst hx0
        have hinv : g.right⁻¹ (g.right b) = b := g.right.symm_apply_apply b
        have hba : b ≠ a := fun h ↦ hi0 (by rw [← hga, ← h, hgb])
        have h0i : g.right b ≠ i := by rw [hgb]; exact hxi
        rw [← hgb, hinv]; simp [h0i, hba]
      · have hnea : (Equiv.symm g.right) x ≠ a :=
          fun h ↦ hxi (by rw [← hga, ← h]; exact happly.symm)
        have hneb : (Equiv.symm g.right) x ≠ b :=
          fun h ↦ hx0 (by rw [← hgb, ← h]; exact happly.symm)
        simp [hxi, hx0, hnea, hneb]
  · simp [hr]

/-- The zero-edge-flip subgroup `⟨U, D, L, R, F², B²⟩ ≤ rubikCubeGroup`. -/
@[expose] def zeroEdgeFlipSubgroup : Subgroup AmbientCube :=
  Subgroup.closure
    {faceGen .U, faceGen .D, faceGen .L, faceGen .R, faceMove .F 2, faceMove .B 2}

/-- Definitional expansion of `zeroEdgeFlipSubgroup`. -/
lemma zeroEdgeFlipSubgroup_def :
    zeroEdgeFlipSubgroup = Subgroup.closure
      {faceGen .U, faceGen .D, faceGen .L, faceGen .R, faceMove .F 2, faceMove .B 2} := rfl

/-- Every element of `zeroEdgeFlipSubgroup` belongs to `rubikCubeGroup`. -/
theorem zeroEdgeFlipSubgroup_le_rubikCubeGroup : zeroEdgeFlipSubgroup ≤ rubikCubeGroup := by
  rw [zeroEdgeFlipSubgroup_def, Subgroup.closure_le]
  rintro g (rfl | rfl | rfl | rfl | rfl | rfl)
  · exact faceGen_mem_rubikCubeGroup .U
  · exact faceGen_mem_rubikCubeGroup .D
  · exact faceGen_mem_rubikCubeGroup .L
  · exact faceGen_mem_rubikCubeGroup .R
  · exact faceMove_mem_rubikCubeGroup .F 2
  · exact faceMove_mem_rubikCubeGroup .B 2

/-- Every element of `zeroEdgeFlipSubgroup` preserves all edge orientations (`g.2.left = 1`). -/
theorem snd_left_eq_one_of_mem_zeroEdgeFlipSubgroup {g : AmbientCube}
    (hg : g ∈ zeroEdgeFlipSubgroup) : g.2.left = 1 := by
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · funext e; simp [faceEdgeFlip_eq_step, edgeStepFlip]
    · funext e; simp [faceEdgeFlip_eq_step, edgeStepFlip]
    · funext e; simp [faceEdgeFlip_eq_step, edgeStepFlip]
    · funext e; simp [faceEdgeFlip_eq_step, edgeStepFlip]
    · funext e
      rw [faceMove_two, show faceGen .F * faceGen .F = evalWord [(.F, true), (.F, true)] by
        simp [evalWord, faceStep], evalWord_snd_left]
      revert e; decide
    · funext e
      rw [faceMove_two, show faceGen .B * faceGen .B = evalWord [(.B, true), (.B, true)] by
        simp [evalWord, faceStep], evalWord_snd_left]
      revert e; decide
  | one => rfl
  | mul x y _ _ ihx ihy => funext e; simp [TauCeti.PermutationWreathProduct.mul_left, ihx, ihy]
  | inv x _ ihx => funext e; simp [TauCeti.PermutationWreathProduct.inv_left, ihx]

private def pureEdgeCycleList : List (CubeFace × Bool) :=
  [(.R, true), (.R, true), (.U, true), (.R, true), (.U, true), (.R, false), (.U, false),
   (.R, false), (.U, false), (.R, false), (.U, true), (.R, false)]

/-- Explicit pure edge `3`-cycle word in `zeroEdgeFlipSubgroup` (`U-perm` on `R, U`), fixing all
corners and edge orientations while cycling `(2, 7, 5)` on `Fin 12`. -/
@[expose] def pureEdgeCycleWord : AmbientCube :=
  faceMove .R 2 * faceGen .U * faceGen .R * faceGen .U * (faceGen .R)⁻¹ *
    (faceGen .U)⁻¹ * (faceGen .R)⁻¹ * (faceGen .U)⁻¹ * (faceGen .R)⁻¹ *
    faceGen .U * (faceGen .R)⁻¹

private lemma pureEdgeCycleWord_eq : pureEdgeCycleWord = evalWord pureEdgeCycleList := by
  simp only [pureEdgeCycleWord, pureEdgeCycleList, evalWord, faceStep, faceMove_two, mul_one,
    mul_assoc]

/-- `pureEdgeCycleWord` lies in `zeroEdgeFlipSubgroup`. -/
theorem pureEdgeCycleWord_mem_zeroEdgeFlipSubgroup :
    pureEdgeCycleWord ∈ zeroEdgeFlipSubgroup := by
  have hU : faceGen .U ∈ zeroEdgeFlipSubgroup := Subgroup.subset_closure (by simp)
  have hR : faceGen .R ∈ zeroEdgeFlipSubgroup := Subgroup.subset_closure (by simp)
  have hR2 : faceMove .R 2 ∈ zeroEdgeFlipSubgroup :=
    faceMove_two .R ▸ Subgroup.mul_mem _ hR hR
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _
    (Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _
    (Subgroup.mul_mem _ (Subgroup.mul_mem _ hR2 hU) hR) hU) (Subgroup.inv_mem _ hR))
    (Subgroup.inv_mem _ hU)) (Subgroup.inv_mem _ hR)) (Subgroup.inv_mem _ hU))
    (Subgroup.inv_mem _ hR)) hU) (Subgroup.inv_mem _ hR)

/-- `pureEdgeCycleWord` lies in `rubikCubeGroup`. -/
theorem pureEdgeCycleWord_mem_rubikCubeGroup : pureEdgeCycleWord ∈ rubikCubeGroup :=
  zeroEdgeFlipSubgroup_le_rubikCubeGroup pureEdgeCycleWord_mem_zeroEdgeFlipSubgroup

/-- `pureEdgeCycleWord` fixes all corners and edge orientations while acting on edges as the
`3`-cycle `(2, 7, 5)`. -/
theorem pureEdgeCycleWord_spec :
    pureEdgeCycleWord.1 = 1 ∧ pureEdgeCycleWord.2.left = 1 ∧
      pureEdgeCycleWord.2.right = Equiv.swap 2 7 * Equiv.swap 7 5 := by
  rw [pureEdgeCycleWord_eq]
  refine ⟨SemidirectProduct.ext (funext fun c ↦ ?_) (Equiv.ext fun c ↦ ?_),
    funext fun e ↦ ?_, Equiv.ext fun e ↦ ?_⟩
  · rw [evalWord_fst_left]; revert c; decide
  · rw [evalWord_fst_right]; revert c; decide
  · rw [evalWord_snd_left]; revert e; decide
  · rw [evalWord_snd_right]; revert e; decide

private def zeroEdgeFlipPerm : Subgroup (Equiv.Perm (Fin 12)) :=
  zeroEdgeFlipSubgroup.comap ((MonoidHom.inr CornerWreath EdgeWreath).comp SemidirectProduct.inr)

private lemma mem_zeroEdgeFlipPerm_iff {τ : Equiv.Perm (Fin 12)} :
    τ ∈ zeroEdgeFlipPerm ↔ ((1 : CornerWreath), (⟨1, τ⟩ : EdgeWreath)) ∈ zeroEdgeFlipSubgroup :=
  Iff.rfl

private lemma insert_edge_conj {S : Set (Fin 12)}
    (hS : Equiv.Perm.ThreeCyclesIn zeroEdgeFlipPerm S) {f : CubeFace}
    (hf : faceGen f ∈ zeroEdgeFlipSubgroup) (hflip : ∀ e : Fin 12, faceEdgeFlip f e = 1)
    (a b c u v x : Fin 12) (dir : Bool)
    (haS : a ∈ S) (hbS : b ∈ S) (hcS : c ∈ S) (huS : u ∈ S) (hvS : v ∈ S)
    (hab : a ≠ b := by decide) (hbc : b ≠ c := by decide) (hac : a ≠ c := by decide)
    (huv : u ≠ v := by decide)
    (hstep : (if dir then faceEdgePerm f else (faceEdgePerm f)⁻¹) a = u ∧
      (if dir then faceEdgePerm f else (faceEdgePerm f)⁻¹) b = v ∧
      (if dir then faceEdgePerm f else (faceEdgePerm f)⁻¹) c = x) :
    Equiv.Perm.ThreeCyclesIn zeroEdgeFlipPerm (insert x S) := by
  refine hS.insert_of_mem_threeCycle huS hvS huv ?_
  have hmem := hS a haS b hbS c hcS hab hbc hac
  rw [mem_zeroEdgeFlipPerm_iff] at hmem ⊢
  have hgen : faceEdgeGen f = SemidirectProduct.inr (faceEdgePerm f) :=
    SemidirectProduct.ext (funext hflip) rfl
  rcases hstep with ⟨ha, hb, hc⟩
  cases dir
  · simp only [Bool.false_eq_true, ↓reduceIte] at ha hb hc
    have hconj := zeroEdgeFlipSubgroup.mul_mem
      (zeroEdgeFlipSubgroup.mul_mem (zeroEdgeFlipSubgroup.inv_mem hf) hmem) hf
    have heq : (faceGen f)⁻¹ * ((1 : CornerWreath), (⟨1, Equiv.swap a b * Equiv.swap b c⟩ :
        EdgeWreath)) * faceGen f = (1, ⟨1, Equiv.swap u v * Equiv.swap v x⟩) := by
      refine Prod.ext (by simp) ?_
      change (faceEdgeGen f)⁻¹ * SemidirectProduct.inr (Equiv.swap a b * Equiv.swap b c) *
          faceEdgeGen f = SemidirectProduct.inr (Equiv.swap u v * Equiv.swap v x)
      have hperm := Equiv.Perm.conj_threeCycle (faceEdgePerm f)⁻¹ a b c
      rw [inv_inv, ha, hb, hc] at hperm
      rw [hgen, ← map_inv, ← map_mul, ← map_mul, hperm]
    exact heq ▸ hconj
  · simp only [↓reduceIte] at ha hb hc
    have hconj := zeroEdgeFlipSubgroup.mul_mem
      (zeroEdgeFlipSubgroup.mul_mem hf hmem) (zeroEdgeFlipSubgroup.inv_mem hf)
    have heq : faceGen f * ((1 : CornerWreath), (⟨1, Equiv.swap a b * Equiv.swap b c⟩ :
        EdgeWreath)) * (faceGen f)⁻¹ = (1, ⟨1, Equiv.swap u v * Equiv.swap v x⟩) := by
      refine Prod.ext (by simp) ?_
      change faceEdgeGen f * SemidirectProduct.inr (Equiv.swap a b * Equiv.swap b c) *
          (faceEdgeGen f)⁻¹ = SemidirectProduct.inr (Equiv.swap u v * Equiv.swap v x)
      rw [hgen, ← map_inv, ← map_mul, ← map_mul, Equiv.Perm.conj_threeCycle, ha, hb, hc]
    exact heq ▸ hconj

/-- Every even edge permutation `τ ∈ alternatingGroup (Fin 12)` embeds into
`zeroEdgeFlipSubgroup` with trivial corner action and zero edge flips. -/
theorem pureEdgePerm_mem_zeroEdgeFlipSubgroup {τ : Equiv.Perm (Fin 12)}
    (hτ : τ ∈ alternatingGroup (Fin 12)) :
    ((1 : CornerWreath), (⟨1, τ⟩ : EdgeWreath)) ∈ zeroEdgeFlipSubgroup := by
  have hU : faceGen .U ∈ zeroEdgeFlipSubgroup := Subgroup.subset_closure (by simp)
  have hD : faceGen .D ∈ zeroEdgeFlipSubgroup := Subgroup.subset_closure (by simp)
  have hL : faceGen .L ∈ zeroEdgeFlipSubgroup := Subgroup.subset_closure (by simp)
  have hR : faceGen .R ∈ zeroEdgeFlipSubgroup := Subgroup.subset_closure (by simp)
  have hU0 : ∀ e : Fin 12, faceEdgeFlip .U e = 1 := fun e ↦ by
    simp [faceEdgeFlip_eq_step, edgeStepFlip]
  have hD0 : ∀ e : Fin 12, faceEdgeFlip .D e = 1 := fun e ↦ by
    simp [faceEdgeFlip_eq_step, edgeStepFlip]
  have hL0 : ∀ e : Fin 12, faceEdgeFlip .L e = 1 := fun e ↦ by
    simp [faceEdgeFlip_eq_step, edgeStepFlip]
  have hR0 : ∀ e : Fin 12, faceEdgeFlip .R e = 1 := fun e ↦ by
    simp [faceEdgeFlip_eq_step, edgeStepFlip]
  have hbase : Equiv.swap (2 : Fin 12) 7 * Equiv.swap 7 5 ∈ zeroEdgeFlipPerm := by
    rw [mem_zeroEdgeFlipPerm_iff]
    obtain ⟨hfst, hleft, hright⟩ := pureEdgeCycleWord_spec
    have heq : ((1 : CornerWreath), (⟨1, Equiv.swap 2 7 * Equiv.swap 7 5⟩ : EdgeWreath)) =
        pureEdgeCycleWord :=
      Prod.ext hfst.symm
        (SemidirectProduct.ext (funext fun e ↦ (congrFun hleft e).symm) hright.symm)
    exact heq ▸ pureEdgeCycleWord_mem_zeroEdgeFlipSubgroup
  have h0 : Equiv.Perm.ThreeCyclesIn zeroEdgeFlipPerm {(2 : Fin 12), 7, 5} :=
    Equiv.Perm.ThreeCyclesIn.of_triple (by decide) (by decide) (by decide) hbase
  have h1 := insert_edge_conj h0 hU hU0 5 2 7 2 7 10 true
    (by simp) (by simp) (by simp) (by simp) (by simp) (hstep := by decide)
  have h2 := insert_edge_conj h1 hL hL0 2 7 5 2 7 8 true
    (by simp) (by simp) (by simp) (by simp) (by simp) (hstep := by decide)
  have h3 := insert_edge_conj h2 hL hL0 2 7 5 2 7 0 false
    (by simp) (by simp) (by simp) (by simp) (by simp) (hstep := by decide)
  have h4 := insert_edge_conj h3 hL hL0 2 7 0 2 7 4 false
    (by simp) (by simp) (by simp) (by simp) (by simp) (hstep := by decide)
  have h5 := insert_edge_conj h4 hR hR0 2 5 7 2 5 3 true
    (by simp) (by simp) (by simp) (by simp) (by simp) (hstep := by decide)
  have h6 := insert_edge_conj h5 hR hR0 2 5 7 2 5 11 false
    (by simp) (by simp) (by simp) (by simp) (by simp) (hstep := by decide)
  have h7 := insert_edge_conj h6 hR hR0 2 5 11 2 5 6 false
    (by simp) (by simp) (by simp) (by simp) (by simp) (hstep := by decide)
  have h8 := insert_edge_conj h7 hD hD0 2 5 4 2 5 9 true
    (by simp) (by simp) (by simp) (by simp) (by simp) (hstep := by decide)
  have h9 := insert_edge_conj h8 hD hD0 2 5 4 2 5 1 false
    (by simp) (by simp) (by simp) (by simp) (by simp) (hstep := by decide)
  have huniv : Equiv.Perm.ThreeCyclesIn zeroEdgeFlipPerm (Set.univ : Set (Fin 12)) :=
    h9.mono fun e _ ↦ by fin_cases e <;> simp
  exact huniv.mem_of_alternatingGroup_support_subset hτ (fun _ h ↦ absurd (Set.mem_univ _) h)

/-- Every even edge permutation `τ ∈ alternatingGroup (Fin 12)` embeds into `rubikCubeGroup`
with trivial corner action and zero edge flips. -/
theorem pureEdgePerm_mem_rubikCubeGroup {τ : Equiv.Perm (Fin 12)}
    (hτ : τ ∈ alternatingGroup (Fin 12)) :
    ((1 : CornerWreath), (⟨1, τ⟩ : EdgeWreath)) ∈ rubikCubeGroup :=
  zeroEdgeFlipSubgroup_le_rubikCubeGroup (pureEdgePerm_mem_zeroEdgeFlipSubgroup hτ)

/-- `zeroEdgeFlipSubgroup` acts `2`-transitively on the `12` edges `Fin 12`. -/
theorem twoTransitive_zeroEdgeFlipSubgroup :
    ∀ u₁ u₂ v₁ v₂ : Fin 12, u₁ ≠ u₂ → v₁ ≠ v₂ →
      ∃ g ∈ zeroEdgeFlipSubgroup, g.2.right u₁ = v₁ ∧ g.2.right u₂ = v₂ := by
  intro u₁ u₂ v₁ v₂ hu hv
  obtain ⟨τ, hτ, h1, h2⟩ := exists_mem_alternatingGroup_map_two
    (by decide : 4 ≤ Fintype.card (Fin 12)) hu hv
  exact ⟨((1 : CornerWreath), (⟨1, τ⟩ : EdgeWreath)), pureEdgePerm_mem_zeroEdgeFlipSubgroup hτ,
    h1, h2⟩

private def pureCornerCycleList : List (CubeFace × Bool) :=
  [(.R, true), (.R, true), (.B, true), (.B, true), (.R, false), (.F, false),
   (.R, true), (.B, false), (.B, false), (.R, false), (.F, true), (.R, false)]

/-- Explicit pure corner `3`-cycle word in `rubikCubeGroup`, fixing all edges and all corner
orientations while cycling `(1, 6, 2)` on `Fin 8`. -/
@[expose] def pureCornerCycleWord : AmbientCube :=
  let a := faceGen .R * faceMove .B 2 * (faceGen .R)⁻¹
  faceGen .R * (a * (faceGen .F)⁻¹ * a⁻¹ * faceGen .F) * (faceGen .R)⁻¹

private lemma pureCornerCycleWord_eq : pureCornerCycleWord = evalWord pureCornerCycleList := by
  simp only [pureCornerCycleWord, pureCornerCycleList, evalWord, faceStep, faceMove_two,
    mul_inv_rev, inv_inv, mul_one, mul_assoc]

/-- `pureCornerCycleWord` lies in `rubikCubeGroup`. -/
theorem pureCornerCycleWord_mem_rubikCubeGroup : pureCornerCycleWord ∈ rubikCubeGroup :=
  pureCornerCycleWord_eq ▸ evalWord_mem_rubikCubeGroup pureCornerCycleList

/-- `pureCornerCycleWord` fixes all edges and all corner twists while acting on corners as the
`3`-cycle `(1, 6, 2)`. -/
theorem pureCornerCycleWord_spec :
    pureCornerCycleWord.2 = 1 ∧ pureCornerCycleWord.1.left = 1 ∧
      pureCornerCycleWord.1.right = Equiv.swap 1 6 * Equiv.swap 6 2 := by
  rw [pureCornerCycleWord_eq]
  refine ⟨SemidirectProduct.ext (funext fun e ↦ ?_) (Equiv.ext fun e ↦ ?_),
    funext fun c ↦ ?_, Equiv.ext fun c ↦ ?_⟩
  · rw [evalWord_snd_left]; revert e; decide
  · rw [evalWord_snd_right]; revert e; decide
  · rw [evalWord_fst_left]; revert c; decide
  · rw [evalWord_fst_right]; revert c; decide

private def cornerPermOfEdgeFixSubgroup : Subgroup (Equiv.Perm (Fin 8)) :=
  (rubikCubeGroup.comap (MonoidHom.inl CornerWreath EdgeWreath)).map cornerWreathToPermHom

private lemma mem_cornerPermOfEdgeFixSubgroup_iff {σ : Equiv.Perm (Fin 8)} :
    σ ∈ cornerPermOfEdgeFixSubgroup ↔
      ∃ w : CornerWreath, (w, (1 : EdgeWreath)) ∈ rubikCubeGroup ∧ w.right = σ := by
  simp [cornerPermOfEdgeFixSubgroup, Subgroup.mem_map, Subgroup.mem_comap,
    cornerWreathToPermHom_apply]

private lemma insert_corner_conj {S : Set (Fin 8)}
    (hS : Equiv.Perm.ThreeCyclesIn cornerPermOfEdgeFixSubgroup S) (f : CubeFace)
    (a b c u v x : Fin 8) (dir : Bool)
    (haS : a ∈ S) (hbS : b ∈ S) (hcS : c ∈ S) (huS : u ∈ S) (hvS : v ∈ S)
    (hab : a ≠ b := by decide) (hbc : b ≠ c := by decide) (hac : a ≠ c := by decide)
    (huv : u ≠ v := by decide)
    (hstep : (if dir then faceCornerPerm f else (faceCornerPerm f)⁻¹) a = u ∧
      (if dir then faceCornerPerm f else (faceCornerPerm f)⁻¹) b = v ∧
      (if dir then faceCornerPerm f else (faceCornerPerm f)⁻¹) c = x) :
    Equiv.Perm.ThreeCyclesIn cornerPermOfEdgeFixSubgroup (insert x S) := by
  refine hS.insert_of_mem_threeCycle huS hvS huv ?_
  have hmem := hS a haS b hbS c hcS hab hbc hac
  rw [mem_cornerPermOfEdgeFixSubgroup_iff] at hmem ⊢
  obtain ⟨w, hw, hwr⟩ := hmem
  have hfg := faceGen_mem_rubikCubeGroup f
  rcases hstep with ⟨ha, hb, hc⟩
  cases dir
  · simp only [Bool.false_eq_true, ↓reduceIte] at ha hb hc
    refine ⟨(faceCornerGen f)⁻¹ * w * faceCornerGen f, ?_, ?_⟩
    · have heq : (faceGen f)⁻¹ * (w, (1 : EdgeWreath)) * faceGen f =
          ((faceCornerGen f)⁻¹ * w * faceCornerGen f, 1) := Prod.ext rfl (by simp)
      exact heq ▸
        rubikCubeGroup.mul_mem (rubikCubeGroup.mul_mem (rubikCubeGroup.inv_mem hfg) hw) hfg
    · have hperm := Equiv.Perm.conj_threeCycle (faceCornerPerm f)⁻¹ a b c
      rw [inv_inv, ha, hb, hc] at hperm
      simpa [SemidirectProduct.mul_right, SemidirectProduct.inv_right, faceCornerGen_right, hwr]
        using hperm
  · simp only [↓reduceIte] at ha hb hc
    refine ⟨faceCornerGen f * w * (faceCornerGen f)⁻¹, ?_, ?_⟩
    · have heq : faceGen f * (w, (1 : EdgeWreath)) * (faceGen f)⁻¹ =
          (faceCornerGen f * w * (faceCornerGen f)⁻¹, 1) := Prod.ext rfl (by simp)
      exact heq ▸
        rubikCubeGroup.mul_mem (rubikCubeGroup.mul_mem hfg hw) (rubikCubeGroup.inv_mem hfg)
    · simp only [SemidirectProduct.mul_right, SemidirectProduct.inv_right, faceCornerGen_right, hwr,
        Equiv.Perm.conj_threeCycle, ha, hb, hc]

/-- For every even corner permutation `σ ∈ alternatingGroup (Fin 8)`, there exists an edge-fixing
element `g ∈ rubikCubeGroup` inducing `σ` on corners. -/
theorem exists_mem_rubikCubeGroup_snd_eq_one_of_mem_alternatingGroup {σ : Equiv.Perm (Fin 8)}
    (hσ : σ ∈ alternatingGroup (Fin 8)) :
    ∃ w : CornerWreath, (w, (1 : EdgeWreath)) ∈ rubikCubeGroup ∧ w.right = σ := by
  rw [← mem_cornerPermOfEdgeFixSubgroup_iff]
  have hbase : Equiv.swap (1 : Fin 8) 6 * Equiv.swap 6 2 ∈ cornerPermOfEdgeFixSubgroup := by
    rw [mem_cornerPermOfEdgeFixSubgroup_iff]
    exact ⟨pureCornerCycleWord.1,
      pureCornerCycleWord_spec.1 ▸ pureCornerCycleWord_mem_rubikCubeGroup,
      pureCornerCycleWord_spec.2.2⟩
  have h0 : Equiv.Perm.ThreeCyclesIn cornerPermOfEdgeFixSubgroup {(1 : Fin 8), 6, 2} :=
    Equiv.Perm.ThreeCyclesIn.of_triple (by decide) (by decide) (by decide) hbase
  have h1 := insert_corner_conj h0 .U 6 2 1 2 1 4 true
    (by simp) (by simp) (by simp) (by simp) (by simp) (hstep := by decide)
  have h2 := insert_corner_conj h1 .B 1 2 6 1 6 7 true
    (by simp) (by simp) (by simp) (by simp) (by simp) (hstep := by decide)
  have h3 := insert_corner_conj h2 .B 1 6 2 1 2 3 false
    (by simp) (by simp) (by simp) (by simp) (by simp) (hstep := by decide)
  have h4 := insert_corner_conj h3 .R 1 4 3 2 4 0 true
    (by simp) (by simp) (by simp) (by simp) (by simp) (hstep := by decide)
  have h5 := insert_corner_conj h4 .L 0 1 4 0 1 5 true
    (by simp) (by simp) (by simp) (by simp) (by simp) (hstep := by decide)
  have huniv : Equiv.Perm.ThreeCyclesIn cornerPermOfEdgeFixSubgroup (Set.univ : Set (Fin 8)) :=
    h5.mono fun c _ ↦ by fin_cases c <;> simp
  exact huniv.mem_of_alternatingGroup_support_subset hσ (fun _ h ↦ absurd (Set.mem_univ _) h)

/-- The corner permutation homomorphism `rubikCornerPermHom : rubikCubeGroup →* Equiv.Perm (Fin 8)`
is surjective. -/
theorem rubikCornerPermHom_surjective : Function.Surjective rubikCornerPermHom := by
  intro σ
  by_cases hsign : Equiv.Perm.sign σ = 1
  · obtain ⟨w, hw, hwr⟩ := exists_mem_rubikCubeGroup_snd_eq_one_of_mem_alternatingGroup
      (Equiv.Perm.mem_alternatingGroup.mpr hsign)
    exact ⟨⟨(w, 1), hw⟩, hwr⟩
  · have hodd : Equiv.Perm.sign σ = -1 :=
      (Int.units_eq_one_or (Equiv.Perm.sign σ)).resolve_left hsign
    have heven : σ * (faceCornerPerm .U)⁻¹ ∈ alternatingGroup (Fin 8) := by
      rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_inv, hodd, sign_faceCornerPerm .U]
      decide
    obtain ⟨w, hw, hwr⟩ := exists_mem_rubikCubeGroup_snd_eq_one_of_mem_alternatingGroup heven
    refine ⟨⟨(w, 1) * faceGen .U, rubikCubeGroup.mul_mem hw (faceGen_mem_rubikCubeGroup .U)⟩, ?_⟩
    simp [rubikCornerPermHom_apply, hwr]

/-- The corner permutation homomorphism
`pocketCornerPermHom : pocketCubeGroup →* Equiv.Perm (Fin 8)` is surjective. -/
theorem pocketCornerPermHom_surjective : Function.Surjective pocketCornerPermHom := by
  intro σ
  obtain ⟨g, hg⟩ := rubikCornerPermHom_surjective σ
  refine ⟨rubikToPocketHom g, ?_⟩
  simpa [← rubikCornerPermHom_eq] using hg

/-- `rubikCubeGroup` acts `2`-transitively on the `8` corners `Fin 8`. -/
theorem twoTransitive_rubikCornerPerm :
    ∀ u₁ u₂ v₁ v₂ : Fin 8, u₁ ≠ u₂ → v₁ ≠ v₂ →
      ∃ g ∈ rubikCubeGroup, g.1.right u₁ = v₁ ∧ g.1.right u₂ = v₂ := by
  intro u₁ u₂ v₁ v₂ hu hv
  obtain ⟨σ, _, h1, h2⟩ := exists_mem_alternatingGroup_map_two
    (by decide : 4 ≤ Fintype.card (Fin 8)) hu hv
  obtain ⟨g, hg⟩ := rubikCornerPermHom_surjective σ
  exact ⟨g.1, g.2, by simpa [rubikCornerPermHom_apply, ← hg] using h1,
    by simpa [rubikCornerPermHom_apply, ← hg] using h2⟩

private def pureCornerTwistList : List (CubeFace × Bool) :=
  [(.R, false), (.D, true), (.R, true), (.D, false), (.R, false), (.D, true), (.R, true),
   (.U, true),
   (.R, false), (.D, false), (.R, true), (.D, true), (.R, false), (.D, false), (.R, true),
   (.U, false)]

/-- Explicit pure two-corner opposite-twist word in `rubikCubeGroup`, fixing all edges and all
corner positions while twisting corner `1` by `+1` and corner `2` by `+2` in `ZMod 3`. -/
@[expose] def pureCornerTwistWord : AmbientCube :=
  let u := (faceGen .R)⁻¹ * faceGen .D * faceGen .R * (faceGen .D)⁻¹ *
    (faceGen .R)⁻¹ * faceGen .D * faceGen .R
  u * faceGen .U * u⁻¹ * (faceGen .U)⁻¹

private lemma pureCornerTwistWord_eq : pureCornerTwistWord = evalWord pureCornerTwistList := by
  simp only [pureCornerTwistWord, pureCornerTwistList, evalWord, faceStep,
    mul_inv_rev, inv_inv, mul_one, mul_assoc]

/-- `pureCornerTwistWord` lies in `rubikCubeGroup`. -/
theorem pureCornerTwistWord_mem_rubikCubeGroup : pureCornerTwistWord ∈ rubikCubeGroup :=
  pureCornerTwistWord_eq ▸ evalWord_mem_rubikCubeGroup pureCornerTwistList

/-- `pureCornerTwistWord` fixes all edges and corner positions while twisting only corners `1`
(`+1`) and `2` (`+2`). -/
theorem pureCornerTwistWord_spec :
    pureCornerTwistWord.2 = 1 ∧ pureCornerTwistWord.1.right = 1 ∧
      ∀ c : Fin 8, pureCornerTwistWord.1.left c =
        if c = 1 then Multiplicative.ofAdd 1 else if c = 2 then Multiplicative.ofAdd 2 else 1 := by
  rw [pureCornerTwistWord_eq]
  refine ⟨SemidirectProduct.ext (funext fun e ↦ ?_) (Equiv.ext fun e ↦ ?_),
    Equiv.ext fun c ↦ ?_, fun c ↦ ?_⟩
  · rw [evalWord_snd_left]; revert e; decide
  · rw [evalWord_snd_right]; revert e; decide
  · rw [evalWord_fst_right]; revert c; decide
  · rw [evalWord_fst_left]; revert c; decide

/-- Every pure corner-twist configuration `θ : Fin 8 → Multiplicative (ZMod 3)` of zero total
twist belongs to `rubikCubeGroup`. -/
theorem pureCornerTwist_mem_rubikCubeGroup {θ : Fin 8 → Multiplicative (ZMod 3)}
    (hθ : ∑ c : Fin 8, Multiplicative.toAdd (θ c) = 0) :
    ((⟨θ, 1⟩ : CornerWreath), (1 : EdgeWreath)) ∈ rubikCubeGroup := by
  let H : Subgroup (Fin 8 → Multiplicative (ZMod 3)) :=
    rubikCubeGroup.comap ((MonoidHom.inl CornerWreath EdgeWreath).comp SemidirectProduct.inl)
  have hneg2 : (Multiplicative.ofAdd (1 : ZMod 3))⁻¹ = Multiplicative.ofAdd 2 := by decide
  let w₀ : CornerWreath := ⟨fun x ↦
    if x = 1 then Multiplicative.ofAdd 1 else if x = 2 then (Multiplicative.ofAdd 1)⁻¹ else 1, 1⟩
  have hw₀ : (w₀, (1 : EdgeWreath)) ∈ rubikCubeGroup := by
    have heq : (w₀, (1 : EdgeWreath)) = pureCornerTwistWord := by
      refine Prod.ext (SemidirectProduct.ext ?_ pureCornerTwistWord_spec.2.1.symm)
        pureCornerTwistWord_spec.1.symm
      funext x
      rw [pureCornerTwistWord_spec.2.2]
      dsimp only [w₀]
      rw [hneg2]
    exact heq ▸ pureCornerTwistWord_mem_rubikCubeGroup
  have helem : ∀ c : Fin 8, c ≠ 0 → elemBase c (Multiplicative.ofAdd (1 : ZMod 3)) ∈ H := by
    intro c hc0
    obtain ⟨g, hg, hg1, hg2⟩ := twoTransitive_rubikCornerPerm 1 2 c 0 (by decide) hc0
    have hconj := rubikCubeGroup.mul_mem (rubikCubeGroup.mul_mem hg hw₀)
      (rubikCubeGroup.inv_mem hg)
    have hfst := conj_twoSpot_base w₀ g.1 hc0 rfl (fun _ ↦ rfl) hg1 hg2
    have hsnd : g.2 * (1 : EdgeWreath) * g.2⁻¹ = 1 := by simp
    have heq : (SemidirectProduct.inl (elemBase c (Multiplicative.ofAdd 1)), (1 : EdgeWreath)) =
        g * (w₀, 1) * g⁻¹ := Prod.ext hfst.symm hsnd.symm
    rw [Subgroup.mem_comap, MonoidHom.comp_apply, MonoidHom.inl_apply, heq]
    exact hconj
  have hz : ∀ a : Multiplicative (ZMod 3),
      a = 1 ∨ a = Multiplicative.ofAdd 1 ∨ a = (Multiplicative.ofAdd 1)⁻¹ := by decide
  have hprod : ∏ c : Fin 8, θ c = 1 := by
    change Multiplicative.ofAdd (∑ c : Fin 8, Multiplicative.toAdd (θ c)) = 1
    rw [hθ, ofAdd_zero]
  exact subgroup_mem_of_elemBase H (Multiplicative.ofAdd 1) hz helem hprod

/-- Every alternating corner permutation `σ ∈ alternatingGroup (Fin 8)` embeds into
`rubikCubeGroup` with zero corner twists and trivial edge action. -/
theorem pureCornerPerm_mem_rubikCubeGroup {σ : Equiv.Perm (Fin 8)}
    (hσ : σ ∈ alternatingGroup (Fin 8)) :
    ((⟨1, σ⟩ : CornerWreath), (1 : EdgeWreath)) ∈ rubikCubeGroup := by
  obtain ⟨w, hw, hwr⟩ := exists_mem_rubikCubeGroup_snd_eq_one_of_mem_alternatingGroup hσ
  have hinv := rubikCubeGroup_le_ker hw
  rw [mem_ambientInvariantHom_ker_iff] at hinv
  have hsum : ∑ c : Fin 8, Multiplicative.toAdd (w.left⁻¹ c) = 0 := by
    simpa [cornerTwistSum_def] using neg_eq_zero.mpr hinv.1
  have htw := pureCornerTwist_mem_rubikCubeGroup hsum
  have hmul := rubikCubeGroup.mul_mem htw hw
  have hfst : (⟨w.left⁻¹, 1⟩ : CornerWreath) * w = ⟨1, σ⟩ := by
    apply SemidirectProduct.ext
    · funext c; simp [TauCeti.PermutationWreathProduct.mul_left]
    · simp [hwr]
  have heq : ((⟨w.left⁻¹, 1⟩ : CornerWreath), (1 : EdgeWreath)) * (w, 1) = (⟨1, σ⟩, 1) :=
    Prod.ext hfst (mul_one 1)
  exact heq ▸ hmul

/-- Every parity-matched pair of pure permutations `(⟨1, σ⟩, ⟨1, τ⟩)` with `sign σ = sign τ`
belongs to `rubikCubeGroup`. -/
theorem purePerm_mem_rubikCubeGroup_of_sign_eq {σ : Equiv.Perm (Fin 8)} {τ : Equiv.Perm (Fin 12)}
    (hs : Equiv.Perm.sign σ = Equiv.Perm.sign τ) :
    ((⟨1, σ⟩ : CornerWreath), (⟨1, τ⟩ : EdgeWreath)) ∈ rubikCubeGroup := by
  by_cases h1 : Equiv.Perm.sign σ = 1
  · have hσ : σ ∈ alternatingGroup (Fin 8) := Equiv.Perm.mem_alternatingGroup.mpr h1
    have hτ : τ ∈ alternatingGroup (Fin 12) :=
      Equiv.Perm.mem_alternatingGroup.mpr (hs.symm.trans h1)
    have hmul := rubikCubeGroup.mul_mem (pureCornerPerm_mem_rubikCubeGroup hσ)
      (pureEdgePerm_mem_rubikCubeGroup hτ)
    have heq : ((⟨1, σ⟩ : CornerWreath), (1 : EdgeWreath)) * (1, ⟨1, τ⟩) = (⟨1, σ⟩, ⟨1, τ⟩) :=
      Prod.ext (mul_one _) (one_mul _)
    exact heq ▸ hmul
  · have hσ_odd : Equiv.Perm.sign σ = -1 :=
      (Int.units_eq_one_or (Equiv.Perm.sign σ)).resolve_left h1
    have hτ_odd : Equiv.Perm.sign τ = -1 := hs.symm.trans hσ_odd
    have hσ' : σ * (faceCornerPerm .U)⁻¹ ∈ alternatingGroup (Fin 8) := by
      rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_inv, hσ_odd, sign_faceCornerPerm .U]
      decide
    have hτ' : τ * (faceEdgePerm .U)⁻¹ ∈ alternatingGroup (Fin 12) := by
      rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_inv, hτ_odd, sign_faceEdgePerm .U]
      decide
    have hU : faceGen .U = ((⟨1, faceCornerPerm .U⟩ : CornerWreath),
        (⟨1, faceEdgePerm .U⟩ : EdgeWreath)) := by
      refine Prod.ext (SemidirectProduct.ext ?_ rfl) (SemidirectProduct.ext ?_ rfl)
      · funext c; simp [faceCornerTwist_eq_step, cornerStepTwist]
      · funext e; simp [faceEdgeFlip_eq_step, edgeStepFlip]
    have heven := rubikCubeGroup.mul_mem (pureCornerPerm_mem_rubikCubeGroup hσ')
      (pureEdgePerm_mem_rubikCubeGroup hτ')
    have hmul := rubikCubeGroup.mul_mem heven (faceGen_mem_rubikCubeGroup .U)
    have hfst : (⟨1, σ * (faceCornerPerm .U)⁻¹⟩ : CornerWreath) * 1 *
        ⟨1, faceCornerPerm .U⟩ = ⟨1, σ⟩ := by
      apply SemidirectProduct.ext
      · funext c; simp
      · simp
    have hsnd : (1 : EdgeWreath) * ⟨1, τ * (faceEdgePerm .U)⁻¹⟩ *
        ⟨1, faceEdgePerm .U⟩ = ⟨1, τ⟩ := by
      apply SemidirectProduct.ext
      · funext e; simp
      · simp
    have heq : (((⟨1, σ * (faceCornerPerm .U)⁻¹⟩ : CornerWreath), (1 : EdgeWreath)) *
        (1, ⟨1, τ * (faceEdgePerm .U)⁻¹⟩)) * faceGen .U = (⟨1, σ⟩, ⟨1, τ⟩) := by
      rw [hU]; exact Prod.ext hfst hsnd
    exact heq ▸ hmul

private def pureEdgeFlipList : List (CubeFace × Bool) :=
  let s : List (CubeFace × Bool) := [(.L, true), (.R, false)]
  let w3 := [(.U, true)] ++ s ++ [(.B, true)] ++ s ++ [(.D, true)] ++ s ++ [(.F, true)] ++ s
  w3 ++ [(.U, true)] ++ w3.reverse.map (fun p ↦ (p.1, !p.2)) ++ [(.U, false)]

/-- Explicit pure two-edge double-flip word in `rubikCubeGroup`, fixing all corners and all edge
positions while flipping only edges `5` and `7`. -/
@[expose] def pureEdgeFlipWord : AmbientCube :=
  let s := faceGen .L * (faceGen .R)⁻¹
  let w3 := faceGen .U * s * faceGen .B * s * faceGen .D * s * faceGen .F * s
  w3 * faceGen .U * w3⁻¹ * (faceGen .U)⁻¹

private lemma pureEdgeFlipWord_eq : pureEdgeFlipWord = evalWord pureEdgeFlipList := by
  simp only [pureEdgeFlipWord, pureEdgeFlipList, List.cons_append, List.nil_append,
    List.reverse_cons, List.reverse_nil, List.map_cons, List.map_nil, Bool.not_true,
    Bool.not_false, evalWord, faceStep, mul_inv_rev, inv_inv, mul_one, mul_assoc]

/-- `pureEdgeFlipWord` lies in `rubikCubeGroup`. -/
theorem pureEdgeFlipWord_mem_rubikCubeGroup : pureEdgeFlipWord ∈ rubikCubeGroup :=
  pureEdgeFlipWord_eq ▸ evalWord_mem_rubikCubeGroup pureEdgeFlipList

/-- `pureEdgeFlipWord` fixes all corners and edge positions while flipping only edges `5` and
`7`. -/
theorem pureEdgeFlipWord_spec :
    pureEdgeFlipWord.1 = 1 ∧ pureEdgeFlipWord.2.right = 1 ∧
      ∀ e : Fin 12, pureEdgeFlipWord.2.left e =
        if e = 5 ∨ e = 7 then Multiplicative.ofAdd 1 else 1 := by
  rw [pureEdgeFlipWord_eq]
  refine ⟨SemidirectProduct.ext (funext fun c ↦ ?_) (Equiv.ext fun c ↦ ?_),
    Equiv.ext fun e ↦ ?_, fun e ↦ ?_⟩
  · rw [evalWord_fst_left]; revert c; decide
  · rw [evalWord_fst_right]; revert c; decide
  · rw [evalWord_snd_right]; revert e; decide
  · rw [evalWord_snd_left]; revert e; decide

/-- Every pure edge-flip configuration `φ : Fin 12 → Multiplicative (ZMod 2)` of zero total flip
belongs to `rubikCubeGroup`. -/
theorem pureEdgeFlip_mem_rubikCubeGroup {φ : Fin 12 → Multiplicative (ZMod 2)}
    (hφ : ∑ e : Fin 12, Multiplicative.toAdd (φ e) = 0) :
    ((1 : CornerWreath), (⟨φ, 1⟩ : EdgeWreath)) ∈ rubikCubeGroup := by
  let H : Subgroup (Fin 12 → Multiplicative (ZMod 2)) :=
    rubikCubeGroup.comap ((MonoidHom.inr CornerWreath EdgeWreath).comp SemidirectProduct.inl)
  have hneg1 : (Multiplicative.ofAdd (1 : ZMod 2))⁻¹ = Multiplicative.ofAdd 1 := by decide
  let w₀ : EdgeWreath := ⟨fun x ↦
    if x = 5 then Multiplicative.ofAdd 1 else if x = 7 then (Multiplicative.ofAdd 1)⁻¹ else 1, 1⟩
  have hw₀ : ((1 : CornerWreath), w₀) ∈ rubikCubeGroup := by
    have heq : ((1 : CornerWreath), w₀) = pureEdgeFlipWord := by
      refine Prod.ext pureEdgeFlipWord_spec.1.symm
        (SemidirectProduct.ext ?_ pureEdgeFlipWord_spec.2.1.symm)
      funext x
      rw [pureEdgeFlipWord_spec.2.2]
      dsimp only [w₀]
      rw [hneg1]
      by_cases h5 : x = 5 <;> by_cases h7 : x = 7 <;> simp [h5, h7]
    exact heq ▸ pureEdgeFlipWord_mem_rubikCubeGroup
  have helem : ∀ e : Fin 12, e ≠ 0 → elemBase e (Multiplicative.ofAdd (1 : ZMod 2)) ∈ H := by
    intro e he0
    obtain ⟨τ, hτ, hτ1, hτ2⟩ := exists_mem_alternatingGroup_map_two
      (by decide : 4 ≤ Fintype.card (Fin 12)) (by decide : (5 : Fin 12) ≠ 7) he0
    have hτmem := pureEdgePerm_mem_rubikCubeGroup hτ
    have hconj := rubikCubeGroup.mul_mem (rubikCubeGroup.mul_mem hτmem hw₀)
      (rubikCubeGroup.inv_mem hτmem)
    have hfst : (1 : CornerWreath) * (1 : CornerWreath) * (1 : CornerWreath)⁻¹ = 1 := by simp
    have hsnd := conj_twoSpot_base w₀ (⟨1, τ⟩ : EdgeWreath) he0 rfl (fun _ ↦ rfl) hτ1 hτ2
    have heq : ((1 : CornerWreath), SemidirectProduct.inl (elemBase e (Multiplicative.ofAdd 1))) =
        ((1 : CornerWreath), (⟨1, τ⟩ : EdgeWreath)) * (1, w₀) *
          ((1 : CornerWreath), (⟨1, τ⟩ : EdgeWreath))⁻¹ :=
      Prod.ext hfst.symm hsnd.symm
    rw [Subgroup.mem_comap, MonoidHom.comp_apply, MonoidHom.inr_apply, heq]
    exact hconj
  have hz : ∀ b : Multiplicative (ZMod 2),
      b = 1 ∨ b = Multiplicative.ofAdd 1 ∨ b = (Multiplicative.ofAdd 1)⁻¹ := by decide
  have hprod : ∏ e : Fin 12, φ e = 1 := by
    change Multiplicative.ofAdd (∑ e : Fin 12, Multiplicative.toAdd (φ e)) = 1
    rw [hφ, ofAdd_zero]
  exact subgroup_mem_of_elemBase H (Multiplicative.ofAdd 1) hz helem hprod

end TwoTransitivityAndCommutators

section FundamentalTheorem

/-- **Fundamental Theorem of the Rubik's Cube** (reverse inclusion): every element in the kernel
of `ambientInvariantHom` belongs to `rubikCubeGroup`. -/
theorem ker_le_rubikCubeGroup : ambientInvariantHom.ker ≤ rubikCubeGroup := by
  intro g hg
  rw [mem_ambientInvariantHom_ker_iff] at hg
  obtain ⟨htw, hfl, hsg⟩ := hg
  have h1 := pureCornerTwist_mem_rubikCubeGroup htw
  have h2 := pureEdgeFlip_mem_rubikCubeGroup hfl
  have h3 := purePerm_mem_rubikCubeGroup_of_sign_eq hsg
  have hprod : ((⟨g.1.left, 1⟩ : CornerWreath), (1 : EdgeWreath)) *
      ((1 : CornerWreath), (⟨g.2.left, 1⟩ : EdgeWreath)) *
      ((⟨1, g.1.right⟩ : CornerWreath), (⟨1, g.2.right⟩ : EdgeWreath)) = g := by
    refine Prod.ext (SemidirectProduct.ext ?_ ?_) (SemidirectProduct.ext ?_ ?_)
    · funext c; simp
    · simp
    · funext e; simp
    · simp
  exact hprod ▸ rubikCubeGroup.mul_mem (rubikCubeGroup.mul_mem h1 h2) h3

/-- **Fundamental Theorem of the Rubik's Cube**: `rubikCubeGroup = ambientInvariantHom.ker`. -/
theorem rubikCubeGroup_eq_ker : rubikCubeGroup = ambientInvariantHom.ker :=
  le_antisymm rubikCubeGroup_le_ker ker_le_rubikCubeGroup

/-- Exact membership criterion for `rubikCubeGroup`: zero total corner twist, zero total edge
flip, and matching corner and edge permutation signs. -/
@[grind =] theorem mem_rubikCubeGroup_iff (g : AmbientCube) :
    g ∈ rubikCubeGroup ↔
      cornerTwistSum g.1 = 0 ∧ edgeFlipSum g.2 = 0 ∧
        Equiv.Perm.sign g.1.right = Equiv.Perm.sign g.2.right := by
  rw [rubikCubeGroup_eq_ker, mem_ambientInvariantHom_ker_iff]

/-- **Fundamental Theorem of the Pocket Cube** (reverse inclusion): every corner wreath element
of zero total twist belongs to `pocketCubeGroup`. -/
theorem ker_le_pocketCubeGroup : cornerTwistSumHom.ker ≤ pocketCubeGroup := by
  intro w hw
  rw [MonoidHom.mem_ker, cornerTwistSumHom_eq_one_iff] at hw
  let τ : Equiv.Perm (Fin 12) := if Equiv.Perm.sign w.right = 1 then 1 else faceEdgePerm .U
  have hsign : Equiv.Perm.sign w.right = Equiv.Perm.sign τ := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign w.right) with h | h
    · simp [τ, h]
    · simp [τ, h, sign_faceEdgePerm .U]
  have hmem : (w, (⟨1, τ⟩ : EdgeWreath)) ∈ rubikCubeGroup := by
    rw [mem_rubikCubeGroup_iff]
    exact ⟨hw, by simp [edgeFlipSum_def], hsign⟩
  exact ambientToCornerWreathHom_mem_pocketCubeGroup hmem

/-- **Fundamental Theorem of the Pocket Cube**: `pocketCubeGroup = cornerTwistSumHom.ker`. -/
theorem pocketCubeGroup_eq_ker : pocketCubeGroup = cornerTwistSumHom.ker :=
  le_antisymm pocketCubeGroup_le_ker ker_le_pocketCubeGroup

/-- Exact membership criterion for `pocketCubeGroup`: total corner twist equals `0` in
`ZMod 3`. -/
@[simp, grind =] theorem mem_pocketCubeGroup_iff (g : CornerWreath) :
    g ∈ pocketCubeGroup ↔ cornerTwistSum g = 0 := by
  rw [pocketCubeGroup_eq_ker, MonoidHom.mem_ker, cornerTwistSumHom_eq_one_iff]

/-- Computable `DecidablePred` instance for membership in `rubikCubeGroup`. -/
instance instDecidablePredMemRubikCubeGroup : DecidablePred (· ∈ rubikCubeGroup) :=
  fun g ↦ decidable_of_iff _ (mem_rubikCubeGroup_iff g).symm

/-- Computable `DecidablePred` instance for membership in `pocketCubeGroup`. -/
instance instDecidablePredMemPocketCubeGroup : DecidablePred (· ∈ pocketCubeGroup) :=
  fun g ↦ decidable_of_iff _ (mem_pocketCubeGroup_iff g).symm

/-- Computable `Fintype` instance on `rubikCubeGroup`. -/
instance instFintypeRubikCubeGroup : Fintype rubikCubeGroup :=
  Subtype.fintype (· ∈ rubikCubeGroup)

/-- Computable `Fintype` instance on `pocketCubeGroup`. -/
instance instFintypePocketCubeGroup : Fintype pocketCubeGroup :=
  Subtype.fintype (· ∈ pocketCubeGroup)

/-- The natural cardinality of the $3 \times 3 \times 3$ Rubik's cube group is
`43252003274489856000`. -/
theorem natCard_rubikCubeGroup : Nat.card rubikCubeGroup = 43252003274489856000 :=
  rubikCubeGroup_eq_ker ▸ card_ambientInvariantHom_ker

/-- The cardinality of the $3 \times 3 \times 3$ Rubik's cube group is
`43252003274489856000`. -/
theorem card_rubikCubeGroup : Fintype.card rubikCubeGroup = 43252003274489856000 := by
  rw [← Nat.card_eq_fintype_card, natCard_rubikCubeGroup]

/-- The natural cardinality of the $2 \times 2 \times 2$ Pocket cube group is `88179840`. -/
theorem natCard_pocketCubeGroup : Nat.card pocketCubeGroup = 88179840 :=
  pocketCubeGroup_eq_ker ▸ card_cornerTwistSumHom_ker

/-- The cardinality of the $2 \times 2 \times 2$ Pocket cube group is `88179840`. -/
theorem card_pocketCubeGroup : Fintype.card pocketCubeGroup = 88179840 := by
  rw [← Nat.card_eq_fintype_card, natCard_pocketCubeGroup]

/-- Quotienting rigid cube rotations on the Pocket cube (equivalently, stabilizing a chosen
corner sticker-frame state `(c₀, 0)`) leaves `3674160 = 88179840 / 24` configurations. -/
theorem natCard_stabilizer_pocketCubeGroup (c₀ : Fin 8) :
    Nat.card (MulAction.stabilizer pocketCubeGroup (c₀, (0 : ZMod 3))) = 3674160 := by
  let S := MulAction.stabilizer pocketCubeGroup (c₀, (0 : ZMod 3))
  have horb : MulAction.orbit pocketCubeGroup (c₀, (0 : ZMod 3)) = Set.univ := by
    ext ⟨c, k⟩
    simp only [Set.mem_univ, iff_true, MulAction.mem_orbit_iff]
    obtain ⟨c', hc'⟩ : ∃ c' : Fin 8, c' ≠ c := exists_ne c
    let θ : Fin 8 → Multiplicative (ZMod 3) :=
      fun x ↦ if x = c then Multiplicative.ofAdd k
        else if x = c' then (Multiplicative.ofAdd k)⁻¹ else 1
    let σ : Equiv.Perm (Fin 8) := Equiv.swap c₀ c
    have hsum : cornerTwistSum ⟨θ, σ⟩ = 0 := by
      rw [cornerTwistSum_def]
      have hc'_mem : c' ∈ Finset.univ.erase c := Finset.mem_erase.mpr ⟨hc', Finset.mem_univ c'⟩
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c),
        ← Finset.add_sum_erase (Finset.univ.erase c) _ hc'_mem]
      have hzero : ∑ x ∈ (Finset.univ.erase c).erase c', Multiplicative.toAdd (θ x) = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hxc' : x ≠ c' := Finset.ne_of_mem_erase hx
        have hxc : x ≠ c := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
        simp [θ, hxc, hxc']
      simp [θ, hc', hzero]
    refine ⟨⟨⟨θ, σ⟩, (mem_pocketCubeGroup_iff _).mpr hsum⟩, ?_⟩
    rw [Subgroup.smul_def, TauCeti.WreathProduct.imprimitive_smul]
    simp [σ, θ]
  have hind : S.index = 24 := by
    rw [Subgroup.index]
    have heq := (MulAction.orbitEquivQuotientStabilizer pocketCubeGroup (c₀, (0 : ZMod 3))).symm
    rw [Nat.card_congr heq, horb, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_prod,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    decide
  have hmul := Subgroup.card_mul_index S
  rw [hind, natCard_pocketCubeGroup,
    show (88179840 : ℕ) = 3674160 * 24 from by norm_num] at hmul
  exact Nat.eq_of_mul_eq_mul_right (by decide) hmul

/-- The single-corner-twist configuration twisting corner `c₀` by `+1` in `CornerWreath`. -/
@[expose] def singleCornerTwist (c₀ : Fin 8) : CornerWreath :=
  ⟨Pi.mulSingle c₀ (Multiplicative.ofAdd 1), 1⟩

/-- Definitional expansion of `singleCornerTwist`. -/
lemma singleCornerTwist_def (c₀ : Fin 8) :
    singleCornerTwist c₀ = ⟨Pi.mulSingle c₀ (Multiplicative.ofAdd 1), 1⟩ := rfl

/-- Evaluation of `ambientInvariantHom` on `(singleCornerTwist c₀, 1)`. -/
theorem ambientInvariantHom_singleCornerTwist (c₀ : Fin 8) :
    ambientInvariantHom (singleCornerTwist c₀, (1 : EdgeWreath)) =
      (Multiplicative.ofAdd 1, 1, 1) := by
  have h1 : cornerTwistSumHom (singleCornerTwist c₀) = Multiplicative.ofAdd 1 := by
    rw [cornerTwistSumHom_def, singleCornerTwist_def,
      Finset.prod_eq_single c₀ (fun c _ hc ↦ by simp [hc])
        (fun h ↦ absurd (Finset.mem_univ c₀) h)]
    simp
  rw [ambientInvariantHom_apply, h1]
  simp [jointSignHom_apply, singleCornerTwist_def]

/-- A single corner twist is unreachable in the $3 \times 3 \times 3$ Rubik's cube. -/
theorem singleCornerTwist_not_mem_rubikCubeGroup (c₀ : Fin 8) :
    (singleCornerTwist c₀, (1 : EdgeWreath)) ∉ rubikCubeGroup := by
  intro h
  have hker := ambientInvariantHom.mem_ker.mp (rubikCubeGroup_le_ker h)
  rw [ambientInvariantHom_singleCornerTwist] at hker
  exact absurd (congrArg Prod.fst hker) (by decide)

/-- A single corner twist is unreachable in the $2 \times 2 \times 2$ Pocket cube. -/
theorem singleCornerTwist_not_mem_pocketCubeGroup (c₀ : Fin 8) :
    singleCornerTwist c₀ ∉ pocketCubeGroup := by
  intro h
  have hker := cornerTwistSumHom.mem_ker.mp (pocketCubeGroup_le_ker h)
  have hval : cornerTwistSumHom (singleCornerTwist c₀) = Multiplicative.ofAdd 1 := by
    simpa [ambientInvariantHom_apply] using
      congrArg Prod.fst (ambientInvariantHom_singleCornerTwist c₀)
  exact absurd (hval.symm.trans hker) (by decide)

/-- The single-edge-flip configuration flipping edge `e₀` in `EdgeWreath`. -/
@[expose] def singleEdgeFlip (e₀ : Fin 12) : EdgeWreath :=
  ⟨Pi.mulSingle e₀ (Multiplicative.ofAdd 1), 1⟩

/-- Definitional expansion of `singleEdgeFlip`. -/
lemma singleEdgeFlip_def (e₀ : Fin 12) :
    singleEdgeFlip e₀ = ⟨Pi.mulSingle e₀ (Multiplicative.ofAdd 1), 1⟩ := rfl

/-- Evaluation of `ambientInvariantHom` on `(1, singleEdgeFlip e₀)`. -/
theorem ambientInvariantHom_singleEdgeFlip (e₀ : Fin 12) :
    ambientInvariantHom ((1 : CornerWreath), singleEdgeFlip e₀) =
      (1, Multiplicative.ofAdd 1, 1) := by
  have h2 : edgeFlipSumHom (singleEdgeFlip e₀) = Multiplicative.ofAdd 1 := by
    rw [edgeFlipSumHom_def, singleEdgeFlip_def,
      Finset.prod_eq_single e₀ (fun e _ he ↦ by simp [he])
        (fun h ↦ absurd (Finset.mem_univ e₀) h)]
    simp
  rw [ambientInvariantHom_apply, h2]
  simp [jointSignHom_apply, singleEdgeFlip_def]

/-- A single edge flip is unreachable in the $3 \times 3 \times 3$ Rubik's cube. -/
theorem singleEdgeFlip_not_mem_rubikCubeGroup (e₀ : Fin 12) :
    ((1 : CornerWreath), singleEdgeFlip e₀) ∉ rubikCubeGroup := by
  intro h
  have hker := ambientInvariantHom.mem_ker.mp (rubikCubeGroup_le_ker h)
  rw [ambientInvariantHom_singleEdgeFlip] at hker
  exact absurd (congrArg (Prod.fst ∘ Prod.snd) hker) (by decide)

/-- The pure corner-transposition configuration swapping `c₁` and `c₂` while fixing all edges. -/
@[expose] def singleCornerSwap (c₁ c₂ : Fin 8) : AmbientCube :=
  (⟨1, Equiv.swap c₁ c₂⟩, 1)

/-- Definitional expansion of `singleCornerSwap`. -/
lemma singleCornerSwap_def (c₁ c₂ : Fin 8) :
    singleCornerSwap c₁ c₂ = (⟨1, Equiv.swap c₁ c₂⟩, 1) := rfl

/-- Evaluation of `ambientInvariantHom` on `singleCornerSwap c₁ c₂` for distinct
`c₁, c₂ : Fin 8`. -/
theorem ambientInvariantHom_singleCornerSwap {c₁ c₂ : Fin 8} (h : c₁ ≠ c₂) :
    ambientInvariantHom (singleCornerSwap c₁ c₂) = (1, 1, -1) := by
  simp [singleCornerSwap_def, cornerTwistSum_def, Equiv.Perm.sign_swap h]

/-- Swapping two corners while fixing all edges is unreachable in the $3 \times 3 \times 3$
Rubik's cube. -/
theorem singleCornerSwap_not_mem_rubikCubeGroup {c₁ c₂ : Fin 8} (h : c₁ ≠ c₂) :
    singleCornerSwap c₁ c₂ ∉ rubikCubeGroup := by
  intro hmem
  have hker := ambientInvariantHom.mem_ker.mp (rubikCubeGroup_le_ker hmem)
  rw [ambientInvariantHom_singleCornerSwap h] at hker
  exact absurd (congrArg (Prod.snd ∘ Prod.snd) hker) (by decide)

/-- The pure edge-transposition configuration swapping `e₁` and `e₂` while fixing all corners. -/
@[expose] def singleEdgeSwap (e₁ e₂ : Fin 12) : AmbientCube :=
  (1, ⟨1, Equiv.swap e₁ e₂⟩)

/-- Definitional expansion of `singleEdgeSwap`. -/
lemma singleEdgeSwap_def (e₁ e₂ : Fin 12) :
    singleEdgeSwap e₁ e₂ = (1, ⟨1, Equiv.swap e₁ e₂⟩) := rfl

/-- Evaluation of `ambientInvariantHom` on `singleEdgeSwap e₁ e₂` for distinct
`e₁, e₂ : Fin 12`. -/
theorem ambientInvariantHom_singleEdgeSwap {e₁ e₂ : Fin 12} (h : e₁ ≠ e₂) :
    ambientInvariantHom (singleEdgeSwap e₁ e₂) = (1, 1, -1) := by
  simp [singleEdgeSwap_def, edgeFlipSum_def, Equiv.Perm.sign_swap h]

/-- Swapping two edges while fixing all corners is unreachable in the $3 \times 3 \times 3$
Rubik's cube. -/
theorem singleEdgeSwap_not_mem_rubikCubeGroup {e₁ e₂ : Fin 12} (h : e₁ ≠ e₂) :
    singleEdgeSwap e₁ e₂ ∉ rubikCubeGroup := by
  intro hmem
  have hker := ambientInvariantHom.mem_ker.mp (rubikCubeGroup_le_ker hmem)
  rw [ambientInvariantHom_singleEdgeSwap h] at hker
  exact absurd (congrArg (Prod.snd ∘ Prod.snd) hker) (by decide)

end FundamentalTheorem

end PaperLib.RubikCube
