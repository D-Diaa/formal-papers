module

public import PaperLib.Combinatorics.BlockDesign.DifferenceSet
public import PaperLib.Combinatorics.BlockDesign.FixedOrbitMatrix
public import PaperLib.Combinatorics.BlockDesign.Hadamard
public import PaperLib.Combinatorics.BlockDesign.IndexedDesign
public import PaperLib.Combinatorics.Enumerative.Homomesy
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation

import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Symmetric BIBD Orbit Matrices, Lander's Fixed-Point Theorem, and Involution Bounds

Symmetry-induced orbit-matrix theory and automorphism fixed-point invariants for symmetric
`(v, k, l)`-BIBDs (`BlockIncidence.IsBIBD blocks v k l` with `Fintype.card B = v`, `k < v`, and
`Finset.IsSymmetricBIBD`):

1. **Orbit Finsets & Involution Census**: `MulAction.quotientOrbitFinset` (factored through
   `Combinatorics.orbitFinset`, with compatibility alias `MulAction.orbitFinset`),
   `2 * #(Orbits) = |X| + #Fix(σ)`, and `Even |X| ↔ Even #Fix(σ)`.
2. **Simplicity, Faithfulness & `Finset` Automorphisms**: Ryser intersection `#(b₁ ∩ b₂) = l`,
   `BlockIncidence.IsSimple`, injectivity of `autToPointPerm`/`autToBlockPerm`, and
   `Finset.autOfPointPerm` / `Finset.stabilizerToAutHom`.
3. **Lander's Fixed-Point Theorem & Burnside Orbit Equality**: permutation-matrix equivariance,
   trace invariance over `ℚ` giving `#Fix_P(g) = #Fix_B(g)`, orbit-count equality, and canonical
   orbit matrices.
4. **Symmetric Orbit Matrix Equations (1) & (2)**: row/column sums and weighted inner products.
5. **Order-2 Involutions**: `2 * t = v + f`, `v ≡ f [MOD 2]`, `f + 2 * (k - l) ≤ v` (`g ≠ 1`),
   mod-2 fixed/swapped intersection congruences, `f ≠ 1` (`Even l`), and witnesses.

## Main declarations

- `MulAction.quotientOrbitFinset`, `MulAction.orbitFinset`, `MulAction.quotientOrbitFinset_mk`,
  `MulAction.mem_orbitFinset_iff`, `MulAction.two_mul_card_orbits_zpowers_eq`,
  `MulAction.card_orbits_zpowers_eq_div_two`, `MulAction.even_card_iff_even_card_fixedPoints`
- `Finset.autOfPointPerm`, `Finset.autOfPointPermImage`, `Finset.stabilizerToAutHom`
- `BlockIncidence.IsBIBD.isSimple_of_card_eq`,
  `BlockIncidence.IsBIBD.autToPointPerm_injective_of_card_eq`,
  `BlockIncidence.IsBIBD.autToBlockPerm_injective`,
  `BlockIncidence.Aut.permMatrix_mul_incidenceMatrix_transpose`,
  `BlockIncidence.IsBIBD.card_fixedPoints_pointEquiv_eq_blockEquiv`,
  `BlockIncidence.IsBIBD.card_quotient_orbitRel_eq_of_hom`,
  `BlockIncidence.isOrbitMatrix_subgroupOrbitMatrix_orbitFinset`
- `BlockIncidence.IsOrbitMatrix.sum_orbitEntry_row_eq_of_isBIBD`,
  `BlockIncidence.IsOrbitMatrix.sum_orbitEntry_mul_card_blockOrbit_eq_of_isBIBD`,
  `BlockIncidence.IsOrbitMatrix.sum_orbitEntry_mul_div_card_pointOrbit_eq_of_isBIBD`,
  `BlockIncidence.IsOrbitMatrix.sum_orbitEntry_mul_mul_card_blockOrbit_div_eq_of_isBIBD`
- `BlockIncidence.IsBIBD.two_mul_card_orbits_eq_add_fixedPoints_of_sq_eq_one`,
  `BlockIncidence.IsBIBD.even_v_iff_even_card_fixedPoints_of_sq_eq_one`,
  `BlockIncidence.IsBIBD.card_fixedPoints_add_two_mul_sub_le_of_sq_eq_one`,
  `BlockIncidence.IsBIBD.card_inter_fixedPoints_mod_two_of_fixed_block`,
  `BlockIncidence.IsBIBD.card_inter_block_image_fixedPoints_mod_two`,
  `BlockIncidence.IsBIBD.card_fixedPoints_ne_one_of_even_l`
-/

@[expose] public section

open scoped Matrix Pointwise

namespace MulAction

section OrbitFinset

/-- The finite orbit of `q : Quotient (MulAction.orbitRel G X)` realized as a `Finset X`,
obtained by descending `Combinatorics.orbitFinset` along `MulAction.orbitRel`. -/
noncomputable def quotientOrbitFinset (G X : Type*) [Group G] [MulAction G X] [Fintype X]
    (q : Quotient (MulAction.orbitRel G X)) : Finset X :=
  Quotient.liftOn q (fun x ↦ Combinatorics.orbitFinset G x (Set.toFinite _))
    (fun _ _ h ↦ Combinatorics.orbitFinset_eq_of_mem (MulAction.orbitRel_apply.mp h) _ _)

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Transparent compatibility alias for `MulAction.quotientOrbitFinset`. -/
noncomputable abbrev orbitFinset (G X : Type*) [Group G] [MulAction G X] [Fintype X]
    (q : Quotient (MulAction.orbitRel G X)) : Finset X :=
  quotientOrbitFinset G X q

/-- On a representative `x : X`, `MulAction.quotientOrbitFinset G X ⟦x⟧` equals
`Combinatorics.orbitFinset G x (Set.toFinite _)`. -/
lemma quotientOrbitFinset_mk (G X : Type*) [Group G] [MulAction G X] [Fintype X] (x : X) :
    quotientOrbitFinset G X (Quotient.mk (MulAction.orbitRel G X) x) =
      Combinatorics.orbitFinset G x (Set.toFinite _) := rfl

/-- Filter characterization of `MulAction.orbitFinset`. -/
lemma orbitFinset_def (G X : Type*) [Group G] [MulAction G X] [Fintype X]
    (q : Quotient (MulAction.orbitRel G X)) :
    orbitFinset G X q = @Finset.filter X (fun x ↦ Quotient.mk (MulAction.orbitRel G X) x = q)
      (fun _ ↦ Classical.propDecidable _) Finset.univ :=
  Quotient.inductionOn q fun y ↦ by
    ext x
    simp [orbitFinset, quotientOrbitFinset_mk, Combinatorics.mem_orbitFinset_iff, Quotient.eq,
      MulAction.orbitRel_apply]

variable {G X : Type*} [Group G] [MulAction G X] [Fintype X]

/-- Membership in `MulAction.orbitFinset G X q` holds iff `Quotient.mk _ x = q`. -/
@[simp, grind =] lemma mem_orbitFinset_iff {q : Quotient (MulAction.orbitRel G X)} {x : X} :
    x ∈ orbitFinset G X q ↔ Quotient.mk (MulAction.orbitRel G X) x = q :=
  Quotient.inductionOn q fun y ↦ by
    rw [orbitFinset, quotientOrbitFinset_mk, Combinatorics.mem_orbitFinset_iff, Quotient.eq,
      MulAction.orbitRel_apply]

/-- Coercion of `MulAction.orbitFinset G X q` to `Set X` equals
`MulAction.orbitRel.Quotient.orbit q`. -/
lemma coe_orbitFinset (q : Quotient (MulAction.orbitRel G X)) :
    (orbitFinset G X q : Set X) = MulAction.orbitRel.Quotient.orbit q := by
  ext x; rw [Finset.mem_coe, mem_orbitFinset_iff, MulAction.orbitRel.Quotient.mem_orbit]

/-- Membership in the orbit finset of `x` is equivalent to lying in the `G`-orbit of `x`. -/
@[grind =] lemma mem_orbitFinset_mk_iff {x y : X} :
    y ∈ orbitFinset G X (Quotient.mk (MulAction.orbitRel G X) x) ↔ ∃ g : G, g • x = y := by
  rw [orbitFinset, quotientOrbitFinset_mk, Combinatorics.mem_orbitFinset_iff,
    MulAction.mem_orbit_iff]

/-- Every orbit finset `MulAction.orbitFinset G X q` is nonempty. -/
lemma orbitFinset_nonempty (q : Quotient (MulAction.orbitRel G X)) : (orbitFinset G X q).Nonempty :=
  Quotient.inductionOn q fun x ↦ Combinatorics.orbitFinset_nonempty G x (Set.toFinite _)

/-- Every orbit finset `MulAction.orbitFinset G X q` has positive cardinality. -/
lemma card_orbitFinset_pos (q : Quotient (MulAction.orbitRel G X)) :
    0 < (orbitFinset G X q).card := Finset.card_pos.mpr (orbitFinset_nonempty q)

/-- Distinct orbit classes have disjoint `MulAction.orbitFinset`s. -/
lemma pairwiseDisjoint_orbitFinset :
    (Set.univ : Set (Quotient (MulAction.orbitRel G X))).PairwiseDisjoint (orbitFinset G X) :=
  fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦
    hne ((mem_orbitFinset_iff.mp hx₁).symm.trans (mem_orbitFinset_iff.mp hx₂))

/-- The orbit finsets partition `Finset.univ : Finset X`. -/
lemma biUnion_orbitFinset [DecidableEq X] [Fintype (Quotient (MulAction.orbitRel G X))] :
    Finset.univ.biUnion (orbitFinset G X) = Finset.univ := by
  ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_orbitFinset_iff]
  exact iff_true_intro ⟨Quotient.mk (MulAction.orbitRel G X) x, rfl⟩

/-- Every `MulAction.orbitFinset G X q` is `G`-invariant. -/
lemma orbitFinset_invariant (q : Quotient (MulAction.orbitRel G X)) (g : G) {x : X}
    (hx : x ∈ orbitFinset G X q) : g • x ∈ orbitFinset G X q := by
  rw [mem_orbitFinset_iff] at hx ⊢
  exact (Quotient.sound (MulAction.orbitRel_apply.mpr ⟨g, rfl⟩)).trans hx

/-- `G` acts transitively on each `MulAction.orbitFinset G X q`. -/
lemma orbitFinset_transitive (q : Quotient (MulAction.orbitRel G X)) {x y : X}
    (hx : x ∈ orbitFinset G X q) (hy : y ∈ orbitFinset G X q) : ∃ g : G, g • x = y := by
  rw [mem_orbitFinset_iff] at hx hy
  exact MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact (hy.trans hx.symm)))

/-- An orbit finset has cardinality `1` iff it is a singleton fixed point `{x}`. -/
lemma card_orbitFinset_eq_one_iff (q : Quotient (MulAction.orbitRel G X)) :
    (orbitFinset G X q).card = 1 ↔ ∃ x : X, orbitFinset G X q = {x} ∧ ∀ g : G, g • x = x := by
  refine ⟨fun hcard ↦ ?_, fun ⟨x, hxeq, _⟩ ↦ by rw [hxeq, Finset.card_singleton]⟩
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard; refine ⟨x, hx, fun g ↦ ?_⟩
  have hmem := orbitFinset_invariant q g (hx ▸ Finset.mem_singleton_self x)
  rwa [hx, Finset.mem_singleton] at hmem

end OrbitFinset

section InvolutionCounting

private lemma card_zpowers_eq_two_of_ne_one {G : Type*} [Group G] {g : G}
    (hg2 : g ^ 2 = 1) (hg_ne : g ≠ 1) : Nat.card (Subgroup.zpowers g) = 2 := by
  have hdvd := orderOf_dvd_of_pow_eq_one hg2
  have hne1 : orderOf g ≠ 1 := fun h1 ↦ hg_ne (orderOf_eq_one_iff.mp h1)
  have hpos : 0 < orderOf g := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, zero_dvd_iff] at hdvd; exact absurd hdvd (by decide)
  rw [Nat.card_zpowers, show orderOf g = 2 by have := Nat.le_of_dvd (by decide) hdvd; omega]

private def fixedByZpowersEquiv {α : Type*} (σ : Equiv.Perm α) (h : Subgroup.zpowers σ)
    (hh : h = ⟨σ, Subgroup.mem_zpowers σ⟩) : MulAction.fixedBy α h ≃ {x : α // σ x = x} :=
  Equiv.subtypeEquivRight fun x ↦ by rw [MulAction.mem_fixedBy, hh]; rfl

/-- **Burnside involution orbit-count formula**: for any permutation `σ : Equiv.Perm α` with
`σ ^ 2 = 1` on a finite type `α`, twice the number of `⟨σ⟩`-orbits equals `|α| + |Fix(σ)|`. -/
theorem two_mul_card_orbits_zpowers_eq {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (hσ : σ ^ 2 = 1)
    [Fintype (Quotient (MulAction.orbitRel (Subgroup.zpowers σ) α))] :
    2 * Fintype.card (Quotient (MulAction.orbitRel (Subgroup.zpowers σ) α)) =
      Fintype.card α + Fintype.card {x : α // σ x = x} := by
  classical
  have hfix1 : ∀ H : Subgroup (Equiv.Perm α),
      Fintype.card (MulAction.fixedBy α (1 : H)) = Fintype.card α := fun _ ↦
    Fintype.card_congr ⟨fun x ↦ x.1, fun x ↦ ⟨x, one_smul _ x⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  by_cases h1 : σ = 1
  · subst h1; have hbot : Subgroup.zpowers (1 : Equiv.Perm α) = ⊥ := Subgroup.zpowers_one_eq_bot
    have hcard1 : Fintype.card (Subgroup.zpowers (1 : Equiv.Perm α)) = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨1, fun x ↦ Subtype.ext (Subgroup.mem_bot.mp (hbot ▸ x.2))⟩
    have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
      (Subgroup.zpowers (1 : Equiv.Perm α)) α
    rw [hcard1, mul_one, Finset.sum_eq_single (1 : Subgroup.zpowers (1 : Equiv.Perm α))
      (fun g _ hne ↦ absurd (Subtype.ext (Subgroup.mem_bot.mp (hbot ▸ g.2))) hne)
      (by simp)] at hburn
    have hfix2 : Fintype.card {x : α // (1 : Equiv.Perm α) x = x} = Fintype.card α :=
      Fintype.card_congr (Equiv.subtypeUnivEquiv fun _ ↦ rfl)
    rw [← hburn, hfix1 _, hfix2, two_mul]
  · have hcard2 : Fintype.card (Subgroup.zpowers σ) = 2 := by
      rw [← Nat.card_eq_fintype_card]; exact card_zpowers_eq_two_of_ne_one hσ h1
    let g0 : Subgroup.zpowers σ := ⟨σ, Subgroup.mem_zpowers σ⟩
    have hne_g0 : (1 : Subgroup.zpowers σ) ≠ g0 := fun heq ↦ h1 (congrArg Subtype.val heq).symm
    have huniv : (Finset.univ : Finset (Subgroup.zpowers σ)) = {1, g0} :=
      (Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        (by rw [Finset.card_pair hne_g0, Finset.card_univ, hcard2])).symm
    have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (Subgroup.zpowers σ) α
    rw [hcard2, mul_comm, huniv, Finset.sum_pair hne_g0, hfix1 _,
      Fintype.card_congr (fixedByZpowersEquiv σ g0 rfl)] at hburn
    exact hburn.symm

/-- Division form of the involution orbit-count formula: `#(Orbits) = (|α| + |Fix(σ)|) / 2`. -/
theorem card_orbits_zpowers_eq_div_two {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (hσ : σ ^ 2 = 1)
    [Fintype (Quotient (MulAction.orbitRel (Subgroup.zpowers σ) α))] :
    Fintype.card (Quotient (MulAction.orbitRel (Subgroup.zpowers σ) α)) =
      (Fintype.card α + Fintype.card {x : α // σ x = x}) / 2 := by
  rw [← two_mul_card_orbits_zpowers_eq σ hσ, Nat.mul_div_right _ (by decide)]

/-- `Nat.card` form of the involution orbit-count formula without requiring `[DecidableEq α]`. -/
theorem two_mul_natCard_orbits_zpowers_eq {α : Type*} [Fintype α] (σ : Equiv.Perm α)
    (hσ : σ ^ 2 = 1) :
    2 * Nat.card (Quotient (MulAction.orbitRel (Subgroup.zpowers σ) α)) =
      Fintype.card α + Nat.card {x : α // σ x = x} := by
  classical
  let _ : Fintype (Quotient (MulAction.orbitRel (Subgroup.zpowers σ) α)) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]; exact two_mul_card_orbits_zpowers_eq σ hσ

/-- For any involution `σ : Equiv.Perm α` (`σ ^ 2 = 1`) on a finite type `α`, `|α|` and `|Fix(σ)|`
have the same parity (`Even |α| ↔ Even |Fix(σ)|`). -/
theorem even_card_iff_even_card_fixedPoints {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (hσ : σ ^ 2 = 1) :
    Even (Fintype.card α) ↔ Even (Fintype.card {x : α // σ x = x}) := by
  classical
  let _ : Fintype (Quotient (MulAction.orbitRel (Subgroup.zpowers σ) α)) := Fintype.ofFinite _
  have h := two_mul_card_orbits_zpowers_eq σ hσ; rw [Nat.even_iff, Nat.even_iff]; omega

end InvolutionCounting

end MulAction

namespace Finset

section PointPermAut

variable {V : Type*}

/-- Lift a point permutation `g : Equiv.Perm V` preserving a block family `B : Finset (Finset V)`
(via `Finset.map g.toEmbedding`) to an automorphism in `BlockIncidence.Aut (fun b : B ↦ b.1)`. -/
def autOfPointPerm (B : Finset (Finset V)) (g : Equiv.Perm V)
    (hg : ∀ β ∈ B, β.map g.toEmbedding ∈ B) : BlockIncidence.Aut (fun b : B ↦ b.1) :=
  let hinv : ∀ {β : Finset V}, β ∈ B → β.map g⁻¹.toEmbedding ∈ B := fun {β} hβ ↦ by
    obtain ⟨b₀, hb₀⟩ := Finite.surjective_of_injective
      (f := fun b : B ↦ (⟨b.1.map g.toEmbedding, hg b.1 b.2⟩ : B))
      (fun b₁ b₂ h ↦ Subtype.ext (Finset.map_injective g.toEmbedding (congrArg Subtype.val h)))
      ⟨β, hβ⟩
    exact (show β.map g⁻¹.toEmbedding = b₀.1 by
      rw [← show b₀.1.map g.toEmbedding = β from congrArg Subtype.val hb₀]
      ext x; simp [Finset.mem_map_equiv, Equiv.Perm.inv_def]) ▸ b₀.2
  BlockIncidence.Aut.mkOfEquivs g
    { toFun := fun b ↦ ⟨b.1.map g.toEmbedding, hg b.1 b.2⟩
      invFun := fun b ↦ ⟨b.1.map g⁻¹.toEmbedding, hinv b.2⟩
      left_inv := fun b ↦ Subtype.ext (by ext x; simp [Finset.mem_map_equiv, Equiv.Perm.inv_def])
      right_inv := fun b ↦ Subtype.ext (by ext x; simp [Finset.mem_map_equiv, Equiv.Perm.inv_def]) }
    fun x b ↦ by change g x ∈ b.1.map g.toEmbedding ↔ x ∈ b.1; simp

/-- The point permutation of `Finset.autOfPointPerm B g hg` is `g`. -/
@[simp, grind =] lemma pointEquiv_autOfPointPerm (B : Finset (Finset V)) (g : Equiv.Perm V)
    (hg : ∀ β ∈ B, β.map g.toEmbedding ∈ B) : (autOfPointPerm B g hg).pointEquiv = g := rfl

/-- The block permutation of `Finset.autOfPointPerm B g hg` acts by `Finset.map g.toEmbedding`. -/
@[simp, grind =] lemma coe_blockEquiv_autOfPointPerm (B : Finset (Finset V)) (g : Equiv.Perm V)
    (hg : ∀ β ∈ B, β.map g.toEmbedding ∈ B) (b : B) :
    (BlockIncidence.Aut.blockEquiv (autOfPointPerm B g hg) b).1 = b.1.map g.toEmbedding := by
  change (b.1.map g.toEmbedding) = b.1.map g.toEmbedding; rfl

/-- With `[DecidableEq V]`, the block permutation of `Finset.autOfPointPerm B g hg` acts by
`Finset.image g`. -/
@[grind =] lemma coe_blockEquiv_autOfPointPerm_image [DecidableEq V] (B : Finset (Finset V))
    (g : Equiv.Perm V) (hg : ∀ β ∈ B, β.map g.toEmbedding ∈ B) (b : B) :
    (BlockIncidence.Aut.blockEquiv (autOfPointPerm B g hg) b).1 = b.1.image g := by
  rw [coe_blockEquiv_autOfPointPerm, Finset.map_eq_image]; rfl

/-- Construct `BlockIncidence.Aut (fun b : B ↦ b.1)` from `g : Equiv.Perm V` preserving `B`
under `Finset.image g`. -/
def autOfPointPermImage [DecidableEq V] (B : Finset (Finset V)) (g : Equiv.Perm V)
    (hg : ∀ β ∈ B, β.image g ∈ B) : BlockIncidence.Aut (fun b : B ↦ b.1) :=
  autOfPointPerm B g fun β hβ ↦ by simpa [Finset.map_eq_image] using hg β hβ

/-- The point permutation of `Finset.autOfPointPermImage B g hg` is `g`. -/
@[simp, grind =] lemma pointEquiv_autOfPointPermImage [DecidableEq V] (B : Finset (Finset V))
    (g : Equiv.Perm V) (hg : ∀ β ∈ B, β.image g ∈ B) :
    (autOfPointPermImage B g hg).pointEquiv = g := rfl

/-- The block permutation of `Finset.autOfPointPermImage B g hg` acts by `Finset.image g`. -/
@[grind =] lemma coe_blockEquiv_autOfPointPermImage [DecidableEq V]
    (B : Finset (Finset V)) (g : Equiv.Perm V) (hg : ∀ β ∈ B, β.image g ∈ B) (b : B) :
    (BlockIncidence.Aut.blockEquiv (autOfPointPermImage B g hg) b).1 = b.1.image g := by
  change (b.1.map g.toEmbedding) = b.1.image g; rw [Finset.map_eq_image]; rfl

private lemma aut_finset_ext (B : Finset (Finset V))
    {f g : BlockIncidence.Aut (fun b : B ↦ b.1)} (hp : f.pointEquiv = g.pointEquiv)
    (hb : ∀ b : B, (BlockIncidence.Aut.blockEquiv f b).1 =
      (BlockIncidence.Aut.blockEquiv g b).1) : f = g :=
  Configuration.Collineation.ext hp
    (Equiv.ext fun x ↦ BlockIncidence.Line.ext (Subtype.ext (hb x.index)))

/-- `Finset.autOfPointPerm` sends `1` to `1`. -/
@[simp] lemma autOfPointPerm_one (B : Finset (Finset V))
    (h1 : ∀ β ∈ B, β.map (1 : Equiv.Perm V).toEmbedding ∈ B) : autOfPointPerm B 1 h1 = 1 :=
  aut_finset_ext B rfl fun b ↦ by
    rw [coe_blockEquiv_autOfPointPerm, BlockIncidence.Aut.one_blockEquiv]
    ext y; simp [Finset.mem_map_equiv, ← Equiv.Perm.inv_def]

/-- `Finset.autOfPointPerm` preserves multiplication. -/
@[simp] lemma autOfPointPerm_mul (B : Finset (Finset V)) (g₁ g₂ : Equiv.Perm V)
    (h₁ : ∀ β ∈ B, β.map g₁.toEmbedding ∈ B) (h₂ : ∀ β ∈ B, β.map g₂.toEmbedding ∈ B)
    (h₁₂ : ∀ β ∈ B, β.map (g₁ * g₂).toEmbedding ∈ B) :
    autOfPointPerm B (g₁ * g₂) h₁₂ = autOfPointPerm B g₁ h₁ * autOfPointPerm B g₂ h₂ :=
  aut_finset_ext B rfl fun b ↦ by
    rw [BlockIncidence.Aut.mul_blockEquiv, Equiv.Perm.mul_apply, coe_blockEquiv_autOfPointPerm,
      coe_blockEquiv_autOfPointPerm, coe_blockEquiv_autOfPointPerm]
    ext y; simp [Finset.mem_map_equiv, ← Equiv.Perm.inv_def, mul_inv_rev, Equiv.Perm.mul_apply]

/-- `Finset.autOfPointPerm` preserves inverses. -/
@[simp] lemma autOfPointPerm_inv (B : Finset (Finset V)) (g : Equiv.Perm V)
    (hg : ∀ β ∈ B, β.map g.toEmbedding ∈ B) (hginv : ∀ β ∈ B, β.map g⁻¹.toEmbedding ∈ B) :
    autOfPointPerm B g⁻¹ hginv = (autOfPointPerm B g hg)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← autOfPointPerm_mul B g⁻¹ g hginv hg fun β hβ ↦ by
    rwa [show β.map (g⁻¹ * g).toEmbedding = β by
      ext x; simp [Finset.mem_map_equiv, ← Equiv.Perm.inv_def]]]
  exact aut_finset_ext B (inv_mul_cancel g) fun b ↦ by
    rw [coe_blockEquiv_autOfPointPerm, BlockIncidence.Aut.one_blockEquiv]
    ext y; simp [Finset.mem_map_equiv, ← Equiv.Perm.inv_def]

/-- `Finset.autOfPointPerm` preserves powers. -/
@[simp] lemma autOfPointPerm_pow (B : Finset (Finset V)) (g : Equiv.Perm V)
    (hg : ∀ β ∈ B, β.map g.toEmbedding ∈ B) (n : ℕ)
    (hgn : ∀ β ∈ B, β.map (g ^ n).toEmbedding ∈ B) :
    autOfPointPerm B (g ^ n) hgn = (autOfPointPerm B g hg) ^ n := by
  induction n with
  | zero =>
    rw [show autOfPointPerm B (g ^ 0) hgn = autOfPointPerm B 1 (fun β hβ ↦ by
      rwa [show β.map (1 : Equiv.Perm V).toEmbedding = β by
        ext x; simp [Finset.mem_map_equiv, ← Equiv.Perm.inv_def]]) from
      aut_finset_ext B (pow_zero g) fun b ↦ by
        rw [coe_blockEquiv_autOfPointPerm, coe_blockEquiv_autOfPointPerm]
        ext y; simp [Finset.mem_map_equiv, ← Equiv.Perm.inv_def],
      autOfPointPerm_one, pow_zero]
  | succ k ih =>
    have hgk : ∀ β ∈ B, β.map (g ^ k).toEmbedding ∈ B := fun β hβ ↦ by
      have hm := (BlockIncidence.autToPointPerm (fun b : B ↦ b.1)).map_pow
        (autOfPointPerm B g hg) k
      have hset : (BlockIncidence.Aut.blockEquiv (autOfPointPerm B g hg ^ k) ⟨β, hβ⟩).1 =
          β.map (g ^ k).toEmbedding := by
        ext y; rw [Finset.mem_map_equiv, ← Equiv.Perm.inv_def]
        have hmem := BlockIncidence.Aut.mem_blocks_iff (autOfPointPerm B g hg ^ k) ((g ^ k)⁻¹ y)
          ⟨β, hβ⟩
        rw [show (autOfPointPerm B g hg ^ k).pointEquiv = g ^ k from hm] at hmem
        simpa [Equiv.Perm.inv_def] using hmem
      exact hset ▸ (BlockIncidence.Aut.blockEquiv (autOfPointPerm B g hg ^ k) ⟨β, hβ⟩).2
    rw [show autOfPointPerm B (g ^ (k + 1)) hgn =
        autOfPointPerm B (g ^ k * g) (fun β hβ ↦ by simpa [pow_succ] using hgn β hβ) from
      aut_finset_ext B (pow_succ g k) fun b ↦ by
        rw [coe_blockEquiv_autOfPointPerm, coe_blockEquiv_autOfPointPerm]
        ext y; simp [Finset.mem_map_equiv, ← Equiv.Perm.inv_def, pow_succ, mul_inv_rev],
      autOfPointPerm_mul B (g ^ k) g hgk hg, ih hgk, pow_succ]

/-- `Finset.autOfPointPerm B g hg = 1` iff `g = 1`. -/
@[simp] lemma autOfPointPerm_eq_one_iff (B : Finset (Finset V)) (g : Equiv.Perm V)
    (hg : ∀ β ∈ B, β.map g.toEmbedding ∈ B) : autOfPointPerm B g hg = 1 ↔ g = 1 :=
  ⟨fun h ↦ by simpa [Equiv.Perm.one_def] using
      congrArg (fun a : BlockIncidence.Aut (fun b : B ↦ b.1) ↦ a.pointEquiv) h,
    fun h ↦ by subst h; exact autOfPointPerm_one B hg⟩

/-- Characterization of `MulAction.stabilizer (Equiv.Perm V) B`: `g` stabilizes `B` iff `g`
maps every block in `B` into `B` via `Finset.image g`. -/
lemma mem_stabilizer_finset_iff [DecidableEq V] (B : Finset (Finset V)) (g : Equiv.Perm V) :
    g ∈ MulAction.stabilizer (Equiv.Perm V) B ↔ ∀ β ∈ B, β.image g ∈ B := by
  rw [MulAction.mem_stabilizer_iff]; constructor
  · intro h β hβ; rw [← h]
    exact Finset.mem_smul_finset.mpr ⟨β, hβ, by ext x; simp [Finset.mem_smul_finset]⟩
  · intro h; refine Finset.eq_of_subset_of_card_le ?_ (Finset.card_smul_finset g B).ge
    intro γ hγ; rcases Finset.mem_smul_finset.mp hγ with ⟨β, hβ, rfl⟩
    exact (show (g • β) = β.image g by ext x; simp [Finset.mem_smul_finset]) ▸ h β hβ

/-- Group homomorphism embedding `MulAction.stabilizer (Equiv.Perm V) B` into
`BlockIncidence.Aut (fun b : B ↦ b.1)`. -/
def stabilizerToAutHom [DecidableEq V] (B : Finset (Finset V)) :
    MulAction.stabilizer (Equiv.Perm V) B →* BlockIncidence.Aut (fun b : B ↦ b.1) where
  toFun g := autOfPointPermImage B g.1 ((mem_stabilizer_finset_iff B g.1).mp g.2)
  map_one' := by simp [autOfPointPermImage]
  map_mul' g₁ g₂ := autOfPointPerm_mul B g₁.1 g₂.1 _ _ _

/-- Evaluation of `Finset.stabilizerToAutHom` on a stabilizer element `g`. -/
@[simp, grind =] lemma stabilizerToAutHom_apply [DecidableEq V] (B : Finset (Finset V))
    (g : MulAction.stabilizer (Equiv.Perm V) B) :
    stabilizerToAutHom B g =
      autOfPointPermImage B g.1 ((mem_stabilizer_finset_iff B g.1).mp g.2) := rfl

/-- `Finset.stabilizerToAutHom` is always injective. -/
theorem stabilizerToAutHom_injective [DecidableEq V] (B : Finset (Finset V)) :
    Function.Injective (stabilizerToAutHom B) := fun _ _ h ↦ Subtype.ext <| by
  simpa using congrArg (fun a : BlockIncidence.Aut (fun b : B ↦ b.1) ↦ a.pointEquiv) h

end PointPermAut

end Finset

namespace BlockIncidence

section SymmetricSimplicityAndLander

variable {P B : Type*} [Fintype P] [Fintype B] {blocks : B → Finset P} {v k l : ℕ}

/-- In any `(v, k, l)`-BIBD with `2 ≤ v`, the block size satisfies `2 ≤ k`. -/
theorem IsBIBD.two_le_k_of_two_le (hB : IsBIBD blocks v k l) (hv : 2 ≤ v) : 2 ≤ k := by
  have := hB.configurationIsBlockDesign
  exact Configuration.IsBlockDesign.two_le_of_two_le_card (P := P) (L := Line blocks)
    (by rwa [Nat.card_eq_fintype_card, hB.card_points]) hB.pos

/-- In any symmetric `(v, k, l)`-BIBD (`Fintype.card B = v`), every point lies in `k` blocks. -/
theorem IsBIBD.card_pointPencil_eq_of_card_eq (hB : IsBIBD blocks v k l)
    (hcard : Fintype.card B = v) (x : P) : (pointPencil blocks x).card = k := by
  by_cases hv : 2 ≤ v
  · have := hB.configurationIsBlockDesign
    have hsym := Configuration.IsBlockDesign.isSymmetricConfig_of_card_eq
      (P := P) (L := Line blocks) (k := k) (m := l)
      (by rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hB.card_points,
        Line.fintypeCard_eq, hcard])
      (by rwa [Nat.card_eq_fintype_card, hB.card_points]) hB.pos
    rw [← Line.lineCount_eq blocks x]; exact hsym.lineCount_eq x
  · have hv1 : v = 1 := by have := hB.card_points ▸ Fintype.card_pos_iff.mpr ⟨x⟩; omega
    have hP1 : Fintype.card P = 1 := hB.card_points.trans hv1
    obtain ⟨b, hbuniq⟩ := Fintype.card_eq_one_iff.mp (hcard.trans hv1)
    have hbk : k ≤ 1 := by
      rw [← hB.card_blocks b, ← hP1, ← Finset.card_univ]
      exact Finset.card_le_card (Finset.subset_univ _)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hbk with rfl | rfl
    · have hemp : pointPencil blocks x = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun b' hb' ↦ by
        rw [mem_pointPencil] at hb'; rw [Finset.card_eq_zero.mp (hB.card_blocks b')] at hb'
        exact Finset.notMem_empty x hb'
      rw [hemp, Finset.card_empty]
    · have hsub : Subsingleton P := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (hB.card_blocks b)
      rw [Finset.eq_singleton_iff_unique_mem.mpr ⟨(mem_pointPencil blocks).mpr
        (by rw [hy, Finset.mem_singleton]; exact Subsingleton.elim x y), fun b' _ ↦ hbuniq b'⟩,
        Finset.card_singleton]

/-- In any incomplete symmetric `(v, k, l)`-BIBD (`2 ≤ v`, `k < v`), `l < k`. -/
theorem IsBIBD.lt_k_of_card_eq (hB : IsBIBD blocks v k l) (hcard : Fintype.card B = v)
    (hv : 2 ≤ v) (hkv : k < v) : l < k := by
  have := hB.configurationIsBlockDesign
  have hP : 2 ≤ Nat.card P := by rwa [Nat.card_eq_fintype_card, hB.card_points]
  have hcard_eq : Nat.card P = Nat.card (Line blocks) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hB.card_points, Line.fintypeCard_eq,
      hcard]
  rw [← Configuration.IsBlockDesign.replicationNumber_eq_of_card_eq
    (P := P) (L := Line blocks) (k := k) (m := l) hcard_eq hP hB.pos]
  exact Configuration.IsBlockDesign.lt_replicationNumber (P := P) (L := Line blocks) hP
    (by rwa [Nat.card_eq_fintype_card, hB.card_points]) hB.pos

/-- **Ryser's block-intersection theorem for indexed symmetric BIBDs**: any two distinct blocks
intersect in exactly `l` points. -/
theorem IsBIBD.card_inter_eq_of_card_eq [DecidableEq P] (hB : IsBIBD blocks v k l)
    (hcard : Fintype.card B = v) (hkv : k < v) {b₁ b₂ : B} (hne : b₁ ≠ b₂) :
    (blocks b₁ ∩ blocks b₂).card = l := by
  have := hB.configurationIsBlockDesign
  have hcard_eq : Nat.card P = Nat.card (Line blocks) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hB.card_points, Line.fintypeCard_eq,
      hcard]
  have hB2 := Fintype.one_lt_card_iff.mpr ⟨b₁, b₂, hne⟩
  have hinter := Configuration.IsBlockDesign.blockInterCount_eq_of_card_eq
    (P := P) (L := Line blocks) (k := k) (m := l) hcard_eq
    (by rw [Nat.card_eq_fintype_card, hB.card_points]; omega)
    (by rwa [Nat.card_eq_fintype_card, hB.card_points]) hB.pos (fun h ↦ hne (congrArg Line.index h))
  rw [Configuration.blockInterCount_def] at hinter
  have heq : Nat.card {p : P // p ∈ (⟨b₁⟩ : Line blocks) ∧ p ∈ (⟨b₂⟩ : Line blocks)} =
      (blocks b₁ ∩ blocks b₂).card := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe (blocks b₁ ∩ blocks b₂)]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun p ↦ by simp [Line.mem_iff])
  exact heq.symm.trans hinter

/-- Every incomplete symmetric `(v, k, l)`-BIBD (`Fintype.card B = v`, `k < v`) is simple. -/
theorem IsBIBD.isSimple_of_card_eq (hB : IsBIBD blocks v k l) (hcard : Fintype.card B = v)
    (hkv : k < v) : IsSimple blocks := by
  classical
  rw [isSimple_iff]; intro b₁ b₂ heq; by_contra hne
  have hl_lt := hB.lt_k_of_card_eq hcard (hcard ▸ Fintype.one_lt_card_iff.mpr ⟨b₁, b₂, hne⟩) hkv
  have hinter := hB.card_inter_eq_of_card_eq hcard hkv hne
  rw [heq, Finset.inter_self, hB.card_blocks b₂] at hinter; omega

/-- On every incomplete symmetric `(v, k, l)`-BIBD (`Fintype.card B = v`, `k < v`),
`BlockIncidence.autToPointPerm blocks` is injective. -/
theorem IsBIBD.autToPointPerm_injective_of_card_eq (hB : IsBIBD blocks v k l)
    (hcard : Fintype.card B = v) (hkv : k < v) : Function.Injective (autToPointPerm blocks) :=
  autToPointPerm_injective_of_injective (hB.isSimple_of_card_eq hcard hkv)

/-- On every incomplete `(v, k, l)`-BIBD (`k < v`), `BlockIncidence.autToBlockPerm blocks` is
injective. -/
theorem IsBIBD.autToBlockPerm_injective (hB : IsBIBD blocks v k l) (hkv : k < v) :
    Function.Injective (autToBlockPerm blocks) := by
  classical
  rw [injective_iff_map_eq_one]; intro g hg
  have hblk : Aut.blockEquiv g = 1 := by simpa [autToBlockPerm_apply] using hg
  have hpt : g.pointEquiv = 1 := by
    ext x; by_cases hP2 : 2 ≤ Fintype.card P
    · by_contra hne
      have := hB.configurationIsBlockDesign
      have hl_lt := Configuration.IsBlockDesign.lt_lineCount (P := P) (L := Line blocks)
        (k := k) (m := l) (by rwa [Nat.card_eq_fintype_card])
        (by rwa [Nat.card_eq_fintype_card, hB.card_points]) hB.pos x
      rw [Line.lineCount_eq blocks x] at hl_lt
      have hpen : pointPencil blocks x =
          (Finset.univ : Finset B).filter (fun b ↦ g.pointEquiv x ∈ blocks b ∧ x ∈ blocks b) := by
        ext b; simp only [mem_pointPencil, Finset.mem_filter, Finset.mem_univ, true_and]
        have himg := Aut.mem_blocks_iff g x b; simp only [hblk, Equiv.Perm.one_apply] at himg
        exact ⟨fun hx ↦ ⟨himg.mpr hx, hx⟩, fun h ↦ h.2⟩
      rw [hpen, hB.card_filter_pair_eq (x := g.pointEquiv x) (y := x) hne] at hl_lt; omega
    · have hsub : Subsingleton P := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      exact Subsingleton.elim _ _
  exact Configuration.Collineation.ext hpt <| Equiv.ext fun b ↦ Line.ext <| by
    change Aut.blockEquiv g b.index = b.index; rw [hblk]; rfl

/-- Permutation-matrix incidence equivariance over any `[NonAssocSemiring R]`:
`Equiv.Perm.permMatrix R g.pointEquiv * (incidenceMatrix R blocks)ᵀ =
  (incidenceMatrix R blocks)ᵀ * Equiv.Perm.permMatrix R (Aut.blockEquiv g)`. -/
theorem Aut.permMatrix_mul_incidenceMatrix_transpose (R : Type*) [NonAssocSemiring R]
    [DecidableEq P] [DecidableEq B] (g : Aut blocks) :
    Equiv.Perm.permMatrix R g.pointEquiv * (incidenceMatrix R blocks)ᵀ =
      (incidenceMatrix R blocks)ᵀ * Equiv.Perm.permMatrix R (Aut.blockEquiv g) := by
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  ext p b; simp only [Matrix.submatrix_apply, Matrix.transpose_apply, id_eq]
  classical rw [incidenceMatrix_apply, incidenceMatrix_apply]
  refine if_congr ?_ rfl rfl
  have himg := Aut.mem_blocks_iff g p ((Aut.blockEquiv g).symm b)
  rwa [Equiv.apply_symm_apply] at himg

/-- Over `ℚ`, a square reindexing `σ : P ≃ B` of the incidence matrix of an incomplete symmetric
`(v, k, l)`-BIBD (`2 ≤ v`, `k < v`) is invertible. -/
theorem IsBIBD.isUnit_incidenceMatrix_submatrix_of_card_eq [DecidableEq P]
    (hB : IsBIBD blocks v k l) (hv : 2 ≤ v) (hkv : k < v) (σ : P ≃ B) :
    IsUnit (Matrix.of fun p q ↦ (incidenceMatrix ℚ blocks)ᵀ p (σ q)) := by
  have := hB.configurationIsBlockDesign
  exact (Configuration.IsBlockDesign.isUnit_and_commute_incidenceMatrix_submatrix
    (P := P) (L := Line blocks) (k := k) (m := l)
    (hB.card_points.symm ▸ hv) (hB.card_points.symm ▸ hkv) hB.pos
    (σ.trans (Line.equiv blocks).symm)).1

private lemma card_fixedPoints_eq_ncard {α : Type*} [DecidableEq α] [Fintype α]
    (σ : Equiv.Perm α) : Fintype.card {x : α // σ x = x} = (Function.fixedPoints σ).ncard := by
  have hset : ((Finset.univ.filter (fun x : α ↦ σ x = x) : Finset α) : Set α) =
      Function.fixedPoints σ := by ext x; simp [Function.fixedPoints, Function.IsFixedPt]
  rw [← hset, Set.ncard_coe_finset, Fintype.card_subtype]

/-- **Lander's Fixed-Point Theorem**: every automorphism `g : Aut blocks` of a symmetric
`(v, k, l)`-BIBD (`Fintype.card B = v`, `k < v`) fixes equally many points and blocks. -/
theorem IsBIBD.card_fixedPoints_pointEquiv_eq_blockEquiv [DecidableEq P] [DecidableEq B]
    (hB : IsBIBD blocks v k l) (hcard : Fintype.card B = v) (hkv : k < v) (g : Aut blocks) :
    Fintype.card {p : P // g.pointEquiv p = p} =
      Fintype.card {b : B // Aut.blockEquiv g b = b} := by
  by_cases hv : 2 ≤ v
  · let τ : P ≃ B := Fintype.equivOfCardEq (hB.card_points.trans hcard.symm)
    let M : Matrix P P ℚ := Matrix.of fun p q ↦ (incidenceMatrix ℚ blocks)ᵀ p (τ q)
    have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp
      (hB.isUnit_incidenceMatrix_submatrix_of_card_eq hv hkv τ)
    let φ : Equiv.Perm P := τ.trans ((Aut.blockEquiv g).trans τ.symm)
    have hconj : Equiv.Perm.permMatrix ℚ g.pointEquiv * M = M * Equiv.Perm.permMatrix ℚ φ := by
      rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
      ext p q; simp only [M, Matrix.submatrix_apply, Matrix.of_apply, Matrix.transpose_apply, id_eq]
      classical rw [incidenceMatrix_apply, incidenceMatrix_apply]
      refine if_congr ?_ rfl rfl
      rw [show τ (φ.symm q) = (Aut.blockEquiv g).symm (τ q) by simp [φ]]
      have himg := Aut.mem_blocks_iff g p ((Aut.blockEquiv g).symm (τ q))
      rwa [Equiv.apply_symm_apply] at himg
    have htr : Matrix.trace (Equiv.Perm.permMatrix ℚ g.pointEquiv) =
        Matrix.trace (Equiv.Perm.permMatrix ℚ φ) := by
      rw [show Equiv.Perm.permMatrix ℚ g.pointEquiv = M * Equiv.Perm.permMatrix ℚ φ * M⁻¹ by
        rw [← hconj, Matrix.mul_assoc, Matrix.mul_nonsing_inv M hdet, Matrix.mul_one],
        Matrix.trace_mul_cycle, Matrix.nonsing_inv_mul M hdet, Matrix.one_mul]
    rw [Matrix.trace_permutation, Matrix.trace_permutation] at htr
    have hncard := Nat.cast_injective htr
    rw [← card_fixedPoints_eq_ncard, ← card_fixedPoints_eq_ncard] at hncard
    exact hncard.trans <| Fintype.card_congr
      ⟨fun x ↦ ⟨τ x.1, by simpa [φ] using congrArg τ x.2⟩,
       fun b ↦ ⟨τ.symm b.1, by simp [φ, b.2]⟩,
       fun x ↦ Subtype.ext (τ.symm_apply_apply x.1), fun b ↦ Subtype.ext (τ.apply_symm_apply b.1)⟩
  · have hP1 : Fintype.card P = 1 := by have := hB.card_points; omega
    have hB1 : Fintype.card B = 1 := by omega
    have hsubP := Fintype.card_le_one_iff_subsingleton.mp (by omega : Fintype.card P ≤ 1)
    have hsubB := Fintype.card_le_one_iff_subsingleton.mp (by omega : Fintype.card B ≤ 1)
    rw [Fintype.card_congr (Equiv.subtypeUnivEquiv fun _ ↦ Subsingleton.elim _ _),
      Fintype.card_congr (Equiv.subtypeUnivEquiv fun _ ↦ Subsingleton.elim _ _), hP1, hB1]

/-- `Nat.card` version of Lander's Fixed-Point Theorem without `[DecidableEq]` arguments. -/
theorem IsBIBD.natCard_fixedPoints_pointEquiv_eq_blockEquiv (hB : IsBIBD blocks v k l)
    (hcard : Fintype.card B = v) (hkv : k < v) (g : Aut blocks) :
    Nat.card {p : P // g.pointEquiv p = p} = Nat.card {b : B // Aut.blockEquiv g b = b} := by
  classical
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact hB.card_fixedPoints_pointEquiv_eq_blockEquiv hcard hkv g

end SymmetricSimplicityAndLander

section BurnsideOrbitMatrix

variable {P B : Type*} [Fintype P] [Fintype B] {blocks : B → Finset P} {v k l : ℕ}

/-- **Burnside orbit-count equality** (homomorphism form): for any finite group `G` acting on `P`
and `B` compatibly with `φ : G →* Aut blocks` on a symmetric `(v, k, l)`-BIBD (`k < v`),
the point-orbit count equals the block-orbit count. -/
theorem IsBIBD.card_quotient_orbitRel_eq_of_hom {G : Type*} [Group G] [Finite G]
    [MulAction G P] [MulAction G B] (hB : IsBIBD blocks v k l) (hcard : Fintype.card B = v)
    (hkv : k < v) (φ : G →* Aut blocks) (hP : ∀ (g : G) (p : P), g • p = (φ g).pointEquiv p)
    (hBact : ∀ (g : G) (b : B), g • b = Aut.blockEquiv (φ g) b)
    [Fintype (Quotient (MulAction.orbitRel G P))]
    [Fintype (Quotient (MulAction.orbitRel G B))] :
    Fintype.card (Quotient (MulAction.orbitRel G P)) =
      Fintype.card (Quotient (MulAction.orbitRel G B)) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have hsum : ∑ g : G, Fintype.card (MulAction.fixedBy P g) =
      ∑ g : G, Fintype.card (MulAction.fixedBy B g) := Finset.sum_congr rfl fun g _ ↦ by
    rw [Fintype.card_congr (⟨fun p ↦ ⟨p.1, (hP g p.1).symm.trans p.2⟩,
          fun p ↦ ⟨p.1, (hP g p.1).trans p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ :
        MulAction.fixedBy P g ≃ {p : P // (φ g).pointEquiv p = p}),
      Fintype.card_congr (⟨fun b ↦ ⟨b.1, (hBact g b.1).symm.trans b.2⟩,
          fun b ↦ ⟨b.1, (hBact g b.1).trans b.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ :
        MulAction.fixedBy B g ≃ {b : B // Aut.blockEquiv (φ g) b = b})]
    exact hB.card_fixedPoints_pointEquiv_eq_blockEquiv hcard hkv (φ g)
  exact Nat.eq_of_mul_eq_mul_right Fintype.card_pos
    ((MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G P).symm.trans
      (hsum.trans (MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G B)))

/-- **Burnside orbit-count equality** (`Subgroup (Aut blocks)` form): for any subgroup
`G : Subgroup (Aut blocks)` of a symmetric `(v, k, l)`-BIBD (`k < v`), the number of point orbits
of `G.map (autToPointPerm blocks)` equals the number of block orbits of
`G.map (autToBlockPerm blocks)`. -/
theorem IsBIBD.card_quotient_orbitRel_subgroup_eq (hB : IsBIBD blocks v k l)
    (hcard : Fintype.card B = v) (hkv : k < v) (G : Subgroup (Aut blocks))
    [Fintype (Quotient (MulAction.orbitRel (G.map (autToPointPerm blocks)) P))]
    [Fintype (Quotient (MulAction.orbitRel (G.map (autToBlockPerm blocks)) B))] :
    Fintype.card (Quotient (MulAction.orbitRel (G.map (autToPointPerm blocks)) P)) =
      Fintype.card (Quotient (MulAction.orbitRel (G.map (autToBlockPerm blocks)) B)) := by
  classical
  let GP := G.map (autToPointPerm blocks); let GB := G.map (autToBlockPerm blocks)
  have hinjP := hB.autToPointPerm_injective_of_card_eq hcard hkv
  have hinjB := hB.autToBlockPerm_injective hkv
  have hfinG : Finite G :=
    Finite.of_injective (fun g : G ↦ autToPointPerm blocks g.1) (hinjP.comp Subtype.coe_injective)
  let _ : Fintype G := Fintype.ofFinite G
  let eP : G ≃* GP := G.equivMapOfInjective (autToPointPerm blocks) hinjP
  let eB : G ≃* GB := G.equivMapOfInjective (autToBlockPerm blocks) hinjB
  have hburnP := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group GP P
  have hburnB := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group GB B
  rw [← eP.toEquiv.sum_comp, Finset.sum_congr rfl fun g _ ↦ Fintype.card_congr
    (⟨fun p ↦ ⟨p.1, p.2⟩, fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ :
      MulAction.fixedBy P (eP.toEquiv g) ≃ {p : P // g.1.pointEquiv p = p})] at hburnP
  rw [← eB.toEquiv.sum_comp, Finset.sum_congr rfl fun g _ ↦ Fintype.card_congr
    (⟨fun b ↦ ⟨b.1, b.2⟩, fun b ↦ ⟨b.1, b.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ :
      MulAction.fixedBy B (eB.toEquiv g) ≃ {b : B // Aut.blockEquiv g.1 b = b})] at hburnB
  rw [Finset.sum_congr rfl fun g _ ↦ hB.card_fixedPoints_pointEquiv_eq_blockEquiv hcard hkv g.1,
    hburnB, (Fintype.card_congr eP.toEquiv).symm.trans (Fintype.card_congr eB.toEquiv)] at hburnP
  exact (Nat.eq_of_mul_eq_mul_right Fintype.card_pos hburnP).symm

/-- `Nat.card` version of Burnside orbit-count equality for any `G : Subgroup (Aut blocks)`. -/
theorem IsBIBD.natCard_quotient_orbitRel_subgroup_eq (hB : IsBIBD blocks v k l)
    (hcard : Fintype.card B = v) (hkv : k < v) (G : Subgroup (Aut blocks)) :
    Nat.card (Quotient (MulAction.orbitRel (G.map (autToPointPerm blocks)) P)) =
      Nat.card (Quotient (MulAction.orbitRel (G.map (autToBlockPerm blocks)) B)) := by
  classical
  let _ : Fintype (Quotient (MulAction.orbitRel (G.map (autToPointPerm blocks)) P)) :=
    Fintype.ofFinite _
  let _ : Fintype (Quotient (MulAction.orbitRel (G.map (autToBlockPerm blocks)) B)) :=
    Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact hB.card_quotient_orbitRel_subgroup_eq hcard hkv G

/-- Canonical `IsOrbitMatrix` realization using `MulAction.orbitFinset` for any subgroup
`G : Subgroup (Aut blocks)`. -/
theorem isOrbitMatrix_subgroupOrbitMatrix_orbitFinset [DecidableEq P] [DecidableEq B]
    (blocks : B → Finset P) (G : Subgroup (Aut blocks))
    [Fintype (Quotient (MulAction.orbitRel (G.map (autToPointPerm blocks)) P))]
    [Fintype (Quotient (MulAction.orbitRel (G.map (autToBlockPerm blocks)) B))] :
    let P_orb := MulAction.orbitFinset (G.map (autToPointPerm blocks)) P
    let B_orb := MulAction.orbitFinset (G.map (autToBlockPerm blocks)) B
    IsOrbitMatrix blocks P_orb B_orb (subgroupOrbitMatrix blocks P_orb B_orb) := by
  dsimp only
  refine isOrbitMatrix_subgroupOrbitMatrix blocks G _ _ MulAction.orbitFinset_nonempty
    MulAction.pairwiseDisjoint_orbitFinset MulAction.biUnion_orbitFinset ?_ ?_
    MulAction.orbitFinset_nonempty MulAction.pairwiseDisjoint_orbitFinset
    MulAction.biUnion_orbitFinset ?_ ?_
  · exact fun j g hg x hx ↦
      MulAction.orbitFinset_invariant j ⟨autToPointPerm blocks g, Subgroup.mem_map_of_mem _ hg⟩ hx
  · intro j x hx y hy; obtain ⟨⟨σ, hσ⟩, hxy⟩ := MulAction.orbitFinset_transitive j hx hy
    rcases Subgroup.mem_map.mp hσ with ⟨g, hg, rfl⟩; exact ⟨g, hg, hxy⟩
  · exact fun s g hg i hi ↦
      MulAction.orbitFinset_invariant s ⟨autToBlockPerm blocks g, Subgroup.mem_map_of_mem _ hg⟩ hi
  · intro s i₁ hi₁ i₂ hi₂; obtain ⟨⟨τ, hτ⟩, h12⟩ := MulAction.orbitFinset_transitive s hi₁ hi₂
    rcases Subgroup.mem_map.mp hτ with ⟨g, hg, rfl⟩
    exact ⟨g, hg, by simpa [autToBlockPerm_apply] using h12⟩

/-- Canonical `IsOrbitMatrix` realization using `MulAction.orbitFinset` for a group `G` acting on
`P` and `B` compatibly with `φ : G →* Aut blocks`. -/
theorem isOrbitMatrix_subgroupOrbitMatrix_of_hom [DecidableEq P] [DecidableEq B]
    {G : Type*} [Group G] [MulAction G P] [MulAction G B] (blocks : B → Finset P)
    (φ : G →* Aut blocks) (hP : ∀ (g : G) (p : P), g • p = (φ g).pointEquiv p)
    (hBact : ∀ (g : G) (b : B), g • b = Aut.blockEquiv (φ g) b)
    [Fintype (Quotient (MulAction.orbitRel G P))]
    [Fintype (Quotient (MulAction.orbitRel G B))] :
    let P_orb := MulAction.orbitFinset G P; let B_orb := MulAction.orbitFinset G B
    IsOrbitMatrix blocks P_orb B_orb (subgroupOrbitMatrix blocks P_orb B_orb) := by
  dsimp only
  refine isOrbitMatrix_subgroupOrbitMatrix blocks φ.range _ _ MulAction.orbitFinset_nonempty
    MulAction.pairwiseDisjoint_orbitFinset MulAction.biUnion_orbitFinset ?_ ?_
    MulAction.orbitFinset_nonempty MulAction.pairwiseDisjoint_orbitFinset
    MulAction.biUnion_orbitFinset ?_ ?_
  · rintro j _ ⟨g, rfl⟩ x hx; simpa [hP] using MulAction.orbitFinset_invariant j g hx
  · intro j x hx y hy; obtain ⟨g, hxy⟩ := MulAction.orbitFinset_transitive j hx hy
    exact ⟨φ g, ⟨g, rfl⟩, by simpa [hP] using hxy⟩
  · rintro s _ ⟨g, rfl⟩ i hi; simpa [hBact] using MulAction.orbitFinset_invariant s g hi
  · intro s i₁ hi₁ i₂ hi₂; obtain ⟨g, h12⟩ := MulAction.orbitFinset_transitive s hi₁ hi₂
    exact ⟨φ g, ⟨g, rfl⟩, by simpa [hBact] using h12⟩

end BurnsideOrbitMatrix

namespace IsOrbitMatrix

section SymmetricEquations

variable {P B S J : Type*} [Fintype P] [Fintype B] [Fintype S] [Fintype J]
  [DecidableEq P] [DecidableEq B]
  {blocks : B → Finset P} {P_orb : J → Finset P} {B_orb : S → Finset B} {O : Matrix S J ℕ}

/-- **Symmetric Orbit Matrix Equation (1) (row sum)**: for every block orbit `s : S`,
`∑ j : J, O s j = k`. -/
theorem sum_orbitEntry_row_eq_of_isBIBD (hO : IsOrbitMatrix blocks P_orb B_orb O)
    {v k l : ℕ} (hB : IsBIBD blocks v k l) (s : S) : ∑ j : J, O s j = k := by
  obtain ⟨i, hi⟩ := hO.2.2.2.1 s
  exact (hO.sum_orbitEntry_row_eq_card_block s hi).trans (hB.card_blocks i)

/-- **Symmetric Orbit Matrix Equation (1) (dual weighted column sum)**: for every point orbit
`j : J` in a symmetric `(v, k, l)`-BIBD (`Fintype.card B = v`),
`∑ s : S, O s j * (B_orb s).card = k * (P_orb j).card`. -/
theorem sum_orbitEntry_mul_card_blockOrbit_eq_of_isBIBD (hO : IsOrbitMatrix blocks P_orb B_orb O)
    {v k l : ℕ} (hB : IsBIBD blocks v k l) (hcard : Fintype.card B = v) (j : J) :
    ∑ s : S, O s j * (B_orb s).card = k * (P_orb j).card := by
  obtain ⟨x, hx⟩ := hO.1 j
  rw [hO.sum_orbitEntry_mul_card_blockOrbit_eq j hx, hB.card_pointPencil_eq_of_card_eq hcard x]

private lemma sum_card_inter_blockOrbit_eq_of_isBIBD [DecidableEq S]
    (hO : IsOrbitMatrix blocks P_orb B_orb O) {v k l : ℕ} (hB : IsBIBD blocks v k l)
    (hcard : Fintype.card B = v) (hkv : k < v) {s t : S} {i : B} (hi : i ∈ B_orb s) :
    ((∑ i' ∈ B_orb t, (blocks i ∩ blocks i').card : ℕ) : ℚ) =
      (l : ℚ) * ((B_orb t).card : ℚ) + if s = t then (k : ℚ) - (l : ℚ) else 0 := by
  by_cases hst : s = t
  · subst hst
    have heq : ∑ i' ∈ B_orb s, (blocks i ∩ blocks i').card = k + ((B_orb s).card - 1) * l := by
      rw [← Finset.add_sum_erase _ _ hi, Finset.inter_self, hB.card_blocks i,
        Finset.sum_congr rfl fun i' hi' ↦
          hB.card_inter_eq_of_card_eq hcard hkv (Finset.ne_of_mem_erase hi').symm,
        Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hi]
    rw [heq]; simp only [↓reduceIte]; push_cast [Nat.cast_sub (hO.card_blockOrbit_pos s)]; ring
  · have hdisj := hO.2.2.2.2.1 (Set.mem_univ s) (Set.mem_univ t) hst
    have heq : ∑ i' ∈ B_orb t, (blocks i ∩ blocks i').card = (B_orb t).card * l := by
      rw [Finset.sum_congr rfl fun i' hi' ↦ hB.card_inter_eq_of_card_eq hcard hkv fun heq ↦
        Finset.disjoint_left.mp hdisj hi (by subst heq; exact hi'), Finset.sum_const, smul_eq_mul]
    rw [heq]; simp only [hst, ↓reduceIte, add_zero]; push_cast; ring

/-- **Symmetric Orbit Matrix Equation (2) (cleared-denominator row inner product)**: in `ℚ`,
for any block orbits `s, t : S`,
`(∑ j : J, (O s j : ℚ) * (O t j : ℚ) / ((P_orb j).card : ℚ)) * ((B_orb t).card : ℚ) =
  (l : ℚ) * ((B_orb t).card : ℚ) + if s = t then (k : ℚ) - (l : ℚ) else 0`. -/
theorem sum_orbitEntry_mul_div_card_pointOrbit_mul_eq_of_isBIBD [DecidableEq S]
    (hO : IsOrbitMatrix blocks P_orb B_orb O) {v k l : ℕ} (hB : IsBIBD blocks v k l)
    (hcard : Fintype.card B = v) (hkv : k < v) (s t : S) :
    (∑ j : J, ((O s j : ℚ) * (O t j : ℚ)) / ((P_orb j).card : ℚ)) * ((B_orb t).card : ℚ) =
      (l : ℚ) * ((B_orb t).card : ℚ) + if s = t then (k : ℚ) - (l : ℚ) else 0 := by
  obtain ⟨i, hi⟩ := hO.2.2.2.1 s
  have hterm : ∀ j : J, ((O s j : ℚ) * (O t j : ℚ)) / ((P_orb j).card : ℚ) *
      ((B_orb t).card : ℚ) =
      ((∑ i' ∈ B_orb t, ((blocks i ∩ P_orb j) ∩ blocks i').card : ℕ) : ℚ) := fun j ↦ by
    have hPj : ((P_orb j).card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hO.card_pointOrbit_pos j).ne'
    have hq := congrArg (Nat.cast (R := ℚ)) (hO.sum_card_inter_blockOrbit_inter_pointOrbit s t j hi)
    simp only [Nat.cast_mul] at hq; rw [div_mul_eq_mul_div, div_eq_iff hPj]; exact hq.symm
  rw [Finset.sum_mul, Finset.sum_congr rfl fun j _ ↦ hterm j, ← Nat.cast_sum]
  have hdecomp : ∑ j : J, ∑ i' ∈ B_orb t, ((blocks i ∩ P_orb j) ∩ blocks i').card =
      ∑ i' ∈ B_orb t, (blocks i ∩ blocks i').card := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i' _ ↦ ?_
    have hpart : (blocks i ∩ blocks i') =
        Finset.univ.biUnion (fun j : J ↦ (blocks i ∩ P_orb j) ∩ blocks i') := by
      ext x; simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and]
      rcases Finset.mem_biUnion.mp (hO.2.2.1.symm ▸ Finset.mem_univ x) with ⟨j, _, hj⟩
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨j, ⟨h1, hj⟩, h2⟩, fun ⟨_, ⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
    conv_rhs => rw [hpart]
    exact (Finset.card_biUnion fun j₁ _ j₂ _ hne ↦
      (hO.2.1 (Set.mem_univ j₁) (Set.mem_univ j₂) hne).mono
        (Finset.inter_subset_left.trans Finset.inter_subset_right)
        (Finset.inter_subset_left.trans Finset.inter_subset_right)).symm
  rw [hdecomp]; exact hO.sum_card_inter_blockOrbit_eq_of_isBIBD hB hcard hkv hi

/-- **Symmetric Orbit Matrix Equation (2) (normalized row inner product)**: in `ℚ`,
for any block orbits `s, t : S`,
`∑ j : J, (O s j : ℚ) * (O t j : ℚ) / ((P_orb j).card : ℚ) =
  (l : ℚ) + if s = t then ((k : ℚ) - (l : ℚ)) / ((B_orb t).card : ℚ) else 0`. -/
theorem sum_orbitEntry_mul_div_card_pointOrbit_eq_of_isBIBD [DecidableEq S]
    (hO : IsOrbitMatrix blocks P_orb B_orb O) {v k l : ℕ} (hB : IsBIBD blocks v k l)
    (hcard : Fintype.card B = v) (hkv : k < v) (s t : S) :
    ∑ j : J, ((O s j : ℚ) * (O t j : ℚ)) / ((P_orb j).card : ℚ) =
      (l : ℚ) + if s = t then ((k : ℚ) - (l : ℚ)) / ((B_orb t).card : ℚ) else 0 := by
  have hBt : ((B_orb t).card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hO.card_blockOrbit_pos t).ne'
  refine mul_right_cancel₀ hBt ?_
  rw [hO.sum_orbitEntry_mul_div_card_pointOrbit_mul_eq_of_isBIBD hB hcard hkv s t, add_mul,
    mul_comm (l : ℚ)]
  congr 1; split_ifs with hst <;> simp [div_mul_cancel₀ _ hBt]

/-- Natural-subtraction form of Symmetric Orbit Matrix Equation (2) when `2 ≤ v` (so `l < k`). -/
theorem sum_orbitEntry_mul_div_card_pointOrbit_eq_sub_nat [DecidableEq S]
    (hO : IsOrbitMatrix blocks P_orb B_orb O) {v k l : ℕ} (hB : IsBIBD blocks v k l)
    (hcard : Fintype.card B = v) (hv : 2 ≤ v) (hkv : k < v) (s t : S) :
    ∑ j : J, ((O s j : ℚ) * (O t j : ℚ)) / ((P_orb j).card : ℚ) =
      (l : ℚ) + if s = t then (((k - l : ℕ) : ℚ)) / ((B_orb t).card : ℚ) else 0 := by
  rw [Nat.cast_sub (hB.lt_k_of_card_eq hcard hv hkv).le]
  exact hO.sum_orbitEntry_mul_div_card_pointOrbit_eq_of_isBIBD hB hcard hkv s t

private lemma sum_card_inter_pointOrbit_eq_of_isBIBD [DecidableEq J]
    (hO : IsOrbitMatrix blocks P_orb B_orb O) {v k l : ℕ} (hB : IsBIBD blocks v k l)
    (hcard : Fintype.card B = v) {j₁ j₂ : J} {x : P} (hx : x ∈ P_orb j₁) :
    ((∑ x' ∈ P_orb j₂, ((Finset.univ : Finset B).filter
        (fun b ↦ x ∈ blocks b ∧ x' ∈ blocks b)).card : ℕ) : ℚ) =
      (l : ℚ) * ((P_orb j₂).card : ℚ) + if j₁ = j₂ then (k : ℚ) - (l : ℚ) else 0 := by
  by_cases hj : j₁ = j₂
  · subst hj
    have hdiag : ((Finset.univ : Finset B).filter (fun b ↦ x ∈ blocks b ∧ x ∈ blocks b)).card =
        k := by
      rw [show (Finset.univ : Finset B).filter (fun b ↦ x ∈ blocks b ∧ x ∈ blocks b) =
        pointPencil blocks x by ext b; simp [and_self]]
      exact hB.card_pointPencil_eq_of_card_eq hcard x
    have heq : ∑ x' ∈ P_orb j₁,
        ((Finset.univ : Finset B).filter (fun b ↦ x ∈ blocks b ∧ x' ∈ blocks b)).card =
        k + ((P_orb j₁).card - 1) * l := by
      rw [← Finset.add_sum_erase _ _ hx, hdiag,
        Finset.sum_congr rfl fun x' hx' ↦ hB.card_filter_pair_eq (Finset.ne_of_mem_erase hx').symm,
        Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hx]
    rw [heq]; simp only [↓reduceIte]; push_cast [Nat.cast_sub (hO.card_pointOrbit_pos j₁)]; ring
  · have hdisj := hO.2.1 (Set.mem_univ j₁) (Set.mem_univ j₂) hj
    have heq : ∑ x' ∈ P_orb j₂,
        ((Finset.univ : Finset B).filter (fun b ↦ x ∈ blocks b ∧ x' ∈ blocks b)).card =
        (P_orb j₂).card * l := by
      rw [Finset.sum_congr rfl fun x' hx' ↦ hB.card_filter_pair_eq fun heq ↦
        Finset.disjoint_left.mp hdisj hx (by subst heq; exact hx'), Finset.sum_const, smul_eq_mul]
    rw [heq]; simp only [hj, ↓reduceIte, add_zero]; push_cast; ring

/-- **Dual Symmetric Orbit Matrix Equation (2) (weighted column inner product)**: in `ℚ`,
for any point orbits `j₁, j₂ : J`,
`∑ s : S, (O s j₁ : ℚ) * (O s j₂ : ℚ) * ((B_orb s).card : ℚ) / ((P_orb j₁).card : ℚ) =
  (l : ℚ) * ((P_orb j₂).card : ℚ) + if j₁ = j₂ then (k : ℚ) - (l : ℚ) else 0`. -/
theorem sum_orbitEntry_mul_mul_card_blockOrbit_div_eq_of_isBIBD [DecidableEq J]
    (hO : IsOrbitMatrix blocks P_orb B_orb O) {v k l : ℕ} (hB : IsBIBD blocks v k l)
    (hcard : Fintype.card B = v) (j₁ j₂ : J) :
    ∑ s : S, (O s j₁ : ℚ) * (O s j₂ : ℚ) * ((B_orb s).card : ℚ) / ((P_orb j₁).card : ℚ) =
      (l : ℚ) * ((P_orb j₂).card : ℚ) + if j₁ = j₂ then (k : ℚ) - (l : ℚ) else 0 := by
  obtain ⟨x, hx⟩ := hO.1 j₁
  have hPj₁ : ((P_orb j₁).card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hO.card_pointOrbit_pos j₁).ne'
  have hterm : ∀ s : S, O s j₁ * O s j₂ * (B_orb s).card =
      (∑ x' ∈ P_orb j₂, ((B_orb s).filter (fun b ↦ x ∈ blocks b ∧ x' ∈ blocks b)).card) *
        (P_orb j₁).card := fun s ↦ by
    have hswap : ∑ x' ∈ P_orb j₂,
        ((B_orb s).filter (fun b ↦ x ∈ blocks b ∧ x' ∈ blocks b)).card =
        ∑ b ∈ (B_orb s).filter (x ∈ blocks ·), (blocks b ∩ P_orb j₂).card := by
      simp only [Finset.card_filter]; rw [Finset.sum_comm, Finset.sum_filter]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases hx1 : x ∈ blocks b <;> simp [hx1, Finset.inter_comm]
    have hconst : ∑ b ∈ (B_orb s).filter (x ∈ blocks ·), (blocks b ∩ P_orb j₂).card =
        ((B_orb s).filter (x ∈ blocks ·)).card * O s j₂ := by
      rw [Finset.sum_congr rfl fun b hb ↦ hO.2.2.2.2.2.2.1 s j₂ b (Finset.mem_filter.mp hb).1,
        Finset.sum_const, smul_eq_mul]
    calc O s j₁ * O s j₂ * (B_orb s).card = (O s j₁ * (B_orb s).card) * O s j₂ := by ring
      _ = (((B_orb s).filter (x ∈ blocks ·)).card * (P_orb j₁).card) * O s j₂ := by
          rw [hO.2.2.2.2.2.2.2 s j₁ x hx]
      _ = _ := by rw [mul_right_comm, ← hconst, ← hswap]
  have hsum_nat : ∑ s : S, O s j₁ * O s j₂ * (B_orb s).card =
      (∑ x' ∈ P_orb j₂,
        ((Finset.univ : Finset B).filter (fun b ↦ x ∈ blocks b ∧ x' ∈ blocks b)).card) *
          (P_orb j₁).card := by
    rw [Finset.sum_congr rfl fun s _ ↦ hterm s, ← Finset.sum_mul]
    congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x' _ ↦ ?_
    have hpart : (Finset.univ : Finset B).filter (fun b ↦ x ∈ blocks b ∧ x' ∈ blocks b) =
        Finset.univ.biUnion
          (fun s : S ↦ (B_orb s).filter (fun b ↦ x ∈ blocks b ∧ x' ∈ blocks b)) := by
      ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      rcases Finset.mem_biUnion.mp (hO.2.2.2.2.2.1.symm ▸ Finset.mem_univ b) with ⟨s, _, hs⟩
      exact ⟨fun h ↦ ⟨s, hs, h⟩, fun ⟨_, _, h⟩ ↦ h⟩
    rw [hpart]
    exact (Finset.card_biUnion fun s₁ _ s₂ _ hne ↦
      (hO.2.2.2.2.1 (Set.mem_univ s₁) (Set.mem_univ s₂) hne).mono
        (Finset.filter_subset _ _) (Finset.filter_subset _ _)).symm
  rw [← Finset.sum_div, div_eq_iff hPj₁]
  have hq := congrArg (Nat.cast (R := ℚ)) hsum_nat
  simp only [Nat.cast_sum, Nat.cast_mul] at hq
  rw [hq, ← Nat.cast_sum, hO.sum_card_inter_pointOrbit_eq_of_isBIBD hB hcard hx]

/-- Normalized dual Symmetric Orbit Matrix Equation (2) (column inner product): in `ℚ`,
for any point orbits `j₁, j₂ : J`,
`∑ s : S, (O s j₁ : ℚ) * (O s j₂ : ℚ) * ((B_orb s).card : ℚ) /
    (((P_orb j₁).card : ℚ) * ((P_orb j₂).card : ℚ)) =
  (l : ℚ) + if j₁ = j₂ then ((k : ℚ) - (l : ℚ)) / ((P_orb j₁).card : ℚ) else 0`. -/
theorem sum_orbitEntry_mul_mul_card_blockOrbit_div_prod_eq_of_isBIBD [DecidableEq J]
    (hO : IsOrbitMatrix blocks P_orb B_orb O) {v k l : ℕ} (hB : IsBIBD blocks v k l)
    (hcard : Fintype.card B = v) (j₁ j₂ : J) :
    ∑ s : S, (O s j₁ : ℚ) * (O s j₂ : ℚ) * ((B_orb s).card : ℚ) /
        (((P_orb j₁).card : ℚ) * ((P_orb j₂).card : ℚ)) =
      (l : ℚ) + if j₁ = j₂ then ((k : ℚ) - (l : ℚ)) / ((P_orb j₁).card : ℚ) else 0 := by
  have hPj₂ : ((P_orb j₂).card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hO.card_pointOrbit_pos j₂).ne'
  have hrewrite :
      ∑ s : S, (O s j₁ : ℚ) * (O s j₂ : ℚ) * ((B_orb s).card : ℚ) /
          (((P_orb j₁).card : ℚ) * ((P_orb j₂).card : ℚ)) =
        (∑ s : S, (O s j₁ : ℚ) * (O s j₂ : ℚ) * ((B_orb s).card : ℚ) / ((P_orb j₁).card : ℚ)) /
          ((P_orb j₂).card : ℚ) := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun s _ ↦ (div_div _ _ _).symm
  rw [hrewrite, hO.sum_orbitEntry_mul_mul_card_blockOrbit_div_eq_of_isBIBD hB hcard j₁ j₂,
    div_eq_iff hPj₂, add_mul, mul_comm (l : ℚ)]
  congr 1; split_ifs with hj
  · subst hj; rw [div_mul_cancel₀ _ hPj₂]
  · simp

end SymmetricEquations

end IsOrbitMatrix

section OrderTwoInvolutions

variable {P B : Type*} [Fintype P] [Fintype B] {blocks : B → Finset P} {v k l : ℕ}

private lemma two_le_v_of_aut_ne_one (hB : IsBIBD blocks v k l) (hcard : Fintype.card B = v)
    {g : Aut blocks} (hg_ne : g ≠ 1) : 2 ≤ v := by
  by_contra hv; have hv1 : v ≤ 1 := by omega
  have _ := Fintype.card_le_one_iff_subsingleton.mp (hB.card_points.symm ▸ hv1)
  have _ := Fintype.card_le_one_iff_subsingleton.mp (hcard.symm ▸ hv1)
  exact hg_ne (Configuration.Collineation.ext (Equiv.ext fun _ ↦ Subsingleton.elim _ _)
    (Equiv.ext fun _ ↦ Line.ext (Subsingleton.elim _ _)))

/-- For any involution `g : Aut blocks` (`g ^ 2 = 1`) of a symmetric `(v, k, l)`-BIBD (`k < v`),
the point-orbit count of `⟨g.pointEquiv⟩` equals the block-orbit count of `⟨Aut.blockEquiv g⟩`. -/
theorem IsBIBD.card_orbits_point_eq_block_of_sq_eq_one (hB : IsBIBD blocks v k l)
    (hcard : Fintype.card B = v) (hkv : k < v) {g : Aut blocks} (hg2 : g ^ 2 = 1)
    [Fintype (Quotient (MulAction.orbitRel (Subgroup.zpowers g.pointEquiv) P))]
    [Fintype (Quotient (MulAction.orbitRel (Subgroup.zpowers (Aut.blockEquiv g)) B))] :
    Fintype.card (Quotient (MulAction.orbitRel (Subgroup.zpowers g.pointEquiv) P)) =
      Fintype.card (Quotient (MulAction.orbitRel (Subgroup.zpowers (Aut.blockEquiv g)) B)) := by
  refine Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) ?_
  rw [← Nat.card_eq_fintype_card
      (α := Quotient (MulAction.orbitRel (Subgroup.zpowers g.pointEquiv) P)),
    ← Nat.card_eq_fintype_card
      (α := Quotient (MulAction.orbitRel (Subgroup.zpowers (Aut.blockEquiv g)) B)),
    MulAction.two_mul_natCard_orbits_zpowers_eq g.pointEquiv (by
      simpa [map_pow, Equiv.Perm.one_def] using congrArg (autToPointPerm blocks) hg2),
    MulAction.two_mul_natCard_orbits_zpowers_eq (Aut.blockEquiv g) (by
      simpa [map_pow, Equiv.Perm.one_def] using congrArg (autToBlockPerm blocks) hg2),
    hB.card_points, hcard, hB.natCard_fixedPoints_pointEquiv_eq_blockEquiv hcard hkv g]

/-- Twice the number of `⟨g.pointEquiv⟩`-orbits equals `v + f`, where
`f = Fintype.card {p : P // g.pointEquiv p = p}`. -/
theorem IsBIBD.two_mul_card_orbits_eq_add_fixedPoints_of_sq_eq_one [DecidableEq P]
    (hB : IsBIBD blocks v k l) {g : Aut blocks} (hg2 : g ^ 2 = 1)
    [Fintype (Quotient (MulAction.orbitRel (Subgroup.zpowers g.pointEquiv) P))] :
    2 * Fintype.card (Quotient (MulAction.orbitRel (Subgroup.zpowers g.pointEquiv) P)) =
      v + Fintype.card {p : P // g.pointEquiv p = p} := by
  rw [MulAction.two_mul_card_orbits_zpowers_eq g.pointEquiv (by
    simpa [map_pow, Equiv.Perm.one_def] using congrArg (autToPointPerm blocks) hg2), hB.card_points]

/-- Division form of the involution orbit-count formula: `#(Orbits) = (v + f) / 2`. -/
theorem IsBIBD.card_orbits_eq_add_fixedPoints_div_two_of_sq_eq_one [DecidableEq P]
    (hB : IsBIBD blocks v k l) {g : Aut blocks} (hg2 : g ^ 2 = 1)
    [Fintype (Quotient (MulAction.orbitRel (Subgroup.zpowers g.pointEquiv) P))] :
    Fintype.card (Quotient (MulAction.orbitRel (Subgroup.zpowers g.pointEquiv) P)) =
      (v + Fintype.card {p : P // g.pointEquiv p = p}) / 2 := by
  rw [← hB.two_mul_card_orbits_eq_add_fixedPoints_of_sq_eq_one hg2, Nat.mul_div_right _ (by decide)]

/-- `Nat.card` form of the involution orbit-count equality for symmetric `(v, k, l)`-BIBDs. -/
theorem IsBIBD.natCard_orbits_point_eq_block_of_sq_eq_one (hB : IsBIBD blocks v k l)
    (hcard : Fintype.card B = v) (hkv : k < v) {g : Aut blocks} (hg2 : g ^ 2 = 1) :
    Nat.card (Quotient (MulAction.orbitRel (Subgroup.zpowers g.pointEquiv) P)) =
      Nat.card (Quotient (MulAction.orbitRel (Subgroup.zpowers (Aut.blockEquiv g)) B)) := by
  classical
  let _ : Fintype (Quotient (MulAction.orbitRel (Subgroup.zpowers g.pointEquiv) P)) :=
    Fintype.ofFinite _
  let _ : Fintype (Quotient (MulAction.orbitRel (Subgroup.zpowers (Aut.blockEquiv g)) B)) :=
    Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact hB.card_orbits_point_eq_block_of_sq_eq_one hcard hkv hg2

/-- **Involution parity congruence**: `Even v ↔ Even (Fintype.card {p : P // g.pointEquiv p = p})`.
-/
theorem IsBIBD.even_v_iff_even_card_fixedPoints_of_sq_eq_one [DecidableEq P]
    (hB : IsBIBD blocks v k l) {g : Aut blocks} (hg2 : g ^ 2 = 1) :
    Even v ↔ Even (Fintype.card {p : P // g.pointEquiv p = p}) := by
  simpa [hB.card_points] using MulAction.even_card_iff_even_card_fixedPoints g.pointEquiv (by
    simpa [map_pow, Equiv.Perm.one_def] using congrArg (autToPointPerm blocks) hg2)

/-- Modular parity congruence `f % 2 = v % 2` for an involution `g` (`g ^ 2 = 1`). -/
theorem IsBIBD.card_fixedPoints_mod_two_eq_of_sq_eq_one [DecidableEq P]
    (hB : IsBIBD blocks v k l) {g : Aut blocks} (hg2 : g ^ 2 = 1) :
    Fintype.card {p : P // g.pointEquiv p = p} % 2 = v % 2 := by
  have hiff := hB.even_v_iff_even_card_fixedPoints_of_sq_eq_one hg2
  rw [Nat.even_iff, Nat.even_iff] at hiff; omega

/-- **Order-2 fixed-point upper bound**: for any nontrivial involution `g : Aut blocks`
(`g ^ 2 = 1`, `g ≠ 1`) of a symmetric `(v, k, l)`-BIBD (`Fintype.card B = v`, `k < v`),
`f + 2 * (k - l) ≤ v`. -/
theorem IsBIBD.card_fixedPoints_add_two_mul_sub_le_of_sq_eq_one [DecidableEq P]
    (hB : IsBIBD blocks v k l) (hcard : Fintype.card B = v) (hkv : k < v)
    {g : Aut blocks} (hg2 : g ^ 2 = 1) (hg_ne : g ≠ 1) :
    Fintype.card {p : P // g.pointEquiv p = p} + 2 * (k - l) ≤ v := by
  have hblk_ne1 : Aut.blockEquiv g ≠ 1 := fun h1 ↦
    hg_ne (hB.autToBlockPerm_injective hkv (by simpa [autToBlockPerm_apply] using h1))
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : B, Aut.blockEquiv g b₀ ≠ b₀ := by
    by_contra hall; push Not at hall; exact hblk_ne1 (Equiv.ext hall)
  let b₁ := Aut.blockEquiv g b₀
  have hinv_b : Aut.blockEquiv g b₁ = b₀ := by
    simpa [b₁, sq] using Equiv.Perm.ext_iff.mp (congrArg Aut.blockEquiv hg2) b₀
  let Fix : Finset P := Finset.univ.filter (fun p : P ↦ g.pointEquiv p = p)
  let D₀ : Finset P := blocks b₀ \ blocks b₁; let D₁ : Finset P := blocks b₁ \ blocks b₀
  have hinter := hB.card_inter_eq_of_card_eq hcard hkv hb₀.symm
  have hs0 := Finset.card_sdiff_add_card_inter (blocks b₀) (blocks b₁)
  have hs1 := Finset.card_sdiff_add_card_inter (blocks b₁) (blocks b₀)
  rw [hinter, hB.card_blocks b₀] at hs0; rw [Finset.inter_comm, hinter, hB.card_blocks b₁] at hs1
  change D₀.card + l = k at hs0; change D₁.card + l = k at hs1
  have hdisj_D : Disjoint D₀ D₁ := Finset.disjoint_left.mpr fun _ h₀ h₁ ↦
    (Finset.mem_sdiff.mp h₀).2 (Finset.mem_sdiff.mp h₁).1
  have hdisj_FD₀ : Disjoint Fix D₀ := Finset.disjoint_left.mpr fun p hpF hpD ↦ by
    have hmb := (Aut.mem_blocks_iff g p b₀).mpr (Finset.mem_sdiff.mp hpD).1
    rw [(Finset.mem_filter.mp hpF).2] at hmb; exact (Finset.mem_sdiff.mp hpD).2 hmb
  have hdisj_FD₁ : Disjoint Fix D₁ := Finset.disjoint_left.mpr fun p hpF hpD ↦ by
    have hm1 := (Aut.mem_blocks_iff g p b₁).mpr (Finset.mem_sdiff.mp hpD).1
    rw [hinv_b, (Finset.mem_filter.mp hpF).2] at hm1; exact (Finset.mem_sdiff.mp hpD).2 hm1
  have hle : (Fix ∪ (D₀ ∪ D₁)).card ≤ (Finset.univ : Finset P).card := Finset.card_le_univ _
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hdisj_FD₀, hdisj_FD₁⟩),
    Finset.card_union_of_disjoint hdisj_D, ← Fintype.card_subtype, Finset.card_univ,
    hB.card_points] at hle; omega

/-- Subtracted form of the order-2 fixed-point bound: `f ≤ v - 2 * (k - l)`. -/
theorem IsBIBD.card_fixedPoints_le_sub_two_mul_of_sq_eq_one [DecidableEq P]
    (hB : IsBIBD blocks v k l) (hcard : Fintype.card B = v) (hkv : k < v)
    {g : Aut blocks} (hg2 : g ^ 2 = 1) (hg_ne : g ≠ 1) :
    Fintype.card {p : P // g.pointEquiv p = p} ≤ v - 2 * (k - l) := by
  have := hB.card_fixedPoints_add_two_mul_sub_le_of_sq_eq_one hcard hkv hg2 hg_ne; omega

private lemma card_filter_fixed_mod_two_of_involution {α : Type*} [DecidableEq α]
    (σ : Equiv.Perm α) (hσ : σ ^ 2 = 1) (A : Finset α) (hA : ∀ x ∈ A, σ x ∈ A) :
    (A.filter (fun x ↦ σ x = x)).card % 2 = A.card % 2 := by
  let S := A.filter (fun x ↦ σ x ≠ x)
  have hS_inv : ∀ x ∈ S, σ x ∈ S := fun x hx ↦ by
    rw [Finset.mem_filter] at hx ⊢; exact ⟨hA x hx.1, fun heq ↦ hx.2 (σ.injective heq)⟩
  have hS_inv' : ∀ x ∈ S, σ⁻¹ x ∈ S := fun x hx ↦ by
    have h2 : σ⁻¹ x = σ x := by
      simpa using Equiv.Perm.ext_iff.mp (inv_eq_of_mul_eq_one_left (sq σ ▸ hσ)) x
    exact h2 ▸ hS_inv x hx
  let σS : Equiv.Perm S := ⟨fun x ↦ ⟨σ x.1, hS_inv x.1 x.2⟩, fun x ↦ ⟨σ⁻¹ x.1, hS_inv' x.1 x.2⟩,
    fun x ↦ Subtype.ext (σ.symm_apply_apply x.1), fun x ↦ Subtype.ext (σ.apply_symm_apply x.1)⟩
  have hfix0 : Fintype.card {x : S // σS x = x} = 0 := Fintype.card_eq_zero_iff.mpr
    ⟨fun ⟨x, hx⟩ ↦ (Finset.mem_filter.mp x.2).2 (congrArg Subtype.val hx)⟩
  have hevenS : Even S.card := by
    rw [← Fintype.card_coe S]
    exact (MulAction.even_card_iff_even_card_fixedPoints σS (Equiv.ext fun x ↦ Subtype.ext <| by
      simpa [σS, sq] using Equiv.Perm.ext_iff.mp hσ x.1)).mpr (hfix0 ▸ Even.zero)
  have hsplit := Finset.card_filter_add_card_filter_not (s := A) (p := fun x ↦ σ x = x)
  change (A.filter (fun x ↦ σ x = x)).card + S.card = A.card at hsplit
  obtain ⟨m, hm⟩ := hevenS; omega

/-- **Mod-2 fixed-point congruence on a fixed block**: if `b : B` is fixed by an involution
`g : Aut blocks` (`g ^ 2 = 1`, `Aut.blockEquiv g b = b`), then the number of fixed points on
`blocks b` is congruent to `k` modulo `2`. -/
theorem IsBIBD.card_inter_fixedPoints_mod_two_of_fixed_block [DecidableEq P]
    (hB : IsBIBD blocks v k l) {g : Aut blocks} (hg2 : g ^ 2 = 1) {b : B}
    (hb : Aut.blockEquiv g b = b) :
    ((blocks b).filter (fun p ↦ g.pointEquiv p = p)).card % 2 = k % 2 := by
  have hp2 : g.pointEquiv ^ 2 = 1 := by
    simpa [map_pow, Equiv.Perm.one_def] using congrArg (autToPointPerm blocks) hg2
  rw [card_filter_fixed_mod_two_of_involution g.pointEquiv hp2 (blocks b) fun p hp ↦ by
    have hm := (Aut.mem_blocks_iff g p b).mpr hp; rwa [hb] at hm, hB.card_blocks b]

/-- Even-parity equivalence form of `card_inter_fixedPoints_mod_two_of_fixed_block`. -/
theorem IsBIBD.even_card_inter_fixedPoints_iff_of_fixed_block [DecidableEq P]
    (hB : IsBIBD blocks v k l) {g : Aut blocks} (hg2 : g ^ 2 = 1) {b : B}
    (hb : Aut.blockEquiv g b = b) :
    Even ((blocks b).filter (fun p ↦ g.pointEquiv p = p)).card ↔ Even k := by
  have h := hB.card_inter_fixedPoints_mod_two_of_fixed_block hg2 hb
  rw [Nat.even_iff, Nat.even_iff]; omega

/-- **Mod-2 fixed-point congruence on a swapped block pair**: if `b : B` is NOT fixed by an
involution `g : Aut blocks` (`g ^ 2 = 1`) of a symmetric `(v, k, l)`-BIBD (`k < v`), then the
number of fixed points in `blocks b ∩ blocks (Aut.blockEquiv g b)` is congruent to `l` modulo `2`.
-/
theorem IsBIBD.card_inter_block_image_fixedPoints_mod_two [DecidableEq P]
    (hB : IsBIBD blocks v k l) (hcard : Fintype.card B = v) (hkv : k < v)
    {g : Aut blocks} (hg2 : g ^ 2 = 1) {b : B} (hb : Aut.blockEquiv g b ≠ b) :
    ((blocks b ∩ blocks (Aut.blockEquiv g b)).filter (fun p ↦ g.pointEquiv p = p)).card % 2 =
      l % 2 := by
  have hp2 : g.pointEquiv ^ 2 = 1 := by
    simpa [map_pow, Equiv.Perm.one_def] using congrArg (autToPointPerm blocks) hg2
  have hinv_b : Aut.blockEquiv g (Aut.blockEquiv g b) = b := by
    simpa [sq] using Equiv.Perm.ext_iff.mp (congrArg Aut.blockEquiv hg2) b
  have hinv : ∀ p ∈ blocks b ∩ blocks (Aut.blockEquiv g b),
      g.pointEquiv p ∈ blocks b ∩ blocks (Aut.blockEquiv g b) := fun p hp ↦ by
    rw [Finset.mem_inter] at hp ⊢
    exact ⟨by have hm := (Aut.mem_blocks_iff g p (Aut.blockEquiv g b)).mpr hp.2
              rwa [hinv_b] at hm, (Aut.mem_blocks_iff g p b).mpr hp.1⟩
  rw [card_filter_fixed_mod_two_of_involution g.pointEquiv hp2 _ hinv,
    hB.card_inter_eq_of_card_eq hcard hkv hb.symm]

/-- **Impossibility of a unique fixed point when `Even l`**: for any nontrivial involution
`g : Aut blocks` (`g ^ 2 = 1`, `g ≠ 1`) of a symmetric `(v, k, l)`-BIBD (`Fintype.card B = v`,
`k < v`) with `Even l`, `g` cannot fix exactly `1` point. -/
theorem IsBIBD.card_fixedPoints_ne_one_of_even_l [DecidableEq P] (hB : IsBIBD blocks v k l)
    (hcard : Fintype.card B = v) (hkv : k < v) {g : Aut blocks} (hg2 : g ^ 2 = 1)
    (hg_ne : g ≠ 1) (hl_even : Even l) : Fintype.card {p : P // g.pointEquiv p = p} ≠ 1 := by
  classical
  intro hf1
  have hk2 : 2 ≤ k := hB.two_le_k_of_two_le (two_le_v_of_aut_ne_one hB hcard hg_ne)
  obtain ⟨p₀, hp₀uniq⟩ := Fintype.card_eq_one_iff.mp hf1
  have hfix_b_card : Fintype.card {b : B // Aut.blockEquiv g b = b} = 1 :=
    (hB.card_fixedPoints_pointEquiv_eq_blockEquiv hcard hkv g).symm.trans hf1
  have hle_fix : (pointPencil blocks p₀.1).card ≤
      Fintype.card {b : B // Aut.blockEquiv g b = b} := by
    rw [Fintype.card_subtype]; refine Finset.card_le_card fun b hb ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ b, by
        by_contra hne
        have hmod := hB.card_inter_block_image_fixedPoints_mod_two hcard hkv hg2 hne
        have hle : ((blocks b ∩ blocks (Aut.blockEquiv g b)).filter
            (fun p ↦ g.pointEquiv p = p)).card = 1 :=
          Finset.card_eq_one.mpr ⟨p₀.1, Finset.eq_singleton_iff_unique_mem.mpr
            ⟨by rw [Finset.mem_filter, Finset.mem_inter]
                have hp₀b : p₀.1 ∈ blocks b := (mem_pointPencil blocks).mp hb
                have hm := (Aut.mem_blocks_iff g p₀.1 b).mpr hp₀b
                rw [p₀.2] at hm; exact ⟨⟨hp₀b, hm⟩, p₀.2⟩,
             fun q hq ↦ congrArg Subtype.val (hp₀uniq ⟨q, (Finset.mem_filter.mp hq).2⟩)⟩⟩
        rw [hle] at hmod; rw [Nat.even_iff] at hl_even; omega⟩
  rw [hB.card_pointPencil_eq_of_card_eq hcard p₀.1, hfix_b_card] at hle_fix; omega

end OrderTwoInvolutions

end BlockIncidence

namespace Finset

section SymmetricBIBDInvolutions

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Lander's Fixed-Point Theorem** for `Finset.IsSymmetricBIBD`: any permutation
`g : Equiv.Perm V` preserving `B` fixes equally many points of `V` and blocks of `B`. -/
theorem IsSymmetricBIBD.card_fixedPoints_eq {v k l : ℕ} {B : Finset (Finset V)}
    (hB : B.IsSymmetricBIBD v k l) (hkv : k < v) (g : Equiv.Perm V)
    (hg : ∀ β ∈ B, β.map g.toEmbedding ∈ B) :
    Fintype.card {p : V // g p = p} = Fintype.card {b : B // b.1.map g.toEmbedding = b.1} :=
  ((Finset.isBIBD_iff_blockIncidence.mp hB.isBIBD).card_fixedPoints_pointEquiv_eq_blockEquiv
      ((Fintype.card_coe B).trans hB.card_blocks) hkv (autOfPointPerm B g hg)).trans <|
    Fintype.card_congr <| Equiv.subtypeEquivRight fun b ↦ by
      rw [Subtype.ext_iff, coe_blockEquiv_autOfPointPerm]

/-- `Finset.image` form of Lander's Fixed-Point Theorem for `Finset.IsSymmetricBIBD`. -/
theorem IsSymmetricBIBD.card_fixedPoints_image_eq {v k l : ℕ}
    {B : Finset (Finset V)} (hB : B.IsSymmetricBIBD v k l) (hkv : k < v) (g : Equiv.Perm V)
    (hg : ∀ β ∈ B, β.image g ∈ B) :
    Fintype.card {p : V // g p = p} = Fintype.card {b : B // b.1.image g = b.1} := by
  rw [hB.card_fixedPoints_eq hkv g fun β hβ ↦ by simpa [Finset.map_eq_image] using hg β hβ]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun b ↦ by simp [Finset.map_eq_image])

/-- **Burnside orbit-count equality** for `Finset.IsSymmetricBIBD`: for any subgroup
`G : Subgroup (Equiv.Perm V)` preserving `B`, the point-orbit count equals the block-orbit count
under the induced action `Finset.stabilizerToAutHom`. -/
theorem IsSymmetricBIBD.card_quotient_orbitRel_eq {v k l : ℕ}
    {B : Finset (Finset V)} (hB : B.IsSymmetricBIBD v k l) (hkv : k < v)
    (G : Subgroup (Equiv.Perm V)) (hG : G ≤ MulAction.stabilizer (Equiv.Perm V) B)
    [Fintype (Quotient (MulAction.orbitRel G V))]
    [Fintype (Quotient (MulAction.orbitRel
      (((G.subgroupOf (MulAction.stabilizer (Equiv.Perm V) B)).map (stabilizerToAutHom B)).map
        (BlockIncidence.autToBlockPerm (fun b : B ↦ b.1))) B))] :
    Fintype.card (Quotient (MulAction.orbitRel G V)) =
      Fintype.card (Quotient (MulAction.orbitRel
        (((G.subgroupOf (MulAction.stabilizer (Equiv.Perm V) B)).map (stabilizerToAutHom B)).map
          (BlockIncidence.autToBlockPerm (fun b : B ↦ b.1))) B)) := by
  classical
  let GA : Subgroup (BlockIncidence.Aut (fun b : B ↦ b.1)) :=
    (G.subgroupOf (MulAction.stabilizer (Equiv.Perm V) B)).map (stabilizerToAutHom B)
  have heqGP : GA.map (BlockIncidence.autToPointPerm (fun b : B ↦ b.1)) = G := by
    ext σ; simp only [GA, Subgroup.mem_map, Subgroup.mem_subgroupOf]
    exact ⟨by rintro ⟨_, ⟨⟨g, hg_mem, rfl⟩, rfl⟩⟩; simpa using hg_mem,
      fun hσ ↦ ⟨stabilizerToAutHom B ⟨σ, hG hσ⟩, ⟨⟨σ, hG hσ⟩, hσ, rfl⟩, rfl⟩⟩
  let _ : Fintype (Quotient (MulAction.orbitRel
      (GA.map (BlockIncidence.autToPointPerm (fun b : B ↦ b.1))) V)) := Fintype.ofFinite _
  exact (Fintype.card_congr (Quotient.congr (Equiv.refl V) fun x y ↦ by
    change (∃ g : G, g.1 • y = x) ↔
      ∃ g : GA.map (BlockIncidence.autToPointPerm (fun b : B ↦ b.1)), g.1 • y = x
    simp [heqGP])).trans <|
    ((Finset.isBIBD_iff_blockIncidence.mp hB.isBIBD).card_quotient_orbitRel_subgroup_eq
      ((Fintype.card_coe B).trans hB.card_blocks) hkv GA).trans (Fintype.card_congr (Equiv.refl _))

private lemma autOfPointPerm_sq_eq_one {V : Type*} (B : Finset (Finset V)) {g : Equiv.Perm V}
    (hg : ∀ β ∈ B, β.map g.toEmbedding ∈ B) (hg2 : g ^ 2 = 1) :
    autOfPointPerm B g hg ^ 2 = 1 := by
  rw [← autOfPointPerm_pow B g hg 2 fun β hβ ↦ by
    rwa [show β.map (g ^ 2).toEmbedding = β by
      rw [hg2]; ext x; simp [Finset.mem_map_equiv, ← Equiv.Perm.inv_def]],
    autOfPointPerm_eq_one_iff]; exact hg2

/-- **Order-2 fixed-point bound** for `Finset.IsSymmetricBIBD`: if `g : Equiv.Perm V` preserves
`B`, `g ^ 2 = 1`, and `g ≠ 1`, then `f + 2 * (k - l) ≤ v`. -/
theorem IsSymmetricBIBD.card_fixedPoints_add_two_mul_sub_le {v k l : ℕ} {B : Finset (Finset V)}
    (hB : B.IsSymmetricBIBD v k l) (hkv : k < v) {g : Equiv.Perm V}
    (hg : ∀ β ∈ B, β.map g.toEmbedding ∈ B) (hg2 : g ^ 2 = 1) (hg_ne : g ≠ 1) :
    Fintype.card {p : V // g p = p} + 2 * (k - l) ≤ v :=
  (Finset.isBIBD_iff_blockIncidence.mp hB.isBIBD).card_fixedPoints_add_two_mul_sub_le_of_sq_eq_one
    ((Fintype.card_coe B).trans hB.card_blocks) hkv (autOfPointPerm_sq_eq_one B hg hg2)
    (mt (autOfPointPerm_eq_one_iff B g hg).mp hg_ne)

/-- **Parity congruence** for an involution `g : Equiv.Perm V` on `V`:
`Even v ↔ Even (Fintype.card {p : V // g p = p})`. -/
theorem IsSymmetricBIBD.even_v_iff_even_card_fixedPoints {v k l : ℕ} {B : Finset (Finset V)}
    (hB : B.IsSymmetricBIBD v k l) {g : Equiv.Perm V} (hg2 : g ^ 2 = 1) :
    Even v ↔ Even (Fintype.card {p : V // g p = p}) := by
  rw [← hB.isBIBD.card_ground]; exact MulAction.even_card_iff_even_card_fixedPoints g hg2

/-- **Impossibility of a unique fixed point when `Even l`** for `Finset.IsSymmetricBIBD`:
if `g : Equiv.Perm V` preserves `B`, `g ^ 2 = 1`, `g ≠ 1`, and `Even l`, then `f ≠ 1`. -/
theorem IsSymmetricBIBD.card_fixedPoints_ne_one_of_even_l {v k l : ℕ} {B : Finset (Finset V)}
    (hB : B.IsSymmetricBIBD v k l) (hkv : k < v) {g : Equiv.Perm V}
    (hg : ∀ β ∈ B, β.map g.toEmbedding ∈ B) (hg2 : g ^ 2 = 1) (hg_ne : g ≠ 1)
    (hl_even : Even l) : Fintype.card {p : V // g p = p} ≠ 1 :=
  (Finset.isBIBD_iff_blockIncidence.mp hB.isBIBD).card_fixedPoints_ne_one_of_even_l
    ((Fintype.card_coe B).trans hB.card_blocks) hkv (autOfPointPerm_sq_eq_one B hg hg2)
    (mt (autOfPointPerm_eq_one_iff B g hg).mp hg_ne) hl_even

end SymmetricBIBDInvolutions

end Finset

namespace BlockIncidence

section Witnesses

/-- `BlockIncidence.completeTripleBlocksFin4` is a symmetric `(4, 3, 2)`-BIBD on `Fin 4`. -/
theorem isBIBD_completeTripleBlocksFin4 :
    IsBIBD completeTripleBlocksFin4 4 3 2 ∧ Fintype.card (Fin 4) = 4 := by
  refine ⟨isBIBD_iff.mpr ⟨Fintype.card_fin 4, by decide,
    fun b ↦ by fin_cases b <;> simp [completeTripleBlocksFin4_def],
    fun T hT ↦ by obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hT; revert x y hxy; decide⟩,
    Fintype.card_fin 4⟩

/-- Explicit order-2 automorphism `(2 3)` of `completeTripleBlocksFin4`. -/
def completeTripleSwapAut : Aut completeTripleBlocksFin4 :=
  Aut.mkOfEquivs (Equiv.swap (2 : Fin 4) 3) (Equiv.swap (2 : Fin 4) 3) fun x b ↦ by
    fin_cases x <;> fin_cases b <;> decide

/-- `completeTripleSwapAut` satisfies `g ^ 2 = 1` and `g ≠ 1`. -/
theorem completeTripleSwapAut_involution :
    completeTripleSwapAut ^ 2 = 1 ∧ completeTripleSwapAut ≠ 1 :=
  ⟨Configuration.Collineation.ext (Equiv.ext fun p ↦ by fin_cases p <;> decide)
      (Equiv.ext fun x ↦ Line.ext <| by rcases x with ⟨i⟩; fin_cases i <;> decide),
    fun h1 ↦ by
      have h0 := Equiv.Perm.ext_iff.mp
        (congrArg (fun a : Aut completeTripleBlocksFin4 ↦ a.pointEquiv) h1) 2
      revert h0; decide⟩

/-- Positive `[Nontrivial]` witness on `Fin 4` (`v = 4, k = 3, l = 2`): Lander fixed-point
equality `2 = 2`, Burnside orbit count `2 * 3 = 4 + 2`, sharp order-2 bound `2 + 2 * (3 - 2) = 4`,
and Symmetric Orbit Matrix Equations (1) & (2) for `completeTripleOrbitMatrixFin4`. -/
theorem completeTripleFin4_symmetricOrbit_witness :
    Fintype.card {p : Fin 4 // completeTripleSwapAut.pointEquiv p = p} = 2 ∧
      Fintype.card {b : Fin 4 // Aut.blockEquiv completeTripleSwapAut b = b} = 2 ∧
      2 * Nat.card (Quotient (MulAction.orbitRel
        (Subgroup.zpowers completeTripleSwapAut.pointEquiv) (Fin 4))) = 4 + 2 ∧
      (∀ s : Fin 2 ⊕ Fin 1, ∑ j : Fin 2 ⊕ Fin 1, completeTripleOrbitMatrixFin4 s j = 3) ∧
      (∀ s t : Fin 2 ⊕ Fin 1,
        ∑ j : Fin 2 ⊕ Fin 1,
          ((completeTripleOrbitMatrixFin4 s j : ℚ) *
            (completeTripleOrbitMatrixFin4 t j : ℚ)) /
            ((completeTripleOrbitsFin4 j).card : ℚ) =
          (2 : ℚ) + if s = t then ((3 : ℚ) - (2 : ℚ)) / ((completeTripleOrbitsFin4 t).card : ℚ)
            else 0) := by
  have hB := isBIBD_completeTripleBlocksFin4.1; have hcard := Fintype.card_fin 4
  have hfixP : Fintype.card {p : Fin 4 // completeTripleSwapAut.pointEquiv p = p} = 2 := by
    rw [Fintype.card_subtype]; decide
  have h2m := MulAction.two_mul_natCard_orbits_zpowers_eq completeTripleSwapAut.pointEquiv (by
    simpa [map_pow, Equiv.Perm.one_def] using
      congrArg (autToPointPerm completeTripleBlocksFin4) completeTripleSwapAut_involution.1)
  rw [hcard, Nat.card_eq_fintype_card
    (α := {p : Fin 4 // completeTripleSwapAut.pointEquiv p = p}), hfixP] at h2m
  exact ⟨hfixP, (hB.card_fixedPoints_pointEquiv_eq_blockEquiv hcard (by decide)
    completeTripleSwapAut).symm.trans hfixP, h2m,
    fun s ↦ isOrbitMatrix_completeTripleFin4.1.sum_orbitEntry_row_eq_of_isBIBD hB s,
    fun s t ↦ isOrbitMatrix_completeTripleFin4.1.sum_orbitEntry_mul_div_card_pointOrbit_eq_of_isBIBD
      hB hcard (by decide) s t⟩

/-- Explicit involution `(1 2)(3 6)` on `ZMod 7` preserving the Fano plane
`paleySevenDiffSet.differenceSetDevelopment` (`v = 7, k = 3, l = 1`) and fixing `{0, 4, 5}`. -/
def fanoZMod7Inv : Equiv.Perm (ZMod 7) :=
  Equiv.swap (1 : ZMod 7) 2 * Equiv.swap (3 : ZMod 7) 6

/-- `fanoZMod7Inv` is a nontrivial involution preserving
`paleySevenDiffSet.differenceSetDevelopment` with `3` fixed points (`3 + 2 * (3 - 1) = 7`). -/
theorem fanoZMod7Inv_symmetricBIBD_witness :
    fanoZMod7Inv ^ 2 = 1 ∧ fanoZMod7Inv ≠ 1 ∧
      (∀ β ∈ (Finset.paleySevenDiffSet).differenceSetDevelopment,
        β.map fanoZMod7Inv.toEmbedding ∈ (Finset.paleySevenDiffSet).differenceSetDevelopment) ∧
      Fintype.card {p : ZMod 7 // fanoZMod7Inv p = p} = 3 ∧
      Fintype.card {b : (Finset.paleySevenDiffSet).differenceSetDevelopment //
        b.1.map fanoZMod7Inv.toEmbedding = b.1} = 3 := by
  have hpres : ∀ β ∈ (Finset.paleySevenDiffSet).differenceSetDevelopment,
      β.map fanoZMod7Inv.toEmbedding ∈ (Finset.paleySevenDiffSet).differenceSetDevelopment := by
    rw [Finset.differenceSetDevelopment_paleySevenDiffSet_eq]; intro β hβ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hβ
    rcases hβ with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hfixP : Fintype.card {p : ZMod 7 // fanoZMod7Inv p = p} = 3 := by
    rw [Fintype.card_subtype]; decide
  exact ⟨by ext x; fin_cases x <;> decide,
    fun h1 ↦ by have h1x := Equiv.Perm.ext_iff.mp h1 1; revert h1x; decide, hpres, hfixP,
    (Finset.isSymmetricBIBD_differenceSetDevelopment_paleySevenDiffSet.card_fixedPoints_eq
      (by decide) fanoZMod7Inv hpres).symm.trans hfixP⟩

/-- Sharpness witness for `k < v`: the trivial `(4, 4, 4)`-BIBD `fun _ : Fin 4 ↦ Finset.univ`
on `Fin 4` satisfies `Fintype.card B = 4 = v`, yet fails `IsSimple`, fails injectivity of
`autToPointPerm` and `autToBlockPerm`, and violates Lander's fixed-point equality (`4 ≠ 2`). -/
theorem completeUnivFin4_sharpness_witness :
    let blocks : Fin 4 → Finset (Fin 4) := fun _ ↦ Finset.univ
    IsBIBD blocks 4 4 4 ∧ Fintype.card (Fin 4) = 4 ∧ ¬ IsSimple blocks ∧
      ¬ Function.Injective (autToPointPerm blocks) ∧
      ¬ Function.Injective (autToBlockPerm blocks) ∧
      ∃ g : Aut blocks, g ^ 2 = 1 ∧
        Fintype.card {p : Fin 4 // g.pointEquiv p = p} ≠
          Fintype.card {b : Fin 4 // Aut.blockEquiv g b = b} := by
  let blocks : Fin 4 → Finset (Fin 4) := fun _ ↦ Finset.univ
  have hB : IsBIBD blocks 4 4 4 := by
    rw [isBIBD_iff]; exact ⟨Fintype.card_fin 4, by decide, fun _ ↦ by simp [blocks],
      fun T _ ↦ by simp [blocks, Finset.subset_univ]⟩
  let gB : Aut blocks := Aut.mkOfEquivs (Equiv.refl (Fin 4)) (Equiv.swap (0 : Fin 4) 1)
    fun _ _ ↦ by simp [blocks]
  let gP : Aut blocks := Aut.mkOfEquivs (Equiv.swap (0 : Fin 4) 1) (Equiv.refl (Fin 4))
    fun _ _ ↦ by simp [blocks]
  have hfixP : Fintype.card {p : Fin 4 // gB.pointEquiv p = p} = 4 := by
    rw [Fintype.card_subtype]; decide
  have hfixB : Fintype.card {b : Fin 4 // Aut.blockEquiv gB b = b} = 2 := by
    rw [Fintype.card_subtype]; decide
  refine ⟨hB, Fintype.card_fin 4, not_isSimple_of_eq (b₁ := 0) (b₂ := 1) (by decide) rfl,
    fun hinj ↦ by
      have h1 : gB = 1 := hinj (by rw [autToPointPerm_apply, autToPointPerm_apply]; rfl)
      have h0 := Equiv.Perm.ext_iff.mp (congrArg Aut.blockEquiv h1) 0; revert h0; decide,
    fun hinj ↦ by
      have h1 : gP = 1 := hinj (by rw [autToBlockPerm_apply, autToBlockPerm_apply]; rfl)
      have h0 := Equiv.Perm.ext_iff.mp (congrArg (fun a : Aut blocks ↦ a.pointEquiv) h1) 0
      revert h0; decide,
    gB, Configuration.Collineation.ext (Equiv.ext fun _ ↦ rfl)
      (Equiv.ext fun p ↦ Line.ext <| by rcases p with ⟨i⟩; fin_cases i <;> decide), by omega⟩

/-- Sharpness witness for `Fintype.card B = v` in Lander's fixed-point theorem: on the
non-symmetric `(4, 2, 1)`-BIBD `powersetCard 2` on `Fin 4` (`|B| = 6 ≠ 4`), the `3`-cycle
`(0 1 2)` fixes `1` point (`3`) and `0` blocks. -/
theorem nonSymmetricPowersetTwoFin4_lander_sharpness :
    let B := (Finset.univ : Finset (Fin 4)).powersetCard 2
    B.IsBIBD 4 2 1 ∧ B.card = 6 ∧
      let σ : Equiv.Perm (Fin 4) := Equiv.swap (0 : Fin 4) 1 * Equiv.swap (1 : Fin 4) 2
      (∀ β ∈ B, β.map σ.toEmbedding ∈ B) ∧
      Fintype.card {p : Fin 4 // σ p = p} = 1 ∧
      Fintype.card {b : B // b.1.map σ.toEmbedding = b.1} = 0 := by
  let B := (Finset.univ : Finset (Fin 4)).powersetCard 2
  let σ : Equiv.Perm (Fin 4) := Equiv.swap (0 : Fin 4) 1 * Equiv.swap (1 : Fin 4) 2
  refine ⟨by simpa [B] using
      Finset.isBIBD_powersetCard_univ (V := Fin 4) (k := 2) (by decide) (by decide),
    by decide, fun β hβ ↦ ?_, by rw [Fintype.card_subtype]; decide,
    Fintype.card_eq_zero_iff.mpr ⟨fun ⟨⟨β, hβ⟩, hfix⟩ ↦ by revert β hβ hfix; decide⟩⟩
  rw [Finset.mem_powersetCard] at hβ ⊢; exact ⟨Finset.subset_univ _, by rw [Finset.card_map, hβ.2]⟩

/-- Sharpness witness for `Even l` in `card_fixedPoints_ne_one_of_even_l`: on the symmetric
`(3, 2, 1)`-BIBD (`Odd l`, `l = 1`) on `Fin 3`, `Equiv.swap 0 1` is a nontrivial involution fixing
exactly `1` point. -/
theorem oddLambdaFin3_fixedPointOne_sharpness :
    let B := (Finset.univ : Finset (Fin 3)).powersetCard 2
    B.IsSymmetricBIBD 3 2 1 ∧
      let σ : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) 1
      σ ^ 2 = 1 ∧ σ ≠ 1 ∧
        (∀ β ∈ B, β.map σ.toEmbedding ∈ B) ∧
        Fintype.card {p : Fin 3 // σ p = p} = 1 := by
  let B := (Finset.univ : Finset (Fin 3)).powersetCard 2
  let σ : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) 1
  refine ⟨⟨by simpa [B] using
      Finset.isBIBD_powersetCard_univ (V := Fin 3) (k := 2) (by decide) (by decide), by decide⟩,
    by ext x; fin_cases x <;> decide,
    fun h1 ↦ by have h0 := Equiv.Perm.ext_iff.mp h1 0; revert h0; decide,
    fun β hβ ↦ ?_, by rw [Fintype.card_subtype]; decide⟩
  rw [Finset.mem_powersetCard] at hβ ⊢; exact ⟨Finset.subset_univ _, by rw [Finset.card_map, hβ.2]⟩

/-- Sharpness witness for `g ≠ 1` in the order-2 bound `f + 2 * (k - l) ≤ v`: on
`completeTripleBlocksFin4`, `g = 1` gives `f + 2 * (k - l) = 6 > 4 = v`. -/
theorem one_violates_orderTwo_bound_fin4 :
    Fintype.card {p : Fin 4 // (1 : Aut completeTripleBlocksFin4).pointEquiv p = p} +
      2 * (3 - 2) = 6 := by
  have : Fintype.card {p : Fin 4 // (1 : Aut completeTripleBlocksFin4).pointEquiv p = p} = 4 := by
    rw [Fintype.card_subtype]; decide
  omega

end Witnesses

end BlockIncidence
