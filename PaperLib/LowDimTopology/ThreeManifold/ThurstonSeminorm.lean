module

public import TauCeti.AlgebraicTopology.Singular.MinimalGenus

/-!
# Surface Complexity, Lattice Seminorms, and the Thurston Seminorm

This module develops the surface-complexity and polyhedral-seminorm foundations of Thurston's
theory of embedded surfaces and homology seminorms:

1. **Surface Euler complexity, compression subadditivity, and `TauCeti.RepresentingSurface`**:
   - Connected-component complexity `PaperLib.ThurstonSeminorm.eulerComplexity`
     (`χ ↦ max(0, -χ)`), its zero-locus characterization on compact orientable surfaces, and
     double-curve compression subadditivity along separating circles and proper arcs.
   - Closed-surface complexity
     `PaperLib.ThurstonSeminorm.RepresentingSurface.thurstonComplexity` and guarded infimum
     `PaperLib.ThurstonSeminorm.minimalThurstonComplexity` in `ℕ∞`, with orientation symmetry,
     attainment, and the minimal-genus bridge
     `minimalThurstonComplexity c = 0 ↔ minimalGenus c ≤ 1`.

2. **Thurston's lattice-to-real seminorm extension, uniqueness, and degeneracy quotient norm**:
   - `PaperLib.IsLatticeSeminorm`: integral homogeneity and triangle subadditivity on an additive
     commutative group `L`, with nonnegativity, symmetry, reverse triangle inequality, pullback
     invariance under additive homomorphisms and `AddEquiv`, and nontrivial positive and negative
     witnesses on `ℤ × ℤ`.
   - `PaperLib.Seminorm.ker` and `PaperLib.Seminorm.quotientNorm`: the degeneracy subspace of a
     seminorm, its closedness under continuity, norm criterion, and induced quotient norm on
     `E ⧸ PaperLib.Seminorm.ker p`.
   - `PaperLib.thurstonSeminorm`: unique continuous convex `Seminorm ℝ V` extending a lattice
     seminorm along compatible finite bases of `L` over `ℤ` and `V` over `ℝ`, with explicit
     coordinate Lipschitz bounds and uniqueness among continuous positively `ℕ`-homogeneous
     extensions.

## Main declarations

- `PaperLib.ThurstonSeminorm.eulerComplexity`,
  `PaperLib.ThurstonSeminorm.RepresentingSurface.thurstonComplexity`,
  `PaperLib.ThurstonSeminorm.minimalThurstonComplexity`: Euler complexity and closed-surface
  Thurston complexity.
- `PaperLib.IsLatticeSeminorm`, `PaperLib.IsLatticeSeminorm.comp_addMonoidHom`,
  `PaperLib.AddEquiv.isLatticeSeminorm_comp_iff`, `PaperLib.supIntPair`,
  `PaperLib.fstAbsIntPair`, `PaperLib.not_isLatticeSeminorm_fstSq`: lattice seminorms, additive
  equivalence transfer, and rank-`2` witnesses.
- `PaperLib.Seminorm.ker`, `PaperLib.Seminorm.quotientNorm`: degeneracy subspace and induced
  quotient norm of a seminorm.
- `PaperLib.thurstonSeminorm`, `PaperLib.thurstonSeminorm_comp_lattice`,
  `PaperLib.abs_thurstonSeminorm_sub_le`, `PaperLib.continuous_thurstonSeminorm`,
  `PaperLib.thurstonSeminorm_unique`: canonical convex extension of a lattice seminorm and its
  topological uniqueness.

## References

- W. P. Thurston (1986), *A norm for the homology of 3-manifolds*, Mem. Amer. Math. Soc.
  59(339), 99–130.
- D. Calegari (2007), *Foliations and the Geometry of 3-Manifolds*, Oxford Univ. Press,
  `doi:10.1093/oso/9780198570080.001.0001`.
- W. Rudin (1991), *Functional Analysis*, 2nd ed., McGraw-Hill, ISBN `0-07-054236-8`.
-/

public section

open Set Topology
open scoped BigOperators NNReal

namespace PaperLib

/-! ### Surface Complexity, Compression Subadditivity, and Representing Surfaces -/

namespace ThurstonSeminorm

open TauCeti

/-- The connected-component Euler complexity `χ₋(χ) = max(0, -χ)` of an integer Euler
characteristic `χ : ℤ`, valued in `ℕ`. -/
def eulerComplexity (χ : ℤ) : ℕ :=
  Int.toNat (-χ)

/-- Definitional unfolding of `PaperLib.ThurstonSeminorm.eulerComplexity`. -/
theorem eulerComplexity_def (χ : ℤ) : eulerComplexity χ = Int.toNat (-χ) := (rfl)

/-- Casting `eulerComplexity χ` to `ℤ` recovers `max 0 (-χ)`. -/
@[simp, grind =]
theorem coe_eulerComplexity (χ : ℤ) : (eulerComplexity χ : ℤ) = max 0 (-χ) := by
  rw [eulerComplexity_def, Int.toNat_eq_max, max_comm]

/-- The Euler complexity of `χ` vanishes if and only if `0 ≤ χ`. -/
@[simp, grind =]
theorem eulerComplexity_eq_zero_iff {χ : ℤ} : eulerComplexity χ = 0 ↔ 0 ≤ χ := by
  rw [eulerComplexity_def]
  omega

/-- For a compact connected orientable surface of genus `g : ℕ` with `b : ℕ` boundary components
(`χ = 2 - 2g - b`), the Euler complexity vanishes if and only if `(g, b)` represents a sphere
`(0, 0)`, disk `(0, 1)`, annulus `(0, 2)`, or torus `(1, 0)`. -/
theorem eulerComplexity_orientableSurface_eq_zero_iff (g b : ℕ) :
    eulerComplexity (2 - 2 * (g : ℤ) - (b : ℤ)) = 0 ↔
      (g = 0 ∧ b = 0) ∨ (g = 0 ∧ b = 1) ∨ (g = 0 ∧ b = 2) ∨ (g = 1 ∧ b = 0) := by
  rw [eulerComplexity_eq_zero_iff]
  omega

/-- **Separating-circle compression subadditivity of Euler complexity.** If compressing a connected
surface of Euler characteristic `χ₀` along a separating simple closed curve produces two surfaces
with Euler characteristics `χ₁, χ₂ ≤ 2` satisfying `χ₁ + χ₂ = χ₀ + 2`, then
`eulerComplexity χ₁ + eulerComplexity χ₂ ≤ eulerComplexity χ₀`. -/
theorem eulerComplexity_add_le_of_add_eq_add_two {χ₀ χ₁ χ₂ : ℤ}
    (hsum : χ₁ + χ₂ = χ₀ + 2) (h₁ : χ₁ ≤ 2) (h₂ : χ₂ ≤ 2) :
    eulerComplexity χ₁ + eulerComplexity χ₂ ≤ eulerComplexity χ₀ := by
  simp only [eulerComplexity_def]
  omega

/-- **Separating-arc boundary-compression subadditivity of Euler complexity.** If boundary-
compressing a connected surface of Euler characteristic `χ₀` along a separating proper arc produces
two surfaces with nonempty boundary (`χ₁, χ₂ ≤ 1`) satisfying `χ₁ + χ₂ = χ₀ + 1`, then
`eulerComplexity χ₁ + eulerComplexity χ₂ ≤ eulerComplexity χ₀`. -/
theorem eulerComplexity_add_le_of_add_eq_add_one {χ₀ χ₁ χ₂ : ℤ}
    (hsum : χ₁ + χ₂ = χ₀ + 1) (h₁ : χ₁ ≤ 1) (h₂ : χ₂ ≤ 1) :
    eulerComplexity χ₁ + eulerComplexity χ₂ ≤ eulerComplexity χ₀ := by
  simp only [eulerComplexity_def]
  omega

namespace RepresentingSurface

variable {Y : Type} [TopologicalSpace Y] {c : secondHomology Y}

/-- The Thurston complexity `max(0, 2g(S) - 2)` of a closed connected oriented surface `S`
representing `c ∈ H₂(Y; ℤ)`, coinciding with `eulerComplexity (2 - 2 * S.genus)`. -/
noncomputable def thurstonComplexity (S : RepresentingSurface c) : ℕ :=
  2 * S.genus - 2

/-- Definitional unfolding of
`PaperLib.ThurstonSeminorm.RepresentingSurface.thurstonComplexity`. -/
theorem thurstonComplexity_def (S : RepresentingSurface c) :
    thurstonComplexity S = 2 * S.genus - 2 := (rfl)

/-- `PaperLib.ThurstonSeminorm.RepresentingSurface.thurstonComplexity` agrees with
`eulerComplexity (2 - 2 * S.genus)`. -/
theorem thurstonComplexity_eq_eulerComplexity (S : RepresentingSurface c) :
    thurstonComplexity S = eulerComplexity (2 - 2 * (S.genus : ℤ)) := by
  rw [thurstonComplexity_def, eulerComplexity_def]
  omega

/-- Reversing the orientation of a representing surface preserves its Thurston complexity. -/
@[simp, grind =]
theorem thurstonComplexity_neg (S : RepresentingSurface c) :
    thurstonComplexity S.neg = thurstonComplexity S := by
  rw [thurstonComplexity_def, thurstonComplexity_def, TauCeti.RepresentingSurface.genus_neg]

end RepresentingSurface

section MinimalThurstonComplexity

variable {Y : Type} [TopologicalSpace Y]

/-- The **minimal Thurston complexity** of an integral homology class `c ∈ H₂(Y; ℤ)` over closed
connected oriented representing surfaces, valued in `ℕ∞` (taking `⊤` when no closed oriented
surface represents `c`). -/
noncomputable def minimalThurstonComplexity (c : secondHomology Y) : ℕ∞ :=
  ⨅ S : RepresentingSurface c, (RepresentingSurface.thurstonComplexity S : ℕ∞)

/-- Definitional unfolding of `PaperLib.ThurstonSeminorm.minimalThurstonComplexity`. -/
theorem minimalThurstonComplexity_def (c : secondHomology Y) :
    minimalThurstonComplexity c =
      ⨅ S : RepresentingSurface c, (RepresentingSurface.thurstonComplexity S : ℕ∞) := (rfl)

/-- The minimal Thurston complexity of `c` is bounded above by the Thurston complexity of any
representing surface. -/
theorem minimalThurstonComplexity_le_thurstonComplexity {c : secondHomology Y}
    (S : RepresentingSurface c) :
    minimalThurstonComplexity c ≤ RepresentingSurface.thurstonComplexity S :=
  iInf_le _ S

/-- Universal lower-bound characterization of
`PaperLib.ThurstonSeminorm.minimalThurstonComplexity`. -/
theorem le_minimalThurstonComplexity_iff {c : secondHomology Y} {m : ℕ∞} :
    m ≤ minimalThurstonComplexity c ↔
      ∀ S : RepresentingSurface c, m ≤ RepresentingSurface.thurstonComplexity S :=
  le_iInf_iff

/-- A homology class and its negative have equal minimal Thurston complexity. -/
@[simp, grind =]
theorem minimalThurstonComplexity_neg (c : secondHomology Y) :
    minimalThurstonComplexity (-c) = minimalThurstonComplexity c := by
  refine le_antisymm (le_minimalThurstonComplexity_iff.2 fun S ↦ ?_)
    (le_minimalThurstonComplexity_iff.2 fun S ↦ ?_)
  · simpa using minimalThurstonComplexity_le_thurstonComplexity S.neg
  · simpa using minimalThurstonComplexity_le_thurstonComplexity (c := - -c) S.neg

/-- `minimalThurstonComplexity c` is finite (`< ⊤`) if and only if `c` admits at least one
representing surface. -/
@[simp, grind =]
theorem minimalThurstonComplexity_lt_top_iff (c : secondHomology Y) :
    minimalThurstonComplexity c < ⊤ ↔ Nonempty (RepresentingSurface c) :=
  ENat.iInf_natCast_lt_top

/-- When `c` admits a representing surface, `minimalThurstonComplexity c` is attained by some
representing surface. -/
theorem exists_thurstonComplexity_eq_minimalThurstonComplexity (c : secondHomology Y)
    [Nonempty (RepresentingSurface c)] :
    ∃ S : RepresentingSurface c,
      (RepresentingSurface.thurstonComplexity S : ℕ∞) = minimalThurstonComplexity c :=
  ENat.exists_eq_iInf _

/-- When `c` admits a representing surface, `minimalThurstonComplexity c = 0` holds if and only if
`minimalGenus c ≤ 1` (i.e., `c` is represented by an embedded sphere or torus). -/
theorem minimalThurstonComplexity_eq_zero_iff (c : secondHomology Y)
    [Nonempty (RepresentingSurface c)] :
    minimalThurstonComplexity c = 0 ↔ minimalGenus c ≤ 1 := by
  obtain ⟨S₀, hS₀⟩ := exists_genus_eq_minimalGenus (c := c)
  obtain ⟨S₁, hS₁⟩ := exists_thurstonComplexity_eq_minimalThurstonComplexity c
  constructor
  · intro h0
    have hle : S₁.genus ≤ 1 := by
      have htc : RepresentingSurface.thurstonComplexity S₁ = 0 := by
        exact_mod_cast hS₁.trans h0
      rw [RepresentingSurface.thurstonComplexity_def] at htc
      omega
    exact (minimalGenus_le_genus S₁).trans (show (S₁.genus : ℕ∞) ≤ 1 by exact_mod_cast hle)
  · intro hle
    have hg0 : S₀.genus ≤ 1 := by
      have : (S₀.genus : ℕ∞) ≤ 1 := hS₀.trans_le hle
      exact_mod_cast this
    have htc0 : RepresentingSurface.thurstonComplexity S₀ = 0 := by
      rw [RepresentingSurface.thurstonComplexity_def]
      omega
    refine le_antisymm ?_ bot_le
    calc
      minimalThurstonComplexity c ≤ (RepresentingSurface.thurstonComplexity S₀ : ℕ∞) :=
        minimalThurstonComplexity_le_thurstonComplexity S₀
      _ = 0 := by simp [htc0]

end MinimalThurstonComplexity

end ThurstonSeminorm

/-! ### Lattice Seminorms, Degeneracy Quotient Norm, and Unique Convex Extension -/

/-- A function `f : L → ℝ` on an additive commutative group `L` is a **lattice seminorm** if it is
homogeneous with respect to integer scalar multiplication (`f (k • x) = |k| * f x`) and satisfies
triangle subadditivity (`f (x + y) ≤ f x + f y`). -/
class IsLatticeSeminorm {L : Type*} [AddCommGroup L] (f : L → ℝ) : Prop where
  /-- Integral homogeneity: `f (k • x) = |(k : ℝ)| * f x` for all `k : ℤ` and `x : L`. -/
  map_zsmul (k : ℤ) (x : L) : f (k • x) = |(k : ℝ)| * f x
  /-- Triangle subadditivity: `f (x + y) ≤ f x + f y` for all `x, y : L`. -/
  add_le (x y : L) : f (x + y) ≤ f x + f y

section LatticeSeminormBasic

variable {L' L : Type*} [AddCommGroup L'] [AddCommGroup L]

/-- Unpacked characterization of `IsLatticeSeminorm` in terms of `ℤ`-homogeneity and triangle
subadditivity. -/
theorem isLatticeSeminorm_iff {f : L → ℝ} :
    IsLatticeSeminorm f ↔
      (∀ (k : ℤ) (x : L), f (k • x) = |(k : ℝ)| * f x) ∧
        ∀ x y : L, f (x + y) ≤ f x + f y :=
  ⟨fun h ↦ ⟨h.map_zsmul, h.add_le⟩, fun h ↦ ⟨h.1, h.2⟩⟩

namespace IsLatticeSeminorm

variable (f : L → ℝ) [IsLatticeSeminorm f]

/-- Every lattice seminorm vanishes at `0`. -/
theorem map_zero : f 0 = 0 := by
  simpa using map_zsmul (f := f) 0 0

/-- Every lattice seminorm is symmetric under negation. -/
theorem map_neg (x : L) : f (-x) = f x := by
  simpa using map_zsmul (f := f) (-1) x

/-- Every lattice seminorm takes nonnegative values, since `0 = f (x + -x) ≤ 2 * f x`. -/
theorem apply_nonneg (x : L) : 0 ≤ f x := by
  have h0 : (0 : ℝ) = f (x + -x) := by rw [add_neg_cancel, map_zero f]
  have h1 : f (x + -x) ≤ f x + f (-x) := add_le x (-x)
  rw [map_neg f] at h1
  linarith

/-- Reverse triangle inequality for a lattice seminorm. -/
theorem abs_sub_map_le (x y : L) : |f x - f y| ≤ f (x - y) := by
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · have h := add_le (f := f) (x - y) y
    rw [sub_add_cancel] at h
    linarith
  · have h := add_le (f := f) (y - x) x
    rw [sub_add_cancel, ← neg_sub x y, map_neg f] at h
    linarith

/-- Pulling back a lattice seminorm along an additive group homomorphism yields a lattice seminorm.
-/
theorem comp_addMonoidHom (g : L' →+ L) :
    IsLatticeSeminorm (f ∘ g) where
  map_zsmul k x := by
    simp only [Function.comp_apply, _root_.map_zsmul, IsLatticeSeminorm.map_zsmul]
  add_le x y := by
    simp only [Function.comp_apply, map_add]
    exact IsLatticeSeminorm.add_le (g x) (g y)

end IsLatticeSeminorm

/-- Precomposing with an additive group isomorphism `e : L' ≃+ L` preserves `IsLatticeSeminorm`
in both directions. -/
@[grind =]
theorem AddEquiv.isLatticeSeminorm_comp_iff (e : L' ≃+ L) {f : L → ℝ} :
    IsLatticeSeminorm (f ∘ e) ↔ IsLatticeSeminorm f := by
  refine ⟨fun h ↦ ?_, fun hf ↦ @IsLatticeSeminorm.comp_addMonoidHom _ _ _ _ f hf e.toAddMonoidHom⟩
  have h' := @IsLatticeSeminorm.comp_addMonoidHom _ _ _ _ (f ∘ e) h e.symm.toAddMonoidHom
  convert h' using 1
  ext x
  simp

end LatticeSeminormBasic

section LatticeSeminormWitnesses

/-- The polyhedral supremum lattice seminorm `(a, b) ↦ max |a| |b|` on `ℤ × ℤ` (a non-`ℓ¹` unit
ball witness). -/
def supIntPair (p : ℤ × ℤ) : ℝ :=
  max |(p.1 : ℝ)| |(p.2 : ℝ)|

/-- Definitional unfolding of `supIntPair`. -/
theorem supIntPair_def (p : ℤ × ℤ) : supIntPair p = max |(p.1 : ℝ)| |(p.2 : ℝ)| := (rfl)

@[simp, grind =]
theorem supIntPair_apply (a b : ℤ) : supIntPair (a, b) = max |(a : ℝ)| |(b : ℝ)| := (rfl)

/-- The degenerate first-coordinate lattice seminorm `(a, b) ↦ |a|` on `ℤ × ℤ`, vanishing on the
nontrivial sublattice `{0} × ℤ`. -/
def fstAbsIntPair (p : ℤ × ℤ) : ℝ :=
  |(p.1 : ℝ)|

/-- Definitional unfolding of `fstAbsIntPair`. -/
theorem fstAbsIntPair_def (p : ℤ × ℤ) : fstAbsIntPair p = |(p.1 : ℝ)| := (rfl)

@[simp, grind =]
theorem fstAbsIntPair_apply (a b : ℤ) : fstAbsIntPair (a, b) = |(a : ℝ)| := (rfl)

namespace IsLatticeSeminorm

/-- `supIntPair` is a lattice seminorm on the nontrivial rank-`2` lattice `ℤ × ℤ`. -/
instance instIsLatticeSeminormSupIntPair : IsLatticeSeminorm supIntPair where
  map_zsmul k p := by
    change max |((k * p.1 : ℤ) : ℝ)| |((k * p.2 : ℤ) : ℝ)| =
      |(k : ℝ)| * max |(p.1 : ℝ)| |(p.2 : ℝ)|
    rw [Int.cast_mul, Int.cast_mul, abs_mul, abs_mul]
    exact (mul_max_of_nonneg |(p.1 : ℝ)| |(p.2 : ℝ)| (abs_nonneg (k : ℝ))).symm
  add_le p q := by
    change max |((p.1 + q.1 : ℤ) : ℝ)| |((p.2 + q.2 : ℤ) : ℝ)| ≤
      max |(p.1 : ℝ)| |(p.2 : ℝ)| + max |(q.1 : ℝ)| |(q.2 : ℝ)|
    rw [Int.cast_add, Int.cast_add]
    refine max_le ?_ ?_
    · exact (abs_add_le _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
    · exact (abs_add_le _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _))

/-- `fstAbsIntPair` is a degenerate lattice seminorm on `ℤ × ℤ`. -/
instance instIsLatticeSeminormFstAbsIntPair : IsLatticeSeminorm fstAbsIntPair where
  map_zsmul k p := by
    change |((k * p.1 : ℤ) : ℝ)| = |(k : ℝ)| * |(p.1 : ℝ)|
    rw [Int.cast_mul, abs_mul]
  add_le p q := by
    change |((p.1 + q.1 : ℤ) : ℝ)| ≤ |(p.1 : ℝ)| + |(q.1 : ℝ)|
    rw [Int.cast_add]
    exact abs_add_le _ _

end IsLatticeSeminorm

/-- The quadratic function `(a, b) ↦ (a : ℝ) ^ 2` on `ℤ × ℤ` is not a lattice seminorm, failing
integral homogeneity. -/
theorem not_isLatticeSeminorm_fstSq :
    ¬ IsLatticeSeminorm (fun p : ℤ × ℤ ↦ (p.1 : ℝ) ^ 2) := by
  intro h
  have h2 := h.map_zsmul 2 (1, 0)
  norm_num at h2

end LatticeSeminormWitnesses

namespace Seminorm

section KerAndQuotient

variable {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]

/-- The degeneracy subspace (kernel) `{x : E | p x = 0}` of a `Seminorm 𝕜 E`. -/
def ker (p : Seminorm 𝕜 E) : Submodule 𝕜 E where
  carrier := {x : E | p x = 0}
  add_mem' {x y} hx hy := le_antisymm
    ((map_add_le_add p x y).trans_eq (by
      rw [Set.mem_ofPred_eq] at hx hy
      rw [hx, hy, add_zero]))
    (apply_nonneg p _)
  zero_mem' := map_zero p
  smul_mem' c x hx := by
    rw [Set.mem_ofPred_eq] at hx ⊢
    rw [map_smul_eq_mul, hx, mul_zero]

/-- Definitional carrier of `PaperLib.Seminorm.ker`. -/
theorem coe_ker (p : Seminorm 𝕜 E) : (Seminorm.ker p : Set E) = {x : E | p x = 0} := (rfl)

/-- Membership in `PaperLib.Seminorm.ker` holds if and only if the seminorm vanishes. -/
@[simp, grind =]
theorem mem_ker {p : Seminorm 𝕜 E} {x : E} : x ∈ Seminorm.ker p ↔ p x = 0 := by rfl

/-- The kernel of a seminorm `p` is trivial (`⊥`) if and only if `p` separates zero (`p x = 0 →
x = 0`). -/
theorem ker_eq_bot_iff {p : Seminorm 𝕜 E} : Seminorm.ker p = ⊥ ↔ ∀ x : E, p x = 0 → x = 0 :=
  Submodule.eq_bot_iff _

/-- Whenever a seminorm `p` is continuous, its degeneracy subspace `Seminorm.ker p` is closed. -/
theorem isClosed_ker [TopologicalSpace E] {p : Seminorm 𝕜 E} (hp : Continuous p) :
    IsClosed (Seminorm.ker p : Set E) :=
  isClosed_singleton.preimage hp

/-- The induced quotient seminorm (which is a norm: `quotientNorm_eq_zero_iff`) on
`E ⧸ Seminorm.ker p` descending `p` modulo its degeneracy subspace. -/
def quotientNorm (p : Seminorm 𝕜 E) : Seminorm 𝕜 (E ⧸ Seminorm.ker p) :=
  Seminorm.of
    (Quotient.lift p fun u v huv ↦ by
      have hsub : u - v ∈ Seminorm.ker p := (Submodule.quotientRel_def (Seminorm.ker p)).mp huv
      have habs : |p u - p v| ≤ p (u - v) := p.norm_sub_map_le_sub u v
      rw [mem_ker.mp hsub] at habs
      exact sub_eq_zero.mp (abs_nonpos_iff.mp habs))
    (fun q₁ q₂ ↦ by
      obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective (Seminorm.ker p) q₁
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective (Seminorm.ker p) q₂
      exact map_add_le_add p u v)
    (fun c q ↦ by
      obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective (Seminorm.ker p) q
      exact map_smul_eq_mul p c u)

/-- Definitional characterization of the underlying function of `PaperLib.Seminorm.quotientNorm`
via `Quotient.lift`. -/
theorem quotientNorm_def (p : Seminorm 𝕜 E) :
    ⇑(Seminorm.quotientNorm p) = Quotient.lift p (fun u v huv ↦ by
      have hsub : u - v ∈ Seminorm.ker p := (Submodule.quotientRel_def (Seminorm.ker p)).mp huv
      have habs : |p u - p v| ≤ p (u - v) := p.norm_sub_map_le_sub u v
      rw [mem_ker.mp hsub] at habs
      exact sub_eq_zero.mp (abs_nonpos_iff.mp habs)) := (rfl)

/-- Evaluating `Seminorm.quotientNorm p` on the quotient class of `u` recovers `p u`. -/
@[simp, grind =]
theorem quotientNorm_mk (p : Seminorm 𝕜 E) (u : E) :
    Seminorm.quotientNorm p (Submodule.Quotient.mk u) = p u := (rfl)

/-- `Seminorm.quotientNorm p` is a genuine norm on `E ⧸ Seminorm.ker p`: it vanishes at `q` if
and only if `q = 0`. -/
@[simp, grind =]
theorem quotientNorm_eq_zero_iff (p : Seminorm 𝕜 E) (q : E ⧸ Seminorm.ker p) :
    Seminorm.quotientNorm p q = 0 ↔ q = 0 := by
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective (Seminorm.ker p) q
  rw [quotientNorm_mk, ← mem_ker, Submodule.Quotient.mk_eq_zero]

end KerAndQuotient

end Seminorm

section ThurstonSeminormExtension

private def ratToRealPi (ι : Type*) (q : ι → ℚ) (i : ι) : ℝ := (q i : ℝ)

private lemma isometry_ratToRealPi (ι : Type*) [Fintype ι] : Isometry (ratToRealPi ι) :=
  Isometry.of_dist_eq fun q₁ q₂ ↦ by simp only [dist_pi_def]; rfl

private lemma denseRange_ratToRealPi (ι : Type*) : DenseRange (ratToRealPi ι) :=
  DenseRange.piMap fun _ ↦ Rat.denseRange_cast

private lemma isDenseInducing_ratToRealPi (ι : Type*) [Finite ι] :
    IsDenseInducing (ratToRealPi ι) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  exact (isometry_ratToRealPi ι).isUniformInducing.isDenseInducing (denseRange_ratToRealPi ι)

section Construction

variable {ι L V : Type*} [Fintype ι] [AddCommGroup L] (bL : Module.Basis ι ℤ L)
  [AddCommGroup V] [Module ℝ V] (bV : Module.Basis ι ℝ V)
  (f : L → ℝ) [IsLatticeSeminorm f]

private def commonDen (q : ι → ℚ) : ℕ :=
  ∏ i : ι, (q i).den

private lemma commonDen_pos (q : ι → ℚ) : 0 < commonDen q :=
  Finset.prod_pos fun i _ ↦ (q i).pos

private lemma cast_floor_mul_commonDen (q : ι → ℚ) (i : ι) :
    ((⌊q i * (commonDen q : ℚ)⌋ : ℤ) : ℚ) = q i * (commonDen q : ℚ) := by
  classical
  have hprod : (commonDen q : ℚ) =
      ((q i).den : ℚ) * ∏ j ∈ Finset.univ.erase i, ((q j).den : ℚ) := by
    rw [commonDen, Nat.cast_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hz : q i * (commonDen q : ℚ) =
      ((q i).num * (∏ j ∈ Finset.univ.erase i, (q j).den : ℕ) : ℤ) := by
    rw [hprod, ← mul_assoc, Rat.mul_den_eq_num]; push_cast; rfl
  rw [hz, Int.floor_intCast]

private noncomputable def ratCoord (q : ι → ℚ) : ℝ :=
  (commonDen q : ℝ)⁻¹ * f (∑ i : ι, ⌊q i * (commonDen q : ℚ)⌋ • bL i)

private lemma ratCoord_mul_eq (q : ι → ℚ) {m : ℕ} (c : ι → ℤ)
    (hc : ∀ i, (m : ℚ) * q i = c i) :
    (m : ℝ) * ratCoord bL f q = f (∑ i : ι, c i • bL i) := by
  let D := commonDen q
  have hD : 0 < D := commonDen_pos q
  let d : ι → ℤ := fun i ↦ ⌊q i * (D : ℚ)⌋
  have hrel : ∀ i, (m : ℤ) * d i = (D : ℤ) * c i := fun i ↦ by
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [cast_floor_mul_commonDen, ← mul_assoc, hc i, mul_comm]
  have hsum : (m : ℤ) • (∑ i : ι, d i • bL i) = (D : ℤ) • (∑ i : ι, c i • bL i) := by
    simp only [Finset.smul_sum, smul_smul, hrel]
  have hf_eq := congrArg f hsum
  rw [IsLatticeSeminorm.map_zsmul (f := f), IsLatticeSeminorm.map_zsmul (f := f)] at hf_eq
  have hm_abs : |((m : ℤ) : ℝ)| = (m : ℝ) := by simp
  have hD_abs : |((D : ℤ) : ℝ)| = (D : ℝ) := by simp
  rw [hm_abs, hD_abs] at hf_eq
  have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  rw [ratCoord, ← mul_assoc, mul_comm (m : ℝ), mul_assoc, hf_eq, inv_mul_cancel_left₀ hD_ne]

private lemma ratCoord_intCast (c : ι → ℤ) :
    ratCoord bL f (fun i ↦ (c i : ℚ)) = f (∑ i : ι, c i • bL i) := by
  simpa using ratCoord_mul_eq bL f (fun i ↦ (c i : ℚ)) (m := 1) c (fun i ↦ by simp)

private lemma ratCoord_add_le (q₁ q₂ : ι → ℚ) :
    ratCoord bL f (q₁ + q₂) ≤ ratCoord bL f q₁ + ratCoord bL f q₂ := by
  let m₁ := commonDen q₁
  let m₂ := commonDen q₂
  have hm : 0 < m₁ * m₂ := Nat.mul_pos (commonDen_pos q₁) (commonDen_pos q₂)
  let d₁ : ι → ℤ := fun i ↦ ⌊q₁ i * (m₁ : ℚ)⌋
  let d₂ : ι → ℤ := fun i ↦ ⌊q₂ i * (m₂ : ℚ)⌋
  have h₁ := ratCoord_mul_eq bL f q₁ (m := m₁ * m₂) (fun i ↦ (m₂ : ℤ) * d₁ i) fun i ↦ by
    push_cast; rw [cast_floor_mul_commonDen q₁]; ring
  have h₂ := ratCoord_mul_eq bL f q₂ (m := m₁ * m₂) (fun i ↦ (m₁ : ℤ) * d₂ i) fun i ↦ by
    push_cast; rw [cast_floor_mul_commonDen q₂]; ring
  have h₁₂ := ratCoord_mul_eq bL f (q₁ + q₂) (m := m₁ * m₂)
    (fun i ↦ (m₂ : ℤ) * d₁ i + (m₁ : ℤ) * d₂ i) fun i ↦ by
      simp only [Pi.add_apply]; push_cast
      rw [cast_floor_mul_commonDen q₁, cast_floor_mul_commonDen q₂]; ring
  have hle : f (∑ i : ι, ((m₂ : ℤ) * d₁ i + (m₁ : ℤ) * d₂ i) • bL i) ≤
      f (∑ i : ι, ((m₂ : ℤ) * d₁ i) • bL i) + f (∑ i : ι, ((m₁ : ℤ) * d₂ i) • bL i) := by
    simp_rw [add_smul, Finset.sum_add_distrib]
    exact IsLatticeSeminorm.add_le _ _
  rw [← h₁₂, ← h₁, ← h₂, ← mul_add] at hle
  exact le_of_mul_le_mul_left hle (Nat.cast_pos.mpr hm)

private lemma ratCoord_smul (r : ℚ) (q : ι → ℚ) :
    ratCoord bL f (r • q) = |(r : ℝ)| * ratCoord bL f q := by
  let m := commonDen q
  have hm : 0 < m := commonDen_pos q
  have hr : 0 < r.den := r.pos
  let d : ι → ℤ := fun i ↦ ⌊q i * (m : ℚ)⌋
  have h1 := ratCoord_mul_eq bL f (r • q) (m := r.den * m) (fun i ↦ r.num * d i) fun i ↦ by
    simp only [Pi.smul_apply, smul_eq_mul]
    push_cast
    rw [cast_floor_mul_commonDen q]
    have hnum : (r.den : ℚ) * r = r.num := by rw [mul_comm, Rat.mul_den_eq_num]
    calc ((r.den : ℚ) * (m : ℚ)) * (r * q i)
        = ((r.den : ℚ) * r) * (q i * (m : ℚ)) := by ring
      _ = (r.num : ℚ) * (q i * (m : ℚ)) := by rw [hnum]
  have h2 := ratCoord_mul_eq bL f q (m := m) d fun i ↦ by
    rw [mul_comm, cast_floor_mul_commonDen]
  have hsmul : (∑ i : ι, (r.num * d i) • bL i) = r.num • (∑ i : ι, d i • bL i) := by
    simp only [Finset.smul_sum, smul_smul]
  rw [hsmul, IsLatticeSeminorm.map_zsmul (f := f), ← h2] at h1
  have hden_ne : (r.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have habs_r : |(r : ℝ)| = |(r.num : ℝ)| / (r.den : ℝ) := by
    rw [Rat.cast_def, abs_div, abs_of_pos (a := (r.den : ℝ)) (Nat.cast_pos.mpr hr)]
  push_cast at h1
  rw [habs_r]
  apply mul_left_cancel₀ (mul_ne_zero hden_ne hm_ne)
  calc ((r.den : ℝ) * (m : ℝ)) * ratCoord bL f (r • q)
      = |(r.num : ℝ)| * ((m : ℝ) * ratCoord bL f q) := h1
    _ = ((r.den : ℝ) * (m : ℝ)) * (|(r.num : ℝ)| / (r.den : ℝ) * ratCoord bL f q) := by
      field_simp

private lemma ratCoord_le_sum (q : ι → ℚ) :
    ratCoord bL f q ≤ ∑ i : ι, |(q i : ℝ)| * f (bL i) := by
  let m := commonDen q
  have hm : 0 < m := commonDen_pos q
  let d : ι → ℤ := fun i ↦ ⌊q i * (m : ℚ)⌋
  have h1 := ratCoord_mul_eq bL f q (m := m) d fun i ↦ by rw [mul_comm, cast_floor_mul_commonDen]
  have hsum : f (∑ i : ι, d i • bL i) ≤ ∑ i : ι, f (d i • bL i) :=
    Finset.le_sum_of_subadditive f (IsLatticeSeminorm.map_zero f).le
      (IsLatticeSeminorm.add_le (f := f)) _ _
  simp_rw [IsLatticeSeminorm.map_zsmul (f := f)] at hsum
  have hd_abs : ∀ i, |(d i : ℝ)| = (m : ℝ) * |(q i : ℝ)| := fun i ↦ by
    have hq : ((d i : ℤ) : ℝ) = (q i : ℝ) * (m : ℝ) := by
      exact_mod_cast cast_floor_mul_commonDen q i
    rw [hq, abs_mul, abs_of_pos (a := (m : ℝ)) (Nat.cast_pos.mpr hm), mul_comm]
  simp_rw [hd_abs, mul_assoc, ← Finset.mul_sum] at hsum
  rw [← h1] at hsum
  exact le_of_mul_le_mul_left hsum (Nat.cast_pos.mpr hm)

private lemma abs_ratCoord_sub_le (q₁ q₂ : ι → ℚ) :
    |ratCoord bL f q₁ - ratCoord bL f q₂| ≤ ∑ i : ι, |(q₁ i : ℝ) - (q₂ i : ℝ)| * f (bL i) := by
  have hneg : ∀ q, ratCoord bL f (-q) = ratCoord bL f q := fun q ↦ by
    simpa using ratCoord_smul bL f (-1) q
  have hsub : |ratCoord bL f q₁ - ratCoord bL f q₂| ≤ ratCoord bL f (q₁ - q₂) := by
    refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
    · have h := ratCoord_add_le bL f (q₁ - q₂) q₂
      rw [sub_add_cancel] at h
      linarith
    · have h := ratCoord_add_le bL f (q₂ - q₁) q₁
      rw [sub_add_cancel, ← neg_sub q₁ q₂, hneg] at h
      linarith
  refine hsub.trans ((ratCoord_le_sum bL f (q₁ - q₂)).trans_eq ?_)
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Rat.cast_sub]

private lemma uniformContinuous_ratCoord : UniformContinuous (ratCoord bL f) := by
  let C : ℝ≥0 :=
    ⟨∑ i : ι, f (bL i), Finset.sum_nonneg fun i _ ↦ IsLatticeSeminorm.apply_nonneg f _⟩
  refine (LipschitzWith.of_dist_le_mul (K := C) fun q₁ q₂ ↦ ?_).uniformContinuous
  rw [Real.dist_eq]
  refine (abs_ratCoord_sub_le bL f q₁ q₂).trans ?_
  calc ∑ i : ι, |(q₁ i : ℝ) - (q₂ i : ℝ)| * f (bL i)
      ≤ ∑ i : ι, dist q₁ q₂ * f (bL i) := by
        refine Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right ?_ (IsLatticeSeminorm.apply_nonneg f _)
        rw [(Rat.dist_eq (q₁ i) (q₂ i)).symm]
        exact dist_le_pi_dist q₁ q₂ i
    _ = C * dist q₁ q₂ := by rw [← Finset.mul_sum, mul_comm]; rfl

private noncomputable def realCoord : (ι → ℝ) → ℝ :=
  (isDenseInducing_ratToRealPi ι).extend (ratCoord bL f)

private lemma realCoord_rat (q : ι → ℚ) :
    realCoord bL f (ratToRealPi ι q) = ratCoord bL f q :=
  uniformly_extend_of_ind (isometry_ratToRealPi ι).isUniformInducing (denseRange_ratToRealPi ι)
    (uniformContinuous_ratCoord bL f) q

private lemma continuous_realCoord : Continuous (realCoord bL f) :=
  (uniformContinuous_uniformly_extend (isometry_ratToRealPi ι).isUniformInducing
    (denseRange_ratToRealPi ι) (uniformContinuous_ratCoord bL f)).continuous

private lemma abs_realCoord_sub_le (x y : ι → ℝ) :
    |realCoord bL f x - realCoord bL f y| ≤ ∑ i : ι, |x i - y i| * f (bL i) := by
  have hd : DenseRange (Prod.map (ratToRealPi ι) (ratToRealPi ι)) :=
    (denseRange_ratToRealPi ι).prodMap (denseRange_ratToRealPi ι)
  have hc := continuous_realCoord bL f
  have hclosed : IsClosed {p : (ι → ℝ) × (ι → ℝ) |
      |realCoord bL f p.1 - realCoord bL f p.2| ≤ ∑ i : ι, |p.1 i - p.2 i| * f (bL i)} := by
    refine isClosed_le (((hc.comp continuous_fst).sub (hc.comp continuous_snd)).abs) ?_
    refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
    exact (((continuous_apply i).comp continuous_fst).sub
      ((continuous_apply i).comp continuous_snd)).abs.mul continuous_const
  exact hd.induction_on (p := fun p : (ι → ℝ) × (ι → ℝ) ↦
      |realCoord bL f p.1 - realCoord bL f p.2| ≤ ∑ i : ι, |p.1 i - p.2 i| * f (bL i))
    (x, y) hclosed fun ⟨q₁, q₂⟩ ↦ by
      change |realCoord bL f (ratToRealPi ι q₁) - realCoord bL f (ratToRealPi ι q₂)| ≤ _
      rw [realCoord_rat, realCoord_rat]
      exact abs_ratCoord_sub_le bL f q₁ q₂

private lemma realCoord_add_le (x y : ι → ℝ) :
    realCoord bL f (x + y) ≤ realCoord bL f x + realCoord bL f y := by
  have hd : DenseRange (Prod.map (ratToRealPi ι) (ratToRealPi ι)) :=
    (denseRange_ratToRealPi ι).prodMap (denseRange_ratToRealPi ι)
  have hc := continuous_realCoord bL f
  have hclosed : IsClosed {p : (ι → ℝ) × (ι → ℝ) |
      realCoord bL f (p.1 + p.2) ≤ realCoord bL f p.1 + realCoord bL f p.2} :=
    isClosed_le (hc.comp (continuous_fst.add continuous_snd))
      ((hc.comp continuous_fst).add (hc.comp continuous_snd))
  exact hd.induction_on (p := fun p : (ι → ℝ) × (ι → ℝ) ↦
      realCoord bL f (p.1 + p.2) ≤ realCoord bL f p.1 + realCoord bL f p.2)
    (x, y) hclosed fun ⟨q₁, q₂⟩ ↦ by
      have hcast : ratToRealPi ι q₁ + ratToRealPi ι q₂ = ratToRealPi ι (q₁ + q₂) := by
        ext i; simp [ratToRealPi]
      change realCoord bL f (ratToRealPi ι q₁ + ratToRealPi ι q₂) ≤
        realCoord bL f (ratToRealPi ι q₁) + realCoord bL f (ratToRealPi ι q₂)
      rw [hcast, realCoord_rat, realCoord_rat, realCoord_rat]
      exact ratCoord_add_le bL f q₁ q₂

private lemma realCoord_smul (c : ℝ) (x : ι → ℝ) :
    realCoord bL f (c • x) = |c| * realCoord bL f x := by
  have hd : DenseRange (Prod.map ((↑) : ℚ → ℝ) (ratToRealPi ι)) :=
    Rat.denseRange_cast.prodMap (denseRange_ratToRealPi ι)
  have hc := continuous_realCoord bL f
  have hclosed : IsClosed {p : ℝ × (ι → ℝ) |
      realCoord bL f (p.1 • p.2) = |p.1| * realCoord bL f p.2} :=
    isClosed_eq (hc.comp (continuous_fst.smul continuous_snd))
      (continuous_fst.abs.mul (hc.comp continuous_snd))
  exact hd.induction_on (p := fun p : ℝ × (ι → ℝ) ↦
      realCoord bL f (p.1 • p.2) = |p.1| * realCoord bL f p.2)
    (c, x) hclosed fun ⟨r, q⟩ ↦ by
      have hcast : (r : ℝ) • ratToRealPi ι q = ratToRealPi ι (r • q) := by
        ext i; simp [ratToRealPi]
      change realCoord bL f ((r : ℝ) • ratToRealPi ι q) =
        |(r : ℝ)| * realCoord bL f (ratToRealPi ι q)
      rw [hcast, realCoord_rat, realCoord_rat]
      exact ratCoord_smul bL f r q

/-- **Thurston's canonical real seminorm extension** of a lattice seminorm `f : L → ℝ` along a
finite `ℤ`-basis `bL` of `L` and `ℝ`-basis `bV` of `V`, constructed by common-denominator rational
extension on `ι → ℚ` followed by uniform Cauchy extension to `ι → ℝ` and pullback along
`bV.equivFun`. -/
noncomputable def thurstonSeminorm : Seminorm ℝ V :=
  (Seminorm.of (realCoord bL f) (realCoord_add_le bL f) fun c x ↦ by
    rw [realCoord_smul, Real.norm_eq_abs]).comp bV.equivFun.toLinearMap

/-- Convexity of `thurstonSeminorm bL bV f` on `V`. -/
theorem thurstonSeminorm_convexOn : ConvexOn ℝ Set.univ (thurstonSeminorm bL bV f) :=
  (thurstonSeminorm bL bV f).convexOn

/-- Explicit coordinate Lipschitz bound for `thurstonSeminorm bL bV f` with respect to the basis
`bV` and lattice values `f (bL i)`. -/
theorem abs_thurstonSeminorm_sub_le (u v : V) :
    |thurstonSeminorm bL bV f u - thurstonSeminorm bL bV f v| ≤
      ∑ i : ι, |(bV.repr (u - v)) i| * f (bL i) := by
  have h := abs_realCoord_sub_le bL f (bV.equivFun u) (bV.equivFun v)
  refine h.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [bV.equivFun_apply, bV.equivFun_apply, ← Finsupp.sub_apply, ← map_sub]

/-- **Exact lattice extension**: if `j : L →+ V` maps `bL i` to `bV i` for every `i`, then
`thurstonSeminorm bL bV f` extends `f` identically along `j`. -/
@[simp, grind =]
theorem thurstonSeminorm_comp_lattice {j : L →+ V} (hj : ∀ i : ι, j (bL i) = bV i) (x : L) :
    thurstonSeminorm bL bV f (j x) = f x := by
  have hx : x = ∑ i : ι, bL.repr x i • bL i := (bL.sum_repr x).symm
  have hjx : j x = ∑ i : ι, (bL.repr x i : ℝ) • bV i := by
    conv_lhs => rw [hx, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_zsmul, hj i, Int.cast_smul_eq_zsmul]
  have hcoord : bV.equivFun (j x) = ratToRealPi ι (fun i ↦ (bL.repr x i : ℚ)) := by
    classical
    ext i
    rw [hjx, map_sum]
    simp only [map_smul, Module.Basis.equivFun_self, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ratToRealPi,
      Rat.cast_intCast]
  change realCoord bL f (bV.equivFun (j x)) = f x
  rw [hcoord, realCoord_rat, ratCoord_intCast, ← hx]

/-- Evaluating `thurstonSeminorm bL bV f` on the basis vector `bV i` recovers `f (bL i)`. -/
@[simp, grind =]
theorem thurstonSeminorm_basis (i : ι) :
    thurstonSeminorm bL bV f (bV i) = f (bL i) := by
  let j : L →+ V := (bL.constr ℤ bV).toAddMonoidHom
  have hj : ∀ k : ι, j (bL k) = bV k := fun k ↦ bL.constr_basis ℤ bV k
  rw [← hj i, thurstonSeminorm_comp_lattice bL bV f hj]

/-- A lattice element `x : L` maps into the degeneracy subspace
`Seminorm.ker (thurstonSeminorm bL bV f)` if and only if `f x = 0`. -/
theorem mem_ker_thurstonSeminorm_lattice_iff {j : L →+ V} (hj : ∀ i : ι, j (bL i) = bV i)
    (x : L) :
    j x ∈ Seminorm.ker (thurstonSeminorm bL bV f) ↔ f x = 0 := by
  rw [Seminorm.mem_ker, thurstonSeminorm_comp_lattice bL bV f hj]

/-- The degeneracy subspace `Seminorm.ker (thurstonSeminorm bL bV f)` is trivial (`⊥`) if and
only if `thurstonSeminorm bL bV f` vanishes only at `0`. -/
theorem ker_thurstonSeminorm_eq_bot_iff :
    Seminorm.ker (thurstonSeminorm bL bV f) = ⊥ ↔
      ∀ u : V, thurstonSeminorm bL bV f u = 0 → u = 0 :=
  Seminorm.ker_eq_bot_iff

end Construction

section TopologicalUniqueness

variable {ι L V : Type*} [Fintype ι] [AddCommGroup L] (bL : Module.Basis ι ℤ L)
  [AddCommGroup V] [Module ℝ V] (bV : Module.Basis ι ℝ V)
  [TopologicalSpace V] [T2Space V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
  (f : L → ℝ) [IsLatticeSeminorm f]

/-- On any Hausdorff topological `ℝ`-vector space `V` with finite `ℝ`-basis `bV`,
`thurstonSeminorm bL bV f` is continuous. -/
theorem continuous_thurstonSeminorm : Continuous (thurstonSeminorm bL bV f) := by
  have : FiniteDimensional ℝ V := Module.Finite.of_basis bV
  exact (thurstonSeminorm bL bV f).continuous_of_finiteDimensional

/-- On any Hausdorff topological `ℝ`-vector space `V` with finite `ℝ`-basis `bV`, the degeneracy
subspace `Seminorm.ker (thurstonSeminorm bL bV f)` is closed in `V`. -/
theorem isClosed_ker_thurstonSeminorm :
    IsClosed (Seminorm.ker (thurstonSeminorm bL bV f) : Set V) :=
  Seminorm.isClosed_ker (continuous_thurstonSeminorm bL bV f)

/-- **Uniqueness of the Thurston seminorm extension.** Any continuous function `g : V → ℝ` on a
Hausdorff topological `ℝ`-vector space `V` that is positively homogeneous with respect to nonzero
natural scalars (`g (n • v) = n * g v` for `n ≠ 0`) and agrees with `f` on the embedded lattice `L`
equals `thurstonSeminorm bL bV f`. -/
theorem thurstonSeminorm_unique {j : L →+ V} (hj : ∀ i : ι, j (bL i) = bV i)
    {g : V → ℝ} (hg_cont : Continuous g)
    (hg_hom : ∀ (n : ℕ), n ≠ 0 → ∀ v : V, g ((n : ℝ) • v) = (n : ℝ) * g v)
    (hg_ext : ∀ x : L, g (j x) = f x) :
    g = thurstonSeminorm bL bV f := by
  have hp_cont : Continuous (thurstonSeminorm bL bV f) := continuous_thurstonSeminorm bL bV f
  let ratVec (q : ι → ℚ) : V := ∑ i : ι, (q i : ℝ) • bV i
  have hdense : DenseRange ratVec := by
    have heq : ratVec = ⇑bV.equivFunL.symm ∘ ratToRealPi ι := by
      ext q
      simp [ratVec, ratToRealPi]
    rw [heq]
    exact bV.equivFunL.symm.surjective.denseRange.comp
      (denseRange_ratToRealPi ι) bV.equivFunL.symm.continuous
  have hrat : ∀ q : ι → ℚ, g (ratVec q) = thurstonSeminorm bL bV f (ratVec q) := fun q ↦ by
    let D : ℕ := commonDen q
    have hD_pos : 0 < D := commonDen_pos q
    have hD_ne : D ≠ 0 := hD_pos.ne'
    let d : ι → ℤ := fun i ↦ ⌊q i * (D : ℚ)⌋
    have hd : ∀ i, (q i : ℝ) * (D : ℝ) = (d i : ℝ) := fun i ↦ by
      exact_mod_cast (cast_floor_mul_commonDen q i).symm
    have hj_sum : (D : ℝ) • ratVec q = j (∑ i : ι, d i • bL i) := by
      rw [map_sum]
      simp only [ratVec, Finset.smul_sum, smul_smul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_comm (D : ℝ), hd i, map_zsmul, hj i, Int.cast_smul_eq_zsmul]
    have hgD : (D : ℝ) * g (ratVec q) = f (∑ i : ι, d i • bL i) := by
      rw [← hg_hom D hD_ne, hj_sum, hg_ext]
    have hpD : (D : ℝ) * thurstonSeminorm bL bV f (ratVec q) = f (∑ i : ι, d i • bL i) := by
      have hps := map_smul_eq_mul (thurstonSeminorm bL bV f) (D : ℝ) (ratVec q)
      rw [Real.norm_of_nonneg (Nat.cast_nonneg D)] at hps
      rw [← hps, hj_sum, thurstonSeminorm_comp_lattice bL bV f hj]
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hD_ne) (hgD.trans hpD.symm)
  exact hdense.equalizer hg_cont hp_cont (funext hrat)

end TopologicalUniqueness

end ThurstonSeminormExtension

end PaperLib
