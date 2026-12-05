module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.Basic
public import Mathlib.Data.List.Chain
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.List.Pairwise
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Span.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# First Barycentric Subdivision of the Well-Rounded Minimal-Vector Poset

This `PaperLib` module develops the algebraic and combinatorial foundations of the first
barycentric subdivision $W'_N$ of the poset of well-rounded minimal-vector configurations,
establishing Brown--Ash--Soule pointwise cell-stabilizer rigidity, triviality of the induced
orientation character on every cell stabilizer, and the Soule--Ash factorial barycentric
subdivision cell-count bound, together with closed ground realizations over $\mathbb{Q}$ and
$\mathbb{Z}$ and explicit hypothesis-sharpness witnesses.

## Mathematical background and canonical references

- K. S. Brown (1982), *Cohomology of Groups*, Graduate Texts in Mathematics **87**, Springer,
  Chapter VII, Section 7 (Proposition 7.2 and Lemma 7.4): equivariant cell complexes and first
  barycentric subdivision eliminating cell inversions so setwise simplex stabilizers act
  pointwise with trivial orientation character.
- A. Ash (1984), *Small-dimensional classifying spaces for arithmetic subgroups of general
  linear groups*, Duke Math. J. **51**, 459--468, Section 2 (and Invent. Math. **41**, 1977,
  225--243): the well-rounded retract $W_N$ and its poset of minimal-vector configurations.
- C. Soule (1999), *Perfect forms and torsion in the homology of $\mathrm{GL}_N(\mathcal{O}_F)$*,
  J. Reine Angew. Math. **517**, 209--237, Section 2: orientation-preserving barycentric spine
  $W'_N(F)$ and explicit factorial cell bounds.

## Main declarations

- `Algebra.KTheory.BarycentSubdivWn.IsWellRoundedCfg`,
  `Algebra.KTheory.BarycentSubdivWn.isWellRoundedCfg_dim_le_card`,
  `Algebra.KTheory.BarycentSubdivWn.glLinRep`, `Algebra.KTheory.BarycentSubdivWn.actCfg`,
  `Algebra.KTheory.BarycentSubdivWn.isWellRoundedCfg_actCfg_iff`: well-rounded vector
  configurations in `Fin n → E`, spanning lower bound `n ≤ cfg.card`, linear representations, and
  equivariance of cardinality, strict inclusion, and well-roundedness.
- `Algebra.KTheory.BarycentSubdivWn.IsStrictCfgChain`, `Algebra.KTheory.BarycentSubdivWn.chainDim`,
  `Algebra.KTheory.BarycentSubdivWn.isStrictCfgChain_wellRounded_chainDim_le`,
  `Algebra.KTheory.BarycentSubdivWn.faceDelete`,
  `Algebra.KTheory.BarycentSubdivWn.faceDelete_faceDelete`: simplices of $W'_N$ as nonempty strict
  inclusion chains, cardinality monotonicity, kissing-number dimension bound, and simplicial faces.
- `Algebra.KTheory.BarycentSubdivWn.actChain`,
  `Algebra.KTheory.BarycentSubdivWn.IsSetwiseChainStabilizer`,
  `Algebra.KTheory.BarycentSubdivWn.IsPointwiseChainStabilizer`,
  `Algebra.KTheory.BarycentSubdivWn.pointwise_of_setwise_strict`,
  `Algebra.KTheory.BarycentSubdivWn.setwiseChainStabilizer_eq_inf_mulAction_stabilizer`,
  `Algebra.KTheory.BarycentSubdivWn.chainOrientationSign_eq_one_of_strict`: Brown--Ash--Soule
  pointwise rigidity, vertex-stabilizer intersection formula, and trivial orientation character.
- `Algebra.KTheory.BarycentSubdivWn.strictElemFlags`,
  `Algebra.KTheory.BarycentSubdivWn.strictTupleFlags`,
  `Algebra.KTheory.BarycentSubdivWn.simplexBaryFlags`,
  `Algebra.KTheory.BarycentSubdivWn.productBaryFlags`,
  `Algebra.KTheory.BarycentSubdivWn.one_le_factorial_pow`,
  `Algebra.KTheory.BarycentSubdivWn.soule_ash_barycentric_cell_bound`: exact flag and factorial
  barycentric counts `((k + 1)!)^dim` and global Soule--Ash subdivision cell bound.
- `Algebra.KTheory.BarycentSubdivWn.w2BaryEdge`, `Algebra.KTheory.BarycentSubdivWn.w3BaryTriangle`,
  `Algebra.KTheory.BarycentSubdivWn.unsubdivHexEdge2`,
  `Algebra.KTheory.BarycentSubdivWn.repeatedSqChain2`,
  `Algebra.KTheory.BarycentSubdivWn.collinearCfg2`, `Algebra.KTheory.BarycentSubdivWn.coplanarCfg3`,
  `Algebra.KTheory.BarycentSubdivWn.w2FlagChain`: closed ground realizations and sharpness.
-/

@[expose] public section

namespace Algebra.KTheory.BarycentSubdivWn

/-! ### Well-Rounded Minimal-Vector Configurations and Linear Poset Actions -/

/-- A finite vector configuration `cfg : Finset (Fin n → E)` is *well-rounded* over `E` if it
excludes `0`, is nonempty, and spans the full ambient module `Fin n → E`. -/
def IsWellRoundedCfg (E : Type*) [Semiring E] {n : ℕ} (cfg : Finset (Fin n → E)) : Prop :=
  (0 : Fin n → E) ∉ cfg ∧ cfg.Nonempty ∧ Submodule.span E (cfg : Set (Fin n → E)) = ⊤

/-- Explicit characterization of `IsWellRoundedCfg`. -/
theorem isWellRoundedCfg_iff (E : Type*) [Semiring E] {n : ℕ} (cfg : Finset (Fin n → E)) :
    IsWellRoundedCfg E cfg ↔
      (0 : Fin n → E) ∉ cfg ∧ cfg.Nonempty ∧ Submodule.span E (cfg : Set (Fin n → E)) = ⊤ :=
  Iff.rfl

/-- Every well-rounded configuration excludes the zero vector. -/
theorem isWellRoundedCfg_zero_notMem {E : Type*} [Semiring E] {n : ℕ}
    {cfg : Finset (Fin n → E)} (h : IsWellRoundedCfg E cfg) : (0 : Fin n → E) ∉ cfg := h.1

/-- Every well-rounded configuration is nonempty. -/
theorem isWellRoundedCfg_nonempty {E : Type*} [Semiring E] {n : ℕ}
    {cfg : Finset (Fin n → E)} (h : IsWellRoundedCfg E cfg) : cfg.Nonempty := h.2.1

/-- Every well-rounded configuration spans the full module `Fin n → E`. -/
theorem isWellRoundedCfg_span_eq_top {E : Type*} [Semiring E] {n : ℕ}
    {cfg : Finset (Fin n → E)} (h : IsWellRoundedCfg E cfg) :
    Submodule.span E (cfg : Set (Fin n → E)) = ⊤ := h.2.2

/-- Every well-rounded configuration has cardinality at least `1`. -/
theorem isWellRoundedCfg_one_le_card {E : Type*} [Semiring E] {n : ℕ}
    {cfg : Finset (Fin n → E)} (h : IsWellRoundedCfg E cfg) : 1 ≤ cfg.card :=
  Finset.Nonempty.card_pos h.2.1

/-- Over any semiring satisfying `StrongRankCondition`, a well-rounded configuration in
`Fin n → E` has cardinality at least `n`. -/
theorem isWellRoundedCfg_dim_le_card {E : Type*} [Semiring E] [StrongRankCondition E]
    {n : ℕ} {cfg : Finset (Fin n → E)} (h : IsWellRoundedCfg E cfg) : n ≤ cfg.card := by
  classical
  have htop : Module.finrank E (⊤ : Submodule E (Fin n → E)) = n := by
    rw [finrank_top, Module.finrank_fin_fun]
  have hle := finrank_span_le_card (R := E) (cfg : Set (Fin n → E))
  rw [isWellRoundedCfg_span_eq_top h, htop, Finset.toFinset_coe] at hle
  exact hle

/-- Enlarging a well-rounded configuration by nonzero vectors preserves well-roundedness. -/
theorem isWellRoundedCfg_mono {E : Type*} [Semiring E] {n : ℕ}
    {cfg₁ cfg₂ : Finset (Fin n → E)} (h₁ : IsWellRoundedCfg E cfg₁)
    (hsub : cfg₁ ⊆ cfg₂) (hzero : (0 : Fin n → E) ∉ cfg₂) : IsWellRoundedCfg E cfg₂ := by
  refine ⟨hzero, (isWellRoundedCfg_nonempty h₁).mono hsub, ?_⟩
  apply top_unique
  rw [← isWellRoundedCfg_span_eq_top h₁]
  exact Submodule.span_mono (Finset.coe_subset.mpr hsub)

/-- Canonical left linear representation of `Matrix.GeneralLinearGroup (Fin n) R` on `Fin n → E`
over an `R`-algebra `E`, acting by matrix-vector multiplication along `algebraMap R E`. -/
def glLinRep (R E : Type*) [CommRing R] [CommRing E] [Algebra R E] (n : ℕ) :
    Matrix.GeneralLinearGroup (Fin n) R →* ((Fin n → E) ≃ₗ[E] (Fin n → E)) where
  toFun g := (Matrix.GeneralLinearGroup.toLin
    (Matrix.GeneralLinearGroup.map (algebraMap R E) g)).toLinearEquiv
  map_one' := by
    ext v i
    simp
  map_mul' g₁ g₂ := by
    ext v i
    simp [Matrix.mulVec_mulVec]

/-- Evaluation of `glLinRep` on a vector `v : Fin n → E` via `Matrix.mulVec`. -/
@[scoped simp] theorem glLinRep_apply (R E : Type*) [CommRing R] [CommRing E] [Algebra R E]
    (n : ℕ) (g : Matrix.GeneralLinearGroup (Fin n) R) (v : Fin n → E) :
    glLinRep R E n g v = Matrix.mulVec (g.val.map (algebraMap R E)) v := rfl

/-- The identity matrix acts as the identity linear equivalence under `glLinRep`. -/
@[scoped simp] theorem glLinRep_one (R E : Type*) [CommRing R] [CommRing E] [Algebra R E] (n : ℕ) :
    glLinRep R E n 1 = 1 := map_one (glLinRep R E n)

section ConfigAction
variable {E V G : Type*} [Semiring E] [AddCommMonoid V] [Module E V] [DecidableEq V] [Group G]

/-- Image action of a group `G` on finite vector configurations `Finset V` along `ρ`. -/
def actCfg (ρ : G →* (V ≃ₗ[E] V)) (g : G) (cfg : Finset V) : Finset V := cfg.image (ρ g)

/-- Membership in `actCfg ρ g cfg` pulled back along `ρ g⁻¹`. -/
theorem mem_actCfg_iff (ρ : G →* (V ≃ₗ[E] V)) (g : G) (cfg : Finset V) (v : V) :
    v ∈ actCfg ρ g cfg ↔ ρ g⁻¹ v ∈ cfg := by
  simp only [actCfg, Finset.mem_image]
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hinv : ρ g⁻¹ (ρ g u) = u := by
      change (ρ g⁻¹ * ρ g) u = u
      rw [← map_mul, inv_mul_cancel, map_one]
      rfl
    rwa [hinv]
  · intro hv
    refine ⟨ρ g⁻¹ v, hv, ?_⟩
    change (ρ g * ρ g⁻¹) v = v
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl

/-- Image membership equivalence `ρ g v ∈ actCfg ρ g cfg ↔ v ∈ cfg`. -/
@[scoped simp] theorem apply_mem_actCfg_iff (ρ : G →* (V ≃ₗ[E] V)) (g : G) (cfg : Finset V)
    (v : V) : ρ g v ∈ actCfg ρ g cfg ↔ v ∈ cfg := by
  simp only [actCfg, Finset.mem_image]
  exact ⟨fun ⟨u, hu, huv⟩ ↦ (ρ g).injective huv ▸ hu, fun hv ↦ ⟨v, hv, rfl⟩⟩

/-- `actCfg` preserves the empty configuration. -/
@[scoped simp] theorem actCfg_empty (ρ : G →* (V ≃ₗ[E] V)) (g : G) : actCfg ρ g ∅ = ∅ :=
  Finset.image_empty (ρ g)

/-- `actCfg` on a singleton configuration applies `ρ g` to its sole vector. -/
@[scoped simp] theorem actCfg_singleton (ρ : G →* (V ≃ₗ[E] V)) (g : G) (v : V) :
    actCfg ρ g {v} = {ρ g v} := Finset.image_singleton (ρ g) v

/-- `actCfg` commutes with `insert`. -/
theorem actCfg_insert (ρ : G →* (V ≃ₗ[E] V)) (g : G) (v : V) (cfg : Finset V) :
    actCfg ρ g (insert v cfg) = insert (ρ g v) (actCfg ρ g cfg) := Finset.image_insert (ρ g) v cfg

/-- `actCfg` distributes over finite unions. -/
theorem actCfg_union (ρ : G →* (V ≃ₗ[E] V)) (g : G) (cfg₁ cfg₂ : Finset V) :
    actCfg ρ g (cfg₁ ∪ cfg₂) = actCfg ρ g cfg₁ ∪ actCfg ρ g cfg₂ := Finset.image_union cfg₁ cfg₂

/-- Identity group action law `actCfg ρ 1 cfg = cfg`. -/
@[scoped simp] theorem actCfg_one (ρ : G →* (V ≃ₗ[E] V)) (cfg : Finset V) :
    actCfg ρ 1 cfg = cfg := by
  ext v
  simp [actCfg]

/-- Associative group action law `actCfg ρ (g₁ * g₂) cfg = actCfg ρ g₁ (actCfg ρ g₂ cfg)`. -/
theorem actCfg_mul (ρ : G →* (V ≃ₗ[E] V)) (g₁ g₂ : G) (cfg : Finset V) :
    actCfg ρ (g₁ * g₂) cfg = actCfg ρ g₁ (actCfg ρ g₂ cfg) := by
  simp only [actCfg, Finset.image_image]
  congr 1
  ext v
  rw [map_mul]
  rfl

/-- Left inverse cancellation for `actCfg`. -/
@[scoped simp] theorem actCfg_inv_cancel_left (ρ : G →* (V ≃ₗ[E] V)) (g : G) (cfg : Finset V) :
    actCfg ρ g⁻¹ (actCfg ρ g cfg) = cfg := by rw [← actCfg_mul, inv_mul_cancel, actCfg_one]

/-- Right inverse cancellation for `actCfg`. -/
@[scoped simp] theorem actCfg_inv_cancel_right (ρ : G →* (V ≃ₗ[E] V)) (g : G) (cfg : Finset V) :
    actCfg ρ g (actCfg ρ g⁻¹ cfg) = cfg := by rw [← actCfg_mul, mul_inv_cancel, actCfg_one]

/-- For every `g : G`, `actCfg ρ g` is injective on `Finset V`. -/
theorem actCfg_injective (ρ : G →* (V ≃ₗ[E] V)) (g : G) : Function.Injective (actCfg ρ g) := by
  intro cfg₁ cfg₂ h
  simpa using congrArg (actCfg ρ g⁻¹) h

/-- Bundled `MulAction G (Finset V)` induced by `actCfg ρ`. -/
@[instance_reducible] def cfgMulAction (ρ : G →* (V ≃ₗ[E] V)) : MulAction G (Finset V) where
  smul := actCfg ρ
  one_smul := actCfg_one ρ
  mul_smul := actCfg_mul ρ

/-- Cardinality invariance of `actCfg ρ g cfg` via injectivity of `ρ g`. -/
@[scoped simp] theorem card_actCfg (ρ : G →* (V ≃ₗ[E] V)) (g : G) (cfg : Finset V) :
    (actCfg ρ g cfg).card = cfg.card := Finset.card_image_of_injective cfg (ρ g).injective

/-- `actCfg ρ g` preserves and reflects non-strict inclusion of configurations. -/
theorem actCfg_subset_iff (ρ : G →* (V ≃ₗ[E] V)) (g : G) (cfg₁ cfg₂ : Finset V) :
    cfg₁ ⊆ cfg₂ ↔ actCfg ρ g cfg₁ ⊆ actCfg ρ g cfg₂ := by
  refine ⟨fun h ↦ Finset.image_subset_image h, fun h ↦ ?_⟩
  have h' : actCfg ρ g⁻¹ (actCfg ρ g cfg₁) ⊆ actCfg ρ g⁻¹ (actCfg ρ g cfg₂) :=
    Finset.image_subset_image h
  rwa [actCfg_inv_cancel_left, actCfg_inv_cancel_left] at h'

/-- `actCfg ρ g` preserves and reflects strict inclusion `cfg₁ ⊂ cfg₂` in the poset. -/
theorem actCfg_ssubset_iff (ρ : G →* (V ≃ₗ[E] V)) (g : G) (cfg₁ cfg₂ : Finset V) :
    cfg₁ ⊂ cfg₂ ↔ actCfg ρ g cfg₁ ⊂ actCfg ρ g cfg₂ := by
  rw [Finset.ssubset_iff_subset_ne, Finset.ssubset_iff_subset_ne, ← actCfg_subset_iff ρ g]
  exact and_congr_right' (actCfg_injective ρ g).ne_iff.symm

/-- Linear span equivariance under `actCfg ρ g`. -/
theorem span_actCfg_eq_map (ρ : G →* (V ≃ₗ[E] V)) (g : G) (cfg : Finset V) :
    Submodule.span E ((actCfg ρ g cfg : Finset V) : Set V) =
      (Submodule.span E (cfg : Set V)).map (ρ g).toLinearMap := by
  rw [actCfg, Finset.coe_image, LinearMap.map_span]
  rfl

end ConfigAction

/-- Equivariance of well-roundedness under `actCfg ρ g`. -/
theorem isWellRoundedCfg_actCfg_iff {E G : Type*} [Semiring E] [DecidableEq E] [Group G]
    {n : ℕ} (ρ : G →* ((Fin n → E) ≃ₗ[E] (Fin n → E))) (g : G) (cfg : Finset (Fin n → E)) :
    IsWellRoundedCfg E (actCfg ρ g cfg) ↔ IsWellRoundedCfg E cfg := by
  have hzero : (0 : Fin n → E) ∈ actCfg ρ g cfg ↔ (0 : Fin n → E) ∈ cfg := by
    rw [mem_actCfg_iff, map_zero]
  have hne : (actCfg ρ g cfg).Nonempty ↔ cfg.Nonempty := Finset.image_nonempty
  have hspan : Submodule.span E ((actCfg ρ g cfg : Finset (Fin n → E)) : Set (Fin n → E)) = ⊤ ↔
      Submodule.span E (cfg : Set (Fin n → E)) = ⊤ := by
    rw [span_actCfg_eq_map]
    constructor
    · intro htop
      ext v
      simp only [Submodule.mem_top, iff_true]
      have hv : ρ g v ∈
          Submodule.map (ρ g).toLinearMap (Submodule.span E (cfg : Set (Fin n → E))) := by
        rw [htop]
        trivial
      rcases Submodule.mem_map.mp hv with ⟨u, hu, huv⟩
      exact (ρ g).injective huv ▸ hu
    · intro htop
      rw [htop]
      ext v
      simp only [Submodule.mem_map, Submodule.mem_top, true_and, iff_true]
      exact ⟨(ρ g).symm v, (ρ g).apply_symm_apply v⟩
  simp only [IsWellRoundedCfg, hzero, hne, hspan]

/-! ### First Barycentric Subdivision $W'_N$: Strict Chains and Simplicial Face Operators -/

/-- A list of finite configurations `chain : List (Finset V)` is a *strict configuration chain*
(representing a simplex of $W'_N$) if it is nonempty and pairwise strictly increasing under `⊂`. -/
def IsStrictCfgChain {V : Type*} (chain : List (Finset V)) : Prop :=
  chain ≠ [] ∧ List.Pairwise (· ⊂ ·) chain

/-- Explicit characterization of `IsStrictCfgChain`. -/
theorem isStrictCfgChain_iff {V : Type*} (chain : List (Finset V)) :
    IsStrictCfgChain chain ↔ chain ≠ [] ∧ List.Pairwise (· ⊂ ·) chain := Iff.rfl

private theorem bsw_pairwise_ssubset_iff_isChain :
    ∀ {V : Type*} (chain : List (Finset V)),
      List.Pairwise (· ⊂ ·) chain ↔ chain.IsChain (· ⊂ ·)
  | _, [] => by simp
  | _, [_] => by simp
  | _, c₁ :: c₂ :: tl => by
    rw [List.pairwise_cons, List.isChain_cons_cons, bsw_pairwise_ssubset_iff_isChain (c₂ :: tl)]
    refine ⟨fun ⟨hall, hch⟩ ↦ ⟨hall c₂ List.mem_cons_self, hch⟩, fun ⟨hc₁₂, hch⟩ ↦ ⟨?_, hch⟩⟩
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hdtl
    · exact hc₁₂
    · have hpw := (bsw_pairwise_ssubset_iff_isChain (c₂ :: tl)).mpr hch
      rw [List.pairwise_cons] at hpw
      exact LT.lt.trans hc₁₂ (hpw.1 d hdtl)

/-- Equivalence of `IsStrictCfgChain` with adjacent strict inclusions `List.IsChain (· ⊂ ·)`. -/
theorem isStrictCfgChain_iff_isChain {V : Type*} (chain : List (Finset V)) :
    IsStrictCfgChain chain ↔ chain ≠ [] ∧ chain.IsChain (· ⊂ ·) := by
  rw [IsStrictCfgChain, bsw_pairwise_ssubset_iff_isChain]

/-- Every singleton configuration list `[cfg]` is a strict `0`-simplex chain. -/
theorem isStrictCfgChain_singleton {V : Type*} (cfg : Finset V) : IsStrictCfgChain [cfg] :=
  ⟨List.cons_ne_nil cfg ([] : List (Finset V)), List.pairwise_singleton (· ⊂ ·) cfg⟩

/-- Every strict inclusion `c₁ ⊂ c₂` defines a `1`-simplex `[c₁, c₂]` in $W'_N$. -/
theorem isStrictCfgChain_pair {V : Type*} (c₁ c₂ : Finset V) (h : c₁ ⊂ c₂) :
    IsStrictCfgChain [c₁, c₂] := by
  refine ⟨List.cons_ne_nil c₁ ([c₂] : List (Finset V)), ?_⟩
  rw [List.pairwise_cons]
  refine ⟨?_, List.pairwise_singleton (· ⊂ ·) c₂⟩
  intro d hd
  rcases List.mem_singleton.mp hd with rfl
  exact h

/-- Every strict configuration chain has length at least `1`. -/
theorem isStrictCfgChain_one_le_length {V : Type*} {chain : List (Finset V)}
    (h : IsStrictCfgChain chain) : 1 ≤ chain.length := List.length_pos_iff.mpr h.1

/-- Strict cardinality monotonicity along any strict configuration chain. -/
theorem isStrictCfgChain_pairwise_card_lt {V : Type*} {chain : List (Finset V)}
    (h : IsStrictCfgChain chain) : List.Pairwise (· < ·) (chain.map Finset.card) :=
  List.pairwise_map.mpr (h.2.imp fun hss ↦ Finset.card_lt_card hss)

/-- Distinct vertices in a strict configuration chain have pairwise distinct cardinalities. -/
theorem isStrictCfgChain_nodup_cards {V : Type*} {chain : List (Finset V)}
    (h : IsStrictCfgChain chain) : (chain.map Finset.card).Nodup :=
  (isStrictCfgChain_pairwise_card_lt h).imp ne_of_lt

/-- All vertices in a strict configuration chain are pairwise distinct (`chain.Nodup`). -/
theorem isStrictCfgChain_nodup {V : Type*} {chain : List (Finset V)}
    (h : IsStrictCfgChain chain) : chain.Nodup :=
  List.Nodup.of_map Finset.card (isStrictCfgChain_nodup_cards h)

private theorem bsw_pairwise_ssubset_eq_of_card_eq {V : Type*} :
    ∀ {chain : List (Finset V)}, List.Pairwise (· ⊂ ·) chain →
      ∀ {c₁ c₂ : Finset V}, c₁ ∈ chain → c₂ ∈ chain → c₁.card = c₂.card → c₁ = c₂
  | [], _, _, _, h₁, _, _ => nomatch h₁
  | d :: tl, hpw, c₁, c₂, h₁, h₂, hcard => by
    rw [List.pairwise_cons] at hpw
    rcases List.mem_cons.mp h₁ with rfl | h₁tl
    · rcases List.mem_cons.mp h₂ with rfl | h₂tl
      · rfl
      · exact absurd hcard (ne_of_lt (Finset.card_lt_card (hpw.1 c₂ h₂tl)))
    · rcases List.mem_cons.mp h₂ with rfl | h₂tl
      · exact absurd hcard.symm (ne_of_lt (Finset.card_lt_card (hpw.1 c₁ h₁tl)))
      · exact bsw_pairwise_ssubset_eq_of_card_eq hpw.2 h₁tl h₂tl hcard

/-- Fundamental cardinality rigidity along a strict configuration chain: any two members of `chain`
having equal cardinality are identical. -/
theorem isStrictCfgChain_eq_of_mem_of_card_eq {V : Type*} {chain : List (Finset V)}
    (h : IsStrictCfgChain chain) {c₁ c₂ : Finset V}
    (h₁ : c₁ ∈ chain) (h₂ : c₂ ∈ chain) (hcard : c₁.card = c₂.card) : c₁ = c₂ :=
  bsw_pairwise_ssubset_eq_of_card_eq h.2 h₁ h₂ hcard

/-- Simplicial dimension of a configuration chain (`0` on `[]` and `[c]`, `k` on `k + 1` steps). -/
def chainDim {V : Type*} : List (Finset V) → ℕ
  | [] => 0
  | _ :: tail => tail.length

/-- Simplicial dimension of the empty list is `0`. -/
@[scoped simp] theorem chainDim_nil {V : Type*} : chainDim ([] : List (Finset V)) = 0 := rfl

/-- Simplicial dimension of a singleton `0`-simplex `[cfg]` is `0`. -/
@[scoped simp] theorem chainDim_singleton {V : Type*} (cfg : Finset V) : chainDim [cfg] = 0 := rfl

/-- Simplicial dimension steps up by `1` upon prepending to a nonempty chain. -/
@[scoped simp] theorem chainDim_cons_cons {V : Type*} (c₁ c₂ : Finset V) (tail : List (Finset V)) :
    chainDim (c₁ :: c₂ :: tail) = chainDim (c₂ :: tail) + 1 := rfl

/-- For any nonempty chain, `chainDim chain + 1 = chain.length`. -/
theorem chainDim_add_one {V : Type*} {chain : List (Finset V)} (hne : chain ≠ []) :
    chainDim chain + 1 = chain.length := by
  cases chain with
  | nil => exact absurd rfl hne
  | cons _ _ => rfl

/-- Guarded subtraction formula `chainDim chain = chain.length - 1` when `1 ≤ chain.length`. -/
theorem chainDim_eq_length_sub_one {V : Type*} {chain : List (Finset V)}
    (hlen : 1 ≤ chain.length) : chainDim chain = chain.length - 1 := by
  cases chain with
  | nil => exact absurd hlen (Nat.not_succ_le_zero 0)
  | cons _ _ => rfl

private theorem bsw_pairwise_lt_length_bound :
    ∀ (l : List ℕ) (a b : ℕ), l ≠ [] → List.Pairwise (· < ·) l →
      (∀ x ∈ l, a ≤ x) → (∀ x ∈ l, x ≤ b) → a + l.length ≤ b + 1
  | [], _, _, hne, _, _, _ => absurd rfl hne
  | [x], a, b, _, _, hlo, hhi => by
    have ha : a ≤ x := hlo x (List.mem_singleton.mpr rfl)
    have hb : x ≤ b := hhi x (List.mem_singleton.mpr rfl)
    simp only [List.length_singleton]
    omega
  | x :: y :: tl, a, b, _, hpw, hlo, hhi => by
    rw [List.pairwise_cons] at hpw
    have ha : a ≤ x := hlo x List.mem_cons_self
    have ih := bsw_pairwise_lt_length_bound (y :: tl) (x + 1) b (List.cons_ne_nil y tl) hpw.2
      (fun z hz ↦ hpw.1 z hz) (fun z hz ↦ hhi z (List.mem_cons_of_mem x hz))
    simp only [List.length_cons] at ih ⊢
    omega

/-- Uniform cardinality bounds `n ≤ c.card ≤ M` along any strict configuration chain force
`chain.length ≤ M - n + 1` and `chainDim chain ≤ M - n`. -/
theorem isStrictCfgChain_length_le_of_card_bounds {V : Type*} {chain : List (Finset V)}
    (h : IsStrictCfgChain chain) {n M : ℕ} (hnM : n ≤ M)
    (hlo : ∀ c ∈ chain, n ≤ c.card) (hhi : ∀ c ∈ chain, c.card ≤ M) :
    chain.length ≤ M - n + 1 ∧ chainDim chain ≤ M - n := by
  have hmap_ne : chain.map Finset.card ≠ [] := fun hm ↦ h.1 (List.map_eq_nil_iff.mp hm)
  have hlo_map : ∀ x ∈ chain.map Finset.card, n ≤ x := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩
    exact hlo c hc
  have hhi_map : ∀ x ∈ chain.map Finset.card, x ≤ M := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩
    exact hhi c hc
  have hbound := bsw_pairwise_lt_length_bound (chain.map Finset.card) n M
    hmap_ne (isStrictCfgChain_pairwise_card_lt h) hlo_map hhi_map
  rw [List.length_map] at hbound
  have hdim := chainDim_add_one h.1
  have hsub : M - n + n = M := Nat.sub_add_cancel hnM
  constructor
  · omega
  · omega

/-- Kissing-number dimension bound for $W'_N$: if every vertex of a strict configuration chain is
well-rounded in `Fin n → E` and has cardinality at most `M` (`n ≤ M`), then
`chain.length ≤ M - n + 1` and `chainDim chain ≤ M - n`. -/
theorem isStrictCfgChain_wellRounded_chainDim_le {E : Type*} [Semiring E] [StrongRankCondition E]
    {n M : ℕ} (hnM : n ≤ M) {chain : List (Finset (Fin n → E))} (h : IsStrictCfgChain chain)
    (hwr : ∀ c ∈ chain, IsWellRoundedCfg E c) (hhi : ∀ c ∈ chain, c.card ≤ M) :
    chain.length ≤ M - n + 1 ∧ chainDim chain ≤ M - n :=
  isStrictCfgChain_length_le_of_card_bounds h hnM
    (fun c hc ↦ isWellRoundedCfg_dim_le_card (hwr c hc)) hhi

/-- Simplicial `i`-th face operator deleting the `i`-th configuration from `chain`. -/
def faceDelete {V : Type*} (chain : List (Finset V)) (i : ℕ) : List (Finset V) := chain.eraseIdx i

/-- Deleting the `0`-th vertex drops the head of a nonempty chain. -/
@[scoped simp] theorem faceDelete_zero_cons {V : Type*} (c : Finset V) (tail : List (Finset V)) :
    faceDelete (c :: tail) 0 = tail := rfl

/-- Deleting vertex `i + 1` preserves the head and deletes vertex `i` of the tail. -/
@[scoped simp] theorem faceDelete_succ_cons {V : Type*} (c : Finset V) (tail : List (Finset V))
    (i : ℕ) : faceDelete (c :: tail) (i + 1) = c :: faceDelete tail i := rfl

/-- Deleting an in-range vertex reduces chain length by exactly `1`. -/
theorem length_faceDelete_add_one {V : Type*} {chain : List (Finset V)} {i : ℕ}
    (hi : i < chain.length) : (faceDelete chain i).length + 1 = chain.length := by
  rw [faceDelete, List.length_eraseIdx_of_lt hi]
  omega

/-- Deleting an in-range vertex of a chain of length at least `2` preserves `IsStrictCfgChain`. -/
theorem isStrictCfgChain_faceDelete {V : Type*} {chain : List (Finset V)} {i : ℕ}
    (h : IsStrictCfgChain chain) (hlen : 2 ≤ chain.length) (hi : i < chain.length) :
    IsStrictCfgChain (faceDelete chain i) := by
  refine ⟨?_, h.2.eraseIdx i⟩
  have hfl := length_faceDelete_add_one hi
  intro hnil
  rw [hnil, List.length_nil] at hfl
  omega

/-- Deleting an in-range vertex of a chain of length at least `2` drops `chainDim` by `1`. -/
theorem chainDim_faceDelete_add_one {V : Type*} {chain : List (Finset V)} {i : ℕ}
    (hlen : 2 ≤ chain.length) (hi : i < chain.length) :
    chainDim (faceDelete chain i) + 1 = chainDim chain := by
  have hfl := length_faceDelete_add_one hi
  have hne : chain ≠ [] := by
    intro hc
    rw [hc, List.length_nil] at hlen
    omega
  have hfne : faceDelete chain i ≠ [] := by
    intro hfc
    rw [hfc, List.length_nil] at hfl
    omega
  have hd1 := chainDim_add_one hne
  have hd2 := chainDim_add_one hfne
  omega

private theorem bsw_eraseIdx_comm :
    ∀ {α : Type*} (l : List α) (i k : ℕ),
      i ≤ k → k + 1 < l.length → (l.eraseIdx (k + 1)).eraseIdx i = (l.eraseIdx i).eraseIdx k
  | _, [], _, _, _, hkl => absurd hkl (Nat.not_lt_zero _)
  | _, _ :: _, 0, _, _, _ => rfl
  | _, _ :: _, i + 1, 0, hik, _ => absurd hik (Nat.not_succ_le_zero i)
  | _, a :: tl, i + 1, k + 1, hik, hkl => by
    simp only [List.length_cons, Nat.add_lt_add_iff_right] at hkl
    change a :: ((tl.eraseIdx (k + 1)).eraseIdx i) = a :: ((tl.eraseIdx i).eraseIdx k)
    rw [bsw_eraseIdx_comm tl i k (Nat.le_of_succ_le_succ hik) hkl]

/-- Simplicial face identity: for `i < j < chain.length` (`1 ≤ j`), deleting vertex `j` and then
vertex `i` equals deleting vertex `i` and then vertex `j - 1`. -/
theorem faceDelete_faceDelete {V : Type*} (chain : List (Finset V)) {i j : ℕ}
    (hj : 1 ≤ j) (hij : i < j) (hjl : j < chain.length) :
    faceDelete (faceDelete chain j) i = faceDelete (faceDelete chain i) (j - 1) := by
  have hj_eq : j - 1 + 1 = j := Nat.sub_add_cancel hj
  have hik : i ≤ j - 1 := by omega
  have hkl : j - 1 + 1 < chain.length := by rwa [hj_eq]
  simpa only [faceDelete, hj_eq] using bsw_eraseIdx_comm chain i (j - 1) hik hkl

/-! ### Brown--Ash--Soule Pointwise Stabilizer Rigidity and Trivial Orientation Character -/

private theorem bsw_toFinset_map {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (l : List α) : (l.map f).toFinset = l.toFinset.image f := by
  ext b
  simp

private theorem bsw_forall_eq_iff_map_eq_self {α : Type*} (f : α → α) :
    ∀ (l : List α), (∀ a ∈ l, f a = a) ↔ l.map f = l
  | [] => by simp
  | _ :: tl => by
    simp only [List.mem_cons, forall_eq_or_imp, List.map_cons, List.cons.injEq]
    exact and_congr_right' (bsw_forall_eq_iff_map_eq_self f tl)

private theorem bsw_mem_finset_inf_subgroup {G α : Type*} [Group G] (s : Finset α)
    (f : α → Subgroup G) (g : G) : g ∈ s.inf f ↔ ∀ a ∈ s, g ∈ f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' _ ih => simp [Subgroup.mem_inf, ih]

section ChainStabilizers
variable {E V G : Type*} [Semiring E] [AddCommMonoid V] [Module E V] [DecidableEq V] [Group G]

/-- Induced left action of `G` on configuration chains by mapping `actCfg ρ g` vertexwise. -/
def actChain (ρ : G →* (V ≃ₗ[E] V)) (g : G) (chain : List (Finset V)) : List (Finset V) :=
  chain.map (actCfg ρ g)

/-- `actChain` on the empty list. -/
@[scoped simp] theorem actChain_nil (ρ : G →* (V ≃ₗ[E] V)) (g : G) :
    actChain ρ g ([] : List (Finset V)) = [] := rfl

/-- `actChain` on a `cons` cell applies `actCfg ρ g` to the head and recurses on the tail. -/
@[scoped simp] theorem actChain_cons (ρ : G →* (V ≃ₗ[E] V)) (g : G) (c : Finset V)
    (tail : List (Finset V)) :
    actChain ρ g (c :: tail) = actCfg ρ g c :: actChain ρ g tail := rfl

/-- `actChain` preserves chain length. -/
@[scoped simp] theorem length_actChain (ρ : G →* (V ≃ₗ[E] V)) (g : G) (chain : List (Finset V)) :
    (actChain ρ g chain).length = chain.length := List.length_map (actCfg ρ g)

/-- Identity group action law on chains. -/
@[scoped simp] theorem actChain_one (ρ : G →* (V ≃ₗ[E] V)) (chain : List (Finset V)) :
    actChain ρ 1 chain = chain := by
  induction chain with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- Associative group action law on chains. -/
theorem actChain_mul (ρ : G →* (V ≃ₗ[E] V)) (g₁ g₂ : G) (chain : List (Finset V)) :
    actChain ρ (g₁ * g₂) chain = actChain ρ g₁ (actChain ρ g₂ chain) := by
  induction chain with
  | nil => rfl
  | cons _ _ ih => simp [actCfg_mul, ih]

/-- Equivariance of simplicial face deletion under `actChain`. -/
theorem actChain_faceDelete (ρ : G →* (V ≃ₗ[E] V)) (g : G) (chain : List (Finset V)) (i : ℕ) :
    actChain ρ g (faceDelete chain i) = faceDelete (actChain ρ g chain) i := by
  induction chain generalizing i with
  | nil => rfl
  | cons _ _ ih =>
    cases i with
    | zero => rfl
    | succ j => simp [ih j]

/-- `actChain ρ g` preserves and reflects `IsStrictCfgChain`. -/
theorem isStrictCfgChain_actChain_iff (ρ : G →* (V ≃ₗ[E] V)) (g : G) (chain : List (Finset V)) :
    IsStrictCfgChain (actChain ρ g chain) ↔ IsStrictCfgChain chain := by
  simp only [IsStrictCfgChain, actChain, ne_eq, List.map_eq_nil_iff, List.pairwise_map]
  exact and_congr_right' ⟨fun h ↦ h.imp fun hss ↦ (actCfg_ssubset_iff ρ g _ _).mpr hss,
    fun h ↦ h.imp fun hss ↦ (actCfg_ssubset_iff ρ g _ _).mp hss⟩

/-- Setwise simplex stabilizer condition: `g` preserves `chain.toFinset`. -/
def IsSetwiseChainStabilizer (ρ : G →* (V ≃ₗ[E] V)) (g : G) (chain : List (Finset V)) : Prop :=
  (actChain ρ g chain).toFinset = chain.toFinset

/-- Pointwise simplex stabilizer condition: `g` fixes every vertex `c ∈ chain` individually. -/
def IsPointwiseChainStabilizer (ρ : G →* (V ≃ₗ[E] V)) (g : G) (chain : List (Finset V)) : Prop :=
  ∀ c ∈ chain, actCfg ρ g c = c

/-- Because `actCfg ρ g` is injective on `Finset V`, stabilizing `chain.toFinset` setwise is
equivalent to mapping every member `c ∈ chain` back into `chain`. -/
theorem isSetwiseChainStabilizer_iff_mem (ρ : G →* (V ≃ₗ[E] V)) (g : G) (chain : List (Finset V)) :
    IsSetwiseChainStabilizer ρ g chain ↔ ∀ c ∈ chain, actCfg ρ g c ∈ chain := by
  rw [IsSetwiseChainStabilizer, actChain, bsw_toFinset_map]
  constructor
  · intro h c hc
    have hmem : actCfg ρ g c ∈ chain.toFinset.image (actCfg ρ g) :=
      Finset.mem_image_of_mem (actCfg ρ g) (List.mem_toFinset.mpr hc)
    exact List.mem_toFinset.mp (h ▸ hmem)
  · intro h
    apply Finset.eq_of_subset_of_card_le
    · intro d hd
      rcases Finset.mem_image.mp hd with ⟨c, hc, rfl⟩
      exact List.mem_toFinset.mpr (h c (List.mem_toFinset.mp hc))
    · rw [Finset.card_image_of_injective _ (actCfg_injective ρ g)]

/-- Equivalence between `IsPointwiseChainStabilizer ρ g chain` and `actChain ρ g chain = chain`. -/
theorem isPointwiseChainStabilizer_iff_actChain_eq (ρ : G →* (V ≃ₗ[E] V)) (g : G)
    (chain : List (Finset V)) :
    IsPointwiseChainStabilizer ρ g chain ↔ actChain ρ g chain = chain :=
  bsw_forall_eq_iff_map_eq_self (actCfg ρ g) chain

/-- The identity element `1 : G` stabilizes every chain setwise. -/
theorem isSetwiseChainStabilizer_one (ρ : G →* (V ≃ₗ[E] V)) (chain : List (Finset V)) :
    IsSetwiseChainStabilizer ρ 1 chain := by rw [IsSetwiseChainStabilizer, actChain_one]

/-- The identity element `1 : G` stabilizes every chain pointwise. -/
theorem isPointwiseChainStabilizer_one (ρ : G →* (V ≃ₗ[E] V)) (chain : List (Finset V)) :
    IsPointwiseChainStabilizer ρ 1 chain := fun c _ ↦ actCfg_one ρ c

/-- Pointwise stabilization implies setwise stabilization on any chain. -/
theorem isPointwiseChainStabilizer_toSetwise {ρ : G →* (V ≃ₗ[E] V)} {g : G}
    {chain : List (Finset V)} (h : IsPointwiseChainStabilizer ρ g chain) :
    IsSetwiseChainStabilizer ρ g chain := by
  rw [IsSetwiseChainStabilizer, (isPointwiseChainStabilizer_iff_actChain_eq ρ g chain).mp h]

/-- **Brown--Ash--Soule Pointwise Rigidity Theorem** (membership form, Brown Ch. VII Prop. 7.2 &
Ash Section 2): if `chain` is a strict configuration chain and `g : G` maps every vertex of `chain`
into `chain`, then `g` fixes every vertex of `chain` individually. -/
theorem pointwise_of_mem_strict (ρ : G →* (V ≃ₗ[E] V)) {g : G} {chain : List (Finset V)}
    (hchain : IsStrictCfgChain chain) (hmem : ∀ c ∈ chain, actCfg ρ g c ∈ chain) :
    IsPointwiseChainStabilizer ρ g chain :=
  fun c hc ↦ isStrictCfgChain_eq_of_mem_of_card_eq hchain (hmem c hc) hc (card_actCfg ρ g c)

/-- **Brown--Ash--Soule Pointwise Rigidity Theorem** (setwise-to-pointwise form): on any strict
configuration chain in $W'_N$, setwise stabilization forces pointwise stabilization. -/
theorem pointwise_of_setwise_strict (ρ : G →* (V ≃ₗ[E] V)) {g : G} {chain : List (Finset V)}
    (hchain : IsStrictCfgChain chain) (hset : IsSetwiseChainStabilizer ρ g chain) :
    IsPointwiseChainStabilizer ρ g chain :=
  pointwise_of_mem_strict ρ hchain ((isSetwiseChainStabilizer_iff_mem ρ g chain).mp hset)

/-- Setwise stabilization on a strict configuration chain gives `actChain ρ g chain = chain`. -/
theorem actChain_eq_self_of_setwise_strict (ρ : G →* (V ≃ₗ[E] V)) {g : G}
    {chain : List (Finset V)} (hchain : IsStrictCfgChain chain)
    (hset : IsSetwiseChainStabilizer ρ g chain) : actChain ρ g chain = chain :=
  (isPointwiseChainStabilizer_iff_actChain_eq ρ g chain).mp
    (pointwise_of_setwise_strict ρ hchain hset)

/-- Equivalence of setwise and pointwise simplex stabilization for strict configuration chains. -/
theorem isSetwiseChainStabilizer_iff_pointwise_of_strict (ρ : G →* (V ≃ₗ[E] V)) (g : G)
    {chain : List (Finset V)} (hchain : IsStrictCfgChain chain) :
    IsSetwiseChainStabilizer ρ g chain ↔ IsPointwiseChainStabilizer ρ g chain :=
  ⟨pointwise_of_setwise_strict ρ hchain, isPointwiseChainStabilizer_toSetwise⟩

/-- Subgroup of `G` stabilizing a single finite configuration `c : Finset V`. -/
def cfgStabilizer (ρ : G →* (V ≃ₗ[E] V)) (c : Finset V) : Subgroup G where
  carrier := {g | actCfg ρ g c = c}
  one_mem' := actCfg_one ρ c
  mul_mem' {g₁ g₂} h₁ h₂ := by
    change actCfg ρ (g₁ * g₂) c = c
    rw [actCfg_mul, h₂, h₁]
  inv_mem' {g} hg := by
    change actCfg ρ g⁻¹ c = c
    simpa using (congrArg (actCfg ρ g⁻¹) hg).symm

/-- Membership in `cfgStabilizer ρ c`. -/
@[scoped simp] theorem mem_cfgStabilizer_iff (ρ : G →* (V ≃ₗ[E] V)) (c : Finset V) (g : G) :
    g ∈ cfgStabilizer ρ c ↔ actCfg ρ g c = c := Iff.rfl

/-- Agreement between `cfgStabilizer ρ c` and `MulAction.stabilizer G c` under `cfgMulAction ρ`. -/
theorem cfgStabilizer_eq_mulAction_stabilizer (ρ : G →* (V ≃ₗ[E] V)) (c : Finset V) :
    cfgStabilizer ρ c = @MulAction.stabilizer G (Finset V) _ (cfgMulAction ρ) c := rfl

/-- Setwise cell-stabilizer subgroup of `chain` in `G`. -/
def setwiseChainStabilizer (ρ : G →* (V ≃ₗ[E] V)) (chain : List (Finset V)) : Subgroup G where
  carrier := {g | IsSetwiseChainStabilizer ρ g chain}
  one_mem' := isSetwiseChainStabilizer_one ρ chain
  mul_mem' {g₁ g₂} h₁ h₂ := by
    have h₁' := (isSetwiseChainStabilizer_iff_mem ρ g₁ chain).mp h₁
    have h₂' := (isSetwiseChainStabilizer_iff_mem ρ g₂ chain).mp h₂
    refine (isSetwiseChainStabilizer_iff_mem ρ (g₁ * g₂) chain).mpr fun c hc ↦ ?_
    rw [actCfg_mul]
    exact h₁' (actCfg ρ g₂ c) (h₂' c hc)
  inv_mem' {g} hg := by
    change IsSetwiseChainStabilizer ρ g⁻¹ chain
    unfold IsSetwiseChainStabilizer at hg ⊢
    have hmap : (actChain ρ g⁻¹ (actChain ρ g chain)).toFinset =
        (actChain ρ g⁻¹ chain).toFinset := by
      rw [actChain, bsw_toFinset_map, hg, ← bsw_toFinset_map, ← actChain]
    have hcancel : actChain ρ g⁻¹ (actChain ρ g chain) = chain := by
      rw [← actChain_mul, inv_mul_cancel, actChain_one]
    rwa [hcancel, eq_comm] at hmap

/-- Membership in `setwiseChainStabilizer ρ chain`. -/
@[scoped simp] theorem mem_setwiseChainStabilizer_iff (ρ : G →* (V ≃ₗ[E] V))
    (chain : List (Finset V)) (g : G) :
    g ∈ setwiseChainStabilizer ρ chain ↔ IsSetwiseChainStabilizer ρ g chain := Iff.rfl

/-- Pointwise cell-stabilizer subgroup of `chain` in `G`. -/
def pointwiseChainStabilizer (ρ : G →* (V ≃ₗ[E] V)) (chain : List (Finset V)) : Subgroup G where
  carrier := {g | IsPointwiseChainStabilizer ρ g chain}
  one_mem' := isPointwiseChainStabilizer_one ρ chain
  mul_mem' {g₁ g₂} h₁ h₂ c hc := by rw [actCfg_mul, h₂ c hc, h₁ c hc]
  inv_mem' {g} hg c hc := by simpa using (congrArg (actCfg ρ g⁻¹) (hg c hc)).symm

/-- Membership in `pointwiseChainStabilizer ρ chain`. -/
@[scoped simp] theorem mem_pointwiseChainStabilizer_iff (ρ : G →* (V ≃ₗ[E] V))
    (chain : List (Finset V)) (g : G) :
    g ∈ pointwiseChainStabilizer ρ chain ↔ IsPointwiseChainStabilizer ρ g chain := Iff.rfl

/-- The pointwise stabilizer subgroup equals `chain.toFinset.inf (cfgStabilizer ρ)`. -/
theorem pointwiseChainStabilizer_eq_inf (ρ : G →* (V ≃ₗ[E] V)) (chain : List (Finset V)) :
    pointwiseChainStabilizer ρ chain = chain.toFinset.inf (cfgStabilizer ρ) := by
  ext g
  rw [bsw_mem_finset_inf_subgroup, mem_pointwiseChainStabilizer_iff]
  simp only [IsPointwiseChainStabilizer, List.mem_toFinset, mem_cfgStabilizer_iff]

/-- Equality of setwise and pointwise cell-stabilizer subgroups for strict chains. -/
theorem setwiseChainStabilizer_eq_pointwise_of_strict (ρ : G →* (V ≃ₗ[E] V))
    {chain : List (Finset V)} (hchain : IsStrictCfgChain chain) :
    setwiseChainStabilizer ρ chain = pointwiseChainStabilizer ρ chain := by
  ext g
  exact isSetwiseChainStabilizer_iff_pointwise_of_strict ρ g hchain

/-- **Exact Stabilizer Intersection Formula** (`cfgStabilizer` form): the setwise cell stabilizer
of any strict chain in $W'_N$ equals the intersection of its vertex stabilizers. -/
theorem setwiseChainStabilizer_eq_inf_of_strict (ρ : G →* (V ≃ₗ[E] V))
    {chain : List (Finset V)} (hchain : IsStrictCfgChain chain) :
    setwiseChainStabilizer ρ chain = chain.toFinset.inf (cfgStabilizer ρ) := by
  rw [setwiseChainStabilizer_eq_pointwise_of_strict ρ hchain, pointwiseChainStabilizer_eq_inf]

/-- **Exact Stabilizer Intersection Formula** (`MulAction.stabilizer` form): the setwise cell
stabilizer of any strict chain equals `chain.toFinset.inf` of `MulAction.stabilizer G c`. -/
theorem setwiseChainStabilizer_eq_inf_mulAction_stabilizer (ρ : G →* (V ≃ₗ[E] V))
    {chain : List (Finset V)} (hchain : IsStrictCfgChain chain) :
    setwiseChainStabilizer ρ chain =
      chain.toFinset.inf (fun c ↦ @MulAction.stabilizer G (Finset V) _ (cfgMulAction ρ) c) :=
  setwiseChainStabilizer_eq_inf_of_strict ρ hchain

/-- Permutation induced on `{c // c ∈ chain.toFinset}` by `g` in the setwise stabilizer. -/
def chainVertexPerm (ρ : G →* (V ≃ₗ[E] V)) (chain : List (Finset V)) (g : G)
    (hg : IsSetwiseChainStabilizer ρ g chain) :
    Equiv.Perm {c : Finset V // c ∈ chain.toFinset} where
  toFun x := ⟨actCfg ρ g x.1, List.mem_toFinset.mpr
    ((isSetwiseChainStabilizer_iff_mem ρ g chain).mp hg x.1 (List.mem_toFinset.mp x.2))⟩
  invFun x := ⟨actCfg ρ g⁻¹ x.1, List.mem_toFinset.mpr
    ((isSetwiseChainStabilizer_iff_mem ρ g⁻¹ chain).mp
      ((setwiseChainStabilizer ρ chain).inv_mem hg) x.1 (List.mem_toFinset.mp x.2))⟩
  left_inv x := Subtype.ext (actCfg_inv_cancel_left ρ g x.1)
  right_inv x := Subtype.ext (actCfg_inv_cancel_right ρ g x.1)

/-- Orientation character (`Equiv.Perm.sign` in `ℤˣ`) induced on `{c // c ∈ chain.toFinset}` by an
element `g : G` stabilizing `chain` setwise. -/
def chainOrientationSign (ρ : G →* (V ≃ₗ[E] V)) (chain : List (Finset V)) (g : G)
    (hg : IsSetwiseChainStabilizer ρ g chain) : ℤˣ :=
  Equiv.Perm.sign (chainVertexPerm ρ chain g hg)

/-- The identity element `1 : G` induces the identity vertex permutation. -/
@[scoped simp] theorem chainVertexPerm_one (ρ : G →* (V ≃ₗ[E] V)) (chain : List (Finset V)) :
    chainVertexPerm ρ chain 1 (isSetwiseChainStabilizer_one ρ chain) = 1 := by
  apply Equiv.ext
  intro x
  exact Subtype.ext (actCfg_one ρ x.1)

/-- **Trivial Vertex Permutation on Strict Chains**: every element `g` in the setwise stabilizer
of a strict configuration chain induces `1 : Equiv.Perm {c // c ∈ chain.toFinset}`. -/
theorem chainVertexPerm_eq_one_of_strict (ρ : G →* (V ≃ₗ[E] V)) {chain : List (Finset V)}
    (hchain : IsStrictCfgChain chain) (g : G) (hg : IsSetwiseChainStabilizer ρ g chain) :
    chainVertexPerm ρ chain g hg = 1 := by
  have hpt := pointwise_of_setwise_strict ρ hchain hg
  apply Equiv.ext
  intro x
  exact Subtype.ext (hpt x.1 (List.mem_toFinset.mp x.2))

/-- **Trivial Orientation Character Theorem** (Brown Ch. VII Lemma 7.4 & Soule Section 2): for
every strict configuration chain in $W'_N$ and every `g` in its setwise stabilizer, the induced
orientation sign in `ℤˣ` is identically `1`. -/
theorem chainOrientationSign_eq_one_of_strict (ρ : G →* (V ≃ₗ[E] V)) {chain : List (Finset V)}
    (hchain : IsStrictCfgChain chain) (g : G) (hg : IsSetwiseChainStabilizer ρ g chain) :
    chainOrientationSign ρ chain g hg = 1 := by
  rw [chainOrientationSign, chainVertexPerm_eq_one_of_strict ρ hchain g hg, map_one]

/-- Index-level permutation rigidity: any index permutation `σ : Equiv.Perm (Fin chain.length)`
intertwining `actCfg ρ g` on a strict configuration chain is `1` and has sign `1 : ℤˣ`. -/
theorem indexPerm_eq_one_and_sign_eq_one_of_strict (ρ : G →* (V ≃ₗ[E] V))
    {chain : List (Finset V)} (hchain : IsStrictCfgChain chain) (g : G)
    (σ : Equiv.Perm (Fin chain.length))
    (hσ : ∀ i : Fin chain.length, actCfg ρ g chain[i.val] = chain[(σ i).val]) :
    σ = 1 ∧ Equiv.Perm.sign σ = 1 := by
  have hσ_id : σ = 1 := by
    apply Equiv.ext
    intro i
    have hmem_i : chain[i.val] ∈ chain := List.getElem_mem i.isLt
    have hmem_si : chain[(σ i).val] ∈ chain := List.getElem_mem (σ i).isLt
    have hcard : (chain[(σ i).val]).card = (chain[i.val]).card := by rw [← hσ i, card_actCfg]
    have heq := isStrictCfgChain_eq_of_mem_of_card_eq hchain hmem_si hmem_i hcard
    exact List.nodup_iff_injective_get.mp (isStrictCfgChain_nodup hchain) heq
  exact ⟨hσ_id, by rw [hσ_id, map_one]⟩

end ChainStabilizers

/-! ### Explicit Factorial Subdivision Cell-Count Bound -/

/-- Finset of strictly increasing `(k + 1)`-element chains `(Fin (k + 1) → α)` drawn from `s`. -/
def strictElemFlags {α : Type*} [LinearOrder α] (s : Finset α) (k : ℕ) :
    Finset (Fin (k + 1) → α) := (Fintype.piFinset fun _ : Fin (k + 1) ↦ s).filter StrictMono

/-- Count of strictly increasing `(k + 1)`-element chains in `s` is at most `s.card ^ (k + 1)`. -/
theorem card_strictElemFlags_le {α : Type*} [LinearOrder α] (s : Finset α) (k : ℕ) :
    (strictElemFlags s k).card ≤ s.card ^ (k + 1) := by
  calc
    (strictElemFlags s k).card
      ≤ (Fintype.piFinset fun _ : Fin (k + 1) ↦ s).card := Finset.card_filter_le _ _
    _ = s.card ^ (k + 1) := by rw [Fintype.card_piFinset_const]

/-- Finset of strict subset flags `f : Fin (k + 1) → Finset V` inside `s.powerset`. -/
def strictTupleFlags {V : Type*} [DecidableEq V] (s : Finset V) (k : ℕ) :
    Finset (Fin (k + 1) → Finset V) :=
  (Fintype.piFinset fun _ : Fin (k + 1) ↦ s.powerset).filter
    fun f ↦ ∀ i j : Fin (k + 1), i < j → f i ⊂ f j

/-- Every strict `(k + 1)`-step subset flag inside `s` has count bounded by `(2 ^ s.card)^(k+1)`. -/
theorem card_strictTupleFlags_le {V : Type*} [DecidableEq V] (s : Finset V) (k : ℕ) :
    (strictTupleFlags s k).card ≤ (2 ^ s.card) ^ (k + 1) := by
  calc
    (strictTupleFlags s k).card
      ≤ (Fintype.piFinset fun _ : Fin (k + 1) ↦ s.powerset).card := Finset.card_filter_le _ _
    _ = (2 ^ s.card) ^ (k + 1) := by rw [Fintype.card_piFinset_const, Finset.card_powerset]

/-- Canonical maximal barycentric prefix flag on `Fin (k + 1)` associated to `σ`, sending `i` to
`{σ(0), ..., σ(i)}`. -/
def permPrefixFlag {k : ℕ} (σ : Equiv.Perm (Fin (k + 1))) (i : Fin (k + 1)) :
    Finset (Fin (k + 1)) := (Finset.univ.filter (· ≤ i)).image σ

/-- Membership in `permPrefixFlag σ i` is characterized by `σ.symm x ≤ i`. -/
@[scoped simp] theorem mem_permPrefixFlag_iff {k : ℕ} (σ : Equiv.Perm (Fin (k + 1)))
    (i x : Fin (k + 1)) : x ∈ permPrefixFlag σ i ↔ σ.symm x ≤ i := by
  simp only [permPrefixFlag, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨j, hj, hxj⟩ ↦ hxj ▸ by simpa using hj,
    fun hx ↦ ⟨σ.symm x, hx, σ.apply_symm_apply x⟩⟩

/-- Each prefix `permPrefixFlag σ i` is strictly monotone in `i : Fin (k + 1)`. -/
theorem strictMono_permPrefixFlag {k : ℕ} (σ : Equiv.Perm (Fin (k + 1))) :
    ∀ i j : Fin (k + 1), i < j → permPrefixFlag σ i ⊂ permPrefixFlag σ j := by
  intro i j hij
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun x hx ↦ ?_, fun heq ↦ ?_⟩
  · rw [mem_permPrefixFlag_iff] at hx ⊢
    exact le_trans hx (le_of_lt hij)
  · have hmem : σ j ∈ permPrefixFlag σ j := by rw [mem_permPrefixFlag_iff, σ.symm_apply_apply]
    rw [← heq, mem_permPrefixFlag_iff, σ.symm_apply_apply] at hmem
    exact not_lt_of_ge hmem hij

/-- Distinct permutations of `Fin (k + 1)` determine distinct maximal barycentric prefix flags. -/
theorem permPrefixFlag_injective (k : ℕ) : Function.Injective (permPrefixFlag (k := k)) := by
  intro σ₁ σ₂ h
  have hsymm : σ₁.symm = σ₂.symm := by
    apply Equiv.ext
    intro x
    have hle : ∀ i : Fin (k + 1), σ₁.symm x ≤ i ↔ σ₂.symm x ≤ i := fun i ↦ by
      rw [← mem_permPrefixFlag_iff, ← mem_permPrefixFlag_iff, h]
    exact le_antisymm ((hle (σ₂.symm x)).mpr le_rfl) ((hle (σ₁.symm x)).mp le_rfl)
  exact Equiv.symm_bijective.injective hsymm

/-- The `(k + 1)!` maximal barycentric flags of the standard `k`-simplex on `Fin (k + 1)`. -/
def simplexBaryFlags (k : ℕ) : Finset (Fin (k + 1) → Finset (Fin (k + 1))) :=
  Finset.univ.image (permPrefixFlag (k := k))

/-- Every maximal simplex barycentric flag is a strict subset flag in `Finset.univ`. -/
theorem simplexBaryFlags_subset_strictTupleFlags (k : ℕ) :
    simplexBaryFlags k ⊆ strictTupleFlags (Finset.univ : Finset (Fin (k + 1))) k := by
  intro f hf
  rcases Finset.mem_image.mp hf with ⟨σ, _, rfl⟩
  simp only [strictTupleFlags, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_powerset]
  exact ⟨fun _ ↦ Finset.subset_univ _, strictMono_permPrefixFlag σ⟩

/-- Exact factorial flag count: a `k`-simplex has `(k + 1)!` maximal barycentric flags. -/
@[scoped simp] theorem card_simplexBaryFlags (k : ℕ) :
    (simplexBaryFlags k).card = Nat.factorial (k + 1) := by
  rw [simplexBaryFlags, Finset.card_image_of_injective _ (permPrefixFlag_injective k),
    Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

/-- Concrete `dim`-fold product of maximal `k`-simplex barycentric flags, modeling local cell
subdivisions of dimension `dim` in Soule--Ash's factorial spine estimate. -/
def productBaryFlags (dim k : ℕ) : Finset (Fin dim → Fin (k + 1) → Finset (Fin (k + 1))) :=
  Fintype.piFinset fun _ : Fin dim ↦ simplexBaryFlags k

/-- Exact local factorial power identity `(productBaryFlags dim k).card = ((k + 1)!) ^ dim`. -/
@[scoped simp] theorem card_productBaryFlags (dim k : ℕ) :
    (productBaryFlags dim k).card = (Nat.factorial (k + 1)) ^ dim := by
  rw [productBaryFlags, Fintype.card_piFinset_const, card_simplexBaryFlags]

/-- Local per-cell barycentric bound: any subset `S ⊆ productBaryFlags dim k` mapped into a
simplex type `β` produces at most `((k + 1)!) ^ dim` simplices. -/
theorem card_image_subset_productBaryFlags_le {β : Type*} [DecidableEq β]
    {dim k : ℕ} {S : Finset (Fin dim → Fin (k + 1) → Finset (Fin (k + 1)))}
    (hS : S ⊆ productBaryFlags dim k)
    (embed : (Fin dim → Fin (k + 1) → Finset (Fin (k + 1))) → β) :
    (S.image embed).card ≤ (Nat.factorial (k + 1)) ^ dim := by
  calc
    (S.image embed).card ≤ S.card := Finset.card_image_le
    _ ≤ (productBaryFlags dim k).card := Finset.card_le_card hS
    _ = (Nat.factorial (k + 1)) ^ dim := card_productBaryFlags dim k

/-- Explicit Soule--Ash factorial subdivision upper bound `((k + 1)!) ^ dim * cellCount`. -/
def factorialSubdivBound (dim k cellCount : ℕ) : ℕ := (Nat.factorial (k + 1)) ^ dim * cellCount

/-- Positivity of the local factorial factor `1 ≤ ((k + 1)!) ^ dim` and single-cell bound. -/
theorem one_le_factorial_pow (dim k : ℕ) :
    1 ≤ (Nat.factorial (k + 1)) ^ dim ∧ 1 ≤ factorialSubdivBound dim k 1 := by
  have hpos := Nat.one_le_pow dim (Nat.factorial (k + 1)) (Nat.factorial_pos (k + 1))
  exact ⟨hpos, by simpa [factorialSubdivBound] using hpos⟩

/-- Monotonicity of `factorialSubdivBound dim k cellCount` in ambient dimension `dim`. -/
theorem factorialSubdivBound_mono_dim {dim₁ dim₂ : ℕ} (hdim : dim₁ ≤ dim₂) (k cellCount : ℕ) :
    factorialSubdivBound dim₁ k cellCount ≤ factorialSubdivBound dim₂ k cellCount :=
  Nat.mul_le_mul_right cellCount (Nat.pow_le_pow_right (Nat.factorial_pos (k + 1)) hdim)

/-- Exact `k = 0` specialization: `(1!) ^ dim * cellCount = cellCount`. -/
@[scoped simp] theorem factorialSubdivBound_zero (dim cellCount : ℕ) :
    factorialSubdivBound dim 0 cellCount = cellCount := by simp [factorialSubdivBound]

/-- **Soule--Ash Factorial Barycentric Subdivision Bound**: for any finite family `cells` of
cells of $W_N$ where each cell contributes at most `((k + 1)!) ^ dim` simplices of dimension `k`
in $W'_N$, the union has cardinality at most `((k + 1)!) ^ dim * cells.card`. -/
theorem soule_ash_barycentric_cell_bound {α β : Type*} [DecidableEq β]
    (cells : Finset α) (subdivSimplices : ℕ → α → Finset β) (dim k : ℕ)
    (hlocal : ∀ c ∈ cells, (subdivSimplices k c).card ≤ (Nat.factorial (k + 1)) ^ dim) :
    (cells.biUnion (subdivSimplices k)).card ≤ (Nat.factorial (k + 1)) ^ dim * cells.card ∧
    (cells.biUnion (subdivSimplices k)).card ≤ factorialSubdivBound dim k cells.card := by
  have hbi : (cells.biUnion (subdivSimplices k)).card ≤
      cells.card * (Nat.factorial (k + 1)) ^ dim :=
    Finset.card_biUnion_le_card_mul cells (subdivSimplices k)
      ((Nat.factorial (k + 1)) ^ dim) hlocal
  rw [Nat.mul_comm] at hbi
  exact ⟨hbi, hbi⟩

/-- Exact `k = 0` barycenter specialization: assigning each cell `c ∈ cells` its singleton
barycenter `{barycenter c}` yields at most `cells.card` vertices, with equality when injective. -/
theorem soule_ash_zero_simplex_bound {α β : Type*} [DecidableEq β]
    (cells : Finset α) (barycenter : α → β) :
    (cells.biUnion fun c ↦ ({barycenter c} : Finset β)).card ≤ cells.card ∧
    (Set.InjOn barycenter (cells : Set α) →
      (cells.biUnion fun c ↦ ({barycenter c} : Finset β)).card = cells.card) := by
  have heq : (cells.biUnion fun c ↦ ({barycenter c} : Finset β)) = cells.image barycenter := by
    ext x
    simp [eq_comm]
  rw [heq]
  exact ⟨Finset.card_image_le, fun hinj ↦ Finset.card_image_of_injOn hinj⟩

/-- Concrete instantiation of the Soule--Ash factorial bound when each cell's `k`-simplices arise
as an image of a family of `dim`-fold product barycentric flags `S c ⊆ productBaryFlags dim k`. -/
theorem soule_ash_product_realization_bound {α β : Type*} [DecidableEq β]
    (cells : Finset α) (dim k : ℕ)
    (S : α → Finset (Fin dim → Fin (k + 1) → Finset (Fin (k + 1))))
    (embed : α → (Fin dim → Fin (k + 1) → Finset (Fin (k + 1))) → β)
    (hS : ∀ c ∈ cells, S c ⊆ productBaryFlags dim k) :
    (cells.biUnion fun c ↦ (S c).image (embed c)).card ≤
      (Nat.factorial (k + 1)) ^ dim * cells.card :=
  (soule_ash_barycentric_cell_bound cells (fun _ c ↦ (S c).image (embed c)) dim k
    (fun c hc ↦ card_image_subset_productBaryFlags_le (hS c hc) (embed c))).1

/-! ### Closed Ground Realizations Over `ℚ` and `ℤ` -/

private theorem bsw_vec2_decomp (v : Fin 2 → ℚ) :
    v = v 0 • (![1, 0] : Fin 2 → ℚ) + v 1 • (![0, 1] : Fin 2 → ℚ) := by
  ext i
  fin_cases i
  · simp
  · simp

private theorem bsw_vec3_decomp (v : Fin 3 → ℚ) :
    v = v 0 • (![1, 0, 0] : Fin 3 → ℚ) + v 1 • (![0, 1, 0] : Fin 3 → ℚ) +
        v 2 • (![0, 0, 1] : Fin 3 → ℚ) := by
  ext i
  fin_cases i
  · simp
  · simp
  · simp

private theorem bsw_gl2_act_vec (g : Matrix.GeneralLinearGroup (Fin 2) ℤ) (x y : ℚ) :
    glLinRep ℤ ℚ 2 g ![x, y] = ![(g.val 0 0 : ℚ) * x + (g.val 0 1 : ℚ) * y,
      (g.val 1 0 : ℚ) * x + (g.val 1 1 : ℚ) * y] := by
  ext i
  fin_cases i
  · simp [glLinRep_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp [glLinRep_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Minimal-vector configuration `sqCfg2` of the square lattice $\mathbb{Z}^2$ in `Fin 2 → ℚ`. -/
def sqCfg2 : Finset (Fin 2 → ℚ) := {![1, 0], ![-1, 0], ![0, 1], ![0, -1]}

/-- Minimal-vector configuration `hexCfg2` of the hexagonal perfect form in `Fin 2 → ℚ`. -/
def hexCfg2 : Finset (Fin 2 → ℚ) := {![1, 0], ![-1, 0], ![0, 1], ![0, -1], ![1, 1], ![-1, -1]}

/-- Cardinality of `sqCfg2` is `4`. -/
theorem sqCfg2_card : sqCfg2.card = 4 := by decide

/-- Cardinality of `hexCfg2` is `6`. -/
theorem hexCfg2_card : hexCfg2.card = 6 := by decide

/-- Strict inclusion `sqCfg2 ⊂ hexCfg2` in the well-rounded poset of `ℚ²`. -/
theorem sqCfg2_ssubset_hexCfg2 : sqCfg2 ⊂ hexCfg2 := by decide

/-- `sqCfg2` is a well-rounded minimal-vector configuration in `Fin 2 → ℚ`. -/
theorem isWellRoundedCfg_sqCfg2 : IsWellRoundedCfg ℚ sqCfg2 := by
  refine ⟨by decide, ⟨![1, 0], by decide⟩, ?_⟩
  ext v
  simp only [Submodule.mem_top, iff_true]
  rw [bsw_vec2_decomp v]
  have he0 : (![1, 0] : Fin 2 → ℚ) ∈ (sqCfg2 : Set (Fin 2 → ℚ)) := Finset.mem_coe.mpr (by decide)
  have he1 : (![0, 1] : Fin 2 → ℚ) ∈ (sqCfg2 : Set (Fin 2 → ℚ)) := Finset.mem_coe.mpr (by decide)
  exact Submodule.add_mem _
    (Submodule.smul_mem _ (v 0) (Submodule.subset_span he0))
    (Submodule.smul_mem _ (v 1) (Submodule.subset_span he1))

/-- `hexCfg2` is a well-rounded minimal-vector configuration in `Fin 2 → ℚ`. -/
theorem isWellRoundedCfg_hexCfg2 : IsWellRoundedCfg ℚ hexCfg2 :=
  isWellRoundedCfg_mono isWellRoundedCfg_sqCfg2 sqCfg2_ssubset_hexCfg2.subset (by decide)

/-- Canonical `1`-simplex `[sqCfg2, hexCfg2]` of the barycentric spine $W'_2(\mathbb{Q})$. -/
def w2BaryEdge : List (Finset (Fin 2 → ℚ)) := [sqCfg2, hexCfg2]

/-- `w2BaryEdge` is a strict configuration chain in `Fin 2 → ℚ`. -/
theorem isStrictCfgChain_w2BaryEdge : IsStrictCfgChain w2BaryEdge :=
  isStrictCfgChain_pair sqCfg2 hexCfg2 sqCfg2_ssubset_hexCfg2

/-- Cardinality profile `[4, 6]` and simplicial dimension `1` of `w2BaryEdge`. -/
theorem w2BaryEdge_cards_and_dim :
    w2BaryEdge.map Finset.card = [4, 6] ∧ chainDim w2BaryEdge = 1 :=
  ⟨by simp [w2BaryEdge, sqCfg2_card, hexCfg2_card], rfl⟩

/-- Central negation involution `-I₂ ∈ GL₂(ℤ)`. -/
def negOneGL2 : Matrix.GeneralLinearGroup (Fin 2) ℤ :=
  ⟨Matrix.of ![![-1, 0], ![0, -1]], Matrix.of ![![-1, 0], ![0, -1]], by decide, by decide⟩

/-- Coordinate-swap reflection `[[0, 1], [1, 0]] ∈ GL₂(ℤ)`. -/
def swapGL2 : Matrix.GeneralLinearGroup (Fin 2) ℤ :=
  ⟨Matrix.of ![![0, 1], ![1, 0]], Matrix.of ![![0, 1], ![1, 0]], by decide, by decide⟩

/-- Both `negOneGL2` and `swapGL2` are non-identity, distinct elements of `GL₂(ℤ)`. -/
theorem negOneGL2_and_swapGL2_nontrivial :
    negOneGL2 ≠ 1 ∧ swapGL2 ≠ 1 ∧ swapGL2 ≠ negOneGL2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h00 : (-1 : ℤ) = 1 :=
      congrArg (fun g : Matrix.GeneralLinearGroup (Fin 2) ℤ ↦ g.val 0 0) h
    omega
  · intro h
    have h00 : (0 : ℤ) = 1 :=
      congrArg (fun g : Matrix.GeneralLinearGroup (Fin 2) ℤ ↦ g.val 0 0) h
    omega
  · intro h
    have h00 : (0 : ℤ) = -1 :=
      congrArg (fun g : Matrix.GeneralLinearGroup (Fin 2) ℤ ↦ g.val 0 0) h
    omega

private theorem bsw_negOneGL2_apply (x y : ℚ) :
    glLinRep ℤ ℚ 2 negOneGL2 ![x, y] = ![-x, -y] := by
  rw [bsw_gl2_act_vec]
  ext i
  fin_cases i
  · simp [negOneGL2]
  · simp [negOneGL2]

private theorem bsw_swapGL2_apply (x y : ℚ) : glLinRep ℤ ℚ 2 swapGL2 ![x, y] = ![y, x] := by
  rw [bsw_gl2_act_vec]
  ext i
  fin_cases i
  · simp [swapGL2]
  · simp [swapGL2]

/-- Central negation `negOneGL2` fixes both vertices of `w2BaryEdge` pointwise. -/
theorem isPointwiseChainStabilizer_negOneGL2_w2BaryEdge :
    IsPointwiseChainStabilizer (glLinRep ℤ ℚ 2) negOneGL2 w2BaryEdge := by
  have hsq : actCfg (glLinRep ℤ ℚ 2) negOneGL2 sqCfg2 = sqCfg2 := by
    simp only [actCfg, sqCfg2, Finset.image_insert, Finset.image_singleton, bsw_negOneGL2_apply]
    decide
  have hhex : actCfg (glLinRep ℤ ℚ 2) negOneGL2 hexCfg2 = hexCfg2 := by
    simp only [actCfg, hexCfg2, Finset.image_insert, Finset.image_singleton, bsw_negOneGL2_apply]
    decide
  intro c hc
  simp only [w2BaryEdge, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact hsq
  · exact hhex

/-- Coordinate swap `swapGL2` stabilizes `sqCfg2` individually. -/
theorem swapGL2_mem_cfgStabilizer_sqCfg2 : swapGL2 ∈ cfgStabilizer (glLinRep ℤ ℚ 2) sqCfg2 := by
  rw [mem_cfgStabilizer_iff]
  simp only [actCfg, sqCfg2, Finset.image_insert, Finset.image_singleton, bsw_swapGL2_apply]
  decide

/-- Coordinate swap `swapGL2` stabilizes `hexCfg2` individually. -/
theorem swapGL2_mem_cfgStabilizer_hexCfg2 : swapGL2 ∈ cfgStabilizer (glLinRep ℤ ℚ 2) hexCfg2 := by
  rw [mem_cfgStabilizer_iff]
  simp only [actCfg, hexCfg2, Finset.image_insert, Finset.image_singleton, bsw_swapGL2_apply]
  decide

/-- Coordinate swap `swapGL2` stabilizes `w2BaryEdge` both setwise and pointwise. -/
theorem swapGL2_stabilizes_w2BaryEdge :
    IsSetwiseChainStabilizer (glLinRep ℤ ℚ 2) swapGL2 w2BaryEdge ∧
    IsPointwiseChainStabilizer (glLinRep ℤ ℚ 2) swapGL2 w2BaryEdge ∧
    actChain (glLinRep ℤ ℚ 2) swapGL2 w2BaryEdge = w2BaryEdge := by
  have hpt : IsPointwiseChainStabilizer (glLinRep ℤ ℚ 2) swapGL2 w2BaryEdge := by
    intro c hc
    simp only [w2BaryEdge, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact swapGL2_mem_cfgStabilizer_sqCfg2
    · exact swapGL2_mem_cfgStabilizer_hexCfg2
  exact ⟨isPointwiseChainStabilizer_toSetwise hpt, hpt,
    (isPointwiseChainStabilizer_iff_actChain_eq (glLinRep ℤ ℚ 2) swapGL2 w2BaryEdge).mp hpt⟩

/-- Membership of `swapGL2` in `setwiseChainStabilizer` and `pointwiseChainStabilizer` of
`w2BaryEdge`, with orientation sign `1`. -/
theorem swapGL2_mem_chainStabilizers_and_sign_one :
    swapGL2 ∈ setwiseChainStabilizer (glLinRep ℤ ℚ 2) w2BaryEdge ∧
    swapGL2 ∈ pointwiseChainStabilizer (glLinRep ℤ ℚ 2) w2BaryEdge ∧
    chainOrientationSign (glLinRep ℤ ℚ 2) w2BaryEdge swapGL2
      swapGL2_stabilizes_w2BaryEdge.1 = 1 :=
  ⟨swapGL2_stabilizes_w2BaryEdge.1, swapGL2_stabilizes_w2BaryEdge.2.1,
    chainOrientationSign_eq_one_of_strict (glLinRep ℤ ℚ 2) isStrictCfgChain_w2BaryEdge
      swapGL2 swapGL2_stabilizes_w2BaryEdge.1⟩

/-- Octahedral minimal-vector configuration `octCfg3` in `Fin 3 → ℚ` of cardinality `6`. -/
def octCfg3 : Finset (Fin 3 → ℚ) :=
  {![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1]}

/-- Intermediate `3`-dimensional configuration `cuboctPartialCfg3` of cardinality `8`. -/
def cuboctPartialCfg3 : Finset (Fin 3 → ℚ) := octCfg3 ∪ {![1, 1, 0], ![-1, -1, 0]}

/-- Extended `3`-dimensional configuration `cuboctFullCfg3` of cardinality `10`. -/
def cuboctFullCfg3 : Finset (Fin 3 → ℚ) := cuboctPartialCfg3 ∪ {![0, 1, 1], ![0, -1, -1]}

/-- Explicit `2`-simplex flag `w3BaryTriangle` in `Fin 3 → ℚ` with cardinalities `6 < 8 < 10`. -/
def w3BaryTriangle : List (Finset (Fin 3 → ℚ)) := [octCfg3, cuboctPartialCfg3, cuboctFullCfg3]

/-- Cardinalities `6`, `8`, `10` of the three configurations in `w3BaryTriangle`. -/
theorem w3Cfg_cards :
    octCfg3.card = 6 ∧ cuboctPartialCfg3.card = 8 ∧ cuboctFullCfg3.card = 10 := by decide

/-- `octCfg3` is a well-rounded configuration in `Fin 3 → ℚ`. -/
theorem isWellRoundedCfg_octCfg3 : IsWellRoundedCfg ℚ octCfg3 := by
  refine ⟨by decide, ⟨![1, 0, 0], by decide⟩, ?_⟩
  ext v
  simp only [Submodule.mem_top, iff_true]
  rw [bsw_vec3_decomp v]
  have he0 : (![1, 0, 0] : Fin 3 → ℚ) ∈ (octCfg3 : Set (Fin 3 → ℚ)) :=
    Finset.mem_coe.mpr (by decide)
  have he1 : (![0, 1, 0] : Fin 3 → ℚ) ∈ (octCfg3 : Set (Fin 3 → ℚ)) :=
    Finset.mem_coe.mpr (by decide)
  have he2 : (![0, 0, 1] : Fin 3 → ℚ) ∈ (octCfg3 : Set (Fin 3 → ℚ)) :=
    Finset.mem_coe.mpr (by decide)
  exact Submodule.add_mem _
    (Submodule.add_mem _
      (Submodule.smul_mem _ (v 0) (Submodule.subset_span he0))
      (Submodule.smul_mem _ (v 1) (Submodule.subset_span he1)))
    (Submodule.smul_mem _ (v 2) (Submodule.subset_span he2))

/-- `cuboctPartialCfg3` is a well-rounded configuration in `Fin 3 → ℚ`. -/
theorem isWellRoundedCfg_cuboctPartialCfg3 : IsWellRoundedCfg ℚ cuboctPartialCfg3 :=
  isWellRoundedCfg_mono isWellRoundedCfg_octCfg3 Finset.subset_union_left (by decide)

/-- `cuboctFullCfg3` is a well-rounded configuration in `Fin 3 → ℚ`. -/
theorem isWellRoundedCfg_cuboctFullCfg3 : IsWellRoundedCfg ℚ cuboctFullCfg3 :=
  isWellRoundedCfg_mono isWellRoundedCfg_cuboctPartialCfg3 Finset.subset_union_left (by decide)

/-- `w3BaryTriangle` is a strict well-rounded configuration chain of dimension `2`. -/
theorem isStrictCfgChain_w3BaryTriangle : IsStrictCfgChain w3BaryTriangle := by
  have h01 : octCfg3 ⊂ cuboctPartialCfg3 := by decide
  have h12 : cuboctPartialCfg3 ⊂ cuboctFullCfg3 := by decide
  rw [isStrictCfgChain_iff_isChain]
  exact ⟨List.cons_ne_nil _ _, by simp [w3BaryTriangle, h01, h12]⟩

/-- Cardinality profile `[6, 8, 10]` and simplicial dimension `2` of `w3BaryTriangle`. -/
theorem w3BaryTriangle_cards_and_dim :
    w3BaryTriangle.map Finset.card = [6, 8, 10] ∧ chainDim w3BaryTriangle = 2 :=
  ⟨by simp [w3BaryTriangle, w3Cfg_cards.1, w3Cfg_cards.2.1, w3Cfg_cards.2.2], rfl⟩

/-- Verification of all three boundary face deletions `i = 0, 1, 2` of `w3BaryTriangle`. -/
theorem w3BaryTriangle_faces :
    faceDelete w3BaryTriangle 0 = [cuboctPartialCfg3, cuboctFullCfg3] ∧
    faceDelete w3BaryTriangle 1 = [octCfg3, cuboctFullCfg3] ∧
    faceDelete w3BaryTriangle 2 = [octCfg3, cuboctPartialCfg3] ∧
    IsStrictCfgChain (faceDelete w3BaryTriangle 1) :=
  ⟨rfl, rfl, rfl,
    isStrictCfgChain_faceDelete isStrictCfgChain_w3BaryTriangle (by decide) (by decide)⟩

/-- Ground simplicial face identity on `w3BaryTriangle` at `i = 0 < j = 2`. -/
theorem w3BaryTriangle_simplicial_identity :
    faceDelete (faceDelete w3BaryTriangle 2) 0 = faceDelete (faceDelete w3BaryTriangle 0) 1 ∧
    faceDelete (faceDelete w3BaryTriangle 2) 0 = [cuboctPartialCfg3] :=
  ⟨faceDelete_faceDelete w3BaryTriangle (by decide) (by decide) (by decide), rfl⟩

/-- Closed ground evaluations of `strictElemFlags`, `simplexBaryFlags`, `productBaryFlags`, and
`factorialSubdivBound` (including `(3!) ^ 2 = 36` at `k = 2, dim = 2`). -/
theorem ground_factorial_subdivision_evaluations :
    (simplexBaryFlags 2).card = 6 ∧ (productBaryFlags 2 2).card = 36 ∧
    factorialSubdivBound 2 2 1 = 36 ∧
    (strictElemFlags (Finset.univ : Finset (Fin 4)) 2).card ≤ 64 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [card_simplexBaryFlags]
    norm_num [Nat.factorial]
  · rw [card_productBaryFlags]
    norm_num [Nat.factorial]
  · simp [factorialSubdivBound, Nat.factorial]
  · simpa using card_strictElemFlags_le (Finset.univ : Finset (Fin 4)) 2

/-- Closed ground check of `strictTupleFlags` on `Fin 2` at `k = 1`. -/
theorem ground_strictTupleFlags_fin2 :
    (strictTupleFlags (Finset.univ : Finset (Fin 2)) 1).card ≤ 16 ∧
    simplexBaryFlags 1 ⊆ strictTupleFlags (Finset.univ : Finset (Fin 2)) 1 :=
  ⟨by simpa using card_strictTupleFlags_le (Finset.univ : Finset (Fin 2)) 1,
    simplexBaryFlags_subset_strictTupleFlags 1⟩

/-! ### Explicit Hypothesis-Sharpness Witnesses -/

/-- Opposite-diagonal hexagonal configuration `hexCfg2B` in `Fin 2 → ℚ` of cardinality `6`. -/
def hexCfg2B : Finset (Fin 2 → ℚ) := {![1, 0], ![-1, 0], ![0, 1], ![0, -1], ![1, -1], ![-1, 1]}

/-- Unsubdivided `1`-cell pairing `[hexCfg2, hexCfg2B]` of equal-cardinality configurations. -/
def unsubdivHexEdge2 : List (Finset (Fin 2 → ℚ)) := [hexCfg2, hexCfg2B]

/-- Diagonal coordinate reflection `diag(1, -1) ∈ GL₂(ℤ)`. -/
def diagNegGL2 : Matrix.GeneralLinearGroup (Fin 2) ℤ :=
  ⟨Matrix.of ![![1, 0], ![0, -1]], Matrix.of ![![1, 0], ![0, -1]], by decide, by decide⟩

private theorem bsw_diagNegGL2_apply (x y : ℚ) :
    glLinRep ℤ ℚ 2 diagNegGL2 ![x, y] = ![x, -y] := by
  rw [bsw_gl2_act_vec]
  ext i
  fin_cases i
  · simp [diagNegGL2]
  · simp [diagNegGL2]

/-- `hexCfg2B` is well-rounded of cardinality `6`, and `unsubdivHexEdge2` fails
`IsStrictCfgChain`. -/
theorem hexCfg2B_wellRounded_and_unsubdiv_not_strict :
    IsWellRoundedCfg ℚ hexCfg2B ∧ hexCfg2B.card = 6 ∧
    unsubdivHexEdge2.map Finset.card = [6, 6] ∧ ¬ IsStrictCfgChain unsubdivHexEdge2 := by
  have hwr : IsWellRoundedCfg ℚ hexCfg2B :=
    isWellRoundedCfg_mono isWellRoundedCfg_sqCfg2 (by decide) (by decide)
  have hcard : hexCfg2B.card = 6 := by decide
  refine ⟨hwr, hcard, by simp [unsubdivHexEdge2, hexCfg2_card, hcard], ?_⟩
  intro hst
  have hlt := isStrictCfgChain_pairwise_card_lt hst
  simp [unsubdivHexEdge2, hexCfg2_card, hcard] at hlt

/-- **Sharpness 1 (Unsubdivided Edge Inversion)**: `diagNegGL2` swaps `hexCfg2` and `hexCfg2B`,
so it stabilizes `unsubdivHexEdge2` setwise while failing to stabilize it pointwise. -/
theorem diagNegGL2_swaps_unsubdivHexEdge2 :
    actCfg (glLinRep ℤ ℚ 2) diagNegGL2 hexCfg2 = hexCfg2B ∧
    actCfg (glLinRep ℤ ℚ 2) diagNegGL2 hexCfg2B = hexCfg2 ∧
    IsSetwiseChainStabilizer (glLinRep ℤ ℚ 2) diagNegGL2 unsubdivHexEdge2 ∧
    ¬ IsPointwiseChainStabilizer (glLinRep ℤ ℚ 2) diagNegGL2 unsubdivHexEdge2 := by
  have hAB : actCfg (glLinRep ℤ ℚ 2) diagNegGL2 hexCfg2 = hexCfg2B := by
    simp only [actCfg, hexCfg2, Finset.image_insert, Finset.image_singleton,
      bsw_diagNegGL2_apply]
    decide
  have hBA : actCfg (glLinRep ℤ ℚ 2) diagNegGL2 hexCfg2B = hexCfg2 := by
    simp only [actCfg, hexCfg2B, Finset.image_insert, Finset.image_singleton,
      bsw_diagNegGL2_apply]
    decide
  have hset : IsSetwiseChainStabilizer (glLinRep ℤ ℚ 2) diagNegGL2 unsubdivHexEdge2 := by
    rw [isSetwiseChainStabilizer_iff_mem]
    intro c hc
    simp only [unsubdivHexEdge2, List.mem_cons, List.not_mem_nil, or_false] at hc ⊢
    rcases hc with rfl | rfl
    · exact Or.inr hAB
    · exact Or.inl hBA
  have hnot_pt : ¬ IsPointwiseChainStabilizer (glLinRep ℤ ℚ 2) diagNegGL2 unsubdivHexEdge2 := by
    intro hpt
    have heq : actCfg (glLinRep ℤ ℚ 2) diagNegGL2 hexCfg2 = hexCfg2 :=
      hpt hexCfg2 (by simp [unsubdivHexEdge2])
    rw [hAB] at heq
    revert heq
    decide
  exact ⟨hAB, hBA, hset, hnot_pt⟩

/-- **Sharpness 1 Orientation Reversal**: on the unsubdivided `1`-cell `unsubdivHexEdge2`, the
reflection `diagNegGL2` induces an orientation-reversing vertex transposition of sign `-1 ≠ 1`. -/
theorem chainOrientationSign_diagNegGL2_unsubdivHexEdge2 :
    chainOrientationSign (glLinRep ℤ ℚ 2) unsubdivHexEdge2 diagNegGL2
      diagNegGL2_swaps_unsubdivHexEdge2.2.2.1 = -1 ∧
    chainOrientationSign (glLinRep ℤ ℚ 2) unsubdivHexEdge2 diagNegGL2
      diagNegGL2_swaps_unsubdivHexEdge2.2.2.1 ≠ 1 := by
  let vA : {c : Finset (Fin 2 → ℚ) // c ∈ unsubdivHexEdge2.toFinset} :=
    ⟨hexCfg2, List.mem_toFinset.mpr (by simp [unsubdivHexEdge2])⟩
  let vB : {c : Finset (Fin 2 → ℚ) // c ∈ unsubdivHexEdge2.toFinset} :=
    ⟨hexCfg2B, List.mem_toFinset.mpr (by simp [unsubdivHexEdge2])⟩
  have hvne : vA ≠ vB := by
    intro h
    have hval : hexCfg2 = hexCfg2B := congrArg Subtype.val h
    revert hval
    decide
  have hperm_eq_swap :
      chainVertexPerm (glLinRep ℤ ℚ 2) unsubdivHexEdge2 diagNegGL2
        diagNegGL2_swaps_unsubdivHexEdge2.2.2.1 = Equiv.swap vA vB := by
    apply Equiv.ext
    intro x
    have hx_mem : x.1 = hexCfg2 ∨ x.1 = hexCfg2B := by
      simpa [unsubdivHexEdge2] using List.mem_toFinset.mp x.2
    rcases hx_mem with hxA | hxB
    · rw [(Subtype.ext hxA : x = vA), Equiv.swap_apply_left]
      exact Subtype.ext diagNegGL2_swaps_unsubdivHexEdge2.1
    · rw [(Subtype.ext hxB : x = vB), Equiv.swap_apply_right]
      exact Subtype.ext diagNegGL2_swaps_unsubdivHexEdge2.2.1
  have hsign : chainOrientationSign (glLinRep ℤ ℚ 2) unsubdivHexEdge2 diagNegGL2
      diagNegGL2_swaps_unsubdivHexEdge2.2.2.1 = -1 := by
    rw [chainOrientationSign, hperm_eq_swap, Equiv.Perm.sign_swap hvne]
  refine ⟨hsign, ?_⟩
  rw [hsign]
  decide

/-- Degenerate repeated chain `[sqCfg2, sqCfg2]` of length `2`. -/
def repeatedSqChain2 : List (Finset (Fin 2 → ℚ)) := [sqCfg2, sqCfg2]

/-- Positive profile of `repeatedSqChain2`: length `2`, cards `[4, 4]`, and swap invariance. -/
theorem repeatedSqChain2_entries_and_swap :
    repeatedSqChain2.length = 2 ∧ repeatedSqChain2.map Finset.card = [4, 4] ∧
    ∀ i : Fin 2, actCfg (glLinRep ℤ ℚ 2) 1 repeatedSqChain2[i.val] =
      repeatedSqChain2[(Equiv.swap (0 : Fin 2) 1 i).val] := by
  refine ⟨rfl, by simp [repeatedSqChain2, sqCfg2_card], ?_⟩
  intro i
  fin_cases i
  · simp [repeatedSqChain2]
  · simp [repeatedSqChain2]

/-- **Sharpness 2 (Non-Strict Chain Swap)**: `repeatedSqChain2` fails `IsStrictCfgChain` and
admits the transposition `Equiv.swap (0 : Fin 2) 1` of sign `-1`. -/
theorem repeatedSqChain2_swap_sharpness :
    ¬ IsStrictCfgChain repeatedSqChain2 ∧
    Equiv.Perm.sign (Equiv.swap (0 : Fin 2) 1) = -1 := by
  refine ⟨?_, Equiv.Perm.sign_swap (by decide)⟩
  intro hst
  have hnd := isStrictCfgChain_nodup hst
  simp [repeatedSqChain2] at hnd

/-- Collinear nonzero configuration `{![1, 0], ![-1, 0]}` in `Fin 2 → ℚ`. -/
def collinearCfg2 : Finset (Fin 2 → ℚ) := {![1, 0], ![-1, 0]}

/-- `collinearCfg2` has cardinality `2`, is nonempty, and lies inside `sqCfg2`. -/
theorem collinearCfg2_card_and_subset :
    collinearCfg2.card = 2 ∧ collinearCfg2.Nonempty ∧ collinearCfg2 ⊆ sqCfg2 :=
  ⟨by decide, ⟨![1, 0], by decide⟩, by decide⟩

/-- **Sharpness 3a (Collinear Deficiency in `ℚ²`)**: `collinearCfg2` excludes `0`, yet its
`ℚ`-span omits `![0, 1]` and fails `IsWellRoundedCfg`. -/
theorem collinearCfg2_not_wellRounded :
    (0 : Fin 2 → ℚ) ∉ collinearCfg2 ∧ ¬ IsWellRoundedCfg ℚ collinearCfg2 := by
  refine ⟨by decide, ?_⟩
  intro hwr
  have hker : Submodule.span ℚ (collinearCfg2 : Set (Fin 2 → ℚ)) ≤
      LinearMap.ker (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 ↦ ℚ) 1) := by
    rw [Submodule.span_le]
    intro v hv
    rw [Finset.mem_coe] at hv
    simp only [collinearCfg2, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · simp [LinearMap.mem_ker]
    · simp [LinearMap.mem_ker]
  have hmem : (![0, 1] : Fin 2 → ℚ) ∈ Submodule.span ℚ (collinearCfg2 : Set (Fin 2 → ℚ)) := by
    rw [isWellRoundedCfg_span_eq_top hwr]
    trivial
  have hzero : (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 ↦ ℚ) 1) (![0, 1] : Fin 2 → ℚ) = 0 :=
    hker hmem
  norm_num at hzero

/-- Coplanar `4`-vector configuration `{±e₀, ±e₁}` inside `Fin 3 → ℚ`, whose cardinality `4`
exceeds the ambient dimension `3` while failing full-dimensional span. -/
def coplanarCfg3 : Finset (Fin 3 → ℚ) := {![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0]}

/-- `coplanarCfg3` has cardinality `4 ≥ 3`, is nonempty, and lies inside `octCfg3`. -/
theorem coplanarCfg3_card_and_subset :
    coplanarCfg3.card = 4 ∧ 3 ≤ coplanarCfg3.card ∧
    coplanarCfg3.Nonempty ∧ coplanarCfg3 ⊆ octCfg3 :=
  ⟨by decide, by decide, ⟨![1, 0, 0], by decide⟩, by decide⟩

/-- **Sharpness 3b (Coplanar Deficiency in `ℚ³` Even With `n ≤ card`)**: `coplanarCfg3` excludes
`0` yet fails `IsWellRoundedCfg` because its `ℚ`-span lies in `x₂ = 0`. -/
theorem coplanarCfg3_not_wellRounded :
    (0 : Fin 3 → ℚ) ∉ coplanarCfg3 ∧ ¬ IsWellRoundedCfg ℚ coplanarCfg3 := by
  refine ⟨by decide, ?_⟩
  intro hwr
  have hker : Submodule.span ℚ (coplanarCfg3 : Set (Fin 3 → ℚ)) ≤
      LinearMap.ker (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 3 ↦ ℚ) 2) := by
    rw [Submodule.span_le]
    intro v hv
    rw [Finset.mem_coe] at hv
    simp only [coplanarCfg3, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · simp [LinearMap.mem_ker]
    · simp [LinearMap.mem_ker]
    · simp [LinearMap.mem_ker]
    · simp [LinearMap.mem_ker]
  have hmem : (![0, 0, 1] : Fin 3 → ℚ) ∈ Submodule.span ℚ (coplanarCfg3 : Set (Fin 3 → ℚ)) := by
    rw [isWellRoundedCfg_span_eq_top hwr]
    trivial
  have hzero : (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 3 ↦ ℚ) 2) (![0, 0, 1] : Fin 3 → ℚ) = 0 :=
    hker hmem
  norm_num at hzero

/-- Intermediate `5`-vector well-rounded configuration `midCfg2` in `Fin 2 → ℚ`. -/
def midCfg2 : Finset (Fin 2 → ℚ) := {![1, 0], ![-1, 0], ![0, 1], ![0, -1], ![1, 1]}

/-- `2`-simplex strict flag `w2FlagChain = [sqCfg2, midCfg2, hexCfg2]` in `Fin 2 → ℚ`. -/
def w2FlagChain : List (Finset (Fin 2 → ℚ)) := [sqCfg2, midCfg2, hexCfg2]

/-- `midCfg2` is well-rounded of cardinality `5`, and `w2FlagChain` is a strict chain. -/
theorem midCfg2_wellRounded_and_w2FlagChain_strict :
    IsWellRoundedCfg ℚ midCfg2 ∧ midCfg2.card = 5 ∧ IsStrictCfgChain w2FlagChain := by
  have hwr : IsWellRoundedCfg ℚ midCfg2 :=
    isWellRoundedCfg_mono isWellRoundedCfg_sqCfg2 (by decide) (by decide)
  have h01 : sqCfg2 ⊂ midCfg2 := by decide
  have h12 : midCfg2 ⊂ hexCfg2 := by decide
  refine ⟨hwr, by decide, ?_⟩
  rw [isStrictCfgChain_iff_isChain]
  exact ⟨List.cons_ne_nil _ _, by simp [w2FlagChain, h01, h12]⟩

/-- **Sharpness 4 (Simplicial Face Order Sensitivity)**: on `w2FlagChain = [sqCfg2, midCfg2,
hexCfg2]` with `i = 0 < j = 2`, the shifted identity `faceDelete (faceDelete w2FlagChain 2) 0 =
faceDelete (faceDelete w2FlagChain 0) 1` holds, whereas omitting the `j - 1` shift (`2` instead of
`1`) or deleting `0` twice produces distinct chains. -/
theorem faceDelete_w2FlagChain_order_sensitivity :
    faceDelete (faceDelete w2FlagChain 2) 0 = faceDelete (faceDelete w2FlagChain 0) 1 ∧
    faceDelete (faceDelete w2FlagChain 2) 0 ≠ faceDelete (faceDelete w2FlagChain 0) 2 ∧
    faceDelete (faceDelete w2FlagChain 2) 0 ≠ faceDelete (faceDelete w2FlagChain 0) 0 := by
  refine ⟨faceDelete_faceDelete w2FlagChain (by decide) (by decide) (by decide), ?_, ?_⟩
  · intro h
    have hlen := congrArg List.length h
    simp [w2FlagChain, faceDelete] at hlen
  · intro h
    change [midCfg2] = [hexCfg2] at h
    have hhd : midCfg2 = hexCfg2 := List.head_eq_of_cons_eq h
    have hcard := congrArg Finset.card hhd
    rw [midCfg2_wellRounded_and_w2FlagChain_strict.2.1, hexCfg2_card] at hcard
    omega

end Algebra.KTheory.BarycentSubdivWn
