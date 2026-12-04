module

public import PaperLib.Geometry.Convex.Zonotope
public import PaperLib.RepresentationTheory.HallAlgebra.FramedQuiver
public import PaperLib.RepresentationTheory.Quiver.WeightLattice
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.NumberTheory.Real.Irrational
public import TauCeti.RepresentationTheory.Quiver.Representation.DimensionVector
import Mathlib.Tactic.Linarith

/-!
# Quiver Weight Polytopes, Magic Window Widths, and Good Linearizations

Let $Q$ be a finite quiver and let $d : Q_0 \to \mathbb{N}$ be a dimension vector. Building
directly on `Quiver.WeightCoord`, `Quiver.WeylGroup`, `Quiver.sigmaWeight`, `Quiver.tauWeight`,
and `Quiver.rhoHalfPosRoots` (`PaperLib.RepresentationTheory.Quiver.WeightLattice`),
`Convex.zonotope` (`PaperLib.Geometry.Convex.Zonotope`), `Quiver.repSpaceDim` and
`Quiver.gaugeDim` (`PaperLib.RepresentationTheory.HallAlgebra.FramedQuiver`), and
`TauCeti.DimVector`, this module develops quiver weight zonotopes, magic window widths, and good
linearizations:

1. **Symmetric/very symmetric quivers and quiver weight zonotopes**:
   - `Quiver.IsSymmetricQuiver` and `Quiver.IsVerySymmetricQuiver`.
   - Arrow weight indices `Quiver.ArrowWeightIndex Q d` and framed weight indices
     `Quiver.FramedWeightIndex Q d`, generating the unframed polytope `Quiver.quiverPolytopeW Q d`
     ($\mathbf{W}(d)$) and framed polytope `Quiver.quiverPolytopeV Q d` ($\mathbf{V}(d)$) via
     `Convex.zonotope`.
   - Polytopality, convexity, inclusion $\mathbf{W}(d) \subseteq \mathbf{V}(d)$, hyperplane
     containment $\mathbf{W}(d) \subseteq M(d)_{0, \mathbb{R}}$, Weyl invariance, central symmetry
     around $0$ under `IsSymmetricQuiver`, and good-weight predicate `Quiver.IsGoodQuiverWeight`
     with irrational-shift criteria.
2. **Magic window widths and support bounds**:
   - `Quiver.quiverWindowWidth Q d lam` ($n_\lambda$) defined from dual representation and Lie
     algebra positive-weight sums, together with window-strip inequalities relating
     `cocharPairing lam x` to `quiverPolytopeW` support bounds.
3. **`[Nontrivial]` witnesses**:
   - Positive and negative witnesses for `IsSymmetricQuiver`, `IsVerySymmetricQuiver`,
     `IsGoodQuiverWeight` (`√2 • σ` vs. `0`), and `quiverPolytopeW` membership.

## Main declarations

* `Quiver.IsSymmetricQuiver`, `Quiver.IsVerySymmetricQuiver`, `Quiver.ArrowWeightIndex`,
  `Quiver.FramedWeightIndex`, `Quiver.arrowWeightVector`, `Quiver.framedWeightVector`,
  `Quiver.quiverPolytopeW`, `Quiver.quiverPolytopeV`, `Quiver.quiverWindowWidth`,
  `Quiver.IsGoodQuiverWeight`, `Quiver.isGoodQuiverWeight_smul_sigmaWeight_of_irrational`.
* `Quiver.exists_isSymmetricQuiver_witnesses`,
  `Quiver.exists_isGoodQuiverWeight_witnesses`, `Quiver.exists_mem_quiverPolytopeW_witnesses`.
-/

@[expose] public section

namespace Quiver

open scoped BigOperators Pointwise

section QuiverPolytopes

variable (Q : Type*) [_root_.Quiver Q]

/-- A quiver $Q$ is **symmetric** if for every pair of vertices $a, b$, the number of arrows
from $a$ to $b$ equals the number of arrows from $b$ to $a$. -/
def IsSymmetricQuiver [∀ a b : Q, Fintype (a ⟶ b)] : Prop :=
  ∀ a b : Q, Fintype.card (a ⟶ b) = Fintype.card (b ⟶ a)

/-- Characterization of `Quiver.IsSymmetricQuiver`. -/
@[simp, grind =]
theorem isSymmetricQuiver_iff [∀ a b : Q, Fintype (a ⟶ b)] :
    IsSymmetricQuiver Q ↔ ∀ a b : Q, Fintype.card (a ⟶ b) = Fintype.card (b ⟶ a) := Iff.rfl

/-- A quiver $Q$ is **very symmetric** if there exists $A \ge 1$ such that every pair $(a, b)$ has
exactly $A$ arrows from $a$ to $b$. -/
def IsVerySymmetricQuiver [∀ a b : Q, Fintype (a ⟶ b)] : Prop :=
  ∃ A : ℕ, 0 < A ∧ ∀ a b : Q, Fintype.card (a ⟶ b) = A

/-- Characterization of `Quiver.IsVerySymmetricQuiver`. -/
@[simp, grind =]
theorem isVerySymmetricQuiver_iff [∀ a b : Q, Fintype (a ⟶ b)] :
    IsVerySymmetricQuiver Q ↔ ∃ A : ℕ, 0 < A ∧ ∀ a b : Q, Fintype.card (a ⟶ b) = A := Iff.rfl

/-- Every very symmetric quiver is symmetric. -/
theorem IsVerySymmetricQuiver.isSymmetricQuiver [∀ a b : Q, Fintype (a ⟶ b)]
    (hQ : IsVerySymmetricQuiver Q) : IsSymmetricQuiver Q := by
  rcases hQ with ⟨A, _, hA⟩
  exact fun a b ↦ (hA a b).trans (hA b a).symm

/-- Index type for the multiset $\mathscr{A}$ of $T(d)$-weights of $R(d)$: triples of an arrow
$e : a \to b$ and coordinate indices $i \in \mathrm{Fin}(d^a)$, $j \in \mathrm{Fin}(d^b)$. -/
abbrev ArrowWeightIndex (d : Q → ℕ) : Type _ :=
  (a : Q) × (b : Q) × (a ⟶ b) × Fin (d a) × Fin (d b)

/-- Index type for the multiset $\mathscr{C} = \mathscr{A} \sqcup \mathscr{B}$ of $T(d)$-weights of
the framed representation space $R^f(d) = R(d) \oplus V(d)$. -/
abbrev FramedWeightIndex (d : Q → ℕ) : Type _ :=
  ArrowWeightIndex Q d ⊕ WeightCoord d

section

variable [DecidableEq Q]

/-- Real $T(d)$-weight vector $\beta^a_i - \beta^b_j$ associated to an arrow weight index. -/
def arrowWeightVector (d : Q → ℕ) (idx : ArrowWeightIndex Q d) : WeightCoord d → ℝ :=
  stdBasisRealWeight d ⟨idx.1, idx.2.2.2.1⟩ - stdBasisRealWeight d ⟨idx.2.1, idx.2.2.2.2⟩

/-- Evaluation of `Quiver.arrowWeightVector`. -/
@[simp, grind =]
theorem arrowWeightVector_apply (d : Q → ℕ) (a b : Q) (e : a ⟶ b) (i : Fin (d a))
    (j : Fin (d b)) :
    arrowWeightVector Q d ⟨a, b, e, i, j⟩ =
      stdBasisRealWeight d ⟨a, i⟩ - stdBasisRealWeight d ⟨b, j⟩ := rfl

/-- Real $T(d)$-weight vector associated to a framed representation-space weight index. -/
def framedWeightVector (d : Q → ℕ) : FramedWeightIndex Q d → (WeightCoord d → ℝ)
  | Sum.inl idx => arrowWeightVector Q d idx
  | Sum.inr p => stdBasisRealWeight d p

/-- Evaluation of `Quiver.framedWeightVector` on `Sum.inl`. -/
@[simp, grind =]
theorem framedWeightVector_inl (d : Q → ℕ) (idx : ArrowWeightIndex Q d) :
    framedWeightVector Q d (Sum.inl idx) = arrowWeightVector Q d idx := rfl

/-- Evaluation of `Quiver.framedWeightVector` on `Sum.inr`. -/
@[simp, grind =]
theorem framedWeightVector_inr (d : Q → ℕ) (p : WeightCoord d) :
    framedWeightVector Q d (Sum.inr p) = stdBasisRealWeight d p := rfl

/-- Every arrow weight vector lies in the zero-sum hyperplane `zeroSumRealWeights d`. -/
theorem arrowWeightVector_mem_zeroSumRealWeights [Fintype Q] (d : Q → ℕ)
    (idx : ArrowWeightIndex Q d) :
    arrowWeightVector Q d idx ∈ zeroSumRealWeights d :=
  stdBasisRealWeight_sub_mem_zeroSumRealWeights d _ _

end

variable [Fintype Q] [DecidableEq Q] [∀ a b : Q, Fintype (a ⟶ b)]

/-- The quiver magic polytope $\mathbf{W}(d) = \frac{1}{2}\sum_{\beta \in \mathscr{A}}[0,\beta]$
in $M(d)_{\mathbb{R}}$, defined via `Convex.zonotope`. -/
noncomputable def quiverPolytopeW (d : Q → ℕ) : Set (WeightCoord d → ℝ) :=
  ((1 / 2 : ℝ) • Convex.zonotope Finset.univ (arrowWeightVector Q d))

/-- Definitional unfolding of `Quiver.quiverPolytopeW`. -/
theorem quiverPolytopeW_def (d : Q → ℕ) :
    quiverPolytopeW Q d = (1 / 2 : ℝ) • Convex.zonotope Finset.univ (arrowWeightVector Q d) := rfl

/-- Membership criterion for `Quiver.quiverPolytopeW`. -/
@[simp, grind =]
theorem mem_quiverPolytopeW_iff {d : Q → ℕ} {x : WeightCoord d → ℝ} :
    x ∈ quiverPolytopeW Q d ↔
      (2 : ℝ) • x ∈ Convex.zonotope Finset.univ (arrowWeightVector Q d) := by
  rw [quiverPolytopeW_def, Set.mem_smul_set_iff_inv_smul_mem₀ (by norm_num)]
  norm_num

/-- The framed quiver polytope $\mathbf{V}(d) = \frac{1}{2}\sum_{\beta \in \mathscr{C}}[0,\beta]$
in $M(d)_{\mathbb{R}}$, defined via `Convex.zonotope`. -/
noncomputable def quiverPolytopeV (d : Q → ℕ) : Set (WeightCoord d → ℝ) :=
  ((1 / 2 : ℝ) • Convex.zonotope Finset.univ (framedWeightVector Q d))

/-- Definitional unfolding of `Quiver.quiverPolytopeV`. -/
theorem quiverPolytopeV_def (d : Q → ℕ) :
    quiverPolytopeV Q d = (1 / 2 : ℝ) • Convex.zonotope Finset.univ (framedWeightVector Q d) := rfl

/-- Membership criterion for `Quiver.quiverPolytopeV`. -/
@[simp, grind =]
theorem mem_quiverPolytopeV_iff {d : Q → ℕ} {x : WeightCoord d → ℝ} :
    x ∈ quiverPolytopeV Q d ↔
      (2 : ℝ) • x ∈ Convex.zonotope Finset.univ (framedWeightVector Q d) := by
  rw [quiverPolytopeV_def, Set.mem_smul_set_iff_inv_smul_mem₀ (by norm_num)]
  norm_num

/-- `quiverPolytopeW Q d` is a convex polytope (`Convex.IsPolytope`). -/
theorem isPolytope_quiverPolytopeW (d : Q → ℕ) : Convex.IsPolytope (quiverPolytopeW Q d) := by
  rw [quiverPolytopeW_def, ← Set.image_smul]
  exact (Convex.isPolytope_zonotope Finset.univ (arrowWeightVector Q d)).image_linearMap
    ((1 / 2 : ℝ) • LinearMap.id)

/-- `quiverPolytopeV Q d` is a convex polytope (`Convex.IsPolytope`). -/
theorem isPolytope_quiverPolytopeV (d : Q → ℕ) : Convex.IsPolytope (quiverPolytopeV Q d) := by
  rw [quiverPolytopeV_def, ← Set.image_smul]
  exact (Convex.isPolytope_zonotope Finset.univ (framedWeightVector Q d)).image_linearMap
    ((1 / 2 : ℝ) • LinearMap.id)

/-- `quiverPolytopeW Q d` is convex. -/
theorem convex_quiverPolytopeW (d : Q → ℕ) : Convex ℝ (quiverPolytopeW Q d) :=
  (isPolytope_quiverPolytopeW Q d).convex

/-- `quiverPolytopeV Q d` is convex. -/
theorem convex_quiverPolytopeV (d : Q → ℕ) : Convex ℝ (quiverPolytopeV Q d) :=
  (isPolytope_quiverPolytopeV Q d).convex

/-- `0` belongs to `quiverPolytopeW Q d`. -/
theorem zero_mem_quiverPolytopeW (d : Q → ℕ) : (0 : WeightCoord d → ℝ) ∈ quiverPolytopeW Q d := by
  rw [mem_quiverPolytopeW_iff, smul_zero]
  exact Convex.zero_mem_zonotope _ _

/-- `0` belongs to `quiverPolytopeV Q d`. -/
theorem zero_mem_quiverPolytopeV (d : Q → ℕ) : (0 : WeightCoord d → ℝ) ∈ quiverPolytopeV Q d := by
  rw [mem_quiverPolytopeV_iff, smul_zero]
  exact Convex.zero_mem_zonotope _ _

/-- `quiverPolytopeW Q d` is contained in the zero-sum hyperplane `zeroSumRealWeights d`. -/
theorem quiverPolytopeW_subset_zeroSumRealWeights (d : Q → ℕ) :
    quiverPolytopeW Q d ⊆ (zeroSumRealWeights d : Set (WeightCoord d → ℝ)) := by
  intro x hx
  obtain ⟨c, -, hsum⟩ := (mem_quiverPolytopeW_iff Q).mp hx
  have hx_eq :
      x = (1 / 2 : ℝ) • ∑ idx : ArrowWeightIndex Q d, c idx • arrowWeightVector Q d idx := by
    rw [hsum, smul_smul]; norm_num
  rw [hx_eq]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun idx _ ↦
    Submodule.smul_mem _ _ (arrowWeightVector_mem_zeroSumRealWeights Q d idx))

/-- Every point of `quiverPolytopeW Q d` has coordinate sum `0`. -/
theorem sum_eq_zero_of_mem_quiverPolytopeW {d : Q → ℕ} {x : WeightCoord d → ℝ}
    (hx : x ∈ quiverPolytopeW Q d) : ∑ p : WeightCoord d, x p = 0 :=
  (mem_zeroSumRealWeights_iff d).mp (quiverPolytopeW_subset_zeroSumRealWeights Q d hx)

/-- Minkowski decomposition
$\mathbf{V}(d) = \mathbf{W}(d) + \frac{1}{2}\sum_{\beta \in \mathscr{B}}[0,\beta]$. -/
theorem quiverPolytopeV_eq_quiverPolytopeW_add (d : Q → ℕ) :
    quiverPolytopeV Q d =
      quiverPolytopeW Q d + (1 / 2 : ℝ) • Convex.zonotope Finset.univ (stdBasisRealWeight d) := by
  classical
  have hcov : (Finset.univ : Finset (FramedWeightIndex Q d)) =
      Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
        Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext idx; rcases idx with idx | p <;> simp
  have hdisj : Disjoint (Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ :
        Finset (FramedWeightIndex Q d))
      (Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩) := by
    rw [Finset.disjoint_left]; intro idx h1 h2
    simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and] at h1 h2
    rcases h1 with ⟨_, rfl⟩; rcases h2 with ⟨_, h⟩; cases h
  rw [quiverPolytopeV_def, quiverPolytopeW_def, hcov, Convex.zonotope_union hdisj,
    Convex.zonotope_map, Convex.zonotope_map]
  have hL : framedWeightVector Q d ∘ (⟨Sum.inl, Sum.inl_injective⟩ : _ ↪ FramedWeightIndex Q d) =
      arrowWeightVector Q d := rfl
  have hR : framedWeightVector Q d ∘ (⟨Sum.inr, Sum.inr_injective⟩ : _ ↪ FramedWeightIndex Q d) =
      stdBasisRealWeight d := rfl
  rw [hL, hR]
  ext y
  simp only [Set.mem_smul_set, Set.mem_add]
  constructor
  · rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, rfl⟩
    exact ⟨(1 / 2 : ℝ) • u, ⟨u, hu, rfl⟩, (1 / 2 : ℝ) • v, ⟨v, hv, rfl⟩, (smul_add _ _ _).symm⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨u + v, ⟨u, hu, v, hv, rfl⟩, smul_add _ _ _⟩

/-- $\mathbf{W}(d) \subseteq \mathbf{V}(d)$. -/
theorem quiverPolytopeW_subset_quiverPolytopeV (d : Q → ℕ) :
    quiverPolytopeW Q d ⊆ quiverPolytopeV Q d := by
  rw [quiverPolytopeV_eq_quiverPolytopeW_add]
  intro x hx
  exact ⟨x, hx, 0, Set.mem_smul_set.mpr ⟨0, Convex.zero_mem_zonotope _ _, smul_zero _⟩, add_zero x⟩

/-- In a symmetric quiver, the sum of all arrow weight vectors $\sum_{\beta \in \mathscr{A}} \beta$
vanishes identically. -/
theorem sum_arrowWeightVector_eq_zero_of_isSymmetric (hQ : IsSymmetricQuiver Q) (d : Q → ℕ) :
    ∑ idx : ArrowWeightIndex Q d, arrowWeightVector Q d idx = 0 := by
  have h1 : ∑ idx : ArrowWeightIndex Q d, arrowWeightVector Q d idx =
      ∑ a : Q, ∑ b : Q, ((Fintype.card (a ⟶ b) : ℝ) •
        ∑ i : Fin (d a), ∑ j : Fin (d b),
          (stdBasisRealWeight d ⟨a, i⟩ - stdBasisRealWeight d ⟨b, j⟩)) := by
    simp only [ArrowWeightIndex, Fintype.sum_sigma, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [Finset.sum_const, Finset.card_univ, arrowWeightVector_apply, Nat.cast_smul_eq_nsmul]
  rw [h1]
  have hneg : ∀ a b : Q,
      (∑ i : Fin (d a), ∑ j : Fin (d b),
        (stdBasisRealWeight d ⟨a, i⟩ - stdBasisRealWeight d ⟨b, j⟩)) =
      -(∑ i : Fin (d b), ∑ j : Fin (d a),
        (stdBasisRealWeight d ⟨b, i⟩ - stdBasisRealWeight d ⟨a, j⟩)) := by
    intro a b
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun i j ↦ stdBasisRealWeight d ⟨a, i⟩ - stdBasisRealWeight d ⟨b, j⟩)]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    abel
  have hpair : ∀ a b : Q,
      (Fintype.card (a ⟶ b) : ℝ) • ∑ i : Fin (d a), ∑ j : Fin (d b),
          (stdBasisRealWeight d ⟨a, i⟩ - stdBasisRealWeight d ⟨b, j⟩) +
        (Fintype.card (b ⟶ a) : ℝ) • ∑ i : Fin (d b), ∑ j : Fin (d a),
          (stdBasisRealWeight d ⟨b, i⟩ - stdBasisRealWeight d ⟨a, j⟩) = 0 := by
    intro a b
    rw [hQ a b, hneg a b, smul_neg, neg_add_cancel]
  have hhalf : (2 : ℝ) • (∑ a : Q, ∑ b : Q, (Fintype.card (a ⟶ b) : ℝ) •
      ∑ i : Fin (d a), ∑ j : Fin (d b),
        (stdBasisRealWeight d ⟨a, i⟩ - stdBasisRealWeight d ⟨b, j⟩)) = 0 := by
    rw [two_smul]
    nth_rw 2 [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun b _ ↦ hpair a b
  exact (smul_eq_zero.mp hhalf).resolve_left (by norm_num)

/-- **Central symmetry of $\mathbf{W}(d)$**: for a symmetric quiver,
`-x ∈ quiverPolytopeW Q d ↔ x ∈ quiverPolytopeW Q d`. -/
theorem neg_mem_quiverPolytopeW_iff_of_isSymmetric (hQ : IsSymmetricQuiver Q) (d : Q → ℕ)
    {x : WeightCoord d → ℝ} :
    -x ∈ quiverPolytopeW Q d ↔ x ∈ quiverPolytopeW Q d := by
  rw [mem_quiverPolytopeW_iff, mem_quiverPolytopeW_iff, smul_neg]
  have h := Convex.sub_mem_zonotope_iff (s := Finset.univ) (v := arrowWeightVector Q d)
    (x := (2 : ℝ) • x)
  rwa [sum_arrowWeightVector_eq_zero_of_isSymmetric Q hQ d, zero_sub] at h

/-- **Weyl invariance of $\mathbf{W}(d)$**: if `x ∈ quiverPolytopeW Q d`, then `weylAct d g x` also
belongs to `quiverPolytopeW Q d` for every `g : WeylGroup d`. -/
theorem weylAct_mem_quiverPolytopeW (d : Q → ℕ) (g : WeylGroup d) {x : WeightCoord d → ℝ}
    (hx : x ∈ quiverPolytopeW Q d) : weylAct d g x ∈ quiverPolytopeW Q d := by
  rw [mem_quiverPolytopeW_iff] at hx ⊢
  obtain ⟨c, hc, hsum⟩ := hx
  let permIdx : ArrowWeightIndex Q d → ArrowWeightIndex Q d :=
    fun idx ↦ ⟨idx.1, idx.2.1, idx.2.2.1, g idx.1 idx.2.2.2.1, g idx.2.1 idx.2.2.2.2⟩
  let permIdxInv : ArrowWeightIndex Q d → ArrowWeightIndex Q d :=
    fun idx ↦ ⟨idx.1, idx.2.1, idx.2.2.1, (g idx.1)⁻¹ idx.2.2.2.1, (g idx.2.1)⁻¹ idx.2.2.2.2⟩
  let equivIdx : ArrowWeightIndex Q d ≃ ArrowWeightIndex Q d :=
    { toFun := permIdx
      invFun := permIdxInv
      left_inv := fun ⟨a, b, e, i, j⟩ ↦ by simp [permIdx, permIdxInv]
      right_inv := fun ⟨a, b, e, i, j⟩ ↦ by simp [permIdx, permIdxInv] }
  have hvec : ∀ idx,
      weylAct d g (arrowWeightVector Q d idx) = arrowWeightVector Q d (permIdx idx) := by
    intro ⟨a, b, e, i, j⟩
    ext ⟨v, k⟩
    simp only [weylAct_apply, arrowWeightVector_apply, Pi.sub_apply, stdBasisRealWeight_apply,
      permIdx]
    have h1 : ((⟨v, (g v)⁻¹ k⟩ : WeightCoord d) = ⟨a, i⟩) ↔
        ((⟨v, k⟩ : WeightCoord d) = ⟨a, g a i⟩) := by
      simp only [Sigma.mk.inj_iff]
      constructor
      · rintro ⟨rfl, hk⟩; refine ⟨rfl, ?_⟩
        cases hk; simp
      · rintro ⟨rfl, hk⟩; refine ⟨rfl, ?_⟩
        cases hk; simp
    have h2 : ((⟨v, (g v)⁻¹ k⟩ : WeightCoord d) = ⟨b, j⟩) ↔
        ((⟨v, k⟩ : WeightCoord d) = ⟨b, g b j⟩) := by
      simp only [Sigma.mk.inj_iff]
      constructor
      · rintro ⟨rfl, hk⟩; refine ⟨rfl, ?_⟩
        cases hk; simp
      · rintro ⟨rfl, hk⟩; refine ⟨rfl, ?_⟩
        cases hk; simp
    simp only [h1, h2]
  refine ⟨fun idx ↦ c (equivIdx.symm idx), fun idx _ ↦ hc _ (Finset.mem_univ _), ?_⟩
  have hact : ∑ idx : ArrowWeightIndex Q d, c (equivIdx.symm idx) • arrowWeightVector Q d idx =
      ∑ idx : ArrowWeightIndex Q d, c idx • arrowWeightVector Q d (permIdx idx) := by
    refine Fintype.sum_equiv equivIdx.symm _ _ fun idx ↦ ?_
    change c (equivIdx.symm idx) • arrowWeightVector Q d idx =
      c (equivIdx.symm idx) • arrowWeightVector Q d (permIdx (equivIdx.symm idx))
    rw [show permIdx (equivIdx.symm idx) = idx from equivIdx.apply_symm_apply idx]
  rw [hact]
  ext ⟨v, k⟩
  have hsumk := congrFun hsum (weylPerm d g⁻¹ ⟨v, k⟩)
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, weylPerm_apply, weylAct_apply,
    Pi.inv_apply] at hsumk ⊢
  rw [← hsumk]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  congr 1
  have hvk := congrFun (hvec idx) ⟨v, k⟩
  simp only [weylAct_apply] at hvk
  exact hvk.symm

/-- Weyl-invariant weights in `quiverPolytopeW Q d` satisfy support bounds against cocharacters. -/
theorem abs_cocharPairing_le_of_mem_quiverPolytopeW {d : Q → ℕ} {x : WeightCoord d → ℝ}
    (hx : x ∈ quiverPolytopeW Q d) (hQ : IsSymmetricQuiver Q) (lam : WeightCoord d → ℤ) :
    |cocharPairing d lam x| ≤
      (1 / 2 : ℝ) * ∑ idx ∈ Convex.zonotopePosIndices Finset.univ (arrowWeightVector Q d)
          (cocharFunctional d lam), cocharFunctional d lam (arrowWeightVector Q d idx) := by
  have hx2 := (mem_quiverPolytopeW_iff Q).mp hx
  have hnx2 :=
    (mem_quiverPolytopeW_iff Q).mp ((neg_mem_quiverPolytopeW_iff_of_isSymmetric Q hQ d).mpr hx)
  have hup := Convex.apply_le_sum_zonotopePosIndices_of_mem_zonotope (cocharFunctional d lam) hx2
  have hlo := Convex.apply_le_sum_zonotopePosIndices_of_mem_zonotope (cocharFunctional d lam) hnx2
  simp only [cocharFunctional_apply, map_smul, map_neg, smul_eq_mul] at hup hlo ⊢
  rw [abs_le]
  constructor <;> linarith

end QuiverPolytopes

section WindowWidthsAndGoodWeights

variable {I : Type*} [Fintype I]

section Width

variable (Q : Type*) [_root_.Quiver Q] [Fintype Q] [DecidableEq Q] [∀ a b : Q, Fintype (a ⟶ b)]

/-- Positive-weight sum $\langle \lambda, \det(R(d)^\vee)^{\lambda \ge 0}\rangle -
\langle \lambda, \det(\mathfrak{g}(d)^\vee)^{\lambda > 0}\rangle$, equal to the magic
category window width $n_\lambda$. -/
noncomputable def quiverWindowWidth (d : Q → ℕ) (lam : WeightCoord d → ℤ) : ℝ :=
  (∑ idx : ArrowWeightIndex Q d,
      max (0 : ℝ) (-cocharPairing d lam (arrowWeightVector Q d idx))) -
    ∑ a : Q, ∑ i : Fin (d a), ∑ j : Fin (d a),
      max (0 : ℝ) ((lam ⟨a, j⟩ : ℝ) - (lam ⟨a, i⟩ : ℝ))

/-- Definitional unfolding of `Quiver.quiverWindowWidth`. -/
theorem quiverWindowWidth_def (d : Q → ℕ) (lam : WeightCoord d → ℤ) :
    quiverWindowWidth Q d lam =
      (∑ idx : ArrowWeightIndex Q d,
          max (0 : ℝ) (-cocharPairing d lam (arrowWeightVector Q d idx))) -
        ∑ a : Q, ∑ i : Fin (d a), ∑ j : Fin (d a),
          max (0 : ℝ) ((lam ⟨a, j⟩ : ℝ) - (lam ⟨a, i⟩ : ℝ)) := rfl

/-- Diagonal cocharacters have vanishing window width $n_{1_d} = 0$. -/
@[simp]
theorem quiverWindowWidth_diagCochar (d : Q → ℕ) :
    quiverWindowWidth Q d (diagCochar d) = 0 := by
  have hzero : ∀ idx : ArrowWeightIndex Q d,
      cocharPairing d (diagCochar d) (arrowWeightVector Q d idx) = 0 := fun idx ↦
    (mem_zeroSumRealWeights_iff_cocharPairing_diagCochar d).mp
      (arrowWeightVector_mem_zeroSumRealWeights Q d idx)
  rw [quiverWindowWidth_def]
  simp only [diagCochar_apply, Int.cast_one, sub_self, max_self, Finset.sum_const_zero, sub_zero]
  refine Finset.sum_eq_zero fun idx _ ↦ ?_
  rw [hzero idx, neg_zero, max_self]

/-- For a symmetric quiver, the positive-arrow sum equals the negative-arrow sum in
`quiverWindowWidth`. -/
theorem sum_max_neg_cocharPairing_eq_sum_posIndices (hQ : IsSymmetricQuiver Q) (d : Q → ℕ)
    (lam : WeightCoord d → ℤ) :
    (∑ idx : ArrowWeightIndex Q d,
        max (0 : ℝ) (-cocharPairing d lam (arrowWeightVector Q d idx))) =
      ∑ idx ∈ Convex.zonotopePosIndices Finset.univ (arrowWeightVector Q d)
          (cocharFunctional d lam),
        cocharFunctional d lam (arrowWeightVector Q d idx) := by
  have hzero :=
    congrArg (cocharFunctional d lam) (sum_arrowWeightVector_eq_zero_of_isSymmetric Q hQ d)
  rw [map_sum, map_zero] at hzero
  have hsplit : ∑ idx : ArrowWeightIndex Q d,
      max (0 : ℝ) (-cocharPairing d lam (arrowWeightVector Q d idx)) =
      ∑ idx : ArrowWeightIndex Q d,
        max (0 : ℝ) (cocharPairing d lam (arrowWeightVector Q d idx)) := by
    have hdiff : (∑ idx : ArrowWeightIndex Q d,
          max (0 : ℝ) (cocharPairing d lam (arrowWeightVector Q d idx))) -
        (∑ idx : ArrowWeightIndex Q d,
          max (0 : ℝ) (-cocharPairing d lam (arrowWeightVector Q d idx))) =
        ∑ idx : ArrowWeightIndex Q d, cocharPairing d lam (arrowWeightVector Q d idx) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      rcases le_total 0 (cocharPairing d lam (arrowWeightVector Q d idx)) with h | h
      · rw [max_eq_right h, max_eq_left (neg_nonpos.mpr h), sub_zero]
      · rw [max_eq_left h, max_eq_right (neg_nonneg.mpr h), zero_sub, neg_neg]
    have h0 :
        ∑ idx : ArrowWeightIndex Q d, cocharPairing d lam (arrowWeightVector Q d idx) = 0 := by
      simpa [cocharFunctional_apply] using hzero
    linarith
  rw [hsplit, Convex.zonotopePosIndices_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  change max 0 (cocharPairing d lam (arrowWeightVector Q d idx)) =
    if 0 < cocharPairing d lam (arrowWeightVector Q d idx) then
      cocharPairing d lam (arrowWeightVector Q d idx)
    else 0
  rcases lt_trichotomy 0 (cocharPairing d lam (arrowWeightVector Q d idx)) with h | h | h
  · rw [max_eq_right h.le, eq_comm, ite_eq_left_iff]; exact fun hn ↦ absurd h hn
  · rw [← h, max_self, eq_comm, ite_eq_right_iff]; exact fun hn ↦ absurd hn (lt_irrefl 0)
  · rw [max_eq_left h.le, eq_comm, ite_eq_right_iff]; exact fun hn ↦ absurd hn (not_lt.mpr h.le)

/-- **Magic polytope-to-width inequality**: if `x ∈ quiverPolytopeW Q d` (and `Q` is symmetric),
then `|⟨λ, x⟩| ≤ (1 / 2) * (n_λ + ∑_g max(0, λ_j - λ_i))`. -/
theorem abs_cocharPairing_sub_le_half_windowWidth_add_lie {d : Q → ℕ} (hQ : IsSymmetricQuiver Q)
    {x : WeightCoord d → ℝ} (hx : x ∈ quiverPolytopeW Q d) (lam : WeightCoord d → ℤ) :
    |cocharPairing d lam x| ≤
      (1 / 2 : ℝ) * (quiverWindowWidth Q d lam +
        ∑ a : Q, ∑ i : Fin (d a), ∑ j : Fin (d a),
          max (0 : ℝ) ((lam ⟨a, j⟩ : ℝ) - (lam ⟨a, i⟩ : ℝ))) := by
  have h := abs_cocharPairing_le_of_mem_quiverPolytopeW Q hx hQ lam
  rw [← sum_max_neg_cocharPairing_eq_sum_posIndices Q hQ d lam] at h
  linarith [quiverWindowWidth_def Q d lam]

end Width

/-- A Weyl-invariant real weight $\delta \in M(d)^{W_d}_{\mathbb{R}}$ is **good** if for every
nonzero dominant cocharacter $\lambda \ne 0$ with $\langle \lambda, \beta^a_i \rangle \in \{-1, 0\}$
for all $(a, i)$, one has $\langle \lambda, 2\delta \rangle \notin \mathbb{Z}$. -/
def IsGoodQuiverWeight (d : I → ℕ) (delta : WeightCoord d → ℝ) : Prop :=
  IsWeylInvariant d delta ∧
    ∀ lam : WeightCoord d → ℤ, lam ≠ 0 → IsDominantCochar d lam →
      (∀ p : WeightCoord d, lam p = -1 ∨ lam p = 0) →
      ¬ ∃ n : ℤ, cocharPairing d lam ((2 : ℝ) • delta) = n

/-- Definitional unfolding of `Quiver.IsGoodQuiverWeight`. -/
theorem isGoodQuiverWeight_def (d : I → ℕ) (delta : WeightCoord d → ℝ) :
    IsGoodQuiverWeight d delta =
      (IsWeylInvariant d delta ∧
        ∀ lam : WeightCoord d → ℤ, lam ≠ 0 → IsDominantCochar d lam →
          (∀ p : WeightCoord d, lam p = -1 ∨ lam p = 0) →
          ¬ ∃ n : ℤ, cocharPairing d lam ((2 : ℝ) • delta) = n) := rfl

/-- Characterization of `Quiver.IsGoodQuiverWeight`. -/
@[simp, grind =]
theorem isGoodQuiverWeight_iff {d : I → ℕ} {delta : WeightCoord d → ℝ} :
    IsGoodQuiverWeight d delta ↔
      (IsWeylInvariant d delta ∧
        ∀ lam : WeightCoord d → ℤ, lam ≠ 0 → IsDominantCochar d lam →
          (∀ p : WeightCoord d, lam p = -1 ∨ lam p = 0) →
          ¬ ∃ n : ℤ, cocharPairing d lam ((2 : ℝ) • delta) = n) := Iff.rfl

/-- Translation invariance of `IsGoodQuiverWeight` by any half-integral Weyl-invariant shift
`η` (`∀ p, ∃ k : ℤ, 2 * η p = k`). -/
theorem isGoodQuiverWeight_add_iff_of_halfInt {d : I → ℕ} {delta eta : WeightCoord d → ℝ}
    (hweyl : IsWeylInvariant d eta) (hhalf : ∀ p : WeightCoord d, ∃ k : ℤ, (2 : ℝ) * eta p = k) :
    IsGoodQuiverWeight d (delta + eta) ↔ IsGoodQuiverWeight d delta := by
  have hwadd : IsWeylInvariant d (delta + eta) ↔ IsWeylInvariant d delta := by
    simp only [isWeylInvariant_iff_forall_eq, Pi.add_apply]
    constructor
    · intro h a i j
      have h1 := h a i j
      have h2 := (isWeylInvariant_iff_forall_eq d).mp hweyl a i j
      linarith
    · intro h a i j
      rw [h a i j, (isWeylInvariant_iff_forall_eq d).mp hweyl a i j]
  have hint : ∀ lam : WeightCoord d → ℤ,
      ∃ m : ℤ, cocharPairing d lam ((2 : ℝ) • eta) = m := fun lam ↦ by
    choose k hk using hhalf
    refine ⟨∑ p : WeightCoord d, lam p * k p, ?_⟩
    simp only [cocharPairing_apply, Pi.smul_apply, smul_eq_mul, hk, Int.cast_sum, Int.cast_mul]
  constructor
  · rintro ⟨hW, hG⟩
    refine ⟨hwadd.mp hW, fun lam hne hdom h01 ⟨n, hn⟩ ↦ ?_⟩
    obtain ⟨m, hm⟩ := hint lam
    refine hG lam hne hdom h01 ⟨n + m, ?_⟩
    simp only [cocharPairing_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hn hm ⊢
    have hsum : ∑ p : WeightCoord d, (lam p : ℝ) * (2 * (delta p + eta p)) =
        (∑ p : WeightCoord d, (lam p : ℝ) * (2 * delta p)) +
          ∑ p : WeightCoord d, (lam p : ℝ) * (2 * eta p) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ ↦ by ring
    rw [hsum, hn, hm]; norm_num
  · rintro ⟨hW, hG⟩
    refine ⟨hwadd.mpr hW, fun lam hne hdom h01 ⟨n, hn⟩ ↦ ?_⟩
    obtain ⟨m, hm⟩ := hint lam
    refine hG lam hne hdom h01 ⟨n - m, ?_⟩
    simp only [cocharPairing_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hn hm ⊢
    have hsum : ∑ p : WeightCoord d, (lam p : ℝ) * (2 * (delta p + eta p)) =
        (∑ p : WeightCoord d, (lam p : ℝ) * (2 * delta p)) +
          ∑ p : WeightCoord d, (lam p : ℝ) * (2 * eta p) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ ↦ by ring
    rw [hsum, hm] at hn
    push_cast; linarith

/-- **Irrational slope criterion**: if `μ : ℝ` is irrational (`Irrational μ`), then `μ • σ_d`
is a good weight (`IsGoodQuiverWeight d (μ • sigmaWeight d)`). -/
theorem isGoodQuiverWeight_smul_sigmaWeight_of_irrational (d : I → ℕ) {μ : ℝ} (hμ : Irrational μ) :
    IsGoodQuiverWeight d (μ • sigmaWeight d) := by
  classical
  refine ⟨(isWeylInvariant_iff_forall_eq d).mpr fun _ _ _ ↦ rfl, ?_⟩
  intro lam hne _ h01 ⟨n, hn⟩
  have hex : ∃ p₀ : WeightCoord d, lam p₀ = -1 := by
    by_contra hnone
    push Not at hnone
    apply hne
    ext p
    rcases h01 p with h | h
    · exact absurd h (hnone p)
    · exact h
  obtain ⟨p₀, hp₀⟩ := hex
  let negSet : Finset (WeightCoord d) := Finset.univ.filter fun p ↦ lam p = -1
  have hcard_pos : 0 < negSet.card :=
    Finset.card_pos.mpr ⟨p₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₀⟩⟩
  have hsum : ∑ p : WeightCoord d, lam p = -(negSet.card : ℤ) := by
    have hpt : ∀ p : WeightCoord d, lam p = if lam p = -1 then (-1 : ℤ) else 0 := fun p ↦ by
      rcases h01 p with h | h
      · rw [h, eq_comm, ite_eq_left_iff]; exact fun hn ↦ absurd rfl hn
      · rw [h, eq_comm, ite_eq_right_iff]; exact fun h1 ↦ absurd h1 (by omega)
    have hsum_ite : ∑ p : WeightCoord d, lam p =
        ∑ p : WeightCoord d, if lam p = -1 then (-1 : ℤ) else 0 :=
      Finset.sum_congr rfl fun p _ ↦ hpt p
    rw [hsum_ite, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      nsmul_eq_mul, mul_neg_one]
  have hpair : cocharPairing d lam ((2 : ℝ) • (μ • sigmaWeight d)) =
      ((-2 * (negSet.card : ℤ) : ℤ) : ℝ) * μ := by
    simp only [cocharPairing_apply, Pi.smul_apply, sigmaWeight_apply, smul_eq_mul, mul_one]
    have hmul : ∑ p : WeightCoord d, (lam p : ℝ) * (2 * μ) =
        ((∑ p : WeightCoord d, lam p : ℤ) : ℝ) * (2 * μ) := by
      rw [← Finset.sum_mul, Int.cast_sum]
    rw [hmul, hsum]
    push_cast; ring
  rw [hpair] at hn
  have hmne : (-2 * (negSet.card : ℤ) : ℤ) ≠ 0 := by omega
  let q : ℚ := (n : ℚ) / ((-2 * (negSet.card : ℤ) : ℤ) : ℚ)
  have hq : (q : ℝ) = μ := by
    have hmR : ((-2 * (negSet.card : ℤ) : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hmne
    have hdiv : (n : ℝ) / ((-2 * (negSet.card : ℤ) : ℤ) : ℝ) = μ :=
      ((eq_div_iff hmR).mpr (by rw [mul_comm]; exact hn)).symm
    simpa [q] using hdiv
  exact hμ ⟨q, hq⟩

/-- For `0 < totalDim d` and an irrational scalar `μ`, `μ • tauWeight d` is a good weight. -/
theorem isGoodQuiverWeight_smul_tauWeight_of_irrational {d : I → ℕ} (hd : 0 < totalDim d)
    {μ : ℝ} (hμ : Irrational μ) :
    IsGoodQuiverWeight d (μ • tauWeight d) := by
  have heq : μ • tauWeight d = (μ / (totalDim d : ℝ)) • sigmaWeight d := by
    ext p; simp [tauWeight_apply, div_eq_mul_inv]
  rw [heq]
  exact isGoodQuiverWeight_smul_sigmaWeight_of_irrational d
    (hμ.div_natCast hd.ne')

end WindowWidthsAndGoodWeights

/-! ### `[Nontrivial]` Positive and Negative Witnesses -/

section Witnesses

/-- Symmetric two-vertex quiver with `2` arrows in each direction and `2` loops at each vertex. -/
inductive SymWitnessQuiver : Type
  | zero
  | one
  deriving DecidableEq

instance : Fintype SymWitnessQuiver :=
  ⟨{.zero, .one}, fun x ↦ by cases x <;> simp⟩

instance : _root_.Quiver SymWitnessQuiver where
  Hom _ _ := Fin 2

instance (a b : SymWitnessQuiver) : Fintype (a ⟶ b) :=
  inferInstanceAs (Fintype (Fin 2))

/-- Asymmetric two-vertex quiver with `1` arrow `0 ⟶ 1` and `0` arrows `1 ⟶ 0`. -/
inductive AsymWitnessQuiver : Type
  | zero
  | one
  deriving DecidableEq

instance : Fintype AsymWitnessQuiver :=
  ⟨{.zero, .one}, fun x ↦ by cases x <;> simp⟩

/-- Arrow type for `AsymWitnessQuiver`: one arrow `zero ⟶ one`, empty otherwise. -/
def asymWitnessHom : AsymWitnessQuiver → AsymWitnessQuiver → Type
  | .zero, .one => PUnit
  | _, _ => PEmpty

instance : _root_.Quiver AsymWitnessQuiver where
  Hom a b := asymWitnessHom a b

instance (a b : AsymWitnessQuiver) : Fintype (a ⟶ b) := by
  cases a <;> cases b <;> dsimp [Quiver.Hom, asymWitnessHom] <;> infer_instance

/-- Positive and negative `[Nontrivial]` witnesses for `IsSymmetricQuiver` and
`IsVerySymmetricQuiver`. -/
theorem exists_isSymmetricQuiver_witnesses :
    (∃ (Q : Type) (_ : _root_.Quiver.{0} Q) (_ : ∀ a b : Q, Fintype (a ⟶ b)),
      IsVerySymmetricQuiver Q ∧ IsSymmetricQuiver Q) ∧
    (∃ (Q : Type) (_ : _root_.Quiver.{0} Q) (_ : ∀ a b : Q, Fintype (a ⟶ b)),
      ¬ IsSymmetricQuiver Q ∧ ¬ IsVerySymmetricQuiver Q) := by
  refine ⟨⟨SymWitnessQuiver, inferInstance, inferInstance, ?_, ?_⟩,
    ⟨AsymWitnessQuiver, inferInstance, inferInstance, ?_, ?_⟩⟩
  · exact ⟨2, by omega, fun a b ↦ rfl⟩
  · exact fun a b ↦ rfl
  · intro h
    have hc := h .zero .one
    have h1 : Fintype.card (AsymWitnessQuiver.zero ⟶ AsymWitnessQuiver.one) = 1 := by
      rw [Fintype.card_eq_one_iff]
      exact ⟨PUnit.unit, fun _ ↦ rfl⟩
    have h0 : Fintype.card (AsymWitnessQuiver.one ⟶ AsymWitnessQuiver.zero) = 0 := by
      rw [Fintype.card_eq_zero_iff]
      exact ⟨PEmpty.elim⟩
    omega
  · rintro ⟨A, hA0, hA⟩
    have hc := hA .one .zero
    have h0 : Fintype.card (AsymWitnessQuiver.one ⟶ AsymWitnessQuiver.zero) = 0 := by
      rw [Fintype.card_eq_zero_iff]
      exact ⟨PEmpty.elim⟩
    omega

/-- Positive and negative `[Nontrivial]` witnesses for `IsGoodQuiverWeight` on `Unit → ℕ` with
dimension `2`: `√2 • σ` is good whereas `0` is not good. -/
theorem exists_isGoodQuiverWeight_witnesses :
    let d : Unit → ℕ := fun _ ↦ 2
    IsGoodQuiverWeight d (Real.sqrt 2 • sigmaWeight d) ∧
      ¬ IsGoodQuiverWeight d (0 : WeightCoord d → ℝ) := by
  intro d
  refine ⟨isGoodQuiverWeight_smul_sigmaWeight_of_irrational d irrational_sqrt_two, ?_⟩
  rintro ⟨_, hbad⟩
  let lam : WeightCoord d → ℤ := fun p ↦ if p.2 = 0 then -1 else 0
  have hne : lam ≠ 0 := by
    intro h
    have h0 := congrFun h ⟨(), 0⟩
    simp [lam] at h0
  have hdom : IsDominantCochar d lam := by
    intro _ i j hij
    fin_cases i <;> fin_cases j <;> simp [lam] at hij ⊢
  have h01 : ∀ p : WeightCoord d, lam p = -1 ∨ lam p = 0 := fun p ↦ by
    by_cases hp : p.2 = 0 <;> simp [lam, hp]
  exact hbad lam hne hdom h01 ⟨0, by simp [cocharPairing_apply]⟩

/-- Positive and negative `[Nontrivial]` witnesses for `quiverPolytopeW`: on `SymWitnessQuiver` with
dimension `(1, 1)`, `0 ∈ quiverPolytopeW` whereas `sigmaWeight ≠ 0` (sum `2 ≠ 0`) does not lie in
`quiverPolytopeW`. -/
theorem exists_mem_quiverPolytopeW_witnesses :
    ∃ (Q : Type) (_ : _root_.Quiver.{0} Q) (_ : Fintype Q) (_ : DecidableEq Q)
      (_ : ∀ a b : Q, Fintype (a ⟶ b)) (d : Q → ℕ),
      (0 : WeightCoord d → ℝ) ∈ quiverPolytopeW Q d ∧
        sigmaWeight d ∉ quiverPolytopeW Q d := by
  let d : SymWitnessQuiver → ℕ := fun _ ↦ 1
  refine ⟨SymWitnessQuiver, inferInstance, inferInstance, inferInstance, inferInstance, d,
    zero_mem_quiverPolytopeW SymWitnessQuiver d, fun hmem ↦ ?_⟩
  have h0 := sum_eq_zero_of_mem_quiverPolytopeW SymWitnessQuiver hmem
  have h2 : (∑ p : WeightCoord d, sigmaWeight d p) = 2 := by
    simp [sigmaWeight_apply]
    rfl
  linarith

end Witnesses

end Quiver
