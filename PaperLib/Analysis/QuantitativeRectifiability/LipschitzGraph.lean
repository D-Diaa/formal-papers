module

public import PaperLib.Analysis.QuantitativeRectifiability.AhlforsRegular

/-!
# Rotated Lipschitz Graphs and Iterated Big Pieces

This module develops codimension-one rotated Lipschitz graphs in $\mathbb{R}^{n+1}$, the Big Pieces
of Lipschitz Graphs (`MeasureTheory.HasBPLGWith`, `MeasureTheory.HasBPLG`) and depth-$k$ iterated
Big Pieces (`MeasureTheory.HasIteratedBPLGWith`, `MeasureTheory.HasIteratedBPLG`) hierarchies, and
Big Pieces of Uniformly Rectifiable sets (`MeasureTheory.HasBigPiecesOfURWith`,
`MeasureTheory.HasBigPiecesOfUR`):

1. **Rotated Lipschitz graphs and iterated Big Pieces**:
   `MeasureTheory.IsRotatedLipschitzGraphWith`, `MeasureTheory.IsRotatedLipschitzGraph`,
   `MeasureTheory.HasBPLGWith`, `MeasureTheory.HasBPLG`,
   `MeasureTheory.HasIteratedBPLGWith`, `MeasureTheory.HasIteratedBPLG`,
   `MeasureTheory.HasBigPiecesOfURWith`, and `MeasureTheory.HasBigPiecesOfUR`, with parameter
   monotonicity and linear-isometry invariance.
2. **Ahlfors–David regularity and uniform rectifiability of Lipschitz graphs and BPLG sets**:
   explicit graph regularity constant `MeasureTheory.lipschitzGraphADRConst`, closedness,
   nonemptiness, countable $n$-rectifiability, ADR and BPLG bounds for rotated Lipschitz graphs,
   quantitative upgrade from BPLG to uniform $n$-rectifiability, upward depth monotonicity of
   iterated BPLG for $k \ge 1$, and strict separation via `MeasureTheory.parallelHyperplanePair`.
3. **Zero-dimensional iterated BPLG and Big-Pieces-of-UR witnesses**: unconditional $\mathrm{BPLG}$
   and uniform-parameter $(\mathrm{BP})^k\mathrm{LG}$ ($k \ge 1$) for $0$-ADR subsets of
   $\mathbb{R}^1$, self-witnessing $\mathrm{UR} \implies \mathrm{BP}(\mathrm{UR})$, and positive
   and negative witnesses (`MeasureTheory.parallelHyperplanePair` and
   `MeasureTheory.harmonicPointStack`).

## Main declarations

* `MeasureTheory.IsRotatedLipschitzGraphWith`, `MeasureTheory.IsRotatedLipschitzGraph`,
  `MeasureTheory.isRotatedLipschitzGraphWith_range_snocCoords`,
  `MeasureTheory.isRotatedLipschitzGraphWith_hyperplaneSlice`,
  `MeasureTheory.isRotatedLipschitzGraph_hyperplaneSlice`
* `MeasureTheory.HasBPLGWith`, `MeasureTheory.HasBPLG`
* `MeasureTheory.HasIteratedBPLGWith`, `MeasureTheory.HasIteratedBPLG`,
  `MeasureTheory.hasIteratedBPLGWith_zero_hyperplaneSlice`,
  `MeasureTheory.hasIteratedBPLG_zero_hyperplaneSlice`
* `MeasureTheory.HasBigPiecesOfURWith`, `MeasureTheory.HasBigPiecesOfUR`
* `MeasureTheory.lipschitzGraphADRConst`,
  `MeasureTheory.IsRotatedLipschitzGraphWith.isADRegularSetWith`,
  `MeasureTheory.IsRotatedLipschitzGraphWith.hasBPLGWith`,
  `MeasureTheory.IsRotatedLipschitzGraphWith.countablyRectifiable`
* `MeasureTheory.HasBPLGWith.isUniformlyRectifiableSetWith`,
  `MeasureTheory.HasBPLG.isUniformlyRectifiableSet`
* `MeasureTheory.HasIteratedBPLGWith.succ_of_pos`, `MeasureTheory.HasIteratedBPLG.succ_of_pos`
* `MeasureTheory.hasBPLGWith_parallelHyperplanePair`,
  `MeasureTheory.not_isRotatedLipschitzGraph_parallelHyperplanePair`,
  `MeasureTheory.not_hasBPLG_harmonicPointStack`
* `MeasureTheory.IsADRegularSetWith.hasBPLGWith_zero`,
  `MeasureTheory.exists_hasIteratedBPLGWith_zero`,
  `MeasureTheory.IsUniformlyRectifiableSetWith.hasBigPiecesOfURWith_self`,
  `MeasureTheory.hasBigPiecesOfUR_parallelHyperplanePair`,
  `MeasureTheory.not_hasBigPiecesOfUR_harmonicPointStack`
-/

@[expose] public section

open Set Filter Metric MeasureTheory Measure
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### Rotated Lipschitz graphs, iterated Big Pieces, and Big Pieces of UR -/

section Definitions

/-- A subset $\Gamma \subseteq \mathbb{R}^{n+1}$ is a rotated $M$-Lipschitz graph if it is the
image under a linear isometry $R \in \mathrm{O}(n + 1)$ of the coordinate graph
$\{(u, \varphi(u)) : u \in \mathbb{R}^n\}$ of a globally $M$-Lipschitz function
$\varphi : \mathbb{R}^n \to \mathbb{R}$. -/
def IsRotatedLipschitzGraphWith {n : ℕ} (M : ℝ≥0)
    (Γ : Set (EuclideanSpace ℝ (Fin (n + 1)))) : Prop :=
  ∃ (R : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (φ : EuclideanSpace ℝ (Fin n) → ℝ),
    LipschitzWith M φ ∧
      Γ = R '' (Set.range fun u : EuclideanSpace ℝ (Fin n) ↦ u.snocCoords (φ u))

/-- Definitional characterization of `MeasureTheory.IsRotatedLipschitzGraphWith`. -/
@[simp, grind =] theorem isRotatedLipschitzGraphWith_iff {n : ℕ} {M : ℝ≥0}
    {Γ : Set (EuclideanSpace ℝ (Fin (n + 1)))} :
    IsRotatedLipschitzGraphWith M Γ ↔
      ∃ (R : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
        (φ : EuclideanSpace ℝ (Fin n) → ℝ),
        LipschitzWith M φ ∧
          Γ = R '' (Set.range fun u : EuclideanSpace ℝ (Fin n) ↦ u.snocCoords (φ u)) := Iff.rfl

/-- Monotonicity of `MeasureTheory.IsRotatedLipschitzGraphWith` in the Lipschitz constant
$M_1 \le M_2$. -/
theorem IsRotatedLipschitzGraphWith.mono {n : ℕ} {M₁ M₂ : ℝ≥0}
    {Γ : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (h : IsRotatedLipschitzGraphWith M₁ Γ) (hM : M₁ ≤ M₂) :
    IsRotatedLipschitzGraphWith M₂ Γ := by
  obtain ⟨R, φ, hφ, rfl⟩ := h
  exact ⟨R, φ, hφ.weaken hM, rfl⟩

/-- Linear isometric equivalences of $\mathbb{R}^{n+1}$ preserve rotated $M$-Lipschitz graphs. -/
theorem IsRotatedLipschitzGraphWith.linearIsometryEquiv_image {n : ℕ} {M : ℝ≥0}
    {Γ : Set (EuclideanSpace ℝ (Fin (n + 1)))} (h : IsRotatedLipschitzGraphWith M Γ)
    (S : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) :
    IsRotatedLipschitzGraphWith M (S '' Γ) := by
  obtain ⟨R, φ, hφ, rfl⟩ := h
  refine ⟨R.trans S, φ, hφ, ?_⟩
  rw [← Set.image_comp]; rfl

/-- Every unrotated coordinate graph $\{(u, \varphi(u)) : u \in \mathbb{R}^n\}$ of a globally
$M$-Lipschitz function $\varphi : \mathbb{R}^n \to \mathbb{R}$ is a rotated $M$-Lipschitz graph in
$\mathbb{R}^{n+1}$. -/
theorem isRotatedLipschitzGraphWith_range_snocCoords {n : ℕ} {M : ℝ≥0}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : LipschitzWith M φ) :
    IsRotatedLipschitzGraphWith M
      (Set.range fun u : EuclideanSpace ℝ (Fin n) ↦ u.snocCoords (φ u)) :=
  ⟨LinearIsometryEquiv.refl ℝ _, φ, hφ, by simp⟩

/-- Existential rotated Lipschitz graph predicate in $\mathbb{R}^{n+1}$: $\Gamma$ is a rotated
$M$-Lipschitz graph for some $M \in [0, \infty)$. -/
def IsRotatedLipschitzGraph {n : ℕ} (Γ : Set (EuclideanSpace ℝ (Fin (n + 1)))) : Prop :=
  ∃ M : ℝ≥0, IsRotatedLipschitzGraphWith M Γ

/-- Definitional characterization of `MeasureTheory.IsRotatedLipschitzGraph`. -/
@[simp, grind =] theorem isRotatedLipschitzGraph_iff {n : ℕ}
    {Γ : Set (EuclideanSpace ℝ (Fin (n + 1)))} :
    IsRotatedLipschitzGraph Γ ↔ ∃ M : ℝ≥0, IsRotatedLipschitzGraphWith M Γ := Iff.rfl

/-- Linear isometric equivalences of $\mathbb{R}^{n+1}$ preserve rotated Lipschitz graphs. -/
theorem IsRotatedLipschitzGraph.linearIsometryEquiv_image {n : ℕ}
    {Γ : Set (EuclideanSpace ℝ (Fin (n + 1)))} (h : IsRotatedLipschitzGraph Γ)
    (S : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) :
    IsRotatedLipschitzGraph (S '' Γ) :=
  let ⟨M, hM⟩ := h; ⟨M, hM.linearIsometryEquiv_image S⟩

/-- Quantitative Big Pieces of Lipschitz Graphs (`BPLG(C, ε, M)`): $E \subseteq \mathbb{R}^{n+1}$
is $(n, C)$-ADR, $\varepsilon > 0$, $M > 0$, and every ball $B(x, r)$ centered on $E$ with
$0 < r \le \mathrm{diam}(E)$ meets a rotated $M$-Lipschitz graph $\Gamma$ in
$\mathcal{H}^n$-measure at least $\varepsilon r^n$. -/
def HasBPLGWith (n : ℕ) (C ε : ℝ) (M : ℝ≥0)
    (E : Set (EuclideanSpace ℝ (Fin (n + 1)))) : Prop :=
  IsADRegularSetWith n C E ∧ 0 < ε ∧ 0 < (M : ℝ) ∧
    ∀ ⦃x : EuclideanSpace ℝ (Fin (n + 1))⦄, x ∈ E →
      ∀ ⦃r : ℝ⦄, 0 < r → ENNReal.ofReal r ≤ Metric.ediam E →
        ∃ Γ : Set (EuclideanSpace ℝ (Fin (n + 1))), IsRotatedLipschitzGraphWith M Γ ∧
          ENNReal.ofReal (ε * r ^ n) ≤ μH[n] (E ∩ Metric.ball x r ∩ Γ)

/-- Definitional characterization of `MeasureTheory.HasBPLGWith`. -/
@[simp, grind =] theorem hasBPLGWith_iff {n : ℕ} {C ε : ℝ} {M : ℝ≥0}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} :
    HasBPLGWith n C ε M E ↔
      IsADRegularSetWith n C E ∧ 0 < ε ∧ 0 < (M : ℝ) ∧
        ∀ ⦃x : EuclideanSpace ℝ (Fin (n + 1))⦄, x ∈ E →
          ∀ ⦃r : ℝ⦄, 0 < r → ENNReal.ofReal r ≤ Metric.ediam E →
            ∃ Γ : Set (EuclideanSpace ℝ (Fin (n + 1))), IsRotatedLipschitzGraphWith M Γ ∧
              ENNReal.ofReal (ε * r ^ n) ≤ μH[n] (E ∩ Metric.ball x r ∩ Γ) := Iff.rfl

section BPLGProjections
variable {n : ℕ} {C ε : ℝ} {M : ℝ≥0} {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}

/-- Every set satisfying `MeasureTheory.HasBPLGWith n C ε M` is $(n, C)$-Ahlfors–David regular. -/
theorem HasBPLGWith.isADRegularSetWith (hE : HasBPLGWith n C ε M E) :
    IsADRegularSetWith n C E := hE.1

/-- The measure-fraction parameter $\varepsilon$ in `MeasureTheory.HasBPLGWith` is strictly
positive. -/
theorem HasBPLGWith.eps_pos (hE : HasBPLGWith n C ε M E) : 0 < ε := hE.2.1

/-- The Lipschitz constant parameter $M$ in `MeasureTheory.HasBPLGWith` is strictly positive. -/
theorem HasBPLGWith.lip_pos (hE : HasBPLGWith n C ε M E) : 0 < (M : ℝ) := hE.2.2.1

/-- Extract a rotated $M$-Lipschitz graph covering at least $\varepsilon r^n$ of
$\mathcal{H}^n(E \cap B(x, r))$ at any admissible center and radius. -/
theorem HasBPLGWith.exists_graph (hE : HasBPLGWith n C ε M E)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ E) {r : ℝ} (hr : 0 < r)
    (hr_diam : ENNReal.ofReal r ≤ Metric.ediam E) :
    ∃ Γ : Set (EuclideanSpace ℝ (Fin (n + 1))), IsRotatedLipschitzGraphWith M Γ ∧
      ENNReal.ofReal (ε * r ^ n) ≤ μH[n] (E ∩ Metric.ball x r ∩ Γ) :=
  hE.2.2.2 hx hr hr_diam

end BPLGProjections

/-- Parameter monotonicity for `MeasureTheory.HasBPLGWith`: enlarging $C$ and $M$ and shrinking
$\varepsilon > 0$ preserves quantitative BPLG. -/
theorem HasBPLGWith.mono {n : ℕ} {C₁ C₂ ε₁ ε₂ : ℝ} {M₁ M₂ : ℝ≥0}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : HasBPLGWith n C₁ ε₁ M₁ E)
    (hC : C₁ ≤ C₂) (hε_pos : 0 < ε₂) (hε : ε₂ ≤ ε₁) (hM : M₁ ≤ M₂) :
    HasBPLGWith n C₂ ε₂ M₂ E := by
  refine ⟨hE.isADRegularSetWith.mono hC, hε_pos,
    hE.lip_pos.trans_le (NNReal.coe_le_coe.mpr hM), fun x hx r hr hr_diam ↦ ?_⟩
  obtain ⟨Γ, hΓ, hmeas⟩ := hE.exists_graph hx hr hr_diam
  exact ⟨Γ, hΓ.mono hM, (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right hε (pow_nonneg hr.le n))).trans hmeas⟩

/-- Existential Big Pieces of Lipschitz Graphs (`BPLG`): $E \subseteq \mathbb{R}^{n+1}$ satisfies
`MeasureTheory.HasBPLGWith n C ε M E` for some $(C, \varepsilon, M)$. -/
def HasBPLG (n : ℕ) (E : Set (EuclideanSpace ℝ (Fin (n + 1)))) : Prop :=
  ∃ (C ε : ℝ) (M : ℝ≥0), HasBPLGWith n C ε M E

/-- Definitional characterization of `MeasureTheory.HasBPLG`. -/
@[simp, grind =] theorem hasBPLG_iff {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} :
    HasBPLG n E ↔ ∃ (C ε : ℝ) (M : ℝ≥0), HasBPLGWith n C ε M E := Iff.rfl

/-- Every set satisfying `MeasureTheory.HasBPLG` is $n$-dimensional Ahlfors–David regular. -/
theorem HasBPLG.isADRegularSet {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hE : HasBPLG n E) : IsADRegularSet n E :=
  let ⟨C, _, _, h⟩ := hE; ⟨C, h.isADRegularSetWith⟩

/-- Quantitative iterated Big Pieces of Lipschitz Graphs of depth $k \in \mathbb{N}$
(`(BP)^k LG(C, ε, M)`):
* at $k = 0$, $E$ is $(n, C)$-ADR, $\varepsilon > 0$, $M > 0$, and $E$ is a rotated $M$-Lipschitz
  graph;
* at $k = 1$, $E$ satisfies `MeasureTheory.HasBPLGWith n C ε M E`;
* at $k + 2$, $E$ is $(n, C)$-ADR, $\varepsilon > 0$, $M > 0$, and every ball centered on $E$ up to
  $\mathrm{diam}(E)$ meets a piece $\Omega$ satisfying $(\mathrm{BP})^{k+1}\mathrm{LG}(M,
  \varepsilon, M)$ in $\mathcal{H}^n$-measure at least $\varepsilon r^n$. -/
def HasIteratedBPLGWith (n : ℕ) :
    ℕ → ℝ → ℝ → ℝ≥0 → Set (EuclideanSpace ℝ (Fin (n + 1))) → Prop
  | 0, C, ε, M, E => IsADRegularSetWith n C E ∧ 0 < ε ∧ 0 < (M : ℝ) ∧
      IsRotatedLipschitzGraphWith M E
  | 1, C, ε, M, E => HasBPLGWith n C ε M E
  | k + 2, C, ε, M, E => IsADRegularSetWith n C E ∧ 0 < ε ∧ 0 < (M : ℝ) ∧
      ∀ ⦃x : EuclideanSpace ℝ (Fin (n + 1))⦄, x ∈ E →
        ∀ ⦃r : ℝ⦄, 0 < r → ENNReal.ofReal r ≤ Metric.ediam E →
          ∃ Ω : Set (EuclideanSpace ℝ (Fin (n + 1))),
            HasIteratedBPLGWith n (k + 1) (M : ℝ) ε M Ω ∧
              ENNReal.ofReal (ε * r ^ n) ≤ μH[n] (E ∩ Metric.ball x r ∩ Ω)

/-- Definitional characterization of `MeasureTheory.HasIteratedBPLGWith` at depth $0$. -/
@[simp, grind =] theorem hasIteratedBPLGWith_zero_iff {n : ℕ} {C ε : ℝ} {M : ℝ≥0}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} :
    HasIteratedBPLGWith n 0 C ε M E ↔
      IsADRegularSetWith n C E ∧ 0 < ε ∧ 0 < (M : ℝ) ∧ IsRotatedLipschitzGraphWith M E := Iff.rfl

/-- Definitional characterization of `MeasureTheory.HasIteratedBPLGWith` at depth $1$. -/
@[simp, grind =] theorem hasIteratedBPLGWith_one_iff {n : ℕ} {C ε : ℝ} {M : ℝ≥0}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} :
    HasIteratedBPLGWith n 1 C ε M E ↔ HasBPLGWith n C ε M E := Iff.rfl

/-- Definitional characterization of `MeasureTheory.HasIteratedBPLGWith` at depth $k + 2$. -/
@[simp, grind =] theorem hasIteratedBPLGWith_add_two_iff {n k : ℕ} {C ε : ℝ} {M : ℝ≥0}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} :
    HasIteratedBPLGWith n (k + 2) C ε M E ↔
      IsADRegularSetWith n C E ∧ 0 < ε ∧ 0 < (M : ℝ) ∧
        ∀ ⦃x : EuclideanSpace ℝ (Fin (n + 1))⦄, x ∈ E →
          ∀ ⦃r : ℝ⦄, 0 < r → ENNReal.ofReal r ≤ Metric.ediam E →
            ∃ Ω : Set (EuclideanSpace ℝ (Fin (n + 1))),
              HasIteratedBPLGWith n (k + 1) (M : ℝ) ε M Ω ∧
                ENNReal.ofReal (ε * r ^ n) ≤ μH[n] (E ∩ Metric.ball x r ∩ Ω) := Iff.rfl

section IteratedProjections
variable {n k : ℕ} {C ε : ℝ} {M : ℝ≥0} {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}

/-- Every set satisfying `MeasureTheory.HasIteratedBPLGWith n k C ε M` is
$(n, C)$-Ahlfors–David regular. -/
theorem HasIteratedBPLGWith.isADRegularSetWith (hE : HasIteratedBPLGWith n k C ε M E) :
    IsADRegularSetWith n C E := by
  rcases k with _ | _ | _
  · exact hE.1
  · exact HasBPLGWith.isADRegularSetWith hE
  · exact hE.1

/-- The measure-fraction parameter $\varepsilon$ in `MeasureTheory.HasIteratedBPLGWith` is
strictly positive. -/
theorem HasIteratedBPLGWith.eps_pos (hE : HasIteratedBPLGWith n k C ε M E) : 0 < ε := by
  rcases k with _ | _ | _
  · exact hE.2.1
  · exact HasBPLGWith.eps_pos hE
  · exact hE.2.1

/-- The Lipschitz/regularity parameter $M$ in `MeasureTheory.HasIteratedBPLGWith` is strictly
positive. -/
theorem HasIteratedBPLGWith.lip_pos (hE : HasIteratedBPLGWith n k C ε M E) : 0 < (M : ℝ) := by
  rcases k with _ | _ | _
  · exact hE.2.2.1
  · exact HasBPLGWith.lip_pos hE
  · exact hE.2.2.1

end IteratedProjections

/-- Parameter monotonicity for `MeasureTheory.HasIteratedBPLGWith`: enlarging $C$ and $M$ and
shrinking $\varepsilon > 0$ preserves depth-$k$ iterated BPLG across every depth $k \in
\mathbb{N}$. -/
theorem HasIteratedBPLGWith.mono {n : ℕ} :
    ∀ {k : ℕ} {C₁ C₂ ε₁ ε₂ : ℝ} {M₁ M₂ : ℝ≥0} {E : Set (EuclideanSpace ℝ (Fin (n + 1)))},
      HasIteratedBPLGWith n k C₁ ε₁ M₁ E →
      C₁ ≤ C₂ → 0 < ε₂ → ε₂ ≤ ε₁ → M₁ ≤ M₂ →
      HasIteratedBPLGWith n k C₂ ε₂ M₂ E
  | 0, _, _, _, _, _, _, _, hE, hC, hε_pos, _, hM =>
      ⟨hE.1.mono hC, hε_pos, hE.2.2.1.trans_le (NNReal.coe_le_coe.mpr hM), hE.2.2.2.mono hM⟩
  | 1, _, _, _, _, _, _, _, hE, hC, hε_pos, hε, hM =>
      HasBPLGWith.mono hE hC hε_pos hε hM
  | _ + 2, _, _, _, _, _, _, _, hE, hC, hε_pos, hε, hM => by
      refine ⟨hE.1.mono hC, hε_pos, hE.2.2.1.trans_le (NNReal.coe_le_coe.mpr hM),
        fun x hx r hr hr_diam ↦ ?_⟩
      obtain ⟨Ω, hΩ, hmeas⟩ := hE.2.2.2 hx hr hr_diam
      exact ⟨Ω, hΩ.mono (NNReal.coe_le_coe.mpr hM) hε_pos hε hM,
        (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right hε (pow_nonneg hr.le n))).trans hmeas⟩

/-- Existential iterated Big Pieces of Lipschitz Graphs (`(BP)^k LG`) at depth $k \in
\mathbb{N}$. -/
def HasIteratedBPLG (n k : ℕ) (E : Set (EuclideanSpace ℝ (Fin (n + 1)))) : Prop :=
  ∃ (C ε : ℝ) (M : ℝ≥0), HasIteratedBPLGWith n k C ε M E

/-- Definitional characterization of `MeasureTheory.HasIteratedBPLG`. -/
@[simp, grind =] theorem hasIteratedBPLG_iff {n k : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} :
    HasIteratedBPLG n k E ↔ ∃ (C ε : ℝ) (M : ℝ≥0), HasIteratedBPLGWith n k C ε M E := Iff.rfl

/-- At depth $1$, `MeasureTheory.HasIteratedBPLG` coincides with `MeasureTheory.HasBPLG`. -/
@[simp high] theorem hasIteratedBPLG_one_iff {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} :
    HasIteratedBPLG n 1 E ↔ HasBPLG n E := Iff.rfl

/-- Every set satisfying `MeasureTheory.HasIteratedBPLG` at depth $k$ is $n$-dimensional
Ahlfors–David regular. -/
theorem HasIteratedBPLG.isADRegularSet {n k : ℕ} {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hE : HasIteratedBPLG n k E) : IsADRegularSet n E :=
  let ⟨C, _, _, h⟩ := hE; ⟨C, h.isADRegularSetWith⟩

/-- Quantitative $\delta$-Big Pieces of $(n, C_\Omega, \theta_\Omega, M_\Omega)$-uniformly
rectifiable sets with ADR constant $C$ on $E \subseteq \mathbb{R}^{n+1}$. -/
def HasBigPiecesOfURWith (n : ℕ) (C δ C_Ω θ_Ω : ℝ) (M_Ω : ℝ≥0)
    (E : Set (EuclideanSpace ℝ (Fin (n + 1)))) : Prop :=
  IsADRegularSetWith n C E ∧ 0 < δ ∧ 0 < C_Ω ∧ 0 < θ_Ω ∧ 0 < (M_Ω : ℝ) ∧
    ∀ ⦃x : EuclideanSpace ℝ (Fin (n + 1))⦄, x ∈ E →
      ∀ ⦃r : ℝ⦄, 0 < r → ENNReal.ofReal r ≤ Metric.ediam E →
        ∃ Ω : Set (EuclideanSpace ℝ (Fin (n + 1))),
          IsUniformlyRectifiableSetWith n C_Ω θ_Ω M_Ω Ω ∧
            ENNReal.ofReal (δ * r ^ n) ≤ μH[n] (E ∩ Metric.ball x r ∩ Ω)

/-- Definitional characterization of `MeasureTheory.HasBigPiecesOfURWith`. -/
@[simp, grind =] theorem hasBigPiecesOfURWith_iff {n : ℕ} {C δ C_Ω θ_Ω : ℝ} {M_Ω : ℝ≥0}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} :
    HasBigPiecesOfURWith n C δ C_Ω θ_Ω M_Ω E ↔
      IsADRegularSetWith n C E ∧ 0 < δ ∧ 0 < C_Ω ∧ 0 < θ_Ω ∧ 0 < (M_Ω : ℝ) ∧
        ∀ ⦃x : EuclideanSpace ℝ (Fin (n + 1))⦄, x ∈ E →
          ∀ ⦃r : ℝ⦄, 0 < r → ENNReal.ofReal r ≤ Metric.ediam E →
            ∃ Ω : Set (EuclideanSpace ℝ (Fin (n + 1))),
              IsUniformlyRectifiableSetWith n C_Ω θ_Ω M_Ω Ω ∧
                ENNReal.ofReal (δ * r ^ n) ≤ μH[n] (E ∩ Metric.ball x r ∩ Ω) := Iff.rfl

section BPURProjections
variable {n : ℕ} {C δ C_Ω θ_Ω : ℝ} {M_Ω : ℝ≥0} {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}

/-- Every set satisfying `MeasureTheory.HasBigPiecesOfURWith n C δ C_Ω θ_Ω M_Ω` is
$(n, C)$-Ahlfors–David regular. -/
theorem HasBigPiecesOfURWith.isADRegularSetWith
    (hE : HasBigPiecesOfURWith n C δ C_Ω θ_Ω M_Ω E) : IsADRegularSetWith n C E := hE.1

/-- The measure-fraction parameter $\delta$ in `MeasureTheory.HasBigPiecesOfURWith` is strictly
positive. -/
theorem HasBigPiecesOfURWith.delta_pos
    (hE : HasBigPiecesOfURWith n C δ C_Ω θ_Ω M_Ω E) : 0 < δ := hE.2.1

/-- The piece ADR constant $C_\Omega$ in `MeasureTheory.HasBigPiecesOfURWith` is strictly
positive. -/
theorem HasBigPiecesOfURWith.piece_adr_pos
    (hE : HasBigPiecesOfURWith n C δ C_Ω θ_Ω M_Ω E) : 0 < C_Ω := hE.2.2.1

/-- The piece UR measure parameter $\theta_\Omega$ in `MeasureTheory.HasBigPiecesOfURWith` is
strictly positive. -/
theorem HasBigPiecesOfURWith.piece_theta_pos
    (hE : HasBigPiecesOfURWith n C δ C_Ω θ_Ω M_Ω E) : 0 < θ_Ω := hE.2.2.2.1

/-- The piece UR Lipschitz parameter $M_\Omega$ in `MeasureTheory.HasBigPiecesOfURWith` is
strictly positive. -/
theorem HasBigPiecesOfURWith.piece_lip_pos
    (hE : HasBigPiecesOfURWith n C δ C_Ω θ_Ω M_Ω E) : 0 < (M_Ω : ℝ) := hE.2.2.2.2.1

/-- Extract a uniformly $n$-rectifiable piece $\Omega$ covering at least $\delta r^n$ of
$\mathcal{H}^n(E \cap B(x, r))$ at any admissible center and radius. -/
theorem HasBigPiecesOfURWith.exists_ur_piece
    (hE : HasBigPiecesOfURWith n C δ C_Ω θ_Ω M_Ω E)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ E) {r : ℝ} (hr : 0 < r)
    (hr_diam : ENNReal.ofReal r ≤ Metric.ediam E) :
    ∃ Ω : Set (EuclideanSpace ℝ (Fin (n + 1))),
      IsUniformlyRectifiableSetWith n C_Ω θ_Ω M_Ω Ω ∧
        ENNReal.ofReal (δ * r ^ n) ≤ μH[n] (E ∩ Metric.ball x r ∩ Ω) :=
  hE.2.2.2.2.2 hx hr hr_diam

end BPURProjections

/-- Parameter monotonicity for `MeasureTheory.HasBigPiecesOfURWith`: enlarging $C$, $C_\Omega$,
and $M_\Omega$ and shrinking $\delta > 0$ and $\theta_\Omega > 0$ preserves quantitative Big Pieces
of UR sets. -/
theorem HasBigPiecesOfURWith.mono {n : ℕ} {C₁ C₂ δ₁ δ₂ C_Ω₁ C_Ω₂ θ_Ω₁ θ_Ω₂ : ℝ}
    {M_Ω₁ M_Ω₂ : ℝ≥0} {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hE : HasBigPiecesOfURWith n C₁ δ₁ C_Ω₁ θ_Ω₁ M_Ω₁ E)
    (hC : C₁ ≤ C₂) (hδ_pos : 0 < δ₂) (hδ : δ₂ ≤ δ₁)
    (hCΩ : C_Ω₁ ≤ C_Ω₂) (hθΩ_pos : 0 < θ_Ω₂) (hθΩ : θ_Ω₂ ≤ θ_Ω₁) (hMΩ : M_Ω₁ ≤ M_Ω₂) :
    HasBigPiecesOfURWith n C₂ δ₂ C_Ω₂ θ_Ω₂ M_Ω₂ E := by
  refine ⟨hE.isADRegularSetWith.mono hC, hδ_pos, hE.piece_adr_pos.trans_le hCΩ, hθΩ_pos,
    hE.piece_lip_pos.trans_le (NNReal.coe_le_coe.mpr hMΩ), fun x hx r hr hr_diam ↦ ?_⟩
  obtain ⟨Ω, hΩ, hmeas⟩ := hE.exists_ur_piece hx hr hr_diam
  exact ⟨Ω, hΩ.mono hCΩ hθΩ_pos hθΩ hMΩ,
    (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hδ (pow_nonneg hr.le n))).trans hmeas⟩

/-- Existential Big Pieces of Uniformly Rectifiable sets (`BP(UR)`) in $\mathbb{R}^{n+1}$. -/
def HasBigPiecesOfUR (n : ℕ) (E : Set (EuclideanSpace ℝ (Fin (n + 1)))) : Prop :=
  ∃ (C δ C_Ω θ_Ω : ℝ) (M_Ω : ℝ≥0), HasBigPiecesOfURWith n C δ C_Ω θ_Ω M_Ω E

/-- Definitional characterization of `MeasureTheory.HasBigPiecesOfUR`. -/
@[simp, grind =] theorem hasBigPiecesOfUR_iff {n : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} :
    HasBigPiecesOfUR n E ↔
      ∃ (C δ C_Ω θ_Ω : ℝ) (M_Ω : ℝ≥0), HasBigPiecesOfURWith n C δ C_Ω θ_Ω M_Ω E := Iff.rfl

/-- Every set satisfying `MeasureTheory.HasBigPiecesOfUR` is $n$-dimensional Ahlfors–David
regular. -/
theorem HasBigPiecesOfUR.isADRegularSet {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hE : HasBigPiecesOfUR n E) : IsADRegularSet n E :=
  let ⟨C, _, _, _, _, h⟩ := hE; ⟨C, h.isADRegularSetWith⟩

end Definitions

/-! ### Ahlfors–David regularity and uniform rectifiability of Lipschitz graphs and BPLG sets -/

section GraphADRAndUR

/-- Explicit Ahlfors–David regularity constant
$C_{\mathrm{LG}}(n, M) := \max\bigl(1, \mu_{\mathrm{H}}^n(B_1(0)) (\sqrt{1 + M^2})^n,
\mu_{\mathrm{H}}^n(B_1(0))^{-1} (\sqrt{1 + M^2})^n\bigr)$ for rotated $M$-Lipschitz graphs in
$\mathbb{R}^{n+1}$. -/
noncomputable def lipschitzGraphADRConst (n : ℕ) (M : ℝ≥0) : ℝ :=
  max 1 (max ((μH[n] (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal *
      (Real.sqrt (1 + (M : ℝ) ^ 2)) ^ n)
    (((μH[n] (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal)⁻¹ *
      (Real.sqrt (1 + (M : ℝ) ^ 2)) ^ n))

/-- Definitional expansion of `MeasureTheory.lipschitzGraphADRConst`. -/
theorem lipschitzGraphADRConst_def (n : ℕ) (M : ℝ≥0) :
    lipschitzGraphADRConst n M =
      max 1 (max ((μH[n] (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal *
          (Real.sqrt (1 + (M : ℝ) ^ 2)) ^ n)
        (((μH[n] (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal)⁻¹ *
          (Real.sqrt (1 + (M : ℝ) ^ 2)) ^ n)) := rfl

/-- The explicit Lipschitz graph regularity constant `MeasureTheory.lipschitzGraphADRConst` is at
least $1$. -/
theorem one_le_lipschitzGraphADRConst (n : ℕ) (M : ℝ≥0) :
    1 ≤ lipschitzGraphADRConst n M := le_max_left _ _

/-- The explicit Lipschitz graph regularity constant `MeasureTheory.lipschitzGraphADRConst` is
strictly positive. -/
theorem lipschitzGraphADRConst_pos (n : ℕ) (M : ℝ≥0) :
    0 < lipschitzGraphADRConst n M :=
  zero_lt_one.trans_le (one_le_lipschitzGraphADRConst n M)

private lemma isADRegularSetWith_unrotated_graph {n : ℕ} {M : ℝ≥0}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : LipschitzWith M φ) :
    IsADRegularSetWith n (lipschitzGraphADRConst n M)
      (Set.range fun u : EuclideanSpace ℝ (Fin n) ↦ u.snocCoords (φ u)) := by
  let Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)) := fun u ↦ u.snocCoords (φ u)
  let L : ℝ := Real.sqrt (1 + (M : ℝ) ^ 2)
  have hL_pos : 0 < L := Real.sqrt_pos.mpr (by positivity)
  have hΦ_lip : LipschitzWith (Real.toNNReal L) Φ := EuclideanSpace.lipschitzWith_snocCoords hφ
  have hΦ_anti : AntilipschitzWith 1 Φ := EuclideanSpace.antilipschitzWith_snocCoords φ
  have hΓ_closed : IsClosed (Set.range Φ) :=
    (hΦ_anti.isClosedEmbedding hΦ_lip.uniformContinuous).isClosed_range
  set ω : ℝ := (μH[n] (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal
  have hω_pos : 0 < ω := ENNReal.toReal_pos (hausdorffMeasure_unitBall_pos n).ne'
    (hausdorffMeasure_unitBall_lt_top n).ne
  have hunit : μH[n] (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) = ENNReal.ofReal ω :=
    (ENNReal.ofReal_toReal (hausdorffMeasure_unitBall_lt_top n).ne).symm
  have hC_pos : 0 < lipschitzGraphADRConst n M := lipschitzGraphADRConst_pos n M
  have hball_low (u₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
      ENNReal.ofReal ((lipschitzGraphADRConst n M)⁻¹ * r ^ n) ≤
        μH[n] (Set.range Φ ∩ Metric.ball (Φ u₀) r) := by
    have hsub_ball : Metric.ball u₀ (r / L) ⊆
        EuclideanSpace.initCoords '' (Set.range Φ ∩ Metric.ball (Φ u₀) r) := by
      intro u hu
      refine ⟨Φ u, ⟨mem_range_self u, mem_ball.mpr ?_⟩,
        EuclideanSpace.initCoords_snocCoords u (φ u)⟩
      have hd := hΦ_lip.dist_le_mul u u₀
      rw [Real.coe_toNNReal L hL_pos.le] at hd
      exact hd.trans_lt ((lt_div_iff₀' hL_pos).mp (mem_ball.mp hu))
    have hproj_le : μH[n] (EuclideanSpace.initCoords '' (Set.range Φ ∩ Metric.ball (Φ u₀) r)) ≤
        μH[n] (Set.range Φ ∩ Metric.ball (Φ u₀) r) := by
      simpa using EuclideanSpace.lipschitzWith_initCoords.hausdorffMeasure_image_le
        (Nat.cast_nonneg n) (Set.range Φ ∩ Metric.ball (Φ u₀) r)
    have hmeas_div : μH[n] (Metric.ball u₀ (r / L)) =
        ENNReal.ofReal (ω * (L ^ n)⁻¹ * r ^ n) := by
      rw [hausdorffMeasure_ball_euclidean n u₀ (div_pos hr hL_pos), hunit,
        ← ENNReal.ofReal_mul (pow_nonneg (div_nonneg hr.le hL_pos.le) n), div_pow]
      congr 1; ring
    have hC_ge_inv : ω⁻¹ * L ^ n ≤ lipschitzGraphADRConst n M :=
      (le_max_right _ _).trans (le_max_right _ _)
    have hinv_le : (lipschitzGraphADRConst n M)⁻¹ ≤ ω * (L ^ n)⁻¹ := by
      have hpos : 0 < ω⁻¹ * L ^ n := by positivity
      have h := inv_anti₀ hpos hC_ge_inv
      rwa [mul_inv, inv_inv] at h
    exact (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hinv_le (pow_nonneg hr.le n))).trans
      (hmeas_div.symm.trans_le ((measure_mono hsub_ball).trans hproj_le))
  have hball_up (u₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
      μH[n] (Set.range Φ ∩ Metric.ball (Φ u₀) r) ≤
        ENNReal.ofReal (lipschitzGraphADRConst n M * r ^ n) := by
    have hsub_img : Set.range Φ ∩ Metric.ball (Φ u₀) r ⊆ Φ '' Metric.ball u₀ r := by
      rintro _ ⟨⟨u, rfl⟩, hu_ball⟩
      refine ⟨u, mem_ball.mpr ?_, rfl⟩
      have hd : dist u u₀ ≤ dist (Φ u) (Φ u₀) := by
        simpa [Φ] using hΦ_anti.le_mul_dist u u₀
      exact hd.trans_lt (mem_ball.mp hu_ball)
    have himg_le : μH[n] (Φ '' Metric.ball u₀ r) ≤
        ENNReal.ofReal (ω * L ^ n * r ^ n) := by
      refine (hΦ_lip.hausdorffMeasure_image_le (Nat.cast_nonneg n) (Metric.ball u₀ r)).trans_eq ?_
      have hcoe : (L.toNNReal : ℝ≥0∞) = ENNReal.ofReal L := rfl
      rw [hausdorffMeasure_ball_euclidean n u₀ hr, hunit, ENNReal.rpow_natCast, hcoe,
        ← ENNReal.ofReal_pow hL_pos.le, ← ENNReal.ofReal_mul (pow_nonneg hr.le n),
        ← ENNReal.ofReal_mul (pow_nonneg hL_pos.le n)]
      congr 1; ring
    have hC_ge_up : ω * L ^ n ≤ lipschitzGraphADRConst n M :=
      (le_max_left _ _).trans (le_max_right _ _)
    exact ((measure_mono hsub_img).trans himg_le).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hC_ge_up (pow_nonneg hr.le n)))
  rw [isADRegularSetWith_iff]
  refine ⟨hΓ_closed, ?_, hC_pos, ?_, ?_⟩
  · intro hzero
    have hle0 : μH[n] (Set.range Φ ∩ Metric.ball (Φ 0) 1) = 0 :=
      measure_mono_null inter_subset_left hzero
    have hpos0 : 0 < ENNReal.ofReal ((lipschitzGraphADRConst n M)⁻¹ * (1 : ℝ) ^ n) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    exact (hpos0.trans_le (hball_low 0 zero_lt_one)).ne' hle0
  · rintro _ ⟨u₀, rfl⟩ r hr _
    exact hball_low u₀ hr
  · rintro _ ⟨u₀, rfl⟩ r hr _
    exact hball_up u₀ hr

/-- Every rotated $M$-Lipschitz graph $\Gamma \subseteq \mathbb{R}^{n+1}$ is $(n,
C_{\mathrm{LG}}(n, M))$-Ahlfors–David regular. -/
theorem IsRotatedLipschitzGraphWith.isADRegularSetWith {n : ℕ} {M : ℝ≥0}
    {Γ : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hΓ : IsRotatedLipschitzGraphWith M Γ) :
    IsADRegularSetWith n (lipschitzGraphADRConst n M) Γ := by
  obtain ⟨R, φ, hφ, rfl⟩ := hΓ
  simpa using (isADRegularSetWith_unrotated_graph hφ).isometryEquiv_image R.toIsometryEquiv

/-- Every rotated $M$-Lipschitz graph $\Gamma \subseteq \mathbb{R}^{n+1}$ is closed. -/
theorem IsRotatedLipschitzGraphWith.isClosed {n : ℕ} {M : ℝ≥0}
    {Γ : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hΓ : IsRotatedLipschitzGraphWith M Γ) :
    IsClosed Γ :=
  hΓ.isADRegularSetWith.isClosed

/-- Every rotated $M$-Lipschitz graph $\Gamma \subseteq \mathbb{R}^{n+1}$ is nonempty. -/
theorem IsRotatedLipschitzGraphWith.nonempty {n : ℕ} {M : ℝ≥0}
    {Γ : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hΓ : IsRotatedLipschitzGraphWith M Γ) :
    Γ.Nonempty :=
  hΓ.isADRegularSetWith.nonempty

/-- Every rotated $M$-Lipschitz graph $\Gamma \subseteq \mathbb{R}^{n+1}$ is countably
$n$-rectifiable (`TauCeti.CountablyRectifiable n Γ`). -/
theorem IsRotatedLipschitzGraphWith.countablyRectifiable {n : ℕ} {M : ℝ≥0}
    {Γ : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hΓ : IsRotatedLipschitzGraphWith M Γ) :
    TauCeti.CountablyRectifiable n Γ := by
  obtain ⟨R, φ, hφ, rfl⟩ := hΓ
  have hlip : LipschitzWith (1 * Real.toNNReal (Real.sqrt (1 + (M : ℝ) ^ 2)))
      (fun u : EuclideanSpace ℝ (Fin n) ↦ R (u.snocCoords (φ u))) :=
    R.lipschitzWith.comp (EuclideanSpace.lipschitzWith_snocCoords hφ)
  have himg : R '' (Set.range fun u : EuclideanSpace ℝ (Fin n) ↦ u.snocCoords (φ u)) =
      (fun u : EuclideanSpace ℝ (Fin n) ↦ R (u.snocCoords (φ u))) '' Set.univ := by
    rw [Set.image_univ, ← Set.range_comp]; rfl
  rw [himg]
  exact TauCeti.CountablyRectifiable.of_lipschitzOnWith hlip.lipschitzOnWith

/-- Every rotated $M$-Lipschitz graph $\Gamma \subseteq \mathbb{R}^{n+1}$ satisfies
`MeasureTheory.HasBPLGWith` with constants $(C_{\mathrm{LG}}(n, M), C_{\mathrm{LG}}(n, M)^{-1},
\max(M, 1))$. -/
theorem IsRotatedLipschitzGraphWith.hasBPLGWith {n : ℕ} {M : ℝ≥0}
    {Γ : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hΓ : IsRotatedLipschitzGraphWith M Γ) :
    HasBPLGWith n (lipschitzGraphADRConst n M) (lipschitzGraphADRConst n M)⁻¹ (max M 1) Γ := by
  have hADR := hΓ.isADRegularSetWith
  refine ⟨hADR, inv_pos.mpr (lipschitzGraphADRConst_pos n M), ?_, fun x hx r hr hr_diam ↦ ?_⟩
  · exact zero_lt_one.trans_le (NNReal.coe_le_coe.mpr (le_max_right M 1))
  · refine ⟨Γ, hΓ.mono (le_max_left M 1), ?_⟩
    rw [inter_assoc, inter_comm (Metric.ball x r) Γ, ← inter_assoc, inter_self]
    exact hADR.lower_bound hx hr hr_diam

/-- Every set satisfying depth-$0$ iterated BPLG (`(BP)^0 LG(C, ε, M)`) also satisfies
`BPLG(C, C⁻¹, max M 1)`. -/
theorem HasIteratedBPLGWith.hasBPLGWith_of_zero {n : ℕ} {C ε : ℝ} {M : ℝ≥0}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (h : HasIteratedBPLGWith n 0 C ε M E) :
    HasBPLGWith n C C⁻¹ (max M 1) E := by
  obtain ⟨hADR, -, -, hΓ⟩ := h
  refine ⟨hADR, inv_pos.mpr hADR.pos_constant,
    zero_lt_one.trans_le (NNReal.coe_le_coe.mpr (le_max_right M 1)), fun x hx r hr hr_diam ↦ ?_⟩
  refine ⟨E, hΓ.mono (le_max_left M 1), ?_⟩
  rw [inter_assoc, inter_comm (Metric.ball x r) E, ← inter_assoc, inter_self]
  exact hADR.lower_bound hx hr hr_diam

/-- Quantitative upgrade from `MeasureTheory.HasBPLGWith` to uniform $n$-rectifiability: every
set $E \subseteq \mathbb{R}^{n+1}$ satisfying `BPLG(C, ε, M)` is
$(n, C, \varepsilon, 2\sqrt{1 + M^2})$-uniformly rectifiable. -/
theorem HasBPLGWith.isUniformlyRectifiableSetWith {n : ℕ} {C ε : ℝ} {M : ℝ≥0}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : HasBPLGWith n C ε M E) :
    IsUniformlyRectifiableSetWith n C ε (2 * Real.toNNReal (Real.sqrt (1 + (M : ℝ) ^ 2))) E := by
  let L : ℝ≥0 := Real.toNNReal (Real.sqrt (1 + (M : ℝ) ^ 2))
  have hL_pos : 0 < (L : ℝ) := by
    rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
    exact Real.sqrt_pos.mpr (by positivity)
  rw [isUniformlyRectifiableSetWith_iff]
  refine ⟨hE.isADRegularSetWith, hE.eps_pos, by push_cast; positivity, fun x hx r hr hr_diam ↦ ?_⟩
  obtain ⟨Γ, ⟨R, φ, hφ, rfl⟩, hmeas⟩ := hE.exists_graph hx hr hr_diam
  let Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)) := fun u ↦ u.snocCoords (φ u)
  have hΦ_lip : LipschitzWith L Φ := EuclideanSpace.lipschitzWith_snocCoords hφ
  have hΦ_anti : AntilipschitzWith 1 Φ := EuclideanSpace.antilipschitzWith_snocCoords φ
  have hpos_meas : 0 < μH[n] (E ∩ Metric.ball x r ∩ R '' Set.range Φ) :=
    (ENNReal.ofReal_pos.mpr (mul_pos hE.eps_pos (pow_pos hr n))).trans_le hmeas
  obtain ⟨_, ⟨⟨_, hx_star_ball⟩, ⟨_, ⟨u_star, rfl⟩, rfl⟩⟩⟩ :=
    nonempty_of_measure_ne_zero hpos_meas.ne'
  let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun v ↦ R (Φ (u_star + (2 : ℝ) • v))
  have hg_lip : LipschitzWith (2 * L) g := by
    have h1 : LipschitzWith 2 (fun v : EuclideanSpace ℝ (Fin n) ↦ u_star + (2 : ℝ) • v) := by
      refine LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ ?_
      rw [dist_add_left, dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_ofNat,
        NNReal.coe_ofNat]
    have h2 : LipschitzWith (L * 2) (Φ ∘ fun v ↦ u_star + (2 : ℝ) • v) := hΦ_lip.comp h1
    have h3 : LipschitzWith (1 * (L * 2)) g := R.lipschitzWith.comp h2
    simpa [mul_comm] using h3
  refine ⟨g, hg_lip.lipschitzOnWith, hmeas.trans (measure_mono ?_)⟩
  rintro y ⟨⟨hyE, hy_ball⟩, ⟨_, ⟨u, rfl⟩, rfl⟩⟩
  change R (Φ u) ∈ E at hyE
  change R (Φ u) ∈ Metric.ball x r at hy_ball
  refine ⟨⟨hyE, hy_ball⟩, ((2 : ℝ)⁻¹ • (u - u_star)), mem_ball.mpr ?_, ?_⟩
  · have hu_dist : dist u u_star ≤ dist (Φ u) (Φ u_star) := by
      simpa [Φ] using hΦ_anti.le_mul_dist u u_star
    have hR_dist : dist (Φ u) (Φ u_star) = dist (R (Φ u)) (R (Φ u_star)) :=
      (R.isometry.dist_eq _ _).symm
    have htri : dist (R (Φ u)) (R (Φ u_star)) < 2 * r := by
      linarith [dist_triangle_right (R (Φ u)) (R (Φ u_star)) x,
        mem_ball.mp hy_ball, mem_ball.mp hx_star_ball]
    have hu_lt : ‖u - u_star‖ < 2 * r := by
      rw [← dist_eq_norm]; linarith
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
    linarith
  · simp [g, Φ, smul_inv_smul₀ (two_ne_zero' ℝ)]

/-- Every set $E \subseteq \mathbb{R}^{n+1}$ with Big Pieces of Lipschitz Graphs is uniformly
$n$-rectifiable. -/
theorem HasBPLG.isUniformlyRectifiableSet {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hE : HasBPLG n E) : IsUniformlyRectifiableSet n E :=
  let ⟨C, ε, _, h⟩ := hE; ⟨C, ε, _, h.isUniformlyRectifiableSetWith⟩

/-- Upward depth monotonicity of `MeasureTheory.HasIteratedBPLGWith` for $k \ge 1$: if $E$
satisfies $(\mathrm{BP})^k\mathrm{LG}(C, \varepsilon, M)$ with $1 \le k$, then $E$ satisfies
$(\mathrm{BP})^{k+1}\mathrm{LG}(C, \min(\varepsilon, C^{-1}), \max(C, M))$. -/
theorem HasIteratedBPLGWith.succ_of_pos {n k : ℕ} {C ε : ℝ} {M : ℝ≥0}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hk : 1 ≤ k)
    (hE : HasIteratedBPLGWith n k C ε M E) :
    HasIteratedBPLGWith n (k + 1) C (min ε C⁻¹) (max (Real.toNNReal C) M) E := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hADR := hE.isADRegularSetWith
  have hC_pos : 0 < C := hADR.pos_constant
  set ε' : ℝ := min ε C⁻¹
  set M' : ℝ≥0 := max (Real.toNNReal C) M
  have hε'_pos : 0 < ε' := lt_min hE.eps_pos (inv_pos.mpr hC_pos)
  have hC_le_M' : C ≤ (M' : ℝ) := by
    have h1 : Real.toNNReal C ≤ M' := le_max_left _ _
    have h2 : (Real.toNNReal C : ℝ) ≤ (M' : ℝ) := NNReal.coe_le_coe.mpr h1
    rwa [Real.coe_toNNReal C hC_pos.le] at h2
  have hE_mono : HasIteratedBPLGWith n (m + 1) (M' : ℝ) ε' M' E :=
    hE.mono hC_le_M' hε'_pos (min_le_left _ _) (le_max_right _ _)
  rw [hasIteratedBPLGWith_add_two_iff]
  refine ⟨hADR, hε'_pos, hE.lip_pos.trans_le (NNReal.coe_le_coe.mpr (le_max_right _ _)),
    fun x hx r hr hr_diam ↦ ⟨E, hE_mono, ?_⟩⟩
  rw [inter_assoc, inter_comm (Metric.ball x r) E, ← inter_assoc, inter_self]
  exact (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (pow_nonneg hr.le n))).trans
    (hADR.lower_bound hx hr hr_diam)

/-- Upward depth monotonicity of existential `MeasureTheory.HasIteratedBPLG` for $k \ge 1$. -/
theorem HasIteratedBPLG.succ_of_pos {n k : ℕ} {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hk : 1 ≤ k) (hE : HasIteratedBPLG n k E) : HasIteratedBPLG n (k + 1) E :=
  let ⟨_, _, _, h⟩ := hE; ⟨_, _, _, h.succ_of_pos hk⟩

/-- Positive witness: for every $n \in \mathbb{N}$, height $t \in \mathbb{R}$, and Lipschitz
constant $M \in [0, \infty)$, the affine hyperplane slice
$\{x \in \mathbb{R}^{n+1} : x_n = t\}$ is a rotated $M$-Lipschitz graph. -/
theorem isRotatedLipschitzGraphWith_hyperplaneSlice (n : ℕ) (t : ℝ) (M : ℝ≥0) :
    IsRotatedLipschitzGraphWith M
      {x : EuclideanSpace ℝ (Fin (n + 1)) | x (Fin.last n) = t} := by
  rw [← EuclideanSpace.range_snocCoords_const n t]
  exact isRotatedLipschitzGraphWith_range_snocCoords ((LipschitzWith.const t).weaken zero_le)

/-- Positive witness: for every $n \in \mathbb{N}$ and height $t \in \mathbb{R}$, the affine
hyperplane slice $\{x \in \mathbb{R}^{n+1} : x_n = t\}$ is a rotated Lipschitz graph. -/
theorem isRotatedLipschitzGraph_hyperplaneSlice (n : ℕ) (t : ℝ) :
    IsRotatedLipschitzGraph {x : EuclideanSpace ℝ (Fin (n + 1)) | x (Fin.last n) = t} :=
  ⟨0, isRotatedLipschitzGraphWith_hyperplaneSlice n t 0⟩

/-- Positive witness: for every $n \in \mathbb{N}$ and height $t \in \mathbb{R}$, the affine
hyperplane slice $\{x \in \mathbb{R}^{n+1} : x_n = t\}$ satisfies
`MeasureTheory.HasIteratedBPLGWith` at depth $0$ with constants
$(C_{\mathrm{LG}}(n, 1), 1, 1)$. -/
theorem hasIteratedBPLGWith_zero_hyperplaneSlice (n : ℕ) (t : ℝ) :
    HasIteratedBPLGWith n 0 (lipschitzGraphADRConst n 1) 1 1
      {x : EuclideanSpace ℝ (Fin (n + 1)) | x (Fin.last n) = t} :=
  ⟨(isRotatedLipschitzGraphWith_hyperplaneSlice n t 1).isADRegularSetWith,
    zero_lt_one, by simp, isRotatedLipschitzGraphWith_hyperplaneSlice n t 1⟩

/-- Positive witness: for every $n \in \mathbb{N}$ and height $t \in \mathbb{R}$, the affine
hyperplane slice $\{x \in \mathbb{R}^{n+1} : x_n = t\}$ satisfies depth-$0$ iterated Big Pieces of
Lipschitz Graphs (`MeasureTheory.HasIteratedBPLG` $n$ $0$). -/
theorem hasIteratedBPLG_zero_hyperplaneSlice (n : ℕ) (t : ℝ) :
    HasIteratedBPLG n 0 {x : EuclideanSpace ℝ (Fin (n + 1)) | x (Fin.last n) = t} :=
  ⟨lipschitzGraphADRConst n 1, 1, 1, hasIteratedBPLGWith_zero_hyperplaneSlice n t⟩

/-- The parallel hyperplane pair `MeasureTheory.parallelHyperplanePair` $n$ satisfies quantitative
`MeasureTheory.HasBPLGWith` with constants `MeasureTheory.parallelHyperplaneADRConst` $n$,
$\mu_{\mathrm{H}}^n(B_1(0))$, and $1$. -/
theorem hasBPLGWith_parallelHyperplanePair (n : ℕ) :
    HasBPLGWith n (parallelHyperplaneADRConst n)
      (μH[n] (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal 1
      (parallelHyperplanePair n) := by
  set ω : ℝ := (μH[n] (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal
  have hω_pos : 0 < ω := ENNReal.toReal_pos (hausdorffMeasure_unitBall_pos n).ne'
    (hausdorffMeasure_unitBall_lt_top n).ne
  have hunit : μH[n] (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) = ENNReal.ofReal ω :=
    (ENNReal.ofReal_toReal (hausdorffMeasure_unitBall_lt_top n).ne).symm
  refine ⟨isADRegularSetWith_parallelHyperplanePair n, hω_pos, by simp, fun x hx r hr _ ↦ ?_⟩
  let c : ℝ := x (Fin.last n)
  let Γ : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    Set.range fun u : EuclideanSpace ℝ (Fin n) ↦ u.snocCoords c
  have hΓ_graph : IsRotatedLipschitzGraphWith 1 Γ :=
    ⟨LinearIsometryEquiv.refl ℝ _, fun _ ↦ c,
      (LipschitzWith.const c).weaken zero_le_one, by simp [Γ]⟩
  have hΓ_sub : Γ ⊆ parallelHyperplanePair n := by
    rintro _ ⟨u, rfl⟩
    rw [mem_parallelHyperplanePair_iff, EuclideanSpace.snocCoords_last]
    rwa [mem_parallelHyperplanePair_iff] at hx
  have hiso : Isometry (fun u : EuclideanSpace ℝ (Fin n) ↦ u.snocCoords c) :=
    EuclideanSpace.isometry_snocCoords_const n c
  have himg_sub :
      (fun u : EuclideanSpace ℝ (Fin n) ↦ u.snocCoords c) '' Metric.ball x.initCoords r ⊆
        parallelHyperplanePair n ∩ Metric.ball x r ∩ Γ := by
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨⟨hΓ_sub ⟨u, rfl⟩, ?_⟩, ⟨u, rfl⟩⟩
    have hx_eq : x = x.initCoords.snocCoords c :=
      (EuclideanSpace.snocCoords_initCoords_last x).symm
    rw [mem_ball, hx_eq, hiso.dist_eq]
    exact mem_ball.mp hu
  refine ⟨Γ, hΓ_graph, ?_⟩
  refine le_trans ?_ (measure_mono himg_sub)
  rw [hiso.hausdorffMeasure_image (Or.inl (Nat.cast_nonneg n)),
    hausdorffMeasure_ball_euclidean n x.initCoords hr, hunit,
    ← ENNReal.ofReal_mul (pow_nonneg hr.le n), mul_comm]

/-- Positive witness: `MeasureTheory.parallelHyperplanePair` $n$ satisfies `MeasureTheory.HasBPLG`
for every $n \in \mathbb{N}$. -/
theorem hasBPLG_parallelHyperplanePair (n : ℕ) : HasBPLG n (parallelHyperplanePair n) :=
  ⟨_, _, _, hasBPLGWith_parallelHyperplanePair n⟩

/-- Strict separation witness: `MeasureTheory.parallelHyperplanePair` $n$ is not a single rotated
Lipschitz graph in $\mathbb{R}^{n+1}$ for any $n \in \mathbb{N}$. -/
theorem not_isRotatedLipschitzGraph_parallelHyperplanePair (n : ℕ) :
    ¬ IsRotatedLipschitzGraph (parallelHyperplanePair n) := by
  rintro ⟨M, R, φ, hφ, hEq⟩
  let f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun u ↦ R (u.snocCoords (φ u))
  have hf_range : Set.range f = parallelHyperplanePair n := by
    rw [hEq, ← Set.range_comp]; rfl
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ Set.range f := by
      rw [hf_range, mem_parallelHyperplanePair_iff]; exact Or.inl rfl
    have h1 : EuclideanSpace.single 0 (1 : ℝ) ∈ Set.range f := by
      rw [hf_range, mem_parallelHyperplanePair_iff]; exact Or.inr (by simp)
    obtain ⟨u₀, hu₀⟩ := h0
    obtain ⟨u₁, hu₁⟩ := h1
    have hu_eq : u₀ = u₁ := Subsingleton.elim u₀ u₁
    have h01 : (0 : EuclideanSpace ℝ (Fin 1)) = EuclideanSpace.single 0 (1 : ℝ) :=
      hu₀.symm.trans (hu_eq ▸ hu₁)
    have hc := congr_arg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) h01
    norm_num at hc
  · have hf_cont : Continuous f :=
      R.continuous.comp (EuclideanSpace.lipschitzWith_snocCoords hφ).continuous
    let p : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun x ↦ x (Fin.last n)
    have hp_cont : Continuous p := PiLp.continuous_apply 2 _ (Fin.last n)
    have hconn : IsPreconnected (p '' Set.range f) :=
      (isPreconnected_range hf_cont).image p hp_cont.continuousOn
    rw [hf_range] at hconn
    have h0_mem : (0 : ℝ) ∈ p '' parallelHyperplanePair n :=
      ⟨0, by rw [mem_parallelHyperplanePair_iff]; exact Or.inl rfl, rfl⟩
    have h1_mem : (1 : ℝ) ∈ p '' parallelHyperplanePair n :=
      ⟨(0 : EuclideanSpace ℝ (Fin n)).snocCoords 1,
        by rw [mem_parallelHyperplanePair_iff]; simp, by simp [p]⟩
    have hhalf : (1 / 2 : ℝ) ∈ p '' parallelHyperplanePair n :=
      hconn.ordConnected.out h0_mem h1_mem ⟨by norm_num, by norm_num⟩
    rcases hhalf with ⟨x, hxP, hxp⟩
    rw [mem_parallelHyperplanePair_iff] at hxP
    rcases hxP with hx0 | hx1 <;> linarith [show p x = x (Fin.last n) from rfl]

/-- Negative witness: `MeasureTheory.harmonicPointStack` $n$ fails `MeasureTheory.HasBPLG` $n$ for
every $n \in \mathbb{N}$. -/
theorem not_hasBPLG_harmonicPointStack (n : ℕ) : ¬ HasBPLG n (harmonicPointStack n) :=
  fun h ↦ not_isADRegularSet_harmonicPointStack n n h.isADRegularSet

end GraphADRAndUR

/-! ### Zero-dimensional iterated BPLG and Big-Pieces-of-UR witnesses -/

section DimZeroAndBPUR

/-- Every $(0, C)$-Ahlfors–David regular subset $E \subseteq \mathbb{R}^1$ unconditionally
satisfies `MeasureTheory.HasBPLGWith 0 C 1 1 E`. -/
theorem IsADRegularSetWith.hasBPLGWith_zero {C : ℝ} {E : Set (EuclideanSpace ℝ (Fin 1))}
    (hE : IsADRegularSetWith 0 C E) : HasBPLGWith 0 C 1 1 E := by
  refine ⟨hE, zero_lt_one, by simp, fun x hx r hr _ ↦ ?_⟩
  let Γ : Set (EuclideanSpace ℝ (Fin 1)) :=
    Set.range fun u : EuclideanSpace ℝ (Fin 0) ↦ u.snocCoords (x (Fin.last 0))
  have hΓ_graph : IsRotatedLipschitzGraphWith 1 Γ :=
    ⟨LinearIsometryEquiv.refl ℝ _, fun _ ↦ x (Fin.last 0),
      (LipschitzWith.const _).weaken zero_le_one, by simp [Γ]⟩
  have hx_mem : x ∈ E ∩ Metric.ball x r ∩ Γ :=
    ⟨⟨hx, mem_ball_self hr⟩, x.initCoords, EuclideanSpace.snocCoords_initCoords_last x⟩
  refine ⟨Γ, hΓ_graph, ?_⟩
  rw [Nat.cast_zero]
  have h1 : ENNReal.ofReal (1 * r ^ 0) = μH[(0 : ℝ)] ({x} : Set (EuclideanSpace ℝ (Fin 1))) := by
    have hcard := hausdorffMeasure_zero_finset ({x} : Finset (EuclideanSpace ℝ (Fin 1)))
    simp only [Finset.coe_singleton, Finset.card_singleton, Nat.cast_one] at hcard
    simp [hcard]
  exact h1.trans_le (measure_mono (singleton_subset_iff.mpr hx_mem))

/-- For every depth $k \ge 1$ and every $C > 0$, there exist constants $\varepsilon > 0$ and
$M > 0$ depending only on $(k, C)$ such that every $(0, C)$-ADR subset $E \subseteq \mathbb{R}^1$
satisfies `MeasureTheory.HasIteratedBPLGWith 0 k C ε M E`. -/
theorem exists_hasIteratedBPLGWith_zero (k : ℕ) (hk : 1 ≤ k) {C : ℝ} (hC : 0 < C) :
    ∃ (ε : ℝ) (M : ℝ≥0), 0 < ε ∧ 0 < (M : ℝ) ∧
      ∀ ⦃E : Set (EuclideanSpace ℝ (Fin 1))⦄,
        IsADRegularSetWith 0 C E → HasIteratedBPLGWith 0 k C ε M E := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero =>
    exact ⟨1, 1, zero_lt_one, by simp, fun _ hE ↦ hE.hasBPLGWith_zero⟩
  | succ m ih =>
    obtain ⟨ε, M, hε, hM, hall⟩ := ih (Nat.le_add_left 1 m)
    refine ⟨min ε C⁻¹, max (Real.toNNReal C) M, lt_min hε (inv_pos.mpr hC),
      hM.trans_le (NNReal.coe_le_coe.mpr (le_max_right _ _)), fun E hE ↦ ?_⟩
    exact (hall hE).succ_of_pos (Nat.le_add_left 1 m)

/-- Every $(n, C, \theta, M)$-uniformly rectifiable set $E \subseteq \mathbb{R}^{n+1}$ has
$C^{-1}$-Big Pieces of $(n, C, \theta, M)$-UR sets with ADR constant $C$ (via $\Omega = E$). -/
theorem IsUniformlyRectifiableSetWith.hasBigPiecesOfURWith_self {n : ℕ} {C θ : ℝ} {M : ℝ≥0}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hE : IsUniformlyRectifiableSetWith n C θ M E) :
    HasBigPiecesOfURWith n C C⁻¹ C θ M E := by
  have hADR := hE.isADRegularSetWith
  refine ⟨hADR, inv_pos.mpr hADR.pos_constant, hADR.pos_constant, hE.theta_pos, hE.lip_pos,
    fun x hx r hr hr_diam ↦ ⟨E, hE, ?_⟩⟩
  rw [inter_assoc, inter_comm (Metric.ball x r) E, ← inter_assoc, inter_self]
  exact hADR.lower_bound hx hr hr_diam

/-- Every uniformly $n$-rectifiable set $E \subseteq \mathbb{R}^{n+1}$ satisfies
`MeasureTheory.HasBigPiecesOfUR n E`. -/
theorem IsUniformlyRectifiableSet.hasBigPiecesOfUR {n : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : IsUniformlyRectifiableSet n E) :
    HasBigPiecesOfUR n E :=
  let ⟨C, θ, M, h⟩ := hE; ⟨C, C⁻¹, C, θ, M, h.hasBigPiecesOfURWith_self⟩

/-- Positive witness: `MeasureTheory.parallelHyperplanePair` $n$ satisfies
`MeasureTheory.HasBigPiecesOfUR` $n$ for every $n \in \mathbb{N}$. -/
theorem hasBigPiecesOfUR_parallelHyperplanePair (n : ℕ) :
    HasBigPiecesOfUR n (parallelHyperplanePair n) :=
  (isUniformlyRectifiableSet_parallelHyperplanePair n).hasBigPiecesOfUR

/-- Negative witness: the compact harmonic point stack `MeasureTheory.harmonicPointStack` $0$
fails `MeasureTheory.HasBigPiecesOfUR` at dimension $0$ (and more generally in every
codimension-one ambient dimension $n \in \mathbb{N}$). -/
theorem not_hasBigPiecesOfUR_harmonicPointStack (n : ℕ) :
    ¬ HasBigPiecesOfUR n (harmonicPointStack n) :=
  fun h ↦ not_isADRegularSet_harmonicPointStack n n h.isADRegularSet

end DimZeroAndBPUR

end MeasureTheory
