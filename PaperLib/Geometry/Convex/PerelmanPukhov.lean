module

public import PaperLib.Geometry.Convex.SupportFunction
public import PaperLib.Geometry.Euclidean.SimplexIncenter
public import PaperLib.LinearAlgebra.AffineSpace.SimplexFace
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Geometry.Euclidean.Volume.Def

import PaperLib.Geometry.Euclidean.SimplexMetric
import PaperLib.Geometry.Euclidean.Tetrahedron
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Geometry.Euclidean.Simplex
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.Geometry.Euclidean.Volume.Triangle

/-!
# Internal and External $k$-Radii and the Perel'man–Pukhov Inequality

This module formalizes the internal and external $k$-radii of subsets of $\mathbb{R}^n$
(`EuclideanSpace ℝ (Fin n)`) and proves the Perel'man–Pukhov inequality bounding their ratio for
convex bodies:

- The internal $k$-radius `Set.internalRadius P k` ($r_k(P)$), defined as the supremum of $r \ge 0$
  for which $P$ contains a $k$-dimensional closed Euclidean ball $c + (\overline{B}(0, r) \cap V)$
  ($\dim_{\mathbb{R}} V = k$), together with nonnegativity, diameter upper bounds, boundedness of
  the admissible set, monotonicity, simplex-inradius lower bounds, and strict positivity on sets
  with nonempty interior.
- The external $k$-radius `Set.externalRadius P k` ($R_k(P)$), defined as the infimum of $R \ge 0$
  for which $P$ lies within orthogonal distance $R$ of a $(k - 1)$-dimensional affine subspace
  $c + W$ ($\dim_{\mathbb{R}} W = k - 1$), together with nonnegativity, upper bounds from explicit
  enclosing flats, and monotonicity.
- Subspace dimension-extension and edge-vector Gram-determinant base-height formulas for vertex
  replacements in Euclidean $k$-simplices.
- The Perel'man–Pukhov theorem (`ConvexBody.perelman_pukhov_le`,
  `ConvexBody.perelman_pukhov_div_le`, `ConvexBody.perelman_pukhov_div_le_of_interior_nonempty`):
  for every convex body $P \subseteq \mathbb{R}^n$ and $1 \le k \le n$,
  $R_k(P) \le (k + 1)\, r_k(P)$, hence $R_k(P) / r_k(P) \le k + 1$ whenever $r_k(P) > 0$ (and in
  particular whenever $\mathrm{int}(P) \ne \emptyset$).
- Exact $k$-radius evaluations on closed Euclidean balls and concrete planar benchmarks on the unit
  disk and the unit equilateral triangle in $\mathbb{R}^2$.

## Main declarations

- `Set.internalRadius`, `Set.internalRadius_def`, `Set.internalRadius_nonneg`,
  `Set.internalRadius_bddAbove`, `Set.le_internalRadius_of_subset`, `Set.internalRadius_mono`,
  `Set.inradius_le_internalRadius`, `Set.internalRadius_pos_of_interior_nonempty`.
- `Set.externalRadius`, `Set.externalRadius_def`, `Set.externalRadius_nonneg`,
  `Set.externalRadius_le_of_exists`, `Set.externalRadius_mono`.
- `ConvexBody.perelman_pukhov_le`, `ConvexBody.perelman_pukhov_div_le`,
  `ConvexBody.internalRadius_pos_of_interior_nonempty`,
  `ConvexBody.perelman_pukhov_div_le_of_interior_nonempty`.
- `Set.internalRadius_closedBall`, `Set.externalRadius_closedBall`,
  `ConvexBody.internalRadius_unitBall_euclideanFinTwo_one`,
  `ConvexBody.externalRadius_unitBall_euclideanFinTwo_one`,
  `ConvexBody.internalRadius_unitBall_euclideanFinTwo_two`,
  `ConvexBody.externalRadius_unitBall_euclideanFinTwo_two`,
  `ConvexBody.equilateralTriangleBody2D`,
  `ConvexBody.internalRadius_equilateralTriangleBody2D_two`,
  `ConvexBody.externalRadius_equilateralTriangleBody2D_two_le`.
-/

@[expose] public section

open Set
open scoped EuclideanGeometry Matrix RealInnerProductSpace

/-! ### Auxiliary subspace dimension helpers -/

section SubspaceHelpers

/-- Any subspace $U \le V$ of a finite-dimensional vector space $V$ over a division ring $K$ with
$\dim_K U \le m \le \dim_K V$ extends to a subspace $W \le V$ satisfying $U \le W$ and
$\dim_K W = m$. -/
theorem Submodule.exists_ge_and_finrank_eq {K V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (U : Submodule K V) {m : ℕ}
    (hUm : Module.finrank K U ≤ m) (hmV : m ≤ Module.finrank K V) :
    ∃ W : Submodule K V, U ≤ W ∧ Module.finrank K W = m := by
  suffices ∀ d : ℕ, ∀ U : Submodule K V,
      m - Module.finrank K U = d → Module.finrank K U ≤ m →
      ∃ W : Submodule K V, U ≤ W ∧ Module.finrank K W = m from
    this (m - Module.finrank K U) U rfl hUm
  intro d
  induction d with
  | zero =>
    intro U hd hle
    exact ⟨U, le_rfl, by omega⟩
  | succ d ih =>
    intro U hd hle
    have hlt_m : Module.finrank K U < m := by omega
    have hlt_n : Module.finrank K U < Module.finrank K V := lt_of_lt_of_le hlt_m hmV
    have hne_top : U ≠ ⊤ := by
      intro htop
      rw [htop, finrank_top] at hlt_n
      exact lt_irrefl _ hlt_n
    obtain ⟨v, -, hvU⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr hne_top)
    let U' : Submodule K V := U ⊔ Submodule.span K {v}
    have hdisj : Disjoint U (Submodule.span K {v}) := by
      rw [Submodule.disjoint_def]
      intro x hxU hxv
      rw [Submodule.mem_span_singleton] at hxv
      rcases hxv with ⟨a, rfl⟩
      by_cases ha : a = 0
      · simp [ha]
      · exact False.elim (hvU ((Submodule.smul_mem_iff U ha).mp hxU))
    have hv0 : v ≠ 0 := fun h0 ↦ hvU (h0 ▸ U.zero_mem)
    have hfin_U' : Module.finrank K U' = Module.finrank K U + 1 := by
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq U (Submodule.span K {v})
      rw [hdisj.eq_bot, finrank_bot, add_zero, finrank_span_singleton hv0] at hsup
      exact hsup
    obtain ⟨W, hU'W, hW⟩ := ih U' (by omega) (by omega)
    exact ⟨W, le_sup_left.trans hU'W, hW⟩

private lemma exists_finrank_eq_of_le {n m : ℕ} (hm : m ≤ n) :
    ∃ W : Submodule ℝ (EuclideanSpace ℝ (Fin n)), Module.finrank ℝ W = m := by
  obtain ⟨W, -, hW⟩ :=
    (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin n))).exists_ge_and_finrank_eq (m := m)
      (by rw [finrank_bot]; exact Nat.zero_le m)
      (by rw [finrank_euclideanSpace_fin]; exact hm)
  exact ⟨W, hW⟩

end SubspaceHelpers

/-! ### Internal and External $k$-Radii -/

namespace Set

section RadiiDefsAndBasic

variable {n : ℕ}

/-- The internal $k$-radius $r_k(P)$ of a subset $P \subseteq \mathbb{R}^n$: the supremum of all
radii $r \ge 0$ for which $P$ contains a $k$-dimensional closed Euclidean ball
$c + (\overline{B}(0, r) \cap V)$ with $\dim_{\mathbb{R}} V = k$. -/
noncomputable def internalRadius (P : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ) : ℝ :=
  sSup {r : ℝ | 0 ≤ r ∧ ∃ (c : EuclideanSpace ℝ (Fin n))
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))),
    Module.finrank ℝ V = k ∧
    (fun v ↦ c + v) '' (Metric.closedBall 0 r ∩ (V : Set (EuclideanSpace ℝ (Fin n)))) ⊆ P}

/-- Definitional unfolding of `Set.internalRadius`. -/
theorem internalRadius_def (P : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ) :
    internalRadius P k =
      sSup {r : ℝ | 0 ≤ r ∧ ∃ (c : EuclideanSpace ℝ (Fin n))
        (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))),
        Module.finrank ℝ V = k ∧
        (fun v ↦ c + v) '' (Metric.closedBall 0 r ∩ (V : Set (EuclideanSpace ℝ (Fin n)))) ⊆ P} :=
  rfl

/-- The external $k$-radius $R_k(P)$ of a subset $P \subseteq \mathbb{R}^n$: the infimum of all
radii $R \ge 0$ for which $P$ lies within orthogonal distance $R$ of some $(k - 1)$-dimensional
affine subspace $c + W$ ($\dim_{\mathbb{R}} W = k - 1$). -/
noncomputable def externalRadius (P : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ) : ℝ :=
  sInf {R : ℝ | 0 ≤ R ∧ ∃ (c : EuclideanSpace ℝ (Fin n))
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin n))),
    Module.finrank ℝ W = k - 1 ∧
    ∀ x ∈ P, ‖Wᗮ.starProjection (x - c)‖ ≤ R}

/-- Definitional unfolding of `Set.externalRadius`. -/
theorem externalRadius_def (P : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ) :
    externalRadius P k =
      sInf {R : ℝ | 0 ≤ R ∧ ∃ (c : EuclideanSpace ℝ (Fin n))
        (W : Submodule ℝ (EuclideanSpace ℝ (Fin n))),
        Module.finrank ℝ W = k - 1 ∧
        ∀ x ∈ P, ‖Wᗮ.starProjection (x - c)‖ ≤ R} :=
  rfl

/-- The internal $k$-radius of any subset $P \subseteq \mathbb{R}^n$ is nonnegative. -/
theorem internalRadius_nonneg (P : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ) :
    0 ≤ internalRadius P k := by
  rw [internalRadius_def]
  exact Real.sSup_nonneg fun _ hr ↦ hr.1

/-- The external $k$-radius of any subset $P \subseteq \mathbb{R}^n$ is nonnegative. -/
theorem externalRadius_nonneg (P : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ) :
    0 ≤ externalRadius P k := by
  rw [externalRadius_def]
  exact Real.sInf_nonneg fun _ hR ↦ hR.1

/-- Internal $k$-radius of the empty set vanishes for every $k$. -/
@[simp, grind =]
theorem internalRadius_empty (k : ℕ) :
    internalRadius (∅ : Set (EuclideanSpace ℝ (Fin n))) k = 0 := by
  rw [internalRadius_def]
  have hemp : {r : ℝ | 0 ≤ r ∧ ∃ (c : EuclideanSpace ℝ (Fin n))
      (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))),
      Module.finrank ℝ V = k ∧
      (fun v ↦ c + v) '' (Metric.closedBall 0 r ∩ (V : Set _)) ⊆ ∅} = ∅ := by
    ext r
    simp only [mem_ofPred_eq, subset_empty_iff, image_eq_empty, mem_empty_iff_false, iff_false]
    rintro ⟨hr, c, V, -, hsub⟩
    exact Set.notMem_empty (0 : EuclideanSpace ℝ (Fin n))
      (hsub.subset ⟨Metric.mem_closedBall_self hr, V.zero_mem⟩)
  rw [hemp, Real.sSup_empty]

/-- External $k$-radius of the empty set vanishes for every $k$. -/
@[simp, grind =]
theorem externalRadius_empty (k : ℕ) :
    externalRadius (∅ : Set (EuclideanSpace ℝ (Fin n))) k = 0 := by
  rw [externalRadius_def]
  let S := {R : ℝ | 0 ≤ R ∧ ∃ (c : EuclideanSpace ℝ (Fin n))
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin n))),
    Module.finrank ℝ W = k - 1 ∧
    ∀ x ∈ (∅ : Set (EuclideanSpace ℝ (Fin n))), ‖Wᗮ.starProjection (x - c)‖ ≤ R}
  change sInf S = 0
  rcases S.eq_empty_or_nonempty with hemp | ⟨_, -, c, W, hW, -⟩
  · rw [hemp, Real.sInf_empty]
  · exact le_antisymm
      (csInf_le ⟨0, fun _ hR ↦ hR.1⟩ ⟨le_rfl, c, W, hW, fun _ hx ↦ hx.elim⟩)
      (Real.sInf_nonneg fun _ hR ↦ hR.1)

/-- Diameter bound for any $k$-dimensional closed ball ($k \ge 1$) contained in a bounded set $P$:
if $\dim_{\mathbb{R}} V = k \ge 1$ and $c + (\overline{B}(0, r) \cap V) \subseteq P$ with $r \ge 0$,
then $2 r \le \mathrm{diam}(P)$. -/
theorem two_mul_le_diam_of_closedBall_inter_subset {P : Set (EuclideanSpace ℝ (Fin n))}
    (hbdd : Bornology.IsBounded P) {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr : 0 ≤ r)
    {c : EuclideanSpace ℝ (Fin n)} {V : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hV : Module.finrank ℝ V = k)
    (hsub : (fun v ↦ c + v) '' (Metric.closedBall 0 r ∩ (V : Set _)) ⊆ P) :
    2 * r ≤ Metric.diam P := by
  have hpos : 0 < Module.finrank ℝ V := by omega
  have hnt : Nontrivial V := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  have hv_ne : (v₀ : EuclideanSpace ℝ (Fin n)) ≠ 0 := fun h0 ↦ hv₀ (Subtype.ext h0)
  have hv_norm : 0 < ‖(v₀ : EuclideanSpace ℝ (Fin n))‖ := norm_pos_iff.mpr hv_ne
  let u : EuclideanSpace ℝ (Fin n) :=
    ‖(v₀ : EuclideanSpace ℝ (Fin n))‖⁻¹ • (v₀ : EuclideanSpace ℝ (Fin n))
  have hu_mem : u ∈ V := V.smul_mem _ v₀.2
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_norm.le), inv_mul_cancel₀ hv_norm.ne']
  have hpos_mem : c + r • u ∈ P := by
    refine hsub ⟨r • u, ⟨?_, V.smul_mem r hu_mem⟩, rfl⟩
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr, hu_norm, mul_one]
  have hneg_mem : c + (-r) • u ∈ P := by
    refine hsub ⟨(-r) • u, ⟨?_, V.smul_mem (-r) hu_mem⟩, rfl⟩
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hr,
      hu_norm, mul_one]
  have hdist : dist (c + r • u) (c + (-r) • u) = 2 * r := by
    rw [dist_eq_norm, show (c + r • u) - (c + (-r) • u) = (2 * r) • u by
        rw [neg_smul, two_mul, add_smul]; abel,
      norm_smul, Real.norm_of_nonneg (by positivity), hu_norm, mul_one]
  linarith [Metric.dist_le_diam_of_mem hbdd hpos_mem hneg_mem]

/-- For any bounded subset $P \subseteq \mathbb{R}^n$ and $k \ge 1$, the admissible radius set
defining `Set.internalRadius P k` is bounded above. -/
theorem internalRadius_bddAbove {P : Set (EuclideanSpace ℝ (Fin n))}
    (hbdd : Bornology.IsBounded P) {k : ℕ} (hk : 1 ≤ k) :
    BddAbove {r : ℝ | 0 ≤ r ∧ ∃ (c : EuclideanSpace ℝ (Fin n))
      (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))),
      Module.finrank ℝ V = k ∧
      (fun v ↦ c + v) '' (Metric.closedBall 0 r ∩ (V : Set (EuclideanSpace ℝ (Fin n)))) ⊆ P} := by
  refine ⟨Metric.diam P / 2, ?_⟩
  rintro r ⟨hr, c, V, hV, hsub⟩
  have h2 := two_mul_le_diam_of_closedBall_inter_subset hbdd hk hr hV hsub
  linarith

/-- If $P \subseteq \mathbb{R}^n$ is bounded, $k \ge 1$, $r \ge 0$, and $P$ contains
$c + (\overline{B}(0, r) \cap V)$ for a $k$-dimensional subspace $V$, then
$r \le \mathrm{internalRadius}\,P\,k$. -/
theorem le_internalRadius_of_subset {P : Set (EuclideanSpace ℝ (Fin n))}
    (hbdd : Bornology.IsBounded P) {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr : 0 ≤ r)
    (c : EuclideanSpace ℝ (Fin n)) (V : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hV : Module.finrank ℝ V = k)
    (hsub : (fun v ↦ c + v) '' (Metric.closedBall 0 r ∩ (V : Set _)) ⊆ P) :
    r ≤ internalRadius P k :=
  le_csSup (internalRadius_bddAbove hbdd hk) ⟨hr, c, V, hV, hsub⟩

/-- Monotonicity of `Set.internalRadius`: if $P \subseteq Q$ with $Q$ bounded and $k \ge 1$, then
$r_k(P) \le r_k(Q)$. -/
theorem internalRadius_mono {P Q : Set (EuclideanSpace ℝ (Fin n))}
    (hPQ : P ⊆ Q) (hbdd : Bornology.IsBounded Q) {k : ℕ} (hk : 1 ≤ k) :
    internalRadius P k ≤ internalRadius Q k := by
  let S_P := {r : ℝ | 0 ≤ r ∧ ∃ (c : EuclideanSpace ℝ (Fin n))
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))),
    Module.finrank ℝ V = k ∧
    (fun v ↦ c + v) '' (Metric.closedBall 0 r ∩ (V : Set _)) ⊆ P}
  rcases S_P.eq_empty_or_nonempty with hemp | hne
  · change sSup S_P ≤ internalRadius Q k
    rw [hemp, Real.sSup_empty]
    exact internalRadius_nonneg Q k
  · rw [internalRadius_def]
    refine csSup_le hne fun r ⟨hr, c, V, hV, hsub⟩ ↦ ?_
    exact le_internalRadius_of_subset hbdd hk hr c V hV (hsub.trans hPQ)

/-- Upper bound for `Set.externalRadius`: if $R \ge 0$ and there exist $c \in \mathbb{R}^n$ and a
$(k - 1)$-dimensional subspace $W \le \mathbb{R}^n$ such that
$\|\pi_{W^\perp}(x - c)\| \le R$ for every $x \in P$, then $R_k(P) \le R$. -/
theorem externalRadius_le_of_exists {P : Set (EuclideanSpace ℝ (Fin n))} {k : ℕ} {R : ℝ}
    (hR : 0 ≤ R) (c : EuclideanSpace ℝ (Fin n)) (W : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hW : Module.finrank ℝ W = k - 1)
    (hproj : ∀ x ∈ P, ‖Wᗮ.starProjection (x - c)‖ ≤ R) :
    externalRadius P k ≤ R := by
  rw [externalRadius_def]
  exact csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hR, c, W, hW, hproj⟩

/-- Monotonicity of `Set.externalRadius`: if $P \subseteq Q$, $Q$ is bounded, and $k - 1 \le n$,
then $R_k(P) \le R_k(Q)$. -/
theorem externalRadius_mono {P Q : Set (EuclideanSpace ℝ (Fin n))}
    (hPQ : P ⊆ Q) (hbdd : Bornology.IsBounded Q) {k : ℕ} (hk : k - 1 ≤ n) :
    externalRadius P k ≤ externalRadius Q k := by
  obtain ⟨M, hM⟩ := hbdd.subset_closedBall 0
  let M₀ := max M 0
  have hM₀ : 0 ≤ M₀ := le_max_right M 0
  obtain ⟨W₀, hW₀⟩ := exists_finrank_eq_of_le hk
  have hne_Q : {R : ℝ | 0 ≤ R ∧ ∃ (c : EuclideanSpace ℝ (Fin n))
      (W : Submodule ℝ (EuclideanSpace ℝ (Fin n))),
      Module.finrank ℝ W = k - 1 ∧
      ∀ x ∈ Q, ‖Wᗮ.starProjection (x - c)‖ ≤ R}.Nonempty := by
    refine ⟨M₀, hM₀, 0, W₀, hW₀, fun x hx ↦ ?_⟩
    have hxM : ‖x‖ ≤ M := mem_closedBall_zero_iff.mp (hM hx)
    calc
      ‖W₀ᗮ.starProjection (x - 0)‖ = ‖W₀ᗮ.starProjection x‖ := by simp
      _ ≤ ‖x‖ := W₀ᗮ.norm_starProjection_apply_le x
      _ ≤ M := hxM
      _ ≤ M₀ := le_max_left M 0
  rw [externalRadius_def, externalRadius_def]
  exact csInf_le_csInf ⟨0, fun _ h ↦ h.1⟩ hne_Q fun R ⟨hR, c, W, hW, hproj⟩ ↦
    ⟨hR, c, W, hW, fun x hx ↦ hproj x (hPQ hx)⟩

/-- **Simplex-inradius lower bound for `Set.internalRadius`**: if $P \subseteq \mathbb{R}^n$ is
bounded and convex, $k \ge 1$, and $s$ is a $k$-simplex in $\mathbb{R}^n$ whose vertices all lie in
$P$, then $s.\mathrm{inradius} \le \mathrm{internalRadius}\,P\,k$. -/
theorem inradius_le_internalRadius {P : Set (EuclideanSpace ℝ (Fin n))}
    (hbdd : Bornology.IsBounded P) (hconv : Convex ℝ P) {k : ℕ} [NeZero k]
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) k) (hsP : ∀ i, s.points i ∈ P) :
    s.inradius ≤ internalRadius P k := by
  have hk1 : 1 ≤ k := NeZero.one_le
  let c : EuclideanSpace ℝ (Fin n) := s.incenter
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := (affineSpan ℝ (Set.range s.points)).direction
  have hV_fin : Module.finrank ℝ V = k := by
    change Module.finrank ℝ (affineSpan ℝ (Set.range s.points)).direction = k
    rw [direction_affineSpan, s.independent.finrank_vectorSpan (Fintype.card_fin (k + 1))]
  have hc_span : c ∈ affineSpan ℝ (Set.range s.points) := s.incenter_mem_affineSpan_range
  have hsimplex_sub : s.closedInterior ⊆ P := by
    rw [← s.closedSimplex_eq_closedInterior, s.closedSimplex_def]
    exact convexHull_min (by rintro _ ⟨i, rfl⟩; exact hsP i) hconv
  refine le_internalRadius_of_subset hbdd hk1 s.inradius_pos.le c V hV_fin ?_
  rintro x ⟨v, ⟨hv_ball, hvV⟩, rfl⟩
  have hv_norm : ‖v‖ ≤ s.inradius := mem_closedBall_zero_iff.mp hv_ball
  have hx_span : c + v ∈ affineSpan ℝ (Set.range s.points) := by
    rw [add_comm c v]
    exact AffineSubspace.vadd_mem_of_mem_direction hvV hc_span
  refine hsimplex_sub
    ((PaperLib.Affine.Simplex.mem_closedInterior_iff_forall_signedInfDist_nonneg s).mpr
      ⟨hx_span, fun i ↦ ?_⟩)
  let q_i := s.altitudeFoot i
  have hq_mem : q_i ∈ affineSpan ℝ (s.points '' {i}ᶜ) :=
    s.altitudeFoot_mem_affineSpan_image_compl i
  have hsd_eq : s.signedInfDist i =
      signedDist (s.points i -ᵥ q_i) q_i := by
    simpa [Affine.Simplex.signedInfDist, q_i, Affine.Simplex.altitudeFoot,
      Affine.Simplex.orthogonalProjectionSpan, Affine.Simplex.range_faceOpposite_points] using
      AffineSubspace.signedInfDist_eq_signedDist_of_mem
        (s := affineSpan ℝ (s.points '' {i}ᶜ)) (p := s.points i) hq_mem
  have hsd_inc : s.signedInfDist i c = s.inradius := s.signedInfDist_incenter i
  have hdiff : |s.signedInfDist i (c + v) - s.signedInfDist i c| ≤ ‖v‖ := by
    rw [hsd_eq, signedDist_triangle_left]
    exact (abs_signedDist_le_dist _ c (c + v)).trans_eq (by simp [dist_eq_norm])
  have hlow := (abs_le.mp hdiff).1
  linarith

/-- If $1 \le k \le n$ and $P \subseteq \mathbb{R}^n$ is bounded and has nonempty interior, then
$0 < \mathrm{internalRadius}\,P\,k$. -/
theorem internalRadius_pos_of_interior_nonempty {P : Set (EuclideanSpace ℝ (Fin n))}
    (hbdd : Bornology.IsBounded P) (hint : (interior P).Nonempty) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    0 < internalRadius P k := by
  obtain ⟨x₀, hx₀⟩ := hint
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀)
  let r := ε / 2
  have hr : 0 < r := half_pos hε
  obtain ⟨V, hV⟩ := exists_finrank_eq_of_le hkn
  refine hr.trans_le (le_internalRadius_of_subset hbdd hk1 hr.le x₀ V hV ?_)
  rintro y ⟨v, ⟨hv_ball, -⟩, rfl⟩
  refine hball (Metric.mem_ball.mpr ?_)
  have hvn : ‖v‖ ≤ ε / 2 := mem_closedBall_zero_iff.mp hv_ball
  rw [dist_eq_norm, add_sub_cancel_left]
  linarith

end RadiiDefsAndBasic

end Set

/-! ### Simplex Edge-Gram Determinant and Orthogonal Projection Distance -/

namespace Affine.Simplex

section GramAndHeight

variable {n k : ℕ}

private noncomputable def edgeGram {m : ℕ} (q : Fin (m + 1) → EuclideanSpace ℝ (Fin n)) : ℝ :=
  (Matrix.gram ℝ (fun j : Fin m ↦ q j.succ - q 0)).det

private lemma edgeGram_nonneg {m : ℕ} (q : Fin (m + 1) → EuclideanSpace ℝ (Fin n)) :
    0 ≤ edgeGram q :=
  (Matrix.posSemidef_gram ℝ (fun j : Fin m ↦ q j.succ - q 0)).det_nonneg

private lemma continuous_edgeGram {m : ℕ} :
    Continuous (edgeGram (n := n) (m := m)) := by
  unfold edgeGram
  refine Continuous.matrix_det ?_
  refine continuous_matrix fun i j ↦ ?_
  simp only [Matrix.gram_apply]
  exact ((continuous_apply i.succ).sub (continuous_apply 0)).inner
    ((continuous_apply j.succ).sub (continuous_apply 0))

private lemma edgeGram_reindex {m : ℕ} (q : Fin (m + 1) → EuclideanSpace ℝ (Fin n))
    (e : Fin (m + 1) ≃ Fin (m + 1)) :
    edgeGram (q ∘ e) = edgeGram q := by
  classical
  let emb := Equiv.ofInjective (Fin.succ : Fin m → Fin (m + 1)) (Fin.succ_injective m)
  have hfix0 : ∀ (p : Fin (m + 1) → EuclideanSpace ℝ (Fin n)) (σ : Fin m ≃ Fin m),
      edgeGram (p ∘ Equiv.Perm.extendDomain σ emb) = edgeGram p := by
    intro p σ
    have h0 : Equiv.Perm.extendDomain σ emb 0 = 0 := by
      apply Equiv.Perm.extendDomain_apply_not_subtype
      rintro ⟨j, hj⟩
      exact Fin.succ_ne_zero j hj
    have hsucc : ∀ j : Fin m, Equiv.Perm.extendDomain σ emb j.succ = (σ j).succ := by
      intro j
      simpa [emb] using Equiv.Perm.extendDomain_apply_image σ emb j
    have hmat : Matrix.gram ℝ (fun j : Fin m ↦
        (p ∘ Equiv.Perm.extendDomain σ emb) j.succ -
          (p ∘ Equiv.Perm.extendDomain σ emb) 0) =
        (Matrix.gram ℝ (fun j : Fin m ↦ p j.succ - p 0)).submatrix σ σ := by
      ext i j
      simp [Function.comp_apply, h0, hsucc]
    rw [edgeGram, edgeGram, hmat, Matrix.det_submatrix_equiv_self]
  have hswap0 : ∀ (p : Fin (m + 1) → EuclideanSpace ℝ (Fin n)) (r : Fin m),
      edgeGram (p ∘ Equiv.swap 0 r.succ) = edgeGram p := by
    intro p r
    let v : Fin m → EuclideanSpace ℝ (Fin n) := fun j ↦ p j.succ - p 0
    let v' : Fin m → EuclideanSpace ℝ (Fin n) :=
      fun j ↦ (p ∘ Equiv.swap 0 r.succ) j.succ - (p ∘ Equiv.swap 0 r.succ) 0
    let A : Matrix (Fin m) (Fin m) ℝ :=
      Matrix.of fun i j ↦ (if i = r then 0 else if i = j then 1 else 0) - (if j = r then 1 else 0)
    have hv'_eq : ∀ i : Fin m, v' i = ∑ j : Fin m, A i j • v j := by
      intro i
      dsimp [v', v, A]
      simp_rw [sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul]
      by_cases hir : i = r
      · subst hir
        simp only [Equiv.swap_apply_right, Equiv.swap_apply_left, ↓reduceIte,
          Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, zero_sub, neg_sub]
      · have hne_succ : i.succ ≠ r.succ := (Fin.succ_injective m).ne hir
        have hi0 : i.succ ≠ 0 := Fin.succ_ne_zero i
        simp only [hir, ↓reduceIte, Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne hi0 hne_succ, Finset.sum_ite_eq, Finset.sum_ite_eq',
          Finset.mem_univ]
        abel
    have hgram_eq : Matrix.gram ℝ v' = A * Matrix.gram ℝ v * Aᵀ := by
      ext i j
      calc
        Matrix.gram ℝ v' i j = ⟪∑ a : Fin m, A i a • v a, ∑ b : Fin m, A j b • v b⟫ := by
          rw [Matrix.gram_apply, hv'_eq i, hv'_eq j]
        _ = ∑ a : Fin m, ∑ b : Fin m, A i a * (A j b * ⟪v a, v b⟫) := by
          simp_rw [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
        _ = ∑ b : Fin m, ∑ a : Fin m, A i a * (A j b * ⟪v a, v b⟫) := Finset.sum_comm
        _ = ∑ b : Fin m, (∑ a : Fin m, A i a * ⟪v a, v b⟫) * A j b := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ ↦ by ring
        _ = (A * Matrix.gram ℝ v * Aᵀ) i j := by
          simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.gram_apply]
    have hA_sq : A * A = 1 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply]
      dsimp [A]
      by_cases hir : i = r
      · subst hir
        simp only [↓reduceIte, zero_sub, neg_mul, Finset.sum_neg_distrib]
        rw [Finset.sum_eq_single i]
        · by_cases hji : j = i
          · subst hji; simp
          · have hij : i ≠ j := Ne.symm hji
            simp [hji, hij]
        · intro b _ hbi
          simp [hbi]
        · intro h; exact absurd (Finset.mem_univ i) h
      · simp only [hir, ↓reduceIte]
        have hterm (b : Fin m) :
            ((if i = b then (1 : ℝ) else 0) - if b = r then 1 else 0) *
              ((if b = r then 0 else if b = j then 1 else 0) - if j = r then 1 else 0) =
            (if i = b then (if b = r then 0 else if b = j then 1 else 0) -
              (if j = r then 1 else 0) else 0) -
              (if b = r then -(if j = r then (1 : ℝ) else 0) else 0) := by
          by_cases hbr : b = r
          · subst hbr
            by_cases hjr : j = b <;> simp [hir, hjr]
          · by_cases hib : i = b <;> simp [hbr, hib]
        simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte, hir]
        by_cases hjr : j = r
        · subst hjr; simp [hir]
        · simp [hjr]
    have hAdet2 : A.det ^ 2 = 1 := by
      calc
        A.det ^ 2 = A.det * A.det := sq A.det
        _ = (A * A).det := (Matrix.det_mul A A).symm
        _ = 1 := by rw [hA_sq, Matrix.det_one]
    change (Matrix.gram ℝ v').det = (Matrix.gram ℝ v).det
    rw [hgram_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    calc
      A.det * (Matrix.gram ℝ v).det * A.det = A.det ^ 2 * (Matrix.gram ℝ v).det := by ring
      _ = (Matrix.gram ℝ v).det := by rw [hAdet2, one_mul]
  by_cases he0 : e 0 = 0
  · let σ : Fin m ≃ Fin m :=
      { toFun := fun j ↦ (e j.succ).pred (by
          intro h
          exact Fin.succ_ne_zero j (e.injective (h.trans he0.symm)))
        invFun := fun j ↦ (e.symm j.succ).pred (by
          intro h
          have := congrArg e h
          rw [e.apply_symm_apply, he0] at this
          exact Fin.succ_ne_zero j this)
        left_inv := fun j ↦ by simp
        right_inv := fun j ↦ by simp }
    have he_eq : e = Equiv.Perm.extendDomain σ emb := by
      apply Equiv.ext
      intro x
      refine Fin.cases ?_ (fun j ↦ ?_) x
      · rw [he0]
        symm
        apply Equiv.Perm.extendDomain_apply_not_subtype
        rintro ⟨b, hb⟩
        exact Fin.succ_ne_zero b hb
      · symm
        have hj := Equiv.Perm.extendDomain_apply_image σ emb j
        have hemb : (emb j : Fin (m + 1)) = j.succ := rfl
        have hemb' : (emb (σ j) : Fin (m + 1)) = (σ j).succ := rfl
        rw [hemb, hemb'] at hj
        rw [hj]
        dsimp [σ]
        exact Fin.succ_pred _ _
    rw [he_eq]
    exact hfix0 q σ
  · let r : Fin m := (e 0).pred he0
    have hr : r.succ = e 0 := Fin.succ_pred (e 0) he0
    let e' : Fin (m + 1) ≃ Fin (m + 1) := e.trans (Equiv.swap 0 r.succ)
    have he'0 : e' 0 = 0 := by simp [e', hr]
    let σ : Fin m ≃ Fin m :=
      { toFun := fun j ↦ (e' j.succ).pred (by
          intro h
          exact Fin.succ_ne_zero j (e'.injective (h.trans he'0.symm)))
        invFun := fun j ↦ (e'.symm j.succ).pred (by
          intro h
          have := congrArg e' h
          rw [e'.apply_symm_apply, he'0] at this
          exact Fin.succ_ne_zero j this)
        left_inv := fun j ↦ by simp
        right_inv := fun j ↦ by simp }
    have he'_eq : e' = Equiv.Perm.extendDomain σ emb := by
      apply Equiv.ext
      intro x
      refine Fin.cases ?_ (fun j ↦ ?_) x
      · rw [he'0]
        symm
        apply Equiv.Perm.extendDomain_apply_not_subtype
        rintro ⟨b, hb⟩
        exact Fin.succ_ne_zero b hb
      · symm
        have hj := Equiv.Perm.extendDomain_apply_image σ emb j
        have hemb : (emb j : Fin (m + 1)) = j.succ := rfl
        have hemb' : (emb (σ j) : Fin (m + 1)) = (σ j).succ := rfl
        rw [hemb, hemb'] at hj
        rw [hj]
        dsimp [σ]
        exact Fin.succ_pred _ _
    have hcomp : q ∘ e = (q ∘ Equiv.swap 0 r.succ) ∘ e' := by
      ext x
      simp [e', Function.comp_apply]
    rw [hcomp, he'_eq, hfix0, hswap0]

/-- For a $k$-simplex $s$ ($k \ge 1$) in $\mathbb{R}^n$, vertex index $i_0$, and any point
$c_0 \in \mathrm{aff}(F_{i_0})$ on the affine span of the opposite facet with direction subspace
$U = \mathrm{dir}(\mathrm{aff}(F_{i_0}))$, the orthogonal projection norm
$\|\pi_{U^\perp}(p_{i_0} - c_0)\|$ equals the altitude height $s.\mathrm{height}\,i_0$. -/
theorem norm_starProjection_orthogonal_faceOpposite_eq_height [NeZero k]
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) k) (i₀ : Fin (k + 1))
    {c₀ : EuclideanSpace ℝ (Fin n)}
    (hc₀ : c₀ ∈ affineSpan ℝ (Set.range (s.faceOpposite i₀).points)) :
    ‖(affineSpan ℝ (Set.range (s.faceOpposite i₀).points)).directionᗮ.starProjection
        (s.points i₀ - c₀)‖ = s.height i₀ := by
  let S := affineSpan ℝ (Set.range (s.faceOpposite i₀).points)
  let q₀ := s.altitudeFoot i₀
  have hq₀_mem : q₀ ∈ S := s.altitudeFoot_mem_affineSpan_faceOpposite i₀
  have hdir_eq : S.direction = vectorSpan ℝ (s.points '' {i₀}ᶜ) := by
    rw [direction_affineSpan, s.range_faceOpposite_points]
  have hq₀_orth : s.points i₀ - q₀ ∈ S.directionᗮ := by
    rw [hdir_eq, Submodule.mem_orthogonal']
    let disp : {j : Fin (k + 1) // j ≠ i₀} → EuclideanSpace ℝ (Fin n) :=
      fun j ↦ s.points j.1 - q₀
    have hspan : vectorSpan ℝ (s.points '' {i₀}ᶜ) =
        Submodule.span ℝ (disp '' Set.univ) := by
      have hq₀_im : q₀ ∈ affineSpan ℝ (s.points '' {i₀}ᶜ) :=
        s.altitudeFoot_mem_affineSpan_image_compl i₀
      refine le_antisymm ?_ ?_
      · rw [vectorSpan_def, Submodule.span_le]
        rintro _ ⟨p₁, ⟨j₁, hj₁, rfl⟩, p₂, ⟨j₂, hj₂, rfl⟩, rfl⟩
        have h1 : disp ⟨j₁, hj₁⟩ ∈ Submodule.span ℝ (disp '' Set.univ) :=
          Submodule.subset_span ⟨⟨j₁, hj₁⟩, Set.mem_univ _, rfl⟩
        have h2 : disp ⟨j₂, hj₂⟩ ∈ Submodule.span ℝ (disp '' Set.univ) :=
          Submodule.subset_span ⟨⟨j₂, hj₂⟩, Set.mem_univ _, rfl⟩
        simpa [disp, vsub_eq_sub] using Submodule.sub_mem _ h1 h2
      · rw [Submodule.span_le]
        rintro _ ⟨⟨j, hj⟩, -, rfl⟩
        rw [← direction_affineSpan]
        exact AffineSubspace.vsub_mem_direction
          (subset_affineSpan ℝ _ ⟨j, hj, rfl⟩) hq₀_im
    intro u hu
    rw [hspan] at hu
    refine Submodule.span_induction (p := fun u _ ↦ ⟪s.points i₀ - q₀, u⟫ = 0) ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
      (fun a x _ hx ↦ by rw [real_inner_smul_right, hx, mul_zero]) hu
    rintro _ ⟨⟨j, hj⟩, -, rfl⟩
    rw [real_inner_comm]
    simpa [disp, q₀, vsub_eq_sub] using
      s.inner_vsub_altitudeFoot_vsub_altitudeFoot_eq_zero (Ne.symm hj)
  have hqc_mem : q₀ - c₀ ∈ S.direction := AffineSubspace.vsub_mem_direction hq₀_mem hc₀
  have hproj_eq : S.directionᗮ.starProjection (s.points i₀ - c₀) = s.points i₀ - q₀ := by
    rw [Submodule.starProjection_orthogonal_val]
    have hst : S.direction.starProjection (s.points i₀ - c₀) = q₀ - c₀ :=
      Submodule.eq_starProjection_of_mem_orthogonal hqc_mem
        (by simpa [sub_sub_sub_cancel_right] using hq₀_orth)
    rw [hst]
    abel
  rw [hproj_eq, ← dist_eq_norm, Affine.Simplex.height]

/-- **Gram-determinant base-height formula for vertex replacement**: for a $k$-simplex $s$
($k \ge 1$) in $\mathbb{R}^n$, vertex index $i_0$, base point $c_0 \in \mathrm{aff}(F_{i_0})$, and
replacement point $x \in \mathbb{R}^n$, the edge-vector Gram determinant of
`Function.update s.points i₀ x` equals
`((k - 1)! * (s.faceOpposite i₀).volume) ^ 2 * ‖Uᗮ.starProjection (x - c₀)‖ ^ 2`, where
$U = \mathrm{dir}(\mathrm{aff}(F_{i_0}))$. -/
theorem det_gram_update_eq_volume_sq_mul_norm_sq [NeZero k]
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) k) (i₀ : Fin (k + 1))
    {c₀ : EuclideanSpace ℝ (Fin n)}
    (hc₀ : c₀ ∈ affineSpan ℝ (Set.range (s.faceOpposite i₀).points))
    (x : EuclideanSpace ℝ (Fin n)) :
    (Matrix.gram ℝ (fun j : Fin k ↦
      Function.update s.points i₀ x j.succ - Function.update s.points i₀ x 0)).det =
      (((k - 1).factorial : ℝ) * (s.faceOpposite i₀).volume) ^ 2 *
        ‖(affineSpan ℝ (Set.range (s.faceOpposite i₀).points)).directionᗮ.starProjection
          (x - c₀)‖ ^ 2 := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne k)
  change edgeGram (Function.update s.points i₀ x) = _
  let σ : Fin (m + 2) ≃ Fin (m + 2) := Equiv.swap i₀ (Fin.last (m + 1))
  let s' : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) (m + 1) := s.reindex σ
  have hs'_pts : s'.points = s.points ∘ σ := by
    ext j; simp [s', σ]
  have hupd_comp : Function.update s.points i₀ x ∘ σ =
      Function.update s'.points (Fin.last (m + 1)) x := by
    ext j
    simp only [Function.comp_apply, hs'_pts]
    by_cases hj : j = Fin.last (m + 1)
    · subst hj
      simp [σ]
    · have hσj : σ j ≠ i₀ := by
        intro h
        apply hj
        simpa [σ] using congrArg σ h
      simp [hj, hσj]
  rw [← edgeGram_reindex (Function.update s.points i₀ x) σ, hupd_comp]
  let f' : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) m := s'.faceOpposite (Fin.last (m + 1))
  have hf'_range : Set.range f'.points = Set.range (s.faceOpposite i₀).points := by
    rw [s'.range_faceOpposite_points, s.range_faceOpposite_points, hs'_pts, Set.image_comp]
    congr 1
    ext j
    simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨a, ha, rfl⟩
      intro h
      exact ha (by simpa [σ] using congrArg σ h)
    · intro hji
      refine ⟨σ j, ?_, by simp [σ]⟩
      intro h
      exact hji (by simpa [σ] using congrArg σ h)
  have hf'_vol : f'.volume = (s.faceOpposite i₀).volume := by
    have hinj :
        ∀ j : Fin (m + 1), ∃ a : Fin (m + 1), (s.faceOpposite i₀).points a = f'.points j := by
      intro j
      have hmem : f'.points j ∈ Set.range (s.faceOpposite i₀).points := by
        rw [← hf'_range]
        exact Set.mem_range_self j
      exact hmem
    choose g hg using hinj
    have hg_inj : Function.Injective g := fun j₁ j₂ h ↦
      f'.independent.injective (by rw [← hg j₁, ← hg j₂, h])
    let e_face : Fin (m + 1) ≃ Fin (m + 1) := Equiv.ofBijective g
      ⟨hg_inj, Finite.injective_iff_surjective.mp hg_inj⟩
    have hf'_re : f' = (s.faceOpposite i₀).reindex e_face.symm := by
      apply Affine.Simplex.ext
      intro j
      change f'.points j = (s.faceOpposite i₀).points (e_face j)
      exact (hg j).symm
    rw [hf'_re, Affine.Simplex.volume_reindex]
  have hf'_pts (j : Fin (m + 1)) : f'.points j = s'.points j.castSucc := by
    simp [f', Affine.Simplex.faceOpposite_point_eq_point_succAbove, Fin.succAbove_last]
  set U := (affineSpan ℝ (Set.range (s.faceOpposite i₀).points)).direction
  have hU_eq : U = vectorSpan ℝ (Set.range f'.points) := by
    change (affineSpan ℝ (Set.range (s.faceOpposite i₀).points)).direction = _
    rw [direction_affineSpan, hf'_range]
  have h0_ne : (0 : Fin (m + 2)) ≠ Fin.last (m + 1) := by
    simp [Fin.ext_iff]
  have hq0 : Function.update s'.points (Fin.last (m + 1)) x 0 = f'.points 0 := by
    rw [Function.update_of_ne h0_ne, hf'_pts 0, Fin.castSucc_zero]
  let v : Fin (m + 1) → EuclideanSpace ℝ (Fin n) := fun j ↦
    Function.update s'.points (Fin.last (m + 1)) x j.succ -
      Function.update s'.points (Fin.last (m + 1)) x 0
  have hv_cast (j : Fin m) : v j.castSucc = f'.points j.succ - f'.points 0 := by
    have hcs : j.castSucc.succ = j.succ.castSucc := by
      ext; simp
    have hne : j.castSucc.succ ≠ Fin.last (m + 1) := by
      rw [hcs]
      exact Fin.castSucc_ne_last j.succ
    dsimp only [v]
    rw [Function.update_of_ne hne, hq0, hcs, ← hf'_pts j.succ]
  have hv_last : v (Fin.last m) = x - f'.points 0 := by
    have hlast : (Fin.last m).succ = Fin.last (m + 1) := Fin.succ_last m
    dsimp only [v]
    rw [hlast, Function.update_self, hq0]
  have hspan_edges : Submodule.span ℝ (Set.range (fun j : Fin m ↦ v j.castSucc)) = U := by
    rw [hU_eq]
    simpa [hv_cast, vsub_eq_sub] using f'.span_edgeVecs_eq_vectorSpan
  set z : EuclideanSpace ℝ (Fin n) := Uᗮ.starProjection (x - f'.points 0)
  let w : EuclideanSpace ℝ (Fin n) := U.starProjection (x - f'.points 0)
  have hw_mem : w ∈ Submodule.span ℝ (Set.range (fun j : Fin m ↦ v j.castSucc)) := by
    rw [hspan_edges]
    exact U.starProjection_apply_mem _
  obtain ⟨α, hα⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hw_mem
  have hv_last_decomp : v (Fin.last m) = ∑ j : Fin m, α j • v j.castSucc + z := by
    rw [hv_last, hα]
    dsimp [w]
    change x - f'.points 0 = U.starProjection (x - f'.points 0) +
      Uᗮ.starProjection (x - f'.points 0)
    rw [Submodule.starProjection_orthogonal_val]
    abel
  have hz_mem_orth : z ∈ Uᗮ := Uᗮ.starProjection_apply_mem (x - f'.points 0)
  have hz_orth (j : Fin m) : ⟪z, v j.castSucc⟫ = 0 := by
    have hmemU : v j.castSucc ∈ U := by
      rw [← hspan_edges]
      exact Submodule.subset_span ⟨j, rfl⟩
    exact U.inner_left_of_mem_orthogonal hmemU hz_mem_orth
  let L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    Matrix.of fun a b ↦
      (if a = b then 1 else 0) - Fin.lastCases (Fin.lastCases 0 α b) (fun _ ↦ 0) a
  have hL_tri : L.IsLowerTriangular := by
    intro a b hab
    have hlt : a < b := hab
    have hne : a ≠ b := ne_of_lt hlt
    simp only [L, Matrix.of_apply, hne, ↓reduceIte, zero_sub, neg_eq_zero]
    revert hlt
    refine Fin.lastCases ?_ (fun _ _ ↦ by simp only [Fin.lastCases_castSucc]) a
    intro hlt
    exact absurd hlt (not_lt.mpr (Fin.le_last b))
  have hL_det : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L hL_tri]
    refine Finset.prod_eq_one fun a _ ↦ ?_
    simp only [L, Matrix.of_apply, ↓reduceIte]
    refine Fin.lastCases (by simp only [Fin.lastCases_last, sub_zero])
      (fun _ ↦ by simp only [Fin.lastCases_castSucc, sub_zero]) a
  have hL_mul (u : Fin (m + 1) → ℝ) :
      (∀ j : Fin m, ∑ b, L j.castSucc b * u b = u j.castSucc) ∧
      (∑ b, L (Fin.last m) b * u b = u (Fin.last m) - ∑ j : Fin m, α j * u j.castSucc) := by
    refine ⟨fun j ↦ by simp [L], ?_⟩
    rw [Fin.sum_univ_castSucc]
    simp only [L, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc, ↓reduceIte,
      sub_zero, one_mul, (Fin.castSucc_ne_last _).symm, zero_sub, neg_mul, Finset.sum_neg_distrib]
    ring
  let G := Matrix.gram ℝ v
  let M := L * G * Lᵀ
  have hM_det : M.det = G.det := by
    simp [M, Matrix.det_mul, Matrix.det_transpose, hL_det]
  have hLG_cast (j : Fin m) (b : Fin (m + 1)) : (L * G) j.castSucc b = G j.castSucc b := by
    simpa [Matrix.mul_apply] using (hL_mul (fun r ↦ G r b)).1 j
  have hLG_last (b : Fin (m + 1)) : (L * G) (Fin.last m) b = ⟪z, v b⟫ := by
    have h1 : (L * G) (Fin.last m) b =
        G (Fin.last m) b - ∑ j : Fin m, α j * G j.castSucc b := by
      simpa [Matrix.mul_apply] using (hL_mul (fun r ↦ G r b)).2
    rw [h1]
    simp only [G, Matrix.gram_apply, hv_last_decomp, inner_add_left, sum_inner,
      real_inner_smul_left]
    ring
  have hM_apply (a b : Fin (m + 1)) : M a b = ∑ p, L b p * (L * G) a p := by
    simp only [M, Matrix.mul_apply, Matrix.transpose_apply, mul_comm]
  let e_blk : Fin m ⊕ Fin 1 ≃ Fin (m + 1) :=
    { toFun := Sum.elim Fin.castSucc (fun _ ↦ Fin.last m)
      invFun := Fin.lastCases (Sum.inr 0) Sum.inl
      left_inv := fun y ↦ by
        rcases y with j | a
        · simp
        · fin_cases a; simp
      right_inv := fun y ↦ by
        refine Fin.lastCases ?_ (fun j ↦ ?_) y <;> simp }
  have hM_sub : M.submatrix e_blk e_blk =
      Matrix.fromBlocks (Matrix.gram ℝ (fun j : Fin m ↦ f'.points j.succ -ᵥ f'.points 0))
        0 0 (Matrix.of fun _ _ ↦ ‖z‖ ^ 2) := by
    ext y₁ y₂
    rcases y₁ with i | a <;> rcases y₂ with j | b
    · change M i.castSucc j.castSucc = ⟪f'.points i.succ -ᵥ f'.points 0,
        f'.points j.succ -ᵥ f'.points 0⟫
      rw [hM_apply, (hL_mul _).1, hLG_cast]
      simp [G, hv_cast, vsub_eq_sub]
    · fin_cases b
      change M i.castSucc (Fin.last m) = 0
      rw [hM_apply, (hL_mul _).2]
      simp_rw [hLG_cast, G, Matrix.gram_apply, hv_last_decomp, inner_add_right, inner_sum,
        real_inner_smul_right]
      have hvz : ⟪v i.castSucc, z⟫ = 0 := by
        rw [real_inner_comm]
        exact hz_orth i
      rw [hvz]
      ring
    · fin_cases a
      change M (Fin.last m) j.castSucc = 0
      rw [hM_apply, (hL_mul _).1, hLG_last, hz_orth]
    · fin_cases a; fin_cases b
      change M (Fin.last m) (Fin.last m) = ‖z‖ ^ 2
      rw [hM_apply, (hL_mul _).2]
      simp_rw [hLG_last, hz_orth, mul_zero, Finset.sum_const_zero, sub_zero, hv_last_decomp,
        inner_add_right, inner_sum, real_inner_smul_right, hz_orth, mul_zero,
        Finset.sum_const_zero, zero_add, real_inner_self_eq_norm_sq]
  have hG_det : G.det =
      (Matrix.gram ℝ (fun j : Fin m ↦ f'.points j.succ -ᵥ f'.points 0)).det * ‖z‖ ^ 2 := by
    rw [← hM_det, ← Matrix.det_submatrix_equiv_self e_blk M, hM_sub,
      Matrix.det_fromBlocks_zero₁₂, Matrix.det_unique (Matrix.of fun (_ _ : Fin 1) ↦ ‖z‖ ^ 2)]
    simp
  have hz_c0 : z = Uᗮ.starProjection (x - c₀) := by
    have hf0_mem : f'.points 0 ∈ affineSpan ℝ (Set.range (s.faceOpposite i₀).points) := by
      rw [← hf'_range]
      exact subset_affineSpan ℝ _ ⟨0, rfl⟩
    have hdiff_U : c₀ - f'.points 0 ∈ U :=
      AffineSubspace.vsub_mem_direction hc₀ hf0_mem
    have hproj0 : Uᗮ.starProjection (c₀ - f'.points 0) = 0 := by
      rw [Submodule.starProjection_orthogonal_val,
        Submodule.starProjection_eq_self_iff.mpr hdiff_U, sub_self]
    have hsplit : x - f'.points 0 = (x - c₀) + (c₀ - f'.points 0) := by abel
    change Uᗮ.starProjection (x - f'.points 0) = Uᗮ.starProjection (x - c₀)
    rw [hsplit, map_add, hproj0, add_zero]
  rw [show edgeGram (Function.update s'.points (Fin.last (m + 1)) x) = G.det from rfl, hG_det,
    f'.det_gram_eq_factorial_mul_volume_sq, hf'_vol, hz_c0]
  rfl

end GramAndHeight

end Affine.Simplex

/-! ### The Perel'man–Pukhov Inequality -/

namespace ConvexBody

section PerelmanPukhov

variable {n : ℕ}

/-- **Perel'man–Pukhov Inequality (multiplicative form)**: for every convex body
$P \subseteq \mathbb{R}^n$ and integer $k$ with $1 \le k \le n$,
`Set.externalRadius (P : Set _) k ≤ (k + 1 : ℝ) * Set.internalRadius (P : Set _) k`. -/
theorem perelman_pukhov_le (P : ConvexBody (EuclideanSpace ℝ (Fin n))) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    Set.externalRadius (P : Set (EuclideanSpace ℝ (Fin n))) k ≤
      (k + 1 : ℝ) * Set.internalRadius (P : Set (EuclideanSpace ℝ (Fin n))) k := by
  have : NeZero k := ⟨by omega⟩
  let Kprod : Set (Fin (k + 1) → EuclideanSpace ℝ (Fin n)) :=
    Set.univ.pi fun _ ↦ (P : Set (EuclideanSpace ℝ (Fin n)))
  have hK_comp : IsCompact Kprod := isCompact_univ_pi fun _ ↦ P.isCompact
  obtain ⟨c₀_init, hc₀_init⟩ := P.nonempty
  have hK_ne : Kprod.Nonempty := ⟨fun _ ↦ c₀_init, fun _ _ ↦ hc₀_init⟩
  let Φ : (Fin (k + 1) → EuclideanSpace ℝ (Fin n)) → ℝ :=
    fun q ↦ (Matrix.gram ℝ (fun j : Fin k ↦ q j.succ - q 0)).det
  have hΦ_cont : Continuous Φ := Affine.Simplex.continuous_edgeGram
  obtain ⟨p, hpK, hp_max⟩ := hK_comp.exists_isMaxOn hK_ne hΦ_cont.continuousOn
  have hpP : ∀ i : Fin (k + 1), p i ∈ (P : Set (EuclideanSpace ℝ (Fin n))) :=
    fun i ↦ hpK i (Set.mem_univ i)
  have hΦ_nonneg : 0 ≤ Φ p := Affine.Simplex.edgeGram_nonneg p
  rcases hΦ_nonneg.eq_or_lt with hΦ0 | hΦ_pos
  · -- Case 1: max Gram determinant is 0; `P` lies in a `(k - 1)`-dimensional affine subspace
    let P₀ : Set (EuclideanSpace ℝ (Fin n)) := (fun x ↦ x - c₀_init) '' (P : Set _)
    let U : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ P₀
    have hU_le : Module.finrank ℝ U ≤ k - 1 := by
      by_contra! hlt
      have hk_le : k ≤ Module.finrank ℝ U := by omega
      obtain ⟨f_b, hf_mem, -, hf_li⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ P₀
      let g_sub : Fin k → Fin (Module.finrank ℝ (Submodule.span ℝ P₀)) := Fin.castLE hk_le
      have hv_mem : ∀ j : Fin k, f_b (g_sub j) ∈ P₀ := fun j ↦ hf_mem (g_sub j)
      choose q_succ hq_succP hq_eq using hv_mem
      let q : Fin (k + 1) → EuclideanSpace ℝ (Fin n) := Fin.cases c₀_init q_succ
      have hq_mem : q ∈ Kprod := by
        intro i _
        refine Fin.cases hc₀_init (fun j ↦ hq_succP j) i
      have hv_li : LinearIndependent ℝ (fun j : Fin k ↦ q j.succ - q 0) := by
        have hfun : (fun j : Fin k ↦ q j.succ - q 0) = fun j : Fin k ↦ f_b (g_sub j) := by
          ext j; simp [q, hq_eq j]
        rw [hfun]
        exact hf_li.comp g_sub (Fin.castLE_injective hk_le)
      have hΦq_pos : 0 < Φ q :=
        (Matrix.posDef_gram_of_linearIndependent hv_li).det_pos
      have hΦq_le : Φ q ≤ Φ p := hp_max hq_mem
      linarith
    obtain ⟨W, hUW, hW_fin⟩ :=
      U.exists_ge_and_finrank_eq hU_le (by rw [finrank_euclideanSpace_fin]; omega)
    have hR0 : Set.externalRadius (P : Set (EuclideanSpace ℝ (Fin n))) k ≤ 0 := by
      refine Set.externalRadius_le_of_exists le_rfl c₀_init W hW_fin fun x hx ↦ ?_
      have hxW : x - c₀_init ∈ W := hUW (Submodule.subset_span ⟨x, hx, rfl⟩)
      rw [Submodule.starProjection_orthogonal_val,
        Submodule.starProjection_eq_self_iff.mpr hxW, sub_self, norm_zero]
    exact hR0.trans (mul_nonneg (by positivity) (Set.internalRadius_nonneg _ k))
  · -- Case 2: max Gram determinant > 0; `p` forms a nondegenerate `k`-simplex `s` in `P`
    have hli : LinearIndependent ℝ (fun j : Fin k ↦ p j.succ - p 0) :=
      Matrix.linearIndependent_of_det_gram_ne_zero hΦ_pos.ne'
    let s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) k :=
      Affine.Simplex.ofLinearIndependentSubZero p hli
    have hs_pts : s.points = p := rfl
    obtain ⟨i₀, -, hi₀_min⟩ := Finset.exists_min_image Finset.univ (fun i ↦ s.height i)
      Finset.univ_nonempty
    have hi₀_pos : 0 < s.height i₀ := s.height_pos i₀
    have hsum_inv_pos : 0 < ∑ i : Fin (k + 1), (s.height i)⁻¹ :=
      Finset.sum_pos (fun i _ ↦ inv_pos.mpr (s.height_pos i)) Finset.univ_nonempty
    have hinr_eq : s.inradius = (∑ i : Fin (k + 1), (s.height i)⁻¹)⁻¹ := by
      rw [s.inradius_eq_abs_inv_sum]
      simp_rw [Affine.Simplex.excenterWeightsUnnorm_empty_apply]
      rw [abs_of_pos (inv_pos.mpr hsum_inv_pos)]
    have hsum_le : ∑ i : Fin (k + 1), (s.height i)⁻¹ ≤ (k + 1 : ℝ) * (s.height i₀)⁻¹ := by
      calc
        ∑ i : Fin (k + 1), (s.height i)⁻¹
          ≤ ∑ _i : Fin (k + 1), (s.height i₀)⁻¹ :=
            Finset.sum_le_sum fun i _ ↦ inv_anti₀ hi₀_pos (hi₀_min i (Finset.mem_univ i))
        _ = (k + 1 : ℝ) * (s.height i₀)⁻¹ := by
            simp [Finset.sum_const, nsmul_eq_mul]
    have hheight_le_inr : s.height i₀ ≤ (k + 1 : ℝ) * s.inradius := by
      rw [hinr_eq, ← div_eq_mul_inv, le_div_iff₀ hsum_inv_pos]
      calc
        s.height i₀ * ∑ i : Fin (k + 1), (s.height i)⁻¹
          ≤ s.height i₀ * ((k + 1 : ℝ) * (s.height i₀)⁻¹) :=
            mul_le_mul_of_nonneg_left hsum_le hi₀_pos.le
        _ = (k + 1 : ℝ) := by field_simp [hi₀_pos.ne']
    have hinr_le_rk : s.inradius ≤ Set.internalRadius (P : Set (EuclideanSpace ℝ (Fin n))) k :=
      Set.inradius_le_internalRadius (P := (P : Set (EuclideanSpace ℝ (Fin n))))
        P.isBounded P.convex s (fun i ↦ hpP i)
    let c₀ : EuclideanSpace ℝ (Fin n) := (s.faceOpposite i₀).points 0
    have hc₀_mem : c₀ ∈ affineSpan ℝ (Set.range (s.faceOpposite i₀).points) :=
      subset_affineSpan ℝ _ ⟨0, rfl⟩
    let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
      (affineSpan ℝ (Set.range (s.faceOpposite i₀).points)).direction
    have hW_fin : Module.finrank ℝ W = k - 1 := by
      change Module.finrank ℝ (affineSpan ℝ (Set.range (s.faceOpposite i₀).points)).direction =
        k - 1
      rw [direction_affineSpan,
        (s.faceOpposite i₀).independent.finrank_vectorSpan (Fintype.card_fin (k - 1 + 1))]
    have hcoeff_pos : 0 < (((k - 1).factorial : ℝ) * (s.faceOpposite i₀).volume) ^ 2 := by
      have hfac : (0 : ℝ) < (k - 1).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hvol : 0 < (s.faceOpposite i₀).volume := (s.faceOpposite i₀).volume_pos
      positivity
    have hproj_le : ∀ x ∈ (P : Set (EuclideanSpace ℝ (Fin n))),
        ‖Wᗮ.starProjection (x - c₀)‖ ≤ s.height i₀ := by
      intro x hx
      classical
      have hupd_mem : Function.update s.points i₀ x ∈ Kprod := by
        intro j _
        by_cases hj : j = i₀
        · subst hj; simpa using hx
        · simpa [hj, hs_pts] using hpP j
      have hΦ_le : Φ (Function.update s.points i₀ x) ≤ Φ s.points := hp_max hupd_mem
      have hlhs : Φ (Function.update s.points i₀ x) =
          (((k - 1).factorial : ℝ) * (s.faceOpposite i₀).volume) ^ 2 *
            ‖Wᗮ.starProjection (x - c₀)‖ ^ 2 :=
        s.det_gram_update_eq_volume_sq_mul_norm_sq i₀ hc₀_mem x
      have hrhs : Φ s.points =
          (((k - 1).factorial : ℝ) * (s.faceOpposite i₀).volume) ^ 2 * s.height i₀ ^ 2 := by
        have hself := s.det_gram_update_eq_volume_sq_mul_norm_sq i₀ hc₀_mem (s.points i₀)
        rw [Function.update_eq_self,
          s.norm_starProjection_orthogonal_faceOpposite_eq_height i₀ hc₀_mem] at hself
        exact hself
      rw [hlhs, hrhs] at hΦ_le
      have hsq_le : ‖Wᗮ.starProjection (x - c₀)‖ ^ 2 ≤ s.height i₀ ^ 2 :=
        le_of_mul_le_mul_left hΦ_le hcoeff_pos
      nlinarith [norm_nonneg (Wᗮ.starProjection (x - c₀)), hi₀_pos]
    have hRk_le : Set.externalRadius (P : Set (EuclideanSpace ℝ (Fin n))) k ≤ s.height i₀ :=
      Set.externalRadius_le_of_exists hi₀_pos.le c₀ W hW_fin hproj_le
    calc
      Set.externalRadius (P : Set (EuclideanSpace ℝ (Fin n))) k ≤ s.height i₀ := hRk_le
      _ ≤ (k + 1 : ℝ) * s.inradius := hheight_le_inr
      _ ≤ (k + 1 : ℝ) * Set.internalRadius (P : Set (EuclideanSpace ℝ (Fin n))) k :=
          mul_le_mul_of_nonneg_left hinr_le_rk (by positivity)

/-- **Perel'man–Pukhov Inequality (ratio form)**: for every convex body $P \subseteq \mathbb{R}^n$
and $1 \le k \le n$ with $0 < \mathrm{internalRadius}\,P\,k$,
`Set.externalRadius (P : Set _) k / Set.internalRadius (P : Set _) k ≤ k + 1`. -/
theorem perelman_pukhov_div_le (P : ConvexBody (EuclideanSpace ℝ (Fin n))) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hr : 0 < Set.internalRadius (P : Set (EuclideanSpace ℝ (Fin n))) k) :
    Set.externalRadius (P : Set (EuclideanSpace ℝ (Fin n))) k /
      Set.internalRadius (P : Set (EuclideanSpace ℝ (Fin n))) k ≤ k + 1 :=
  (div_le_iff₀ hr).mpr (P.perelman_pukhov_le hk1 hkn)

/-- Every convex body $P \subseteq \mathbb{R}^n$ with nonempty interior has strictly positive
internal $k$-radius for all $1 \le k \le n$. -/
theorem internalRadius_pos_of_interior_nonempty (P : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (hint : (interior (P : Set (EuclideanSpace ℝ (Fin n)))).Nonempty) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    0 < Set.internalRadius (P : Set (EuclideanSpace ℝ (Fin n))) k :=
  Set.internalRadius_pos_of_interior_nonempty P.isBounded hint hk1 hkn

/-- **Perel'man–Pukhov Inequality for full-dimensional convex bodies**: if
$P \subseteq \mathbb{R}^n$ is a convex body with nonempty interior and $1 \le k \le n$, then
`Set.externalRadius (P : Set _) k / Set.internalRadius (P : Set _) k ≤ k + 1`. -/
theorem perelman_pukhov_div_le_of_interior_nonempty (P : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (hint : (interior (P : Set (EuclideanSpace ℝ (Fin n)))).Nonempty) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    Set.externalRadius (P : Set (EuclideanSpace ℝ (Fin n))) k /
      Set.internalRadius (P : Set (EuclideanSpace ℝ (Fin n))) k ≤ k + 1 :=
  P.perelman_pukhov_div_le hk1 hkn (P.internalRadius_pos_of_interior_nonempty hint hk1 hkn)

end PerelmanPukhov

end ConvexBody

/-! ### Exact Closed-Ball Evaluations and Planar Witnesses -/

section BallAndPlanarWitnesses

/-- For $1 \le k \le n$ and $r_0 \ge 0$, the internal $k$-radius of the closed Euclidean ball
$\overline{B}(x_0, r_0) \subseteq \mathbb{R}^n$ equals $r_0$. -/
@[simp]
theorem Set.internalRadius_closedBall {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (x₀ : EuclideanSpace ℝ (Fin n)) {r₀ : ℝ} (hr₀ : 0 ≤ r₀) :
    Set.internalRadius (Metric.closedBall x₀ r₀) k = r₀ := by
  refine le_antisymm ?_ ?_
  · rw [Set.internalRadius_def]
    obtain ⟨V₀, hV₀⟩ := exists_finrank_eq_of_le hkn
    have hne : {r : ℝ | 0 ≤ r ∧ ∃ (c : EuclideanSpace ℝ (Fin n))
        (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))),
        Module.finrank ℝ V = k ∧
        (fun v ↦ c + v) '' (Metric.closedBall 0 r ∩ (V : Set _)) ⊆
          Metric.closedBall x₀ r₀}.Nonempty :=
      ⟨0, le_rfl, x₀, V₀, hV₀, by
        rintro _ ⟨v, ⟨hv, -⟩, rfl⟩
        have hv0 : v = 0 := by simpa using hv
        simp [hv0, hr₀]⟩
    refine csSup_le hne fun r ⟨hr, c, V, hV, hsub⟩ ↦ ?_
    have h2 := Set.two_mul_le_diam_of_closedBall_inter_subset Metric.isBounded_closedBall
      hk1 hr hV hsub
    have hdiam : Metric.diam (Metric.closedBall x₀ r₀) ≤ 2 * r₀ := Metric.diam_closedBall hr₀
    linarith
  · obtain ⟨V, hV⟩ := exists_finrank_eq_of_le hkn
    refine Set.le_internalRadius_of_subset Metric.isBounded_closedBall hk1 hr₀ x₀ V hV ?_
    rintro _ ⟨v, ⟨hv_ball, -⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact mem_closedBall_zero_iff.mp hv_ball

/-- For $1 \le k \le n$ and $r_0 \ge 0$, the external $k$-radius of the closed Euclidean ball
$\overline{B}(x_0, r_0) \subseteq \mathbb{R}^n$ equals $r_0$. -/
@[simp]
theorem Set.externalRadius_closedBall {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (x₀ : EuclideanSpace ℝ (Fin n)) {r₀ : ℝ} (hr₀ : 0 ≤ r₀) :
    Set.externalRadius (Metric.closedBall x₀ r₀) k = r₀ := by
  refine le_antisymm ?_ ?_
  · obtain ⟨W, hW⟩ := exists_finrank_eq_of_le (show k - 1 ≤ n by omega)
    refine Set.externalRadius_le_of_exists hr₀ x₀ W hW fun x hx ↦ ?_
    have hxn : ‖x - x₀‖ ≤ r₀ := by rwa [← dist_eq_norm, ← Metric.mem_closedBall]
    exact (Wᗮ.norm_starProjection_apply_le (x - x₀)).trans hxn
  · rw [Set.externalRadius_def]
    obtain ⟨W₀, hW₀⟩ := exists_finrank_eq_of_le (show k - 1 ≤ n by omega)
    have hne : {R : ℝ | 0 ≤ R ∧ ∃ (c : EuclideanSpace ℝ (Fin n))
        (W : Submodule ℝ (EuclideanSpace ℝ (Fin n))),
        Module.finrank ℝ W = k - 1 ∧
        ∀ x ∈ Metric.closedBall x₀ r₀, ‖Wᗮ.starProjection (x - c)‖ ≤ R}.Nonempty :=
      ⟨r₀, hr₀, x₀, W₀, hW₀, fun x hx ↦
        (W₀ᗮ.norm_starProjection_apply_le (x - x₀)).trans
          (by rwa [← dist_eq_norm, ← Metric.mem_closedBall])⟩
    refine le_csInf hne ?_
    rintro R ⟨-, c, W, hW, hproj⟩
    have hsum := W.finrank_add_finrank_orthogonal
    rw [finrank_euclideanSpace_fin, hW] at hsum
    have horth_pos : 0 < Module.finrank ℝ Wᗮ := by omega
    have hnt : Nontrivial Wᗮ := Module.nontrivial_of_finrank_pos horth_pos
    obtain ⟨w₀, hw₀⟩ := exists_ne (0 : Wᗮ)
    have hw_ne : (w₀ : EuclideanSpace ℝ (Fin n)) ≠ 0 := fun h0 ↦ hw₀ (Subtype.ext h0)
    have hw_norm : 0 < ‖(w₀ : EuclideanSpace ℝ (Fin n))‖ := norm_pos_iff.mpr hw_ne
    let u₀ : EuclideanSpace ℝ (Fin n) :=
      ‖(w₀ : EuclideanSpace ℝ (Fin n))‖⁻¹ • (w₀ : EuclideanSpace ℝ (Fin n))
    have hu₀_mem : u₀ ∈ Wᗮ := Wᗮ.smul_mem _ w₀.2
    have hu₀_norm : ‖u₀‖ = 1 := by
      dsimp [u₀]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_norm.le), inv_mul_cancel₀ hw_norm.ne']
    let u : EuclideanSpace ℝ (Fin n) := if 0 ≤ ⟪x₀ - c, u₀⟫ then u₀ else -u₀
    have hu_mem : u ∈ Wᗮ := by
      dsimp [u]
      split_ifs
      · exact hu₀_mem
      · exact Wᗮ.neg_mem hu₀_mem
    have hu_norm : ‖u‖ = 1 := by
      dsimp [u]; split_ifs <;> simp [hu₀_norm]
    have hu_inner : 0 ≤ ⟪x₀ - c, u⟫ := by
      dsimp [u]
      split_ifs with h
      · exact h
      · rw [inner_neg_right]; linarith
    let x : EuclideanSpace ℝ (Fin n) := x₀ + r₀ • u
    have hx_mem : x ∈ Metric.closedBall x₀ r₀ := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hr₀, hu_norm, mul_one]
    have hproj_u : ⟪Wᗮ.starProjection (x - c), u⟫ = ⟪x - c, u⟫ := by
      rw [Submodule.starProjection_orthogonal_val, inner_sub_left]
      have h0 : ⟪W.starProjection (x - c), u⟫ = 0 :=
        W.inner_right_of_mem_orthogonal (W.starProjection_apply_mem _) hu_mem
      linarith
    have hval : r₀ ≤ ⟪x - c, u⟫ := by
      have hsplit : x - c = (x₀ - c) + r₀ • u := by dsimp [x]; abel
      rw [hsplit, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm]
      linarith
    have hcs : ⟪Wᗮ.starProjection (x - c), u⟫ ≤ ‖Wᗮ.starProjection (x - c)‖ := by
      calc
        ⟪Wᗮ.starProjection (x - c), u⟫ ≤ ‖Wᗮ.starProjection (x - c)‖ * ‖u‖ :=
          real_inner_le_norm _ _
        _ = ‖Wᗮ.starProjection (x - c)‖ := by rw [hu_norm, mul_one]
    linarith [hproj x hx_mem]

namespace ConvexBody

/-- Planar benchmark ($k = 1$): the closed unit disk $\overline{B}(0, 1) \subseteq \mathbb{R}^2$ has
internal $1$-radius equal to $1$. -/
theorem internalRadius_unitBall_euclideanFinTwo_one :
    Set.internalRadius
      ((ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 zero_le_one :
        ConvexBody (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) 1 = 1 := by
  simp

/-- Planar benchmark ($k = 1$): the closed unit disk $\overline{B}(0, 1) \subseteq \mathbb{R}^2$ has
external $1$-radius equal to $1$. -/
theorem externalRadius_unitBall_euclideanFinTwo_one :
    Set.externalRadius
      ((ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 zero_le_one :
        ConvexBody (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) 1 = 1 := by
  simp

/-- Planar benchmark ($k = 2$): the closed unit disk $\overline{B}(0, 1) \subseteq \mathbb{R}^2$ has
internal $2$-radius equal to $1$. -/
theorem internalRadius_unitBall_euclideanFinTwo_two :
    Set.internalRadius
      ((ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 zero_le_one :
        ConvexBody (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) 2 = 1 := by
  simp

/-- Planar benchmark ($k = 2$): the closed unit disk $\overline{B}(0, 1) \subseteq \mathbb{R}^2$ has
external $2$-radius equal to $1$. -/
theorem externalRadius_unitBall_euclideanFinTwo_two :
    Set.externalRadius
      ((ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 zero_le_one :
        ConvexBody (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) 2 = 1 := by
  simp

/-- The unit equilateral triangle in $\mathbb{R}^2$ with vertices
$(0, 0), (1, 0), (1/2, \sqrt{3}/2)$, bundled as a `ConvexBody`. -/
noncomputable def equilateralTriangleBody2D : ConvexBody (EuclideanSpace ℝ (Fin 2)) where
  carrier := Affine.Simplex.closedSimplex PaperLib.Affine.Triangle.equilateralTriangle2D
  convex' := Affine.Simplex.convex_closedSimplex PaperLib.Affine.Triangle.equilateralTriangle2D
  isCompact' :=
    Affine.Simplex.isCompact_closedSimplex PaperLib.Affine.Triangle.equilateralTriangle2D
  nonempty' := Affine.Simplex.closedSimplex_nonempty PaperLib.Affine.Triangle.equilateralTriangle2D

/-- Definitional unfolding of `ConvexBody.equilateralTriangleBody2D`. -/
theorem equilateralTriangleBody2D_def :
    equilateralTriangleBody2D =
      ⟨Affine.Simplex.closedSimplex PaperLib.Affine.Triangle.equilateralTriangle2D,
        Affine.Simplex.convex_closedSimplex PaperLib.Affine.Triangle.equilateralTriangle2D,
        Affine.Simplex.isCompact_closedSimplex PaperLib.Affine.Triangle.equilateralTriangle2D,
        Affine.Simplex.closedSimplex_nonempty PaperLib.Affine.Triangle.equilateralTriangle2D⟩ :=
  rfl

/-- Carrier coercion for `ConvexBody.equilateralTriangleBody2D`. -/
@[simp, grind =]
theorem coe_equilateralTriangleBody2D :
    (equilateralTriangleBody2D : Set (EuclideanSpace ℝ (Fin 2))) =
      Affine.Simplex.closedSimplex PaperLib.Affine.Triangle.equilateralTriangle2D :=
  rfl

/-- `ConvexBody.equilateralTriangleBody2D` has nonempty topological interior in $\mathbb{R}^2$. -/
theorem interior_equilateralTriangleBody2D_nonempty :
    (interior (equilateralTriangleBody2D : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty := by
  rw [coe_equilateralTriangleBody2D, ← Affine.Simplex.openSimplex_def]
  exact Affine.Simplex.openSimplex_nonempty PaperLib.Affine.Triangle.equilateralTriangle2D

private lemma inradius_equilateralTriangle2D :
    PaperLib.Affine.Triangle.equilateralTriangle2D.inradius = Real.sqrt 3 / 6 := by
  let t : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 :=
    PaperLib.Affine.Triangle.equilateralTriangle2D
  have heq := PaperLib.Affine.Triangle.equilateral_equilateralTriangle2D
  obtain ⟨l, hl⟩ := heq
  have hl1 : l = 1 := by
    have h01 := hl (0 : Fin 3) 1 (by decide)
    rw [PaperLib.Affine.Triangle.equilateralTriangle2D_points,
      PaperLib.Affine.Triangle.equilateralTriangle2DVertices_zero,
      PaperLib.Affine.Triangle.equilateralTriangle2DVertices_one, EuclideanSpace.dist_eq,
      Fin.sum_univ_two] at h01
    norm_num [Real.dist_eq] at h01
    linarith
  have hdist : ∀ i j : Fin 3, i ≠ j → dist (t.points i) (t.points j) = 1 := fun i j hij ↦
    (hl i j hij).trans hl1
  have hA : ∠ (t.points 0) (t.points 1) (t.points 2) = Real.pi / 3 :=
    Affine.Simplex.Equilateral.angle_eq_pi_div_three ⟨l, hl⟩ (by decide) (by decide) (by decide)
  have hvol : t.volume = Real.sqrt 3 / 4 := by
    rw [Affine.Triangle.volume_eq_mul_sin t (i₁ := 0) (i₂ := 1) (i₃ := 2)
      (by decide) (by decide) (by decide),
      hdist 0 1 (by decide), hdist 1 2 (by decide), hA, Real.sin_pi_div_three]
    ring
  have hface : ∀ j : Fin 3, (t.faceOpposite j).volume = 1 := by
    intro j
    rw [Affine.Simplex.volume_eq_dist]
    have hne : Fin.succAbove j 0 ≠ Fin.succAbove j 1 :=
      (Fin.succAbove_right_injective).ne (by decide)
    simpa [Affine.Simplex.faceOpposite_point_eq_point_succAbove] using hdist _ _ hne
  change t.inradius = Real.sqrt 3 / 6
  rw [t.inradius_eq_mul_volume_div_sum_faceVolume, hvol]
  simp_rw [hface]
  norm_num
  ring

/-- Planar simplex witness ($k = 2$): the unit equilateral triangle in $\mathbb{R}^2$ has internal
$2$-radius $\frac{\sqrt{3}}{6}$. -/
theorem internalRadius_equilateralTriangleBody2D_two :
    Set.internalRadius (equilateralTriangleBody2D : Set (EuclideanSpace ℝ (Fin 2))) 2 =
      Real.sqrt 3 / 6 := by
  let t : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 :=
    PaperLib.Affine.Triangle.equilateralTriangle2D
  have hdir_top : (affineSpan ℝ (Set.range t.points)).direction = ⊤ := by
    rw [direction_affineSpan]
    exact t.independent.vectorSpan_eq_top_of_card_eq_finrank_add_one
      (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])
  have hspan_univ : (affineSpan ℝ (Set.range t.points) : Set (EuclideanSpace ℝ (Fin 2))) =
      Set.univ := by
    ext x
    simp only [Set.mem_univ, iff_true]
    have hmem0 : t.points 0 ∈ affineSpan ℝ (Set.range t.points) := t.mem_affineSpan_range 0
    have hv : x -ᵥ t.points 0 ∈ (affineSpan ℝ (Set.range t.points)).direction := by
      rw [hdir_top]; trivial
    simpa using AffineSubspace.vadd_mem_of_mem_direction hv hmem0
  refine le_antisymm ?_ ?_
  · rw [Set.internalRadius_def]
    have hne : {r : ℝ | 0 ≤ r ∧ ∃ (c : EuclideanSpace ℝ (Fin 2))
        (V : Submodule ℝ (EuclideanSpace ℝ (Fin 2))),
        Module.finrank ℝ V = 2 ∧
        (fun v ↦ c + v) '' (Metric.closedBall 0 r ∩ (V : Set _)) ⊆
          (equilateralTriangleBody2D : Set _)}.Nonempty := by
      refine ⟨0, le_rfl, t.points 0, ⊤, ?_, ?_⟩
      · rw [finrank_top, finrank_euclideanSpace_fin]
      · rintro _ ⟨v, ⟨hv, -⟩, rfl⟩
        have hv0 : v = 0 := by simpa using hv
        dsimp only
        rw [hv0, add_zero, coe_equilateralTriangleBody2D]
        exact t.point_mem_closedSimplex 0
    refine csSup_le hne ?_
    rintro r ⟨-, c, V, hV, hsub⟩
    have hV_top : V = ⊤ := Submodule.eq_top_of_finrank_eq
      (hV.trans (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)
    have hball_sub : Metric.closedBall c r ∩ (affineSpan ℝ (Set.range t.points) : Set _) ⊆
        t.closedInterior := by
      rintro x ⟨hx_ball, -⟩
      rw [← t.closedSimplex_eq_closedInterior, ← coe_equilateralTriangleBody2D]
      refine hsub ⟨x - c, ⟨?_, by simp [hV_top]⟩, add_sub_cancel c x⟩
      rwa [mem_closedBall_zero_iff, ← dist_eq_norm, ← Metric.mem_closedBall]
    have hc_mem : c ∈ affineSpan ℝ (Set.range t.points) := by
      change c ∈ (affineSpan ℝ (Set.range t.points) : Set _)
      rw [hspan_univ]; trivial
    have hle :=
      PaperLib.Affine.Simplex.le_inradius_of_closedBall_inter_subset_closedInterior
        t hc_mem hball_sub
    rwa [inradius_equilateralTriangle2D] at hle
  · rw [coe_equilateralTriangleBody2D, ← inradius_equilateralTriangle2D]
    exact Set.inradius_le_internalRadius
      (P := t.closedSimplex)
      equilateralTriangleBody2D.isBounded
      equilateralTriangleBody2D.convex t t.point_mem_closedSimplex

/-- Planar simplex witness ($k = 2$): the external $2$-radius of the unit equilateral triangle in
$\mathbb{R}^2$ is at most $\frac{\sqrt{3}}{2} = 3\,r_2(T_{\mathrm{eq}})$. -/
theorem externalRadius_equilateralTriangleBody2D_two_le :
    Set.externalRadius (equilateralTriangleBody2D : Set (EuclideanSpace ℝ (Fin 2))) 2 ≤
      Real.sqrt 3 / 2 := by
  have hpp := equilateralTriangleBody2D.perelman_pukhov_le (k := 2) (by decide) (by decide)
  rw [internalRadius_equilateralTriangleBody2D_two] at hpp
  linarith

end ConvexBody

end BallAndPlanarWitnesses
