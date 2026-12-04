module

public import PaperLib.AlgebraicGeometry.TopologicalLineArrangements.Melchior
public import PaperLib.AlgebraicGeometry.TopologicalLineArrangements.ProjectiveExamples

import PaperLib.Geometry.Projective.TopologicalLineArrangements.CrosscutSweep
import PaperLib.Geometry.Projective.TopologicalLineArrangements.WiringCellulation
import PaperLib.Geometry.HyperplaneArrangement.Pseudoline.WiringProjectiveModel
import PaperLib.Geometry.HyperplaneArrangement.Pseudoline.ShnurnikovDischarging
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Melchior–Grünbaum Cellulation Existence and Shnurnikov's $t_k$ Inequality for Pseudolines

This module bridges projective topological line arrangements in
$\mathbb{P}_{\mathbb{R}}(\mathbb{R}^3)$ to the cellular Euler–Cauchy theory of `Melchior` by
proving the Melchior–Grünbaum projective cellulation existence theorem unconditionally under
standard Lean axioms (via stereographic antipodal crosscut reduction, Theta-curve hemisphere sweep
to a projective wiring diagram, and projective cell surgery), derives Melchior's inequality and its
Sylvester–Gallai and Harbourne-index consequences unconditionally, proves Shnurnikov's sharper
$t_k$-inequality unconditionally under standard Lean axioms for arrangements without $(k-1)$- or
$(k-2)$-points (via `WiringProjectiveModel` and the discharging proof in `ShnurnikovDischarging`),
derives the repaired $-\frac{15}{4}$ lower bound on the negated sum of vertex multiplicities, and
supplies standard-axiom concrete witnesses establishing sharpness, equality, and hypothesis
tightness.

## Main declarations

- `LineArrangement.melchior_grunbaum_projectiveCellulation_exists`: every finite non-pencil
  topological line arrangement in $\mathbb{P}_{\mathbb{R}}(\mathbb{R}^3)$ with at least `2`
  pseudolines admits a projective cellulation `S : TauCeti.SurfaceModel.{0, 0, 0}` (proved under
  standard Lean axioms).
- `LineArrangement.pseudoline_finsum_multiplicity_add_three_le`,
  `LineArrangement.pseudoline_melchior_inequality`,
  `LineArrangement.pseudoline_three_le_pointCountOfMultiplicity_two`,
  `LineArrangement.pseudoline_neg_finsum_multiplicity_ge`: unconditional standard-Lean-axiom
  consequences of Melchior's inequality and the average multiplicity bound (`-3 + 3/f_0`) for all
  non-pencil pseudoline arrangements in $\mathbb{P}_{\mathbb{R}}(\mathbb{R}^3)$.
- `LineArrangement.shnurnikov_pseudoline_inequality`: Shnurnikov's $t_k$ inequality
  $8 + \sum_{r=4}^k (2r - 15/2) t_r \le t_2 + \frac{3}{2} t_3$ for arrangements of $k \ge 3$
  pseudolines with maximal multiplicity at most $k - 3$ (proved under standard Lean axioms).
- `LineArrangement.neg_sum_multiplicity_shnurnikov_bound`,
  `LineArrangement.five_le_ncard_of_shnurnikov_hyp`: repaired $-\frac{15}{4}$ lower bound
  $4 + \frac{5}{4} t_2 - \frac{15}{4} f_0 \le -f_1$ and minimum line-count bound `5 ≤ 𝒜.ncard`.
- `LineArrangement.sevenLineQuadruplePair`,
  `LineArrangement.fiveLineDoubleTripleArrangement`, and associated standard-axiom witnesses:
  exact Shnurnikov equality (`9 = 9`), exact `-15/4` bound equality (`-26 = -26`), refutation of
  the literal `-3.725` constant (`-26 ≥ -25.725` fails), failure of Shnurnikov when `k = 3` or when
  multiplicity reaches `k - 2 = 3`, and the hemi-octahedron base-case witness.
-/

public section

open scoped LinearAlgebra.Projectivization

namespace LineArrangement

section MelchiorGrunbaumCellulation

/-- **Existence of a projective cellulation** for finite non-pencil arrangements of pseudolines
in $\mathbb{RP}^2$ (Melchior 1941; Grünbaum, *Arrangements and Spreads*, 1972, Chapter 3):
every finite non-pencil topological line arrangement in $\mathbb{P}^2_{\mathbb{R}}$ with at
least `2` lines admits a finite projective cellulation `S : TauCeti.SurfaceModel.{0, 0, 0}`
satisfying `HasProjectiveCellulation 𝒜 S`. -/
theorem melchior_grunbaum_projectiveCellulation_exists
    {𝒜 : Set (Set (ℙ ℝ (Fin 3 → ℝ)))} (hfin : 𝒜.Finite)
    (harr : TopologicalSpace.IsTopologicalLineArrangement 𝒜)
    (hcard : 2 ≤ 𝒜.ncard) (hnp : ¬ IsPencil 𝒜) :
    ∃ S : TauCeti.SurfaceModel.{0, 0, 0}, HasProjectiveCellulation 𝒜 S := by
  obtain ⟨_, W, hiso⟩ :=
    PaperLib.LineArrangement.exists_wiringDiagram_of_isTopologicalLineArrangement
      hfin harr hcard hnp
  obtain ⟨S, hcell⟩ :=
    PaperLib.LineArrangement.exists_hasProjectiveCellulation_of_wiringDiagram W
  exact ⟨S, PaperLib.LineArrangement.hasProjectiveCellulation_of_isCombIso harr hiso hcell⟩

/-- Simplicial multiplicity-sum bound for every finite non-pencil topological line arrangement
`𝒜` in `ℙ ℝ (Fin 3 → ℝ)` with `2 ≤ 𝒜.ncard`:
$\sum_{p \in V(\mathcal{A})} r_{\mathcal{A}}(p) + 3 \le 3 |V(\mathcal{A})|$. -/
theorem pseudoline_finsum_multiplicity_add_three_le
    {𝒜 : Set (Set (ℙ ℝ (Fin 3 → ℝ)))} (hfin : 𝒜.Finite)
    (harr : TopologicalSpace.IsTopologicalLineArrangement 𝒜)
    (hcard : 2 ≤ 𝒜.ncard) (hnp : ¬ IsPencil 𝒜) :
    (∑ᶠ p ∈ vertices 𝒜, multiplicity 𝒜 p) + 3 ≤ 3 * (vertices 𝒜).ncard := by
  obtain ⟨S, hcell⟩ := melchior_grunbaum_projectiveCellulation_exists hfin harr hcard hnp
  exact finsum_multiplicity_add_three_le_three_mul_ncard_vertices hcell

/-- Melchior's inequality for every finite non-pencil topological line arrangement `𝒜` in
`ℙ ℝ (Fin 3 → ℝ)` with `2 ≤ 𝒜.ncard`:
$3 + \sum_{k=4}^{|\mathcal{A}|} (k - 3) t_k(\mathcal{A}) \le t_2(\mathcal{A})$. -/
theorem pseudoline_melchior_inequality
    {𝒜 : Set (Set (ℙ ℝ (Fin 3 → ℝ)))} (hfin : 𝒜.Finite)
    (harr : TopologicalSpace.IsTopologicalLineArrangement 𝒜)
    (hcard : 2 ≤ 𝒜.ncard) (hnp : ¬ IsPencil 𝒜) :
    3 + ∑ k ∈ Finset.Icc 4 𝒜.ncard, (k - 3) * pointCountOfMultiplicity 𝒜 k ≤
      pointCountOfMultiplicity 𝒜 2 := by
  obtain ⟨S, hcell⟩ := melchior_grunbaum_projectiveCellulation_exists hfin harr hcard hnp
  exact melchior_inequality hfin hcell

/-- Topological Sylvester–Gallai bound for every finite non-pencil topological line arrangement
`𝒜` in `ℙ ℝ (Fin 3 → ℝ)` with `2 ≤ 𝒜.ncard`:
`3 ≤ pointCountOfMultiplicity 𝒜 2`. -/
theorem pseudoline_three_le_pointCountOfMultiplicity_two
    {𝒜 : Set (Set (ℙ ℝ (Fin 3 → ℝ)))} (hfin : 𝒜.Finite)
    (harr : TopologicalSpace.IsTopologicalLineArrangement 𝒜)
    (hcard : 2 ≤ 𝒜.ncard) (hnp : ¬ IsPencil 𝒜) :
    3 ≤ pointCountOfMultiplicity 𝒜 2 := by
  obtain ⟨S, hcell⟩ := melchior_grunbaum_projectiveCellulation_exists hfin harr hcard hnp
  exact three_le_pointCountOfMultiplicity_two hcell

/-- Negated integer multiplicity-sum bound (Harbourne index bound `≥ -3 + 3 / f₀`) for every
finite non-pencil topological line arrangement `𝒜` in `ℙ ℝ (Fin 3 → ℝ)` with `2 ≤ 𝒜.ncard`:
`3 - 3 * (vertices 𝒜).ncard ≤ -(∑ᶠ p ∈ vertices 𝒜, (multiplicity 𝒜 p : ℤ))`. -/
theorem pseudoline_neg_finsum_multiplicity_ge
    {𝒜 : Set (Set (ℙ ℝ (Fin 3 → ℝ)))} (hfin : 𝒜.Finite)
    (harr : TopologicalSpace.IsTopologicalLineArrangement 𝒜)
    (hcard : 2 ≤ 𝒜.ncard) (hnp : ¬ IsPencil 𝒜) :
    (3 : ℤ) - 3 * ((vertices 𝒜).ncard : ℤ) ≤
      -(∑ᶠ p ∈ vertices 𝒜, (multiplicity 𝒜 p : ℤ)) := by
  have hle := pseudoline_finsum_multiplicity_add_three_le hfin harr hcard hnp
  have hV : (vertices 𝒜).Finite := finite_vertices hfin harr.isLineArrangement
  rw [finsum_mem_eq_finite_toFinset_sum _ hV] at hle ⊢
  have hleZ :
      ((∑ p ∈ hV.toFinset, multiplicity 𝒜 p : ℕ) : ℤ) + 3 ≤ 3 * ((vertices 𝒜).ncard : ℤ) := by
    exact_mod_cast hle
  rw [Nat.cast_sum] at hleZ
  omega

end MelchiorGrunbaumCellulation

section ShnurnikovInequality

/-- Every finite arrangement of `k ≥ 3` pseudolines in `ℙ ℝ (Fin 3 → ℝ)` whose vertices all
have multiplicity at most `k - 3` has at least `5` pseudolines. -/
theorem five_le_ncard_of_shnurnikov_hyp
    {𝒜 : Set (Set (ℙ ℝ (Fin 3 → ℝ)))} (hfin : 𝒜.Finite)
    (harr : TopologicalSpace.IsTopologicalLineArrangement 𝒜)
    (hk : 3 ≤ 𝒜.ncard)
    (hmult : ∀ p ∈ vertices 𝒜, multiplicity 𝒜 p ≤ 𝒜.ncard - 3) :
    5 ≤ 𝒜.ncard := by
  have h1lt : 1 < 𝒜.ncard := by omega
  obtain ⟨L₁, h₁, L₂, h₂, hne⟩ := (Set.one_lt_ncard hfin).mp h1lt
  obtain ⟨p, hp, -⟩ := harr.existsUnique_inter h₁ h₂ hne
  have hpV : p ∈ vertices 𝒜 := mem_vertices_iff.mpr ⟨L₁, h₁, L₂, h₂, hne, hp.1, hp.2⟩
  have h2le : 2 ≤ multiplicity 𝒜 p := (mem_vertices_iff_two_le_multiplicity hfin).mp hpV
  have hle : multiplicity 𝒜 p ≤ 𝒜.ncard - 3 := hmult p hpV
  omega

/-- **Shnurnikov's $t_k$ inequality for arrangements of pseudolines** (I. N. Shnurnikov,
*Discrete Comput. Geom.* 55 (2016), Theorem 1.1): for every finite arrangement $\mathcal{A}$ of
$k \ge 3$ pseudolines in $\mathbb{P}^2_{\mathbb{R}}$ with maximal vertex multiplicity at most
$k - 3$, one has
$$t_2 + \frac{3}{2} t_3 \ge 8 + \sum_{r=4}^{k} \left(2r - \frac{15}{2}\right) t_r.$$ -/
theorem shnurnikov_pseudoline_inequality
    {𝒜 : Set (Set (ℙ ℝ (Fin 3 → ℝ)))} (hfin : 𝒜.Finite)
    (harr : TopologicalSpace.IsTopologicalLineArrangement 𝒜)
    (hk : 3 ≤ 𝒜.ncard)
    (hmult : ∀ p ∈ vertices 𝒜, multiplicity 𝒜 p ≤ 𝒜.ncard - 3) :
    (8 : ℚ) + ∑ r ∈ Finset.Icc 4 𝒜.ncard,
        ((2 * (r : ℚ) - 15 / 2) * (pointCountOfMultiplicity 𝒜 r : ℚ)) ≤
      (pointCountOfMultiplicity 𝒜 2 : ℚ) +
        (3 / 2 : ℚ) * (pointCountOfMultiplicity 𝒜 3 : ℚ) := by
  have h5 : 5 ≤ 𝒜.ncard := five_le_ncard_of_shnurnikov_hyp hfin harr hk hmult
  have hnp : ¬ IsPencil 𝒜 := by
    intro hp
    obtain ⟨p, hp_all⟩ := isPencil_iff.mp hp
    obtain ⟨L₁, h₁, L₂, h₂, hne⟩ := (Set.one_lt_ncard hfin).mp (by omega : 1 < 𝒜.ncard)
    have hpV : p ∈ vertices 𝒜 :=
      mem_vertices_iff.mpr ⟨L₁, h₁, L₂, h₂, hne, hp_all L₁ h₁, hp_all L₂ h₂⟩
    have hmul_eq : multiplicity 𝒜 p = 𝒜.ncard := by
      rw [multiplicity_def]
      exact congrArg Set.ncard (Set.ext fun L ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, hp_all L h⟩⟩)
    have hle := hmult p hpV
    omega
  obtain ⟨n, W, hiso⟩ :=
    PaperLib.LineArrangement.exists_wiringDiagram_of_isTopologicalLineArrangement
      hfin harr (by omega) hnp
  have hcellW := PaperLib.LineArrangement.hasProjectiveCellulation_wiringArrangement W
  have hcell : HasProjectiveCellulation 𝒜 (PaperLib.LineArrangement.wiringSurfaceModel W) :=
    PaperLib.LineArrangement.hasProjectiveCellulation_of_isCombIso harr hiso hcellW
  have hcard_eq : 𝒜.ncard = n + 1 := by
    rw [hiso.ncard_eq, ← Nat.card_coe_set_eq, ← Nat.card_congr W.lineEquiv,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  obtain ⟨-, -, φ, hφ⟩ := hasProjectiveCellulation_iff.mp hcell
  have hmax : ∀ v : (PaperLib.LineArrangement.wiringSurfaceModel W).graph.V,
      (PaperLib.LineArrangement.wiringSurfaceModel W).lineMultiplicity v ≤ n - 2 := by
    intro v
    obtain ⟨p, rfl⟩ := φ.surjective v
    rw [hφ p]
    have hle := hmult p.1 p.2
    omega
  have hshn :=
    PaperLib.LineArrangement.shnurnikov_wiringSurfaceModel W (by omega : 4 ≤ n) hmax
  rw [← hcard_eq] at hshn
  simp only [← pointCountOfMultiplicity_eq_vertexCountOfMultiplicity hcell] at hshn
  have hshnQ : (((16 : ℤ) + ∑ r ∈ Finset.Icc 4 𝒜.ncard,
      ((4 * (r : ℤ) - 15) * (pointCountOfMultiplicity 𝒜 r : ℤ)) : ℤ) : ℚ) ≤
      ((2 * (pointCountOfMultiplicity 𝒜 2 : ℤ) +
        3 * (pointCountOfMultiplicity 𝒜 3 : ℤ) : ℤ) : ℚ) := by
    exact_mod_cast hshn
  push_cast at hshnQ
  have hid : ∑ r ∈ Finset.Icc 4 𝒜.ncard,
      ((2 * (r : ℚ) - 15 / 2) * (pointCountOfMultiplicity 𝒜 r : ℚ)) =
      (1 / 2 : ℚ) * ∑ r ∈ Finset.Icc 4 𝒜.ncard,
        ((4 * (r : ℚ) - 15) * (pointCountOfMultiplicity 𝒜 r : ℚ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  rw [hid]
  linarith

/-- Repaired `-15 / 4 = -3.75` lower bound for the negated sum of vertex multiplicities under
Shnurnikov's hypothesis (`∀ p ∈ vertices 𝒜, multiplicity 𝒜 p ≤ 𝒜.ncard - 3`):
$$4 + \frac{5}{4} t_2 - \frac{15}{4} f_0 \le -f_1,$$
where $f_0 = |V(\mathcal{A})|$ and $f_1 = \sum_{k=2}^{|\mathcal{A}|} k\, t_k(\mathcal{A})$. -/
theorem neg_sum_multiplicity_shnurnikov_bound
    {𝒜 : Set (Set (ℙ ℝ (Fin 3 → ℝ)))} (hfin : 𝒜.Finite)
    (harr : TopologicalSpace.IsTopologicalLineArrangement 𝒜)
    (hk : 3 ≤ 𝒜.ncard)
    (hmult : ∀ p ∈ vertices 𝒜, multiplicity 𝒜 p ≤ 𝒜.ncard - 3) :
    let f0 := (vertices 𝒜).ncard
    let f1 := ∑ k ∈ Finset.Icc 2 𝒜.ncard, k * pointCountOfMultiplicity 𝒜 k
    (4 : ℚ) + (5 / 4 : ℚ) * (pointCountOfMultiplicity 𝒜 2 : ℚ) -
        (15 / 4 : ℚ) * (f0 : ℚ) ≤ -(f1 : ℚ) := by
  dsimp only
  have hshn := shnurnikov_pseudoline_inequality hfin harr hk hmult
  have hf0 : (vertices 𝒜).ncard =
      pointCountOfMultiplicity 𝒜 2 + pointCountOfMultiplicity 𝒜 3 +
        ∑ r ∈ Finset.Icc 4 𝒜.ncard, pointCountOfMultiplicity 𝒜 r := by
    rw [ncard_vertices_eq_sum_pointCountOfMultiplicity hfin harr.isLineArrangement]
    have hsplit1 : Finset.Icc 2 𝒜.ncard = insert 2 (Finset.Icc 3 𝒜.ncard) := by
      ext r
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hsplit2 : Finset.Icc 3 𝒜.ncard = insert 3 (Finset.Icc 4 𝒜.ncard) := by
      ext r
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsplit1, Finset.sum_insert (by simp), hsplit2, Finset.sum_insert (by simp), add_assoc]
  have hf1 : (∑ k ∈ Finset.Icc 2 𝒜.ncard, k * pointCountOfMultiplicity 𝒜 k) =
      2 * pointCountOfMultiplicity 𝒜 2 + 3 * pointCountOfMultiplicity 𝒜 3 +
        ∑ r ∈ Finset.Icc 4 𝒜.ncard, r * pointCountOfMultiplicity 𝒜 r := by
    have hsplit1 : Finset.Icc 2 𝒜.ncard = insert 2 (Finset.Icc 3 𝒜.ncard) := by
      ext r
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hsplit2 : Finset.Icc 3 𝒜.ncard = insert 3 (Finset.Icc 4 𝒜.ncard) := by
      ext r
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsplit1, Finset.sum_insert (by simp), hsplit2, Finset.sum_insert (by simp), add_assoc]
  have hf0q : ((vertices 𝒜).ncard : ℚ) =
      (pointCountOfMultiplicity 𝒜 2 : ℚ) + (pointCountOfMultiplicity 𝒜 3 : ℚ) +
        ∑ r ∈ Finset.Icc 4 𝒜.ncard, (pointCountOfMultiplicity 𝒜 r : ℚ) := by
    exact_mod_cast hf0
  have hf1q : ((∑ k ∈ Finset.Icc 2 𝒜.ncard, k * pointCountOfMultiplicity 𝒜 k : ℕ) : ℚ) =
      2 * (pointCountOfMultiplicity 𝒜 2 : ℚ) + 3 * (pointCountOfMultiplicity 𝒜 3 : ℚ) +
        ∑ r ∈ Finset.Icc 4 𝒜.ncard, (r : ℚ) * (pointCountOfMultiplicity 𝒜 r : ℚ) := by
    exact_mod_cast hf1
  have hsum_id :
      (∑ r ∈ Finset.Icc 4 𝒜.ncard,
          ((2 * (r : ℚ) - 15 / 2) * (pointCountOfMultiplicity 𝒜 r : ℚ))) =
        2 * (∑ r ∈ Finset.Icc 4 𝒜.ncard,
            (r : ℚ) * (pointCountOfMultiplicity 𝒜 r : ℚ)) -
          (15 / 2 : ℚ) * (∑ r ∈ Finset.Icc 4 𝒜.ncard,
            (pointCountOfMultiplicity 𝒜 r : ℚ)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  rw [hf0q, hf1q]
  rw [hsum_id] at hshn
  linarith

end ShnurnikovInequality

section ConcreteRealArrangements

private lemma ne_zero_of_coords {v : Fin 3 → ℝ} (h : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0) :
    v ≠ 0 := by
  intro hv
  rcases h with h0 | h1 | h2
  · exact h0 (congrFun hv 0)
  · exact h1 (congrFun hv 1)
  · exact h2 (congrFun hv 2)

private lemma mk_ne_of_det2 {u v : Fin 3 → ℝ} {hu : u ≠ 0} {hv : v ≠ 0} (i j : Fin 3)
    (hd : u i * v j ≠ u j * v i) :
    Projectivization.mk ℝ u hu ≠ Projectivization.mk ℝ v hv := by
  rw [Ne, Projectivization.mk_eq_mk_iff']
  rintro ⟨a, rfl⟩
  exact hd (by simp only [Pi.smul_apply, smul_eq_mul]; ring)

private lemma mk_ne_of_cross {u v : Fin 3 → ℝ} {hu : u ≠ 0} {hv : v ≠ 0}
    (h : u 0 * v 1 - u 1 * v 0 ≠ 0 ∨
      u 0 * v 2 - u 2 * v 0 ≠ 0 ∨ u 1 * v 2 - u 2 * v 1 ≠ 0) :
    Projectivization.mk ℝ u hu ≠ Projectivization.mk ℝ v hv := by
  rcases h with h01 | h02 | h12
  · exact mk_ne_of_det2 0 1 (sub_ne_zero.mp h01)
  · exact mk_ne_of_det2 0 2 (sub_ne_zero.mp h02)
  · exact mk_ne_of_det2 1 2 (sub_ne_zero.mp h12)

private lemma orthogonal_mk_iff {u v : Fin 3 → ℝ} {hu : u ≠ 0} {hv : v ≠ 0} :
    (Projectivization.mk ℝ u hu).orthogonal (Projectivization.mk ℝ v hv) ↔
      u 0 * v 0 + u 1 * v 1 + u 2 * v 2 = 0 := by
  rw [Projectivization.orthogonal_mk]
  simp [dotProduct, Fin.sum_univ_three]

private lemma multiplicity_image_orthogonalLine_range {n : ℕ}
    (f : Fin n → ℙ ℝ (Fin 3 → ℝ)) (hf : Function.Injective f)
    (p : ℙ ℝ (Fin 3 → ℝ)) (S : Finset (Fin n))
    (hS : ∀ i : Fin n, p.orthogonal (f i) ↔ i ∈ S) :
    multiplicity (Projectivization.orthogonalLine '' Set.range f) p = S.card := by
  rw [multiplicity_image_orthogonalLine]
  have heq :
      {v ∈ Set.range f | p ∈ Projectivization.orthogonalLine v} = f '' (S : Set (Fin n)) := by
    ext v
    simp only [Set.mem_range, Set.mem_image, Finset.mem_coe,
      Projectivization.mem_orthogonalLine_iff]
    constructor
    · rintro ⟨⟨i, rfl⟩, hp⟩
      exact ⟨i, (hS i).mp hp, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, rfl⟩, (hS i).mpr hi⟩
  rw [heq, Set.ncard_image_of_injective _ hf, Set.ncard_coe_finset]

private lemma t_count_ge_of_range {𝒜 : Set (Set (ℙ ℝ (Fin 3 → ℝ)))} (hfin : 𝒜.Finite)
    (harr : IsLineArrangement 𝒜) (k m : ℕ) (hk2 : 2 ≤ k)
    (g : Fin m → ℙ ℝ (Fin 3 → ℝ)) (hg : Function.Injective g)
    (hmul : ∀ i : Fin m, multiplicity 𝒜 (g i) = k) :
    m ≤ pointCountOfMultiplicity 𝒜 k := by
  have hVk : (verticesOfMultiplicity 𝒜 k).Finite :=
    (finite_vertices hfin harr).subset (verticesOfMultiplicity_subset_vertices _ _)
  have hsub : Set.range g ⊆ verticesOfMultiplicity 𝒜 k := by
    rintro p ⟨i, rfl⟩
    rw [mem_verticesOfMultiplicity_iff]
    exact ⟨(mem_vertices_iff_two_le_multiplicity hfin).mpr (by rw [hmul i]; exact hk2), hmul i⟩
  calc m = Fintype.card (Fin m) := (Fintype.card_fin m).symm
    _ = Nat.card (Fin m) := Nat.card_eq_fintype_card.symm
    _ = (Set.range g).ncard := (Set.ncard_range_of_injective hg).symm
    _ ≤ (verticesOfMultiplicity 𝒜 k).ncard := Set.ncard_le_ncard hsub hVk
    _ = pointCountOfMultiplicity 𝒜 k := (pointCountOfMultiplicity_def _ _).symm

private def sevenDualVec : Fin 7 → Fin 3 → ℝ
  | 0 => ![0, 0, 1]
  | 1 => ![0, 1, 0]
  | 2 => ![0, 1, 1]
  | 3 => ![0, 1, -1]
  | 4 => ![1, 0, 0]
  | 5 => ![1, 0, 1]
  | 6 => ![1, 0, -1]

private lemma sevenDualVec_ne_zero (i : Fin 7) : sevenDualVec i ≠ 0 := by
  fin_cases i <;> exact ne_zero_of_coords (by norm_num [sevenDualVec])

private noncomputable def sevenDualPt (i : Fin 7) : ℙ ℝ (Fin 3 → ℝ) :=
  Projectivization.mk ℝ (sevenDualVec i) (sevenDualVec_ne_zero i)

private lemma sevenDualPt_injective : Function.Injective sevenDualPt := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first | rfl | exact absurd hij (mk_ne_of_cross (by norm_num [sevenDualVec]))

private def sevenOrdVec : Fin 9 → Fin 3 → ℝ
  | 0 => ![0, 0, 1]
  | 1 => ![0, 1, 1]
  | 2 => ![0, 1, -1]
  | 3 => ![1, 0, 1]
  | 4 => ![1, 0, -1]
  | 5 => ![1, 1, 1]
  | 6 => ![1, 1, -1]
  | 7 => ![1, -1, 1]
  | 8 => ![1, -1, -1]

private lemma sevenOrdVec_ne_zero (i : Fin 9) : sevenOrdVec i ≠ 0 := by
  fin_cases i <;> exact ne_zero_of_coords (by norm_num [sevenOrdVec])

private noncomputable def sevenOrdPt (i : Fin 9) : ℙ ℝ (Fin 3 → ℝ) :=
  Projectivization.mk ℝ (sevenOrdVec i) (sevenOrdVec_ne_zero i)

private lemma sevenOrdPt_injective : Function.Injective sevenOrdPt := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first | rfl | exact absurd hij (mk_ne_of_cross (by norm_num [sevenOrdVec]))

private def sevenQuadVec : Fin 2 → Fin 3 → ℝ
  | 0 => ![1, 0, 0]
  | 1 => ![0, 1, 0]

private lemma sevenQuadVec_ne_zero (i : Fin 2) : sevenQuadVec i ≠ 0 := by
  fin_cases i <;> exact ne_zero_of_coords (by norm_num [sevenQuadVec])

private noncomputable def sevenQuadPt (i : Fin 2) : ℙ ℝ (Fin 3 → ℝ) :=
  Projectivization.mk ℝ (sevenQuadVec i) (sevenQuadVec_ne_zero i)

private lemma sevenQuadPt_injective : Function.Injective sevenQuadPt := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first | rfl | exact absurd hij (mk_ne_of_cross (by norm_num [sevenQuadVec]))

/-- The seven-line real projective arrangement consisting of the line at infinity `z = 0`, three
lines through `[1 : 0 : 0]` (`y = 0`, `y + z = 0`, `y - z = 0`), and three lines through
`[0 : 1 : 0]` (`x = 0`, `x + z = 0`, `x - z = 0`). It attains equality in Shnurnikov's
inequality (`9 = 9`) and in the repaired `-15/4` bound (`-26 = -26`), while refuting `-3.725`. -/
noncomputable def sevenLineQuadruplePair : Set (Set (ℙ ℝ (Fin 3 → ℝ))) :=
  Projectivization.orthogonalLine ''
    ({Projectivization.mk ℝ (![0, 0, 1] : Fin 3 → ℝ) (by simp),
      Projectivization.mk ℝ (![0, 1, 0] : Fin 3 → ℝ) (by simp),
      Projectivization.mk ℝ (![0, 1, 1] : Fin 3 → ℝ) (by simp),
      Projectivization.mk ℝ (![0, 1, -1] : Fin 3 → ℝ) (by simp),
      Projectivization.mk ℝ (![1, 0, 0] : Fin 3 → ℝ) (by simp),
      Projectivization.mk ℝ (![1, 0, 1] : Fin 3 → ℝ) (by simp),
      Projectivization.mk ℝ (![1, 0, -1] : Fin 3 → ℝ) (by simp)} :
        Set (ℙ ℝ (Fin 3 → ℝ)))

/-- Definitional equality for `LineArrangement.sevenLineQuadruplePair`. -/
lemma sevenLineQuadruplePair_def :
    sevenLineQuadruplePair = Projectivization.orthogonalLine ''
      ({Projectivization.mk ℝ (![0, 0, 1] : Fin 3 → ℝ) (by simp),
        Projectivization.mk ℝ (![0, 1, 0] : Fin 3 → ℝ) (by simp),
        Projectivization.mk ℝ (![0, 1, 1] : Fin 3 → ℝ) (by simp),
        Projectivization.mk ℝ (![0, 1, -1] : Fin 3 → ℝ) (by simp),
        Projectivization.mk ℝ (![1, 0, 0] : Fin 3 → ℝ) (by simp),
        Projectivization.mk ℝ (![1, 0, 1] : Fin 3 → ℝ) (by simp),
        Projectivization.mk ℝ (![1, 0, -1] : Fin 3 → ℝ) (by simp)} :
          Set (ℙ ℝ (Fin 3 → ℝ))) :=
  (rfl)

private lemma sevenLineQuadruplePair_eq_range :
    sevenLineQuadruplePair = Projectivization.orthogonalLine '' Set.range sevenDualPt := by
  rw [sevenLineQuadruplePair_def]
  congr 1
  ext p
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨5, rfl⟩
    · exact ⟨6, rfl⟩
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp [sevenDualPt, sevenDualVec]

/-- `sevenLineQuadruplePair` is finite. -/
theorem finite_sevenLineQuadruplePair : sevenLineQuadruplePair.Finite := by
  rw [sevenLineQuadruplePair_eq_range]
  exact (Set.finite_range _).image _

/-- `sevenLineQuadruplePair` is a topological line arrangement in `ℙ ℝ (Fin 3 → ℝ)`. -/
theorem isTopologicalLineArrangement_sevenLineQuadruplePair :
    TopologicalSpace.IsTopologicalLineArrangement sevenLineQuadruplePair := by
  rw [sevenLineQuadruplePair_eq_range]
  exact Projectivization.isTopologicalLineArrangement_image_orthogonalLine _

/-- `sevenLineQuadruplePair` has cardinality `7`. -/
@[simp]
theorem ncard_sevenLineQuadruplePair : sevenLineQuadruplePair.ncard = 7 := by
  rw [sevenLineQuadruplePair_eq_range, ncard_image_orthogonalLine,
    Set.ncard_range_of_injective sevenDualPt_injective, Nat.card_eq_fintype_card,
    Fintype.card_fin]

private lemma mult_seven_ord (i : Fin 9) :
    multiplicity sevenLineQuadruplePair (sevenOrdPt i) = 2 := by
  rw [sevenLineQuadruplePair_eq_range]
  let S : Fin 9 → Finset (Fin 7)
    | 0 => {1, 4}
    | 1 => {3, 4}
    | 2 => {2, 4}
    | 3 => {1, 6}
    | 4 => {1, 5}
    | 5 => {3, 6}
    | 6 => {2, 5}
    | 7 => {2, 6}
    | 8 => {3, 5}
  have hcard : (S i).card = 2 := by
    fin_cases i <;> decide
  refine (multiplicity_image_orthogonalLine_range sevenDualPt sevenDualPt_injective
    (sevenOrdPt i) (S i) fun j ↦ ?_).trans hcard
  rw [sevenOrdPt, sevenDualPt, orthogonal_mk_iff]
  fin_cases i <;> fin_cases j <;> simp [S, sevenOrdVec, sevenDualVec]

private lemma mult_seven_quad (i : Fin 2) :
    multiplicity sevenLineQuadruplePair (sevenQuadPt i) = 4 := by
  rw [sevenLineQuadruplePair_eq_range]
  let S : Fin 2 → Finset (Fin 7)
    | 0 => {0, 1, 2, 3}
    | 1 => {0, 4, 5, 6}
  have hcard : (S i).card = 4 := by
    fin_cases i <;> decide
  refine (multiplicity_image_orthogonalLine_range sevenDualPt sevenDualPt_injective
    (sevenQuadPt i) (S i) fun j ↦ ?_).trans hcard
  rw [sevenQuadPt, sevenDualPt, orthogonal_mk_iff]
  fin_cases i <;> fin_cases j <;> simp [S, sevenQuadVec, sevenDualVec]

private lemma sum_Icc_2_7 (g : ℕ → ℕ) :
    ∑ k ∈ Finset.Icc 2 7, g k = g 2 + g 3 + g 4 + g 5 + g 6 + g 7 := by
  have hIcc : Finset.Icc 2 7 = ({2, 3, 4, 5, 6, 7} : Finset ℕ) := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

private lemma seven_counts_aux :
    pointCountOfMultiplicity sevenLineQuadruplePair 2 = 9 ∧
      pointCountOfMultiplicity sevenLineQuadruplePair 3 = 0 ∧
      pointCountOfMultiplicity sevenLineQuadruplePair 4 = 2 ∧
      pointCountOfMultiplicity sevenLineQuadruplePair 5 = 0 ∧
      pointCountOfMultiplicity sevenLineQuadruplePair 6 = 0 ∧
      pointCountOfMultiplicity sevenLineQuadruplePair 7 = 0 := by
  have hquad := choose_two_ncard_eq_sum_choose_two_mul_pointCount
    finite_sevenLineQuadruplePair
    isTopologicalLineArrangement_sevenLineQuadruplePair.isLineArrangement
  rw [ncard_sevenLineQuadruplePair, sum_Icc_2_7] at hquad
  have hc7 : (7 : ℕ).choose 2 = 21 := by decide
  have hc2 : (2 : ℕ).choose 2 = 1 := by decide
  have hc3 : (3 : ℕ).choose 2 = 3 := by decide
  have hc4 : (4 : ℕ).choose 2 = 6 := by decide
  have hc5 : (5 : ℕ).choose 2 = 10 := by decide
  have hc6 : (6 : ℕ).choose 2 = 15 := by decide
  rw [hc7, hc2, hc3, hc4, hc5, hc6] at hquad
  have ht2 := t_count_ge_of_range finite_sevenLineQuadruplePair
    isTopologicalLineArrangement_sevenLineQuadruplePair.isLineArrangement
    2 9 (by decide) sevenOrdPt sevenOrdPt_injective mult_seven_ord
  have ht4 := t_count_ge_of_range finite_sevenLineQuadruplePair
    isTopologicalLineArrangement_sevenLineQuadruplePair.isLineArrangement
    4 2 (by decide) sevenQuadPt sevenQuadPt_injective mult_seven_quad
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- The `2`-multiplicity vertex count of `sevenLineQuadruplePair` is `t_2 = 9`. -/
@[simp]
theorem pointCountOfMultiplicity_sevenLineQuadruplePair_two :
    pointCountOfMultiplicity sevenLineQuadruplePair 2 = 9 :=
  seven_counts_aux.1

/-- The `3`-multiplicity vertex count of `sevenLineQuadruplePair` is `t_3 = 0`. -/
@[simp]
theorem pointCountOfMultiplicity_sevenLineQuadruplePair_three :
    pointCountOfMultiplicity sevenLineQuadruplePair 3 = 0 :=
  seven_counts_aux.2.1

/-- The `4`-multiplicity vertex count of `sevenLineQuadruplePair` is `t_4 = 2`. -/
@[simp]
theorem pointCountOfMultiplicity_sevenLineQuadruplePair_four :
    pointCountOfMultiplicity sevenLineQuadruplePair 4 = 2 :=
  seven_counts_aux.2.2.1

/-- For `k ≥ 5`, `sevenLineQuadruplePair` has no vertices of multiplicity `k` (`t_k = 0`). -/
theorem pointCountOfMultiplicity_sevenLineQuadruplePair_ge_five {k : ℕ} (hk : 5 ≤ k) :
    pointCountOfMultiplicity sevenLineQuadruplePair k = 0 := by
  have h567 : k = 5 ∨ k = 6 ∨ k = 7 ∨ 7 < k := by omega
  rcases h567 with rfl | rfl | rfl | hgt
  · exact seven_counts_aux.2.2.2.1
  · exact seven_counts_aux.2.2.2.2.1
  · exact seven_counts_aux.2.2.2.2.2
  · have hemp : verticesOfMultiplicity sevenLineQuadruplePair k = ∅ := by
      ext p
      simp only [mem_verticesOfMultiplicity_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ hmk
      have hle := multiplicity_le_ncard finite_sevenLineQuadruplePair p
      rw [ncard_sevenLineQuadruplePair] at hle
      omega
    rw [pointCountOfMultiplicity_def, hemp, Set.ncard_empty]

/-- Every vertex of `sevenLineQuadruplePair` satisfies Shnurnikov's hypothesis
`multiplicity ≤ 7 - 3 = 4`. -/
theorem multiplicity_le_four_sevenLineQuadruplePair :
    ∀ p ∈ vertices sevenLineQuadruplePair,
      multiplicity sevenLineQuadruplePair p ≤ sevenLineQuadruplePair.ncard - 3 := by
  intro p hp
  rw [ncard_sevenLineQuadruplePair]
  by_contra! hgt
  have h5 : 5 ≤ multiplicity sevenLineQuadruplePair p := by omega
  have hVfin : (verticesOfMultiplicity sevenLineQuadruplePair
      (multiplicity sevenLineQuadruplePair p)).Finite :=
    (finite_vertices finite_sevenLineQuadruplePair
      isTopologicalLineArrangement_sevenLineQuadruplePair.isLineArrangement).subset
      (verticesOfMultiplicity_subset_vertices _ _)
  have hpos : 0 < pointCountOfMultiplicity sevenLineQuadruplePair
      (multiplicity sevenLineQuadruplePair p) := by
    rw [pointCountOfMultiplicity_def]
    exact Nat.pos_of_ne_zero (Set.ncard_ne_zero_of_mem
      (mem_verticesOfMultiplicity_iff.mpr ⟨hp, rfl⟩) hVfin)
  have hzero := pointCountOfMultiplicity_sevenLineQuadruplePair_ge_five h5
  omega

/-- `sevenLineQuadruplePair` has exactly `11` vertices (`f_0 = 11`). -/
@[simp]
theorem ncard_vertices_sevenLineQuadruplePair :
    (vertices sevenLineQuadruplePair).ncard = 11 := by
  rw [ncard_vertices_eq_sum_pointCountOfMultiplicity finite_sevenLineQuadruplePair
    isTopologicalLineArrangement_sevenLineQuadruplePair.isLineArrangement,
    ncard_sevenLineQuadruplePair, sum_Icc_2_7,
    seven_counts_aux.1, seven_counts_aux.2.1, seven_counts_aux.2.2.1,
    seven_counts_aux.2.2.2.1, seven_counts_aux.2.2.2.2.1, seven_counts_aux.2.2.2.2.2]

/-- The multiplicity sum `f₁ = ∑ k ∈ Icc 2 7, k * t_k` of `sevenLineQuadruplePair` equals `26`. -/
theorem sum_mul_pointCount_sevenLineQuadruplePair :
    (∑ k ∈ Finset.Icc 2 sevenLineQuadruplePair.ncard,
      k * pointCountOfMultiplicity sevenLineQuadruplePair k) = 26 := by
  rw [ncard_sevenLineQuadruplePair, sum_Icc_2_7,
    seven_counts_aux.1, seven_counts_aux.2.1, seven_counts_aux.2.2.1,
    seven_counts_aux.2.2.2.1, seven_counts_aux.2.2.2.2.1, seven_counts_aux.2.2.2.2.2]

/-- `sevenLineQuadruplePair` attains exact equality `9 = 9` in Shnurnikov's inequality. -/
theorem shnurnikov_equality_sevenLineQuadruplePair :
    (8 : ℚ) + ∑ r ∈ Finset.Icc 4 sevenLineQuadruplePair.ncard,
        ((2 * (r : ℚ) - 15 / 2) *
          (pointCountOfMultiplicity sevenLineQuadruplePair r : ℚ)) =
      (pointCountOfMultiplicity sevenLineQuadruplePair 2 : ℚ) +
        (3 / 2 : ℚ) * (pointCountOfMultiplicity sevenLineQuadruplePair 3 : ℚ) := by
  rw [ncard_sevenLineQuadruplePair]
  have hIcc : Finset.Icc 4 7 = ({4, 5, 6, 7} : Finset ℕ) := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton,
    seven_counts_aux.1, seven_counts_aux.2.1, seven_counts_aux.2.2.1,
    seven_counts_aux.2.2.2.1, seven_counts_aux.2.2.2.2.1, seven_counts_aux.2.2.2.2.2]
  norm_num

/-- `sevenLineQuadruplePair` attains exact equality `-26 = -26` in the repaired `-15 / 4` lower
bound `neg_sum_multiplicity_shnurnikov_bound`. -/
theorem neg_sum_multiplicity_equality_sevenLineQuadruplePair :
    let f0 := (vertices sevenLineQuadruplePair).ncard
    let f1 := ∑ k ∈ Finset.Icc 2 sevenLineQuadruplePair.ncard,
      k * pointCountOfMultiplicity sevenLineQuadruplePair k
    (4 : ℚ) + (5 / 4 : ℚ) * (pointCountOfMultiplicity sevenLineQuadruplePair 2 : ℚ) -
        (15 / 4 : ℚ) * (f0 : ℚ) = -(f1 : ℚ) := by
  dsimp only
  rw [ncard_vertices_sevenLineQuadruplePair, sum_mul_pointCount_sevenLineQuadruplePair,
    pointCountOfMultiplicity_sevenLineQuadruplePair_two]
  norm_num

/-- Refutation of the literal `-3.725` coefficient: `sevenLineQuadruplePair` satisfies all
hypotheses of Shnurnikov's theorem (`k = 7 ≥ 3`, `multiplicity ≤ 4 = 7 - 3`), yet
`-f₁ = -26 < -25.725 = 4 + (5/4) * t₂ - (3725/1000) * f₀`. -/
theorem not_neg_sum_multiplicity_3725_sevenLineQuadruplePair :
    let f0 := (vertices sevenLineQuadruplePair).ncard
    let f1 := ∑ k ∈ Finset.Icc 2 sevenLineQuadruplePair.ncard,
      k * pointCountOfMultiplicity sevenLineQuadruplePair k
    ¬ ((4 : ℚ) + (5 / 4 : ℚ) * (pointCountOfMultiplicity sevenLineQuadruplePair 2 : ℚ) -
        (3725 / 1000 : ℚ) * (f0 : ℚ) ≤ -(f1 : ℚ)) := by
  dsimp only
  rw [ncard_vertices_sevenLineQuadruplePair, sum_mul_pointCount_sevenLineQuadruplePair,
    pointCountOfMultiplicity_sevenLineQuadruplePair_two]
  norm_num

/-- Base-case standard-axiom witness for Melchior–Grünbaum projective cellulation existence:
`coordinateTriangleArrangement` admits a projective cellulation. -/
theorem exists_projectiveCellulation_coordinateTriangleArrangement :
    ∃ S : TauCeti.SurfaceModel.{0, 0, 0},
      HasProjectiveCellulation coordinateTriangleArrangement S :=
  ⟨TauCeti.SurfaceModel.hemiOctahedron,
    hasProjectiveCellulation_coordinateTriangleArrangement_hemiOctahedron⟩

/-- Sharpness of the `multiplicity ≤ k - 3` hypothesis in Shnurnikov's inequality on `k = 3`:
`coordinateTriangleArrangement` has `3` pseudolines, `t₂ = 3`, `t₃ = 0`, and violates
`8 + ∑_{r ≥ 4} (2r - 15/2) t_r ≤ t₂ + (3/2) t₃` (`8 ≤ 3` fails). -/
theorem shnurnikov_fails_coordinateTriangleArrangement :
    ¬ ((8 : ℚ) + ∑ r ∈ Finset.Icc 4 coordinateTriangleArrangement.ncard,
        ((2 * (r : ℚ) - 15 / 2) *
          (pointCountOfMultiplicity coordinateTriangleArrangement r : ℚ)) ≤
      (pointCountOfMultiplicity coordinateTriangleArrangement 2 : ℚ) +
        (3 / 2 : ℚ) * (pointCountOfMultiplicity coordinateTriangleArrangement 3 : ℚ)) := by
  rw [ncard_coordinateTriangleArrangement,
    pointCountOfMultiplicity_coordinateTriangleArrangement_two]
  have hIcc : Finset.Icc 4 3 = ∅ := by decide
  have ht3 : pointCountOfMultiplicity coordinateTriangleArrangement 3 = 0 := by
    have hemp : verticesOfMultiplicity coordinateTriangleArrangement 3 = ∅ := by
      ext p
      simp only [mem_verticesOfMultiplicity_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hp
      rw [vertices_coordinateTriangleArrangement] at hp
      rcases hp with ⟨i, rfl⟩
      rw [multiplicity_coordinateTriangleArrangement_coordinatePoint]
      decide
    rw [pointCountOfMultiplicity_def, hemp, Set.ncard_empty]
  rw [hIcc, Finset.sum_empty, ht3]
  norm_num

private def fiveDualVec : Fin 5 → Fin 3 → ℝ
  | 0 => ![0, 0, 1]
  | 1 => ![0, 1, 0]
  | 2 => ![0, 1, 1]
  | 3 => ![1, 0, 0]
  | 4 => ![1, 0, 1]

private lemma fiveDualVec_ne_zero (i : Fin 5) : fiveDualVec i ≠ 0 := by
  fin_cases i <;> exact ne_zero_of_coords (by norm_num [fiveDualVec])

private noncomputable def fiveDualPt (i : Fin 5) : ℙ ℝ (Fin 3 → ℝ) :=
  Projectivization.mk ℝ (fiveDualVec i) (fiveDualVec_ne_zero i)

private lemma fiveDualPt_injective : Function.Injective fiveDualPt := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first | rfl | exact absurd hij (mk_ne_of_cross (by norm_num [fiveDualVec]))

private def fiveOrdVec : Fin 4 → Fin 3 → ℝ
  | 0 => ![0, 0, 1]
  | 1 => ![0, 1, -1]
  | 2 => ![1, 0, -1]
  | 3 => ![1, 1, -1]

private lemma fiveOrdVec_ne_zero (i : Fin 4) : fiveOrdVec i ≠ 0 := by
  fin_cases i <;> exact ne_zero_of_coords (by norm_num [fiveOrdVec])

private noncomputable def fiveOrdPt (i : Fin 4) : ℙ ℝ (Fin 3 → ℝ) :=
  Projectivization.mk ℝ (fiveOrdVec i) (fiveOrdVec_ne_zero i)

private lemma fiveOrdPt_injective : Function.Injective fiveOrdPt := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first | rfl | exact absurd hij (mk_ne_of_cross (by norm_num [fiveOrdVec]))

/-- A five-line real projective arrangement (`z = 0`, `y = 0`, `y + z = 0`, `x = 0`, `x + z = 0`)
having two triple points (`t_3 = 2`, maximal multiplicity `3 = k - 2`) and four double points
(`t_2 = 4`), demonstrating sharpness of `multiplicity ≤ k - 3` in Shnurnikov's inequality. -/
noncomputable def fiveLineDoubleTripleArrangement : Set (Set (ℙ ℝ (Fin 3 → ℝ))) :=
  Projectivization.orthogonalLine ''
    ({Projectivization.mk ℝ (![0, 0, 1] : Fin 3 → ℝ) (by simp),
      Projectivization.mk ℝ (![0, 1, 0] : Fin 3 → ℝ) (by simp),
      Projectivization.mk ℝ (![0, 1, 1] : Fin 3 → ℝ) (by simp),
      Projectivization.mk ℝ (![1, 0, 0] : Fin 3 → ℝ) (by simp),
      Projectivization.mk ℝ (![1, 0, 1] : Fin 3 → ℝ) (by simp)} :
        Set (ℙ ℝ (Fin 3 → ℝ)))

/-- Definitional equality for `LineArrangement.fiveLineDoubleTripleArrangement`. -/
lemma fiveLineDoubleTripleArrangement_def :
    fiveLineDoubleTripleArrangement = Projectivization.orthogonalLine ''
      ({Projectivization.mk ℝ (![0, 0, 1] : Fin 3 → ℝ) (by simp),
        Projectivization.mk ℝ (![0, 1, 0] : Fin 3 → ℝ) (by simp),
        Projectivization.mk ℝ (![0, 1, 1] : Fin 3 → ℝ) (by simp),
        Projectivization.mk ℝ (![1, 0, 0] : Fin 3 → ℝ) (by simp),
        Projectivization.mk ℝ (![1, 0, 1] : Fin 3 → ℝ) (by simp)} :
          Set (ℙ ℝ (Fin 3 → ℝ))) :=
  (rfl)

private lemma fiveLineDoubleTripleArrangement_eq_range :
    fiveLineDoubleTripleArrangement =
      Projectivization.orthogonalLine '' Set.range fiveDualPt := by
  rw [fiveLineDoubleTripleArrangement_def]
  congr 1
  ext p
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp [fiveDualPt, fiveDualVec]

/-- `fiveLineDoubleTripleArrangement` is finite. -/
theorem finite_fiveLineDoubleTripleArrangement : fiveLineDoubleTripleArrangement.Finite := by
  rw [fiveLineDoubleTripleArrangement_eq_range]
  exact (Set.finite_range _).image _

/-- `fiveLineDoubleTripleArrangement` is a topological line arrangement in `ℙ ℝ (Fin 3 → ℝ)`. -/
theorem isTopologicalLineArrangement_fiveLineDoubleTripleArrangement :
    TopologicalSpace.IsTopologicalLineArrangement fiveLineDoubleTripleArrangement := by
  rw [fiveLineDoubleTripleArrangement_eq_range]
  exact Projectivization.isTopologicalLineArrangement_image_orthogonalLine _

/-- `fiveLineDoubleTripleArrangement` has cardinality `5`. -/
@[simp]
theorem ncard_fiveLineDoubleTripleArrangement : fiveLineDoubleTripleArrangement.ncard = 5 := by
  rw [fiveLineDoubleTripleArrangement_eq_range, ncard_image_orthogonalLine,
    Set.ncard_range_of_injective fiveDualPt_injective, Nat.card_eq_fintype_card,
    Fintype.card_fin]

private lemma mult_five_ord (i : Fin 4) :
    multiplicity fiveLineDoubleTripleArrangement (fiveOrdPt i) = 2 := by
  rw [fiveLineDoubleTripleArrangement_eq_range]
  let S : Fin 4 → Finset (Fin 5)
    | 0 => {1, 3}
    | 1 => {2, 3}
    | 2 => {1, 4}
    | 3 => {2, 4}
  have hcard : (S i).card = 2 := by
    fin_cases i <;> decide
  refine (multiplicity_image_orthogonalLine_range fiveDualPt fiveDualPt_injective
    (fiveOrdPt i) (S i) fun j ↦ ?_).trans hcard
  rw [fiveOrdPt, fiveDualPt, orthogonal_mk_iff]
  fin_cases i <;> fin_cases j <;> simp [S, fiveOrdVec, fiveDualVec]

private lemma mult_five_triple (i : Fin 2) :
    multiplicity fiveLineDoubleTripleArrangement (sevenQuadPt i) = 3 := by
  rw [fiveLineDoubleTripleArrangement_eq_range]
  let S : Fin 2 → Finset (Fin 5)
    | 0 => {0, 1, 2}
    | 1 => {0, 3, 4}
  have hcard : (S i).card = 3 := by
    fin_cases i <;> decide
  refine (multiplicity_image_orthogonalLine_range fiveDualPt fiveDualPt_injective
    (sevenQuadPt i) (S i) fun j ↦ ?_).trans hcard
  rw [sevenQuadPt, fiveDualPt, orthogonal_mk_iff]
  fin_cases i <;> fin_cases j <;> simp [S, sevenQuadVec, fiveDualVec]

private lemma sum_Icc_2_5 (g : ℕ → ℕ) :
    ∑ k ∈ Finset.Icc 2 5, g k = g 2 + g 3 + g 4 + g 5 := by
  have hIcc : Finset.Icc 2 5 = ({2, 3, 4, 5} : Finset ℕ) := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

private lemma five_counts_aux :
    pointCountOfMultiplicity fiveLineDoubleTripleArrangement 2 = 4 ∧
      pointCountOfMultiplicity fiveLineDoubleTripleArrangement 3 = 2 ∧
      pointCountOfMultiplicity fiveLineDoubleTripleArrangement 4 = 0 ∧
      pointCountOfMultiplicity fiveLineDoubleTripleArrangement 5 = 0 := by
  have hquad := choose_two_ncard_eq_sum_choose_two_mul_pointCount
    finite_fiveLineDoubleTripleArrangement
    isTopologicalLineArrangement_fiveLineDoubleTripleArrangement.isLineArrangement
  rw [ncard_fiveLineDoubleTripleArrangement, sum_Icc_2_5] at hquad
  have hc5 : (5 : ℕ).choose 2 = 10 := by decide
  have hc2 : (2 : ℕ).choose 2 = 1 := by decide
  have hc3 : (3 : ℕ).choose 2 = 3 := by decide
  have hc4 : (4 : ℕ).choose 2 = 6 := by decide
  rw [hc5, hc2, hc3, hc4] at hquad
  have ht2 := t_count_ge_of_range finite_fiveLineDoubleTripleArrangement
    isTopologicalLineArrangement_fiveLineDoubleTripleArrangement.isLineArrangement
    2 4 (by decide) fiveOrdPt fiveOrdPt_injective mult_five_ord
  have ht3 := t_count_ge_of_range finite_fiveLineDoubleTripleArrangement
    isTopologicalLineArrangement_fiveLineDoubleTripleArrangement.isLineArrangement
    3 2 (by decide) sevenQuadPt sevenQuadPt_injective mult_five_triple
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- The `2`-multiplicity vertex count of `fiveLineDoubleTripleArrangement` is `t_2 = 4`. -/
@[simp]
theorem pointCountOfMultiplicity_fiveLineDoubleTripleArrangement_two :
    pointCountOfMultiplicity fiveLineDoubleTripleArrangement 2 = 4 :=
  five_counts_aux.1

/-- The `3`-multiplicity vertex count of `fiveLineDoubleTripleArrangement` is `t_3 = 2`. -/
@[simp]
theorem pointCountOfMultiplicity_fiveLineDoubleTripleArrangement_three :
    pointCountOfMultiplicity fiveLineDoubleTripleArrangement 3 = 2 :=
  five_counts_aux.2.1

/-- Sharpness of `multiplicity ≤ k - 3` at `k = 5`: `fiveLineDoubleTripleArrangement` has
maximal multiplicity `3 = 5 - 2`, `t₂ = 4`, `t₃ = 2`, and violates Shnurnikov's inequality since
`4 + (3/2) * 2 = 7 < 8`. -/
theorem shnurnikov_fails_fiveLineDoubleTripleArrangement :
    ¬ ((8 : ℚ) + ∑ r ∈ Finset.Icc 4 fiveLineDoubleTripleArrangement.ncard,
        ((2 * (r : ℚ) - 15 / 2) *
          (pointCountOfMultiplicity fiveLineDoubleTripleArrangement r : ℚ)) ≤
      (pointCountOfMultiplicity fiveLineDoubleTripleArrangement 2 : ℚ) +
        (3 / 2 : ℚ) * (pointCountOfMultiplicity fiveLineDoubleTripleArrangement 3 : ℚ)) := by
  rw [ncard_fiveLineDoubleTripleArrangement]
  have hIcc : Finset.Icc 4 5 = ({4, 5} : Finset ℕ) := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_singleton,
    five_counts_aux.1, five_counts_aux.2.1, five_counts_aux.2.2.1, five_counts_aux.2.2.2]
  norm_num

end ConcreteRealArrangements

end LineArrangement
