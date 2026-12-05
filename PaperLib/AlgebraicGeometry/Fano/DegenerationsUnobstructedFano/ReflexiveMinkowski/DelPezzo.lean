module

public import PaperLib.AlgebraicGeometry.DegenerationsUnobstructedFano.ReflexiveMinkowski.Basic
public import Mathlib.Data.Int.Interval

import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.Linarith

/-!
# Planar Reflexive del Pezzo Polygons and Twelve-Point Duality

Explicit planar lattice polygons in $\mathbb{Q}^2$: the $\mathbb{P}^2$ Fano triangle, the Fano
diamond ($\mathbb{P}^1 \times \mathbb{P}^1$), the degree-$6$ del Pezzo hexagon, and the scaled
diamond $2 P_\diamond$. Establishes halfspace descriptions, explicit polar duals, Batyrev
reflexivity, twelve-point lattice-point counts, and non-reflexivity of $2 P_\diamond$ via
half-integral polar vertices.

## Main declarations

- `PaperLib.AlgebraicGeometry.intBox2`, `PaperLib.AlgebraicGeometry.rat_affine_le_of_mem`,
  `PaperLib.AlgebraicGeometry.int_affine_le_of_mem`,
  `PaperLib.AlgebraicGeometry.mem_intBox2_of_mem`.
- `PaperLib.AlgebraicGeometry.p2FanoVertices`, `PaperLib.AlgebraicGeometry.p2FanoPolytope`,
  `PaperLib.AlgebraicGeometry.p2FanoDualVertices`, `PaperLib.AlgebraicGeometry.p2FanoDualPolytope`,
  `PaperLib.AlgebraicGeometry.ratPolarDual_p2FanoPolytope`,
  `PaperLib.AlgebraicGeometry.isReflexiveRatPolytope_p2FanoPolytope`,
  `PaperLib.AlgebraicGeometry.isReflexiveRatPolytope_p2FanoDualPolytope`,
  `PaperLib.AlgebraicGeometry.card_p2FanoNonzero_add_dual`.
- `PaperLib.AlgebraicGeometry.fanoDiamondVertices`,
  `PaperLib.AlgebraicGeometry.fanoDiamondPolytope`,
  `PaperLib.AlgebraicGeometry.fanoDiamondDualVertices`,
  `PaperLib.AlgebraicGeometry.fanoDiamondDualPolytope`,
  `PaperLib.AlgebraicGeometry.ratPolarDual_fanoDiamondPolytope`,
  `PaperLib.AlgebraicGeometry.isReflexiveRatPolytope_fanoDiamondPolytope`,
  `PaperLib.AlgebraicGeometry.isReflexiveRatPolytope_fanoDiamondDualPolytope`,
  `PaperLib.AlgebraicGeometry.card_fanoDiamondNonzero_add_dual`.
- `PaperLib.AlgebraicGeometry.delPezzoHexagonVertices`,
  `PaperLib.AlgebraicGeometry.delPezzoHexagonPolytope`,
  `PaperLib.AlgebraicGeometry.delPezzoHexagonDualVertices`,
  `PaperLib.AlgebraicGeometry.delPezzoHexagonDualPolytope`,
  `PaperLib.AlgebraicGeometry.ratPolarDual_delPezzoHexagonPolytope`,
  `PaperLib.AlgebraicGeometry.isReflexiveRatPolytope_delPezzoHexagonPolytope`,
  `PaperLib.AlgebraicGeometry.isReflexiveRatPolytope_delPezzoHexagonDualPolytope`,
  `PaperLib.AlgebraicGeometry.card_delPezzoHexagonNonzero_add_dual`.
- `PaperLib.AlgebraicGeometry.scaledDiamondVertices`,
  `PaperLib.AlgebraicGeometry.scaledDiamondPolytope`,
  `PaperLib.AlgebraicGeometry.halfSquareRatVertices`,
  `PaperLib.AlgebraicGeometry.hasZeroInRadialInterior_scaledDiamondPolytope`,
  `PaperLib.AlgebraicGeometry.two_smul_e0_mem_scaledDiamondPolytope`,
  `PaperLib.AlgebraicGeometry.ratPolarDual_scaledDiamondPolytope`,
  `PaperLib.AlgebraicGeometry.halfSquareRatVertices_not_mem_range_intToRatVec`,
  `PaperLib.AlgebraicGeometry.halfSquareVertex_not_mem_range_intToRatVec`,
  `PaperLib.AlgebraicGeometry.not_isReflexiveRatPolytope_scaledDiamondPolytope`.
-/

public section

open Set AlgebraicGeometry
open scoped Pointwise

namespace PaperLib.AlgebraicGeometry

section PlanarDelPezzo
/-- Integer coordinate box $[a, b]^2 \subseteq \mathbb{Z}^2$ for planar lattice enumeration. -/
@[expose] def intBox2 (a b : ℤ) : Finset (Fin 2 → ℤ) :=
  Fintype.piFinset fun _ : Fin 2 ↦ Finset.Icc a b

/-- Definitional equation for `intBox2`. -/
theorem intBox2_def (a b : ℤ) : intBox2 a b = Fintype.piFinset fun _ : Fin 2 ↦ Finset.Icc a b := rfl

/-- Coordinatewise membership characterization for `intBox2 a b`. -/
@[simp, grind =] theorem mem_intBox2_iff {a b : ℤ} {m : Fin 2 → ℤ} :
    m ∈ intBox2 a b ↔ (a ≤ m 0 ∧ m 0 ≤ b) ∧ (a ≤ m 1 ∧ m 1 ≤ b) := by
  simp only [intBox2, Fintype.mem_piFinset, Finset.mem_Icc]
  exact ⟨fun h ↦ ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ i ↦ by fin_cases i <;> assumption⟩

/-- An integral linear inequality $a v_0 + b v_1 \le c$ holding on all vertices $v \in A$ extends
to every point $y \in \mathrm{conv}_{\mathbb{Q}}(\iota_2(A))$. -/
theorem rat_affine_le_of_mem {A : Finset (Fin 2 → ℤ)} (a b c : ℤ)
    (hA : ∀ v ∈ A, a * v 0 + b * v 1 ≤ c) {y : Fin 2 → ℚ}
    (hy : y ∈ ratLatticePolytope A) : (a : ℚ) * y 0 + (b : ℚ) * y 1 ≤ (c : ℚ) := by
  refine convexHull_min (s := intToRatVec 2 '' (A : Set (Fin 2 → ℤ)))
    (t := {z : Fin 2 → ℚ | (a : ℚ) * z 0 + (b : ℚ) * z 1 ≤ (c : ℚ)}) ?_ ?_ hy
  · rintro _ ⟨v, hv, rfl⟩
    have hvq : ((a * v 0 + b * v 1 : ℤ) : ℚ) ≤ c := by exact_mod_cast hA v hv
    push_cast at hvq; exact hvq
  · intro z₁ hz₁ z₂ hz₂ p q hp hq hpq
    simp only [mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hz₁ hz₂ ⊢
    calc (a : ℚ) * (p * z₁ 0 + q * z₂ 0) + (b : ℚ) * (p * z₁ 1 + q * z₂ 1)
        = p * ((a : ℚ) * z₁ 0 + (b : ℚ) * z₁ 1) + q * ((a : ℚ) * z₂ 0 + (b : ℚ) * z₂ 1) := by ring
      _ ≤ p * (c : ℚ) + q * (c : ℚ) :=
        add_le_add (mul_le_mul_of_nonneg_left hz₁ hp) (mul_le_mul_of_nonneg_left hz₂ hq)
      _ = (c : ℚ) := by rw [← add_mul, hpq, one_mul]

/-- An integral linear inequality $a v_0 + b v_1 \le c$ holding on all vertices $v \in A$ extends
to every lattice point $m \in \mathbb{Z}^2$ with
$\iota_2(m) \in \mathrm{conv}_{\mathbb{Q}}(\iota_2(A))$. -/
theorem int_affine_le_of_mem {A : Finset (Fin 2 → ℤ)} {a b c : ℤ}
    (hA : ∀ v ∈ A, a * v 0 + b * v 1 ≤ c) {m : Fin 2 → ℤ}
    (hm : intToRatVec 2 m ∈ ratLatticePolytope A) : a * m 0 + b * m 1 ≤ c := by
  have hq := rat_affine_le_of_mem a b c hA hm
  exact_mod_cast (by push_cast; exact hq : ((a * m 0 + b * m 1 : ℤ) : ℚ) ≤ (c : ℚ))

/-- If $A \subseteq [a, b]^2$, then every lattice point in $\mathrm{conv}_{\mathbb{Q}}(\iota_2(A))$
lies in $[a, b]^2$. -/
theorem mem_intBox2_of_mem {A : Finset (Fin 2 → ℤ)} {a b : ℤ} (hA : A ⊆ intBox2 a b)
    {m : Fin 2 → ℤ} (hm : intToRatVec 2 m ∈ ratLatticePolytope A) : m ∈ intBox2 a b := by
  rw [mem_intBox2_iff]
  have h0l := int_affine_le_of_mem (a := -1) (b := 0) (c := -a)
    (fun v hv ↦ by have h := (mem_intBox2_iff.mp (hA hv)).1.1; omega) hm
  have h0u := int_affine_le_of_mem (a := 1) (b := 0) (c := b)
    (fun v hv ↦ by have h := (mem_intBox2_iff.mp (hA hv)).1.2; omega) hm
  have h1l := int_affine_le_of_mem (a := 0) (b := -1) (c := -a)
    (fun v hv ↦ by have h := (mem_intBox2_iff.mp (hA hv)).2.1; omega) hm
  have h1u := int_affine_le_of_mem (a := 0) (b := 1) (c := b)
    (fun v hv ↦ by have h := (mem_intBox2_iff.mp (hA hv)).2.2; omega) hm
  exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

private lemma zero_mem_of_antipodal {A : Finset (Fin 2 → ℤ)} {v : Fin 2 → ℤ}
    (hv : v ∈ A) (hneg : -v ∈ A) : (0 : Fin 2 → ℚ) ∈ ratLatticePolytope A := by
  have hmid := (convex_ratLatticePolytope A) (intToRatVec_mem_ratLatticePolytope hv)
    (intToRatVec_mem_ratLatticePolytope hneg) (a := (1 / 2 : ℚ)) (b := (1 / 2 : ℚ))
    (by norm_num) (by norm_num) (by norm_num)
  rwa [show (1 / 2 : ℚ) • intToRatVec 2 v + (1 / 2 : ℚ) • intToRatVec 2 (-v) = 0 by
    ext j; simp] at hmid

private lemma cone_two_mem_of_zero_mem {A : Finset (Fin 2 → ℤ)}
    (h0 : (0 : Fin 2 → ℚ) ∈ ratLatticePolytope A) (u v : Fin 2 → ℤ) (hu : u ∈ A) (hv : v ∈ A)
    (a b : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) {y : Fin 2 → ℚ}
    (hy : a • intToRatVec 2 u + b • intToRatVec 2 v = y) : y ∈ ratLatticePolytope A := by
  let w : Fin 3 → ℚ := ![a, b, 1 - a - b]
  let pts : Fin 3 → (Fin 2 → ℚ) := ![intToRatVec 2 u, intToRatVec 2 v, 0]
  have hw : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w i := fun i _ ↦ by
    fin_cases i <;> dsimp [w] <;> linarith
  have hpts : ∀ i ∈ (Finset.univ : Finset (Fin 3)), pts i ∈ ratLatticePolytope A := fun i _ ↦ by
    fin_cases i; exacts [intToRatVec_mem_ratLatticePolytope hu,
      intToRatVec_mem_ratLatticePolytope hv, h0]
  have hcomb := (convex_ratLatticePolytope A).sum_mem hw (by simp [Fin.sum_univ_three, w]) hpts
  rwa [show ∑ i : Fin 3, w i • pts i = y by rw [← hy]; simp [Fin.sum_univ_three, w, pts]] at hcomb

private lemma isReflexive_of_polar {A Adual : Finset (Fin 2 → ℤ)}
    (h0 : (0 : Fin 2 → ℚ) ∈ ratLatticePolytope A)
    (hdual : ratPolarDual (ratLatticePolytope A) = ratLatticePolytope Adual) :
    IsReflexiveRatPolytope (ratLatticePolytope A) :=
  ⟨⟨A, rfl⟩, by rw [← ratPolarDual_ratPolarDual_ratLatticePolytope A h0, hdual]; exact
    hasZeroInRadialInterior_ratPolarDual_ratLatticePolytope Adual, ⟨Adual, hdual⟩⟩

private lemma comb_fin_mem {n : ℕ} {A : Finset (Fin 2 → ℤ)} (w : Fin n → ℚ)
    (v : Fin n → (Fin 2 → ℤ)) (hw0 : ∀ i : Fin n, 0 ≤ w i) (hw1 : ∑ i : Fin n, w i = 1)
    (hv : ∀ i : Fin n, v i ∈ A) {y : Fin 2 → ℚ}
    (hy : ∑ i : Fin n, w i • intToRatVec 2 (v i) = y) : y ∈ ratLatticePolytope A :=
  hy ▸ (convex_ratLatticePolytope A).sum_mem (fun i _ ↦ hw0 i) hw1
    (fun i _ ↦ intToRatVec_mem_ratLatticePolytope (hv i))

/-- Vertex set $\{(1, 0), (0, 1), (-1, -1)\} \subseteq \mathbb{Z}^2$ of $P_{\mathbb{P}^2}$. -/
abbrev p2FanoVertices : Finset (Fin 2 → ℤ) := {![1, 0], ![0, 1], ![-1, -1]}

/-- The $\mathbb{P}^2$ Fano triangle $P_{\mathbb{P}^2} \subseteq \mathbb{Q}^2$. -/
@[expose] def p2FanoPolytope : Set (Fin 2 → ℚ) := ratLatticePolytope p2FanoVertices

/-- Definitional equation for `p2FanoPolytope`. -/
theorem p2FanoPolytope_def : p2FanoPolytope = ratLatticePolytope p2FanoVertices := rfl

/-- Vertex set $\{(2, -1), (-1, 2), (-1, -1)\} \subseteq \mathbb{Z}^2$ of
$P_{\mathbb{P}^2}^\circ$. -/
abbrev p2FanoDualVertices : Finset (Fin 2 → ℤ) := {![2, -1], ![-1, 2], ![-1, -1]}

/-- Polar Fano triangle $P_{\mathbb{P}^2}^\circ \subseteq \mathbb{Q}^2$. -/
@[expose] def p2FanoDualPolytope : Set (Fin 2 → ℚ) := ratLatticePolytope p2FanoDualVertices

/-- Definitional equation for `p2FanoDualPolytope`. -/
theorem p2FanoDualPolytope_def : p2FanoDualPolytope = ratLatticePolytope p2FanoDualVertices := rfl

/-- Halfspace characterization of $P_{\mathbb{P}^2}^\circ$. -/
theorem mem_p2FanoDualPolytope_iff {y : Fin 2 → ℚ} :
    y ∈ p2FanoDualPolytope ↔ -1 ≤ y 0 ∧ -1 ≤ y 1 ∧ y 0 + y 1 ≤ 1 :=
  ⟨fun hy ↦ ⟨by have h := rat_affine_le_of_mem (-1) 0 1 (by decide) hy; push_cast at h; linarith,
      by have h := rat_affine_le_of_mem 0 (-1) 1 (by decide) hy; push_cast at h; linarith,
      by have h := rat_affine_le_of_mem 1 1 1 (by decide) hy; push_cast at h; linarith⟩,
    fun ⟨hy0, hy1, hysum⟩ ↦ comb_fin_mem
      ![(y 0 + 1) / 3, (y 1 + 1) / 3, (1 - y 0 - y 1) / 3] ![![2, -1], ![-1, 2], ![-1, -1]]
      (fun i ↦ by fin_cases i <;> simp <;> linarith) (by simp [Fin.sum_univ_three]; ring)
      (fun i ↦ by fin_cases i <;> decide)
      (by ext j; fin_cases j <;> simp [Fin.sum_univ_three] <;> ring)⟩

/-- Explicit polar duality $P_{\mathbb{P}^2}^\circ = \mathrm{conv}_{\mathbb{Q}}\{(2,-1), (-1,2),
(-1,-1)\}$. -/
@[simp, grind =] theorem ratPolarDual_p2FanoPolytope :
    ratPolarDual p2FanoPolytope = p2FanoDualPolytope := by
  rw [p2FanoPolytope_def, ratPolarDual_ratLatticePolytope]; ext y; rw [mem_p2FanoDualPolytope_iff]
  simp only [mem_ofPred_eq, p2FanoVertices, Finset.mem_insert, Finset.mem_singleton,
    forall_eq_or_imp, forall_eq, Fin.sum_univ_two, dotProduct, intToRatVec_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one, Int.cast_zero, Int.cast_neg,
    one_mul, zero_mul, neg_one_mul, add_zero, zero_add]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, by linarith⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, by linarith⟩⟩

/-- The $\mathbb{P}^2$ Fano triangle $P_{\mathbb{P}^2}$ is a reflexive lattice polygon. -/
theorem isReflexiveRatPolytope_p2FanoPolytope : IsReflexiveRatPolytope p2FanoPolytope :=
  isReflexive_of_polar (comb_fin_mem ![1 / 3, 1 / 3, 1 / 3] ![![1, 0], ![0, 1], ![-1, -1]]
    (fun i ↦ by fin_cases i <;> norm_num) (by simp [Fin.sum_univ_three]; norm_num)
    (fun i ↦ by fin_cases i <;> decide) (by ext j; fin_cases j <;> simp [Fin.sum_univ_three]))
    ratPolarDual_p2FanoPolytope

/-- The polar triangle $P_{\mathbb{P}^2}^\circ$ is a reflexive lattice polygon. -/
theorem isReflexiveRatPolytope_p2FanoDualPolytope : IsReflexiveRatPolytope p2FanoDualPolytope := by
  rw [← ratPolarDual_p2FanoPolytope]; exact isReflexiveRatPolytope_p2FanoPolytope.ratPolarDual

/-- Nonzero lattice points of $P_{\mathbb{P}^2}^\circ$. -/
def p2FanoDualNonzeroPts : Finset (Fin 2 → ℤ) :=
  (intBox2 (-1) 2).filter fun m ↦ m 0 + m 1 ≤ 1 ∧ m ≠ 0

/-- Definitional equation for `p2FanoDualNonzeroPts`. -/
theorem p2FanoDualNonzeroPts_def :
    p2FanoDualNonzeroPts = (intBox2 (-1) 2).filter fun m ↦ m 0 + m 1 ≤ 1 ∧ m ≠ 0 := by rfl

/-- The nonzero lattice points of $P_{\mathbb{P}^2}$ are precisely its $3$ vertices. -/
theorem mem_p2FanoVertices_iff_mem_and_ne_zero {m : Fin 2 → ℤ} :
    m ∈ p2FanoVertices ↔ intToRatVec 2 m ∈ p2FanoPolytope ∧ m ≠ 0 :=
  ⟨fun hm ↦ ⟨intToRatVec_mem_ratLatticePolytope hm, (by decide : ∀ x ∈ p2FanoVertices, x ≠ 0) m hm⟩,
    fun ⟨hm, hne⟩ ↦ (by decide : ∀ x ∈ intBox2 (-1) 1, -2 * x 0 + 1 * x 1 ≤ 1 →
      1 * x 0 + -2 * x 1 ≤ 1 → 1 * x 0 + 1 * x 1 ≤ 1 → x ≠ 0 → x ∈ p2FanoVertices) m
      (mem_intBox2_of_mem (by decide) hm) (int_affine_le_of_mem (by decide) hm)
      (int_affine_le_of_mem (by decide) hm) (int_affine_le_of_mem (by decide) hm) hne⟩

/-- Membership in `p2FanoDualNonzeroPts` characterizes nonzero lattice points of
$P_{\mathbb{P}^2}^\circ$. -/
theorem mem_p2FanoDualNonzeroPts_iff {m : Fin 2 → ℤ} :
    m ∈ p2FanoDualNonzeroPts ↔ intToRatVec 2 m ∈ p2FanoDualPolytope ∧ m ≠ 0 := by
  simp only [p2FanoDualNonzeroPts, Finset.mem_filter, mem_intBox2_iff, mem_p2FanoDualPolytope_iff,
    intToRatVec_apply]
  refine ⟨fun ⟨⟨⟨h0l, _⟩, ⟨h1l, _⟩⟩, hsum, hne⟩ ↦ ⟨⟨by exact_mod_cast h0l, by exact_mod_cast h1l,
    by exact_mod_cast hsum⟩, hne⟩, fun ⟨⟨h0l, h1l, hsum⟩, hne⟩ ↦ ?_⟩
  have h0l' : -1 ≤ m 0 := by exact_mod_cast h0l
  have h1l' : -1 ≤ m 1 := by exact_mod_cast h1l
  have hsum' : m 0 + m 1 ≤ 1 :=
    by exact_mod_cast (by push_cast; exact hsum : ((m 0 + m 1 : ℤ) : ℚ) ≤ 1)
  exact ⟨⟨⟨h0l', by omega⟩, ⟨h1l', by omega⟩⟩, hsum', hne⟩

/-- Cardinality of the nonzero lattice point set of $P_{\mathbb{P}^2}$. -/
theorem card_p2FanoVertices : p2FanoVertices.card = 3 := by decide

/-- Cardinality of the nonzero lattice point set of $P_{\mathbb{P}^2}^\circ$. -/
@[simp, grind =] theorem card_p2FanoDualNonzeroPts : p2FanoDualNonzeroPts.card = 9 := by decide

/-- Twelve-point duality for $(P_{\mathbb{P}^2}, P_{\mathbb{P}^2}^\circ)$: $3 + 9 = 12$. -/
theorem card_p2FanoNonzero_add_dual :
    p2FanoVertices.card + p2FanoDualNonzeroPts.card = 12 := by decide

/-- Vertex set $\{(\pm 1, 0), (0, \pm 1)\} \subseteq \mathbb{Z}^2$ of $P_\diamond$. -/
abbrev fanoDiamondVertices : Finset (Fin 2 → ℤ) := {![1, 0], ![-1, 0], ![0, 1], ![0, -1]}

/-- Fano diamond $P_\diamond \subseteq \mathbb{Q}^2$. -/
@[expose] def fanoDiamondPolytope : Set (Fin 2 → ℚ) := ratLatticePolytope fanoDiamondVertices

/-- Definitional equation for `fanoDiamondPolytope`. -/
theorem fanoDiamondPolytope_def :
    fanoDiamondPolytope = ratLatticePolytope fanoDiamondVertices := rfl

/-- Vertex set $\{(\pm 1, \pm 1)\} \subseteq \mathbb{Z}^2$ of $P_\diamond^\circ$. -/
abbrev fanoDiamondDualVertices : Finset (Fin 2 → ℤ) := {![1, 1], ![1, -1], ![-1, 1], ![-1, -1]}

/-- Polar square $P_\diamond^\circ \subseteq \mathbb{Q}^2$. -/
@[expose] def fanoDiamondDualPolytope : Set (Fin 2 → ℚ) :=
  ratLatticePolytope fanoDiamondDualVertices

/-- Definitional equation for `fanoDiamondDualPolytope`. -/
theorem fanoDiamondDualPolytope_def :
    fanoDiamondDualPolytope = ratLatticePolytope fanoDiamondDualVertices := rfl

/-- Box characterization of $P_\diamond^\circ = [-1, 1]^2$. -/
theorem mem_fanoDiamondDualPolytope_iff {y : Fin 2 → ℚ} :
    y ∈ fanoDiamondDualPolytope ↔ (-1 ≤ y 0 ∧ y 0 ≤ 1) ∧ (-1 ≤ y 1 ∧ y 1 ≤ 1) :=
  ⟨fun hy ↦ ⟨⟨by have h := rat_affine_le_of_mem (-1) 0 1 (by decide) hy; push_cast at h; linarith,
      by have h := rat_affine_le_of_mem 1 0 1 (by decide) hy; push_cast at h; linarith⟩,
      ⟨by have h := rat_affine_le_of_mem 0 (-1) 1 (by decide) hy; push_cast at h; linarith,
      by have h := rat_affine_le_of_mem 0 1 1 (by decide) hy; push_cast at h; linarith⟩⟩,
    fun ⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩ ↦ comb_fin_mem
      ![(1 + y 0) * (1 + y 1) / 4, (1 + y 0) * (1 - y 1) / 4,
        (1 - y 0) * (1 + y 1) / 4, (1 - y 0) * (1 - y 1) / 4]
      ![![1, 1], ![1, -1], ![-1, 1], ![-1, -1]]
      (fun i ↦ by fin_cases i <;> simp <;> nlinarith) (by simp [Fin.sum_univ_four]; ring)
      (fun i ↦ by fin_cases i <;> decide)
      (by ext j; fin_cases j <;> simp [Fin.sum_univ_four] <;> ring)⟩

/-- Explicit polar duality $P_\diamond^\circ = \mathrm{conv}_{\mathbb{Q}}\{(\pm 1, \pm 1)\}$. -/
@[simp, grind =] theorem ratPolarDual_fanoDiamondPolytope :
    ratPolarDual fanoDiamondPolytope = fanoDiamondDualPolytope := by
  rw [fanoDiamondPolytope_def, ratPolarDual_ratLatticePolytope]
  ext y; rw [mem_fanoDiamondDualPolytope_iff]
  simp only [mem_ofPred_eq, fanoDiamondVertices, Finset.mem_insert, Finset.mem_singleton,
    forall_eq_or_imp, forall_eq, Fin.sum_univ_two, dotProduct, intToRatVec_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one, Int.cast_zero, Int.cast_neg,
    one_mul, zero_mul, neg_one_mul, add_zero, zero_add]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨h1, by linarith⟩, ⟨h3, by linarith⟩⟩,
    fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨h1, by linarith, h3, by linarith⟩⟩

/-- The Fano diamond $P_\diamond$ is a reflexive lattice polygon. -/
theorem isReflexiveRatPolytope_fanoDiamondPolytope : IsReflexiveRatPolytope fanoDiamondPolytope :=
  isReflexive_of_polar (zero_mem_of_antipodal (v := ![1, 0]) (by decide) (by decide))
    ratPolarDual_fanoDiamondPolytope

/-- The polar square $P_\diamond^\circ$ is a reflexive lattice polygon. -/
theorem isReflexiveRatPolytope_fanoDiamondDualPolytope :
    IsReflexiveRatPolytope fanoDiamondDualPolytope := by
  rw [← ratPolarDual_fanoDiamondPolytope]
  exact isReflexiveRatPolytope_fanoDiamondPolytope.ratPolarDual

/-- Nonzero lattice points of $P_\diamond^\circ$. -/
def fanoDiamondDualNonzeroPts : Finset (Fin 2 → ℤ) := (intBox2 (-1) 1).filter fun m ↦ m ≠ 0

/-- Definitional equation for `fanoDiamondDualNonzeroPts`. -/
theorem fanoDiamondDualNonzeroPts_def :
    fanoDiamondDualNonzeroPts = (intBox2 (-1) 1).filter fun m ↦ m ≠ 0 := by rfl

/-- The nonzero lattice points of $P_\diamond$ are precisely its $4$ vertices. -/
theorem mem_fanoDiamondVertices_iff_mem_and_ne_zero {m : Fin 2 → ℤ} :
    m ∈ fanoDiamondVertices ↔ intToRatVec 2 m ∈ fanoDiamondPolytope ∧ m ≠ 0 :=
  ⟨fun hm ↦ ⟨intToRatVec_mem_ratLatticePolytope hm,
      (by decide : ∀ x ∈ fanoDiamondVertices, x ≠ 0) m hm⟩,
    fun ⟨hm, hne⟩ ↦ (by decide : ∀ x ∈ intBox2 (-1) 1, 1 * x 0 + 1 * x 1 ≤ 1 →
      1 * x 0 + -1 * x 1 ≤ 1 → -1 * x 0 + 1 * x 1 ≤ 1 → -1 * x 0 + -1 * x 1 ≤ 1 →
      x ≠ 0 → x ∈ fanoDiamondVertices) m
      (mem_intBox2_of_mem (by decide) hm) (int_affine_le_of_mem (by decide) hm)
      (int_affine_le_of_mem (by decide) hm) (int_affine_le_of_mem (by decide) hm)
      (int_affine_le_of_mem (by decide) hm) hne⟩

/-- Membership in `fanoDiamondDualNonzeroPts` characterizes nonzero lattice points of
$P_\diamond^\circ$. -/
theorem mem_fanoDiamondDualNonzeroPts_iff {m : Fin 2 → ℤ} :
    m ∈ fanoDiamondDualNonzeroPts ↔ intToRatVec 2 m ∈ fanoDiamondDualPolytope ∧ m ≠ 0 := by
  simp only [fanoDiamondDualNonzeroPts, Finset.mem_filter, mem_intBox2_iff,
    mem_fanoDiamondDualPolytope_iff, intToRatVec_apply]
  exact ⟨fun ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, hne⟩ ↦
    ⟨⟨⟨by exact_mod_cast a, by exact_mod_cast b⟩, ⟨by exact_mod_cast c, by exact_mod_cast d⟩⟩, hne⟩,
    fun ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, hne⟩ ↦
    ⟨⟨⟨by exact_mod_cast a, by exact_mod_cast b⟩, ⟨by exact_mod_cast c, by exact_mod_cast d⟩⟩, hne⟩⟩

/-- Cardinality of the nonzero lattice point set of $P_\diamond$. -/
theorem card_fanoDiamondVertices : fanoDiamondVertices.card = 4 := by decide

/-- Cardinality of the nonzero lattice point set of $P_\diamond^\circ$. -/
@[simp, grind =] theorem card_fanoDiamondDualNonzeroPts : fanoDiamondDualNonzeroPts.card = 8 := by
  decide

/-- Twelve-point duality for $(P_\diamond, P_\diamond^\circ)$: $4 + 8 = 12$. -/
theorem card_fanoDiamondNonzero_add_dual :
    fanoDiamondVertices.card + fanoDiamondDualNonzeroPts.card = 12 := by decide

/-- Vertex set $\{\pm(1, 0), \pm(0, 1), \pm(1, 1)\} \subseteq \mathbb{Z}^2$ of
$P_{\mathrm{hex}}$. -/
abbrev delPezzoHexagonVertices : Finset (Fin 2 → ℤ) :=
  {![1, 0], ![-1, 0], ![0, 1], ![0, -1], ![1, 1], ![-1, -1]}

/-- Degree-$6$ del Pezzo hexagon $P_{\mathrm{hex}} \subseteq \mathbb{Q}^2$. -/
@[expose] def delPezzoHexagonPolytope : Set (Fin 2 → ℚ) :=
  ratLatticePolytope delPezzoHexagonVertices

/-- Definitional equation for `delPezzoHexagonPolytope`. -/
theorem delPezzoHexagonPolytope_def :
    delPezzoHexagonPolytope = ratLatticePolytope delPezzoHexagonVertices := rfl

/-- Vertex set $\{\pm(1, 0), \pm(0, 1), \pm(1, -1)\} \subseteq \mathbb{Z}^2$ of
$P_{\mathrm{hex}}^\circ$. -/
abbrev delPezzoHexagonDualVertices : Finset (Fin 2 → ℤ) :=
  {![1, 0], ![-1, 0], ![0, 1], ![0, -1], ![1, -1], ![-1, 1]}

/-- Polar degree-$6$ del Pezzo hexagon $P_{\mathrm{hex}}^\circ \subseteq \mathbb{Q}^2$. -/
@[expose] def delPezzoHexagonDualPolytope : Set (Fin 2 → ℚ) :=
  ratLatticePolytope delPezzoHexagonDualVertices

/-- Definitional equation for `delPezzoHexagonDualPolytope`. -/
theorem delPezzoHexagonDualPolytope_def :
    delPezzoHexagonDualPolytope = ratLatticePolytope delPezzoHexagonDualVertices := rfl

/-- Halfspace characterization of $P_{\mathrm{hex}}^\circ$. -/
theorem mem_delPezzoHexagonDualPolytope_iff {y : Fin 2 → ℚ} :
    y ∈ delPezzoHexagonDualPolytope ↔
      (-1 ≤ y 0 ∧ y 0 ≤ 1) ∧ (-1 ≤ y 1 ∧ y 1 ≤ 1) ∧ (-1 ≤ y 0 + y 1 ∧ y 0 + y 1 ≤ 1) := by
  refine ⟨fun hy ↦
    ⟨⟨by have h := rat_affine_le_of_mem (-1) 0 1 (by decide) hy; push_cast at h; linarith,
      by have h := rat_affine_le_of_mem 1 0 1 (by decide) hy; push_cast at h; linarith⟩,
      ⟨by have h := rat_affine_le_of_mem 0 (-1) 1 (by decide) hy; push_cast at h; linarith,
      by have h := rat_affine_le_of_mem 0 1 1 (by decide) hy; push_cast at h; linarith⟩,
      ⟨by have h := rat_affine_le_of_mem (-1) (-1) 1 (by decide) hy; push_cast at h; linarith,
      by have h := rat_affine_le_of_mem 1 1 1 (by decide) hy; push_cast at h; linarith⟩⟩,
    fun ⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩, ⟨hsl, hsu⟩⟩ ↦ ?_⟩
  have h0mem : (0 : Fin 2 → ℚ) ∈ delPezzoHexagonDualPolytope :=
    zero_mem_of_antipodal (v := ![1, 0]) (by decide) (by decide)
  by_cases hy0 : 0 ≤ y 0
  · by_cases hy1 : 0 ≤ y 1
    · exact cone_two_mem_of_zero_mem h0mem ![1, 0] ![0, 1] (by decide) (by decide)
        (y 0) (y 1) hy0 hy1 hsu (by ext j; fin_cases j <;> simp)
    · by_cases hsum : 0 ≤ y 0 + y 1
      · exact cone_two_mem_of_zero_mem h0mem ![1, 0] ![1, -1] (by decide) (by decide)
          (y 0 + y 1) (-y 1) hsum (by linarith) (by linarith) (by ext j; fin_cases j <;> simp)
      · exact cone_two_mem_of_zero_mem h0mem ![1, -1] ![0, -1] (by decide) (by decide)
          (y 0) (-y 0 - y 1) hy0 (by linarith) (by linarith) (by ext j; fin_cases j <;> simp)
  · by_cases hy1 : 0 ≤ y 1
    · by_cases hsum : 0 ≤ y 0 + y 1
      · exact cone_two_mem_of_zero_mem h0mem ![-1, 1] ![0, 1] (by decide) (by decide)
          (-y 0) (y 0 + y 1) (by linarith) hsum (by linarith) (by ext j; fin_cases j <;> simp)
      · exact cone_two_mem_of_zero_mem h0mem ![-1, 0] ![-1, 1] (by decide) (by decide)
          (-y 0 - y 1) (y 1) (by linarith) hy1 (by linarith) (by ext j; fin_cases j <;> simp)
    · exact cone_two_mem_of_zero_mem h0mem ![-1, 0] ![0, -1] (by decide) (by decide)
        (-y 0) (-y 1) (by linarith) (by linarith) (by linarith) (by ext j; fin_cases j <;> simp)

/-- Explicit polar duality $P_{\mathrm{hex}}^\circ = \mathrm{conv}_{\mathbb{Q}}\{\pm(1, 0),
\pm(0, 1), \pm(1, -1)\}$. -/
@[simp, grind =] theorem ratPolarDual_delPezzoHexagonPolytope :
    ratPolarDual delPezzoHexagonPolytope = delPezzoHexagonDualPolytope := by
  rw [delPezzoHexagonPolytope_def, ratPolarDual_ratLatticePolytope]
  ext y; rw [mem_delPezzoHexagonDualPolytope_iff]
  simp only [mem_ofPred_eq, delPezzoHexagonVertices, Finset.mem_insert, Finset.mem_singleton,
    forall_eq_or_imp, forall_eq, Fin.sum_univ_two, dotProduct, intToRatVec_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one, Int.cast_zero, Int.cast_neg,
    one_mul, zero_mul, neg_one_mul, add_zero, zero_add]
  exact ⟨fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨⟨h1, by linarith⟩, ⟨h3, by linarith⟩, ⟨h5, by linarith⟩⟩,
    fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩⟩ ↦ ⟨h1, by linarith, h3, by linarith, h5, by linarith⟩⟩

private lemma zero_mem_delPezzoHexagonPolytope : (0 : Fin 2 → ℚ) ∈ delPezzoHexagonPolytope :=
  zero_mem_of_antipodal (v := ![1, 0]) (by decide) (by decide)

/-- The degree-$6$ del Pezzo hexagon $P_{\mathrm{hex}}$ is a reflexive lattice polygon. -/
theorem isReflexiveRatPolytope_delPezzoHexagonPolytope :
    IsReflexiveRatPolytope delPezzoHexagonPolytope :=
  isReflexive_of_polar zero_mem_delPezzoHexagonPolytope ratPolarDual_delPezzoHexagonPolytope

/-- The polar hexagon $P_{\mathrm{hex}}^\circ$ is a reflexive lattice polygon. -/
theorem isReflexiveRatPolytope_delPezzoHexagonDualPolytope :
    IsReflexiveRatPolytope delPezzoHexagonDualPolytope := by
  rw [← ratPolarDual_delPezzoHexagonPolytope]
  exact isReflexiveRatPolytope_delPezzoHexagonPolytope.ratPolarDual

/-- The nonzero lattice points of $P_{\mathrm{hex}}$ are precisely its $6$ vertices. -/
theorem mem_delPezzoHexagonVertices_iff_mem_and_ne_zero {m : Fin 2 → ℤ} :
    m ∈ delPezzoHexagonVertices ↔ intToRatVec 2 m ∈ delPezzoHexagonPolytope ∧ m ≠ 0 :=
  ⟨fun hm ↦ ⟨intToRatVec_mem_ratLatticePolytope hm,
      (by decide : ∀ x ∈ delPezzoHexagonVertices, x ≠ 0) m hm⟩,
    fun ⟨hm, hne⟩ ↦ (by decide : ∀ x ∈ intBox2 (-1) 1, 1 * x 0 + -1 * x 1 ≤ 1 →
      -1 * x 0 + 1 * x 1 ≤ 1 → x ≠ 0 → x ∈ delPezzoHexagonVertices) m
      (mem_intBox2_of_mem (by decide) hm) (int_affine_le_of_mem (by decide) hm)
      (int_affine_le_of_mem (by decide) hm) hne⟩

/-- The nonzero lattice points of $P_{\mathrm{hex}}^\circ$ are precisely its $6$ vertices. -/
theorem mem_delPezzoHexagonDualVertices_iff_mem_and_ne_zero {m : Fin 2 → ℤ} :
    m ∈ delPezzoHexagonDualVertices ↔ intToRatVec 2 m ∈ delPezzoHexagonDualPolytope ∧ m ≠ 0 :=
  ⟨fun hm ↦ ⟨intToRatVec_mem_ratLatticePolytope hm,
      (by decide : ∀ x ∈ delPezzoHexagonDualVertices, x ≠ 0) m hm⟩,
    fun ⟨hm, hne⟩ ↦ (by decide : ∀ x ∈ intBox2 (-1) 1, 1 * x 0 + 1 * x 1 ≤ 1 →
      -1 * x 0 + -1 * x 1 ≤ 1 → x ≠ 0 → x ∈ delPezzoHexagonDualVertices) m
      (mem_intBox2_of_mem (by decide) hm) (int_affine_le_of_mem (by decide) hm)
      (int_affine_le_of_mem (by decide) hm) hne⟩

/-- Cardinality of the nonzero lattice point set of $P_{\mathrm{hex}}$. -/
theorem card_delPezzoHexagonVertices : delPezzoHexagonVertices.card = 6 := by decide

/-- Cardinality of the nonzero lattice point set of $P_{\mathrm{hex}}^\circ$. -/
theorem card_delPezzoHexagonDualVertices : delPezzoHexagonDualVertices.card = 6 := by decide

/-- Twelve-point duality for $(P_{\mathrm{hex}}, P_{\mathrm{hex}}^\circ)$: $6 + 6 = 12$. -/
theorem card_delPezzoHexagonNonzero_add_dual :
    delPezzoHexagonVertices.card + delPezzoHexagonDualVertices.card = 12 := by decide

/-- Vertex set $\{(\pm 2, 0), (0, \pm 2)\} \subseteq \mathbb{Z}^2$ of $2 P_\diamond$. -/
abbrev scaledDiamondVertices : Finset (Fin 2 → ℤ) := {![2, 0], ![-2, 0], ![0, 2], ![0, -2]}

/-- Scaled diamond $2 P_\diamond \subseteq \mathbb{Q}^2$. -/
@[expose] def scaledDiamondPolytope : Set (Fin 2 → ℚ) :=
  ratLatticePolytope scaledDiamondVertices

/-- Definitional equation for `scaledDiamondPolytope`. -/
theorem scaledDiamondPolytope_def :
    scaledDiamondPolytope = ratLatticePolytope scaledDiamondVertices := rfl

/-- Half-integral vertex set $\{(\pm 1/2, \pm 1/2)\} \subseteq \mathbb{Q}^2$ of
$(2 P_\diamond)^\circ$. -/
abbrev halfSquareRatVertices : Finset (Fin 2 → ℚ) :=
  {![1 / 2, 1 / 2], ![1 / 2, -1 / 2], ![-1 / 2, 1 / 2], ![-1 / 2, -1 / 2]}

/-- The scaled diamond $2 P_\diamond$ equals the factor-$2$ dilation of $P_\diamond$. -/
theorem scaledDiamondPolytope_eq_two_smul :
    scaledDiamondPolytope = (2 : ℚ) • fanoDiamondPolytope := by
  have himg : scaledDiamondVertices = fanoDiamondVertices.image ((2 : ℤ) • ·) := by decide
  rw [scaledDiamondPolytope_def, fanoDiamondPolytope_def, ratLatticePolytope_def,
    ratLatticePolytope_def, ← convexHull_smul, himg, Finset.coe_image]
  refine congrArg (convexHull ℚ) (Subset.antisymm ?_ ?_)
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨intToRatVec 2 v, ⟨v, hv, rfl⟩, by ext i; simp⟩
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨(2 : ℤ) • v, ⟨v, hv, rfl⟩, by ext i; simp⟩

/-- The scaled diamond $2 P_\diamond$ contains $0$ in its radial interior. -/
theorem hasZeroInRadialInterior_scaledDiamondPolytope :
    HasZeroInRadialInterior ℚ scaledDiamondPolytope := by
  rw [scaledDiamondPolytope_eq_two_smul]; intro x
  obtain ⟨ε, hε, hmem⟩ := isReflexiveRatPolytope_fanoDiamondPolytope.2.1 x
  exact ⟨2 * ε, mul_pos zero_lt_two hε, by rw [mul_smul]; exact smul_mem_smul_set hmem⟩

/-- The scaled diamond $2 P_\diamond$ contains $2 \cdot \iota_2(1, 0)$ for $(1, 0) \neq 0$. -/
theorem two_smul_e0_mem_scaledDiamondPolytope :
    (2 : ℚ) • intToRatVec 2 ![1, 0] ∈ scaledDiamondPolytope := by
  rw [scaledDiamondPolytope_eq_two_smul]
  exact smul_mem_smul_set (intToRatVec_mem_ratLatticePolytope (by decide))

/-- Polar dual $(2 P_\diamond)^\circ = \mathrm{conv}_{\mathbb{Q}}\{(\pm 1/2, \pm 1/2)\}$. -/
theorem ratPolarDual_scaledDiamondPolytope :
    ratPolarDual scaledDiamondPolytope =
      convexHull ℚ (halfSquareRatVertices : Set (Fin 2 → ℚ)) := by
  have hhalf : (halfSquareRatVertices : Set (Fin 2 → ℚ)) =
      (1 / 2 : ℚ) • (intToRatVec 2 '' (fanoDiamondDualVertices : Set (Fin 2 → ℤ))) := by
    ext x; simp only [halfSquareRatVertices, Finset.coe_insert, Finset.coe_singleton,
      mem_insert_iff, mem_singleton_iff, mem_smul_set, mem_image]
    refine ⟨?_, ?_⟩
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨intToRatVec 2 ![1, 1], ⟨![1, 1], by decide, rfl⟩,
          by ext i; fin_cases i <;> norm_num⟩
      · exact ⟨intToRatVec 2 ![1, -1], ⟨![1, -1], by decide, rfl⟩,
          by ext i; fin_cases i <;> norm_num⟩
      · exact ⟨intToRatVec 2 ![-1, 1], ⟨![-1, 1], by decide, rfl⟩,
          by ext i; fin_cases i <;> norm_num⟩
      · exact ⟨intToRatVec 2 ![-1, -1], ⟨![-1, -1], by decide, rfl⟩,
          by ext i; fin_cases i <;> norm_num⟩
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      rcases (by simpa [fanoDiamondDualVertices] using hv :
        v = ![1, 1] ∨ v = ![1, -1] ∨ v = ![-1, 1] ∨ v = ![-1, -1]) with rfl | rfl | rfl | rfl <;>
        [exact Or.inl (by ext i; fin_cases i <;> norm_num);
         exact Or.inr (Or.inl (by ext i; fin_cases i <;> norm_num));
         exact Or.inr (Or.inr (Or.inl (by ext i; fin_cases i <;> norm_num)));
         exact Or.inr (Or.inr (Or.inr (by ext i; fin_cases i <;> norm_num)))]
  rw [hhalf, convexHull_smul, ← ratLatticePolytope_def, ← fanoDiamondDualPolytope_def,
    ← ratPolarDual_fanoDiamondPolytope, scaledDiamondPolytope_eq_two_smul]
  ext y; simp only [mem_ratPolarDual_iff, mem_smul_set]
  constructor
  · intro hy; refine ⟨(2 : ℚ) • y, fun v hv ↦ ?_, by ext i; simp⟩
    simpa [smul_dotProduct, dotProduct_smul] using hy ((2 : ℚ) • v) ⟨v, hv, rfl⟩
  · rintro ⟨w, hw, rfl⟩ _ ⟨v, hv, rfl⟩
    simpa [smul_dotProduct, dotProduct_smul, smul_eq_mul] using hw v hv

/-- None of the four half-integral polar vertices $(\pm 1/2, \pm 1/2)$ of $(2 P_\diamond)^\circ$
lies in the integer lattice $\iota_2(\mathbb{Z}^2)$. -/
theorem halfSquareRatVertices_not_mem_range_intToRatVec :
    ∀ v ∈ halfSquareRatVertices, v ∉ Set.range (intToRatVec 2) := by
  rintro v hv ⟨m, hm⟩
  have h0 : (m 0 : ℚ) = v 0 := congrArg (fun f ↦ f 0) hm
  have hv0 : v 0 = 1 / 2 ∨ v 0 = -1 / 2 := by
    simp only [halfSquareRatVertices, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact Or.inl (Matrix.cons_val_zero _ _)
    · exact Or.inl (Matrix.cons_val_zero _ _)
    · exact Or.inr (Matrix.cons_val_zero _ _)
    · exact Or.inr (Matrix.cons_val_zero _ _)
  rcases hv0 with hv0 | hv0
  · have hint : 2 * m 0 = 1 :=
      Int.cast_injective (by push_cast; linarith : ((2 * m 0 : ℤ) : ℚ) = 1)
    omega
  · have hint : 2 * m 0 = -1 :=
      Int.cast_injective (by push_cast; linarith : ((2 * m 0 : ℤ) : ℚ) = -1)
    omega

/-- Vertex $(1/2, 1/2)$ of $(2 P_\diamond)^\circ$ lies outside $\iota_2(\mathbb{Z}^2)$. -/
theorem halfSquareVertex_not_mem_range_intToRatVec :
    (![1 / 2, 1 / 2] : Fin 2 → ℚ) ∉ Set.range (intToRatVec 2) :=
  halfSquareRatVertices_not_mem_range_intToRatVec _ (Finset.mem_insert_self _ _)

/-- **Non-Reflexivity of $2 P_\diamond$**: although $2 P_\diamond$ is a lattice polygon containing
$0$ in its radial interior, it is not reflexive. -/
theorem not_isReflexiveRatPolytope_scaledDiamondPolytope :
    ¬ IsReflexiveRatPolytope scaledDiamondPolytope :=
  fun hrefl ↦ hrefl.not_smul_intToRatVec_mem_of_one_lt (by decide) one_lt_two
    two_smul_e0_mem_scaledDiamondPolytope
end PlanarDelPezzo

end PaperLib.AlgebraicGeometry
