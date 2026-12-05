module

public import PaperLib.AlgebraicGeometry.FlagVarieties.GrassmannianCell
public import PaperLib.RepresentationTheory.SymmetricGroup.Plethysm.RectangularKronecker
public import TauCeti.Topology.CWComplex.Classical.FiniteCWType
public import TauCeti.Topology.Grassmannian.Basic
public import TauCeti.Topology.Grassmannian.Orthonormal
public import TauCeti.Topology.Grassmannian.Plucker

import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Maps.OpenQuotient
import TauCeti.Analysis.InnerProductSpace.Euclidean.Space
import TauCeti.Analysis.Normed.Module.Ball.Homeomorph

/-!
# The Classical CW Structure on the Complex Grassmannian

The finite complex Grassmannian `TauCeti.finiteGrassmannian ℂ k n` of `k`-dimensional subspaces of
`ℂⁿ` carries a classical finite CW complex structure (`TauCeti.finiteGrassmannian.cwComplex`),
following Milnor–Stasheff, *Characteristic Classes*, §6.

For `n < k`, `finiteGrassmannian ℂ k n` is empty and carries the empty CW structure. For `k ≤ n`,
cells are indexed by Young diagrams `lam : YoungDiagram.BoxDiagram k (n - k)`: the cell for `lam`
has real dimension `2 * (k * (n - k) - lam.1.card)` (giving
`PaperLib.YoungDiagram.boxPartitionCount d k (n - k)` cells in dimension `2 * d` via
`YoungDiagram.BoxDiagram.dual`, and none in odd dimensions), with open cell
`TauCeti.finiteGrassmannian.schubertCell`. The characteristic map
`TauCeti.finiteGrassmannian.cellMap` transports `k` coordinate blocks via
`TauCeti.complexEuclideanRealCoords` and `ContinuousLinearEquiv.unitBallHomeomorph` to vectors
`w r` of norm `≤ 1` and forms the span of the orthonormal `k`-frame
`r ↦ U 0 (w 0) (⋯ (U (k - 1) (w (k - 1)) e_{p r}))`, where `U r (w r)` is the Milnor–Stasheff
unitary reflection sending `e_{p r}` to `w r + √(1 - ‖w r‖²) • e_{p r}` and fixing `e_{p t}`
for `t ≠ r`.

## Main declarations

- `TauCeti.finiteGrassmannian.schubertCell`, `schubertCell_def`, `mem_schubertCell_iff`,
  `disjoint_schubertCell`, `iUnion_schubertCell`, `nonempty_schubertCell`: Schubert cell partition
  of `finiteGrassmannian ℂ k n`.
- `TauCeti.finiteGrassmannian.cellMap`, `cellMap_source`, `cellMap_target`, `image_cellMap_ball`,
  `cellMap_zero`, `continuousOn_cellMap`, `continuousOn_cellMap_symm`,
  `exists_lt_cellMap_mem_schubertCell`: characteristic maps and continuity/boundary properties.
- `TauCeti.finiteGrassmannian.cwComplex`, `cellEquiv`, `map_cwComplex`, `openCell_cwComplex`,
  `finite_cwComplex`, `nat_card_cell_cwComplex`, `nat_card_cell_cwComplex_of_le`,
  `nat_card_cell_cwComplex_of_lt`, `finiteCWType`: classical finite CW structure and `FiniteCWType`
  instance on `finiteGrassmannian ℂ k n`.
-/

public section

noncomputable section

open InnerProductSpace Metric Set Topology Topology.RelCWComplex
open scoped ComplexConjugate InnerProductSpace Matrix

namespace TauCeti.finiteGrassmannian

/-! ### 1. Schubert cells and pivot combinatorics -/

section SchubertCell

/-- The open Schubert cell of `finiteGrassmannian ℂ k n` attached to a box diagram
`lam : YoungDiagram.BoxDiagram k (n - k)` with respect to the standard coordinate flag of
`Pi.basisFun ℂ (Fin n)`. When `k ≤ n`, it consists of the `k`-planes whose jump pivots equal the
pivots of `lam` transported along `k + (n - k) = n`; when `n < k`, it is empty. -/
def schubertCell (k n : ℕ) (lam : YoungDiagram.BoxDiagram k (n - k)) :
    Set (finiteGrassmannian ℂ k n) :=
  {V | ∃ h : k ≤ n, (Pi.basisFun ℂ (Fin n)).flagPivots V.1 =
    lam.pivotFinset.map (finCongr (Nat.add_sub_cancel' h)).toEmbedding}

/-- Unfolding identity for `schubertCell`. -/
theorem schubertCell_def (k n : ℕ) (lam : YoungDiagram.BoxDiagram k (n - k)) :
    schubertCell k n lam =
      {V | ∃ h : k ≤ n, (Pi.basisFun ℂ (Fin n)).flagPivots V.1 =
        lam.pivotFinset.map (finCongr (Nat.add_sub_cancel' h)).toEmbedding} := by rfl

/-- When `k ≤ n`, a `k`-plane `V` lies in `schubertCell k n lam` if and only if its jump pivots
relative to `Pi.basisFun ℂ (Fin n)` equal the transported pivot set of `lam`. -/
theorem mem_schubertCell_iff {k n : ℕ} (hkn : k ≤ n) (lam : YoungDiagram.BoxDiagram k (n - k))
    (V : finiteGrassmannian ℂ k n) :
    V ∈ schubertCell k n lam ↔
      (Pi.basisFun ℂ (Fin n)).flagPivots V.1 =
        lam.pivotFinset.map (finCongr (Nat.add_sub_cancel' hkn)).toEmbedding := by
  simp [schubertCell_def, hkn]

/-- Distinct box diagrams yield disjoint Schubert cells in `finiteGrassmannian ℂ k n`. -/
theorem disjoint_schubertCell {k n : ℕ} {lam mu : YoungDiagram.BoxDiagram k (n - k)}
    (h : lam ≠ mu) : Disjoint (schubertCell k n lam) (schubertCell k n mu) := by
  rw [Set.disjoint_left]; rintro V hlam hmu; have hkn : k ≤ n := nonempty_iff_le.1 ⟨V⟩
  rw [mem_schubertCell_iff hkn] at hlam hmu
  exact h (YoungDiagram.BoxDiagram.pivotFinset_injective
    (Finset.map_injective _ (hlam.symm.trans hmu)))

private theorem mem_flagPivots_reindex_iff {m n : ℕ} (e : Fin m ≃ Fin n)
    (he : ∀ i j : Fin m, i < j ↔ e i < e j) (b : Module.Basis (Fin n) ℂ (Fin n → ℂ))
    (W : Submodule ℂ (Fin n → ℂ)) (i : Fin m) :
    i ∈ (b.reindex e.symm).flagPivots W ↔ e i ∈ b.flagPivots W := by
  rw [Module.Basis.mem_flagPivots, Module.Basis.mem_flagPivots]
  refine exists_congr fun x ↦ and_congr_right fun _ ↦ and_congr ?_ (by simp)
  rw [Module.Basis.mem_flag_iff_repr_eq_zero, Module.Basis.mem_flag_iff_repr_eq_zero]
  refine ⟨fun hx l hl ↦ ?_, fun hx j hj ↦ ?_⟩
  · obtain ⟨j, rfl⟩ := e.surjective l
    simpa using hx j (Fin.succ_le_castSucc_iff.2 ((he i j).2 (Fin.succ_le_castSucc_iff.1 hl)))
  · simpa using hx (e j) (Fin.succ_le_castSucc_iff.2 ((he i j).1 (Fin.succ_le_castSucc_iff.1 hj)))

/-- The Schubert cells `schubertCell k n lam` cover `finiteGrassmannian ℂ k n`. -/
theorem iUnion_schubertCell (k n : ℕ) :
    (⋃ lam : YoungDiagram.BoxDiagram k (n - k), schubertCell k n lam) = Set.univ := by
  refine eq_univ_of_forall fun V ↦ ?_; have hkn : k ≤ n := nonempty_iff_le.1 ⟨V⟩
  let e : Fin (k + (n - k)) ≃ Fin n := finCongr (Nat.add_sub_cancel' hkn)
  let b := (Pi.basisFun ℂ (Fin n)).reindex e.symm
  have hV_mem : V.1 ∈ {W : Submodule ℂ (Fin n → ℂ) | Module.finrank ℂ W = k} := V.2
  rw [b.grassmannian_eq_iUnion_schubertCell] at hV_mem
  obtain ⟨lam, hlam⟩ := mem_iUnion.1 hV_mem
  refine mem_iUnion.2 ⟨lam, (mem_schubertCell_iff hkn lam V).2 ?_⟩
  rw [Module.Basis.mem_grassmannianSchubertCell_iff] at hlam
  ext j; obtain ⟨i, rfl⟩ := e.surjective j
  rw [← mem_flagPivots_reindex_iff e (fun _ _ ↦ Iff.rfl) (Pi.basisFun ℂ (Fin n)) V.1 i, hlam]
  exact (Finset.mem_map' e.toEmbedding).symm

variable {k n : ℕ} (hkn : k ≤ n) (lam : YoungDiagram.BoxDiagram k (n - k))

private def pivotEmbN : Fin k ↪o Fin n :=
  lam.pivotEmb.trans (Fin.castOrderIso (Nat.add_sub_cancel' hkn)).toOrderEmbedding

private theorem image_pivotEmbN :
    Finset.univ.image (pivotEmbN hkn lam) =
      lam.pivotFinset.map (finCongr (Nat.add_sub_cancel' hkn)).toEmbedding := by
  ext j; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_map,
    Equiv.toEmbedding_apply, finCongr_apply, YoungDiagram.BoxDiagram.mem_pivotFinset_iff]
  exact ⟨fun ⟨r, hr⟩ ↦ ⟨lam.pivotEmb r, ⟨r, rfl⟩, hr⟩, fun ⟨_, ⟨r, rfl⟩, hr⟩ ↦ ⟨r, hr⟩⟩

private def freeCols (r : Fin k) : Finset (Fin n) :=
  Finset.univ.filter fun j ↦
    j < pivotEmbN hkn lam r ∧ j ∉ Finset.image (pivotEmbN hkn lam) (Finset.Iio r)

private theorem mem_freeCols_iff (r : Fin k) (j : Fin n) :
    j ∈ freeCols hkn lam r ↔ j < pivotEmbN hkn lam r ∧ ∀ s < r, j ≠ pivotEmbN hkn lam s := by
  simp only [freeCols, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
    Finset.mem_Iio, not_exists, not_and]
  exact and_congr_right fun _ ↦ ⟨fun h s hs hq ↦ h s hs hq.symm, fun h s hs hq ↦ h s hs hq.symm⟩

private theorem freeCols_lt_pivot {r : Fin k} {j : Fin n}
    (hj : j ∈ freeCols hkn lam r) : j < pivotEmbN hkn lam r :=
  ((mem_freeCols_iff hkn lam r j).1 hj).1

private theorem pivotEmbN_notMem_freeCols (t r : Fin k) :
    pivotEmbN hkn lam t ∉ freeCols hkn lam r := by
  rw [mem_freeCols_iff]; rintro ⟨hlt, hnot⟩
  rcases lt_or_ge t r with htr | hrt
  · exact hnot t htr rfl
  · exact hlt.not_ge ((pivotEmbN hkn lam).monotone hrt)

private theorem card_freeCols (r : Fin k) :
    (freeCols hkn lam r).card = (pivotEmbN hkn lam r : ℕ) - r := by
  have hp := (pivotEmbN hkn lam).strictMono
  have hsub : (Finset.Iio r).image (pivotEmbN hkn lam) ⊆ Finset.Iio (pivotEmbN hkn lam r) := by
    rintro j hj; obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hj
    exact Finset.mem_Iio.2 (hp (Finset.mem_Iio.1 hs))
  have hfilt : freeCols hkn lam r =
      (Finset.Iio (pivotEmbN hkn lam r)).filter
        (· ∉ (Finset.Iio r).image (pivotEmbN hkn lam)) := by
    ext j; simp [freeCols, Finset.mem_Iio]
  have hpart := Finset.card_filter_add_card_filter_not
    (s := Finset.Iio (pivotEmbN hkn lam r)) (· ∈ (Finset.Iio r).image (pivotEmbN hkn lam))
  have hinter : (Finset.Iio (pivotEmbN hkn lam r)).filter
      (· ∈ (Finset.Iio r).image (pivotEmbN hkn lam)) =
      (Finset.Iio r).image (pivotEmbN hkn lam) := by
    ext j; exact ⟨fun h ↦ (Finset.mem_filter.1 h).2, fun h ↦ Finset.mem_filter.2 ⟨hsub h, h⟩⟩
  rw [← hfilt, hinter, Finset.card_image_of_injective _ hp.injective, Fin.card_Iio,
    Fin.card_Iio] at hpart; omega

private theorem sum_card_freeCols :
    ∑ r : Fin k, (freeCols hkn lam r).card = k * (n - k) - lam.1.card := by
  have h1 : ∑ r : Fin k, (freeCols hkn lam r).card = ∑ r : Fin k, ((lam.pivotEmb r : ℕ) - r) :=
    Finset.sum_congr rfl fun r _ ↦ by rw [card_freeCols]; rfl
  have h2 := lam.pivotEmb.strictMono.card_echelonFreeEntries_image
  rw [← lam.pivotFinset_eq_image, lam.card_echelonFreeEntries_pivotFinset] at h2
  exact h1.trans h2.symm

end SchubertCell

/-! ### 2. Unitary reflection step in a complex inner product space -/

section UnitaryStep

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private def cayleyReflection (e w x : E) : E :=
  let s : ℝ := Real.sqrt (1 - ‖w‖ ^ 2)
  x + (⟪e, x⟫_ℂ - ⟪w, x⟫_ℂ / ((1 + s : ℝ) : ℂ)) • w +
    (((s - 1 : ℝ) : ℂ) * ⟪e, x⟫_ℂ - ⟪w, x⟫_ℂ) • e

private theorem continuous_cayleyReflection :
    Continuous fun p : E × E × E ↦ cayleyReflection p.1 p.2.1 p.2.2 := by
  have hs : Continuous fun w : E ↦ Real.sqrt (1 - ‖w‖ ^ 2) := by fun_prop
  have hden : ∀ w : E, ((1 + Real.sqrt (1 - ‖w‖ ^ 2) : ℝ) : ℂ) ≠ 0 := fun w ↦
    Complex.ofReal_ne_zero.2 (by linarith [Real.sqrt_nonneg (1 - ‖w‖ ^ 2)])
  have hc1 := (continuous_fst.inner (𝕜 := ℂ) (E := E) continuous_snd.snd).sub
    ((continuous_snd.fst.inner continuous_snd.snd).div
      (Complex.continuous_ofReal.comp (continuous_const.add (hs.comp continuous_snd.fst)))
      fun p ↦ hden p.2.1)
  have hc2 := ((Complex.continuous_ofReal.comp ((hs.comp continuous_snd.fst).sub
    (continuous_const (y := (1 : ℝ))))).mul (continuous_fst.inner continuous_snd.snd)).sub
    (continuous_snd.fst.inner continuous_snd.snd)
  exact (continuous_snd.snd.add (hc1.smul continuous_snd.fst)).add (hc2.smul continuous_fst)

private theorem cayleyReflection_add (e w x y : E) :
    cayleyReflection e w (x + y) = cayleyReflection e w x + cayleyReflection e w y := by
  simp only [cayleyReflection, inner_add_right]; module

private theorem cayleyReflection_smul (e w : E) (a : ℂ) (x : E) :
    cayleyReflection e w (a • x) = a • cayleyReflection e w x := by
  simp only [cayleyReflection, inner_smul_right]; module

private theorem cayleyReflection_of_inner_eq_zero {e w z : E} (hwz : ⟪w, z⟫_ℂ = 0)
    (hez : ⟪e, z⟫_ℂ = 0) : cayleyReflection e w z = z := by simp [cayleyReflection, hwz, hez]

private theorem cayleyReflection_self {e w : E} (he : ‖e‖ = 1) (hwe : ⟪w, e⟫_ℂ = 0) :
    cayleyReflection e w e = w + ((Real.sqrt (1 - ‖w‖ ^ 2) : ℝ) : ℂ) • e := by
  have hee : ⟪e, e⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, he]; simp
  simp only [cayleyReflection, hee, hwe, zero_div, sub_zero, one_smul, mul_one]
  rw [Complex.ofReal_sub, Complex.ofReal_one]; module

private theorem norm_cayleyReflection {e w : E} (he : ‖e‖ = 1) (hw : ‖w‖ ≤ 1) (hwe : ⟪w, e⟫_ℂ = 0)
    (x : E) : ‖cayleyReflection e w x‖ = ‖x‖ := by
  let s : ℝ := Real.sqrt (1 - ‖w‖ ^ 2)
  have hs_sq : s ^ 2 = 1 - ‖w‖ ^ 2 := Real.sq_sqrt (by nlinarith [norm_nonneg w])
  have hden : (1 + (s : ℂ)) ≠ 0 :=
    by exact_mod_cast (by linarith [Real.sqrt_nonneg (1 - ‖w‖ ^ 2)] : (1 + s : ℝ) ≠ 0)
  have hew : ⟪e, w⟫_ℂ = 0 := inner_eq_zero_symm.2 hwe
  have hee : ⟪e, e⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, he]; simp
  have hww : ⟪w, w⟫_ℂ = ((1 - s ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, hs_sq]
    congr 1; ring
  let α : ℂ := ⟪w, x⟫_ℂ; let β : ℂ := ⟪e, x⟫_ℂ
  let c : ℂ := β - α / ((1 + s : ℝ) : ℂ); let d : ℂ := ((s - 1 : ℝ) : ℂ) * β - α
  have hinner : ⟪cayleyReflection e w x, cayleyReflection e w x⟫_ℂ = ⟪x, x⟫_ℂ := by
    change ⟪x + c • w + d • e, x + c • w + d • e⟫_ℂ = ⟪x, x⟫_ℂ
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      hwe, hew, hee, hww, mul_zero, add_zero]
    have hxw : ⟪x, w⟫_ℂ = starRingEnd ℂ α := (inner_conj_symm x w).symm
    have hxe : ⟪x, e⟫_ℂ = starRingEnd ℂ β := (inner_conj_symm x e).symm
    have hwx : ⟪w, x⟫_ℂ = α := rfl; have hex : ⟪e, x⟫_ℂ = β := rfl
    have hc_star : starRingEnd ℂ c = starRingEnd ℂ β - starRingEnd ℂ α / ((1 + s : ℝ) : ℂ) := by
      simp [c, Complex.conj_ofReal]
    have hd_star : starRingEnd ℂ d = ((s - 1 : ℝ) : ℂ) * starRingEnd ℂ β - starRingEnd ℂ α := by
      simp [d, Complex.conj_ofReal]
    rw [hxw, hxe, hwx, hex, hc_star, hd_star]
    dsimp only [c, d]; push_cast; field_simp [hden]; ring
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hinner
  have hnorm_sq : ‖cayleyReflection e w x‖ ^ 2 = ‖x‖ ^ 2 := by exact_mod_cast hinner
  nlinarith [norm_nonneg (cayleyReflection e w x), norm_nonneg x]

private theorem cayleyReflection_neg_cayleyReflection {e w : E} (he : ‖e‖ = 1) (hw : ‖w‖ ≤ 1)
    (hwe : ⟪w, e⟫_ℂ = 0) (x : E) : cayleyReflection e (-w) (cayleyReflection e w x) = x := by
  let s : ℝ := Real.sqrt (1 - ‖w‖ ^ 2)
  have hs_sq : s ^ 2 = 1 - ‖w‖ ^ 2 := Real.sq_sqrt (by nlinarith [norm_nonneg w])
  have hden : (1 + (s : ℂ)) ≠ 0 :=
    by exact_mod_cast (by linarith [Real.sqrt_nonneg (1 - ‖w‖ ^ 2)] : (1 + s : ℝ) ≠ 0)
  have hew : ⟪e, w⟫_ℂ = 0 := inner_eq_zero_symm.2 hwe
  have hee : ⟪e, e⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, he]; simp
  have hww : ⟪w, w⟫_ℂ = ((1 - s ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, hs_sq]
    congr 1; ring
  let α : ℂ := ⟪w, x⟫_ℂ; let β : ℂ := ⟪e, x⟫_ℂ
  let c : ℂ := β - α / ((1 + s : ℝ) : ℂ); let d : ℂ := ((s - 1 : ℝ) : ℂ) * β - α
  let y : E := x + c • w + d • e
  have hy_w : ⟪-w, y⟫_ℂ = -(α + c * ((1 - s ^ 2 : ℝ) : ℂ)) := by
    simp only [y, inner_neg_left, inner_add_right, inner_smul_right, hwe, hww]
    change -(⟪w, x⟫_ℂ) + c * -((1 - s ^ 2 : ℝ) : ℂ) + d * -0 = _; dsimp only [α]; ring
  have hy_e : ⟪e, y⟫_ℂ = β + d := by
    simp only [y, inner_add_right, inner_smul_right, hew, mul_zero, add_zero, hee, mul_one]; rfl
  have hc' : ⟪e, y⟫_ℂ - ⟪-w, y⟫_ℂ / ((1 + s : ℝ) : ℂ) = c := by
    rw [hy_e, hy_w]; dsimp only [c, d]; push_cast; field_simp [hden]; ring
  have hd' : ((s - 1 : ℝ) : ℂ) * ⟪e, y⟫_ℂ - ⟪-w, y⟫_ℂ = -d := by
    rw [hy_e, hy_w]; dsimp only [c, d]; push_cast; field_simp [hden]; ring
  change cayleyReflection e (-w) y = x
  dsimp only [cayleyReflection]; simp only [norm_neg]; rw [hc', hd']; dsimp only [y]; module

end UnitaryStep

/-! ### 3. Coordinate steps and unitary compositions on `EuclideanSpace ℂ (Fin n)` -/

section CoordinateSteps

private theorem single_apply {n : ℕ} (i j : Fin n) (a : ℂ) :
    EuclideanSpace.single i a j = if j = i then a else 0 := Pi.single_apply i a j

private theorem norm_single {n : ℕ} (i : Fin n) : ‖EuclideanSpace.single i (1 : ℂ)‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin n)).1 i

variable {k n : ℕ} (hkn : k ≤ n) (lam : YoungDiagram.BoxDiagram k (n - k))

private def freeIso (r : Fin k) : Fin (freeCols hkn lam r).card ≃o freeCols hkn lam r :=
  (freeCols hkn lam r).orderIsoOfFin rfl

private def embedVec (r : Fin k) (w : EuclideanSpace ℂ (Fin (freeCols hkn lam r).card)) :
    EuclideanSpace ℂ (Fin n) :=
  ∑ i : Fin (freeCols hkn lam r).card,
    w i • EuclideanSpace.single ((freeIso hkn lam r i).1) (1 : ℂ)

private def extractVec (r : Fin k) (u : EuclideanSpace ℂ (Fin n)) :
    EuclideanSpace ℂ (Fin (freeCols hkn lam r).card) :=
  WithLp.toLp 2 fun i ↦ u ((freeIso hkn lam r i).1)

private theorem continuous_embedVec (r : Fin k) : Continuous (embedVec hkn lam r) :=
  continuous_finsetSum _ fun i _ ↦ (PiLp.continuous_apply 2 (fun _ ↦ ℂ) i).smul continuous_const

private theorem continuous_extractVec (r : Fin k) : Continuous (extractVec hkn lam r) :=
  (PiLp.continuous_toLp _ _).comp <|
    continuous_pi fun i ↦ PiLp.continuous_apply 2 (fun _ ↦ ℂ) (freeIso hkn lam r i).1

private theorem embedVec_apply_mem (r : Fin k)
    (w : EuclideanSpace ℂ (Fin (freeCols hkn lam r).card)) (i : Fin (freeCols hkn lam r).card) :
    embedVec hkn lam r w ((freeIso hkn lam r i).1) = w i := by
  rw [embedVec, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single i]
  · simp [PiLp.smul_apply]
  · intro m _ hm
    have hne : (freeIso hkn lam r i).1 ≠ (freeIso hkn lam r m).1 := fun heq ↦
      hm ((freeIso hkn lam r).injective (Subtype.ext heq)).symm
    simp [PiLp.smul_apply, hne]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private theorem embedVec_apply_of_notMem (r : Fin k)
    (w : EuclideanSpace ℂ (Fin (freeCols hkn lam r).card)) {j : Fin n}
    (hj : j ∉ freeCols hkn lam r) : embedVec hkn lam r w j = 0 := by
  rw [embedVec, WithLp.ofLp_sum, Finset.sum_apply]; refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hne : j ≠ (freeIso hkn lam r i).1 := fun heq ↦ hj (heq ▸ (freeIso hkn lam r i).2)
  simp [PiLp.smul_apply, hne]

private theorem inner_embedVec_single_pivot (r t : Fin k)
    (w : EuclideanSpace ℂ (Fin (freeCols hkn lam r).card)) :
    ⟪embedVec hkn lam r w, EuclideanSpace.single (pivotEmbN hkn lam t) (1 : ℂ)⟫_ℂ = 0 := by
  rw [EuclideanSpace.inner_single_right, one_mul,
    embedVec_apply_of_notMem hkn lam r w (pivotEmbN_notMem_freeCols hkn lam t r), map_zero]

private theorem norm_embedVec (r : Fin k) (w : EuclideanSpace ℂ (Fin (freeCols hkn lam r).card)) :
    ‖embedVec hkn lam r w‖ = ‖w‖ := by
  have hsq : ‖embedVec hkn lam r w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      ← Finset.sum_subset (Finset.subset_univ (freeCols hkn lam r))
        (fun j _ hj ↦ by rw [embedVec_apply_of_notMem hkn lam r w hj, norm_zero, sq, zero_mul]),
      ← Finset.sum_coe_sort (freeCols hkn lam r) (fun j ↦ ‖embedVec hkn lam r w j‖ ^ 2),
      ← (freeIso hkn lam r).toEquiv.sum_comp (fun x : freeCols hkn lam r ↦
        ‖embedVec hkn lam r w x.1‖ ^ 2)]
    exact Finset.sum_congr rfl fun i _ ↦ by
      change ‖embedVec hkn lam r w ((freeIso hkn lam r i).1)‖ ^ 2 = ‖w i‖ ^ 2
      rw [embedVec_apply_mem]
  nlinarith [norm_nonneg (embedVec hkn lam r w), norm_nonneg w]

private theorem extractVec_embedVec_add_smul (r : Fin k)
    (w : EuclideanSpace ℂ (Fin (freeCols hkn lam r).card)) (c : ℂ) :
    extractVec hkn lam r
      (embedVec hkn lam r w + c • EuclideanSpace.single (pivotEmbN hkn lam r) (1 : ℂ)) = w := by
  ext i; have hne : (freeIso hkn lam r i).1 ≠ pivotEmbN hkn lam r := fun heq ↦
    pivotEmbN_notMem_freeCols hkn lam r r (heq ▸ (freeIso hkn lam r i).2)
  simp [extractVec, embedVec_apply_mem, hne]

private theorem embedVec_extractVec_add_of_support (r : Fin k) {u : EuclideanSpace ℂ (Fin n)}
    (hu : ∀ j : Fin n, j ∉ freeCols hkn lam r → j ≠ pivotEmbN hkn lam r → u j = 0) :
    embedVec hkn lam r (extractVec hkn lam r u) +
      u (pivotEmbN hkn lam r) • EuclideanSpace.single (pivotEmbN hkn lam r) (1 : ℂ) = u := by
  ext j; by_cases hj : j ∈ freeCols hkn lam r
  · obtain ⟨i, hi⟩ := (freeIso hkn lam r).surjective ⟨j, hj⟩
    have hj_eq : j = (freeIso hkn lam r i).1 := congrArg Subtype.val hi.symm
    have hne : j ≠ pivotEmbN hkn lam r := fun h ↦ pivotEmbN_notMem_freeCols hkn lam r r (h ▸ hj)
    rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, single_apply, ite_eq_right hne, mul_zero,
      add_zero]; conv_lhs => rw [hj_eq]
    rw [embedVec_apply_mem, extractVec, PiLp.toLp_apply, ← hj_eq]
  · by_cases hjp : j = pivotEmbN hkn lam r
    · subst hjp; simp [embedVec_apply_of_notMem hkn lam r _ hj]
    · simp [embedVec_apply_of_notMem hkn lam r _ hj, hjp, hu j hj hjp]

private theorem norm_sq_extractVec_add_pivot (r : Fin k) {u : EuclideanSpace ℂ (Fin n)}
    (hu : ∀ j : Fin n, j ∉ freeCols hkn lam r → j ≠ pivotEmbN hkn lam r → u j = 0) :
    ‖extractVec hkn lam r u‖ ^ 2 + ‖u (pivotEmbN hkn lam r)‖ ^ 2 = ‖u‖ ^ 2 := by
  have heq := embedVec_extractVec_add_of_support hkn lam r hu
  have horth : ⟪embedVec hkn lam r (extractVec hkn lam r u),
      u (pivotEmbN hkn lam r) • EuclideanSpace.single (pivotEmbN hkn lam r) (1 : ℂ)⟫_ℂ = 0 := by
    rw [inner_smul_right, inner_embedVec_single_pivot, mul_zero]
  have hsum := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  rw [heq, norm_embedVec, norm_smul, norm_single, mul_one] at hsum
  nlinarith [norm_nonneg (extractVec hkn lam r u), norm_nonneg (u (pivotEmbN hkn lam r)),
    norm_nonneg u]

private def step (r : Fin k) (w : EuclideanSpace ℂ (Fin (freeCols hkn lam r).card))
    (x : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℂ (Fin n) :=
  cayleyReflection (EuclideanSpace.single (pivotEmbN hkn lam r) (1 : ℂ)) (embedVec hkn lam r w) x

private theorem continuous_step_comp {X : Type*} [TopologicalSpace X] (r : Fin k)
    {w : X → EuclideanSpace ℂ (Fin (freeCols hkn lam r).card)}
    {x : X → EuclideanSpace ℂ (Fin n)} (hw : Continuous w) (hx : Continuous x) :
    Continuous fun a ↦ step hkn lam r (w a) (x a) :=
  continuous_cayleyReflection.comp
    (continuous_const.prodMk (((continuous_embedVec hkn lam r).comp hw).prodMk hx))

private def stepIso (r : Fin k) {w : EuclideanSpace ℂ (Fin (freeCols hkn lam r).card)}
    (hw : ‖w‖ ≤ 1) : EuclideanSpace ℂ (Fin n) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n) where
  toFun := step hkn lam r w; map_add' := cayleyReflection_add _ _
  map_smul' := cayleyReflection_smul _ _
  norm_map' := norm_cayleyReflection (norm_single _) (by rw [norm_embedVec]; exact hw)
    (inner_embedVec_single_pivot hkn lam r r w)

private theorem step_neg_step (r : Fin k) {w : EuclideanSpace ℂ (Fin (freeCols hkn lam r).card)}
    (hw : ‖w‖ ≤ 1) (x : EuclideanSpace ℂ (Fin n)) :
    step hkn lam r (-w) (step hkn lam r w x) = x := by
  have hneg : embedVec hkn lam r (-w) = -embedVec hkn lam r w := by
    simp [embedVec, Finset.sum_neg_distrib]
  rw [step, hneg]
  exact cayleyReflection_neg_cayleyReflection (norm_single _) (by rw [norm_embedVec]; exact hw)
    (inner_embedVec_single_pivot hkn lam r r w) x

private theorem step_apply_of_gt_pivot (r : Fin k)
    (w : EuclideanSpace ℂ (Fin (freeCols hkn lam r).card)) (x : EuclideanSpace ℂ (Fin n))
    {j : Fin n} (hj : pivotEmbN hkn lam r < j) : step hkn lam r w x j = x j := by
  have hm : j ∉ freeCols hkn lam r := fun h ↦ hj.not_gt (freeCols_lt_pivot hkn lam h)
  simp [step, cayleyReflection, embedVec_apply_of_notMem hkn lam r w hm, hj.ne']

private theorem step_single_pivot_ne {r t : Fin k} (hrt : t ≠ r)
    (w : EuclideanSpace ℂ (Fin (freeCols hkn lam r).card)) :
    step hkn lam r w (EuclideanSpace.single (pivotEmbN hkn lam t) (1 : ℂ)) =
      EuclideanSpace.single (pivotEmbN hkn lam t) (1 : ℂ) := by
  refine cayleyReflection_of_inner_eq_zero (inner_embedVec_single_pivot hkn lam r t w) ?_
  have hne : pivotEmbN hkn lam t ≠ pivotEmbN hkn lam r :=
    fun h ↦ hrt ((pivotEmbN hkn lam).injective h)
  rw [EuclideanSpace.inner_single_right, one_mul, single_apply, ite_eq_right hne, map_zero]

private theorem step_single_pivot_self (r : Fin k)
    (w : EuclideanSpace ℂ (Fin (freeCols hkn lam r).card)) :
    step hkn lam r w (EuclideanSpace.single (pivotEmbN hkn lam r) (1 : ℂ)) =
      embedVec hkn lam r w + ((Real.sqrt (1 - ‖w‖ ^ 2) : ℝ) : ℂ) •
        EuclideanSpace.single (pivotEmbN hkn lam r) (1 : ℂ) := by
  rw [step, cayleyReflection_self (norm_single _) (inner_embedVec_single_pivot hkn lam r r w),
    norm_embedVec]

private def composeRange (w : ∀ r : Fin k, EuclideanSpace ℂ (Fin (freeCols hkn lam r).card)) :
    ℕ → ℕ → EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)
  | _, 0, x => x
  | a, d + 1, x =>
    if ha : a < k then step hkn lam ⟨a, ha⟩ (w ⟨a, ha⟩) (composeRange w (a + 1) d x) else x

private theorem continuous_composeRange (a d : ℕ) :
    Continuous fun p : (∀ r : Fin k, EuclideanSpace ℂ (Fin (freeCols hkn lam r).card)) ×
        EuclideanSpace ℂ (Fin n) ↦ composeRange hkn lam p.1 a d p.2 := by
  induction d generalizing a with
  | zero => exact continuous_snd
  | succ d ih =>
    simp only [composeRange]; split_ifs with ha
    · exact continuous_step_comp hkn lam ⟨a, ha⟩ ((continuous_apply _).comp continuous_fst)
        (ih (a + 1))
    · exact continuous_snd

private theorem inner_composeRange
    {w : ∀ r : Fin k, EuclideanSpace ℂ (Fin (freeCols hkn lam r).card)}
    (hw : ∀ r, ‖w r‖ ≤ 1) (a d : ℕ) (x y : EuclideanSpace ℂ (Fin n)) :
    ⟪composeRange hkn lam w a d x, composeRange hkn lam w a d y⟫_ℂ = ⟪x, y⟫_ℂ := by
  induction d generalizing a with
  | zero => rfl
  | succ d ih =>
    simp only [composeRange]; split_ifs with ha
    · exact ((stepIso hkn lam ⟨a, ha⟩ (hw _)).inner_map_map _ _).trans (ih (a + 1))
    · rfl

private theorem orthonormal_composeRange
    {w : ∀ r : Fin k, EuclideanSpace ℂ (Fin (freeCols hkn lam r).card)}
    (hw : ∀ r, ‖w r‖ ≤ 1) :
    Orthonormal ℂ fun r : Fin k ↦
      composeRange hkn lam w 0 k (EuclideanSpace.single (pivotEmbN hkn lam r) (1 : ℂ)) := by
  rw [orthonormal_iff_ite]; intro i j; rw [inner_composeRange hkn lam hw]
  exact orthonormal_iff_ite.1 ((EuclideanSpace.orthonormal_single (𝕜 := ℂ)
    (ι := Fin n)).comp _ (pivotEmbN hkn lam).injective) i j

private theorem composeRange_split
    (w : ∀ r : Fin k, EuclideanSpace ℂ (Fin (freeCols hkn lam r).card))
    (a m d : ℕ) (hm : a + m ≤ k) (x : EuclideanSpace ℂ (Fin n)) :
    composeRange hkn lam w a (m + d) x =
      composeRange hkn lam w a m (composeRange hkn lam w (a + m) d x) := by
  induction m generalizing a with
  | zero => simp [composeRange]
  | succ m ih =>
    have ha : a < k := by omega
    rw [show m + 1 + d = (m + d) + 1 by omega, composeRange, dite_eq_left ha, composeRange,
      dite_eq_left ha, ih (a + 1) (by omega), show a + 1 + m = a + (m + 1) by omega]

private theorem composeRange_single_pivot_of_lt
    (w : ∀ r : Fin k, EuclideanSpace ℂ (Fin (freeCols hkn lam r).card))
    {r : Fin k} {a : ℕ} (ha : (r : ℕ) < a) (d : ℕ) :
    composeRange hkn lam w a d (EuclideanSpace.single (pivotEmbN hkn lam r) (1 : ℂ)) =
      EuclideanSpace.single (pivotEmbN hkn lam r) (1 : ℂ) := by
  induction d generalizing a with
  | zero => rfl
  | succ d ih =>
    simp only [composeRange]; split_ifs with ha'
    · rw [ih (by omega), step_single_pivot_ne hkn lam (fun h ↦ by
        have := congrArg Fin.val h; simp only at this; omega)]
    · rfl

private theorem composeRange_single_pivot_eq
    (w : ∀ r : Fin k, EuclideanSpace ℂ (Fin (freeCols hkn lam r).card)) (r : Fin k) :
    composeRange hkn lam w 0 k (EuclideanSpace.single (pivotEmbN hkn lam r) (1 : ℂ)) =
      composeRange hkn lam w 0 r.1
        (step hkn lam r (w r) (EuclideanSpace.single (pivotEmbN hkn lam r) (1 : ℂ))) := by
  have h1 : composeRange hkn lam w 0 k (EuclideanSpace.single (pivotEmbN hkn lam r) (1 : ℂ)) =
      composeRange hkn lam w 0 ((r.1 + 1) + (k - (r.1 + 1)))
        (EuclideanSpace.single (pivotEmbN hkn lam r) (1 : ℂ)) := by congr 2; omega
  rw [h1, composeRange_split hkn lam w 0 (r.1 + 1) _ (by omega), zero_add,
    composeRange_single_pivot_of_lt hkn lam w (Nat.lt_succ_self r.1),
    composeRange_split hkn lam w 0 r.1 1 (by omega), zero_add, composeRange, dite_eq_left r.is_lt]
  rfl

private theorem composeRange_apply_of_le_pivot
    (w : ∀ r : Fin k, EuclideanSpace ℂ (Fin (freeCols hkn lam r).card))
    {r : Fin k} {a d : ℕ} (had : a + d ≤ r.1) (x : EuclideanSpace ℂ (Fin n))
    {j : Fin n} (hj : pivotEmbN hkn lam r ≤ j) : composeRange hkn lam w a d x j = x j := by
  induction d generalizing a with
  | zero => rfl
  | succ d ih =>
    have ha : a < k := by omega
    rw [composeRange, dite_eq_left ha]
    have hlt : pivotEmbN hkn lam ⟨a, ha⟩ < j :=
      lt_of_lt_of_le ((pivotEmbN hkn lam).strictMono (Fin.lt_def.2 (by simp; omega))) hj
    rw [step_apply_of_gt_pivot hkn lam ⟨a, ha⟩ _ _ hlt, ih (by omega)]

private theorem composeRange_single_pivot_apply_pivot
    (w : ∀ r : Fin k, EuclideanSpace ℂ (Fin (freeCols hkn lam r).card)) (r : Fin k) :
    composeRange hkn lam w 0 k (EuclideanSpace.single (pivotEmbN hkn lam r) (1 : ℂ))
      (pivotEmbN hkn lam r) = ((Real.sqrt (1 - ‖w r‖ ^ 2) : ℝ) : ℂ) := by
  rw [composeRange_single_pivot_eq,
    composeRange_apply_of_le_pivot hkn lam w (zero_add r.1).le _ le_rfl,
    step_single_pivot_self, PiLp.add_apply, embedVec_apply_of_notMem hkn lam r _
      (pivotEmbN_notMem_freeCols hkn lam r r), zero_add, PiLp.smul_apply, smul_eq_mul,
    single_apply, ite_eq_left rfl, mul_one]

private theorem composeRange_single_pivot_apply_gt
    (w : ∀ r : Fin k, EuclideanSpace ℂ (Fin (freeCols hkn lam r).card)) (r : Fin k)
    {j : Fin n} (hj : pivotEmbN hkn lam r < j) :
    composeRange hkn lam w 0 k (EuclideanSpace.single (pivotEmbN hkn lam r) (1 : ℂ)) j = 0 := by
  rw [composeRange_single_pivot_eq,
    composeRange_apply_of_le_pivot hkn lam w (zero_add r.1).le _ hj.le,
    step_single_pivot_self, PiLp.add_apply, embedVec_apply_of_notMem hkn lam r _
      (fun hm ↦ hj.not_gt (freeCols_lt_pivot hkn lam hm)), zero_add, PiLp.smul_apply,
    single_apply, ite_eq_right hj.ne', smul_zero]

end CoordinateSteps

/-! ### 4. Coordinate block transport on `Fin d → ℝ` -/

section BlockTransport

variable {k n : ℕ} (hkn : k ≤ n) (lam : YoungDiagram.BoxDiagram k (n - k))

private theorem sum_blockDim :
    ∑ r : Fin k, 2 * (freeCols hkn lam r).card = 2 * (k * (n - k) - lam.1.card) := by
  simp only [← Finset.mul_sum, sum_card_freeCols]

private def cellFinEquiv {d : ℕ} (hd : 2 * (k * (n - k) - lam.1.card) = d) :
    (r : Fin k) × Fin (2 * (freeCols hkn lam r).card) ≃ Fin d :=
  finSigmaFinEquiv.trans (finCongr ((sum_blockDim hkn lam).trans hd))

private def toBlocks {d : ℕ} (hd : 2 * (k * (n - k) - lam.1.card) = d)
    (x : Fin d → ℝ) (r : Fin k) :
    Fin (2 * (freeCols hkn lam r).card) → ℝ := fun a ↦ x (cellFinEquiv hkn lam hd ⟨r, a⟩)

private def ofBlocks {d : ℕ} (hd : 2 * (k * (n - k) - lam.1.card) = d)
    (y : ∀ r : Fin k, Fin (2 * (freeCols hkn lam r).card) → ℝ) : Fin d → ℝ :=
  fun i ↦ y ((cellFinEquiv hkn lam hd).symm i).1 ((cellFinEquiv hkn lam hd).symm i).2

private def toW {d : ℕ} (hd : 2 * (k * (n - k) - lam.1.card) = d) (x : Fin d → ℝ) (r : Fin k) :
    EuclideanSpace ℂ (Fin (freeCols hkn lam r).card) :=
  (TauCeti.complexEuclideanRealCoords (rfl : 2 * (freeCols hkn lam r).card =
    2 * (freeCols hkn lam r).card)).unitBallHomeomorph.symm (toBlocks hkn lam hd x r)

private def ofW {d : ℕ} (hd : 2 * (k * (n - k) - lam.1.card) = d)
    (w : ∀ r : Fin k, EuclideanSpace ℂ (Fin (freeCols hkn lam r).card)) : Fin d → ℝ :=
  ofBlocks hkn lam hd fun r ↦
    (TauCeti.complexEuclideanRealCoords (rfl : 2 * (freeCols hkn lam r).card =
      2 * (freeCols hkn lam r).card)).unitBallHomeomorph (w r)

private theorem continuous_toW {d : ℕ} (hd : 2 * (k * (n - k) - lam.1.card) = d) :
    Continuous (toW hkn lam hd) :=
  continuous_pi fun _ ↦ (Homeomorph.continuous _).comp (continuous_pi fun _ ↦ continuous_apply _)

private theorem continuous_ofW {d : ℕ} (hd : 2 * (k * (n - k) - lam.1.card) = d) :
    Continuous (ofW hkn lam hd) :=
  continuous_pi fun i ↦ (continuous_apply ((cellFinEquiv hkn lam hd).symm i).2).comp
    ((Homeomorph.continuous _).comp (continuous_apply ((cellFinEquiv hkn lam hd).symm i).1))

private theorem toW_ofW {d : ℕ} (hd : 2 * (k * (n - k) - lam.1.card) = d)
    (w : ∀ r : Fin k, EuclideanSpace ℂ (Fin (freeCols hkn lam r).card)) :
    toW hkn lam hd (ofW hkn lam hd w) = w := by
  funext r
  have h1 : toBlocks hkn lam hd (ofW hkn lam hd w) r =
      (TauCeti.complexEuclideanRealCoords (rfl : 2 * (freeCols hkn lam r).card =
        2 * (freeCols hkn lam r).card)).unitBallHomeomorph (w r) := by
    funext a; have h := (cellFinEquiv hkn lam hd).symm_apply_apply ⟨r, a⟩
    dsimp only [toBlocks, ofW, ofBlocks]
    generalize (cellFinEquiv hkn lam hd).symm ((cellFinEquiv hkn lam hd) ⟨r, a⟩) = p at h ⊢
    subst h; rfl
  simp only [toW, h1, Homeomorph.symm_apply_apply]

private theorem ofW_toW {d : ℕ} (hd : 2 * (k * (n - k) - lam.1.card) = d) (x : Fin d → ℝ) :
    ofW hkn lam hd (toW hkn lam hd x) = x := by funext i; simp [ofW, ofBlocks, toW, toBlocks]

private theorem toW_zero {d : ℕ} (hd : 2 * (k * (n - k) - lam.1.card) = d) :
    toW hkn lam hd 0 = 0 := by
  funext r; have hz : toBlocks hkn lam hd 0 r = 0 := rfl
  have hz0 : (0 : ∀ t : Fin k, EuclideanSpace ℂ (Fin (freeCols hkn lam t).card)) r = 0 := rfl
  rw [toW, hz, hz0, Homeomorph.symm_apply_eq, ContinuousLinearEquiv.unitBallHomeomorph_apply,
    map_zero, gaugeRescale_zero]

private theorem mem_closedBall_iff_toW {d : ℕ} (hd : 2 * (k * (n - k) - lam.1.card) = d)
    (x : Fin d → ℝ) :
    x ∈ closedBall (0 : Fin d → ℝ) 1 ↔ ∀ r : Fin k, ‖toW hkn lam hd x r‖ ≤ 1 := by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  refine ⟨fun h r ↦ ?_, fun h i ↦ ?_⟩
  · rw [toW, ContinuousLinearEquiv.norm_unitBallHomeomorph_symm_le_one_iff,
      pi_norm_le_iff_of_nonneg zero_le_one]; exact fun a ↦ h _
  · have hr := h ((cellFinEquiv hkn lam hd).symm i).1
    rw [toW, ContinuousLinearEquiv.norm_unitBallHomeomorph_symm_le_one_iff,
      pi_norm_le_iff_of_nonneg zero_le_one] at hr
    simpa [toBlocks] using hr ((cellFinEquiv hkn lam hd).symm i).2

private theorem mem_ball_iff_toW {d : ℕ} (hd : 2 * (k * (n - k) - lam.1.card) = d)
    (x : Fin d → ℝ) : x ∈ ball (0 : Fin d → ℝ) 1 ↔ ∀ r : Fin k, ‖toW hkn lam hd x r‖ < 1 := by
  rw [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one]
  refine ⟨fun h r ↦ ?_, fun h i ↦ ?_⟩
  · rw [toW, ContinuousLinearEquiv.norm_unitBallHomeomorph_symm_lt_one_iff,
      pi_norm_lt_iff zero_lt_one]; exact fun a ↦ h _
  · have hr := h ((cellFinEquiv hkn lam hd).symm i).1
    rw [toW, ContinuousLinearEquiv.norm_unitBallHomeomorph_symm_lt_one_iff,
      pi_norm_lt_iff zero_lt_one] at hr
    simpa [toBlocks] using hr ((cellFinEquiv hkn lam hd).symm i).2

private theorem mem_sphere_iff_toW {d : ℕ} (hd : 2 * (k * (n - k) - lam.1.card) = d)
    (x : Fin d → ℝ) : x ∈ sphere (0 : Fin d → ℝ) 1 ↔
      (∀ r : Fin k, ‖toW hkn lam hd x r‖ ≤ 1) ∧ ∃ r : Fin k, ‖toW hkn lam hd x r‖ = 1 := by
  have hs : x ∈ sphere (0 : Fin d → ℝ) 1 ↔
      x ∈ closedBall (0 : Fin d → ℝ) 1 ∧ x ∉ ball (0 : Fin d → ℝ) 1 := by
    simp only [mem_sphere_zero_iff_norm, mem_closedBall_zero_iff, mem_ball_zero_iff]
    exact ⟨fun h ↦ ⟨h.le, by simp [h]⟩, fun ⟨h1, h2⟩ ↦ le_antisymm h1 (not_lt.1 h2)⟩
  rw [hs, mem_closedBall_iff_toW hkn lam hd, mem_ball_iff_toW hkn lam hd, not_forall]
  exact and_congr_right fun hle ↦ exists_congr fun r ↦
    ⟨fun h ↦ le_antisymm (hle r) (not_lt.1 h), fun h ↦ by rw [h]; exact lt_irrefl 1⟩

end BlockTransport

/-! ### 5. Characteristic maps, continuity, and boundary mapping -/

section CharacteristicMap

private def orthoFrame {k n : ℕ} {u : Fin k → EuclideanSpace ℂ (Fin n)} (hu : Orthonormal ℂ u) :
    finiteFullRankFrame ℂ k n :=
  ⟨fun r ↦ (u r).ofLp, hu.linearIndependent.map' (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).toLinearMap
    (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).ker⟩

variable {k n : ℕ} (hkn : k ≤ n) (lam : YoungDiagram.BoxDiagram k (n - k))

private def unitaryCols (w : ∀ r : Fin k, EuclideanSpace ℂ (Fin (freeCols hkn lam r).card))
    (r : Fin k) : EuclideanSpace ℂ (Fin n) :=
  composeRange hkn lam w 0 k (EuclideanSpace.single (pivotEmbN hkn lam r) (1 : ℂ))

private def cellFrame {d : ℕ} (hd : 2 * (k * (n - k) - lam.1.card) = d)
    (x : closedBall (0 : Fin d → ℝ) 1) : finiteFullRankFrame ℂ k n :=
  orthoFrame (orthonormal_composeRange hkn lam ((mem_closedBall_iff_toW hkn lam hd x.1).1 x.2))

private theorem continuous_cellFrame {d : ℕ} (hd : 2 * (k * (n - k) - lam.1.card) = d) :
    Continuous (cellFrame hkn lam hd) :=
  Continuous.subtype_mk (continuous_pi fun _ ↦ (PiLp.continuous_ofLp 2 _).comp
    ((continuous_composeRange hkn lam 0 k).comp
      (((continuous_toW hkn lam hd).comp continuous_subtype_val).prodMk continuous_const))) _

private def pivotBaseFrame : finiteFullRankFrame ℂ k n :=
  ⟨fun r ↦ Pi.single (pivotEmbN hkn lam r) 1, by
    simpa [Function.comp_def] using
      (Pi.basisFun ℂ (Fin n)).linearIndependent.comp _ (pivotEmbN hkn lam).injective⟩

private def peelState (u : Fin k → EuclideanSpace ℂ (Fin n)) :
    ℕ → Fin k → EuclideanSpace ℂ (Fin n)
  | 0 => u
  | t + 1 =>
    if ht : t < k then
      fun r ↦ step hkn lam ⟨t, ht⟩
        (-extractVec hkn lam ⟨t, ht⟩ (peelState u t ⟨t, ht⟩)) (peelState u t r)
    else peelState u t

private def extractedW (u : Fin k → EuclideanSpace ℂ (Fin n)) (r : Fin k) :
    EuclideanSpace ℂ (Fin (freeCols hkn lam r).card) :=
  extractVec hkn lam r (peelState hkn lam u r.1 r)

private theorem continuous_peelState (t : ℕ) :
    Continuous (fun u : Fin k → EuclideanSpace ℂ (Fin n) ↦ peelState hkn lam u t) := by
  induction t with
  | zero => exact continuous_id
  | succ t ih =>
    simp only [peelState]; split_ifs with ht
    · have hw : Continuous fun u : Fin k → EuclideanSpace ℂ (Fin n) ↦
          -extractVec hkn lam ⟨t, ht⟩ (peelState hkn lam u t ⟨t, ht⟩) :=
        (((continuous_extractVec hkn lam ⟨t, ht⟩).comp
          ((continuous_apply (⟨t, ht⟩ : Fin k)).comp ih)).neg :
          Continuous fun u ↦ -extractVec hkn lam ⟨t, ht⟩ (peelState hkn lam u t ⟨t, ht⟩))
      exact continuous_pi fun r ↦ continuous_step_comp hkn lam ⟨t, ht⟩ hw
        ((continuous_apply r).comp ih)
    · exact ih

private theorem continuous_extractedW : Continuous (extractedW hkn lam) :=
  continuous_pi fun r ↦ (continuous_extractVec hkn lam r).comp
    ((continuous_apply r).comp (continuous_peelState hkn lam r.1))

private theorem peelState_invariant {u : Fin k → EuclideanSpace ℂ (Fin n)}
    (hu_orth : Orthonormal ℂ u)
    (hu_gt : ∀ r : Fin k, ∀ j : Fin n, pivotEmbN hkn lam r < j → u r j = 0)
    (hu_pos : ∀ r : Fin k, ∃ c : ℝ, 0 < c ∧ u r (pivotEmbN hkn lam r) = (c : ℂ))
    (t : ℕ) (htk : t ≤ k) :
    Orthonormal ℂ (peelState hkn lam u t) ∧
      (∀ s : Fin k, s.1 < t →
        peelState hkn lam u t s = EuclideanSpace.single (pivotEmbN hkn lam s) (1 : ℂ)) ∧
      (∀ r : Fin k, t ≤ r.1 → ∀ j : Fin n, pivotEmbN hkn lam r < j →
        peelState hkn lam u t r j = 0) ∧
      (∀ r : Fin k, t ≤ r.1 →
        peelState hkn lam u t r (pivotEmbN hkn lam r) = u r (pivotEmbN hkn lam r)) ∧
      (∀ s : Fin k, s.1 < t → ‖extractedW hkn lam u s‖ < 1) := by
  induction t with
  | zero =>
    exact ⟨hu_orth, fun _ hs ↦ absurd hs (Nat.not_lt_zero _),
      fun r _ j hj ↦ hu_gt r j hj, fun _ _ ↦ rfl, fun _ hs ↦ absurd hs (Nat.not_lt_zero _)⟩
  | succ t ih =>
    have ht : t < k := by omega
    obtain ⟨ih_orth, ih_single, ih_gt, ih_piv, ih_lt⟩ := ih (Nat.le_of_lt ht)
    let r₀ : Fin k := ⟨t, ht⟩; let y : EuclideanSpace ℂ (Fin n) := peelState hkn lam u t r₀
    let w₀ := extractedW hkn lam u r₀
    have hy_supp : ∀ j : Fin n,
        j ∉ freeCols hkn lam r₀ → j ≠ pivotEmbN hkn lam r₀ → y j = 0 := fun j hj hjp ↦ by
      by_cases hlt : j < pivotEmbN hkn lam r₀
      · rw [mem_freeCols_iff] at hj; push Not at hj
        obtain ⟨s, hsr, rfl⟩ := hj hlt
        have hor := ih_orth.2 (show s ≠ r₀ from hsr.ne); dsimp only at hor
        rw [ih_single s hsr, EuclideanSpace.inner_single_left, map_one, one_mul] at hor; exact hor
      · exact ih_gt r₀ le_rfl j (lt_of_le_of_ne (not_lt.1 hlt) hjp.symm)
    have hnorm_sq := norm_sq_extractVec_add_pivot hkn lam r₀ hy_supp
    have hy_norm : ‖y‖ = 1 := ih_orth.1 r₀; obtain ⟨c, hc_pos, hc_eq⟩ := hu_pos r₀
    have hy_piv : y (pivotEmbN hkn lam r₀) = (c : ℂ) := (ih_piv r₀ le_rfl).trans hc_eq
    have hw₀_lt : ‖w₀‖ < 1 := by
      change ‖extractVec hkn lam r₀ y‖ < 1
      rw [hy_norm, one_pow, hy_piv, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hnorm_sq
      nlinarith [norm_nonneg (extractVec hkn lam r₀ y), mul_self_pos.2 hc_pos.ne']
    have hw₀_le : ‖w₀‖ ≤ 1 := hw₀_lt.le
    have hsqrt : Real.sqrt (1 - ‖w₀‖ ^ 2) = c := by
      change Real.sqrt (1 - ‖extractVec hkn lam r₀ y‖ ^ 2) = c
      rw [hy_norm, one_pow, hy_piv, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hnorm_sq
      rw [show 1 - ‖extractVec hkn lam r₀ y‖ ^ 2 = c ^ 2 by linarith, Real.sqrt_sq hc_pos.le]
    have hstep_r₀ :
        step hkn lam r₀ w₀ (EuclideanSpace.single (pivotEmbN hkn lam r₀) (1 : ℂ)) = y := by
      rw [step_single_pivot_self, hsqrt, ← hy_piv]
      exact embedVec_extractVec_add_of_support hkn lam r₀ hy_supp
    have hpeel_eq : ∀ r : Fin k, peelState hkn lam u (t + 1) r =
        step hkn lam r₀ (-w₀) (peelState hkn lam u t r) := fun r ↦ by
      simp [peelState, ht, r₀, w₀, extractedW]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [orthonormal_iff_ite]; intro i j; rw [hpeel_eq, hpeel_eq]
      exact ((stepIso hkn lam r₀ (by simpa using hw₀_le)).inner_map_map _ _).trans
        (orthonormal_iff_ite.1 ih_orth i j)
    · intro s hs; rw [hpeel_eq]; rcases Nat.lt_succ_iff_lt_or_eq.1 hs with hlt | heq
      · rw [ih_single s hlt, step_single_pivot_ne hkn lam (fun h ↦ by
          have := congrArg Fin.val h; simp [r₀] at this; omega)]
      · have hs_eq : s = r₀ := Fin.ext heq; subst hs_eq
        change step hkn lam r₀ (-w₀) y = _; rw [← hstep_r₀, step_neg_step hkn lam r₀ hw₀_le]
    · intro r hr j hj; rw [hpeel_eq]
      have hsr : r₀ < r := Fin.lt_def.2 (by simp [r₀]; omega)
      rw [step_apply_of_gt_pivot hkn lam r₀ _ _
        (lt_trans ((pivotEmbN hkn lam).strictMono hsr) hj), ih_gt r (by omega) j hj]
    · intro r hr; rw [hpeel_eq]
      have hsr : r₀ < r := Fin.lt_def.2 (by simp [r₀]; omega)
      rw [step_apply_of_gt_pivot hkn lam r₀ _ _ ((pivotEmbN hkn lam).strictMono hsr),
        ih_piv r (by omega)]
    · intro s hs; rcases Nat.lt_succ_iff_lt_or_eq.1 hs with hlt | heq
      · exact ih_lt s hlt
      · exact (Fin.ext heq : s = r₀) ▸ hw₀_lt

private theorem composeRange_peelState {u : Fin k → EuclideanSpace ℂ (Fin n)}
    (hu_orth : Orthonormal ℂ u)
    (hu_gt : ∀ r : Fin k, ∀ j : Fin n, pivotEmbN hkn lam r < j → u r j = 0)
    (hu_pos : ∀ r : Fin k, ∃ c : ℝ, 0 < c ∧ u r (pivotEmbN hkn lam r) = (c : ℂ)) :
    (∀ r : Fin k, ‖extractedW hkn lam u r‖ < 1) ∧
      (∀ r : Fin k, unitaryCols hkn lam (extractedW hkn lam u) r = u r) := by
  have hinv := peelState_invariant hkn lam hu_orth hu_gt hu_pos
  have hw_lt : ∀ r : Fin k, ‖extractedW hkn lam u r‖ < 1 := fun r ↦
    (hinv k le_rfl).2.2.2.2 r r.is_lt
  have hstep : ∀ t ≤ k, ∀ r : Fin k,
      composeRange hkn lam (extractedW hkn lam u) 0 t (peelState hkn lam u t r) = u r := by
    intro t ht r; induction t with
    | zero => rfl
    | succ t iht =>
      have htk : t < k := by omega
      rw [composeRange_split hkn lam _ 0 t 1 (by omega), zero_add,
        composeRange, dite_eq_left htk, composeRange]
      have hpeel : peelState hkn lam u (t + 1) r =
          step hkn lam ⟨t, htk⟩ (-extractedW hkn lam u ⟨t, htk⟩) (peelState hkn lam u t r) := by
        simp [peelState, htk, extractedW]
      change composeRange hkn lam (extractedW hkn lam u) 0 t
        (step hkn lam ⟨t, htk⟩ (extractedW hkn lam u ⟨t, htk⟩)
          (peelState hkn lam u (t + 1) r)) = _
      rw [hpeel]
      have hneg := step_neg_step hkn lam ⟨t, htk⟩ (w := -extractedW hkn lam u ⟨t, htk⟩)
        (by simpa using (hw_lt ⟨t, htk⟩).le) (peelState hkn lam u t r)
      rw [neg_neg] at hneg; rw [hneg]; exact iht (Nat.le_of_lt htk)
  exact ⟨hw_lt, fun r ↦ by
    rw [unitaryCols, ← (hinv k le_rfl).2.1 r r.is_lt]; exact hstep k le_rfl r⟩

private theorem extractedW_unitaryCols
    {w : ∀ r : Fin k, EuclideanSpace ℂ (Fin (freeCols hkn lam r).card)}
    (hw : ∀ r, ‖w r‖ ≤ 1) : extractedW hkn lam (unitaryCols hkn lam w) = w := by
  let u := unitaryCols hkn lam w
  have hmain : ∀ t ≤ k,
      (∀ r : Fin k, peelState hkn lam u t r =
        composeRange hkn lam w t (k - t) (EuclideanSpace.single (pivotEmbN hkn lam r) (1 : ℂ))) ∧
      (∀ s : Fin k, s.1 < t → extractedW hkn lam u s = w s) := by
    intro t ht; induction t with
    | zero => exact ⟨fun _ ↦ rfl, fun _ hs ↦ absurd hs (Nat.not_lt_zero _)⟩
    | succ t iht =>
      have htk : t < k := by omega
      obtain ⟨ih_peel, ih_w⟩ := iht (Nat.le_of_lt htk)
      let r₀ : Fin k := ⟨t, htk⟩
      have hpeel_r₀ : peelState hkn lam u t r₀ =
          step hkn lam r₀ (w r₀) (EuclideanSpace.single (pivotEmbN hkn lam r₀) (1 : ℂ)) := by
        rw [ih_peel r₀, show k - t = 1 + (k - (t + 1)) by omega,
          composeRange_split hkn lam w t 1 _ (by omega),
          composeRange_single_pivot_of_lt hkn lam w (Nat.lt_succ_self t),
          composeRange, dite_eq_left htk, composeRange]
      have hw_r₀ : extractedW hkn lam u r₀ = w r₀ := by
        rw [extractedW, hpeel_r₀, step_single_pivot_self]
        exact extractVec_embedVec_add_smul hkn lam r₀ (w r₀) _
      refine ⟨fun r ↦ ?_, fun s hs ↦ ?_⟩
      · simp only [peelState, dite_eq_left htk]
        change step hkn lam r₀ (-extractedW hkn lam u r₀) (peelState hkn lam u t r) = _
        rw [hw_r₀, ih_peel r, show k - t = 1 + (k - (t + 1)) by omega,
          composeRange_split hkn lam w t 1 _ (by omega), composeRange, dite_eq_left htk,
          composeRange]; exact step_neg_step hkn lam r₀ (hw r₀) _
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hs with hlt | heq
        · exact ih_w s hlt
        · exact (Fin.ext heq : s = r₀) ▸ hw_r₀
  funext r; exact (hmain k le_rfl).2 r r.is_lt

private theorem flagEchelon_mem_flag_succ {V : finiteGrassmannian ℂ k n} (r : Fin k) :
    (Pi.basisFun ℂ (Fin n)).flagEchelon V.1 (pivotEmbN hkn lam r) ∈
      (Pi.basisFun ℂ (Fin n)).flag (pivotEmbN hkn lam r).succ :=
  (Pi.basisFun ℂ (Fin n)).flagEchelon_mem_flag V.1 (pivotEmbN hkn lam r)

private theorem linearIndependent_flagEchelon_pivot {V : finiteGrassmannian ℂ k n}
    (hV : V ∈ schubertCell k n lam) :
    LinearIndependent ℂ fun r : Fin k ↦
      (WithLp.toLp 2 ((Pi.basisFun ℂ (Fin n)).flagEchelon V.1 (pivotEmbN hkn lam r)) :
        EuclideanSpace ℂ (Fin n)) := by
  have hpiv : (Pi.basisFun ℂ (Fin n)).flagPivots V.1 = Finset.univ.image (pivotEmbN hkn lam) := by
    rw [(mem_schubertCell_iff hkn lam V).1 hV, ← image_pivotEmbN hkn lam]
  have hli : LinearIndependent ℂ fun r : Fin k ↦
      (Pi.basisFun ℂ (Fin n)).flagEchelon V.1 (pivotEmbN hkn lam r) :=
    (Module.Basis.linearIndependent_flagEchelon (b := Pi.basisFun ℂ (Fin n)) (W := V.1)).comp
      (fun r : Fin k ↦ ⟨pivotEmbN hkn lam r, by
        rw [hpiv]; exact Finset.mem_image_of_mem _ (Finset.mem_univ r)⟩)
      fun _ _ h ↦ (pivotEmbN hkn lam).injective (congrArg Subtype.val h)
  exact hli.map' (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).symm.toLinearMap
    (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).symm.ker

private theorem gramSchmidtNormed_flagEchelon_props {V : finiteGrassmannian ℂ k n}
    (hV : V ∈ schubertCell k n lam) :
    let v : Fin k → EuclideanSpace ℂ (Fin n) :=
      fun r ↦ WithLp.toLp 2 ((Pi.basisFun ℂ (Fin n)).flagEchelon V.1 (pivotEmbN hkn lam r))
    let u : Fin k → EuclideanSpace ℂ (Fin n) := fun r ↦ gramSchmidtNormed ℂ v r
    Orthonormal ℂ u ∧
      (∀ r : Fin k, ∀ j : Fin n, pivotEmbN hkn lam r < j → u r j = 0) ∧
      (∀ r : Fin k, ∃ c : ℝ, 0 < c ∧ u r (pivotEmbN hkn lam r) = (c : ℂ)) ∧
      (Submodule.span ℂ (Set.range fun r ↦ (u r).ofLp) = V.1) := by
  intro v u; have hli := linearIndependent_flagEchelon_pivot hkn lam hV
  have hpiv : ∀ r : Fin k,
      pivotEmbN hkn lam r ∈ (Pi.basisFun ℂ (Fin n)).flagPivots V.1 := fun r ↦ by
    rw [(mem_schubertCell_iff hkn lam V).1 hV, ← image_pivotEmbN hkn lam]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ r)
  have hv_gt : ∀ r : Fin k, ∀ j : Fin n, pivotEmbN hkn lam r < j → v r j = 0 := fun r j hj ↦ by
    simpa [v] using (Pi.basisFun ℂ (Fin n)).mem_flag_iff_repr_eq_zero.1
      (flagEchelon_mem_flag_succ hkn lam r) j (Fin.succ_le_castSucc_iff.2 hj)
  have hv_piv : ∀ s r : Fin k, v s (pivotEmbN hkn lam r) = if s = r then 1 else 0 := fun s r ↦ by
    have hr := Module.Basis.repr_flagEchelon (pivotEmbN hkn lam s) (hpiv r)
    rw [Pi.basisFun_repr] at hr
    change (Pi.basisFun ℂ (Fin n)).flagEchelon V.1 (pivotEmbN hkn lam s) (pivotEmbN hkn lam r) = _
    rw [hr, Finsupp.single_apply]; simp [(pivotEmbN hkn lam).injective.eq_iff]
  have hgs_mem : ∀ r : Fin k, ∀ j : Fin n, pivotEmbN hkn lam r < j →
      gramSchmidt ℂ v r j = 0 := fun r j hj ↦ by
    refine Submodule.span_induction (p := fun y _ ↦ y j = 0) ?_ (by simp)
      (fun _ _ _ _ ha hb ↦ by simp [ha, hb]) (fun _ _ _ ha ↦ by simp [ha])
      (gramSchmidt_mem_span ℂ v le_rfl)
    rintro _ ⟨s, hs, rfl⟩; exact hv_gt s j (lt_of_le_of_lt ((pivotEmbN hkn lam).monotone hs) hj)
  have hgs_piv : ∀ r : Fin k, gramSchmidt ℂ v r (pivotEmbN hkn lam r) = 1 := fun r ↦ by
    have hdef := congrArg (fun z : EuclideanSpace ℂ (Fin n) ↦ z (pivotEmbN hkn lam r))
      (gramSchmidt_def'' ℂ v r)
    simp only [PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
      smul_eq_mul] at hdef
    rw [Finset.sum_eq_zero (fun s hs ↦ by
      rw [hgs_mem s _ ((pivotEmbN hkn lam).strictMono (Finset.mem_Iio.1 hs)), mul_zero]),
      add_zero] at hdef; rw [← hdef, hv_piv r r, ite_eq_left rfl]
  refine ⟨gramSchmidtNormed_orthonormal hli,
    fun r j hj ↦ by simp [u, gramSchmidtNormed, hgs_mem r j hj],
    fun r ↦ ⟨‖gramSchmidt ℂ v r‖⁻¹, inv_pos.2 (norm_pos_iff.2 (gramSchmidt_ne_zero r hli)), by
      simp [u, gramSchmidtNormed, hgs_piv r]⟩, ?_⟩
  have h1 := congrArg (Submodule.map (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).toLinearMap)
    ((span_gramSchmidtNormed_range (𝕜 := ℂ) v).trans (span_gramSchmidt ℂ v))
  rw [Submodule.map_span, Submodule.map_span, ← Set.range_comp, ← Set.range_comp] at h1
  refine h1.trans (Eq.trans ?_
    (Module.Basis.span_flagEchelon (b := Pi.basisFun ℂ (Fin n)) (W := V.1)))
  change Submodule.span ℂ
    (Set.range fun r ↦ (Pi.basisFun ℂ (Fin n)).flagEchelon V.1 (pivotEmbN hkn lam r)) = _
  congr 1; ext x; simp only [Set.mem_range, Subtype.exists]
  exact ⟨fun ⟨r, hr⟩ ↦ ⟨pivotEmbN hkn lam r, hpiv r, hr⟩, fun ⟨j, hj, hx⟩ ↦ by
    rw [(mem_schubertCell_iff hkn lam V).1 hV, ← image_pivotEmbN hkn lam, Finset.mem_image] at hj
    obtain ⟨r, _, rfl⟩ := hj; exact ⟨r, hx⟩⟩

private theorem frameSpan_unitaryCols_mem_schubertCell
    {w : ∀ r : Fin k, EuclideanSpace ℂ (Fin (freeCols hkn lam r).card)} (hw : ∀ r, ‖w r‖ < 1) :
    frameSpan (orthoFrame (orthonormal_composeRange hkn lam fun r ↦ (hw r).le)) ∈
      schubertCell k n lam := by
  let V := frameSpan (orthoFrame (orthonormal_composeRange hkn lam fun r ↦ (hw r).le))
  change V ∈ schubertCell k n lam; rw [mem_schubertCell_iff hkn, ← image_pivotEmbN hkn lam]
  refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · intro j hj; rw [Finset.mem_image] at hj; obtain ⟨r, _, rfl⟩ := hj
    rw [Module.Basis.mem_flagPivots]; refine ⟨(unitaryCols hkn lam w r).ofLp, ?_, ?_, ?_⟩
    · change (unitaryCols hkn lam w r).ofLp ∈ (frameSpan _).1; rw [coe_frameSpan]
      exact Submodule.subset_span (Set.mem_range_self r)
    · rw [Module.Basis.mem_flag_iff_repr_eq_zero]; intro l hl; rw [unitaryCols]
      simpa using composeRange_single_pivot_apply_gt hkn lam w r (Fin.succ_le_castSucc_iff.1 hl)
    · rw [Pi.basisFun_repr, WithLp.ofLp_toLp]; change unitaryCols hkn lam w r _ ≠ 0
      rw [unitaryCols, composeRange_single_pivot_apply_pivot]
      exact Complex.ofReal_ne_zero.2
        (Real.sqrt_pos.2 (by nlinarith [norm_nonneg (w r), hw r])).ne'
  · rw [Module.Basis.card_flagPivots, V.2, Finset.card_image_of_injective _
      (pivotEmbN hkn lam).injective, Finset.card_univ, Fintype.card_fin]

private theorem mem_span_iic_of_upperTriangular {k n : ℕ} {p : Fin k ↪o Fin n}
    {a : Fin k → EuclideanSpace ℂ (Fin n)}
    (ha_gt : ∀ s : Fin k, ∀ j : Fin n, p s < j → a s j = 0)
    (ha_piv : ∀ s : Fin k, a s (p s) ≠ 0)
    {y : EuclideanSpace ℂ (Fin n)} (hy : y ∈ Submodule.span ℂ (Set.range a))
    {r : Fin k} (hyr : ∀ t : Fin k, r < t → y (p t) = 0) :
    y ∈ Submodule.span ℂ (a '' (Finset.Iic r : Finset (Fin k))) := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun ℂ |>.1 hy
  have hc_zero : ∀ m : ℕ, ∀ t : Fin k, k - t.1 ≤ m → r < t → c t = 0 := by
    intro m; induction m with
    | zero => intro t hm; omega
    | succ m ihm =>
      intro t hm hrt
      have hgt : ∀ t' : Fin k, t < t' → c t' = 0 := fun t' htt' ↦
        ihm t' (by have := Fin.lt_def.1 htt'; omega) (hrt.trans htt')
      have heval := congrArg (fun z : EuclideanSpace ℂ (Fin n) ↦ z (p t)) hc
      rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single t (fun t' _ hne ↦ by
        rw [PiLp.smul_apply, smul_eq_mul]
        rcases lt_or_gt_of_ne hne with hlt | hgt'
        · rw [ha_gt t' (p t) (p.strictMono hlt), mul_zero]
        · rw [hgt t' hgt', zero_mul]) (fun ht_u ↦ absurd (Finset.mem_univ t) ht_u),
        PiLp.smul_apply, smul_eq_mul, hyr t hrt] at heval
      exact (mul_eq_zero.1 heval).resolve_right (ha_piv t)
  refine (Submodule.mem_span_image_finset_iff_exists_fun' (R := ℂ) (s := Finset.Iic r)).2 ⟨c, ?_⟩
  rw [← hc, ← Finset.sum_subset (Finset.subset_univ (Finset.Iic r)) fun t _ ht ↦ ?_]
  rw [Finset.mem_Iic, not_le] at ht; rw [hc_zero k t (Nat.sub_le k t.1) ht, zero_smul]

private theorem gramSchmidtNormed_flagEchelon_eq_unitaryCols
    {w : ∀ r : Fin k, EuclideanSpace ℂ (Fin (freeCols hkn lam r).card)} (hw : ∀ r, ‖w r‖ < 1) :
    let V : finiteGrassmannian ℂ k n :=
      frameSpan (orthoFrame (orthonormal_composeRange hkn lam fun r ↦ (hw r).le))
    ∀ r : Fin k,
      gramSchmidtNormed ℂ (fun s ↦ WithLp.toLp 2
        ((Pi.basisFun ℂ (Fin n)).flagEchelon V.1 (pivotEmbN hkn lam s))) r =
        unitaryCols hkn lam w r := by
  intro V r; let u := unitaryCols hkn lam w
  let v : Fin k → EuclideanSpace ℂ (Fin n) := fun s ↦
    WithLp.toLp 2 ((Pi.basisFun ℂ (Fin n)).flagEchelon V.1 (pivotEmbN hkn lam s))
  obtain ⟨hu'_orth, hu'_gt, hu'_pos, hu'_span⟩ := gramSchmidtNormed_flagEchelon_props hkn lam
    (frameSpan_unitaryCols_mem_schubertCell hkn lam hw)
  let u' : Fin k → EuclideanSpace ℂ (Fin n) := fun s ↦ gramSchmidtNormed ℂ v s
  have hu_orth : Orthonormal ℂ u := orthonormal_composeRange hkn lam fun s ↦ (hw s).le
  have hu_gt : ∀ s : Fin k, ∀ j : Fin n, pivotEmbN hkn lam s < j → u s j = 0 := fun s j hj ↦
    composeRange_single_pivot_apply_gt hkn lam w s hj
  have hu_piv : ∀ s : Fin k, u s (pivotEmbN hkn lam s) ≠ 0 := fun s ↦ by
    change unitaryCols hkn lam w s (pivotEmbN hkn lam s) ≠ 0
    rw [unitaryCols, composeRange_single_pivot_apply_pivot]
    exact Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by nlinarith [norm_nonneg (w s), hw s])).ne'
  have hu'_piv : ∀ s : Fin k, u' s (pivotEmbN hkn lam s) ≠ 0 := fun s ↦ by
    obtain ⟨c', hc', heq⟩ := hu'_pos s; rw [heq]; exact Complex.ofReal_ne_zero.2 hc'.ne'
  have hspan_eq : Submodule.span ℂ (Set.range u) = Submodule.span ℂ (Set.range u') := by
    have h0 : Submodule.span ℂ (Set.range fun s ↦ (u s).ofLp) =
        Submodule.span ℂ (Set.range fun s ↦ (u' s).ofLp) := by
      rw [hu'_span]; exact (coe_frameSpan (𝕜 := ℂ) (orthoFrame hu_orth)).symm
    have hmap := congrArg (Submodule.map (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).symm.toLinearMap) h0
    rw [Submodule.map_span, Submodule.map_span, ← Set.range_comp, ← Set.range_comp] at hmap
    exact hmap
  have hu'_in : u' r ∈ Submodule.span ℂ (u '' (Finset.Iic r : Finset (Fin k))) :=
    mem_span_iic_of_upperTriangular hu_gt hu_piv
      (hspan_eq.symm ▸ Submodule.subset_span (Set.mem_range_self r))
      fun t hrt ↦ hu'_gt r _ ((pivotEmbN hkn lam).strictMono hrt)
  obtain ⟨c, hc⟩ :=
    (Submodule.mem_span_image_finset_iff_exists_fun' (R := ℂ) (s := Finset.Iic r)).1 hu'_in
  have hu'_orth_u : ∀ s < r, ⟪u s, u' r⟫_ℂ = 0 := fun s hsr ↦ by
    have hus_in : u s ∈ Submodule.span ℂ (u' '' (Finset.Iic s : Finset (Fin k))) :=
      mem_span_iic_of_upperTriangular hu'_gt hu'_piv
        (hspan_eq ▸ Submodule.subset_span (Set.mem_range_self s))
        fun t hst ↦ hu_gt s _ ((pivotEmbN hkn lam).strictMono hst)
    refine Submodule.span_induction (p := fun y _ ↦ ⟪y, u' r⟫_ℂ = 0) ?_ (by simp)
      (fun _ _ _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
      (fun _ _ _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hus_in
    rintro _ ⟨t, ht, rfl⟩; exact hu'_orth.2 (lt_of_le_of_lt (Finset.mem_Iic.1 ht) hsr).ne
  have hc_zero : ∀ s ∈ Finset.Iic r, s ≠ r → c s = 0 := fun s hs hne ↦ by
    have h0 := hu'_orth_u s (lt_of_le_of_ne (Finset.mem_Iic.1 hs) hne)
    rw [← hc, inner_sum] at h0; simp only [inner_smul_right] at h0
    rw [Finset.sum_eq_single s (fun t _ hts ↦ by
      rw [orthonormal_iff_ite.1 hu_orth s t, ite_eq_right hts.symm, mul_zero])
      (fun hns ↦ absurd hs hns), orthonormal_iff_ite.1 hu_orth s s, ite_eq_left rfl,
      mul_one] at h0; exact h0
  have hu'_eq : u' r = c r • u r := by
    rw [← hc, Finset.sum_eq_single r (fun s hs hne ↦ by rw [hc_zero s hs hne, zero_smul])
      (fun hnr ↦ absurd (Finset.mem_Iic.2 le_rfl) hnr)]
  obtain ⟨c', hc'_pos, hc'_eq⟩ := hu'_pos r
  have hc_u : u r (pivotEmbN hkn lam r) = ((Real.sqrt (1 - ‖w r‖ ^ 2) : ℝ) : ℂ) :=
    composeRange_single_pivot_apply_pivot hkn lam w r
  have hsqrt_pos : 0 < Real.sqrt (1 - ‖w r‖ ^ 2) :=
    Real.sqrt_pos.2 (by nlinarith [norm_nonneg (w r), hw r])
  have hcoord : c r * ((Real.sqrt (1 - ‖w r‖ ^ 2) : ℝ) : ℂ) = (c' : ℂ) := by
    have h := congrArg (fun z : EuclideanSpace ℂ (Fin n) ↦ z (pivotEmbN hkn lam r)) hu'_eq
    change (u' r).ofLp (pivotEmbN hkn lam r) = c r * u r (pivotEmbN hkn lam r) at h
    rw [hc'_eq, hc_u] at h; exact h.symm
  have hscalar : c r = ((c' / Real.sqrt (1 - ‖w r‖ ^ 2) : ℝ) : ℂ) := by
    push_cast; exact eq_div_of_mul_eq (Complex.ofReal_ne_zero.2 hsqrt_pos.ne') hcoord
  have hnorm_c : ‖c r‖ = 1 := by
    have h1 : ‖u' r‖ = 1 := hu'_orth.1 r
    rw [hu'_eq, norm_smul, hu_orth.1 r, mul_one] at h1; exact h1
  have hratio_one : c' / Real.sqrt (1 - ‖w r‖ ^ 2) = 1 := by
    rw [hscalar, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (div_pos hc'_pos hsqrt_pos)] at hnorm_c; exact hnorm_c
  rw [hscalar, hratio_one, Complex.ofReal_one, one_smul] at hu'_eq; exact hu'_eq

private def cellMapInv {d : ℕ} (hd : 2 * (k * (n - k) - lam.1.card) = d)
    (V : finiteGrassmannian ℂ k n) : Fin d → ℝ :=
  let v : Fin k → EuclideanSpace ℂ (Fin n) :=
    fun r ↦ WithLp.toLp 2 ((Pi.basisFun ℂ (Fin n)).flagEchelon V.1 (pivotEmbN hkn lam r))
  ofW hkn lam hd (extractedW hkn lam fun r ↦ gramSchmidtNormed ℂ v r)

private def pivotSubmatrix (f : finiteFullRankFrame ℂ k n) : Matrix (Fin k) (Fin k) ℂ :=
  fun i r ↦ f.1 i (pivotEmbN hkn lam r)

private theorem isUnit_pivotSubmatrix {f : finiteFullRankFrame ℂ k n}
    (hf : frameSpan f ∈ schubertCell k n lam) : IsUnit (pivotSubmatrix hkn lam f) := by
  rw [← Matrix.linearIndependent_row_iff_isUnit, Fintype.linearIndependent_iff]
  intro c hc; let x : Fin n → ℂ := ∑ i : Fin k, c i • f.1 i
  have hx_mem : x ∈ (frameSpan f).1 := by
    rw [coe_frameSpan]; exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  have hx0 : x = 0 := Module.Basis.eq_zero_of_repr_flagPivots_eq_zero (b := Pi.basisFun ℂ (Fin n))
    hx_mem fun j hj ↦ by
      rw [(mem_schubertCell_iff hkn lam (frameSpan f)).1 hf, ← image_pivotEmbN hkn lam,
        Finset.mem_image] at hj
      obtain ⟨r, _, rfl⟩ := hj; have hcr := congrFun hc r
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcr
      simpa [x, pivotSubmatrix, Finset.sum_apply, Pi.basisFun_repr] using hcr
  exact Fintype.linearIndependent_iff.1 f.2 c hx0

private theorem inv_pivotSubmatrix_mul_frame {f : finiteFullRankFrame ℂ k n}
    (hf : frameSpan f ∈ schubertCell k n lam) (r : Fin k) :
    (fun j : Fin n ↦ ∑ i : Fin k, (pivotSubmatrix hkn lam f)⁻¹ r i * f.1 i j) =
      (Pi.basisFun ℂ (Fin n)).flagEchelon (frameSpan f).1 (pivotEmbN hkn lam r) := by
  let g : Fin n → ℂ := fun j ↦ ∑ i : Fin k, (pivotSubmatrix hkn lam f)⁻¹ r i * f.1 i j
  have hg_eq : g = ∑ i : Fin k, (pivotSubmatrix hkn lam f)⁻¹ r i • f.1 i := by
    ext j; simp [g, Finset.sum_apply]
  have hg_mem : g ∈ (frameSpan f).1 := by
    rw [hg_eq, coe_frameSpan]; exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  have hpiv : ∀ t : Fin k, pivotEmbN hkn lam t ∈
      (Pi.basisFun ℂ (Fin n)).flagPivots (frameSpan f).1 := fun t ↦ by
    rw [(mem_schubertCell_iff hkn lam (frameSpan f)).1 hf, ← image_pivotEmbN hkn lam]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ t)
  have hmul : (pivotSubmatrix hkn lam f)⁻¹ * pivotSubmatrix hkn lam f = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 (isUnit_pivotSubmatrix hkn lam hf))
  rw [← sub_eq_zero]
  refine Module.Basis.eq_zero_of_repr_flagPivots_eq_zero (b := Pi.basisFun ℂ (Fin n))
    ((frameSpan f).1.sub_mem hg_mem ((Pi.basisFun ℂ (Fin n)).flagEchelon_mem _ _)) fun j hj ↦ ?_
  rw [(mem_schubertCell_iff hkn lam (frameSpan f)).1 hf, ← image_pivotEmbN hkn lam,
    Finset.mem_image] at hj
  obtain ⟨t, _, rfl⟩ := hj
  have h1 : g (pivotEmbN hkn lam t) = if r = t then 1 else 0 := by
    simpa [g, pivotSubmatrix, Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hmul r) t
  have h2 := Module.Basis.repr_flagEchelon (b := Pi.basisFun ℂ (Fin n)) (W := (frameSpan f).1)
    (pivotEmbN hkn lam r) (hpiv t)
  rw [Pi.basisFun_repr] at h2; rw [map_sub, Finsupp.sub_apply, Pi.basisFun_repr, Pi.basisFun_repr]
  change g (pivotEmbN hkn lam t) - _ = 0; rw [h1, h2, Finsupp.single_apply, sub_eq_zero]
  simp [(pivotEmbN hkn lam).injective.eq_iff]

/-- The characteristic partial equivalence of the Schubert cell `schubertCell k n lam` of
`finiteGrassmannian ℂ k n` (Milnor–Stasheff §6), defined when `k ≤ n` and
`2 * (k * (n - k) - lam.1.card) = d`. -/
def cellMap {d : ℕ} (hd : 2 * (k * (n - k) - lam.1.card) = d) :
    PartialEquiv (Fin d → ℝ) (finiteGrassmannian ℂ k n) where
  toFun x := by
    classical
    exact if hx : x ∈ closedBall 0 1 then frameSpan (cellFrame hkn lam hd ⟨x, hx⟩)
      else frameSpan (pivotBaseFrame hkn lam)
  invFun := cellMapInv hkn lam hd; source := ball 0 1; target := schubertCell k n lam
  map_source' x hx := by
    classical
    rw [dite_eq_left (ball_subset_closedBall hx)]
    exact frameSpan_unitaryCols_mem_schubertCell hkn lam ((mem_ball_iff_toW hkn lam hd x).1 hx)
  map_target' V hV := by
    obtain ⟨hu_orth, hu_gt, hu_pos, _⟩ := gramSchmidtNormed_flagEchelon_props hkn lam hV
    dsimp only [cellMapInv]; rw [mem_ball_iff_toW hkn lam hd, toW_ofW]
    exact (composeRange_peelState hkn lam hu_orth hu_gt hu_pos).1
  left_inv' x hx := by
    classical
    have hcl : x ∈ closedBall 0 1 := ball_subset_closedBall hx; rw [dite_eq_left hcl]
    have hw : ∀ r, ‖toW hkn lam hd x r‖ < 1 := (mem_ball_iff_toW hkn lam hd x).1 hx
    have heq : (fun r ↦ gramSchmidtNormed ℂ (fun s ↦ WithLp.toLp 2
        ((Pi.basisFun ℂ (Fin n)).flagEchelon
          (frameSpan (cellFrame hkn lam hd ⟨x, hcl⟩)).1 (pivotEmbN hkn lam s))) r) =
        unitaryCols hkn lam (toW hkn lam hd x) :=
      funext (gramSchmidtNormed_flagEchelon_eq_unitaryCols hkn lam hw)
    change ofW hkn lam hd (extractedW hkn lam _) = x
    rw [heq, extractedW_unitaryCols hkn lam (fun r ↦ (hw r).le), ofW_toW]
  right_inv' V hV := by
    classical
    obtain ⟨hu_orth, hu_gt, hu_pos, hu_span⟩ := gramSchmidtNormed_flagEchelon_props hkn lam hV
    let u : Fin k → EuclideanSpace ℂ (Fin n) := fun r ↦ gramSchmidtNormed ℂ
      (fun s ↦ WithLp.toLp 2 ((Pi.basisFun ℂ (Fin n)).flagEchelon V.1 (pivotEmbN hkn lam s))) r
    obtain ⟨hw_lt, hw_eq⟩ := composeRange_peelState hkn lam hu_orth hu_gt hu_pos
    have hcl : cellMapInv hkn lam hd V ∈ closedBall 0 1 := by
      rw [mem_closedBall_iff_toW hkn lam hd]; intro r
      change ‖toW hkn lam hd (ofW hkn lam hd (extractedW hkn lam u)) r‖ ≤ 1
      rw [toW_ofW]; exact (hw_lt r).le
    rw [dite_eq_left hcl]; apply Subtype.ext; rw [coe_frameSpan]
    have hframe : (cellFrame hkn lam hd ⟨cellMapInv hkn lam hd V, hcl⟩).1 =
        fun r ↦ (u r).ofLp := funext fun r ↦ by
      change (unitaryCols hkn lam
        (toW hkn lam hd (ofW hkn lam hd (extractedW hkn lam u))) r).ofLp = (u r).ofLp
      rw [toW_ofW, hw_eq r]
    rw [hframe]; exact hu_span

/-- The source of `cellMap hkn lam hd` is `ball 0 1`. -/
@[simp, grind =]
theorem cellMap_source {d : ℕ} (hd : 2 * (k * (n - k) - lam.1.card) = d) :
    (cellMap hkn lam hd).source = ball 0 1 := by simp [cellMap]

/-- The target of `cellMap hkn lam hd` is `schubertCell k n lam`. -/
@[simp, grind =]
theorem cellMap_target {d : ℕ} (hd : 2 * (k * (n - k) - lam.1.card) = d) :
    (cellMap hkn lam hd).target = schubertCell k n lam := by simp [cellMap]

/-- The characteristic map `cellMap hkn lam hd` sends `ball 0 1` onto `schubertCell k n lam`. -/
theorem image_cellMap_ball {d : ℕ} (hd : 2 * (k * (n - k) - lam.1.card) = d) :
    cellMap hkn lam hd '' ball 0 1 = schubertCell k n lam :=
  (cellMap hkn lam hd).image_source_eq_target

/-- Every Schubert cell `schubertCell k n lam` is nonempty when `k ≤ n`. -/
theorem nonempty_schubertCell (hkn : k ≤ n) : (schubertCell k n lam).Nonempty := by
  rw [← image_cellMap_ball hkn lam rfl]
  exact ⟨cellMap hkn lam rfl 0, mem_image_of_mem _ (mem_ball_self zero_lt_one)⟩

/-- At the origin `0`, `cellMap hkn lam hd` evaluates to the coordinate `k`-plane spanned by the
standard basis vectors at the jump pivots of `lam`. -/
theorem cellMap_zero {d : ℕ} (hd : 2 * (k * (n - k) - lam.1.card) = d) :
    cellMap hkn lam hd 0 =
      ⟨Submodule.span ℂ
        (Set.range fun r : Fin k ↦
          Pi.single (Fin.cast (Nat.add_sub_cancel' hkn) (lam.pivotEmb r)) (1 : ℂ)),
        by
          have hli : LinearIndependent ℂ fun r : Fin k ↦
              (Pi.single (Fin.cast (Nat.add_sub_cancel' hkn) (lam.pivotEmb r)) (1 : ℂ) :
                Fin n → ℂ) := by
            simpa [Function.comp_def] using
              (Pi.basisFun ℂ (Fin n)).linearIndependent.comp _
                ((Fin.cast_injective _).comp lam.pivotEmb.injective)
          rw [finrank_span_eq_card hli, Fintype.card_fin]⟩ := by
  classical
  have hcl : (0 : Fin d → ℝ) ∈ closedBall 0 1 := mem_closedBall_self zero_le_one
  change dite (0 ∈ closedBall 0 1) _ _ = _
  rw [dite_eq_left hcl]; apply Subtype.ext; rw [coe_frameSpan]; congr 1; ext y
  have hw0 : toW hkn lam hd 0 = 0 := toW_zero hkn lam hd
  have h0_apply : ∀ s : Fin k, (0 : ∀ t : Fin k,
      EuclideanSpace ℂ (Fin (freeCols hkn lam t).card)) s = 0 := fun _ ↦ rfl
  have hstep0 : ∀ (s : Fin k) (z : EuclideanSpace ℂ (Fin n)),
      step hkn lam s (0 : EuclideanSpace ℂ (Fin (freeCols hkn lam s).card)) z = z := fun s z ↦ by
    have hemb0 : embedVec hkn lam s 0 = 0 := by simp [embedVec]
    simp [step, cayleyReflection, hemb0]
  have hcomp0 : ∀ a d z, composeRange hkn lam 0 a d z = z := fun a d z ↦ by
    induction d generalizing a with
    | zero => rfl
    | succ d ih =>
      simp only [composeRange]; split_ifs with ha; · rw [ih, h0_apply ⟨a, ha⟩, hstep0]
      rfl
  simp only [cellFrame, orthoFrame, hw0, hcomp0, Set.mem_range]; rfl

/-- The characteristic map `cellMap hkn lam hd` is continuous on `closedBall 0 1`. -/
theorem continuousOn_cellMap {d : ℕ} (hd : 2 * (k * (n - k) - lam.1.card) = d) :
    ContinuousOn (cellMap hkn lam hd) (closedBall 0 1) := by
  classical
  rw [continuousOn_iff_continuous_domRestrict]
  have heq : (closedBall (0 : Fin d → ℝ) 1).domRestrict (cellMap hkn lam hd) =
      fun x ↦ frameSpan (cellFrame hkn lam hd x) := funext fun x ↦ dite_eq_left x.2
  rw [heq]; exact continuous_frameSpan.comp (continuous_cellFrame hkn lam hd)

private def vFrame (f : finiteFullRankFrame ℂ k n) (r : Fin k) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 fun j ↦ ∑ i : Fin k, (pivotSubmatrix hkn lam f)⁻¹ r i * f.1 i j

private theorem vFrame_eq_of_mem {f : finiteFullRankFrame ℂ k n}
    (hf : frameSpan f ∈ schubertCell k n lam) : vFrame hkn lam f = fun r ↦ WithLp.toLp 2
      ((Pi.basisFun ℂ (Fin n)).flagEchelon (frameSpan f).1 (pivotEmbN hkn lam r)) :=
  funext fun r ↦ congrArg (WithLp.toLp 2) (inv_pivotSubmatrix_mul_frame hkn lam hf r)

private theorem continuousOn_pivotSubmatrix_inv :
    ContinuousOn (fun f : finiteFullRankFrame ℂ k n ↦ (pivotSubmatrix hkn lam f)⁻¹)
      (frameSpan ⁻¹' schubertCell k n lam) := by
  have hM_cont : Continuous (pivotSubmatrix hkn lam) := continuous_matrix fun i r ↦
    (continuous_apply (pivotEmbN hkn lam r)).comp ((continuous_apply i).comp continuous_subtype_val)
  intro f hf
  have hdet_ne : (pivotSubmatrix hkn lam f).det ≠ 0 := isUnit_iff_ne_zero.1
    ((Matrix.isUnit_iff_isUnit_det _).1 (isUnit_pivotSubmatrix hkn lam hf))
  have hinv_cont : ContinuousAt (Ring.inverse : ℂ → ℂ) (pivotSubmatrix hkn lam f).det := by
    rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hdet_ne
  exact ((continuousAt_matrix_inv (pivotSubmatrix hkn lam f) hinv_cont).comp
    hM_cont.continuousAt).continuousWithinAt

private theorem continuousOn_vFrame :
    ContinuousOn (vFrame hkn lam) (frameSpan ⁻¹' schubertCell k n lam) :=
  continuousOn_pi.2 fun r ↦ (PiLp.continuous_toLp 2 _).comp_continuousOn
    (continuousOn_pi.2 fun j ↦ continuousOn_finsetSum _ fun i _ ↦ ContinuousOn.mul
      ((continuous_id.matrix_elem r i).comp_continuousOn (continuousOn_pivotSubmatrix_inv hkn lam))
      ((continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)).continuousOn)

private theorem coe_cellMap_symm {d : ℕ} (hd : 2 * (k * (n - k) - lam.1.card) = d) :
    ⇑(cellMap hkn lam hd).symm = cellMapInv hkn lam hd := rfl

/-- The inverse of `cellMap hkn lam hd` is continuous on `(cellMap hkn lam hd).target`. -/
theorem continuousOn_cellMap_symm {d : ℕ} (hd : 2 * (k * (n - k) - lam.1.card) = d) :
    ContinuousOn (cellMap hkn lam hd).symm (cellMap hkn lam hd).target := by
  rw [cellMap_target, coe_cellMap_symm]
  let T : Set (finiteGrassmannian ℂ k n) := schubertCell k n lam
  let S : Set (finiteFullRankFrame ℂ k n) := frameSpan ⁻¹' T
  let p : S → T := fun f ↦ ⟨frameSpan f.1, f.2⟩
  have hp_surj : Function.Surjective p := by
    rintro ⟨V, hV⟩; obtain ⟨f, rfl⟩ := frameSpan_surjective V; exact ⟨⟨f, hV⟩, rfl⟩
  have hp_quot : IsQuotientMap p :=
    isQuotientMap_of_isOpenQuotientMap_of_isInducing Subtype.val Subtype.val p frameSpan rfl
      IsInducing.subtypeVal hp_surj isOpenQuotientMap_frameSpan IsEmbedding.subtypeVal
      fun f ⟨_, ⟨s, rfl⟩, hfg⟩ ↦ ⟨⟨f, show frameSpan f ∈ T by rw [← hfg]; exact s.2⟩, rfl⟩
  have hv_li : ∀ f ∈ S, LinearIndependent ℂ (vFrame hkn lam f) := fun f hf ↦ by
    rw [vFrame_eq_of_mem hkn lam hf]; exact linearIndependent_flagEchelon_pivot hkn lam hf
  have hu_cont : ContinuousOn
      (fun f : finiteFullRankFrame ℂ k n ↦ fun r ↦ gramSchmidtNormed ℂ (vFrame hkn lam f) r) S :=
    continuousOn_pi.2 fun r ↦ ContinuousOn.gramSchmidtNormed (v := fun i f ↦ vFrame hkn lam f i) r
      (fun i _ ↦ (continuous_apply i).comp_continuousOn (continuousOn_vFrame hkn lam))
      fun f hf ↦ (hv_li f hf).linearIndepOn _
  have hS_cont : ContinuousOn (cellMapInv hkn lam hd ∘ frameSpan) S :=
    (((continuous_ofW hkn lam hd).comp (continuous_extractedW hkn lam)).comp_continuousOn
      hu_cont).congr fun f hf ↦ congrArg
        (fun v ↦ ofW hkn lam hd (extractedW hkn lam fun r ↦ gramSchmidtNormed ℂ v r))
        (vFrame_eq_of_mem hkn lam hf).symm
  rw [continuousOn_iff_continuous_domRestrict] at hS_cont ⊢
  exact hp_quot.continuous_iff.2 hS_cont

/-- On the boundary sphere `sphere 0 1`, `cellMap hkn lam hd` lands in a Schubert cell of
strictly smaller dimension. -/
theorem exists_lt_cellMap_mem_schubertCell {d : ℕ} (hd : 2 * (k * (n - k) - lam.1.card) = d)
    {x : Fin d → ℝ} (hx : x ∈ sphere (0 : Fin d → ℝ) 1) :
    ∃ lam' : YoungDiagram.BoxDiagram k (n - k),
      2 * (k * (n - k) - lam'.1.card) < d ∧ cellMap hkn lam hd x ∈ schubertCell k n lam' := by
  classical
  have hcl : x ∈ closedBall 0 1 := sphere_subset_closedBall hx
  obtain ⟨-, r₀, hr₀⟩ := (mem_sphere_iff_toW hkn lam hd x).1 hx; let V := cellMap hkn lam hd x
  have hV_univ : V ∈ ⋃ mu : YoungDiagram.BoxDiagram k (n - k), schubertCell k n mu := by
    rw [iUnion_schubertCell]; exact mem_univ V
  obtain ⟨lam', hlam'⟩ := mem_iUnion.1 hV_univ; refine ⟨lam', ?_, hlam'⟩
  let u := unitaryCols hkn lam (toW hkn lam hd x)
  have hV_eq : V = frameSpan (cellFrame hkn lam hd ⟨x, hcl⟩) := dite_eq_left hcl
  have hu_orth : Orthonormal ℂ u :=
    orthonormal_composeRange hkn lam ((mem_closedBall_iff_toW hkn lam hd x).1 hcl)
  have hu_mem_V : ∀ r : Fin k, (u r).ofLp ∈ V.1 := fun r ↦ by
    rw [hV_eq, coe_frameSpan]; exact Submodule.subset_span (Set.mem_range_self r)
  have hu_gt : ∀ r : Fin k, ∀ j : Fin n, pivotEmbN hkn lam r < j → u r j = 0 := fun r j hj ↦
    composeRange_single_pivot_apply_gt hkn lam (toW hkn lam hd x) r hj
  have hu_r₀_piv : u r₀ (pivotEmbN hkn lam r₀) = 0 := by
    change unitaryCols hkn lam (toW hkn lam hd x) r₀ (pivotEmbN hkn lam r₀) = 0
    rw [unitaryCols, composeRange_single_pivot_apply_pivot, hr₀]; simp
  have hdim_le : ∀ (j : Fin (n + 1)) (m : ℕ) (hm : m ≤ k),
      (∀ s : Fin m, ∀ l : Fin n, j ≤ l.castSucc → u ⟨s.1, by omega⟩ l = 0) →
      m ≤ (Finset.univ.filter fun s : Fin k ↦ (pivotEmbN hkn lam' s).castSucc < j).card := by
    intro j m hm hvan
    have hli : LinearIndependent ℂ (fun s : Fin m ↦ (u ⟨s.1, by omega⟩).ofLp) :=
      (hu_orth.linearIndependent.comp (fun s : Fin m ↦ (⟨s.1, by omega⟩ : Fin k))
        fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)).map'
        (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).toLinearMap
        (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).ker
    have hsub : Submodule.span ℂ (Set.range fun s : Fin m ↦ (u ⟨s.1, by omega⟩).ofLp) ≤
        V.1 ⊓ (Pi.basisFun ℂ (Fin n)).flag j := by
      refine Submodule.span_le.2 ?_; rintro _ ⟨s, rfl⟩
      refine ⟨hu_mem_V _, (Module.Basis.mem_flag_iff_repr_eq_zero _).2 fun l hl ↦ ?_⟩
      rw [Pi.basisFun_repr]; exact hvan s l hl
    have hdim := Submodule.finrank_mono hsub
    rw [finrank_span_eq_card hli, Fintype.card_fin,
      Module.Basis.finrank_inf_flag (Pi.basisFun ℂ (Fin n)) V.1 _,
      (mem_schubertCell_iff hkn lam' V).1 hlam', ← image_pivotEmbN hkn lam', Finset.filter_image,
      Finset.card_image_of_injective _ (pivotEmbN hkn lam').injective] at hdim; exact hdim
  have hfin_le : ∀ t : Fin k, t.1 + 1 ≤ (Finset.univ.filter fun s : Fin k ↦
      (pivotEmbN hkn lam' s).castSucc < (pivotEmbN hkn lam t).succ).card := fun t ↦
    hdim_le (pivotEmbN hkn lam t).succ (t.1 + 1) t.is_lt fun s l hl ↦
      hu_gt _ l (lt_of_le_of_lt ((pivotEmbN hkn lam).monotone
        (show (⟨s.1, by omega⟩ : Fin k) ≤ t from Fin.le_def.2 (by dsimp; omega)))
        (Fin.succ_le_castSucc_iff.1 hl))
  have hfin_r₀ : r₀.1 + 1 ≤ (Finset.univ.filter fun s : Fin k ↦
      (pivotEmbN hkn lam' s).castSucc < (pivotEmbN hkn lam r₀).castSucc).card :=
    hdim_le (pivotEmbN hkn lam r₀).castSucc (r₀.1 + 1) r₀.is_lt fun s l hl ↦ by
      rcases lt_or_eq_of_le (Fin.le_def.1 (Fin.castSucc_le_castSucc_iff.1 hl)) with hgt | heq
      · exact hu_gt _ l (lt_of_le_of_lt ((pivotEmbN hkn lam).monotone
          (show (⟨s.1, by omega⟩ : Fin k) ≤ r₀ from Fin.le_def.2 (by dsimp; omega)))
          (Fin.lt_def.2 hgt))
      · have hl' : l = pivotEmbN hkn lam r₀ := Fin.ext heq.symm; subst hl'
        rcases Nat.lt_or_eq_of_le (show s.1 ≤ r₀.1 by omega) with hlt | heq'
        · exact hu_gt _ _ ((pivotEmbN hkn lam).strictMono (Fin.lt_def.2 hlt))
        · rw [show (⟨s.1, by omega⟩ : Fin k) = r₀ from Fin.ext heq']; exact hu_r₀_piv
  have hp_le : ∀ t : Fin k, pivotEmbN hkn lam' t ≤ pivotEmbN hkn lam t := fun t ↦ by
    by_contra hlt
    have hsub : Finset.univ.filter (fun s : Fin k ↦
        (pivotEmbN hkn lam' s).castSucc < (pivotEmbN hkn lam t).succ) ⊆ Finset.Iio t := by
      intro s hs; rw [Finset.mem_filter, Fin.castSucc_lt_succ_iff] at hs; rw [Finset.mem_Iio]
      by_contra hts
      exact ((lt_of_not_ge hlt).trans_le
        ((pivotEmbN hkn lam').monotone (not_lt.1 hts))).not_ge hs.2
    have := (Finset.card_le_card hsub).trans_eq (Fin.card_Iio t); have := hfin_le t; omega
  have hp_lt : pivotEmbN hkn lam' r₀ < pivotEmbN hkn lam r₀ := by
    by_contra hle
    have hsub : Finset.univ.filter (fun s : Fin k ↦
        (pivotEmbN hkn lam' s).castSucc < (pivotEmbN hkn lam r₀).castSucc) ⊆ Finset.Iio r₀ := by
      intro s hs; rw [Finset.mem_filter, Fin.castSucc_lt_castSucc_iff] at hs; rw [Finset.mem_Iio]
      by_contra hts
      exact (hs.2.trans_le (not_lt.1 hle)).not_ge ((pivotEmbN hkn lam').monotone (not_lt.1 hts))
    have := (Finset.card_le_card hsub).trans_eq (Fin.card_Iio r₀); omega
  have hsum_lt :
      ∑ t : Fin k, (freeCols hkn lam' t).card < ∑ t : Fin k, (freeCols hkn lam t).card := by
    refine Finset.sum_lt_sum (fun t _ ↦ by
      rw [card_freeCols, card_freeCols]; have := Fin.le_def.1 (hp_le t); omega)
      ⟨r₀, Finset.mem_univ r₀, ?_⟩
    rw [card_freeCols, card_freeCols]; have _ := Fin.lt_def.1 hp_lt
    have hlb : r₀.1 ≤ (pivotEmbN hkn lam' r₀ : ℕ) := by
      have hsub : (Finset.Iio r₀).image (pivotEmbN hkn lam') ⊆
          Finset.Iio (pivotEmbN hkn lam' r₀) := fun j hj ↦ by
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hj
        exact Finset.mem_Iio.2 ((pivotEmbN hkn lam').strictMono (Finset.mem_Iio.1 hs))
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ (pivotEmbN hkn lam').injective, Fin.card_Iio,
        Fin.card_Iio] at hc; exact hc
    omega
  rw [sum_card_freeCols, sum_card_freeCols] at hsum_lt; omega

end CharacteristicMap

/-! ### 6. CW complex structure and finite CW type -/

section CWComplex

/-- The classical finite CW structure on `TauCeti.finiteGrassmannian ℂ k n` (`Set.univ`),
following Milnor–Stasheff, *Characteristic Classes*, §6. For `n < k`, the space is empty; for
`k ≤ n`, each `lam : YoungDiagram.BoxDiagram k (n - k)` indexes a cell of dimension
`2 * (k * (n - k) - lam.1.card)` with open cell `schubertCell k n lam`. -/
@[instance_reducible]
def cwComplex (k n : ℕ) : CWComplex (univ : Set (finiteGrassmannian ℂ k n)) :=
  CWComplex.mkFinite _
    (fun d ↦ {lam : YoungDiagram.BoxDiagram k (n - k) //
      k ≤ n ∧ 2 * (k * (n - k) - lam.1.card) = d})
    (fun _ c ↦ cellMap c.2.1 c.1 c.2.2)
    (Filter.eventually_atTop.2 ⟨2 * (k * (n - k)) + 1, fun _ hm ↦
      ⟨fun c ↦ absurd c.2.2 (by omega)⟩⟩)
    (fun _ ↦ inferInstance) (fun _ c ↦ cellMap_source c.2.1 c.1 c.2.2)
    (fun _ c ↦ continuousOn_cellMap c.2.1 c.1 c.2.2)
    (fun _ c ↦ continuousOn_cellMap_symm c.2.1 c.1 c.2.2)
    (by
      rintro ⟨d, lam, hkn, hd⟩ - ⟨d', lam', hkn', hd'⟩ - hne
      simp only [Function.onFun, image_cellMap_ball]
      refine disjoint_schubertCell fun h ↦ hne ?_; subst h hd hd'; rfl)
    (fun _ c x hx ↦ by
      obtain ⟨lam', hlt, hx'⟩ := exists_lt_cellMap_mem_schubertCell c.2.1 c.1 c.2.2 hx
      rw [← image_cellMap_ball c.2.1 lam' rfl] at hx'
      exact mem_iUnion₂.2 ⟨_, hlt, mem_iUnion.2
        ⟨⟨lam', c.2.1, rfl⟩, image_mono ball_subset_closedBall hx'⟩⟩) <| by
      refine eq_univ_of_forall fun V ↦ ?_; have hkn : k ≤ n := nonempty_iff_le.1 ⟨V⟩
      have hV_mem : V ∈ ⋃ lam : YoungDiagram.BoxDiagram k (n - k), schubertCell k n lam := by
        rw [iUnion_schubertCell]; exact mem_univ V
      obtain ⟨lam, hlam⟩ := mem_iUnion.1 hV_mem
      rw [← image_cellMap_ball hkn lam rfl] at hlam
      exact mem_iUnion₂.2 ⟨_, ⟨lam, hkn, rfl⟩, image_mono ball_subset_closedBall hlam⟩

/-- Equivalence identifying the `m`-cells of `cwComplex k n` with the Young diagrams
`lam : YoungDiagram.BoxDiagram k (n - k)` with `k ≤ n` and `2 * (k * (n - k) - lam.1.card) = m`. -/
def cellEquiv (k n m : ℕ) :
    (let _ := cwComplex k n; cell (univ : Set (finiteGrassmannian ℂ k n)) m) ≃
      {lam : YoungDiagram.BoxDiagram k (n - k) // k ≤ n ∧ 2 * (k * (n - k) - lam.1.card) = m} :=
  Equiv.refl _

/-- Characteristic map of `c` in `cwComplex k n` via `cellEquiv`. -/
theorem map_cwComplex {k n m : ℕ}
    (c : let _ := cwComplex k n; cell (univ : Set (finiteGrassmannian ℂ k n)) m) :
    let _ := cwComplex k n
    map (C := univ) m c =
      cellMap (cellEquiv k n m c).2.1 (cellEquiv k n m c).1 (cellEquiv k n m c).2.2 := by rfl

/-- Open cell of `cwComplex k n` corresponding to `c`. -/
theorem openCell_cwComplex {k n m : ℕ}
    (c : let _ := cwComplex k n; cell (univ : Set (finiteGrassmannian ℂ k n)) m) :
    let _ := cwComplex k n
    RelCWComplex.openCell m c = schubertCell k n (cellEquiv k n m c).1 := by
  let _ := cwComplex k n; change map (C := univ) m c '' ball 0 1 = _
  rw [map_cwComplex, image_cellMap_ball]

/-- The CW structure `cwComplex k n` on `finiteGrassmannian ℂ k n` is finite. -/
theorem finite_cwComplex (k n : ℕ) :
    let _ := cwComplex k n
    RelCWComplex.Finite (univ : Set (finiteGrassmannian ℂ k n)) :=
  CWComplex.finite_mkFinite _ _ _ _ _ _ _ _ _ _ _

/-- Cell counts of `cwComplex k n`: `PaperLib.YoungDiagram.boxPartitionCount (m / 2) k (n - k)` in
even dimension `m` when `k ≤ n`, and `0` otherwise. -/
theorem nat_card_cell_cwComplex (k n m : ℕ) :
    let _ := cwComplex k n
    Nat.card (cell (univ : Set (finiteGrassmannian ℂ k n)) m) =
      if k ≤ n ∧ Even m then PaperLib.YoungDiagram.boxPartitionCount (m / 2) k (n - k) else 0 := by
  change Nat.card
    {lam : YoungDiagram.BoxDiagram k (n - k) // k ≤ n ∧ 2 * (k * (n - k) - lam.1.card) = m} = _
  split_ifs with h
  · obtain ⟨hkn, d, rfl⟩ := h
    rw [show (d + d) / 2 = d by omega, PaperLib.YoungDiagram.boxPartitionCount_eq_natCard]
    exact Nat.card_congr
      { toFun := fun c ↦ ⟨c.1.dual, by have := c.1.card_add_card_dual; have := c.2.2; omega⟩
        invFun := fun mu ↦
          ⟨mu.1.dual, hkn, by have := mu.1.card_add_card_dual; have := mu.2; omega⟩
        left_inv := fun c ↦ Subtype.ext c.1.dual_dual
        right_inv := fun mu ↦ Subtype.ext mu.1.dual_dual }
  · have : IsEmpty {lam : YoungDiagram.BoxDiagram k (n - k) //
        k ≤ n ∧ 2 * (k * (n - k) - lam.1.card) = m} :=
      ⟨fun c ↦ h ⟨c.2.1, ⟨k * (n - k) - c.1.1.card, by have := c.2.2; omega⟩⟩⟩
    exact Nat.card_of_isEmpty

/-- When `k ≤ n`, `cwComplex k n` has `PaperLib.YoungDiagram.boxPartitionCount (m / 2) k (n - k)`
cells in even dimension `m` and `0` in odd dimensions. -/
theorem nat_card_cell_cwComplex_of_le {k n : ℕ} (hkn : k ≤ n) (m : ℕ) :
    let _ := cwComplex k n
    Nat.card (cell (univ : Set (finiteGrassmannian ℂ k n)) m) =
      if Even m then PaperLib.YoungDiagram.boxPartitionCount (m / 2) k (n - k) else 0 := by
  simpa [hkn] using nat_card_cell_cwComplex k n m

/-- When `n < k`, `finiteGrassmannian ℂ k n` is empty and has `0` cells in every dimension. -/
theorem nat_card_cell_cwComplex_of_lt {k n : ℕ} (hnk : n < k) (m : ℕ) :
    let _ := cwComplex k n
    Nat.card (cell (univ : Set (finiteGrassmannian ℂ k n)) m) = 0 := by
  simpa [hnk.not_ge] using nat_card_cell_cwComplex k n m

/-- The complex Grassmannian `TauCeti.finiteGrassmannian ℂ k n` has finite CW type (registered
as a scoped instance in `TauCeti.finiteGrassmannian`). -/
scoped instance finiteCWType (k n : ℕ) : FiniteCWType (finiteGrassmannian ℂ k n) :=
  let _ := cwComplex k n; have := finite_cwComplex k n; (Homeomorph.Set.univ _).symm.finiteCWType

end CWComplex

end TauCeti.finiteGrassmannian
