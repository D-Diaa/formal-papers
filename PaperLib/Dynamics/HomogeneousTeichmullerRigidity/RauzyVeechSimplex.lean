module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.IntervalExchangeBase
public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.RauzyVeechOrbits

import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Rauzy–Veech Simplicial Volume Formula and Kerckhoff Balanced-Return Induction

Establishes the exact Lebesgue volume formula for truncated Rauzy–Veech cylinder simplices and
Kerckhoff's balanced-return induction (Kerckhoff 1985, *Simplicial systems for interval exchange
maps and measured foliations*, Ergodic Theory Dynam. Systems 5, 257–271):

1. **Rauzy–Veech cones, truncated simplices, and exact Lebesgue volume**: for every finite
   combinatorial path `p : List Bool`, `Dynamics.rvTruncCone π p` is the image of the unit simplex
   `Dynamics.rvUnitSimplex n` under a linear map of determinant
   `∏ j, (rvColSum (rvPathMat π p) j)⁻¹`, giving `Dynamics.volume_rvTruncCone`.
2. **Kerckhoff balanced-return induction**: by inducting on the number of columns within a constant
   factor `C` of `Dynamics.rvMaxColSum B`, every cylinder `rvTruncCone π₀ p` admits a prefix-free
   family of uniformly `C_*`-balanced subcylinders covering a uniform positive proportion `δ_* > 0`
   of its Lebesgue measure (`Dynamics.exists_prefixFree_balanced`).

## Main declarations

- `Dynamics.rvUnitSimplex`, `Dynamics.rvCone`, `Dynamics.rvTruncCone`, `Dynamics.IsPrefixFree`,
  `Dynamics.rvMaxColSum`: unit simplex, Rauzy–Veech cylinder cones, prefix-free path sets, and
  maximum column sums.
- `Dynamics.volume_rvTruncCone`, `Dynamics.volume_rvTruncCone_ge_of_colSum_le`: exact Lebesgue
  volume formula and column-sum distortion comparison for cylinder simplices.
- `Dynamics.exists_prefixFree_balanced`: Kerckhoff balanced-return theorem providing uniformly
  balanced subcylinders with uniform positive Lebesgue density in every cylinder.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal Matrix Pointwise Topology

namespace Dynamics

/-! ### 1. Rauzy–Veech Cones, Truncated Simplices, and Exact Lebesgue Volume -/

section SimplicesAndVolume

private lemma map_intCast_one {n : ℕ} :
    (1 : Matrix (Fin n) (Fin n) ℤ).map (Int.cast : ℤ → ℝ) = 1 := by
  ext i j; simp [Matrix.one_apply]

private lemma map_intCast_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ) :
    (A * B).map (Int.cast : ℤ → ℝ) = A.map (Int.cast : ℤ → ℝ) * B.map (Int.cast : ℤ → ℝ) := by
  ext i j; simp [Matrix.mul_apply]

private lemma int_matrix_inv_mulVec {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ} (hdet : B.det = 1)
    (v : Fin n → ℝ) :
    (B⁻¹).map (Int.cast : ℤ → ℝ) *ᵥ (B.map (Int.cast : ℤ → ℝ) *ᵥ v) = v := by
  have h1 : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B (by rw [hdet]; exact isUnit_one)
  have hmap : (B⁻¹).map (Int.cast : ℤ → ℝ) * B.map (Int.cast : ℤ → ℝ) = 1 := by
    rw [← map_intCast_mul, h1, map_intCast_one]
  rw [Matrix.mulVec_mulVec, hmap, Matrix.one_mulVec]

private lemma int_matrix_mulVec_inv {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ} (hdet : B.det = 1)
    (x : Fin n → ℝ) :
    B.map (Int.cast : ℤ → ℝ) *ᵥ ((B⁻¹).map (Int.cast : ℤ → ℝ) *ᵥ x) = x := by
  have h1 : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B (by rw [hdet]; exact isUnit_one)
  have hmap : B.map (Int.cast : ℤ → ℝ) * (B⁻¹).map (Int.cast : ℤ → ℝ) = 1 := by
    rw [← map_intCast_mul, h1, map_intCast_one]
  rw [Matrix.mulVec_mulVec, hmap, Matrix.one_mulVec]

private lemma continuous_sum_fin (n : ℕ) :
    Continuous (fun u : Fin n → ℝ ↦ ∑ j : Fin n, u j) := by
  let φ : (Fin n → ℝ) →ₗ[ℝ] ℝ := ∑ j : Fin n, LinearMap.proj (R := ℝ) j
  have hφ : (fun u : Fin n → ℝ ↦ ∑ j : Fin n, u j) = fun u ↦ φ u := by
    ext u; simp [φ]
  rw [hφ]
  exact φ.continuous_of_finiteDimensional

private lemma rvColSum_rvPathMat_pos {n : ℕ} [Nonempty (Fin n)] {π : PermPair (Fin n)}
    (hπ : IsIrreduciblePermPair π) (hn : 2 ≤ n) (p : List Bool) (j : Fin n) :
    (0 : ℝ) < (rvColSum (rvPathMat π p) j : ℝ) := by
  have h1 : (1 : ℤ) ≤ rvColSum (rvPathMat π p) j :=
    one_le_rvColSum_rvPathMat hπ (by simpa using hn) p j
  exact_mod_cast (show (0 : ℤ) < rvColSum (rvPathMat π p) j by omega)

private lemma rvColSum_rvPathMat_nonneg {n : ℕ} [Nonempty (Fin n)] {π : PermPair (Fin n)}
    (hπ : IsIrreduciblePermPair π) (hn : 2 ≤ n) (p : List Bool) (j : Fin n) :
    (0 : ℝ) ≤ (rvColSum (rvPathMat π p) j : ℝ) :=
  (rvColSum_rvPathMat_pos hπ hn p j).le

/-- The open positive unit simplex `{u : Fin n → ℝ | (∀ j, 0 < u j) ∧ ∑ j, u j < 1}`. -/
def rvUnitSimplex (n : ℕ) : Set (Fin n → ℝ) :=
  {u | IsPosLengthVec u ∧ ∑ j : Fin n, u j < 1}

@[simp] lemma mem_rvUnitSimplex_iff {n : ℕ} {u : Fin n → ℝ} :
    u ∈ rvUnitSimplex n ↔ IsPosLengthVec u ∧ ∑ j : Fin n, u j < 1 := Iff.rfl

/-- Open Rauzy–Veech cone `B(π, p) · ℝ_{>0}^n` associated to a finite combinatorial path `p`. -/
def rvCone {n : ℕ} [Nonempty (Fin n)] (π : PermPair (Fin n)) (p : List Bool) : Set (Fin n → ℝ) :=
  {x | ∃ v : Fin n → ℝ, IsPosLengthVec v ∧
    (rvPathMat π p).map (Int.cast : ℤ → ℝ) *ᵥ v = x}

@[simp] lemma mem_rvCone_iff {n : ℕ} [Nonempty (Fin n)] {π : PermPair (Fin n)} {p : List Bool}
    {x : Fin n → ℝ} :
    x ∈ rvCone π p ↔
      ∃ v : Fin n → ℝ, IsPosLengthVec v ∧
        (rvPathMat π p).map (Int.cast : ℤ → ℝ) *ᵥ v = x := Iff.rfl

/-- Truncated Rauzy–Veech simplex `rvCone π p ∩ {x | ∑ i, x i < 1}`. -/
def rvTruncCone {n : ℕ} [Nonempty (Fin n)] (π : PermPair (Fin n)) (p : List Bool) :
    Set (Fin n → ℝ) :=
  rvCone π p ∩ {x | ∑ i : Fin n, x i < 1}

@[simp] lemma mem_rvTruncCone_iff {n : ℕ} [Nonempty (Fin n)] {π : PermPair (Fin n)} {p : List Bool}
    {x : Fin n → ℝ} :
    x ∈ rvTruncCone π p ↔ x ∈ rvCone π p ∧ ∑ i : Fin n, x i < 1 := Iff.rfl

private lemma isOpen_rvUnitSimplex (n : ℕ) : IsOpen (rvUnitSimplex n) := by
  have heq : rvUnitSimplex n = ietPositiveCone n ∩ {u : Fin n → ℝ | ∑ j : Fin n, u j < 1} := rfl
  rw [heq]
  exact (isOpen_ietPositiveCone n).inter (isOpen_lt (continuous_sum_fin n) continuous_const)

private lemma volume_rvUnitSimplex_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < volume (rvUnitSimplex n) := by
  have hne : (rvUnitSimplex n).Nonempty := by
    refine ⟨fun _ ↦ ((2 * n : ℕ) : ℝ)⁻¹, ?_, ?_⟩
    · intro j
      have hpos : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * n)
      exact inv_pos.mpr hpos
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul,
        Nat.cast_ofNat]
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      field_simp [hn0]
      norm_num
  exact (isOpen_rvUnitSimplex n).measure_pos volume hne

private lemma volume_rvUnitSimplex_ne_top (n : ℕ) :
    volume (rvUnitSimplex n) ≠ ⊤ := by
  have hsub : rvUnitSimplex n ⊆ Set.univ.pi fun _ : Fin n ↦ Set.Ioo (0 : ℝ) 1 := by
    intro u ⟨hu_pos, hu_sum⟩ j _
    refine ⟨hu_pos j, ?_⟩
    have hle : u j ≤ ∑ i : Fin n, u i :=
      Finset.single_le_sum (fun i _ ↦ (hu_pos i).le) (Finset.mem_univ j)
    linarith
  have hvol_box : volume (Set.univ.pi fun _ : Fin n ↦ Set.Ioo (0 : ℝ) 1) = 1 := by
    rw [volume_pi_pi]
    simp [Real.volume_Ioo]
  exact ((measure_mono hsub).trans_lt (by rw [hvol_box]; exact ENNReal.one_lt_top)).ne

private lemma mem_rvCone_iff_inv {n : ℕ} [Nonempty (Fin n)] {π : PermPair (Fin n)}
    (hπ : IsIrreduciblePermPair π) (hn : 2 ≤ n) (p : List Bool) {x : Fin n → ℝ} :
    x ∈ rvCone π p ↔
      IsPosLengthVec (((rvPathMat π p)⁻¹).map (Int.cast : ℤ → ℝ) *ᵥ x) := by
  have hdet : (rvPathMat π p).det = 1 := det_rvPathMat hπ (by simpa using hn) p
  refine ⟨fun ⟨v, hv, hxv⟩ ↦ ?_, fun hinv ↦ ⟨_, hinv, int_matrix_mulVec_inv hdet x⟩⟩
  rw [← hxv, int_matrix_inv_mulVec hdet v]
  exact hv

/-- Every Rauzy–Veech cone `rvCone π p` is open in `Fin n → ℝ`. -/
theorem isOpen_rvCone {n : ℕ} [Nonempty (Fin n)] {π : PermPair (Fin n)}
    (hπ : IsIrreduciblePermPair π) (hn : 2 ≤ n) (p : List Bool) :
    IsOpen (rvCone π p) := by
  let L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    Matrix.toLin' (((rvPathMat π p)⁻¹).map (Int.cast : ℤ → ℝ))
  have heq : rvCone π p = L ⁻¹' ietPositiveCone n := by
    ext x
    rw [mem_rvCone_iff_inv hπ hn p, mem_preimage, mem_ietPositiveCone_iff]
    rfl
  rw [heq]
  exact (isOpen_ietPositiveCone n).preimage L.continuous_of_finiteDimensional

/-- Every truncated Rauzy–Veech simplex `rvTruncCone π p` is open in `Fin n → ℝ`. -/
theorem isOpen_rvTruncCone {n : ℕ} [Nonempty (Fin n)] {π : PermPair (Fin n)}
    (hπ : IsIrreduciblePermPair π) (hn : 2 ≤ n) (p : List Bool) :
    IsOpen (rvTruncCone π p) :=
  (isOpen_rvCone hπ hn p).inter (isOpen_lt (continuous_sum_fin n) continuous_const)

/-- Every Rauzy–Veech cone lies inside `ietPositiveCone n`. -/
theorem rvCone_subset_ietPositiveCone {n : ℕ} [Nonempty (Fin n)] {π : PermPair (Fin n)}
    (hπ : IsIrreduciblePermPair π) (hn : 2 ≤ n) (p : List Bool) :
    rvCone π p ⊆ ietPositiveCone n := by
  intro x ⟨v, hv, hxv⟩
  rw [mem_ietPositiveCone_iff, ← hxv]
  exact isPosLengthVec_mulVec_of_nonneg_diag (rvPathMat_nonneg π p)
    (one_le_rvPathMat_diag hπ (by simpa using hn) p) hv

private lemma rvCone_nil {n : ℕ} [Nonempty (Fin n)] (π : PermPair (Fin n)) :
    rvCone π [] = ietPositiveCone n := by
  ext x
  simp only [mem_rvCone_iff, mem_ietPositiveCone_iff, rvPathMat_nil_of_decidableEq,
    map_intCast_one, Matrix.one_mulVec, exists_eq_right]

/-- The empty-path truncated cylinder equals `rvUnitSimplex n`. -/
theorem rvTruncCone_nil {n : ℕ} [Nonempty (Fin n)] (π : PermPair (Fin n)) :
    rvTruncCone π [] = rvUnitSimplex n := by
  ext x
  simp [rvTruncCone, rvCone_nil, rvUnitSimplex]

/-- Extending a combinatorial path shrinks the corresponding Rauzy–Veech cone. -/
theorem rvCone_append_subset {n : ℕ} [Nonempty (Fin n)] {π : PermPair (Fin n)}
    (hπ : IsIrreduciblePermPair π) (hn : 2 ≤ n) (p q : List Bool) :
    rvCone π (p ++ q) ⊆ rvCone π p := by
  intro x ⟨v, hv, hxv⟩
  have hπp : IsIrreduciblePermPair (rvPathPerm π p) :=
    isIrreduciblePermPair_rvPathPerm hπ (by simpa using hn) p
  refine ⟨(rvPathMat (rvPathPerm π p) q).map (Int.cast : ℤ → ℝ) *ᵥ v,
    isPosLengthVec_mulVec_of_nonneg_diag (rvPathMat_nonneg _ q)
      (one_le_rvPathMat_diag hπp (by simpa using hn) q) hv, ?_⟩
  rw [Matrix.mulVec_mulVec, ← map_intCast_mul, ← rvPathMat_append, hxv]

/-- Extending a combinatorial path shrinks the corresponding truncated cylinder simplex. -/
theorem rvTruncCone_append_subset {n : ℕ} [Nonempty (Fin n)] {π : PermPair (Fin n)}
    (hπ : IsIrreduciblePermPair π) (hn : 2 ≤ n) (p q : List Bool) :
    rvTruncCone π (p ++ q) ⊆ rvTruncCone π p :=
  Set.inter_subset_inter_left _ (rvCone_append_subset hπ hn p q)

/-- Every Rauzy–Veech cone is invariant under positive scalar multiplication. -/
theorem rvCone_smul_mem {n : ℕ} [Nonempty (Fin n)] {π : PermPair (Fin n)} {p : List Bool}
    {x : Fin n → ℝ} {c : ℝ} (hc : 0 < c) :
    c • x ∈ rvCone π p ↔ x ∈ rvCone π p := by
  refine ⟨fun ⟨v, hv, hxv⟩ ↦ ?_, fun ⟨v, hv, hxv⟩ ↦ ?_⟩
  · refine ⟨c⁻¹ • v, fun j ↦ mul_pos (inv_pos.mpr hc) (hv j), ?_⟩
    rw [Matrix.mulVec_smul, hxv, inv_smul_smul₀ hc.ne']
  · refine ⟨c • v, fun j ↦ mul_pos hc (hv j), ?_⟩
    rw [Matrix.mulVec_smul, hxv]

private lemma disjoint_rvCone_of_incomparable {n : ℕ} [Nonempty (Fin n)] {π : PermPair (Fin n)}
    (hπ : IsIrreduciblePermPair π) (hn : 2 ≤ n) {p q : List Bool}
    (hpq : ¬ p <+: q) (hqp : ¬ q <+: p) :
    Disjoint (rvCone π p) (rvCone π q) := by
  rw [Set.disjoint_left]
  rintro x ⟨vp, hvp, hxvp⟩ ⟨vq, hvq, hxvq⟩
  have hp_orb : rvOrbitPath p.length π x = p := by
    rw [← hxvp]
    exact (rauzyVeechIter_of_rvPathMat_mulVec hπ (by simpa using hn) p hvp).2.2.1
  have hq_orb : rvOrbitPath q.length π x = q := by
    rw [← hxvq]
    exact (rauzyVeechIter_of_rvPathMat_mulVec hπ (by simpa using hn) q hvq).2.2.1
  rcases le_total p.length q.length with hle | hle
  · apply hpq
    have htake : q.take p.length = p := by
      rw [← hq_orb, rvOrbitPath_take_of_le hle, hp_orb]
    rw [← htake]
    exact List.take_prefix p.length q
  · apply hqp
    have htake : p.take q.length = q := by
      rw [← hp_orb, rvOrbitPath_take_of_le hle, hq_orb]
    rw [← htake]
    exact List.take_prefix q.length p

private noncomputable def rvSimplexMap {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) :
    (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
  Matrix.toLin' (B.map (Int.cast : ℤ → ℝ) * Matrix.diagonal fun j ↦ (rvColSum B j : ℝ)⁻¹)

private lemma rvSimplexMap_apply {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (u : Fin n → ℝ) :
    rvSimplexMap B u = B.map (Int.cast : ℤ → ℝ) *ᵥ fun j ↦ (rvColSum B j : ℝ)⁻¹ * u j := by
  rw [rvSimplexMap, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec]
  congr 1
  ext j
  simp [Matrix.mulVec_diagonal]

private lemma det_rvSimplexMap {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ} (hdet : B.det = 1) :
    LinearMap.det (rvSimplexMap B) = ∏ j : Fin n, (rvColSum B j : ℝ)⁻¹ := by
  rw [rvSimplexMap, LinearMap.det_toLin', Matrix.det_mul, Matrix.det_diagonal]
  have hB : (B.map (Int.cast : ℤ → ℝ)).det = 1 := by
    have hring : B.map (Int.cast : ℤ → ℝ) = (Int.castRingHom ℝ).mapMatrix B := rfl
    rw [hring, ← RingHom.map_det, hdet, map_one]
  rw [hB, one_mul]

private lemma image_rvSimplexMap_rvUnitSimplex {n : ℕ} [Nonempty (Fin n)] {π : PermPair (Fin n)}
    (hπ : IsIrreduciblePermPair π) (hn : 2 ≤ n) (p : List Bool) :
    rvSimplexMap (rvPathMat π p) '' rvUnitSimplex n = rvTruncCone π p := by
  have hq_pos : ∀ j : Fin n, (0 : ℝ) < (rvColSum (rvPathMat π p) j : ℝ) :=
    rvColSum_rvPathMat_pos hπ hn p
  ext x
  refine ⟨?_, ?_⟩
  · rintro ⟨u, ⟨hu_pos, hu_sum⟩, rfl⟩
    rw [rvSimplexMap_apply, mem_rvTruncCone_iff]
    let v : Fin n → ℝ := fun j ↦ (rvColSum (rvPathMat π p) j : ℝ)⁻¹ * u j
    have hv_pos : IsPosLengthVec v := fun j ↦ mul_pos (inv_pos.mpr (hq_pos j)) (hu_pos j)
    refine ⟨⟨v, hv_pos, rfl⟩, ?_⟩
    have hsum : ∑ i : Fin n, ((rvPathMat π p).map (Int.cast : ℤ → ℝ) *ᵥ v) i =
        ∑ j : Fin n, u j := by
      rw [← ietTotalLength_apply, ietTotalLength_mulVec_eq_sum_rvColSum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [v]
      field_simp [(hq_pos j).ne']
    change ∑ i : Fin n, ((rvPathMat π p).map (Int.cast : ℤ → ℝ) *ᵥ v) i < 1
    rw [hsum]
    exact hu_sum
  · rintro ⟨⟨v, hv_pos, hxv⟩, hx_sum⟩
    let u : Fin n → ℝ := fun j ↦ (rvColSum (rvPathMat π p) j : ℝ) * v j
    refine ⟨u, ⟨fun j ↦ mul_pos (hq_pos j) (hv_pos j), ?_⟩, ?_⟩
    · have hsum : ∑ i : Fin n, x i = ∑ j : Fin n, u j := by
        rw [← hxv, ← ietTotalLength_apply, ietTotalLength_mulVec_eq_sum_rvColSum]
      rw [← hsum]
      exact hx_sum
    · rw [rvSimplexMap_apply, ← hxv]
      congr 1
      ext j
      simp only [u]
      field_simp [(hq_pos j).ne']

/-- Exact Lebesgue volume formula for every truncated Rauzy–Veech cylinder simplex:
`volume (rvTruncCone π p) = (∏ j, (rvColSum (rvPathMat π p) j)⁻¹) * volume (rvUnitSimplex n)`. -/
theorem volume_rvTruncCone {n : ℕ} [Nonempty (Fin n)] {π : PermPair (Fin n)}
    (hπ : IsIrreduciblePermPair π) (hn : 2 ≤ n) (p : List Bool) :
    volume (rvTruncCone π p) =
      ENNReal.ofReal (∏ j : Fin n, (rvColSum (rvPathMat π p) j : ℝ)⁻¹) *
        volume (rvUnitSimplex n) := by
  have hdet : (rvPathMat π p).det = 1 := det_rvPathMat hπ (by simpa using hn) p
  have hprod_nn : 0 ≤ ∏ j : Fin n, (rvColSum (rvPathMat π p) j : ℝ)⁻¹ :=
    Finset.prod_nonneg fun j _ ↦ inv_nonneg.mpr (rvColSum_rvPathMat_nonneg hπ hn p j)
  rw [← image_rvSimplexMap_rvUnitSimplex hπ hn p,
    Measure.addHaar_image_linearMap volume (rvSimplexMap (rvPathMat π p)) (rvUnitSimplex n),
    det_rvSimplexMap hdet, abs_of_nonneg hprod_nn]

/-- Every truncated Rauzy–Veech cylinder simplex has strictly positive Lebesgue measure. -/
theorem volume_rvTruncCone_pos {n : ℕ} [Nonempty (Fin n)] {π : PermPair (Fin n)}
    (hπ : IsIrreduciblePermPair π) (hn : 2 ≤ n) (p : List Bool) :
    0 < volume (rvTruncCone π p) := by
  rw [volume_rvTruncCone hπ hn p]
  have hprod_pos : 0 < ∏ j : Fin n, (rvColSum (rvPathMat π p) j : ℝ)⁻¹ :=
    Finset.prod_pos fun j _ ↦ inv_pos.mpr (rvColSum_rvPathMat_pos hπ hn p j)
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hprod_pos).ne' (volume_rvUnitSimplex_pos hn).ne'

/-- Every truncated Rauzy–Veech cylinder simplex has finite Lebesgue measure. -/
theorem volume_rvTruncCone_ne_top {n : ℕ} [Nonempty (Fin n)] {π : PermPair (Fin n)}
    (hπ : IsIrreduciblePermPair π) (hn : 2 ≤ n) (p : List Bool) :
    volume (rvTruncCone π p) ≠ ⊤ := by
  rw [volume_rvTruncCone hπ hn p]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (volume_rvUnitSimplex_ne_top n)

private def rvSubSimplex (n : ℕ) : Set (Fin n → ℝ) :=
  {u | (∀ j : Fin n, (1 : ℝ) / (2 * n : ℝ) < u j) ∧ ∑ j : Fin n, u j < 1}

private lemma rvSubSimplex_eq_image {n : ℕ} (hn : 2 ≤ n) :
    rvSubSimplex n =
      (· + fun _ : Fin n ↦ (1 : ℝ) / (2 * n : ℝ)) '' ((1 / 2 : ℝ) • rvUnitSimplex n) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsum_c : (∑ _ : Fin n, (1 : ℝ) / (2 * n : ℝ)) = 1 / 2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_pos.ne']
  ext u
  refine ⟨?_, ?_⟩
  · rintro ⟨hu_lb, hu_sum⟩
    let w : Fin n → ℝ := fun j ↦ 2 * (u j - (1 : ℝ) / (2 * n : ℝ))
    refine ⟨(1 / 2 : ℝ) • w, ⟨w, ⟨fun j ↦ ?_, ?_⟩, rfl⟩, ?_⟩
    · simp only [w]; linarith [hu_lb j]
    · simp only [w, ← Finset.mul_sum, Finset.sum_sub_distrib, hsum_c]
      linarith
    · ext j; simp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  · rintro ⟨_, ⟨w, ⟨hw_pos, hw_sum⟩, rfl⟩, rfl⟩
    refine ⟨fun j ↦ ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith [hw_pos j]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hsum_c]
      linarith

private lemma volume_rvSimplexMap_rvSubSimplex {n : ℕ} [Nonempty (Fin n)] {π : PermPair (Fin n)}
    (hπ : IsIrreduciblePermPair π) (hn : 2 ≤ n) (p : List Bool) :
    volume (rvSimplexMap (rvPathMat π p) '' rvSubSimplex n) =
      ENNReal.ofReal ((1 / 2 : ℝ) ^ n) * volume (rvTruncCone π p) := by
  have hdet : (rvPathMat π p).det = 1 := det_rvPathMat hπ (by simpa using hn) p
  have hprod_nn : 0 ≤ ∏ j : Fin n, (rvColSum (rvPathMat π p) j : ℝ)⁻¹ :=
    Finset.prod_nonneg fun j _ ↦ inv_nonneg.mpr (rvColSum_rvPathMat_nonneg hπ hn p j)
  have hvol_sub : volume (rvSubSimplex n) =
      ENNReal.ofReal ((1 / 2 : ℝ) ^ n) * volume (rvUnitSimplex n) := by
    rw [rvSubSimplex_eq_image hn, image_add_right, measure_preimage_add_right,
      Measure.addHaar_smul_of_nonneg (volume : Measure (Fin n → ℝ))
        (by norm_num : (0 : ℝ) ≤ 1 / 2),
      Module.finrank_fin_fun]
  rw [Measure.addHaar_image_linearMap volume (rvSimplexMap (rvPathMat π p)) (rvSubSimplex n),
    det_rvSimplexMap hdet, abs_of_nonneg hprod_nn, hvol_sub, volume_rvTruncCone hπ hn p,
    ← mul_assoc, mul_comm (ENNReal.ofReal (∏ j : Fin n, _)), mul_assoc]

/-- Volume comparison for cylinder simplices under column-sum distortion bounds. -/
theorem volume_rvTruncCone_ge_of_colSum_le {n : ℕ} [Nonempty (Fin n)] {π : PermPair (Fin n)}
    (hπ : IsIrreduciblePermPair π) (hn : 2 ≤ n) (p q : List Bool) {K : ℝ} (hK : 0 < K)
    (hcol : ∀ j : Fin n, (rvColSum (rvPathMat π q) j : ℝ) ≤ K * (rvColSum (rvPathMat π p) j : ℝ)) :
    ENNReal.ofReal (K⁻¹ ^ n) * volume (rvTruncCone π p) ≤ volume (rvTruncCone π q) := by
  rw [volume_rvTruncCone hπ hn p, volume_rvTruncCone hπ hn q, ← mul_assoc,
    ← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr hK.le) n)]
  gcongr
  have hpow : K⁻¹ ^ n = ∏ _ : Fin n, K⁻¹ := by simp
  rw [hpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ ?_ ?_
  · intro j _
    exact mul_nonneg (inv_nonneg.mpr hK.le) (inv_nonneg.mpr (rvColSum_rvPathMat_nonneg hπ hn p j))
  · intro j _
    rw [← mul_inv]
    exact inv_anti₀ (rvColSum_rvPathMat_pos hπ hn q j) (hcol j)

end SimplicesAndVolume

/-! ### 2. Kerckhoff Balanced-Return Induction -/

section BalancedReturns

/-- A set of combinatorial paths is prefix-free if no path is a strict prefix of another. -/
def IsPrefixFree (Γ : Set (List Bool)) : Prop :=
  ∀ p ∈ Γ, ∀ q ∈ Γ, p <+: q → p = q

@[simp] lemma isPrefixFree_singleton (p : List Bool) : IsPrefixFree ({p} : Set (List Bool)) := by
  intro a ha b hb _
  rw [Set.mem_singleton_iff.mp ha, Set.mem_singleton_iff.mp hb]

/-- Truncated cylinders indexed by a prefix-free set of extensions are pairwise disjoint. -/
theorem isPrefixFree_pairwiseDisjoint {n : ℕ} [Nonempty (Fin n)] {π₀ : PermPair (Fin n)}
    (hπ₀ : IsIrreduciblePermPair π₀) (hn : 2 ≤ n) (p : List Bool) {Γ : Set (List Bool)}
    (hΓ : IsPrefixFree Γ) :
    Γ.PairwiseDisjoint fun r ↦ rvTruncCone π₀ (p ++ r) := by
  intro r₁ hr₁ r₂ hr₂ hne
  have h12 : ¬ p ++ r₁ <+: p ++ r₂ := fun h ↦
    hne (hΓ r₁ hr₁ r₂ hr₂ ((List.prefix_append_right_inj p).mp h))
  have h21 : ¬ p ++ r₂ <+: p ++ r₁ := fun h ↦
    hne.symm (hΓ r₂ hr₂ r₁ hr₁ ((List.prefix_append_right_inj p).mp h))
  exact (disjoint_rvCone_of_incomparable hπ₀ hn h12 h21).mono Set.inter_subset_left
    Set.inter_subset_left

/-- Maximum column sum `max_j rvColSum B j` of an integer matrix on nonempty `Fin n`. -/
def rvMaxColSum {n : ℕ} [Nonempty (Fin n)] (B : Matrix (Fin n) (Fin n) ℤ) : ℤ :=
  Finset.univ.sup' Finset.univ_nonempty (rvColSum B)

lemma rvMaxColSum_def {n : ℕ} [Nonempty (Fin n)] (B : Matrix (Fin n) (Fin n) ℤ) :
    rvMaxColSum B = Finset.univ.sup' Finset.univ_nonempty (rvColSum B) := rfl

/-- Every column sum is bounded above by `rvMaxColSum B`. -/
theorem rvColSum_le_rvMaxColSum {n : ℕ} [Nonempty (Fin n)] (B : Matrix (Fin n) (Fin n) ℤ)
    (j : Fin n) : rvColSum B j ≤ rvMaxColSum B :=
  Finset.le_sup' (rvColSum B) (Finset.mem_univ j)

private lemma rvMaxColSum_le_of_forall {n : ℕ} [Nonempty (Fin n)] {B : Matrix (Fin n) (Fin n) ℤ}
    {M : ℝ} (h : ∀ j : Fin n, (rvColSum B j : ℝ) ≤ M) :
    (rvMaxColSum B : ℝ) ≤ M := by
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (rvColSum B)
  rw [rvMaxColSum, hj₀]
  exact h j₀

private noncomputable def rvBalCount {n : ℕ} [Nonempty (Fin n)] (B : Matrix (Fin n) (Fin n) ℤ)
    (C : ℝ) : ℕ :=
  let := Classical.propDecidable
  (Finset.univ.filter fun j : Fin n ↦ (rvMaxColSum B : ℝ) ≤ C * (rvColSum B j : ℝ)).card

private lemma one_le_rvBalCount {n : ℕ} [Nonempty (Fin n)] (B : Matrix (Fin n) (Fin n) ℤ) :
    1 ≤ rvBalCount B 1 := by
  classical
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (rvColSum B)
  refine Finset.one_le_card.mpr ⟨j₀, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, one_mul, rvMaxColSum, hj₀, le_rfl]

private lemma rvBalCount_mono_const {n : ℕ} [Nonempty (Fin n)] {B : Matrix (Fin n) (Fin n) ℤ}
    (hnn : ∀ j : Fin n, (0 : ℝ) ≤ (rvColSum B j : ℝ)) {C₁ C₂ : ℝ} (hC : C₁ ≤ C₂) :
    rvBalCount B C₁ ≤ rvBalCount B C₂ := by
  classical
  refine Finset.card_le_card fun j hj ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact hj.trans (mul_le_mul_of_nonneg_right hC (hnn j))

private lemma exists_prefixFree_balCount_succ {n : ℕ} [Nonempty (Fin n)] (hn : 2 ≤ n)
    {π₀ : PermPair (Fin n)} (hπ₀ : IsIrreduciblePermPair π₀) {k : ℕ} (hkn : k < n)
    {C : ℝ} (hC1 : 1 ≤ C) :
    ∃ C_next : ℝ, ∃ δ : ℝ, 1 ≤ C_next ∧ 0 < δ ∧ δ ≤ 1 ∧
      ∀ p : List Bool, k ≤ rvBalCount (rvPathMat π₀ p) C →
        ∃ Γ : Set (List Bool),
          IsPrefixFree Γ ∧
          (∀ r ∈ Γ, k + 1 ≤ rvBalCount (rvPathMat π₀ (p ++ r)) C_next) ∧
          ENNReal.ofReal δ * volume (rvTruncCone π₀ p) ≤
            volume (⋃ r ∈ Γ, rvTruncCone π₀ (p ++ r)) := by
  classical
  have hm : 2 ≤ Fintype.card (Fin n) := by simpa using hn
  let N₀ : ℕ := rvMaxPermCount (Fin n)
  let C₁ : ℝ := (2 : ℝ) ^ N₀ * C
  let C_next : ℝ := 2 * (n : ℝ) * C₁ + 1
  let δ : ℝ := ((2 : ℝ) ^ (N₀ + 1) * C)⁻¹ ^ n
  have h2pow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ N₀ := one_le_pow₀ (by norm_num)
  have hC₁_ge : 1 ≤ C₁ := by dsimp only [C₁]; nlinarith
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hC_next_ge : 1 ≤ C_next := by dsimp only [C_next]; nlinarith
  have hC_le_Cnext : C ≤ C_next := by dsimp only [C_next, C₁]; nlinarith
  have hden_gt : (1 : ℝ) < (2 : ℝ) ^ (N₀ + 1) * C := by
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (N₀ + 1) := by rw [pow_succ]; nlinarith
    nlinarith
  have hδ_pos : 0 < δ := pow_pos (inv_pos.mpr (by linarith)) n
  have hδ_le : δ ≤ 1 :=
    pow_le_one₀ (inv_nonneg.mpr (by linarith)) (inv_le_one_of_one_le₀ hden_gt.le)
  refine ⟨C_next, δ, hC_next_ge, hδ_pos, hδ_le, fun p hbal_k ↦ ?_⟩
  let B := rvPathMat π₀ p
  let π := rvPathPerm π₀ p
  have hπ : IsIrreduciblePermPair π := isIrreduciblePermPair_rvPathPerm hπ₀ hm p
  by_cases halready : k + 1 ≤ rvBalCount (rvPathMat π₀ p) C
  · refine ⟨{[]}, isPrefixFree_singleton [], ?_, ?_⟩
    · intro r hr
      rw [Set.mem_singleton_iff.mp hr, List.append_nil]
      exact halready.trans (rvBalCount_mono_const (rvColSum_rvPathMat_nonneg hπ₀ hn p) hC_le_Cnext)
    · simp only [Set.mem_singleton_iff, Set.iUnion_iUnion_eq_left, List.append_nil]
      calc ENNReal.ofReal δ * volume (rvTruncCone π₀ p)
          ≤ 1 * volume (rvTruncCone π₀ p) := by
            gcongr; exact ENNReal.ofReal_le_one.mpr hδ_le
        _ = volume (rvTruncCone π₀ p) := one_mul _
  · let M : ℤ := rvMaxColSum B
    have hM_pos : (0 : ℝ) < (M : ℝ) := by
      have h1 : (1 : ℤ) ≤ M :=
        (one_le_rvColSum_rvPathMat hπ₀ hm p ⟨0, by omega⟩).trans (rvColSum_le_rvMaxColSum B _)
      exact_mod_cast (show (0 : ℤ) < M by omega)
    let θ : ℝ := (M : ℝ) / C
    have hθ_pos : 0 < θ := div_pos hM_pos (by linarith)
    let L : Finset (Fin n) :=
      Finset.univ.filter fun j : Fin n ↦ (M : ℝ) ≤ C * (rvColSum B j : ℝ)
    have hL_card : L.card = k := by
      have hcard_eq : L.card = rvBalCount (rvPathMat π₀ p) C := rfl
      omega
    have hL_ne_univ : L ≠ Finset.univ := fun h ↦ by
      have hc : L.card = n := by rw [h, Finset.card_univ, Fintype.card_fin]
      omega
    let S : Finset (Fin n) := Lᶜ
    have hS_ne : S.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at h
      exact hL_ne_univ h
    have hmem_L_iff : ∀ j : Fin n, j ∈ L ↔ θ ≤ (rvColSum B j : ℝ) := fun j ↦ by
      simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, θ]
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < C), mul_comm]
    have hmem_S_iff : ∀ j : Fin n, j ∈ S ↔ (rvColSum B j : ℝ) < θ := fun j ↦ by
      rw [Finset.mem_compl, hmem_L_iff, not_le]
    -- Phase 1: bounded shortest exit path `w` leaving `L`
    obtain ⟨w, hw_len, hw_mid, hw_exit⟩ := exists_shortest_exit_rvPath hπ hm hL_ne_univ
    let π₁ := rvPathPerm π w
    let B₁ := rvPathMat π₀ (p ++ w)
    have hB₁_eq : B₁ = B * rvPathMat π w := rvPathMat_append π₀ p w
    have hπ₁_eq : π₁ = rvPathPerm π₀ (p ++ w) := (rvPathPerm_append π₀ p w).symm
    have hπ₁ : IsIrreduciblePermPair π₁ := isIrreduciblePermPair_rvPathPerm hπ hm w
    have hphase1 : ∀ i ≤ w.length,
        (∀ s ∈ S, rvColSum (B * rvPathMat π (w.take i)) s = rvColSum B s) ∧
        (∀ j : Fin n, (rvColSum (B * rvPathMat π (w.take i)) j : ℝ) ≤ (2 : ℝ) ^ i * (M : ℝ)) := by
      intro i hi
      induction i with
      | zero =>
        rw [List.take_zero, rvPathMat_nil_of_decidableEq, Matrix.mul_one, pow_zero, one_mul]
        refine ⟨fun _ _ ↦ rfl, fun j ↦ ?_⟩
        exact_mod_cast rvColSum_le_rvMaxColSum B j
      | succ r ih =>
        obtain ⟨ih_S, ih_ub⟩ := ih (by omega)
        let hr : r < w.length := by omega
        let b := w[r]'hr
        have htake : w.take (r + 1) = w.take r ++ [b] := List.take_succ_eq_append_getElem hr
        have hmat : B * rvPathMat π (w.take (r + 1)) =
            (B * rvPathMat π (w.take r)) * rvStepMat (rvPathPerm π (w.take r)) b := by
          rw [htake, rvPathMat_append, ← Matrix.mul_assoc, rvPathMat_cons,
            rvPathMat_nil_of_decidableEq, Matrix.mul_one]
        let ρ := rvPathPerm π (w.take r)
        have hlos_L : rvStepLoser ρ b ∈ L := by
          cases b
          · exact (hw_mid r hr).2
          · exact (hw_mid r hr).1
        refine ⟨fun s hs ↦ ?_, fun j ↦ ?_⟩
        · rw [hmat, rvStepMat_def,
            rvColSum_mul_elemAddMat_of_ne _ (fun hEq ↦ (Finset.mem_compl.mp hs) (by rwa [hEq]))]
          exact ih_S s hs
        · rw [hmat, rvStepMat_def]
          rcases eq_or_ne j (rvStepLoser ρ b) with rfl | hj
          · rw [rvColSum_mul_elemAddMat_self, Int.cast_add, pow_succ]
            linarith [ih_ub (rvStepLoser ρ b), ih_ub (rvStepWinner ρ b)]
          · rw [rvColSum_mul_elemAddMat_of_ne _ hj, pow_succ]
            have hnn_M : (0 : ℝ) ≤ (2 : ℝ) ^ r * (M : ℝ) := by positivity
            linarith [ih_ub j]
    obtain ⟨hB₁_S_raw, hB₁_ub_raw⟩ := hphase1 w.length le_rfl
    have hB₁_S : ∀ s ∈ S, rvColSum B₁ s = rvColSum B s := by
      simpa [hB₁_eq, List.take_length] using hB₁_S_raw
    have hB₁_ub : ∀ j : Fin n, (rvColSum B₁ j : ℝ) ≤ C₁ * θ := fun j ↦ by
      have h1 : (rvColSum B₁ j : ℝ) ≤ (2 : ℝ) ^ w.length * (M : ℝ) := by
        simpa [hB₁_eq, List.take_length] using hB₁_ub_raw j
      have hpow : (2 : ℝ) ^ w.length ≤ (2 : ℝ) ^ N₀ :=
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hw_len
      have hCθ : C₁ * θ = (2 : ℝ) ^ N₀ * (M : ℝ) := by
        dsimp only [C₁, θ]; field_simp [(show (0 : ℝ) < C by linarith).ne']
      rw [hCθ]
      exact h1.trans (mul_le_mul_of_nonneg_right hpow hM_pos.le)
    have hB₁_ratio : ∀ j : Fin n, (rvColSum B₁ j : ℝ) ≤ C₁ * (rvColSum B j : ℝ) := fun j ↦ by
      by_cases hj : j ∈ L
      · exact (hB₁_ub j).trans (mul_le_mul_of_nonneg_left ((hmem_L_iff j).mp hj) (by linarith))
      · have hs : j ∈ S := Finset.mem_compl.mpr hj
        rw [hB₁_S j hs]
        have hq_nn : (0 : ℝ) ≤ (rvColSum B j : ℝ) := rvColSum_rvPathMat_nonneg hπ₀ hn p j
        nlinarith
    have hvol_sub_ge : ENNReal.ofReal δ * volume (rvTruncCone π₀ p) ≤
        volume (rvSimplexMap B₁ '' rvSubSimplex n) := by
      have hvol_w := volume_rvTruncCone_ge_of_colSum_le hπ₀ hn p (p ++ w)
        (show 0 < C₁ by linarith) hB₁_ratio
      rw [volume_rvSimplexMap_rvSubSimplex hπ₀ hn (p ++ w)]
      have hδ_eq : δ = (1 / 2 : ℝ) ^ n * C₁⁻¹ ^ n := by
        dsimp only [δ, C₁]
        rw [← mul_pow]
        congr 1
        rw [one_div, ← mul_inv, pow_succ']
        ring
      rw [hδ_eq, ENNReal.ofReal_mul (pow_nonneg (by norm_num) n), mul_assoc]
      gcongr
    -- Phase 2: first stopping time where some column in `S` crosses `θ`
    let Γ : Set (List Bool) :=
      {q | (∀ i < q.length, ∀ s ∈ S, (rvColSum (B₁ * rvPathMat π₁ (q.take i)) s : ℝ) < θ) ∧
        ∃ s ∈ S, θ ≤ (rvColSum (B₁ * rvPathMat π₁ q) s : ℝ)}
    let Γ_good : Set (List Bool) :=
      {q ∈ Γ | k + 1 ≤ rvBalCount (rvPathMat π₀ (p ++ (w ++ q))) C_next}
    let Γ_out : Set (List Bool) := (w ++ ·) '' Γ_good
    have hΓ_pf : IsPrefixFree Γ := by
      intro q₁ hq₁ q₂ hq₂ hpref
      by_contra hne
      have hlt : q₁.length < q₂.length := by
        refine lt_of_le_of_ne hpref.length_le fun heq ↦ hne ?_
        obtain ⟨t, ht⟩ := hpref
        have ht0 : t = [] := List.eq_nil_of_length_eq_zero (by
          have hl := congrArg List.length ht; rw [List.length_append] at hl; omega)
        simpa [ht0] using ht
      have htake : q₂.take q₁.length = q₁ := by
        obtain ⟨t, rfl⟩ := hpref
        exact List.take_left
      obtain ⟨s, hs, hge⟩ := hq₁.2
      have hlt_s := hq₂.1 q₁.length hlt s hs
      rw [htake] at hlt_s
      linarith
    have hΓout_pf : IsPrefixFree Γ_out := by
      rintro _ ⟨q₁, hq₁, rfl⟩ _ ⟨q₂, hq₂, rfl⟩ hpref
      rw [hΓ_pf q₁ hq₁.1 q₂ hq₂.1 ((List.prefix_append_right_inj w).mp hpref)]
    obtain ⟨H, _, hH_null, hH_sub⟩ :=
      exists_countable_hyperplanes_not_isInfinitelyRauzyInducible hπ₀ hm
    have hcover : rvSimplexMap B₁ '' rvSubSimplex n ⊆
        (⋃ r ∈ Γ_out, rvTruncCone π₀ (p ++ r)) ∪ ⋃ i : ℕ, (H i : Set (Fin n → ℝ)) := by
      rintro x ⟨u, ⟨hu_lb, hu_sum⟩, rfl⟩
      have hu_pos : IsPosLengthVec u := fun j ↦ by
        have hc : (0 : ℝ) < (1 : ℝ) / (2 * n : ℝ) := by positivity
        exact hc.trans (hu_lb j)
      have hx_trunc : rvSimplexMap B₁ u ∈ rvTruncCone π₀ (p ++ w) := by
        rw [← image_rvSimplexMap_rvUnitSimplex hπ₀ hn (p ++ w)]
        exact ⟨u, ⟨hu_pos, hu_sum⟩, rfl⟩
      have hx_pos : IsPosLengthVec (rvSimplexMap B₁ u) :=
        rvCone_subset_ietPositiveCone hπ₀ hn (p ++ w) hx_trunc.1
      by_cases hind_x : IsInfinitelyRauzyInducible π₀ (rvSimplexMap B₁ u)
      · left
        let v : Fin n → ℝ := fun j ↦ (rvColSum B₁ j : ℝ)⁻¹ * u j
        have hq₁_pos : ∀ j : Fin n, (0 : ℝ) < (rvColSum B₁ j : ℝ) :=
          rvColSum_rvPathMat_pos hπ₀ hn (p ++ w)
        have hv_pos : IsPosLengthVec v := fun j ↦ mul_pos (inv_pos.mpr (hq₁_pos j)) (hu_pos j)
        have hx_mul : rvSimplexMap B₁ u = B₁.map (Int.cast : ℤ → ℝ) *ᵥ v :=
          rvSimplexMap_apply B₁ u
        have hv_ind : IsInfinitelyRauzyInducible π₁ v := by
          rw [hπ₁_eq]
          exact (isInfinitelyRauzyInducible_rvPathMat_mulVec_iff hπ₀ hm (p ++ w) hv_pos).mp
            (hx_mul ▸ hind_x)
        let D : ℕ → Matrix (Fin n) (Fin n) ℤ := fun t ↦ B₁ * rauzyVeechCocycleMatrix 0 t π₁ v
        let P : ℕ → Prop := fun t ↦ ∃ s ∈ S, θ ≤ (rvColSum (D t) s : ℝ)
        have hex : ∃ t : ℕ, P t := by
          obtain ⟨s_any, hs_any⟩ := hS_ne
          obtain ⟨t, ht⟩ := exists_colSum_ge_of_isInfinitelyRauzyInducible hπ₁ hm hv_ind
            (rvPathMat_nonneg π₀ (p ++ w)) (one_le_rvPathMat_diag hπ₀ hm (p ++ w))
            s_any (⌈θ⌉₊ : ℤ)
          refine ⟨t, s_any, hs_any, (Nat.le_ceil θ).trans ?_⟩
          exact_mod_cast ht
        let T₀ : ℕ := Nat.find hex
        have hT₀_spec : P T₀ := Nat.find_spec hex
        have hT₀_min : ∀ t < T₀, ∀ s ∈ S, (rvColSum (D t) s : ℝ) < θ := fun t ht s hs ↦ by
          by_contra hge
          exact Nat.find_min hex ht ⟨s, hs, not_lt.mp hge⟩
        have hT₀_pos : 1 ≤ T₀ := by
          by_contra h0
          have hT0 : T₀ = 0 := by omega
          obtain ⟨s, hs, hge⟩ := hT0 ▸ hT₀_spec
          have hD0 : D 0 = B₁ := by
            dsimp only [D]
            rw [rauzyVeechCocycleMatrix_self]
            have h1 : (let := Classical.typeDecidableEq (Fin n);
                (1 : Matrix (Fin n) (Fin n) ℤ)) = 1 := by
              ext a b; simp [Matrix.one_apply]
            rw [h1, Matrix.mul_one]
          rw [hD0, hB₁_S s hs] at hge
          linarith [(hmem_S_iff s).mp hs]
        let q : List Bool := rvOrbitPath T₀ π₁ v
        have hq_len : q.length = T₀ := length_rvOrbitPath T₀ π₁ v
        have hD_eq : ∀ t, D t = B₁ * rvPathMat π₁ (rvOrbitPath t π₁ v) := fun t ↦ by
          dsimp only [D]; rw [rvPathMat_rvOrbitPath]
        have hD_path : ∀ t, D t = rvPathMat π₀ (p ++ (w ++ rvOrbitPath t π₁ v)) := fun t ↦ by
          rw [hD_eq t, ← List.append_assoc, rvPathMat_append, ← hπ₁_eq]
        have hD_nn : ∀ t j, (0 : ℝ) ≤ (rvColSum (D t) j : ℝ) := fun t j ↦ by
          rw [hD_path t]; exact rvColSum_rvPathMat_nonneg hπ₀ hn _ j
        have hq_mem_Γ : q ∈ Γ := by
          refine ⟨fun i hi s hs ↦ ?_, ?_⟩
          · rw [hq_len] at hi
            rw [show q.take i = rvOrbitPath i π₁ v from rvOrbitPath_take_of_le hi.le π₁ v,
              ← hD_eq i]
            exact hT₀_min i hi s hs
          · rwa [← hD_eq T₀]
        let πt : ℕ → PermPair (Fin n) := fun t ↦ rauzyVeechPermIter t π₁ v
        let vt : ℕ → Fin n → ℝ := fun t ↦ rauzyVeechLenIter t π₁ v
        let bt : ℕ → Bool := fun t ↦ rvStepType (πt t) (vt t)
        have hD_succ : ∀ t : ℕ, D (t + 1) = D t * rvStepMat (πt t) (bt t) := fun t ↦ by
          dsimp only [D, πt, vt, bt]
          rw [rauzyVeechCocycleMatrix_succ_of_le (Nat.zero_le t), ← Matrix.mul_assoc,
            rauzyVeechStepMatrix_def, rauzyVeechMatrix_eq_rvStepMat]
        have hwin_of_right : ∀ t, t + 1 < T₀ →
            (topRightLabel (πt t) ∈ S ∨ botRightLabel (πt t) ∈ S) →
            rvStepWinner (πt t) (bt t) ∈ S := fun t ht hr_S ↦ by
          by_contra hnotS
          have hwin_L : rvStepWinner (πt t) (bt t) ∈ L := by
            simpa [S, Finset.mem_compl] using hnotS
          have hlos_S : rvStepLoser (πt t) (bt t) ∈ S := by
            cases hbt : bt t
            · rw [hbt, rvStepWinner_false] at hnotS
              rw [rvStepLoser_false]
              exact hr_S.resolve_left hnotS
            · rw [hbt, rvStepWinner_true] at hnotS
              rw [rvStepLoser_true]
              exact hr_S.resolve_right hnotS
          have hD_le : rvColSum B (rvStepWinner (πt t) (bt t)) ≤
              rvColSum (D t) (rvStepWinner (πt t) (bt t)) := by
            dsimp only [D]
            rw [hB₁_eq, Matrix.mul_assoc]
            have hM_eq : rvPathMat π w * rauzyVeechCocycleMatrix 0 t π₁ v =
                rvPathMat π (w ++ rvOrbitPath t π₁ v) := by
              rw [rvPathMat_append, rvPathMat_rvOrbitPath]
            rw [hM_eq]
            exact rvColSum_le_mul_of_nonneg_diag (rvPathMat_nonneg π₀ p)
              (rvPathMat_nonneg π _) (one_le_rvPathMat_diag hπ hm _) _
          have hjump : θ ≤ (rvColSum (D (t + 1)) (rvStepLoser (πt t) (bt t)) : ℝ) := by
            rw [hD_succ t, rvStepMat_def, rvColSum_mul_elemAddMat_self, Int.cast_add]
            have h1 : θ ≤ (rvColSum B (rvStepWinner (πt t) (bt t)) : ℝ) :=
              (hmem_L_iff _).mp hwin_L
            have h2 : (rvColSum B (rvStepWinner (πt t) (bt t)) : ℝ) ≤
                (rvColSum (D t) (rvStepWinner (πt t) (bt t)) : ℝ) := by exact_mod_cast hD_le
            linarith [hD_nn t (rvStepLoser (πt t) (bt t))]
          exact absurd hjump (not_le.mpr (hT₀_min (t + 1) ht _ hlos_S))
        have hright_S : ∀ t < T₀, topRightLabel (πt t) ∈ S ∨ botRightLabel (πt t) ∈ S := by
          intro t ht
          induction t with
          | zero =>
            dsimp only [πt]
            rw [rauzyVeechPermIter_zero]
            exact hw_exit.imp Finset.mem_compl.mpr Finset.mem_compl.mpr
          | succ r ih =>
            have hwin_S : rvStepWinner (πt r) (bt r) ∈ S := hwin_of_right r ht (ih (by omega))
            have hafter := rvStepWinner_mem_rightLabels_after (πt r) (bt r)
            have hperm_succ : πt (r + 1) = rvStepPerm (πt r) (bt r) := by
              dsimp only [πt, bt]; rw [rauzyVeechPermIter_succ, rauzyVeechStep_fst_eq_rvStepPerm]
            rw [hperm_succ]
            exact hafter.imp (fun h ↦ by rwa [← h]) (fun h ↦ by rwa [← h])
        -- For every `a ∈ L`, length `vt t a` is frozen up to `T₀ - 1`
        have hv_frozen : ∀ t ≤ T₀ - 1, ∀ a ∈ L, vt t a = v a := by
          intro t ht a ha
          induction t with
          | zero => rfl
          | succ r ih =>
            have hwin_S : rvStepWinner (πt r) (bt r) ∈ S :=
              hwin_of_right r (by omega) (hright_S r (by omega))
            have hne_w : a ≠ rvStepWinner (πt r) (bt r) := fun hEq ↦
              (Finset.mem_compl.mp hwin_S) (by rwa [← hEq])
            have hstep_eq : vt (r + 1) a = vt r a := by
              dsimp only [vt]
              rw [rauzyVeechLenIter_succ]
              have htie : vt r (topRightLabel (πt r)) ≠ vt r (botRightLabel (πt r)) := hv_ind.2 r
              rcases lt_or_gt_of_ne htie with hlt | hgt
              · have hbt : bt r = true := rvStepType_of_typeOne hlt
                rw [hbt, rvStepWinner_true] at hne_w
                rw [rauzyVeechStep_of_typeOne hlt]
                exact rvZeroLen_of_ne (πt r).swap (vt r) (by simpa using hne_w)
              · have hbt : bt r = false := rvStepType_of_typeZero hgt
                rw [hbt, rvStepWinner_false] at hne_w
                rw [rauzyVeechStep_of_typeZero hgt]
                exact rvZeroLen_of_ne (πt r) (vt r) hne_w
            rw [hstep_eq, ih (by omega)]
        -- Upper bound all column sums of `D (T₀ - 1)` by `2 * n * C₁ * θ`
        have hD_prev_ub : ∀ j : Fin n, (rvColSum (D (T₀ - 1)) j : ℝ) < 2 * (n : ℝ) * C₁ * θ := by
          intro j
          by_cases hj : j ∈ L
          · have hv_eq : vt (T₀ - 1) j = v j := hv_frozen (T₀ - 1) le_rfl j hj
            have hmul_eq : (D (T₀ - 1)).map (Int.cast : ℤ → ℝ) *ᵥ vt (T₀ - 1) =
                rvSimplexMap B₁ u := by
              dsimp only [D, vt]
              rw [map_intCast_mul, ← Matrix.mulVec_mulVec,
                hv_ind.cocycle_mulVec_lenIter hπ₁ hm (T₀ - 1), ← hx_mul]
            have hsum_lt : ∑ i : Fin n, (rvColSum (D (T₀ - 1)) i : ℝ) * vt (T₀ - 1) i < 1 := by
              rw [← ietTotalLength_mulVec_eq_sum_rvColSum, hmul_eq, ietTotalLength_apply]
              exact hx_trunc.2
            have hterm_lt : (rvColSum (D (T₀ - 1)) j : ℝ) * vt (T₀ - 1) j < 1 :=
              lt_of_le_of_lt
                (Finset.single_le_sum (f := fun i ↦ (rvColSum (D (T₀ - 1)) i : ℝ) * vt (T₀ - 1) i)
                  (fun i _ ↦ mul_nonneg (hD_nn (T₀ - 1) i)
                    (hv_ind.isPosLengthVec hπ₁ hm (T₀ - 1) i).le)
                  (Finset.mem_univ j))
                hsum_lt
            have hv_lb : (2 * (n : ℝ) * C₁ * θ)⁻¹ < v j := by
              dsimp only [v]
              have hinv_le : (C₁ * θ)⁻¹ ≤ (rvColSum B₁ j : ℝ)⁻¹ :=
                inv_anti₀ (hq₁_pos j) (hB₁_ub j)
              have hu_j : (2 * (n : ℝ))⁻¹ < u j := by simpa [one_div] using hu_lb j
              have hpos_inv : 0 < (C₁ * θ)⁻¹ := inv_pos.mpr (by positivity)
              calc (2 * (n : ℝ) * C₁ * θ)⁻¹
                  = (C₁ * θ)⁻¹ * (2 * (n : ℝ))⁻¹ := by rw [← mul_inv]; congr 1; ring
                _ < (C₁ * θ)⁻¹ * u j := mul_lt_mul_of_pos_left hu_j hpos_inv
                _ ≤ (rvColSum B₁ j : ℝ)⁻¹ * u j := mul_le_mul_of_nonneg_right hinv_le (hu_pos j).le
            rw [hv_eq] at hterm_lt
            have hprod_pos : 0 < 2 * (n : ℝ) * C₁ * θ := by positivity
            have hlt1 : (rvColSum (D (T₀ - 1)) j : ℝ) * (2 * (n : ℝ) * C₁ * θ)⁻¹ < 1 := by
              rcases eq_or_lt_of_le (hD_nn (T₀ - 1) j) with h0 | hpos
              · rw [← h0, zero_mul]; exact zero_lt_one
              · exact (mul_lt_mul_of_pos_left hv_lb hpos).trans hterm_lt
            rwa [mul_inv_lt_iff₀ hprod_pos, one_mul] at hlt1
          · have hs : j ∈ S := Finset.mem_compl.mpr hj
            have hlt_θ : (rvColSum (D (T₀ - 1)) j : ℝ) < θ := hT₀_min (T₀ - 1) (by omega) j hs
            have hfac : (1 : ℝ) ≤ 2 * (n : ℝ) * C₁ := by nlinarith
            nlinarith
        -- Final step `T₀ - 1 → T₀`: bound `rvMaxColSum (D T₀) ≤ C_next * θ` and count `k + 1`
        obtain ⟨s₀, hs₀_S, hs₀_ge⟩ := hT₀_spec
        have hstep_T₀ : D T₀ = D (T₀ - 1) * rvStepMat (πt (T₀ - 1)) (bt (T₀ - 1)) := by
          have hT : T₀ - 1 + 1 = T₀ := by omega
          conv_lhs => rw [← hT]
          exact hD_succ (T₀ - 1)
        have hs₀_los : s₀ = rvStepLoser (πt (T₀ - 1)) (bt (T₀ - 1)) := by
          by_contra hne
          have heq := hstep_T₀ ▸ (by
            rw [rvStepMat_def, rvColSum_mul_elemAddMat_of_ne _ hne] :
              rvColSum (D (T₀ - 1) * rvStepMat (πt (T₀ - 1)) (bt (T₀ - 1))) s₀ =
                rvColSum (D (T₀ - 1)) s₀)
          rw [heq] at hs₀_ge
          linarith [hT₀_min (T₀ - 1) (by omega) s₀ hs₀_S]
        have hD_T₀_ub : ∀ j : Fin n, (rvColSum (D T₀) j : ℝ) ≤ C_next * θ := fun j ↦ by
          rw [hstep_T₀, rvStepMat_def]
          by_cases hj : j = s₀
          · rw [hj, ← hs₀_los, rvColSum_mul_elemAddMat_self, Int.cast_add]
            have h1 : (rvColSum (D (T₀ - 1)) s₀ : ℝ) < θ := hT₀_min (T₀ - 1) (by omega) s₀ hs₀_S
            have h2 := hD_prev_ub (rvStepWinner (πt (T₀ - 1)) (bt (T₀ - 1)))
            dsimp only [C_next]
            linarith
          · have hj' : j ≠ rvStepLoser (πt (T₀ - 1)) (bt (T₀ - 1)) := hs₀_los ▸ hj
            rw [rvColSum_mul_elemAddMat_of_ne _ hj']
            have h2 := hD_prev_ub j
            dsimp only [C_next]
            linarith
        have hmax_le : (rvMaxColSum (D T₀) : ℝ) ≤ C_next * θ := rvMaxColSum_le_of_forall hD_T₀_ub
        have hDT₀_eq : D T₀ = rvPathMat π₀ (p ++ (w ++ q)) := hD_path T₀
        have hbal_next : k + 1 ≤ rvBalCount (rvPathMat π₀ (p ++ (w ++ q))) C_next := by
          rw [← hDT₀_eq]
          have hsub_ins : insert s₀ L ⊆
              Finset.univ.filter fun j : Fin n ↦
                (rvMaxColSum (D T₀) : ℝ) ≤ C_next * (rvColSum (D T₀) j : ℝ) := by
            intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rcases Finset.mem_insert.mp hj with rfl | hjL
            · exact hmax_le.trans (mul_le_mul_of_nonneg_left hs₀_ge (by linarith))
            · have hmono : rvColSum B j ≤ rvColSum (D T₀) j := by
                dsimp only [D]
                rw [hB₁_eq, Matrix.mul_assoc]
                have hM_eq : rvPathMat π w * rauzyVeechCocycleMatrix 0 T₀ π₁ v =
                    rvPathMat π (w ++ q) := by
                  rw [rvPathMat_append, rvPathMat_rvOrbitPath]
                rw [hM_eq]
                exact rvColSum_le_mul_of_nonneg_diag (rvPathMat_nonneg π₀ p)
                  (rvPathMat_nonneg π _) (one_le_rvPathMat_diag hπ hm _) j
              have hmono_R : θ ≤ (rvColSum (D T₀) j : ℝ) :=
                ((hmem_L_iff j).mp hjL).trans (by exact_mod_cast hmono)
              exact hmax_le.trans (mul_le_mul_of_nonneg_left hmono_R (by linarith))
          have hcard_ins : (insert s₀ L).card = k + 1 := by
            rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp hs₀_S), hL_card]
          rw [← hcard_ins]
          exact Finset.card_le_card hsub_ins
        have hq_good : q ∈ Γ_good := ⟨hq_mem_Γ, hbal_next⟩
        have hx_in : rvSimplexMap B₁ u ∈ rvTruncCone π₀ (p ++ (w ++ q)) := by
          refine ⟨⟨vt T₀, hv_ind.isPosLengthVec hπ₁ hm T₀, ?_⟩, hx_trunc.2⟩
          rw [← hDT₀_eq]
          dsimp only [D, vt]
          rw [map_intCast_mul, ← Matrix.mulVec_mulVec,
            hv_ind.cocycle_mulVec_lenIter hπ₁ hm T₀, ← hx_mul]
        exact Set.mem_biUnion (⟨q, hq_good, rfl⟩ : w ++ q ∈ Γ_out) hx_in
      · right
        exact hH_sub ⟨hx_pos, hind_x⟩
    refine ⟨Γ_out, hΓout_pf, ?_, ?_⟩
    · rintro _ ⟨q, hq_good, rfl⟩
      exact hq_good.2
    · calc ENNReal.ofReal δ * volume (rvTruncCone π₀ p)
          ≤ volume (rvSimplexMap B₁ '' rvSubSimplex n) := hvol_sub_ge
        _ ≤ volume ((⋃ r ∈ Γ_out, rvTruncCone π₀ (p ++ r)) ∪
              ⋃ i : ℕ, (H i : Set (Fin n → ℝ))) := measure_mono hcover
        _ ≤ volume (⋃ r ∈ Γ_out, rvTruncCone π₀ (p ++ r)) +
              volume (⋃ i : ℕ, (H i : Set (Fin n → ℝ))) := measure_union_le _ _
        _ = volume (⋃ r ∈ Γ_out, rvTruncCone π₀ (p ++ r)) := by rw [hH_null, add_zero]

private lemma exists_prefixFree_balCount_ge {n : ℕ} [Nonempty (Fin n)] (hn : 2 ≤ n)
    {π₀ : PermPair (Fin n)} (hπ₀ : IsIrreduciblePermPair π₀) (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ∃ C : ℝ, ∃ δ : ℝ, 1 ≤ C ∧ 0 < δ ∧ δ ≤ 1 ∧
      ∀ p : List Bool, ∃ Γ : Set (List Bool),
        IsPrefixFree Γ ∧
        (∀ r ∈ Γ, k ≤ rvBalCount (rvPathMat π₀ (p ++ r)) C) ∧
        ENNReal.ofReal δ * volume (rvTruncCone π₀ p) ≤
          volume (⋃ r ∈ Γ, rvTruncCone π₀ (p ++ r)) := by
  classical
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      refine ⟨1, 1, le_rfl, zero_lt_one, le_rfl, fun p ↦ ?_⟩
      refine ⟨{[]}, isPrefixFree_singleton [], ?_, ?_⟩
      · intro r hr
        rw [Set.mem_singleton_iff.mp hr, List.append_nil]
        exact one_le_rvBalCount (rvPathMat π₀ p)
      · simp only [Set.mem_singleton_iff, Set.iUnion_iUnion_eq_left, List.append_nil,
          ENNReal.ofReal_one, one_mul, le_rfl]
    · have hm1 : 1 ≤ m := by omega
      have hmn : m < n := by omega
      obtain ⟨C₁, δ₁, hC₁, hδ₁_pos, hδ₁_le, hIH⟩ := ih hm1 hmn.le
      obtain ⟨C₂, δ₂, hC₂, hδ₂_pos, hδ₂_le, hSucc⟩ :=
        exists_prefixFree_balCount_succ hn hπ₀ hmn hC₁
      refine ⟨C₂, δ₂ * δ₁, hC₂, mul_pos hδ₂_pos hδ₁_pos, by nlinarith, fun p ↦ ?_⟩
      obtain ⟨Γ₁, hΓ₁_pf, hΓ₁_bal, hΓ₁_vol⟩ := hIH p
      have hstep : ∀ r₁ : Γ₁, ∃ Γ₂ : Set (List Bool),
          IsPrefixFree Γ₂ ∧
          (∀ r₂ ∈ Γ₂, m + 1 ≤ rvBalCount (rvPathMat π₀ ((p ++ r₁.1) ++ r₂)) C₂) ∧
          ENNReal.ofReal δ₂ * volume (rvTruncCone π₀ (p ++ r₁.1)) ≤
            volume (⋃ r₂ ∈ Γ₂, rvTruncCone π₀ ((p ++ r₁.1) ++ r₂)) :=
        fun r₁ ↦ hSucc (p ++ r₁.1) (hΓ₁_bal r₁.1 r₁.2)
      choose Γ₂ hΓ₂_pf hΓ₂_bal hΓ₂_vol using hstep
      let Γ : Set (List Bool) := ⋃ r₁ : Γ₁, (r₁.1 ++ ·) '' Γ₂ r₁
      have hΓ_pf : IsPrefixFree Γ := by
        rintro _ ⟨_, ⟨r₁, rfl⟩, r₂, hr₂, rfl⟩ _ ⟨_, ⟨r₁', rfl⟩, r₂', hr₂', rfl⟩ hpref
        have h1_eq : r₁ = r₁' := by
          have hp1 : r₁.1 <+: r₁'.1 ++ r₂' := (List.prefix_append r₁.1 r₂).trans hpref
          rcases le_total r₁.1.length r₁'.1.length with hle | hle
          · obtain ⟨t₁, ht₁⟩ := hp1
            have htake : r₁'.1.take r₁.1.length = r₁.1 := by
              have h := List.take_append_of_le_length (l₁ := r₁'.1) (l₂ := r₂') hle
              rw [← h, ← ht₁]; exact List.take_left
            exact Subtype.ext (hΓ₁_pf r₁.1 r₁.2 r₁'.1 r₁'.2 (htake ▸ List.take_prefix _ _))
          · obtain ⟨t₁, ht₁⟩ := hp1
            have htake : r₁.1.take r₁'.1.length = r₁'.1 := by
              have h := List.take_append_of_le_length (l₁ := r₁.1) (l₂ := t₁) hle
              rw [← h, ht₁]; exact List.take_left
            exact Subtype.ext (hΓ₁_pf r₁'.1 r₁'.2 r₁.1 r₁.2 (htake ▸ List.take_prefix _ _)).symm
        subst h1_eq
        rw [hΓ₂_pf r₁ r₂ hr₂ r₂' hr₂' ((List.prefix_append_right_inj r₁.1).mp hpref)]
      have hΓ_bal : ∀ r ∈ Γ, m + 1 ≤ rvBalCount (rvPathMat π₀ (p ++ r)) C₂ := by
        rintro _ ⟨_, ⟨r₁, rfl⟩, r₂, hr₂, rfl⟩
        rw [← List.append_assoc]
        exact hΓ₂_bal r₁ r₂ hr₂
      let U : List Bool → Set (Fin n → ℝ) := fun r₁ ↦
        if h : r₁ ∈ Γ₁ then ⋃ r₂ ∈ Γ₂ ⟨r₁, h⟩, rvTruncCone π₀ ((p ++ r₁) ++ r₂) else ∅
      have hU_eq : (⋃ r ∈ Γ, rvTruncCone π₀ (p ++ r)) = ⋃ r₁ ∈ Γ₁, U r₁ := by
        ext x
        refine ⟨?_, ?_⟩
        · intro hx
          obtain ⟨r, hrΓ, hxr⟩ := Set.mem_iUnion₂.mp hx
          obtain ⟨_, ⟨r₁, rfl⟩, r₂, hr₂, rfl⟩ := hrΓ
          refine Set.mem_biUnion r₁.2 ?_
          simp only [U, r₁.2, ↓reduceDIte]
          exact Set.mem_biUnion hr₂ (by rwa [List.append_assoc])
        · intro hx
          obtain ⟨r₁, hr₁, hxu⟩ := Set.mem_iUnion₂.mp hx
          simp only [U, hr₁, ↓reduceDIte] at hxu
          obtain ⟨r₂, hr₂, hx₂⟩ := Set.mem_iUnion₂.mp hxu
          have hr_mem : r₁ ++ r₂ ∈ Γ :=
            Set.mem_iUnion.mpr ⟨⟨r₁, hr₁⟩, ⟨r₂, hr₂, rfl⟩⟩
          exact Set.mem_biUnion hr_mem (by rwa [← List.append_assoc])
      have hU_disj : Γ₁.PairwiseDisjoint U := by
        intro r₁ hr₁ r₁' hr₁' hne
        have hdisj := isPrefixFree_pairwiseDisjoint hπ₀ hn p hΓ₁_pf hr₁ hr₁' hne
        refine hdisj.mono ?_ ?_
        · simp only [U, hr₁, ↓reduceDIte]
          exact Set.iUnion₂_subset fun r₂ _ ↦ rvTruncCone_append_subset hπ₀ hn (p ++ r₁) r₂
        · simp only [U, hr₁', ↓reduceDIte]
          exact Set.iUnion₂_subset fun r₂ _ ↦ rvTruncCone_append_subset hπ₀ hn (p ++ r₁') r₂
      have hU_meas : ∀ r₁ ∈ Γ₁, MeasurableSet (U r₁) := fun r₁ hr₁ ↦ by
        simp only [U, hr₁, ↓reduceDIte]
        exact MeasurableSet.biUnion (Set.to_countable _) fun r₂ _ ↦
          (isOpen_rvTruncCone hπ₀ hn _).measurableSet
      refine ⟨Γ, hΓ_pf, hΓ_bal, ?_⟩
      rw [hU_eq, measure_biUnion (Set.to_countable Γ₁) hU_disj hU_meas]
      calc ENNReal.ofReal (δ₂ * δ₁) * volume (rvTruncCone π₀ p)
          = ENNReal.ofReal δ₂ * (ENNReal.ofReal δ₁ * volume (rvTruncCone π₀ p)) := by
            rw [ENNReal.ofReal_mul hδ₂_pos.le, mul_assoc]
        _ ≤ ENNReal.ofReal δ₂ * volume (⋃ r₁ ∈ Γ₁, rvTruncCone π₀ (p ++ r₁)) := by gcongr
        _ = ENNReal.ofReal δ₂ * ∑' r₁ : Γ₁, volume (rvTruncCone π₀ (p ++ r₁.1)) := by
            rw [measure_biUnion (Set.to_countable Γ₁)
              (isPrefixFree_pairwiseDisjoint hπ₀ hn p hΓ₁_pf)
              (fun r₁ _ ↦ (isOpen_rvTruncCone hπ₀ hn _).measurableSet)]
        _ = ∑' r₁ : Γ₁, ENNReal.ofReal δ₂ * volume (rvTruncCone π₀ (p ++ r₁.1)) :=
            ENNReal.tsum_mul_left.symm
        _ ≤ ∑' r₁ : Γ₁, volume (U r₁.1) :=
            tsum_le_tsum fun r₁ ↦ by
              simp only [U, r₁.2, ↓reduceDIte]
              exact hΓ₂_vol r₁

/-- **Kerckhoff Balanced-Return Theorem**: for every irreducible `π₀` on `Fin n` (`2 ≤ n`), there
exist uniform constants `C ≥ 1` and `δ ∈ (0, 1]` such that every cylinder `rvTruncCone π₀ p`
admits a prefix-free family `Γ` of `C`-balanced subcylinders covering at least proportion `δ` of
its Lebesgue measure. -/
theorem exists_prefixFree_balanced {n : ℕ} [Nonempty (Fin n)] (hn : 2 ≤ n)
    {π₀ : PermPair (Fin n)} (hπ₀ : IsIrreduciblePermPair π₀) :
    ∃ C : ℝ, ∃ δ : ℝ, 1 ≤ C ∧ 0 < δ ∧ δ ≤ 1 ∧
      ∀ p : List Bool, ∃ Γ : Set (List Bool),
        IsPrefixFree Γ ∧
        (∀ r ∈ Γ, ∀ j : Fin n,
          (rvMaxColSum (rvPathMat π₀ (p ++ r)) : ℝ) ≤
            C * (rvColSum (rvPathMat π₀ (p ++ r)) j : ℝ)) ∧
        ENNReal.ofReal δ * volume (rvTruncCone π₀ p) ≤
          volume (⋃ r ∈ Γ, rvTruncCone π₀ (p ++ r)) := by
  classical
  obtain ⟨C, δ, hC1, hδ_pos, hδ_le, hbal⟩ :=
    exists_prefixFree_balCount_ge hn hπ₀ n (by omega) le_rfl
  refine ⟨C, δ, hC1, hδ_pos, hδ_le, fun p ↦ ?_⟩
  obtain ⟨Γ, hΓ_pf, hΓ_card, hΓ_vol⟩ := hbal p
  refine ⟨Γ, hΓ_pf, fun r hr ↦ ?_, hΓ_vol⟩
  let B' := rvPathMat π₀ (p ++ r)
  let fil : Finset (Fin n) :=
    Finset.univ.filter fun j : Fin n ↦ (rvMaxColSum B' : ℝ) ≤ C * (rvColSum B' j : ℝ)
  have hfil_eq : fil = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by
      have hc : fil.card = rvBalCount (rvPathMat π₀ (p ++ r)) C := rfl
      rw [Finset.card_univ, Fintype.card_fin, hc]
      exact hΓ_card r hr)
  intro j
  have hj : j ∈ fil := hfil_eq ▸ Finset.mem_univ j
  exact (Finset.mem_filter.mp hj).2

end BalancedReturns

end Dynamics
