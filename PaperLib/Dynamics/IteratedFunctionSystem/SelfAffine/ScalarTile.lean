module

public import PaperLib.Dynamics.IteratedFunctionSystem.SelfAffine.Tile

import TauCeti.MeasureTheory.Covering.DensityTheorem

/-!
# Scalar Dilational Self-Affine Tiles and the Lagarias–Wang Characterization

Scalar dilational self-affine attractors $K = F(k I_n, D) \subseteq \mathbb{R}^n$ ($k \ge 2$),
radix expansion sets, differenced digit sets, uniform discreteness, `Dynamics.scalarTile_tfae`, and
`Dynamics.volume_scalarTile_pos_of_complete_residue` (building on `SelfAffine.Tile`).

## Main declarations

- `Dynamics.scalarTile`, `Dynamics.isCompact_scalarTile`, `Dynamics.scalarTile_nonempty`,
  `Dynamics.zero_mem_scalarTile`, `Dynamics.scalarTile_eq_biUnion`,
  `Dynamics.eq_scalarTile_of_isCompact_fixed`, `Dynamics.k_smul_scalarTile`,
  `Dynamics.scalarTile_ncard_lt_volume_zero`, `Dynamics.linearMap_image_scalarTile`,
  `Dynamics.vadd_image_scalarTile`, `Dynamics.scalarTile_affineEquiv_eq`,
  `Dynamics.volume_scalarTile_affineEquiv_pos_iff`,
  `Dynamics.scalarTile_affineEquiv_volume_eq_zero_iff`.
- `Dynamics.radixExpansionEval`, `Dynamics.radixExpansionSet`, `Dynamics.k_pow_smul_scalarTile`,
  `Dynamics.totalRadixExpansionSet`, `Dynamics.differencedDigitSet`,
  `Dynamics.noninj_radixExpansion_iff_zero_mem_differenced`.
- `Dynamics.IsUniformlyDiscrete`, `Dynamics.IsUniformlyDiscrete.image_linearEquiv`,
  `Dynamics.isUniformlyDiscrete_of_isIntegralVectorSet`,
  `Dynamics.not_isUniformlyDiscrete_totalRadixExpansionSet_iff`.
- `Dynamics.scalarTile_tfae`, `Dynamics.volume_scalarTile_pos_of_complete_residue`,
  `Dynamics.scalarTile_standardCubeDigitSet_pos`,
  `Dynamics.scalarTile_noncontiguous_complete_residue_pos`,
  `Dynamics.scalarTile_duplicate_radix_volume_zero`, `Dynamics.scalarTile_cantor_volume_zero`,
  `Dynamics.isUniformlyDiscrete_int_range`, `Dynamics.not_isUniformlyDiscrete_inv_succ`.
-/

@[expose] public section

namespace Dynamics

section ScalarTile

open MeasureTheory Set Filter Matrix
open scoped Pointwise Topology ENNReal

variable {n : ℕ}

private lemma smul_one_inv (c : ℝ) :
    (c • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = c⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · exact inv_eq_left_inv (by rw [smul_mul_smul_comm, mul_one, inv_mul_cancel₀ hc, one_smul])

private lemma smul_one_pow_inv_mulVec (c : ℝ) (t : ℕ) (z : Fin n → ℝ) :
    ((c • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ^ t) *ᵥ z = (c⁻¹ ^ t) • z := by
  rw [smul_one_inv, smul_pow, one_pow, smul_mulVec, one_mulVec]

private lemma radixCodingMap_smul_one (c : ℝ) (ω : ℕ → Fin n → ℝ) :
    radixCodingMap (c • (1 : Matrix (Fin n) (Fin n) ℝ)) ω = ∑' i : ℕ, (c⁻¹ ^ (i + 1)) • ω i := by
  rw [radixCodingMap_apply]; exact tsum_congr fun i ↦ smul_one_pow_inv_mulVec c (i + 1) (ω i)

private lemma isExpanding_nat_smul_one {k : ℕ} (hk : 2 ≤ k) :
    IsExpandingMatrix ((k : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) :=
  isExpandingMatrix_smul_one (by exact_mod_cast (show 1 < k by omega))

private lemma natCast_sub_one_ne_zero {k : ℕ} (hk : 2 ≤ k) : (k : ℝ) - 1 ≠ 0 := by
  have : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  linarith

private lemma summable_smul_one_radixCoding_term {k : ℕ} (hk : 2 ≤ k)
    {ω : ℕ → Fin n → ℝ} {M : ℝ} (hM : ∀ i, ‖ω i‖ ≤ M) :
    Summable (fun i : ℕ ↦ ((k : ℝ)⁻¹ ^ (i + 1)) • ω i) :=
  (summable_radixCoding_term (n := n) (isExpanding_nat_smul_one hk) hM).congr fun i ↦
    smul_one_pow_inv_mulVec (k : ℝ) (i + 1) (ω i)

/-- The scalar dilational self-affine attractor $F(k I_n, D) \subseteq \mathbb{R}^n$. -/
noncomputable def scalarTile (k : ℕ) (D : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  selfAffineAttractor ((k : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) D

lemma scalarTile_def (k : ℕ) (D : Set (Fin n → ℝ)) :
    scalarTile k D = selfAffineAttractor ((k : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) D := rfl

lemma mem_scalarTile_iff {k : ℕ} {D : Set (Fin n → ℝ)} {x : Fin n → ℝ} :
    x ∈ scalarTile k D ↔
      ∃ ω : ℕ → Fin n → ℝ, (∀ i, ω i ∈ D) ∧ ∑' i : ℕ, ((k : ℝ)⁻¹ ^ (i + 1)) • ω i = x := by
  rw [scalarTile_def, mem_selfAffineAttractor_iff]; simp_rw [radixCodingMap_smul_one]

/-- For $k \ge 2$ and finite $D \subseteq \mathbb{R}^n$, `Dynamics.scalarTile k D` is compact. -/
theorem isCompact_scalarTile {k : ℕ} (hk : 2 ≤ k) {D : Set (Fin n → ℝ)} (hD : D.Finite) :
    IsCompact (scalarTile k D) := isCompact_selfAffineAttractor (isExpanding_nat_smul_one hk) hD

/-- If $D \subseteq \mathbb{R}^n$ is nonempty, then `Dynamics.scalarTile k D` is nonempty. -/
theorem scalarTile_nonempty {k : ℕ} {D : Set (Fin n → ℝ)} (hD : D.Nonempty) :
    (scalarTile k D).Nonempty := selfAffineAttractor_nonempty hD

/-- If $0 \in D$, then $0 \in F(k I_n, D)$. -/
theorem zero_mem_scalarTile {k : ℕ} {D : Set (Fin n → ℝ)}
    (h0 : (0 : Fin n → ℝ) ∈ D) : (0 : Fin n → ℝ) ∈ scalarTile k D :=
  mem_scalarTile_iff.mpr ⟨fun _ ↦ 0, fun _ ↦ h0, by simp⟩

/-- Self-similarity equation for bounded $D$:
$F(k I_n, D) = \bigcup_{d \in D} f_{k I_n, d}(F(k I_n, D))$. -/
theorem scalarTile_eq_biUnion {k : ℕ} (hk : 2 ≤ k) {D : Set (Fin n → ℝ)}
    (hD : Bornology.IsBounded D) :
    scalarTile k D =
      ⋃ d ∈ D, affineIFSMap ((k : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) d '' scalarTile k D :=
  selfAffineAttractor_eq_biUnion_affineIFSMap (isExpanding_nat_smul_one hk) hD

/-- Uniqueness for `Dynamics.scalarTile`: any nonempty compact solution of
$K = \bigcup_{d \in D} f_{k I_n, d}(K)$ for bounded $D$ and $k \ge 2$ equals $F(k I_n, D)$. -/
theorem eq_scalarTile_of_isCompact_fixed {k : ℕ} (hk : 2 ≤ k) {D K : Set (Fin n → ℝ)}
    (hD : Bornology.IsBounded D) (hK_compact : IsCompact K) (hK_ne : K.Nonempty)
    (hK_fixed : K = ⋃ d ∈ D, affineIFSMap ((k : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) d '' K) :
    K = scalarTile k D :=
  eq_selfAffineAttractor_of_isCompact_fixed (isExpanding_nat_smul_one hk) hD hK_compact hK_ne
    hK_fixed

/-- Scaling invariance: for $k \ge 2$ and bounded $D \subseteq \mathbb{R}^n$,
$k \cdot F(k I_n, D) = \bigcup_{d \in D} (d + F(k I_n, D))$. -/
theorem k_smul_scalarTile {k : ℕ} (hk : 2 ≤ k) {D : Set (Fin n → ℝ)}
    (hD : Bornology.IsBounded D) :
    (k : ℝ) • scalarTile k D = ⋃ d ∈ D, (d +ᵥ scalarTile k D) := by
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  ext y; simp only [mem_smul_set, mem_iUnion, mem_vadd_set, vadd_eq_add, exists_prop]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx, rfl⟩
    rw [scalarTile_eq_biUnion hk hD, mem_iUnion₂] at hx
    rcases hx with ⟨d, hd, z, hz, rfl⟩
    refine ⟨d, hd, z, hz, funext fun i ↦ ?_⟩
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, affineIFSMap_smul_one_apply hk0,
      mul_inv_cancel_left₀ hk0, add_comm]
  · rintro ⟨d, hd, z, hz, rfl⟩
    refine ⟨affineIFSMap ((k : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) d z,
      by rw [scalarTile_eq_biUnion hk hD]; exact mem_biUnion hd ⟨z, hz, rfl⟩, funext fun i ↦ ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, affineIFSMap_smul_one_apply hk0,
      mul_inv_cancel_left₀ hk0, Pi.add_apply, add_comm]

/-- If $k \ge 2$ and $D \subseteq \mathbb{R}^n$ is finite with $|D| < k^n$, then
$\mathrm{vol}(F(k I_n, D)) = 0$. -/
theorem scalarTile_ncard_lt_volume_zero {k : ℕ} (hk : 2 ≤ k) {D : Set (Fin n → ℝ)}
    (hD : D.Finite) (hcard : D.ncard < k ^ n) : volume (scalarTile k D) = 0 := by
  by_contra hvol_ne
  have hvol_pos : 0 < volume (scalarTile k D) := pos_iff_ne_zero.mpr hvol_ne
  have hK_lt : volume (scalarTile k D) < ⊤ := (isCompact_scalarTile hk hD).measure_lt_top
  have hle : volume ((k : ℝ) • scalarTile k D) ≤
      ∑ d ∈ hD.toFinset, volume (d +ᵥ scalarTile k D) := by
    rw [k_smul_scalarTile hk hD.isBounded,
      show (⋃ d ∈ D, (d +ᵥ scalarTile k D)) = ⋃ d ∈ hD.toFinset, (d +ᵥ scalarTile k D) by
        ext x; simp]
    exact measure_biUnion_finset_le _ _
  rw [Measure.addHaar_smul, Module.finrank_fin_fun,
    abs_of_nonneg (pow_nonneg (Nat.cast_nonneg k) n)] at hle
  simp_rw [measure_vadd, Finset.sum_const, nsmul_eq_mul] at hle
  rw [← Set.ncard_coe_finset hD.toFinset, hD.coe_toFinset] at hle
  have hcast : ((k ^ n : ℕ) : ℝ≥0∞) * volume (scalarTile k D) ≤
      (D.ncard : ℝ≥0∞) * volume (scalarTile k D) := by
    simpa [Nat.cast_pow, ENNReal.ofReal_natCast] using hle
  have hcard_ge : k ^ n ≤ D.ncard := by
    exact_mod_cast (ENNReal.mul_le_mul_iff_left hvol_pos.ne' hK_lt.ne).mp hcast
  omega

/-- Linear maps commute with `Dynamics.scalarTile` on bounded digit sets:
$L(F(k I_n, D)) = F(k I_m, L(D))$. -/
theorem linearMap_image_scalarTile {n m k : ℕ} (hk : 2 ≤ k)
    (L : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)) {D : Set (Fin n → ℝ)} (hD : Bornology.IsBounded D) :
    L '' scalarTile k D = scalarTile k (L '' D) := by
  let Lc : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ) := L.toContinuousLinearMap
  have hL_map : ∀ ω : ℕ → Fin n → ℝ, (∀ i, ω i ∈ D) →
      L (∑' i : ℕ, ((k : ℝ)⁻¹ ^ (i + 1)) • ω i) =
        ∑' i : ℕ, ((k : ℝ)⁻¹ ^ (i + 1)) • L (ω i) := fun ω hω ↦ by
    rcases hD.exists_norm_le with ⟨M, hM⟩
    change Lc (∑' i : ℕ, ((k : ℝ)⁻¹ ^ (i + 1)) • ω i) = _
    rw [Lc.map_tsum (summable_smul_one_radixCoding_term hk (fun i ↦ hM (ω i) (hω i)))]
    exact tsum_congr fun i ↦ L.map_smul _ _
  ext y; simp only [mem_image, mem_scalarTile_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨ω, hω, rfl⟩, rfl⟩
    exact ⟨fun i ↦ L (ω i), fun i ↦ ⟨ω i, hω i, rfl⟩, (hL_map ω hω).symm⟩
  · rintro ⟨ω', hω', rfl⟩; choose ω hω hω_eq using hω'
    exact ⟨∑' i : ℕ, ((k : ℝ)⁻¹ ^ (i + 1)) • ω i, ⟨ω, hω, rfl⟩,
      by rw [hL_map ω hω]; exact tsum_congr fun i ↦ by rw [hω_eq i]⟩

/-- Translation covariance: for $k \ge 2$, $c \in \mathbb{R}^n$, and bounded
$D \subseteq \mathbb{R}^n$, $c + F(k I_n, D) = F(k I_n, (k - 1)c + D)$. -/
theorem vadd_image_scalarTile {k : ℕ} (hk : 2 ≤ k) (c : Fin n → ℝ) {D : Set (Fin n → ℝ)}
    (hD : Bornology.IsBounded D) :
    c +ᵥ scalarTile k D = scalarTile k (((k : ℝ) - 1) • c +ᵥ D) := by
  let T : Matrix (Fin n) (Fin n) ℝ := (k : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hk1 : (k : ℝ) - 1 ≠ 0 := natCast_sub_one_ne_zero hk
  have hT_sub : T - 1 = ((k : ℝ) - 1) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j; by_cases hij : i = j <;> simp [T, hij]
  have hT1_det : IsUnit (T - 1).det := by
    rw [hT_sub, det_smul, det_one, mul_one]; exact (Ne.isUnit hk1).pow (Fintype.card (Fin n))
  have hconst : ∑' i : ℕ, ((k : ℝ)⁻¹ ^ (i + 1)) • (((k : ℝ) - 1) • c) = c := by
    rw [← radixCodingMap_smul_one, radixCodingMap_const (isExpanding_nat_smul_one hk) hT1_det,
      hT_sub, smul_one_inv, smul_mulVec, one_mulVec, smul_smul, inv_mul_cancel₀ hk1, one_smul]
  have hsum_c : Summable (fun i : ℕ ↦ ((k : ℝ)⁻¹ ^ (i + 1)) • (((k : ℝ) - 1) • c)) :=
    summable_smul_one_radixCoding_term hk (M := ‖((k : ℝ) - 1) • c‖) (fun _ ↦ le_rfl)
  rcases hD.exists_norm_le with ⟨M, hM⟩
  ext y; simp only [mem_vadd_set, vadd_eq_add, mem_scalarTile_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨ω, hω, rfl⟩, rfl⟩
    refine ⟨fun i ↦ ((k : ℝ) - 1) • c + ω i, fun i ↦ ⟨ω i, hω i, rfl⟩, ?_⟩
    simp_rw [smul_add]; rw [Summable.tsum_add hsum_c
      (summable_smul_one_radixCoding_term hk (fun i ↦ hM (ω i) (hω i))), hconst]
  · rintro ⟨ω', hω', rfl⟩; choose ω hω hω_eq using hω'
    refine ⟨∑' i : ℕ, ((k : ℝ)⁻¹ ^ (i + 1)) • ω i, ⟨ω, hω, rfl⟩, ?_⟩
    rw [← hconst, ← Summable.tsum_add hsum_c
      (summable_smul_one_radixCoding_term hk (fun i ↦ hM (ω i) (hω i)))]
    exact tsum_congr fun i ↦ by rw [← smul_add, hω_eq i]

/-- Image of `Dynamics.scalarTile` under an affine equivalence
$e : \mathbb{R}^n \simeq \mathbb{R}^n$ applied to a bounded digit set $D$. -/
theorem scalarTile_affineEquiv_eq {k : ℕ} (hk : 2 ≤ k)
    (e : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)) {D : Set (Fin n → ℝ)} (hD : Bornology.IsBounded D) :
    scalarTile k (e '' D) = (((k : ℝ) - 1)⁻¹ • e 0) +ᵥ
      ((e.linear : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) '' scalarTile k D) := by
  let L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := e.linear
  have him : e '' D = ((k : ℝ) - 1) • (((k : ℝ) - 1)⁻¹ • e 0) +ᵥ (L '' D) := by
    rw [smul_smul, mul_inv_cancel₀ (natCast_sub_one_ne_zero hk), one_smul]
    ext y; simp only [mem_image, mem_vadd_set, vadd_eq_add]; refine ⟨?_, ?_⟩
    · rintro ⟨x, hx, rfl⟩; refine ⟨L x, ⟨x, hx, rfl⟩, ?_⟩
      rw [add_comm]; simpa [L, vadd_eq_add] using (e.map_vadd 0 x).symm
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; refine ⟨x, hx, ?_⟩
      rw [add_comm]; simpa [L, vadd_eq_add] using e.map_vadd 0 x
  have hL_bdd : Bornology.IsBounded (L '' D) :=
    L.toContinuousLinearMap.lipschitzWith.isBounded_image hD
  rw [him, ← vadd_image_scalarTile hk _ hL_bdd, ← linearMap_image_scalarTile hk L hD]

/-- Positivity of volume for `Dynamics.scalarTile k D` ($k \ge 2$, $D$ bounded) is invariant under
applying any affine equivalence $e$ to $D$. -/
theorem volume_scalarTile_affineEquiv_pos_iff {k : ℕ} (hk : 2 ≤ k)
    (e : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)) {D : Set (Fin n → ℝ)} (hD : Bornology.IsBounded D) :
    0 < volume (scalarTile k (e '' D)) ↔ 0 < volume (scalarTile k D) := by
  rw [scalarTile_affineEquiv_eq hk e hD, measure_vadd, Measure.addHaar_image_linearMap]
  have hdet_pos : 0 < ENNReal.ofReal
      |LinearMap.det (e.linear : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))| :=
    ENNReal.ofReal_pos.mpr (abs_pos.mpr (LinearEquiv.isUnit_det' e.linear).ne_zero)
  exact ENNReal.mul_pos_iff.trans ⟨fun h ↦ h.2, fun h ↦ ⟨hdet_pos, h⟩⟩

/-- Zero volume for `Dynamics.scalarTile k D` ($k \ge 2$, $D$ bounded) is invariant under applying
any affine equivalence $e$ to $D$. -/
theorem scalarTile_affineEquiv_volume_eq_zero_iff {k : ℕ} (hk : 2 ≤ k)
    (e : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)) {D : Set (Fin n → ℝ)} (hD : Bornology.IsBounded D) :
    volume (scalarTile k (e '' D)) = 0 ↔ volume (scalarTile k D) = 0 := by
  rw [← pos_iff_ne_zero.not_left, ← pos_iff_ne_zero.not_left]
  exact (volume_scalarTile_affineEquiv_pos_iff hk e hD).not

end ScalarTile

section RadixExpansion

open MeasureTheory Set Matrix
open scoped Pointwise

variable {n : ℕ}

private lemma fintype_card_eq_ncard {α : Type*} {s : Set α} [Fintype s] :
    Fintype.card s = s.ncard := by
  rw [← Set.toFinset_card, ← Set.ncard_coe_finset s.toFinset, Set.coe_toFinset]

/-- Base-$k$ radix expansion evaluation $\sum_{j = 0}^{t - 1} k^j d_j \in \mathbb{R}^n$. -/
def radixExpansionEval {n t : ℕ} (k : ℕ) (d : Fin t → Fin n → ℝ) : Fin n → ℝ :=
  ∑ j : Fin t, ((k : ℝ) ^ (j : ℕ)) • d j

lemma radixExpansionEval_def {t : ℕ} (k : ℕ) (d : Fin t → Fin n → ℝ) :
    radixExpansionEval k d = ∑ j : Fin t, ((k : ℝ) ^ (j : ℕ)) • d j := rfl

@[simp, grind =] lemma radixExpansionEval_zero (k : ℕ) (d : Fin 0 → Fin n → ℝ) :
    radixExpansionEval k d = 0 := by simp [radixExpansionEval]

/-- Prepending a digit `a` satisfies
`radixExpansionEval k (Fin.cons a d) = (k : ℝ) • radixExpansionEval k d + a`. -/
lemma radixExpansionEval_succ_cons {t : ℕ} (k : ℕ) (a : Fin n → ℝ) (d : Fin t → Fin n → ℝ) :
    radixExpansionEval k (Fin.cons a d) = (k : ℝ) • radixExpansionEval k d + a := by
  rw [radixExpansionEval, Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_smul, Fin.cons_zero,
    radixExpansionEval, Finset.smul_sum, add_comm]
  exact congrArg (· + a) (Finset.sum_congr rfl fun j _ ↦ by
    rw [Fin.cons_succ, Fin.val_succ, pow_succ', mul_smul])

/-- Appending a digit `a` satisfies
`radixExpansionEval k (Fin.snoc d a) = radixExpansionEval k d + ((k : ℝ) ^ t) • a`. -/
lemma radixExpansionEval_succ_snoc {t : ℕ} (k : ℕ) (d : Fin t → Fin n → ℝ) (a : Fin n → ℝ) :
    radixExpansionEval k (Fin.snoc d a) = radixExpansionEval k d + ((k : ℝ) ^ t) • a := by
  rw [radixExpansionEval, Fin.sum_univ_castSucc, Fin.val_last, Fin.snoc_last, radixExpansionEval]
  exact congrArg (· + _) (Finset.sum_congr rfl fun j _ ↦ by
    rw [Fin.snoc_castSucc, Fin.val_castSucc])

/-- Linear maps commute with `Dynamics.radixExpansionEval`. -/
lemma map_radixExpansionEval {n m t : ℕ} (k : ℕ) (L : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (d : Fin t → Fin n → ℝ) :
    L (radixExpansionEval k d) = radixExpansionEval k (fun j ↦ L (d j)) := by
  simp only [radixExpansionEval, map_sum, map_smul]

/-- The level-$t$ radix expansion set $\mathcal{E}(k, D, t) \subseteq \mathbb{R}^n$. -/
def radixExpansionSet (k : ℕ) (D : Set (Fin n → ℝ)) : ℕ → Set (Fin n → ℝ)
  | 0 => {0}
  | t + 1 => {x | ∃ y ∈ radixExpansionSet k D t, ∃ d ∈ D, x = (k : ℝ) • y + d}

@[simp] lemma radixExpansionSet_zero (k : ℕ) (D : Set (Fin n → ℝ)) :
    radixExpansionSet k D 0 = {0} := rfl

lemma mem_radixExpansionSet_succ {k t : ℕ} {D : Set (Fin n → ℝ)} {x : Fin n → ℝ} :
    x ∈ radixExpansionSet k D (t + 1) ↔
      ∃ y ∈ radixExpansionSet k D t, ∃ d ∈ D, x = (k : ℝ) • y + d := Iff.rfl

/-- Explicit sum characterization of `Dynamics.radixExpansionSet`. -/
lemma mem_radixExpansionSet_iff {k t : ℕ} {D : Set (Fin n → ℝ)} {x : Fin n → ℝ} :
    x ∈ radixExpansionSet k D t ↔
      ∃ d : Fin t → Fin n → ℝ, (∀ j, d j ∈ D) ∧ radixExpansionEval k d = x := by
  induction t generalizing x with
  | zero =>
    rw [radixExpansionSet_zero, mem_singleton_iff]
    exact ⟨fun hx ↦ ⟨Fin.elim0, fun j ↦ Fin.elim0 j, by rw [radixExpansionEval_zero, hx]⟩,
      fun ⟨_, _, hd⟩ ↦ by rw [← hd, radixExpansionEval_zero]⟩
  | succ t ih =>
    rw [mem_radixExpansionSet_succ]; refine ⟨?_, ?_⟩
    · rintro ⟨y, hy, a, ha, rfl⟩; rcases (ih (x := y)).mp hy with ⟨d, hd, rfl⟩
      exact ⟨Fin.cons a d, Fin.cases ha hd, radixExpansionEval_succ_cons k a d⟩
    · rintro ⟨d, hd, rfl⟩
      exact ⟨radixExpansionEval k (Fin.tail d), ih.mpr ⟨Fin.tail d, fun j ↦ hd j.succ, rfl⟩,
        d 0, hd 0, by rw [← radixExpansionEval_succ_cons, Fin.cons_self_tail]⟩

/-- If $0 \in D$, then $t \mapsto \mathcal{E}(k, D, t)$ is monotone. -/
lemma radixExpansionSet_mono_of_zero_mem {k : ℕ} {D : Set (Fin n → ℝ)}
    (h0 : (0 : Fin n → ℝ) ∈ D) : Monotone (radixExpansionSet k D) :=
  monotone_nat_of_le_succ fun _ _ hx ↦ by
    rcases mem_radixExpansionSet_iff.mp hx with ⟨d, hd, rfl⟩
    refine mem_radixExpansionSet_iff.mpr
      ⟨Fin.snoc d 0, fun j ↦ ?_, by simp [radixExpansionEval_succ_snoc]⟩
    induction j using Fin.lastCases with | cast j => simp [hd j] | last => simp [h0]

/-- Linear maps preserve `Dynamics.radixExpansionSet`. -/
lemma linearMap_image_radixExpansionSet {n m : ℕ} (k t : ℕ)
    (L : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (D : Set (Fin n → ℝ)) :
    L '' radixExpansionSet k D t = radixExpansionSet k (L '' D) t := by
  ext y; simp only [mem_image, mem_radixExpansionSet_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨d, hd, rfl⟩, rfl⟩
    exact ⟨fun j ↦ L (d j), fun j ↦ ⟨d j, hd j, rfl⟩, (map_radixExpansionEval k L d).symm⟩
  · rintro ⟨d', hd', rfl⟩; choose d hd hd_eq using hd'
    exact ⟨radixExpansionEval k d, ⟨d, hd, rfl⟩,
      by rw [map_radixExpansionEval]; exact congrArg (radixExpansionEval k) (funext hd_eq)⟩

/-- If $D \subseteq \mathbb{R}^n$ is finite, then `Dynamics.radixExpansionSet k D t` is finite. -/
lemma finite_radixExpansionSet {k t : ℕ} {D : Set (Fin n → ℝ)} (hD : D.Finite) :
    (radixExpansionSet k D t).Finite := by
  have : Finite D := hD
  refine (finite_range
    (fun d : Fin t → D ↦ radixExpansionEval k (fun j ↦ (d j : Fin n → ℝ)))).subset ?_
  rintro x hx; rcases mem_radixExpansionSet_iff.mp hx with ⟨d, hd, rfl⟩
  exact ⟨fun j ↦ ⟨d j, hd j⟩, rfl⟩

/-- Cardinality bound $|\mathcal{E}(k, D, t)| \le |D|^t$ for finite $D \subseteq \mathbb{R}^n$. -/
lemma ncard_radixExpansionSet_le {k t : ℕ} {D : Set (Fin n → ℝ)} (hD : D.Finite) :
    (radixExpansionSet k D t).ncard ≤ D.ncard ^ t := by
  have : Fintype D := hD.fintype
  let e : (Fin t → D) → Fin n → ℝ := fun d ↦ radixExpansionEval k (fun j ↦ (d j : Fin n → ℝ))
  have hsub : radixExpansionSet k D t ⊆ range e := fun x hx ↦ by
    rcases mem_radixExpansionSet_iff.mp hx with ⟨d, hd, rfl⟩; exact ⟨fun j ↦ ⟨d j, hd j⟩, rfl⟩
  calc (radixExpansionSet k D t).ncard ≤ (range e).ncard := ncard_le_ncard hsub (finite_range _)
    _ = (e '' univ).ncard := by rw [image_univ]
    _ ≤ (univ : Set (Fin t → D)).ncard := ncard_image_le
    _ = D.ncard ^ t := by rw [ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun,
        Fintype.card_fin, fintype_card_eq_ncard]

/-- If $D$ is an integral vector set, then `Dynamics.radixExpansionSet k D t` is an integral
vector set. -/
lemma isIntegralVectorSet_radixExpansionSet {k t : ℕ} {D : Set (Fin n → ℝ)}
    (hD : IsIntegralVectorSet D) : IsIntegralVectorSet (radixExpansionSet k D t) := by
  rw [isIntegralVectorSet_iff]; intro x hx i
  rcases mem_radixExpansionSet_iff.mp hx with ⟨d, hd, rfl⟩
  choose m hm using fun j : Fin t ↦ (isIntegralVectorSet_iff.mp hD) (d j) (hd j) i
  refine ⟨∑ j : Fin t, ((k : ℤ) ^ (j : ℕ)) * m j, ?_⟩
  rw [radixExpansionEval, Finset.sum_apply, Int.cast_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [Pi.smul_apply, smul_eq_mul, hm j, Int.cast_mul, Int.cast_pow, Int.cast_natCast]

/-- Level-$t$ scaling law: for $k \ge 2$, bounded $D \subseteq \mathbb{R}^n$, and
$t \in \mathbb{N}$, $k^t F(k I_n, D) = \bigcup_{x \in \mathcal{E}(k, D, t)} (x + F(k I_n, D))$. -/
theorem k_pow_smul_scalarTile {k : ℕ} (hk : 2 ≤ k) {D : Set (Fin n → ℝ)}
    (hD : Bornology.IsBounded D) (t : ℕ) :
    ((k ^ t : ℕ) : ℝ) • scalarTile k D = ⋃ x ∈ radixExpansionSet k D t, (x +ᵥ scalarTile k D) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', Nat.cast_mul, mul_smul, ih]
    ext y; simp only [mem_smul_set, mem_iUnion, mem_vadd_set, vadd_eq_add, exists_prop,
      mem_radixExpansionSet_succ]; refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨z, hz, u, hu, rfl⟩, rfl⟩
      have hku : (k : ℝ) • u ∈ (k : ℝ) • scalarTile k D := ⟨u, hu, rfl⟩
      rw [k_smul_scalarTile hk hD, mem_iUnion₂] at hku
      rcases hku with ⟨d, hd, v, hv, hv_eq⟩; dsimp at hv_eq
      exact ⟨(k : ℝ) • z + d, ⟨z, hz, d, hd, rfl⟩, v, hv, by rw [smul_add, ← hv_eq, add_assoc]⟩
    · rintro ⟨_, ⟨z, hz, d, hd, rfl⟩, v, hv, rfl⟩
      have hdv : d + v ∈ (k : ℝ) • scalarTile k D := by
        rw [k_smul_scalarTile hk hD]; exact mem_biUnion hd ⟨v, hv, rfl⟩
      rcases mem_smul_set.mp hdv with ⟨u, hu, hu_eq⟩
      exact ⟨z + u, ⟨z, hz, u, hu, rfl⟩, by rw [smul_add, hu_eq, add_assoc]⟩

/-- The total radix expansion set $\mathcal{E}(k, D) := \bigcup_{t \ge 1} \mathcal{E}(k, D, t)$. -/
def totalRadixExpansionSet (k : ℕ) (D : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  ⋃ t ≥ 1, radixExpansionSet k D t

lemma totalRadixExpansionSet_def (k : ℕ) (D : Set (Fin n → ℝ)) :
    totalRadixExpansionSet k D = ⋃ t ≥ 1, radixExpansionSet k D t := rfl

lemma mem_totalRadixExpansionSet_iff {k : ℕ} {D : Set (Fin n → ℝ)} {x : Fin n → ℝ} :
    x ∈ totalRadixExpansionSet k D ↔ ∃ t ≥ 1, x ∈ radixExpansionSet k D t := by
  simp [totalRadixExpansionSet]

/-- For $t \ge 1$, `Dynamics.radixExpansionSet k D t ⊆ Dynamics.totalRadixExpansionSet k D`. -/
lemma radixExpansionSet_subset_totalRadixExpansionSet {k t : ℕ} (ht : 1 ≤ t)
    (D : Set (Fin n → ℝ)) : radixExpansionSet k D t ⊆ totalRadixExpansionSet k D := fun _ hx ↦
  mem_totalRadixExpansionSet_iff.mpr ⟨t, ht, hx⟩

/-- Linear maps preserve `Dynamics.totalRadixExpansionSet`. -/
lemma linearMap_image_totalRadixExpansionSet {n m : ℕ} (k : ℕ)
    (L : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (D : Set (Fin n → ℝ)) :
    L '' totalRadixExpansionSet k D = totalRadixExpansionSet k (L '' D) := by
  ext y; simp only [mem_image, mem_totalRadixExpansionSet_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨x, ⟨t, ht, hx⟩, rfl⟩
    exact ⟨t, ht, linearMap_image_radixExpansionSet k t L D ▸ ⟨x, hx, rfl⟩⟩
  · rintro ⟨t, ht, hy⟩; rw [← linearMap_image_radixExpansionSet k t L D] at hy
    rcases hy with ⟨x, hx, rfl⟩; exact ⟨x, ⟨t, ht, hx⟩, rfl⟩

/-- If $D$ is an integral vector set, then `Dynamics.totalRadixExpansionSet k D` is an integral
vector set. -/
lemma isIntegralVectorSet_totalRadixExpansionSet {k : ℕ} {D : Set (Fin n → ℝ)}
    (hD : IsIntegralVectorSet D) : IsIntegralVectorSet (totalRadixExpansionSet k D) := by
  rw [isIntegralVectorSet_iff]; intro x hx
  rcases mem_totalRadixExpansionSet_iff.mp hx with ⟨t, _, hxt⟩
  exact isIntegralVectorSet_iff.mp (isIntegralVectorSet_radixExpansionSet hD) x hxt

/-- The differenced digit set $D - D := \{x - y \mid x, y \in D\} \subseteq \mathbb{R}^n$. -/
def differencedDigitSet (D : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {z | ∃ x ∈ D, ∃ y ∈ D, z = x - y}

lemma differencedDigitSet_def (D : Set (Fin n → ℝ)) :
    differencedDigitSet D = {z | ∃ x ∈ D, ∃ y ∈ D, z = x - y} := rfl

lemma mem_differencedDigitSet_iff {D : Set (Fin n → ℝ)} {z : Fin n → ℝ} :
    z ∈ differencedDigitSet D ↔ ∃ x ∈ D, ∃ y ∈ D, z = x - y := Iff.rfl

/-- If $D$ is nonempty, then $0 \in D - D$. -/
lemma zero_mem_differencedDigitSet {D : Set (Fin n → ℝ)} (hD : D.Nonempty) :
    (0 : Fin n → ℝ) ∈ differencedDigitSet D :=
  let ⟨x, hx⟩ := hD; ⟨x, hx, x, hx, (sub_self x).symm⟩

/-- Linear maps preserve `Dynamics.differencedDigitSet`. -/
lemma linearMap_image_differencedDigitSet {n m : ℕ} (L : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (D : Set (Fin n → ℝ)) : L '' differencedDigitSet D = differencedDigitSet (L '' D) := by
  ext z; simp only [mem_image, mem_differencedDigitSet_iff]
  exact ⟨fun ⟨_, ⟨x, hx, y, hy, rfl⟩, h⟩ ↦ ⟨L x, ⟨x, hx, rfl⟩, L y, ⟨y, hy, rfl⟩,
      by rw [← h, L.map_sub]⟩,
    fun ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, h⟩ ↦ ⟨x - y, ⟨x, hx, y, hy, rfl⟩,
      by rw [h, L.map_sub]⟩⟩

/-- If $D$ is an integral vector set, then $D - D$ is an integral vector set. -/
lemma isIntegralVectorSet_differencedDigitSet {D : Set (Fin n → ℝ)}
    (hD : IsIntegralVectorSet D) : IsIntegralVectorSet (differencedDigitSet D) := by
  rw [isIntegralVectorSet_iff]; rintro _ ⟨x, hx, y, hy, rfl⟩ i
  rcases (isIntegralVectorSet_iff.mp hD) x hx i with ⟨mx, hmx⟩
  rcases (isIntegralVectorSet_iff.mp hD) y hy i with ⟨my, hmy⟩
  exact ⟨mx - my, by simp [hmx, hmy]⟩

/-- Elements of $\mathcal{E}(k, D - D, t)$ are precisely differences of two elements of
$\mathcal{E}(k, D, t)$. -/
lemma mem_radixExpansionSet_differencedDigitSet_iff {k t : ℕ} {D : Set (Fin n → ℝ)}
    {z : Fin n → ℝ} :
    z ∈ radixExpansionSet k (differencedDigitSet D) t ↔
      ∃ x ∈ radixExpansionSet k D t, ∃ y ∈ radixExpansionSet k D t, z = x - y := by
  simp only [mem_radixExpansionSet_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨d, hd, rfl⟩
    choose a ha b hb h_eq using fun j : Fin t ↦ mem_differencedDigitSet_iff.mp (hd j)
    refine ⟨radixExpansionEval k a, ⟨a, ha, rfl⟩, radixExpansionEval k b, ⟨b, hb, rfl⟩, ?_⟩
    simp only [radixExpansionEval, ← Finset.sum_sub_distrib, ← smul_sub]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [h_eq j]
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    refine ⟨fun j ↦ a j - b j, fun j ↦ ⟨a j, ha j, b j, hb j, rfl⟩, ?_⟩
    simp only [radixExpansionEval, ← Finset.sum_sub_distrib, ← smul_sub]

/-- Non-injectivity of length-$t$ radix evaluation over $D$ is equivalent to the existence of a
nonzero tuple in $(D - D)^t$ evaluating to $0$. -/
theorem noninj_radixExpansion_iff_zero_mem_differenced (k t : ℕ) (D : Set (Fin n → ℝ)) :
    ¬ Function.Injective
        (fun d : Fin t → D ↦ radixExpansionEval k (fun j ↦ (d j : Fin n → ℝ))) ↔
      ∃ d : Fin t → Fin n → ℝ,
        (∀ j, d j ∈ differencedDigitSet D) ∧ (∃ j, d j ≠ 0) ∧ radixExpansionEval k d = 0 := by
  refine ⟨?_, ?_⟩
  · intro hninj; rw [Function.Injective] at hninj; push Not at hninj
    rcases hninj with ⟨a, b, heq, hab⟩
    have hne : ∃ j : Fin t, (a j : Fin n → ℝ) ≠ (b j : Fin n → ℝ) := by
      by_contra h; push Not at h; exact hab (funext fun j ↦ Subtype.ext (h j))
    rcases hne with ⟨j₀, hj₀⟩
    refine ⟨fun j ↦ (a j : Fin n → ℝ) - (b j : Fin n → ℝ),
      fun j ↦ ⟨a j, (a j).2, b j, (b j).2, rfl⟩, ⟨j₀, sub_ne_zero.mpr hj₀⟩, ?_⟩
    simp only [radixExpansionEval, smul_sub, Finset.sum_sub_distrib]; exact sub_eq_zero.mpr heq
  · rintro ⟨d, hd, ⟨j₀, hj₀⟩, hzero⟩ hinj
    choose a ha b hb h_eq using fun j ↦ mem_differencedDigitSet_iff.mp (hd j)
    let a' : Fin t → D := fun j ↦ ⟨a j, ha j⟩; let b' : Fin t → D := fun j ↦ ⟨b j, hb j⟩
    have heval : radixExpansionEval k (fun j ↦ (a' j : Fin n → ℝ)) =
        radixExpansionEval k (fun j ↦ (b' j : Fin n → ℝ)) := by
      rw [← sub_eq_zero]; simp only [radixExpansionEval, ← Finset.sum_sub_distrib, ← smul_sub]
      exact (Finset.sum_congr rfl fun j _ ↦ by
        change ((k : ℝ) ^ (j : ℕ)) • (a j - b j) = _; rw [← h_eq j]).trans hzero
    have hj_eq : a j₀ = b j₀ := congrArg (fun f : Fin t → D ↦ (f j₀ : Fin n → ℝ)) (hinj heval)
    exact hj₀ (by rw [h_eq j₀, hj_eq, sub_self])

end RadixExpansion

section UniformlyDiscrete

open Set

/-- A subset $S$ of a pseudometric space is *uniformly discrete* if there exists $\delta > 0$
such that every two distinct points of $S$ lie at distance strictly greater than $\delta$. -/
def IsUniformlyDiscrete {α : Type*} [PseudoMetricSpace α] (S : Set α) : Prop :=
  ∃ δ > 0, ∀ x ∈ S, ∀ x' ∈ S, x = x' ∨ δ < dist x x'

lemma isUniformlyDiscrete_def {α : Type*} [PseudoMetricSpace α] (S : Set α) :
    IsUniformlyDiscrete S = (∃ δ > 0, ∀ x ∈ S, ∀ x' ∈ S, x = x' ∨ δ < dist x x') := rfl

lemma isUniformlyDiscrete_iff {α : Type*} [PseudoMetricSpace α] {S : Set α} :
    IsUniformlyDiscrete S ↔ ∃ δ > 0, ∀ x ∈ S, ∀ x' ∈ S, x = x' ∨ δ < dist x x' := Iff.rfl

/-- Uniform discreteness is downward-closed under set inclusion. -/
lemma IsUniformlyDiscrete.mono {α : Type*} [PseudoMetricSpace α] {S T : Set α}
    (hST : S ⊆ T) (hT : IsUniformlyDiscrete T) : IsUniformlyDiscrete S :=
  let ⟨δ, hδ, hsep⟩ := hT; ⟨δ, hδ, fun x hx x' hx' ↦ hsep x (hST hx) x' (hST hx')⟩

/-- Linear equivalences between finite-dimensional Euclidean coordinate spaces preserve
`Dynamics.IsUniformlyDiscrete`. -/
theorem IsUniformlyDiscrete.image_linearEquiv {n m : ℕ}
    (e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin m → ℝ)) {S : Set (Fin n → ℝ)} (hS : IsUniformlyDiscrete S) :
    IsUniformlyDiscrete (e '' S) := by
  rcases hS with ⟨δ, hδ, hsep⟩
  let f : (Fin m → ℝ) →L[ℝ] (Fin n → ℝ) :=
    (e.symm : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)).toContinuousLinearMap
  let C : ℝ := max ‖f‖ 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨δ / C, div_pos hδ hC, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
  rcases hsep x hx x' hx' with rfl | hdist
  · exact Or.inl rfl
  · refine Or.inr ?_; rw [div_lt_iff₀ hC]
    have hnorm : dist x x' ≤ C * dist (e x) (e x') := by
      rw [dist_eq_norm, dist_eq_norm]
      calc ‖x - x'‖ = ‖f (e x - e x')‖ := by congr 1; simp [f, ← map_sub]
        _ ≤ ‖f‖ * ‖e x - e x'‖ := f.le_opNorm _
        _ ≤ C * ‖e x - e x'‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    linarith

/-- Every integral vector set $S \subseteq \mathbb{R}^n$ is uniformly discrete. -/
theorem isUniformlyDiscrete_of_isIntegralVectorSet {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : IsIntegralVectorSet S) : IsUniformlyDiscrete S := by
  refine ⟨1 / 2, by norm_num, fun x hx x' hx' ↦ ?_⟩
  rcases eq_or_ne x x' with rfl | hne
  · exact Or.inl rfl
  · refine Or.inr ?_
    have hi : ∃ i : Fin n, x i ≠ x' i := by by_contra h; push Not at h; exact hne (funext h)
    rcases hi with ⟨i, hi⟩
    rcases (isIntegralVectorSet_iff.mp hS) x hx i with ⟨mx, hmx⟩
    rcases (isIntegralVectorSet_iff.mp hS) x' hx' i with ⟨mx', hmx'⟩
    have habs : (1 : ℝ) ≤ |x i - x' i| := by
      rw [hmx, hmx', ← Int.cast_sub, ← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr fun h ↦ hi (by rw [hmx, hmx', h]))
    have hle : |x i - x' i| ≤ dist x x' := by
      rw [dist_eq_norm]; simpa using norm_le_pi_norm (x - x') i
    linarith

/-- When $0 \in D$, failure of `Dynamics.IsUniformlyDiscrete (Dynamics.totalRadixExpansionSet k D)`
is equivalent to the existence of arbitrarily small nonzero elements in
`Dynamics.totalRadixExpansionSet k (Dynamics.differencedDigitSet D)`. -/
theorem not_isUniformlyDiscrete_totalRadixExpansionSet_iff {n k : ℕ} {D : Set (Fin n → ℝ)}
    (h0 : (0 : Fin n → ℝ) ∈ D) :
    ¬ IsUniformlyDiscrete (totalRadixExpansionSet k D) ↔
      ∀ δ > 0, ∃ z ∈ totalRadixExpansionSet k (differencedDigitSet D), z ≠ 0 ∧ ‖z‖ ≤ δ := by
  refine ⟨fun hnot δ hδ ↦ ?_, fun hsmall hud ↦ ?_⟩
  · rw [isUniformlyDiscrete_iff] at hnot; push Not at hnot
    rcases hnot δ hδ with ⟨x, hx, x', hx', hne, hdist⟩
    rcases mem_totalRadixExpansionSet_iff.mp hx with ⟨t₁, ht₁, hx₁⟩
    rcases mem_totalRadixExpansionSet_iff.mp hx' with ⟨t₂, _, hx₂⟩
    refine ⟨x - x', mem_totalRadixExpansionSet_iff.mpr
      ⟨max t₁ t₂, le_trans ht₁ (le_max_left _ _),
        mem_radixExpansionSet_differencedDigitSet_iff.mpr
          ⟨x, radixExpansionSet_mono_of_zero_mem h0 (le_max_left _ _) hx₁,
           x', radixExpansionSet_mono_of_zero_mem h0 (le_max_right _ _) hx₂, rfl⟩⟩,
      sub_ne_zero.mpr hne, by simpa [dist_eq_norm] using hdist⟩
  · rcases hud with ⟨δ, hδ, hsep⟩
    rcases hsmall δ hδ with ⟨z, hz, hz_ne, hz_norm⟩
    rcases mem_totalRadixExpansionSet_iff.mp hz with ⟨t, ht, hzt⟩
    rcases mem_radixExpansionSet_differencedDigitSet_iff.mp hzt with ⟨x, hx, x', hx', rfl⟩
    rcases hsep x (radixExpansionSet_subset_totalRadixExpansionSet ht D hx)
        x' (radixExpansionSet_subset_totalRadixExpansionSet ht D hx') with heq | hdist
    · exact hz_ne (sub_eq_zero.mpr heq)
    · rw [dist_eq_norm] at hdist; linarith

end UniformlyDiscrete

section LagariasWangScalarTile

open MeasureTheory Metric Set Filter Matrix
open scoped Pointwise ENNReal Topology

private lemma finite_of_ncard_eq_pow {n k : ℕ} (hk : 2 ≤ k) {D : Set (Fin n → ℝ)}
    (hcard : D.ncard = k ^ n) : D.Finite :=
  finite_of_ncard_ne_zero (hcard ▸ pow_ne_zero n (by omega))

private lemma radixExpansionSet_card_eq {n k t : ℕ} {D : Set (Fin n → ℝ)} (hD : D.Finite)
    (hcard : D.ncard = k ^ n)
    (hinj : Function.Injective
      (fun d : Fin t → D ↦ radixExpansionEval k (fun j ↦ (d j : Fin n → ℝ)))) :
    (finite_radixExpansionSet (k := k) (t := t) hD).toFinset.card = (k ^ t) ^ n := by
  have : Fintype D := hD.fintype
  have hcard_D : Fintype.card D = k ^ n := by
    rw [← Set.toFinset_card, ← Set.ncard_coe_finset D.toFinset, Set.coe_toFinset, hcard]
  have hrange : radixExpansionSet k D t =
      range (fun d : Fin t → D ↦ radixExpansionEval k (fun j ↦ (d j : Fin n → ℝ))) := by
    ext z; simp only [mem_radixExpansionSet_iff, mem_range]
    exact ⟨fun ⟨d, hd, hdz⟩ ↦ ⟨fun j ↦ ⟨d j, hd j⟩, hdz⟩,
      fun ⟨d, hdz⟩ ↦ ⟨fun j ↦ (d j : Fin n → ℝ), fun j ↦ (d j).2, hdz⟩⟩
  rw [← Set.ncard_coe_finset (finite_radixExpansionSet hD).toFinset,
    (finite_radixExpansionSet hD).coe_toFinset, hrange, Set.ncard_range_of_injective hinj,
    Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, hcard_D,
    ← pow_mul, ← pow_mul, mul_comm t n]

private lemma ball_disjoint_of_isUniformlyDiscrete {n : ℕ} {S : Set (Fin n → ℝ)}
    {δ : ℝ} (hsep : ∀ x ∈ S, ∀ x' ∈ S, x = x' ∨ δ < dist x x') :
    S.PairwiseDisjoint (fun x ↦ ball x (δ / 2)) := fun x hx x' hx' hne ↦ by
  rcases hsep x hx x' hx' with rfl | hlt
  · exact absurd rfl hne
  · exact Metric.ball_disjoint_ball (by linarith)

private lemma exists_density_one_point {n : ℕ} {S : Set (Fin n → ℝ)} (hS : MeasurableSet S)
    (hpos : 0 < volume S) (hlt : volume S < ⊤) :
    ∃ x ∈ S, Tendsto
      (fun r ↦ ⨍⁻ y in ball x r, S.indicator (1 : (Fin n → ℝ) → ℝ≥0∞) y ∂volume)
      (𝓝[>] 0) (𝓝 1) := by
  have hae := Measure.ae_tendsto_setLAverage_ball (volume : Measure (Fin n → ℝ))
    (f := S.indicator (1 : (Fin n → ℝ) → ℝ≥0∞))
    (measurable_const.indicator hS).aemeasurable (by rw [lintegral_indicator_one hS]; exact hlt.ne)
  by_contra hnot; push Not at hnot
  have hnull : volume S = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) hae
    intro htend; exact hnot x hx (by simpa [hx] using htend)
  exact hpos.ne' hnull

private lemma setLAverage_indicator_one_eq_div {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : MeasurableSet S) (x : Fin n → ℝ) (r : ℝ) :
    ⨍⁻ y in ball x r, S.indicator (1 : (Fin n → ℝ) → ℝ≥0∞) y ∂volume =
      volume (ball x r ∩ S) / volume (ball x r) := by
  rw [setLAverage_eq, setLIntegral_indicator hS]
  simp only [Pi.one_apply, setLIntegral_one, inter_comm]

private lemma tendsto_pow_inv_mul_nhdsGT {k : ℕ} (hk : 2 ≤ k) {C : ℝ} (hC : 0 < C) :
    Tendsto (fun t : ℕ ↦ (k : ℝ)⁻¹ ^ t * C) atTop (𝓝[>] 0) := by
  have hk_gt : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun t ↦
    mul_pos (pow_pos (inv_pos.mpr hk_pos) t) hC⟩
  simpa [inv_pow] using (tendsto_pow_inv_atTop_zero hk_gt).mul_const C

private lemma strictly_mono_subseq_of_infinite {P : ℕ → Prop} (hinf : {t : ℕ | P t}.Infinite) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ j : ℕ, P (φ j) := by
  have hnext : ∀ N : ℕ, ∃ t : ℕ, N < t ∧ P t := fun N ↦
    let ⟨t, ht, hNt⟩ := hinf.exists_gt N; ⟨t, hNt, ht⟩
  choose next hnext_gt hnext_P using hnext
  let φ : ℕ → ℕ := Nat.rec (next 0) (fun _ prev ↦ next prev)
  exact ⟨φ, strictMono_nat_of_lt_succ fun j ↦ hnext_gt (φ j),
    fun j ↦ by cases j with | zero => exact hnext_P 0 | succ j => exact hnext_P (φ j)⟩

private lemma scalarTile_tfae_two_to_one {n k : ℕ} {D : Set (Fin n → ℝ)}
    (h0 : (0 : Fin n → ℝ) ∈ D)
    (h2 : scalarTile k D = closure (interior (scalarTile k D)) ∧
      volume (frontier (scalarTile k D)) = 0) : (interior (scalarTile k D)).Nonempty := by
  by_contra hne; rw [Set.not_nonempty_iff_eq_empty] at hne
  have hmem : (0 : Fin n → ℝ) ∈ scalarTile k D :=
    mem_scalarTile_iff.mpr ⟨fun _ ↦ 0, fun _ ↦ h0, by simp⟩
  rw [h2.1, hne, closure_empty] at hmem; exact hmem

private lemma scalarTile_tfae_one_to_zero {n k : ℕ} {D : Set (Fin n → ℝ)}
    (h1 : (interior (scalarTile k D)).Nonempty) : 0 < volume (scalarTile k D) :=
  (isOpen_interior.measure_pos volume h1).trans_le (measure_mono interior_subset)

private lemma volume_inter_vadd_eq_zero_of_eq {n : ℕ} {K : Set (Fin n → ℝ)}
    (hK_meas : MeasurableSet K) (hK_lt : volume K < ⊤) {F : Finset (Fin n → ℝ)}
    (hvol : (F.card : ℝ≥0∞) * volume K = volume (⋃ y ∈ F, (y +ᵥ K)))
    {x x' : Fin n → ℝ} (hx : x ∈ F) (hx' : x' ∈ F) (hne : x ≠ x') :
    volume ((x +ᵥ K) ∩ (x' +ᵥ K)) = 0 := by
  let R : Set (Fin n → ℝ) := ⋃ y ∈ (F.erase x).erase x', (y +ᵥ K)
  have hUnion : (⋃ y ∈ F, (y +ᵥ K)) = (x +ᵥ K) ∪ (x' +ᵥ K) ∪ R := by
    ext z; simp only [mem_iUnion, mem_union, mem_vadd_set, Finset.mem_erase, R]
    refine ⟨fun ⟨y, hy, w, hw, h⟩ ↦ ?_, ?_⟩
    · by_cases hyx : y = x
      · exact Or.inl (Or.inl ⟨w, hw, hyx ▸ h⟩)
      · by_cases hyx' : y = x'
        · exact Or.inl (Or.inr ⟨w, hw, hyx' ▸ h⟩)
        · exact Or.inr ⟨y, ⟨hyx', hyx, hy⟩, w, hw, h⟩
    · rintro ((⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩) | ⟨y, ⟨_, _, hy⟩, w, hw, rfl⟩)
      · exact ⟨x, hx, w, hw, rfl⟩
      · exact ⟨x', hx', w, hw, rfl⟩
      · exact ⟨y, hy, w, hw, rfl⟩
  have hR_le : volume R ≤ (((F.erase x).erase x').card : ℝ≥0∞) * volume K := by
    refine (measure_biUnion_finset_le _ _).trans ?_
    simp_rw [measure_vadd, Finset.sum_const, nsmul_eq_mul]; exact le_rfl
  have hcard_er : ((F.erase x).erase x').card = F.card - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, hx'⟩),
      Finset.card_erase_of_mem hx, Nat.sub_sub]
  have hmeas' : MeasurableSet (x' +ᵥ K) :=
    (MeasurableEquiv.addLeft x').measurableSet_image.mpr hK_meas
  have hadd : volume ((x +ᵥ K) ∪ (x' +ᵥ K)) + volume ((x +ᵥ K) ∩ (x' +ᵥ K)) = 2 * volume K := by
    rw [measure_union_add_inter _ hmeas', measure_vadd, measure_vadd, two_mul]
  have hle_sum : (F.card : ℝ≥0∞) * volume K + volume ((x +ᵥ K) ∩ (x' +ᵥ K)) ≤
      (F.card : ℝ≥0∞) * volume K := calc
    (F.card : ℝ≥0∞) * volume K + volume ((x +ᵥ K) ∩ (x' +ᵥ K))
        = volume ((x +ᵥ K) ∪ (x' +ᵥ K) ∪ R) + volume ((x +ᵥ K) ∩ (x' +ᵥ K)) := by
          rw [← hUnion, hvol]
    _ ≤ (volume ((x +ᵥ K) ∪ (x' +ᵥ K)) + volume R) + volume ((x +ᵥ K) ∩ (x' +ᵥ K)) :=
        add_le_add (measure_union_le _ _) le_rfl
    _ = (volume ((x +ᵥ K) ∪ (x' +ᵥ K)) + volume ((x +ᵥ K) ∩ (x' +ᵥ K))) + volume R := by ac_rfl
    _ ≤ 2 * volume K + ((F.card - 2 : ℕ) : ℝ≥0∞) * volume K :=
        add_le_add hadd.le (hcard_er ▸ hR_le)
    _ = ((2 + (F.card - 2) : ℕ) : ℝ≥0∞) * volume K := by rw [Nat.cast_add, add_mul]; norm_num
    _ = (F.card : ℝ≥0∞) * volume K := by
        rw [Nat.add_sub_cancel' (Finset.one_lt_card.mpr ⟨x, hx, x', hx', hne⟩)]
  exact le_antisymm ((ENNReal.add_le_add_iff_left
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hK_lt.ne)).mp (by simpa using hle_sum)) bot_le

private lemma scalarTile_tfae_zero_to_three {n k : ℕ} (hk : 2 ≤ k) {D : Set (Fin n → ℝ)}
    (hcard : D.ncard = k ^ n) (h0 : (0 : Fin n → ℝ) ∈ D)
    (hvol : 0 < volume (scalarTile k D)) :
    (∀ t : ℕ, 1 ≤ t →
      Function.Injective
        (fun d : Fin t → D ↦ radixExpansionEval k (fun j ↦ (d j : Fin n → ℝ)))) ∧
      IsUniformlyDiscrete (totalRadixExpansionSet k D) := by
  have hD := finite_of_ncard_eq_pow hk hcard; have : Fintype D := hD.fintype
  have hK_comp := isCompact_scalarTile hk hD; have hK_lt : volume (scalarTile k D) < ⊤ :=
    hK_comp.measure_lt_top
  have hcard_D : Fintype.card D = k ^ n := by
    rw [← Set.toFinset_card, ← Set.ncard_coe_finset D.toFinset, Set.coe_toFinset, hcard]
  have hinj : ∀ t : ℕ, Function.Injective
      (fun d : Fin t → D ↦ radixExpansionEval k (fun j ↦ (d j : Fin n → ℝ))) := by
    intro t w₁ w₂ heq; by_contra hne
    let e : (Fin t → D) → Fin n → ℝ := fun d ↦ radixExpansionEval k (fun j ↦ (d j : Fin n → ℝ))
    have hunion : ((k ^ t : ℕ) : ℝ) • scalarTile k D =
        ⋃ w ∈ Finset.univ.erase w₂, (e w +ᵥ scalarTile k D) := by
      rw [k_pow_smul_scalarTile hk hD.isBounded t]
      ext z; simp only [mem_iUnion, Finset.mem_erase, mem_vadd_set, mem_radixExpansionSet_iff]
      refine ⟨?_, fun ⟨w, _, v, hv, h⟩ ↦
        ⟨e w, ⟨fun j ↦ (w j : Fin n → ℝ), fun j ↦ (w j).2, rfl⟩, v, hv, h⟩⟩
      rintro ⟨_, ⟨d, hd, rfl⟩, v, hv, rfl⟩; let d' : Fin t → D := fun j ↦ ⟨d j, hd j⟩
      by_cases hd' : d' = w₂
      · exact ⟨w₁, ⟨hne, Finset.mem_univ _⟩, v, hv,
          by simpa [e] using congrArg (· +ᵥ v) (heq.trans (congrArg e hd'.symm))⟩
      · exact ⟨d', ⟨hd', Finset.mem_univ _⟩, v, hv, rfl⟩
    have hle : volume (((k ^ t : ℕ) : ℝ) • scalarTile k D) ≤
        ∑ w ∈ Finset.univ.erase w₂, volume (e w +ᵥ scalarTile k D) :=
      hunion ▸ measure_biUnion_finset_le _ _
    rw [Measure.addHaar_smul, Module.finrank_fin_fun,
      abs_of_nonneg (pow_nonneg (Nat.cast_nonneg (k ^ t)) n)] at hle
    simp_rw [measure_vadd, Finset.sum_const, nsmul_eq_mul] at hle
    have hpow : (((k ^ t) ^ n : ℕ) : ℝ≥0∞) * volume (scalarTile k D) ≤
        ((Finset.univ.erase w₂).card : ℝ≥0∞) * volume (scalarTile k D) := by
      simpa [Nat.cast_pow, ENNReal.ofReal_natCast] using hle
    have hle_nat : (k ^ t) ^ n ≤ (Finset.univ.erase w₂).card := by
      exact_mod_cast (ENNReal.mul_le_mul_iff_left hvol.ne' hK_lt.ne).mp hpow
    have hcard_univ : Fintype.card (Fin t → D) = (k ^ t) ^ n := by
      rw [Fintype.card_fun, Fintype.card_fin, hcard_D, ← pow_mul, ← pow_mul, mul_comm t n]
    rw [Finset.card_erase_of_mem (Finset.mem_univ w₂), Finset.card_univ, hcard_univ] at hle_nat
    have : 0 < (k ^ t) ^ n := pow_pos (pow_pos (by omega) t) n; omega
  refine ⟨fun t _ ↦ hinj t, ?_⟩
  rcases Metric.eventually_nhds_iff_ball.mp (eventually_nhds_zero_measure_vadd_sdiff_lt hK_comp
      hK_comp.isClosed hvol.ne' (μ := volume)) with ⟨δ, hδ, hball⟩
  refine ⟨δ / 2, half_pos hδ, fun x hx x' hx' ↦ ?_⟩
  rcases eq_or_ne x x' with rfl | hne
  · exact Or.inl rfl
  · refine Or.inr ?_
    rcases mem_totalRadixExpansionSet_iff.mp hx with ⟨t₁, _, hx₁⟩
    rcases mem_totalRadixExpansionSet_iff.mp hx' with ⟨t₂, _, hx₂⟩
    let t := max t₁ t₂; have hEt_fin := finite_radixExpansionSet (k := k) (t := t) hD
    let F := hEt_fin.toFinset
    have hvol_F : (F.card : ℝ≥0∞) * volume (scalarTile k D) =
        volume (⋃ y ∈ F, (y +ᵥ scalarTile k D)) := by
      rw [show (⋃ y ∈ F, (y +ᵥ scalarTile k D)) = ((k ^ t : ℕ) : ℝ) • scalarTile k D by
          rw [k_pow_smul_scalarTile hk hD.isBounded t]; ext z; simp [F],
        Measure.addHaar_smul, Module.finrank_fin_fun,
        abs_of_nonneg (pow_nonneg (Nat.cast_nonneg (k ^ t)) n),
        radixExpansionSet_card_eq hD hcard (hinj t)]
      simp [Nat.cast_pow, ENNReal.ofReal_natCast]
    have hinter_zero := volume_inter_vadd_eq_zero_of_eq hK_comp.measurableSet hK_lt hvol_F
      (hEt_fin.mem_toFinset.mpr (radixExpansionSet_mono_of_zero_mem h0 (le_max_left t₁ t₂) hx₁))
      (hEt_fin.mem_toFinset.mpr (radixExpansionSet_mono_of_zero_mem h0 (le_max_right t₁ t₂) hx₂))
      hne
    have hinter_shift : volume (scalarTile k D ∩ ((x' - x) +ᵥ scalarTile k D)) = 0 := by
      rw [show scalarTile k D ∩ ((x' - x) +ᵥ scalarTile k D) =
          (-x) +ᵥ ((x +ᵥ scalarTile k D) ∩ (x' +ᵥ scalarTile k D)) by
        rw [vadd_set_inter, vadd_vadd, neg_add_cancel, zero_vadd, vadd_vadd, neg_add_eq_sub],
        measure_vadd, hinter_zero]
    by_contra hdist_le; push Not at hdist_le
    have hlt_vol := hball (x' - x) (by
      rw [mem_ball_zero_iff, ← dist_eq_norm, dist_comm]
      exact lt_of_le_of_lt hdist_le (half_lt_self hδ))
    have hsub_vol : volume ((x' - x) +ᵥ scalarTile k D) ≤
        volume (((x' - x) +ᵥ scalarTile k D) \ scalarTile k D) +
          volume (scalarTile k D ∩ ((x' - x) +ᵥ scalarTile k D)) :=
      (measure_mono fun z hz ↦ by
        by_cases hzK : z ∈ scalarTile k D
        · exact Or.inr ⟨hzK, hz⟩
        · exact Or.inl ⟨hz, hzK⟩).trans (measure_union_le _ _)
    rw [measure_vadd, hinter_shift, add_zero] at hsub_vol
    exact absurd hsub_vol (not_le_of_gt hlt_vol)

private lemma scalarTile_tfae_three_to_zero {n k : ℕ} (hk : 2 ≤ k) {D : Set (Fin n → ℝ)}
    (hcard : D.ncard = k ^ n) (h0 : (0 : Fin n → ℝ) ∈ D)
    (h3 : (∀ t : ℕ, 1 ≤ t →
      Function.Injective
        (fun d : Fin t → D ↦ radixExpansionEval k (fun j ↦ (d j : Fin n → ℝ)))) ∧
      IsUniformlyDiscrete (totalRadixExpansionSet k D)) :
    0 < volume (scalarTile k D) := by
  have hD := finite_of_ncard_eq_pow hk hcard; have hK_comp := isCompact_scalarTile hk hD
  have h0K : (0 : Fin n → ℝ) ∈ scalarTile k D := zero_mem_scalarTile h0
  rcases h3.2 with ⟨δ, hδ, hsep⟩
  let B : ℕ → Set (Fin n → ℝ) := fun t ↦
    scalarTile k D +ᵥ closedBall (0 : Fin n → ℝ) (δ / (2 * (k : ℝ) ^ (t + 1)))
  have hvol_le : ∀ t : ℕ, volume (ball (0 : Fin n → ℝ) (δ / 2)) ≤ volume (B t) := fun t ↦ by
    have hEt_fin := finite_radixExpansionSet (k := k) (t := t + 1) hD; let F := hEt_fin.toFinset
    have hsub_union : ⋃ e ∈ F, ball e (δ / 2) ⊆ ((k ^ (t + 1) : ℕ) : ℝ) • B t := by
      rintro y hy; rw [mem_iUnion₂] at hy; rcases hy with ⟨e, heF, hy_ball⟩
      have heK : e ∈ ((k ^ (t + 1) : ℕ) : ℝ) • scalarTile k D := by
        rw [k_pow_smul_scalarTile hk hD.isBounded (t + 1)]
        exact mem_biUnion (hEt_fin.mem_toFinset.mp heF) ⟨0, h0K, by simp⟩
      rcases mem_smul_set.mp heK with ⟨u, huK, rfl⟩
      let r : ℝ := ((k ^ (t + 1) : ℕ) : ℝ); have hr_pos : 0 < r := by positivity
      refine ⟨u + r⁻¹ • (y - r • u), ⟨u, huK, r⁻¹ • (y - r • u), ?_, rfl⟩, ?_⟩
      · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
        calc r⁻¹ * ‖y - r • u‖ ≤ r⁻¹ * (δ / 2) := mul_le_mul_of_nonneg_left
              (by simpa [r, dist_eq_norm] using hy_ball : ‖y - r • u‖ < δ / 2).le
              (inv_nonneg.mpr hr_pos.le)
          _ = δ / (2 * (k : ℝ) ^ (t + 1)) := by simp [r, div_eq_mul_inv]; ring
      · change r • (u + r⁻¹ • (y - r • u)) = y
        rw [smul_add, smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul, add_sub_cancel]
    have hdisj : (F : Set (Fin n → ℝ)).PairwiseDisjoint (fun e ↦ ball e (δ / 2)) :=
      ball_disjoint_of_isUniformlyDiscrete fun e₁ he₁ e₂ he₂ ↦
        hsep e₁ (radixExpansionSet_subset_totalRadixExpansionSet (by omega) D
          (hEt_fin.mem_toFinset.mp he₁)) e₂
          (radixExpansionSet_subset_totalRadixExpansionSet (by omega) D
            (hEt_fin.mem_toFinset.mp he₂))
    have hvol_lhs : volume (⋃ e ∈ F, ball e (δ / 2)) =
        (F.card : ℝ≥0∞) * volume (ball (0 : Fin n → ℝ) (δ / 2)) := by
      rw [measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_ball)]
      simp_rw [Measure.addHaar_ball_center, Finset.sum_const, nsmul_eq_mul]
    have hvol_cmp := measure_mono hsub_union (μ := volume)
    rw [hvol_lhs, radixExpansionSet_card_eq hD hcard (h3.1 (t + 1) (by omega)),
      Measure.addHaar_smul volume, Module.finrank_fin_fun,
      abs_of_nonneg (pow_nonneg (Nat.cast_nonneg (k ^ (t + 1))) n)] at hvol_cmp
    have hk0 : 0 < k := by omega
    exact (ENNReal.mul_le_mul_iff_right (by exact_mod_cast (pow_pos (pow_pos hk0 (t + 1)) n).ne')
      (ENNReal.natCast_ne_top _)).mp
      (by simpa [Nat.cast_pow, ENNReal.ofReal_natCast] using hvol_cmp)
  have hB_anti : Antitone B := fun t₁ t₂ hle x ⟨u, hu, w, hw, hxw⟩ ↦ by
    refine ⟨u, hu, w, ?_, hxw⟩; rw [mem_closedBall_zero_iff] at hw ⊢
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    exact hw.trans (div_le_div_of_nonneg_left hδ.le (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hk1 (Nat.add_le_add_right hle 1)) zero_le_two))
  have hB_iInter : (⋂ t : ℕ, B t) = scalarTile k D := by
    refine Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ mem_iInter.mpr fun t ↦
      ⟨x, hx, 0, mem_closedBall_self (by positivity), add_zero x⟩)
    have hmem : ∀ t : ℕ, ∃ u ∈ scalarTile k D, dist x u ≤ δ / (2 * (k : ℝ) ^ (t + 1)) := fun t ↦
      let ⟨u, hu, w, hw, hxu⟩ := mem_iInter.mp hx t
      ⟨u, hu, by simpa [← hxu, dist_eq_norm, add_comm] using mem_closedBall_zero_iff.mp hw⟩
    choose u hu hdist using hmem
    have htend_rad : Tendsto (fun t : ℕ ↦ δ / (2 * (k : ℝ) ^ (t + 1))) atTop (𝓝 0) := by
      have hk_gt : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
      rw [show (fun t : ℕ ↦ δ / (2 * (k : ℝ) ^ (t + 1))) =
          fun t : ℕ ↦ (δ / (2 * (k : ℝ))) * ((k : ℝ) ^ t)⁻¹ by ext t; rw [pow_succ']; ring]
      simpa using (tendsto_pow_inv_atTop_zero hk_gt).const_mul (δ / (2 * (k : ℝ)))
    exact hK_comp.isClosed.mem_of_tendsto (tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ dist_nonneg) (fun t ↦ by simpa [dist_comm] using hdist t) htend_rad))
      (Eventually.of_forall hu)
  have htend_vol : Tendsto (fun t : ℕ ↦ volume (B t)) atTop (𝓝 (volume (scalarTile k D))) := by
    rw [← hB_iInter]
    exact tendsto_measure_iInter_atTop (fun t ↦
      (hK_comp.vadd_set (isCompact_closedBall 0 _)).measurableSet.nullMeasurableSet)
      hB_anti ⟨0, (hK_comp.vadd_set (isCompact_closedBall 0 _)).measure_lt_top.ne⟩
  exact (measure_ball_pos volume (0 : Fin n → ℝ) (half_pos hδ)).trans_le
    (ge_of_tendsto htend_vol (Eventually.of_forall hvol_le))

private lemma exists_baire_avoiding_ball {n m : ℕ} {K : Set (Fin n → ℝ)}
    (hK_closed : IsClosed K) (hint : interior K = ∅) (vlim : Fin m → Fin n → ℝ) :
    ∃ (y : Fin n → ℝ) (r₀ : ℝ), 0 < r₀ ∧ ball y r₀ ⊆ ball (0 : Fin n → ℝ) 1 ∧
      Disjoint (ball y (2 * r₀)) (⋃ i : Fin m, (vlim i +ᵥ K)) := by
  let W : Set (Fin n → ℝ) := ⋃ i : Fin m, (vlim i +ᵥ K)
  have hK_vadd_closed : ∀ c : Fin n → ℝ, IsClosed (c +ᵥ K) := fun c ↦
    (Homeomorph.addLeft c).isClosed_image.mpr hK_closed
  have hK_vadd_int : ∀ c : Fin n → ℝ, interior (c +ᵥ K) = ∅ := fun c ↦ by
    rw [eq_empty_iff_forall_notMem]; intro z hz
    have hsub : (-c) +ᵥ interior (c +ᵥ K) ⊆ K := by
      rintro _ ⟨w, hw, rfl⟩; rcases interior_subset hw with ⟨u, hu, hwu⟩
      dsimp at hwu; dsimp; rw [← hwu]; simpa using hu
    have hz' := interior_maximal hsub
      ((Homeomorph.addLeft (-c)).isOpenMap _ isOpen_interior) ⟨z, hz, rfl⟩
    rw [hint] at hz'; exact hz'
  have hW_int : interior W = ∅ :=
    interior_iUnion_of_isClosed (fun i ↦ hK_vadd_closed (vlim i))
      (fun i ↦ (hK_vadd_closed (vlim i)).isNowhereDense_iff.mpr (hK_vadd_int (vlim i)))
  have hdiff_ne : (ball (0 : Fin n → ℝ) 1 \ W).Nonempty := by
    by_contra h_emp; rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h_emp
    have h0 := interior_maximal h_emp isOpen_ball (mem_ball_self zero_lt_one)
    rw [hW_int] at h0; exact h0
  rcases hdiff_ne with ⟨y, hy_ball, hyW⟩
  rcases Metric.isOpen_iff.mp (isOpen_ball.sdiff
    (isClosed_iUnion_of_finite fun i ↦ hK_vadd_closed (vlim i))) y ⟨hy_ball, hyW⟩ with
    ⟨r₁, hr₁, hr₁_sub⟩
  refine ⟨y, r₁ / 2, half_pos hr₁,
    (ball_subset_ball (by linarith)).trans (hr₁_sub.trans Set.sdiff_subset), ?_⟩
  rw [show 2 * (r₁ / 2) = r₁ by ring, disjoint_left]
  exact fun z hz hzW ↦ (hr₁_sub hz).2 hzW

private lemma scalarTile_density_sdiff_tendsto_zero {n k : ℕ} (hk : 2 ≤ k)
    {D : Set (Fin n → ℝ)} (hD : D.Finite) (hvol : 0 < volume (scalarTile k D)) :
    ∃ x₀ ∈ scalarTile k D, Tendsto
      (fun t : ℕ ↦ volume (ball x₀ ((k : ℝ)⁻¹ ^ t) \ scalarTile k D) /
        volume (ball x₀ ((k : ℝ)⁻¹ ^ t))) atTop (𝓝 0) := by
  have hK_comp := isCompact_scalarTile hk hD
  rcases exists_density_one_point hK_comp.measurableSet hvol hK_comp.measure_lt_top with
    ⟨x₀, hx₀K, hx₀_dens⟩
  refine ⟨x₀, hx₀K, ?_⟩
  have havg : ∀ᶠ r in 𝓝[>] 0, volume (ball x₀ r \ scalarTile k D) / volume (ball x₀ r) =
      1 - ⨍⁻ y in ball x₀ r, (scalarTile k D).indicator (1 : (Fin n → ℝ) → ℝ≥0∞) y ∂volume := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr_pos : 0 < r := hr
    have hbp : volume (ball x₀ r) ≠ 0 := (measure_ball_pos volume x₀ hr_pos).ne'
    rw [setLAverage_indicator_one_eq_div hK_comp.measurableSet]
    exact ENNReal.eq_sub_of_add_eq' ENNReal.one_ne_top (by
      rw [← ENNReal.add_div, add_comm, measure_inter_add_sdiff (ball x₀ r) hK_comp.measurableSet,
        ENNReal.div_self hbp measure_ball_lt_top.ne])
  have h1 := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ≥0∞))) hx₀_dens (by simp)
  rw [tsub_self] at h1
  exact (h1.congr' (havg.mono fun _ h ↦ h.symm)).comp
    ((tendsto_pow_inv_mul_nhdsGT hk one_pos).congr (fun _ ↦ mul_one _))

private lemma shifted_centers_ncard_bounded {n k : ℕ} {D : Set (Fin n → ℝ)} (hD : D.Finite)
    {R δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ x ∈ totalRadixExpansionSet k D,
      ∀ x' ∈ totalRadixExpansionSet k D, x = x' ∨ δ < dist x x')
    (hK_ball : scalarTile k D ⊆ closedBall (0 : Fin n → ℝ) R) (x₀ : Fin n → ℝ) :
    let S : ℕ → Set (Fin n → ℝ) := fun t ↦
      {v | ∃ e ∈ radixExpansionSet k D (t + 1), v = e - ((k : ℝ) ^ (t + 1)) • x₀ ∧
        ((e +ᵥ scalarTile k D) ∩ ball (((k : ℝ) ^ (t + 1)) • x₀) 1).Nonempty}
    (∀ t : ℕ, S t ⊆ closedBall (0 : Fin n → ℝ) (R + 1)) ∧ (∀ t : ℕ, (S t).Finite) ∧
    ∃ M₀ : ℕ, ∀ t : ℕ, (S t).ncard ≤ M₀ := by
  intro S
  have hS_ball : ∀ t : ℕ, S t ⊆ closedBall (0 : Fin n → ℝ) (R + 1) := by
    intro t v ⟨e, _, hv_eq, ⟨y, hyK, hy_ball⟩⟩; rcases mem_vadd_set.mp hyK with ⟨u, huK, rfl⟩
    rw [mem_closedBall_zero_iff, hv_eq]
    have hy1 : ‖e + u - ((k : ℝ) ^ (t + 1)) • x₀‖ ≤ 1 :=
      (by simpa [dist_eq_norm, vadd_eq_add] using hy_ball :
        ‖e + u - ((k : ℝ) ^ (t + 1)) • x₀‖ < 1).le
    calc ‖e - ((k : ℝ) ^ (t + 1)) • x₀‖
        = ‖(e + u - ((k : ℝ) ^ (t + 1)) • x₀) - u‖ := by congr 1; abel
      _ ≤ ‖e + u - ((k : ℝ) ^ (t + 1)) • x₀‖ + ‖u‖ := norm_sub_le _ _
      _ ≤ 1 + R := add_le_add hy1 (mem_closedBall_zero_iff.mp (hK_ball huK))
      _ = R + 1 := add_comm _ _
  have hS_fin : ∀ t : ℕ, (S t).Finite := fun t ↦
    ((finite_radixExpansionSet hD).image (fun e ↦ e - ((k : ℝ) ^ (t + 1)) • x₀)).subset
      fun _ ⟨e, he, hv, _⟩ ↦ ⟨e, he, hv.symm⟩
  let M₀ : ℕ := ⌈(volume (ball (0 : Fin n → ℝ) (R + 1 + δ / 2)) /
    volume (ball (0 : Fin n → ℝ) (δ / 2))).toReal⌉₊
  refine ⟨hS_ball, hS_fin, M₀, fun t ↦ ?_⟩; let F := (hS_fin t).toFinset
  have hdisj : (F : Set (Fin n → ℝ)).PairwiseDisjoint (fun v ↦ ball v (δ / 2)) :=
    ball_disjoint_of_isUniformlyDiscrete fun v₁ hv₁ v₂ hv₂ ↦ by
      rcases (hS_fin t).mem_toFinset.mp hv₁ with ⟨e₁, he₁, rfl, _⟩
      rcases (hS_fin t).mem_toFinset.mp hv₂ with ⟨e₂, he₂, rfl, _⟩
      rcases hsep e₁ (radixExpansionSet_subset_totalRadixExpansionSet (by omega) D he₁)
        e₂ (radixExpansionSet_subset_totalRadixExpansionSet (by omega) D he₂) with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr (by simpa [dist_eq_norm] using hlt)
  have hvol_le : (F.card : ℝ≥0∞) * volume (ball (0 : Fin n → ℝ) (δ / 2)) ≤
      volume (ball (0 : Fin n → ℝ) (R + 1 + δ / 2)) := by
    calc (F.card : ℝ≥0∞) * volume (ball (0 : Fin n → ℝ) (δ / 2))
        = volume (⋃ v ∈ F, ball v (δ / 2)) := by
          rw [measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_ball)]
          simp_rw [Measure.addHaar_ball_center, Finset.sum_const, nsmul_eq_mul]
      _ ≤ volume (ball (0 : Fin n → ℝ) (R + 1 + δ / 2)) := measure_mono fun z hz ↦ by
          rcases mem_iUnion₂.mp hz with ⟨v, hvF, hzv⟩
          have hvR : dist v 0 ≤ R + 1 := mem_closedBall.mp
            (hS_ball t ((hS_fin t).mem_toFinset.mp hvF))
          rw [mem_ball] at hzv ⊢; linarith [dist_triangle z v 0]
  have hbp : volume (ball (0 : Fin n → ℝ) (δ / 2)) ≠ 0 :=
    (measure_ball_pos volume 0 (half_pos hδ)).ne'
  have hdiv : ((S t).ncard : ℝ≥0∞) ≤
      volume (ball (0 : Fin n → ℝ) (R + 1 + δ / 2)) / volume (ball (0 : Fin n → ℝ) (δ / 2)) := by
    rw [← Set.ncard_coe_finset F, (hS_fin t).coe_toFinset] at hvol_le
    exact (ENNReal.le_div_iff_mul_le (Or.inl hbp) (Or.inl measure_ball_lt_top.ne)).mpr hvol_le
  have hreal : ((S t).ncard : ℝ) ≤ (volume (ball (0 : Fin n → ℝ) (R + 1 + δ / 2)) /
      volume (ball (0 : Fin n → ℝ) (δ / 2))).toReal := by
    simpa using ENNReal.toReal_mono (ENNReal.div_ne_top measure_ball_lt_top.ne hbp) hdiv
  exact Nat.cast_le.mp (hreal.trans (Nat.le_ceil _))

private lemma scalarTile_tfae_zero_and_three_to_one {n k : ℕ} (hk : 2 ≤ k)
    {D : Set (Fin n → ℝ)} (hcard : D.ncard = k ^ n) (h0 : (0 : Fin n → ℝ) ∈ D)
    (hvol : 0 < volume (scalarTile k D))
    (hud : IsUniformlyDiscrete (totalRadixExpansionSet k D)) :
    (interior (scalarTile k D)).Nonempty := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, by simp [Subsingleton.eq_univ_of_nonempty ⟨0, zero_mem_scalarTile h0⟩]⟩
  · have : NeZero n := ⟨hn.ne'⟩
    have : Nontrivial (Fin n → ℝ) := ⟨⟨0, 1, fun h ↦ by simpa using congr_fun h 0⟩⟩
    have hD := finite_of_ncard_eq_pow hk hcard; have hK_comp := isCompact_scalarTile hk hD
    let K := scalarTile k D; rcases hud with ⟨δ, hδ, hsep⟩
    rcases hK_comp.isBounded.subset_closedBall 0 with ⟨R₀, hR₀⟩; let R : ℝ := max R₀ 1
    have hK_ball : K ⊆ closedBall (0 : Fin n → ℝ) R :=
      hR₀.trans (closedBall_subset_closedBall (le_max_left _ _))
    rcases scalarTile_density_sdiff_tendsto_zero hk hD hvol with ⟨x₀, _, htend_sdiff⟩
    by_contra hint_empty; rw [Set.not_nonempty_iff_eq_empty] at hint_empty
    let S : ℕ → Set (Fin n → ℝ) := fun t ↦
      {v | ∃ e ∈ radixExpansionSet k D (t + 1), v = e - ((k : ℝ) ^ (t + 1)) • x₀ ∧
        ((e +ᵥ K) ∩ ball (((k : ℝ) ^ (t + 1)) • x₀) 1).Nonempty}
    rcases shifted_centers_ncard_bounded hD hδ hsep hK_ball x₀ with ⟨hS_ball, hS_fin, M₀, hS_card⟩
    let f : ℕ → Fin (M₀ + 1) := fun t ↦ ⟨(S t).ncard, Nat.lt_succ_of_le (hS_card t)⟩
    rcases Finite.exists_infinite_fiber f with ⟨m, hm_inf⟩
    have hm_set_inf : {t : ℕ | (S t).ncard = m.1}.Infinite := by
      rw [← show f ⁻¹' {m} = {t : ℕ | (S t).ncard = m.1} by ext t; simp [f, Fin.ext_iff]]
      exact Set.infinite_coe_iff.mp hm_inf
    rcases strictly_mono_subseq_of_infinite hm_set_inf with ⟨φ, hφ_mono, hφ_eq⟩
    have hbij : ∀ j : ℕ, ∃ v : Fin m.1 → (Fin n → ℝ),
        (∀ i, v i ∈ S (φ j)) ∧ (∀ s ∈ S (φ j), ∃ i, v i = s) := fun j ↦ by
      have : Fintype (S (φ j)) := (hS_fin (φ j)).fintype
      have hcard_eq : Fintype.card (S (φ j)) = m.1 := by
        rw [← Set.toFinset_card, ← Set.ncard_coe_finset (S (φ j)).toFinset, Set.coe_toFinset,
          hφ_eq j]
      let e := (Fintype.equivFinOfCardEq hcard_eq).symm
      exact ⟨fun i ↦ (e i : Fin n → ℝ), fun i ↦ (e i).2, fun s hs ↦
        let ⟨i, hi⟩ := e.surjective ⟨s, hs⟩; ⟨i, congrArg Subtype.val hi⟩⟩
    choose v hv_mem hv_surj using hbij
    rcases (isCompact_univ_pi fun _ : Fin m.1 ↦
        isCompact_closedBall (0 : Fin n → ℝ) (R + 1)).tendsto_subseq
        (fun j i _ ↦ hS_ball (φ j) (hv_mem j i)) with ⟨vlim, _, ψ, hψ_mono, hv_tend⟩
    rcases exists_baire_avoiding_ball hK_comp.isClosed hint_empty vlim with
      ⟨y, r₀, hr₀, hy_ball1, hdisj_W⟩
    have hv_close : ∀ᶠ j in atTop, ∀ i : Fin m.1, dist (v (ψ j) i) (vlim i) < r₀ :=
      eventually_all.mpr fun i ↦
        Metric.tendsto_nhds.mp ((continuous_apply i).tendsto vlim |>.comp hv_tend) r₀ hr₀
    have hdens_sub := htend_sdiff.comp (StrictMono.tendsto_atTop (strictMono_nat_of_lt_succ fun j ↦
      Nat.succ_lt_succ (hφ_mono (hψ_mono (Nat.lt_succ_self j)))))
    have hvol_lb : ∀ᶠ j in atTop, ENNReal.ofReal (r₀ ^ n) ≤
        volume (ball x₀ ((k : ℝ)⁻¹ ^ (φ (ψ j) + 1)) \ K) /
          volume (ball x₀ ((k : ℝ)⁻¹ ^ (φ (ψ j) + 1))) := by
      filter_upwards [hv_close] with j hj
      let T := φ (ψ j) + 1; let U_j := (fun z ↦ x₀ + ((k : ℝ)⁻¹ ^ T) • z) '' ball y r₀
      have hU_ball : U_j ⊆ ball x₀ ((k : ℝ)⁻¹ ^ T) := by
        rintro _ ⟨z, hz, rfl⟩
        rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (pow_nonneg (by positivity) T)]
        exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp (hy_ball1 hz))
          (pow_pos (by positivity) T)).trans_eq (mul_one _)
      have hU_disj : Disjoint U_j K := by
        rw [disjoint_left]; rintro _ ⟨z, hz, rfl⟩ hwK; have hk0 : (k : ℝ) ≠ 0 := by positivity
        have hpow_eq : ((k ^ T : ℕ) : ℝ) • (x₀ + ((k : ℝ)⁻¹ ^ T) • z) = ((k : ℝ) ^ T) • x₀ + z := by
          rw [Nat.cast_pow, smul_add, smul_smul, ← mul_pow, mul_inv_cancel₀ hk0, one_pow, one_smul]
        have hpow_mem : ((k : ℝ) ^ T) • x₀ + z ∈ ((k ^ T : ℕ) : ℝ) • K := hpow_eq ▸ ⟨_, hwK, rfl⟩
        rw [k_pow_smul_scalarTile hk hD.isBounded T, mem_iUnion₂] at hpow_mem
        rcases hpow_mem with ⟨e, heE, u, huK, hu_eq⟩; dsimp at hu_eq
        rcases hv_surj (ψ j) _ ⟨e, heE, rfl, ((k : ℝ) ^ T) • x₀ + z, ⟨u, huK, hu_eq⟩,
            by rw [mem_ball_iff_norm, add_sub_cancel_left]
               exact mem_ball_zero_iff.mp (hy_ball1 hz)⟩ with ⟨i, hi_eq⟩
        have hz_eq : z = v (ψ j) i + u := by
          calc z = (((k : ℝ) ^ T) • x₀ + z) - ((k : ℝ) ^ T) • x₀ := by abel
            _ = (e + u) - ((k : ℝ) ^ T) • x₀ := by rw [← hu_eq]
            _ = v (ψ j) i + u := by rw [hi_eq]; abel
        have hz'_ball : vlim i + u ∈ ball y (2 * r₀) := by
          rw [mem_ball]
          have h1 : dist (vlim i + u) z = dist (vlim i) (v (ψ j) i) := by
            rw [hz_eq, dist_eq_norm,
              show vlim i + u - (v (ψ j) i + u) = vlim i - v (ψ j) i by abel, ← dist_eq_norm]
          have h2 : dist z y < r₀ := mem_ball.mp hz
          have h3 : dist (vlim i) (v (ψ j) i) < r₀ := dist_comm (v (ψ j) i) (vlim i) ▸ hj i
          linarith [dist_triangle (vlim i + u) z y]
        exact disjoint_left.mp hdisj_W hz'_ball (mem_iUnion.mpr ⟨i, ⟨u, huK, rfl⟩⟩)
      have hU_vol : volume U_j = ENNReal.ofReal (r₀ ^ n) * volume (ball x₀ ((k : ℝ)⁻¹ ^ T)) := by
        have hU_eq : U_j = x₀ +ᵥ (((k : ℝ)⁻¹ ^ T) • ball y r₀) := by
          ext w; simp only [U_j, mem_image, mem_vadd_set, mem_smul_set, vadd_eq_add]
          exact ⟨fun ⟨z, hz, hw⟩ ↦ ⟨_, ⟨z, hz, rfl⟩, by rw [← hw, add_comm]⟩,
            fun ⟨_, ⟨z, hz, rfl⟩, hw⟩ ↦ ⟨z, hz, by rw [← hw, add_comm]⟩⟩
        rw [hU_eq, measure_vadd, Measure.addHaar_smul, Module.finrank_fin_fun,
          abs_of_nonneg (pow_nonneg (pow_nonneg (by positivity) T) n),
          Measure.addHaar_ball volume y hr₀.le,
          Measure.addHaar_ball volume x₀ (pow_nonneg (by positivity) T), Module.finrank_fin_fun,
          ← mul_assoc, mul_comm (ENNReal.ofReal (((k : ℝ)⁻¹ ^ T) ^ n)) (ENNReal.ofReal (r₀ ^ n)),
          mul_assoc]
      rw [ENNReal.le_div_iff_mul_le (Or.inl (measure_ball_pos volume x₀ (by positivity)).ne')
        (Or.inl measure_ball_lt_top.ne)]
      exact hU_vol.symm.trans_le (measure_mono (Set.subset_sdiff.mpr ⟨hU_ball, hU_disj⟩))
    exact absurd (ge_of_tendsto hdens_sub hvol_lb)
      (not_le_of_gt (ENNReal.ofReal_pos.mpr (pow_pos hr₀ n)))

private lemma radixCodingMap_eq_radixPartialSum_add {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : IsExpandingMatrix T) {ω : ℕ → Fin n → ℝ} {M : ℝ} (hM : ∀ i, ‖ω i‖ ≤ M) :
    ∀ t : ℕ, radixCodingMap T ω =
      radixPartialSum T t ω + (T⁻¹ ^ t) *ᵥ radixCodingMap T (fun j ↦ ω (t + j)) := by
  intro t; induction t generalizing ω with
  | zero => simp [radixPartialSum_zero]
  | succ t ih =>
    have hcons : radixCodingMap T ω =
        affineIFSMap T (ω 0) (radixCodingMap T (fun j ↦ ω (j + 1))) := by
      conv_lhs => rw [show ω = fun i ↦ Nat.casesOn i (ω 0) (fun j ↦ ω (j + 1)) from
        funext fun i ↦ by cases i <;> rfl]
      exact radixCodingMap_cons hT (ω 0) (fun j ↦ hM (j + 1))
    rw [hcons, ih (ω := fun j ↦ ω (j + 1)) (fun j ↦ hM (j + 1)), ← radixPartialSum_succ_shift,
      show (fun j : ℕ ↦ ω (t + j + 1)) = fun j ↦ ω (t + 1 + j) from
        funext fun j ↦ by congr 1; omega]

private lemma affineIFSMap_smul_one_isOpenMap {n k : ℕ} (hk : 2 ≤ k) (d : Fin n → ℝ) :
    IsOpenMap (affineIFSMap ((k : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) d) := by
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  let hadd : (Fin n → ℝ) ≃ₜ (Fin n → ℝ) := Homeomorph.addRight d
  let hsmul : (Fin n → ℝ) ≃ₜ (Fin n → ℝ) := Homeomorph.smul (Units.mk0 (k : ℝ)⁻¹ (inv_ne_zero hk0))
  have heq : affineIFSMap ((k : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) d = hsmul ∘ hadd := by
    ext x i; rw [affineIFSMap_smul_one_apply hk0, Function.comp_apply]
    simp [hsmul, hadd, Units.smul_def, mul_add]
  rw [heq]; exact hsmul.isOpenMap.comp hadd.isOpenMap

private lemma radixPartialSum_add_vadd_interior_subset {n k : ℕ} (hk : 2 ≤ k)
    {D : Set (Fin n → ℝ)} (hD : Bornology.IsBounded D) {y : Fin n → ℝ}
    (hy : y ∈ interior (scalarTile k D)) :
    ∀ (t : ℕ) (ω : ℕ → Fin n → ℝ), (∀ i, ω i ∈ D) →
      radixPartialSum ((k : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) t ω +
        (((k : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ^ t) *ᵥ y ∈ interior (scalarTile k D) := by
  intro t; induction t with
  | zero => intro ω _; simpa [radixPartialSum_zero] using hy
  | succ t ih =>
    intro ω hω; rw [radixPartialSum_succ_shift]
    have him_sub :
        affineIFSMap ((k : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) (ω 0) ''
          interior (scalarTile k D) ⊆ scalarTile k D := fun z ⟨w, hw, hwz⟩ ↦ by
      rw [scalarTile_eq_biUnion hk hD]; exact mem_biUnion (hω 0) ⟨w, interior_subset hw, hwz⟩
    exact interior_maximal him_sub (affineIFSMap_smul_one_isOpenMap hk (ω 0) _ isOpen_interior)
      ⟨_, ih (fun i ↦ ω (i + 1)) (fun i ↦ hω (i + 1)), rfl⟩

private lemma scalarTile_tfae_one_to_two {n k : ℕ} (hk : 2 ≤ k) {D : Set (Fin n → ℝ)}
    (hD : D.Finite) (h1 : (interior (scalarTile k D)).Nonempty) :
    scalarTile k D = closure (interior (scalarTile k D)) ∧
      volume (frontier (scalarTile k D)) = 0 := by
  have hK_comp := isCompact_scalarTile hk hD; let K := scalarTile k D
  rcases h1 with ⟨u₀, hu₀⟩
  rcases Metric.isOpen_iff.mp isOpen_interior u₀ hu₀ with ⟨r₀, hr₀, hr₀_sub⟩
  rcases hD.isBounded.exists_norm_le with ⟨M, hM⟩
  have hclosure : K = closure (interior K) := by
    refine Subset.antisymm (fun x hx ↦ ?_) (closure_minimal interior_subset hK_comp.isClosed)
    rcases mem_scalarTile_iff.mp hx with ⟨ω, hω, hx_sum⟩
    have hx_coding : radixCodingMap ((k : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) ω = x := by
      rw [radixCodingMap_smul_one]; exact hx_sum
    have htend : Tendsto (fun t : ℕ ↦
        radixPartialSum ((k : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) t ω +
          (((k : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ^ t) *ᵥ u₀) atTop (𝓝 x) :=
      hx_coding ▸ tendsto_radixPartialSum_add (isExpanding_nat_smul_one hk)
        (fun i ↦ hM (ω i) (hω i)) (fun _ ↦ le_rfl)
    exact mem_closure_of_tendsto htend (Eventually.of_forall fun t ↦
      radixPartialSum_add_vadd_interior_subset hk hD.isBounded hu₀ t ω hω)
  refine ⟨hclosure, ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have huniv : interior K = Set.univ := Subsingleton.eq_univ_of_nonempty ⟨u₀, hu₀⟩
    have hK_univ : scalarTile k D = Set.univ := eq_univ_of_univ_subset (huniv ▸ interior_subset)
    rw [hK_univ]; simp
  · have : NeZero n := ⟨hn.ne'⟩
    have : Nontrivial (Fin n → ℝ) := ⟨⟨0, 1, fun h ↦ by simpa using congr_fun h 0⟩⟩
    by_contra hfr_ne; have hfr_pos : 0 < volume (frontier K) := pos_iff_ne_zero.mpr hfr_ne
    have hfr_eq : frontier K = K \ interior K := hK_comp.isClosed.frontier_eq
    rcases exists_density_one_point isClosed_frontier.measurableSet hfr_pos
      ((measure_mono (hfr_eq ▸ Set.sdiff_subset)).trans_lt hK_comp.measure_lt_top) with
      ⟨x, hx_fr, hx_dens⟩
    rcases hK_comp.isBounded.exists_norm_le with ⟨R, hR⟩
    let C : ℝ := max R 0 + ‖u₀‖ + r₀ + 1
    have hC_pos : 0 < C := by
      have : 0 ≤ max R 0 := le_max_right _ _; have : 0 ≤ ‖u₀‖ := norm_nonneg _; linarith
    rcases mem_scalarTile_iff.mp (hfr_eq ▸ hx_fr).1 with ⟨ω, hω, hx_sum⟩
    have hx_coding : radixCodingMap ((k : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) ω = x := by
      rw [radixCodingMap_smul_one]; exact hx_sum
    have hbound_t : ∀ t : ℕ, ⨍⁻ y in ball x ((k : ℝ)⁻¹ ^ t * C),
        (frontier K).indicator (1 : (Fin n → ℝ) → ℝ≥0∞) y ∂volume +
          ENNReal.ofReal ((r₀ / C) ^ n) ≤ 1 := fun t ↦ by
      let T : Matrix (Fin n) (Fin n) ℝ := (k : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)
      let p_t := radixPartialSum T t ω; let c_t := p_t + (T⁻¹ ^ t) *ᵥ u₀
      let B_t := ball c_t ((k : ℝ)⁻¹ ^ t * r₀)
      have hB_int : B_t ⊆ interior K := by
        intro w hw; have hk0 : (k : ℝ) ≠ 0 := by positivity
        let v := u₀ + ((k : ℝ) ^ t) • (w - c_t)
        have hv_ball : v ∈ ball u₀ r₀ := by
          rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg k) t)]
          calc (k : ℝ) ^ t * ‖w - c_t‖
              < (k : ℝ) ^ t * ((k : ℝ)⁻¹ ^ t * r₀) :=
                mul_lt_mul_of_pos_left (mem_ball_iff_norm.mp hw) (pow_pos (by positivity) t)
            _ = r₀ := by rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hk0, one_pow, one_mul]
        have hw_eq : w = p_t + (T⁻¹ ^ t) *ᵥ v := by
          dsimp [v, c_t, T]; rw [smul_one_pow_inv_mulVec, smul_one_pow_inv_mulVec, smul_add,
            smul_smul, ← mul_pow, inv_mul_cancel₀ hk0, one_pow, one_smul]; abel
        exact hw_eq ▸ radixPartialSum_add_vadd_interior_subset hk hD.isBounded
          (hr₀_sub hv_ball) t ω hω
      have hB_sub : B_t ⊆ ball x ((k : ℝ)⁻¹ ^ t * C) := by
        intro w hw
        have hx_split := hx_coding ▸ radixCodingMap_eq_radixPartialSum_add
          (isExpanding_nat_smul_one hk) (fun i ↦ hM (ω i) (hω i)) t
        let y_t := radixCodingMap T (fun j ↦ ω (t + j))
        have hy_t_K : y_t ∈ K := mem_scalarTile_iff.mpr
          ⟨fun j ↦ ω (t + j), fun j ↦ hω (t + j), (radixCodingMap_smul_one (k : ℝ) _).symm⟩
        have hxc : dist x c_t ≤ (k : ℝ)⁻¹ ^ t * (max R 0 + ‖u₀‖) := by
          rw [dist_eq_norm, hx_split]; dsimp [c_t, p_t]
          change ‖p_t + (T⁻¹ ^ t) *ᵥ y_t - (p_t + (T⁻¹ ^ t) *ᵥ u₀)‖ ≤ _
          rw [add_sub_add_left_eq_sub, ← mulVec_sub, show T = (k : ℝ) • 1 from rfl,
            smul_one_pow_inv_mulVec, norm_smul, Real.norm_of_nonneg (pow_nonneg (by positivity) t)]
          exact mul_le_mul_of_nonneg_left ((norm_sub_le y_t u₀).trans
            (add_le_add ((hR y_t hy_t_K).trans (le_max_left R 0)) le_rfl))
            (pow_nonneg (by positivity) t)
        have hwc : dist w c_t < (k : ℝ)⁻¹ ^ t * r₀ := mem_ball.mp hw; rw [mem_ball]
        calc dist w x ≤ dist w c_t + dist c_t x := dist_triangle w c_t x
          _ < (k : ℝ)⁻¹ ^ t * r₀ + (k : ℝ)⁻¹ ^ t * (max R 0 + ‖u₀‖) := by
              rw [dist_comm c_t x]; linarith
          _ < (k : ℝ)⁻¹ ^ t * C := by
              rw [← mul_add]; exact mul_lt_mul_of_pos_left (by dsimp [C]; linarith)
                (pow_pos (by positivity) t)
      have hB_vol : volume B_t =
          ENNReal.ofReal ((r₀ / C) ^ n) * volume (ball x ((k : ℝ)⁻¹ ^ t * C)) := by
        dsimp [B_t]; rw [Measure.addHaar_ball volume c_t (by positivity),
          Measure.addHaar_ball volume x (by positivity), Module.finrank_fin_fun]
        rw [show ((k : ℝ)⁻¹ ^ t * r₀) ^ n = (r₀ / C) ^ n * ((k : ℝ)⁻¹ ^ t * C) ^ n by
            rw [← mul_pow, mul_left_comm, div_mul_cancel₀ _ hC_pos.ne'],
          ENNReal.ofReal_mul (pow_nonneg (div_nonneg hr₀.le hC_pos.le) n), mul_assoc]
      have hB_disj : Disjoint B_t (frontier K) :=
        disjoint_left.mpr fun w hwB hwfr ↦ (hfr_eq ▸ hwfr).2 (hB_int hwB)
      have hbp : volume (ball x ((k : ℝ)⁻¹ ^ t * C)) ≠ 0 :=
        (measure_ball_pos volume x (by positivity)).ne'
      have hbt : volume (ball x ((k : ℝ)⁻¹ ^ t * C)) ≠ ⊤ := measure_ball_lt_top.ne
      rw [setLAverage_indicator_one_eq_div isClosed_frontier.measurableSet,
        ← ENNReal.mul_div_cancel_right hbp hbt (a := ENNReal.ofReal ((r₀ / C) ^ n)),
        ← ENNReal.add_div, ← hB_vol, ENNReal.div_le_iff_le_mul (Or.inl hbp) (Or.inl hbt), one_mul]
      rw [← measure_union (Disjoint.symm (hB_disj.mono_right inter_subset_right))
        measurableSet_ball]
      exact measure_mono (union_subset inter_subset_left hB_sub)
    exact absurd (le_of_tendsto ((hx_dens.comp (tendsto_pow_inv_mul_nhdsGT hk hC_pos)).add
      tendsto_const_nhds) (Eventually.of_forall hbound_t)) (not_le_of_gt (ENNReal.lt_add_right
      ENNReal.one_ne_top (ENNReal.ofReal_pos.mpr (pow_pos (div_pos hr₀ hC_pos) n)).ne'))

/-- **Lagarias–Wang Characterization of Scalar Self-Affine Tiles**: for $k \ge 2$ and
$D \subseteq \mathbb{R}^n$ with $|D| = k^n$ and $0 \in D$, the following are equivalent:
1. $\mathrm{vol}(F(k I_n, D)) > 0$;
2. $\mathrm{int}(F(k I_n, D)) \ne \emptyset$;
3. $F(k I_n, D) = \overline{\mathrm{int}(F(k I_n, D))}$ and
   $\mathrm{vol}(\partial F(k I_n, D)) = 0$;
4. $d \mapsto \sum_{j < t} k^j d_j$ is injective on $D^t$ for every $t \ge 1$ and the total radix
   expansion set $\mathcal{E}(k, D)$ is uniformly discrete. -/
theorem scalarTile_tfae {n k : ℕ} (hk : 2 ≤ k) {D : Set (Fin n → ℝ)}
    (hcard : D.ncard = k ^ n) (h0 : (0 : Fin n → ℝ) ∈ D) :
    List.TFAE [
      0 < volume (scalarTile k D),
      (interior (scalarTile k D)).Nonempty,
      scalarTile k D = closure (interior (scalarTile k D)) ∧
        volume (frontier (scalarTile k D)) = 0,
      (∀ t : ℕ, 1 ≤ t → Function.Injective (fun d : Fin t → D ↦
          radixExpansionEval k (fun j ↦ (d j : Fin n → ℝ)))) ∧
        IsUniformlyDiscrete (totalRadixExpansionSet k D)
    ] := by
  tfae_have 1 → 4 := scalarTile_tfae_zero_to_three hk hcard h0
  tfae_have 4 → 1 := scalarTile_tfae_three_to_zero hk hcard h0
  tfae_have 1 → 2 := fun h0_pos ↦ scalarTile_tfae_zero_and_three_to_one hk hcard h0 h0_pos
    (scalarTile_tfae_zero_to_three hk hcard h0 h0_pos).2
  tfae_have 2 → 3 := scalarTile_tfae_one_to_two hk (finite_of_ncard_eq_pow hk hcard)
  tfae_have 3 → 2 := scalarTile_tfae_two_to_one h0
  tfae_have 2 → 1 := scalarTile_tfae_one_to_zero; tfae_finish

/-- **Complete-Residue Positivity Criterion** (Lagarias–Wang Corollary 1.1): if $k \ge 2$,
$D \subseteq \mathbb{Z}^n$ has cardinality $k^n$, and distinct elements of $D$ are incongruent
modulo $k \mathbb{Z}^n$, then $\mathrm{vol}(F(k I_n, D)) > 0$. -/
theorem volume_scalarTile_pos_of_complete_residue {n k : ℕ} (hk : 2 ≤ k)
    {D : Set (Fin n → ℝ)} (hcard : D.ncard = k ^ n) (hD_int : IsIntegralVectorSet D)
    (hres : ∀ a ∈ D, ∀ b ∈ D,
      (∀ i : Fin n, ∃ m : ℤ, a i - b i = (k : ℝ) * (m : ℝ)) → a = b) :
    0 < volume (scalarTile k D) := by
  have hD := finite_of_ncard_eq_pow hk hcard
  have hD_ne : D.Nonempty := by
    by_contra h_emp; rw [Set.not_nonempty_iff_eq_empty] at h_emp
    rw [h_emp, ncard_empty] at hcard; exact pow_ne_zero n (by omega) hcard.symm
  rcases hD_ne with ⟨d₀, hd₀⟩; let D' : Set (Fin n → ℝ) := (-d₀) +ᵥ D
  have h0' : (0 : Fin n → ℝ) ∈ D' := ⟨d₀, hd₀, by simp⟩
  have hcard' : D'.ncard = k ^ n := by
    rw [show D' = (fun x : Fin n → ℝ ↦ (-d₀) +ᵥ x) '' D from rfl,
      Set.ncard_image_of_injective _ (fun x y h ↦ by simpa [vadd_eq_add] using h), hcard]
  have hD'_int : IsIntegralVectorSet D' := by
    rw [isIntegralVectorSet_iff]; rintro _ ⟨d, hd, rfl⟩ i
    rcases (isIntegralVectorSet_iff.mp hD_int) d hd i with ⟨md, hmd⟩
    rcases (isIntegralVectorSet_iff.mp hD_int) d₀ hd₀ i with ⟨md₀, hmd₀⟩
    exact ⟨-md₀ + md, by simp [vadd_eq_add, hmd, hmd₀]⟩
  have hres' : ∀ a ∈ D', ∀ b ∈ D',
      (∀ i : Fin n, ∃ m : ℤ, a i - b i = (k : ℝ) * (m : ℝ)) → a = b := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hmod
    rw [hres a ha b hb fun i ↦ let ⟨m, hm⟩ := hmod i; ⟨m, by simpa [vadd_eq_add] using hm⟩]
  have hzero_unique : ∀ t : ℕ, ∀ d : Fin t → Fin n → ℝ,
      (∀ j, d j ∈ differencedDigitSet D') → radixExpansionEval k d = 0 → ∀ j, d j = 0 := by
    intro t; induction t with
    | zero => intro _ _ _ j; exact Fin.elim0 j
    | succ t ih =>
      intro d hd hzero
      rw [(Fin.cons_self_tail d).symm, radixExpansionEval_succ_cons] at hzero
      have hd0 : d 0 = -((k : ℝ) • radixExpansionEval k (Fin.tail d)) :=
        eq_neg_of_add_eq_zero_right hzero
      have htail_mem : radixExpansionEval k (Fin.tail d) ∈
          radixExpansionSet k (differencedDigitSet D') t :=
        mem_radixExpansionSet_iff.mpr ⟨Fin.tail d, fun j ↦ hd j.succ, rfl⟩
      have htail_int : IsIntegralVectorSet (radixExpansionSet k (differencedDigitSet D') t) :=
        isIntegralVectorSet_radixExpansionSet (isIntegralVectorSet_differencedDigitSet hD'_int)
      rcases mem_differencedDigitSet_iff.mp (hd 0) with ⟨a, ha, b, hb, hab_eq⟩
      have hab : a = b := hres' a ha b hb fun i ↦ by
        rcases (isIntegralVectorSet_iff.mp htail_int) _ htail_mem i with ⟨m, hm⟩
        refine ⟨-m, ?_⟩
        calc a i - b i = d 0 i := hab_eq.symm ▸ rfl
          _ = -((k : ℝ) * radixExpansionEval k (Fin.tail d) i) := by
              rw [hd0, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
          _ = (k : ℝ) * ((-m : ℤ) : ℝ) := by rw [hm, Int.cast_neg]; ring
      have hd0_zero : d 0 = 0 := by rw [hab_eq, hab, sub_self]
      have htail_zero : radixExpansionEval k (Fin.tail d) = 0 := by
        rw [hd0_zero, add_zero] at hzero; exact (smul_eq_zero.mp hzero).resolve_left (by positivity)
      exact Fin.cases hd0_zero (ih (Fin.tail d) (fun j ↦ hd j.succ) htail_zero)
  have hinj' : ∀ t : ℕ, 1 ≤ t → Function.Injective
      (fun d : Fin t → D' ↦ radixExpansionEval k (fun j ↦ (d j : Fin n → ℝ))) := fun t _ ↦ by
    by_contra hninj
    rcases (noninj_radixExpansion_iff_zero_mem_differenced k t D').mp hninj with
      ⟨d, hd, ⟨j₀, hj₀⟩, hzero⟩
    exact hj₀ (hzero_unique t d hd hzero j₀)
  have h14 : 0 < volume (scalarTile k D') ↔
      ((∀ t : ℕ, 1 ≤ t → Function.Injective (fun d : Fin t → D' ↦
          radixExpansionEval k (fun j ↦ (d j : Fin n → ℝ)))) ∧
        IsUniformlyDiscrete (totalRadixExpansionSet k D')) :=
    (scalarTile_tfae hk hcard' h0').out 1 4
  have hvol' := h14.mpr ⟨hinj', isUniformlyDiscrete_of_isIntegralVectorSet
    (isIntegralVectorSet_totalRadixExpansionSet hD'_int)⟩
  have hD'_shift : D' = ((k : ℝ) - 1) • (-(((k : ℝ) - 1)⁻¹ • d₀)) +ᵥ D := by
    rw [smul_neg, smul_smul, mul_inv_cancel₀ (natCast_sub_one_ne_zero hk), one_smul]
  rwa [hD'_shift, ← vadd_image_scalarTile hk _ hD.isBounded, measure_vadd] at hvol'

/-- Positive witness: for every $k \ge 2$, the standard cube digit set $D'_{n, k}$ generates a
scalar tile $F(k I_n, D'_{n, k}) = [0, 1]^n$ satisfying all four conditions of
`Dynamics.scalarTile_tfae`. -/
theorem scalarTile_standardCubeDigitSet_pos {n k : ℕ} (hk : 2 ≤ k) :
    0 < volume (scalarTile k (standardCubeDigitSet n k)) ∧
      (interior (scalarTile k (standardCubeDigitSet n k))).Nonempty ∧
      (scalarTile k (standardCubeDigitSet n k) =
          closure (interior (scalarTile k (standardCubeDigitSet n k))) ∧
        volume (frontier (scalarTile k (standardCubeDigitSet n k))) = 0) ∧
      ((∀ t : ℕ, 1 ≤ t →
          Function.Injective (fun d : Fin t → standardCubeDigitSet n k ↦
            radixExpansionEval k (fun j ↦ (d j : Fin n → ℝ)))) ∧
        IsUniformlyDiscrete (totalRadixExpansionSet k (standardCubeDigitSet n k))) := by
  have h0 : (0 : Fin n → ℝ) ∈ standardCubeDigitSet n k := fun _ ↦ ⟨0, by omega, by simp⟩
  have hvol : 0 < volume (scalarTile k (standardCubeDigitSet n k)) := by
    rw [scalarTile_def, selfAffineAttractor_standardCubeDigitSet hk]
    exact volume_univ_pi_Icc_pos fun _ ↦ zero_lt_one
  have htfae := scalarTile_tfae hk (ncard_standardCubeDigitSet n k) h0
  have h12 : (0 < volume (scalarTile k (standardCubeDigitSet n k))) ↔
      (interior (scalarTile k (standardCubeDigitSet n k))).Nonempty := htfae.out 1 2
  have h13 : (0 < volume (scalarTile k (standardCubeDigitSet n k))) ↔
      (scalarTile k (standardCubeDigitSet n k) =
          closure (interior (scalarTile k (standardCubeDigitSet n k))) ∧
        volume (frontier (scalarTile k (standardCubeDigitSet n k))) = 0) := htfae.out 1 3
  have h14 : (0 < volume (scalarTile k (standardCubeDigitSet n k))) ↔
      ((∀ t : ℕ, 1 ≤ t → Function.Injective (fun d : Fin t → standardCubeDigitSet n k ↦
          radixExpansionEval k (fun j ↦ (d j : Fin n → ℝ)))) ∧
        IsUniformlyDiscrete (totalRadixExpansionSet k (standardCubeDigitSet n k))) :=
    htfae.out 1 4
  exact ⟨hvol, h12.mp hvol, h13.mp hvol, h14.mp hvol⟩

/-- Positive non-cube witness: on $\mathbb{R}^1$ with $k = 2$, $D = \{0, 3\}$ is a non-contiguous
complete-residue digit set generating a scalar tile of positive volume. -/
theorem scalarTile_noncontiguous_complete_residue_pos :
    0 < volume (scalarTile 2 ({0, fun _ : Fin 1 ↦ (3 : ℝ)})) := by
  have h03 : (0 : Fin 1 → ℝ) ≠ fun _ ↦ (3 : ℝ) := fun h ↦ by
    have := congr_fun h 0; norm_num at this
  have hD_int : IsIntegralVectorSet ({0, fun _ : Fin 1 ↦ (3 : ℝ)} : Set (Fin 1 → ℝ)) := by
    rw [isIntegralVectorSet_iff]; rintro d (rfl | rfl) i; exacts [⟨0, by simp⟩, ⟨3, by simp⟩]
  refine volume_scalarTile_pos_of_complete_residue (n := 1) (k := 2) (by omega)
    (by simp [h03]) hD_int ?_
  rintro a (rfl | rfl) b (rfl | rfl) hmod
  · rfl
  · rcases hmod 0 with ⟨m, hm⟩
    have : (-3 : ℤ) = 2 * m := by exact_mod_cast (by simpa using hm : (-3 : ℝ) = 2 * (m : ℝ))
    omega
  · rcases hmod 0 with ⟨m, hm⟩
    have : (3 : ℤ) = 2 * m := by exact_mod_cast (by simpa using hm : (3 : ℝ) = 2 * (m : ℝ))
    omega
  · rfl

/-- Sharpness witness: on $\mathbb{R}^1$ with $k = 3$, $D = \{0, 1, 3\}$ satisfies $|D| = 3^1$,
$0 \in D$, and $D \subseteq \mathbb{Z}$, yet fails injectivity at $t = 2$, so
$\mathrm{vol}(F(3 I_1, D)) = 0$ and $\mathrm{int}(F(3 I_1, D)) = \emptyset$. -/
theorem scalarTile_duplicate_radix_volume_zero :
    let D : Set (Fin 1 → ℝ) := {0, fun _ ↦ (1 : ℝ), fun _ ↦ (3 : ℝ)}
    D.ncard = 3 ^ 1 ∧ (0 : Fin 1 → ℝ) ∈ D ∧ IsIntegralVectorSet D ∧
      ¬ Function.Injective (fun d : Fin 2 → D ↦
        radixExpansionEval 3 (fun j ↦ (d j : Fin 1 → ℝ))) ∧
      volume (scalarTile 3 D) = 0 ∧ interior (scalarTile 3 D) = ∅ := by
  let v0 : Fin 1 → ℝ := 0; let v1 : Fin 1 → ℝ := fun _ ↦ 1; let v3 : Fin 1 → ℝ := fun _ ↦ 3
  let D : Set (Fin 1 → ℝ) := {v0, v1, v3}
  have h01 : v0 ≠ v1 := fun h ↦ by have := congr_fun h 0; norm_num [v0, v1] at this
  have h03 : v0 ≠ v3 := fun h ↦ by have := congr_fun h 0; norm_num [v0, v3] at this
  have h13 : v1 ≠ v3 := fun h ↦ by have := congr_fun h 0; norm_num [v1, v3] at this
  have hcard : D.ncard = 3 ^ 1 := by
    rw [ncard_insert_of_notMem (by simp [h01, h03]), ncard_insert_of_notMem (by simp [h13]),
      ncard_singleton]; norm_num
  have h0 : v0 ∈ D := by simp [D]
  have hD_int : IsIntegralVectorSet D := by
    rw [isIntegralVectorSet_iff]; rintro d (rfl | rfl | rfl) i
    exacts [⟨0, by simp [v0]⟩, ⟨1, by simp [v1]⟩, ⟨3, by simp [v3]⟩]
  have hninj : ¬ Function.Injective (fun d : Fin 2 → D ↦
      radixExpansionEval 3 (fun j ↦ (d j : Fin 1 → ℝ))) := fun hinj ↦ by
    let d₁ : Fin 2 → D := ![⟨v3, by simp [D]⟩, ⟨v0, by simp [D]⟩]
    let d₂ : Fin 2 → D := ![⟨v0, by simp [D]⟩, ⟨v1, by simp [D]⟩]
    have heval : radixExpansionEval 3 (fun j ↦ (d₁ j : Fin 1 → ℝ)) =
        radixExpansionEval 3 (fun j ↦ (d₂ j : Fin 1 → ℝ)) := by
      ext i; simp [radixExpansionEval, Fin.sum_univ_two, d₁, d₂, v0, v1, v3]
    exact h03 (by simpa [d₁, d₂] using
      (congrArg (fun f : Fin 2 → D ↦ (f 0 : Fin 1 → ℝ)) (hinj heval)).symm)
  have htfae := scalarTile_tfae (n := 1) (k := 3) (by omega) hcard h0
  have h14 : (0 < volume (scalarTile 3 D)) ↔
      ((∀ t : ℕ, 1 ≤ t → Function.Injective (fun d : Fin t → D ↦
          radixExpansionEval 3 (fun j ↦ (d j : Fin 1 → ℝ)))) ∧
        IsUniformlyDiscrete (totalRadixExpansionSet 3 D)) := htfae.out 1 4
  have h24 : (interior (scalarTile 3 D)).Nonempty ↔
      ((∀ t : ℕ, 1 ≤ t → Function.Injective (fun d : Fin t → D ↦
          radixExpansionEval 3 (fun j ↦ (d j : Fin 1 → ℝ)))) ∧
        IsUniformlyDiscrete (totalRadixExpansionSet 3 D)) := htfae.out 2 4
  exact ⟨hcard, h0, hD_int, hninj,
    le_zero_iff.mp (not_lt.mp fun hv ↦ hninj ((h14.mp hv).1 2 (by omega))),
    Set.not_nonempty_iff_eq_empty.mp fun hi ↦ hninj ((h24.mp hi).1 2 (by omega))⟩

/-- Sharpness witness for `Dynamics.scalarTile_ncard_lt_volume_zero`: on $\mathbb{R}^1$ with
$k = 3$, $D = \{0, 2\}$ has $|D| = 2 < 3^1$ and $\mathrm{vol}(F(3 I_1, D)) = 0$. -/
theorem scalarTile_cantor_volume_zero :
    volume (scalarTile 3 ({0, fun _ : Fin 1 ↦ (2 : ℝ)})) = 0 := by
  have h02 : (0 : Fin 1 → ℝ) ≠ fun _ ↦ (2 : ℝ) := fun h ↦ by
    have := congr_fun h 0; norm_num at this
  exact scalarTile_ncard_lt_volume_zero (n := 1) (k := 3) (by omega)
    ((Set.finite_singleton _).insert _) (by simp [h02])

/-- Positive witness for `Dynamics.IsUniformlyDiscrete`: the integer points in $\mathbb{R}^1$. -/
theorem isUniformlyDiscrete_int_range :
    IsUniformlyDiscrete (Set.range (fun m : ℤ ↦ fun _ : Fin 1 ↦ (m : ℝ))) :=
  isUniformlyDiscrete_of_isIntegralVectorSet (by
    rw [isIntegralVectorSet_iff]; rintro _ ⟨m, rfl⟩ _; exact ⟨m, rfl⟩)

/-- Negative witness for `Dynamics.IsUniformlyDiscrete`: $\{(m + 1)^{-1} \mid m \in \mathbb{N}\}$
in $\mathbb{R}^1$ is not uniformly discrete. -/
theorem not_isUniformlyDiscrete_inv_succ :
    ¬ IsUniformlyDiscrete (Set.range (fun m : ℕ ↦ fun _ : Fin 1 ↦ ((m + 1 : ℝ)⁻¹))) := by
  rw [isUniformlyDiscrete_iff]; rintro ⟨δ, hδ, hsep⟩
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  rcases hsep (fun _ ↦ ((m + 1 : ℝ)⁻¹)) ⟨m, rfl⟩
      (fun _ ↦ (((m + 1 : ℕ) + 1 : ℝ)⁻¹)) ⟨m + 1, rfl⟩ with heq | hlt
  · have hinv : (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) + 1 := inv_injective (congr_fun heq 0)
    have : (m : ℝ) + 1 < ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
    exact absurd hinv this.ne
  · rw [dist_eq_norm, show (fun _ : Fin 1 ↦ (m + 1 : ℝ)⁻¹) - (fun _ ↦ (((m + 1 : ℕ) + 1 : ℝ)⁻¹)) =
        fun _ ↦ ((m : ℝ) + 1)⁻¹ - (((m + 1 : ℕ) : ℝ) + 1)⁻¹ from rfl, pi_norm_const] at hlt
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hsub_pos : (0 : ℝ) < ((m : ℝ) + 1)⁻¹ - (((m + 1 : ℕ) : ℝ) + 1)⁻¹ :=
      sub_pos.mpr (inv_strictAnti₀ hm1 (by push_cast; linarith))
    rw [Real.norm_of_nonneg hsub_pos.le] at hlt
    have hle : ((m : ℝ) + 1)⁻¹ - (((m + 1 : ℕ) : ℝ) + 1)⁻¹ ≤ 1 / ((m : ℝ) + 1) := by
      rw [one_div]; exact sub_le_self _ (inv_nonneg.mpr (by positivity))
    linarith

end LagariasWangScalarTile

end Dynamics
