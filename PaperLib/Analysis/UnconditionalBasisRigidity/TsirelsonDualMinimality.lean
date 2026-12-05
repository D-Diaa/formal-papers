module

public import PaperLib.Analysis.UnconditionalBasisRigidity.TsirelsonTightness

/-!
# Minimality of the Dual Tsirelson Space `T*` (Casazza–Johnson–Tzafriri Theorem)

This module proves under standard Lean axioms that the dual Tsirelson space `TsirelsonDual 𝕜 ⊤`
($\mathcal{T}_*^{(\infty)}(\mathbb{K}) \cong \mathcal{T}(\mathbb{K})^*$) is a minimal Banach space
over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$:

1. **Finite-interval $\ell^\infty$-universality in admissible coordinate blocks**:
   for every interval $[a, b)$ ($1 \le a < b$), an explicit finite grid in the unit ball of
   $\mathrm{span}\{\mathbf{t}_n : n \in [a, b)\} \subseteq \mathcal{T}(\mathbb{K})$ approximates
   every unit vector within $1 / 4$, while any $M$ strictly increasing coordinates in $[M, \infty)$
   are $2$-equivalent to $\ell^1_M$ in $\mathcal{T}(\mathbb{K})$.
2. **Coordinate-subspace quotient and adjoint embedding**:
   for every strictly increasing sequence $p \colon \mathbb{N} \to \mathbb{N}$, weaving successive
   primal intervals $[N_k, N_{k + 1})$ with admissible $\mathrm{range}(p)$-blocks
   $\mathcal{B}_k \subseteq [N_{k + 1}, N_{k + 2})$ constructs a bounded linear operator
   $Q \colon \mathcal{T}(\mathbb{K}) \to \mathcal{T}(\mathbb{K})$ vanishing outside
   $\mathrm{range}(p)$ whose dual transpose embeds `TsirelsonDual 𝕜 ⊤` isomorphically into
   `(unconditionalBasis 𝕜 ⊤).basisSpan (Set.range p)`
   (`TsirelsonDual.embedsInto_basisSpan_range_top`).
3. **Casazza–Johnson–Tzafriri minimality (`TsirelsonDual.isMinimal_top`)**:
   combining Bessaga–Pełczyński block extraction with Casazza–Shura dual minimum-support block
   equivalence (`TsirelsonDual.areEquivalentSeq_of_block`) embeds `TsirelsonDual 𝕜 ⊤` into every
   closed infinite-dimensional subspace of itself.

## Main declarations

- `TsirelsonDual.embedsInto_basisSpan_range_top`
- `TsirelsonDual.isMinimal_top`

## Source correspondence

References: P. G. Casazza, W. B. Johnson, and L. Tzafriri, *On Tsirelson's space*, Israel J. Math.
**47** (1984), 81–98, Theorem 6; P. G. Casazza and T. J. Shura, *Tsirelson's Space*, Lecture Notes
in Math. **1363**, Springer, 1989, Theorem II.4 and Theorem VI.b.4.
-/

public section

noncomputable section

open Filter Function Set Topology
open scoped BigOperators ENNReal NNReal Tsirelson

namespace TsirelsonDual

section GridApproximation

private def gridScalar (L : ℕ) (q : Fin L) : ℝ :=
  -1 + (2 * (q.1 : ℝ) + 1) / (L : ℝ)

private def gridBucket {L : ℕ} (hL : 1 ≤ L) (x : ℝ) : Fin L :=
  ⟨min (L - 1) ⌊(x + 1) * (L : ℝ) / 2⌋₊, by omega⟩

private lemma abs_sub_gridScalar_le {L : ℕ} (hL : 1 ≤ L) {x : ℝ} (hx : |x| ≤ 1) :
    |x - gridScalar L (gridBucket hL x)| ≤ 1 / (L : ℝ) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  obtain ⟨hx_lo, hx_hi⟩ := abs_le.1 hx
  set u : ℝ := (x + 1) * (L : ℝ) / 2
  have hu_nn : 0 ≤ u := div_nonneg (mul_nonneg (by linarith) hLpos.le) (by norm_num)
  have hu_le : u ≤ (L : ℝ) := by rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]; nlinarith
  set k : ℕ := ⌊u⌋₊
  by_cases hk : k ≤ L - 1
  · have hmin : (gridBucket hL x).1 = k := Nat.min_eq_right hk
    have hfl_le : (k : ℝ) ≤ u := Nat.floor_le hu_nn
    have hlt_fl : u < (k : ℝ) + 1 := Nat.lt_floor_add_one u
    rw [gridScalar, hmin, abs_le]
    have hux : x = -1 + 2 * u / (L : ℝ) := by dsimp only [u]; field_simp [hLpos.ne']; ring
    have hdiff : x - (-1 + (2 * (k : ℝ) + 1) / (L : ℝ)) =
        (2 * u - (2 * (k : ℝ) + 1)) / (L : ℝ) := by rw [hux]; ring
    rw [hdiff]
    constructor
    · rw [← neg_div, div_le_div_iff_of_pos_right hLpos]; linarith
    · rw [div_le_div_iff_of_pos_right hLpos]; linarith
  · have hkL : L ≤ k := by omega
    have hmin : (gridBucket hL x).1 = L - 1 := Nat.min_eq_left (by omega : L - 1 ≤ k)
    have hu_eq : u = (L : ℝ) :=
      le_antisymm hu_le ((Nat.cast_le.2 hkL).trans (Nat.floor_le hu_nn))
    have hx1 : x = 1 := by
      have h2 : (x + 1) * (L : ℝ) / 2 = L := hu_eq
      have : (x + 1) * (L : ℝ) = 2 * (L : ℝ) := by linarith
      nlinarith
    have hLm1 : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by rw [Nat.cast_sub hL, Nat.cast_one]
    rw [gridScalar, hmin, hx1, hLm1]
    have hval : 1 - (-1 + (2 * ((L : ℝ) - 1) + 1) / (L : ℝ)) = 1 / (L : ℝ) := by
      field_simp [hLpos.ne']; ring
    rw [hval, abs_of_pos (div_pos zero_lt_one hLpos)]

private def rcGridVal (𝕜 : Type*) [RCLike 𝕜] (L : ℕ) (q : Fin L × Fin L) : 𝕜 :=
  (gridScalar L q.1 : 𝕜) + (gridScalar L q.2 : 𝕜) * RCLike.I

private def rcGridBucket {𝕜 : Type*} [RCLike 𝕜] {L : ℕ} (hL : 1 ≤ L) (z : 𝕜) :
    Fin L × Fin L :=
  (gridBucket hL (RCLike.re z), gridBucket hL (RCLike.im z))

private lemma norm_sub_rcGridVal_le {𝕜 : Type*} [RCLike 𝕜] {L : ℕ} (hL : 1 ≤ L)
    {z : 𝕜} (hz : ‖z‖ ≤ 1) :
    ‖z - rcGridVal 𝕜 L (rcGridBucket hL z)‖ ≤ 2 / (L : ℝ) := by
  have hre : |RCLike.re z| ≤ 1 := (RCLike.abs_re_le_norm z).trans hz
  have him : |RCLike.im z| ≤ 1 := (RCLike.abs_im_le_norm z).trans hz
  have hI : ‖(RCLike.I : 𝕜)‖ ≤ 1 := by
    by_cases h0 : (RCLike.I : 𝕜) = 0
    · simp [h0]
    · rw [RCLike.norm_I_of_ne_zero h0]
  set dr : ℝ := RCLike.re z - gridScalar L (gridBucket hL (RCLike.re z))
  set di : ℝ := RCLike.im z - gridScalar L (gridBucket hL (RCLike.im z))
  have hsplit : z - rcGridVal 𝕜 L (rcGridBucket hL z) = (dr : 𝕜) + (di : 𝕜) * RCLike.I := by
    have hz_eq : z = (RCLike.re z : 𝕜) + (RCLike.im z : 𝕜) * RCLike.I := (RCLike.re_add_im z).symm
    dsimp only [rcGridVal, rcGridBucket, dr, di]; push_cast; linear_combination hz_eq
  rw [hsplit]
  calc ‖(dr : 𝕜) + (di : 𝕜) * RCLike.I‖
      ≤ ‖(dr : 𝕜)‖ + ‖(di : 𝕜) * RCLike.I‖ := norm_add_le _ _
    _ = |dr| + |di| * ‖(RCLike.I : 𝕜)‖ := by rw [RCLike.norm_ofReal, norm_mul, RCLike.norm_ofReal]
    _ ≤ 1 / (L : ℝ) + (1 / (L : ℝ)) * 1 :=
        add_le_add (abs_sub_gridScalar_le hL hre)
          (mul_le_mul (abs_sub_gridScalar_le hL him) hI (norm_nonneg _)
            (div_nonneg zero_le_one (Nat.cast_nonneg L)))
    _ = 2 / (L : ℝ) := by ring

private abbrev IntervalGridIdx (a b : ℕ) : Type :=
  Fin (b - a) → Fin (16 * (b - a)) × Fin (16 * (b - a))

private def intervalNetCard (a b : ℕ) : ℕ := (16 * (b - a)) ^ (2 * (b - a))

private lemma card_intervalGridIdx (a b : ℕ) :
    Fintype.card (IntervalGridIdx a b) = intervalNetCard a b := by
  simp only [IntervalGridIdx, intervalNetCard, Fintype.card_fun, Fintype.card_prod,
    Fintype.card_fin, ← pow_two, ← pow_mul, mul_comm 2 (b - a)]

private lemma one_le_intervalNetCard {a b : ℕ} (hab : a < b) : 1 ≤ intervalNetCard a b :=
  Nat.one_le_pow _ _ (by omega)

private def intervalRawVec (𝕜 : Type*) [RCLike 𝕜] (a b : ℕ)
    (q : IntervalGridIdx a b) : TsirelsonSpace 𝕜 :=
  ∑ r : Fin (b - a),
    rcGridVal 𝕜 (16 * (b - a)) (q r) • TsirelsonConvexified.basisVec 𝕜 1 (a + r.1)

private def intervalNetVec (𝕜 : Type*) [RCLike 𝕜] (a b : ℕ)
    (m : Fin (intervalNetCard a b)) : TsirelsonSpace 𝕜 :=
  let raw := intervalRawVec 𝕜 a b ((Fintype.equivFinOfCardEq (card_intervalGridIdx a b)).symm m)
  (((max 1 ‖raw‖ : ℝ) : 𝕜)⁻¹) • raw

private lemma norm_intervalNetVec_le {𝕜 : Type*} [RCLike 𝕜] (a b : ℕ)
    (m : Fin (intervalNetCard a b)) : ‖intervalNetVec 𝕜 a b m‖ ≤ 1 := by
  dsimp only [intervalNetVec]
  set raw := intervalRawVec 𝕜 a b ((Fintype.equivFinOfCardEq (card_intervalGridIdx a b)).symm m)
  have hm_pos : (0 : ℝ) < max 1 ‖raw‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hm_pos]
  exact (inv_mul_le_iff₀ hm_pos).2 ((le_max_right 1 ‖raw‖).trans_eq (mul_one _).symm)

private lemma intervalNetVec_supp {𝕜 : Type*} [RCLike 𝕜] {a b : ℕ}
    (m : Fin (intervalNetCard a b)) {n : ℕ} (hn : n ∉ Finset.Ico a b) :
    intervalNetVec 𝕜 a b m n = 0 := by
  dsimp only [intervalNetVec, intervalRawVec]
  rw [TsirelsonConvexified.smul_apply, TsirelsonConvexified.finset_sum_apply]
  have hsum0 : ∑ r : Fin (b - a), (rcGridVal 𝕜 (16 * (b - a))
      (((Fintype.equivFinOfCardEq (card_intervalGridIdx a b)).symm m) r) •
      TsirelsonConvexified.basisVec 𝕜 1 (a + r.1)) n = 0 :=
    Finset.sum_eq_zero fun r _ ↦ by
      have hne : n ≠ a + r.1 := fun h ↦ hn (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
      simp [TsirelsonConvexified.smul_apply, TsirelsonConvexified.basisVec_apply, hne]
  rw [hsum0, mul_zero]

private lemma exists_intervalNetVec_approx {𝕜 : Type*} [RCLike 𝕜] {a b : ℕ} (hab : a < b)
    {y : TsirelsonSpace 𝕜} (hy_norm : ‖y‖ = 1)
    (hy_supp : ∀ n, n ∉ Finset.Ico a b → y n = 0) :
    ∃ m : Fin (intervalNetCard a b), ‖y - intervalNetVec 𝕜 a b m‖ ≤ 1 / 4 := by
  have hL : 1 ≤ 16 * (b - a) := by omega
  let q : IntervalGridIdx a b := fun r ↦ rcGridBucket hL (y (a + r.1))
  let m : Fin (intervalNetCard a b) := Fintype.equivFinOfCardEq (card_intervalGridIdx a b) q
  refine ⟨m, ?_⟩
  have hsymm : (Fintype.equivFinOfCardEq (card_intervalGridIdx a b)).symm m = q :=
    Equiv.symm_apply_apply _ q
  have hy_eq : y =
      ∑ r : Fin (b - a), y (a + r.1) • TsirelsonConvexified.basisVec 𝕜 1 (a + r.1) := by
    ext n
    rw [TsirelsonConvexified.finset_sum_apply]
    by_cases hn : n ∈ Finset.Ico a b
    · obtain ⟨hna, hnb⟩ := Finset.mem_Ico.1 hn
      let r₀ : Fin (b - a) := ⟨n - a, by omega⟩
      rw [Finset.sum_eq_single r₀]
      · simp [r₀, TsirelsonConvexified.smul_apply, TsirelsonConvexified.basisVec_apply,
          Nat.add_sub_of_le hna]
      · intro r _ hrne
        have hne : n ≠ a + r.1 := fun h ↦ hrne (Fin.ext (by dsimp [r₀]; omega))
        simp [TsirelsonConvexified.smul_apply, TsirelsonConvexified.basisVec_apply, hne]
      · intro h; exact absurd (Finset.mem_univ r₀) h
    · rw [hy_supp n hn]; symm
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have hne : n ≠ a + r.1 := fun h ↦ hn (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
      simp [TsirelsonConvexified.smul_apply, TsirelsonConvexified.basisVec_apply, hne]
  let raw := intervalRawVec 𝕜 a b q
  have hraw_dist : ‖y - raw‖ ≤ 1 / 8 := by
    have hsub : y - raw = ∑ r : Fin (b - a),
        (y (a + r.1) - rcGridVal 𝕜 (16 * (b - a)) (q r)) •
          TsirelsonConvexified.basisVec 𝕜 1 (a + r.1) := by
      conv_lhs => rw [hy_eq]
      dsimp only [raw, intervalRawVec]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ (sub_smul _ _ _).symm
    rw [hsub]
    have hlen_pos : (0 : ℝ) < ((b - a : ℕ) : ℝ) := by exact_mod_cast (show 0 < b - a by omega)
    calc ‖∑ r : Fin (b - a),
            (y (a + r.1) - rcGridVal 𝕜 (16 * (b - a)) (q r)) •
              TsirelsonConvexified.basisVec 𝕜 1 (a + r.1)‖
        ≤ ∑ r : Fin (b - a),
            ‖(y (a + r.1) - rcGridVal 𝕜 (16 * (b - a)) (q r)) •
              TsirelsonConvexified.basisVec 𝕜 1 (a + r.1)‖ := norm_sum_le _ _
      _ ≤ ∑ _r : Fin (b - a), (2 / ((16 * (b - a) : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          rw [norm_smul, TsirelsonConvexified.norm_basisVec, mul_one]
          exact norm_sub_rcGridVal_le hL
            ((TsirelsonConvexified.coord_norm_le_norm y _).trans_eq hy_norm)
      _ = 1 / 8 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_mul, Nat.cast_ofNat]
          field_simp [hlen_pos.ne']; ring
  have hraw_le : ‖raw‖ ≤ 9 / 8 := by linarith [norm_sub_norm_le raw y, norm_sub_rev y raw]
  have hnet_eq : intervalNetVec 𝕜 a b m = (((max 1 ‖raw‖ : ℝ) : 𝕜)⁻¹) • raw := by
    simp only [intervalNetVec, hsymm, raw]
  have hscale_dist : ‖raw - intervalNetVec 𝕜 a b m‖ ≤ 1 / 8 := by
    rw [hnet_eq]
    set s : ℝ := max 1 ‖raw‖
    have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖raw‖)
    have hs_le : s ≤ 9 / 8 := max_le (by norm_num) hraw_le
    have hfactor : raw - ((s : 𝕜)⁻¹) • raw = (((s - 1) / s : ℝ) : 𝕜) • raw := by
      have hs0 : (s : 𝕜) ≠ 0 := mod_cast hs_pos.ne'
      ext n; simp only [TsirelsonConvexified.sub_apply, TsirelsonConvexified.smul_apply]
      push_cast; field_simp [hs0]
    rw [hfactor, norm_smul, RCLike.norm_ofReal,
      abs_of_nonneg (div_nonneg (by linarith [le_max_left 1 ‖raw‖]) hs_pos.le),
      div_mul_eq_mul_div, div_le_iff₀ hs_pos]
    nlinarith [le_max_right 1 ‖raw‖, norm_nonneg raw]
  calc ‖y - intervalNetVec 𝕜 a b m‖
      = ‖(y - raw) + (raw - intervalNetVec 𝕜 a b m)‖ := by abel_nf
    _ ≤ ‖y - raw‖ + ‖raw - intervalNetVec 𝕜 a b m‖ := norm_add_le _ _
    _ ≤ 1 / 8 + 1 / 8 := add_le_add hraw_dist hscale_dist
    _ = 1 / 4 := by norm_num

end GridApproximation

section BlockHelpers

private lemma unnorm_primal_block_bounds {𝕜 : Type*} [RCLike 𝕜]
    {pMin qMax : ℕ → ℕ} (hpq : ∀ k : ℕ, pMin k ≤ qMax k ∧ qMax k < pMin (k + 1))
    {w : ℕ → TsirelsonSpace 𝕜}
    (hw_supp : ∀ k n, n ∉ Finset.Icc (pMin k) (qMax k) → w k n = 0) (s : Finset ℕ) :
    ‖∑ k ∈ s, (‖w k‖ : 𝕜) • TsirelsonConvexified.basisVec 𝕜 1 (pMin k)‖ ≤
        7 * ‖∑ k ∈ s, w k‖ ∧
      ‖∑ k ∈ s, w k‖ ≤
        109 * ‖∑ k ∈ s, (‖w k‖ : 𝕜) • TsirelsonConvexified.basisVec 𝕜 1 (pMin k)‖ := by
  classical
  let y : ℕ → TsirelsonSpace 𝕜 := fun k ↦
    if w k = 0 then TsirelsonConvexified.basisVec 𝕜 1 (pMin k)
    else (((‖w k‖ : ℝ) : 𝕜)⁻¹) • w k
  have hy_norm : ∀ k, ‖y k‖ = 1 := fun k ↦ by
    dsimp only [y]; split_ifs with hw
    · simp
    · have hpos : 0 < ‖w k‖ := norm_pos_iff.2 hw
      rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
  have hy_supp : ∀ k n, n ∉ Finset.Icc (pMin k) (qMax k) → y k n = 0 := fun k n hn ↦ by
    dsimp only [y]; split_ifs with hw
    · have hne : n ≠ pMin k := fun h ↦ hn (by rw [h]; exact Finset.left_mem_Icc.2 (hpq k).1)
      simp [TsirelsonConvexified.basisVec_apply, hne]
    · rw [TsirelsonConvexified.smul_apply, hw_supp k n hn, mul_zero]
  have hw_eq (k : ℕ) : w k = (‖w k‖ : 𝕜) • y k := by
    dsimp only [y]; split_ifs with hw
    · simp [hw]
    · have hpos : (‖w k‖ : 𝕜) ≠ 0 := mod_cast (norm_pos_iff.2 hw).ne'
      rw [smul_smul, mul_inv_cancel₀ hpos, one_smul]
  have hb := TsirelsonConvexified.norm_sum_block_minSupp_bounds hpq hy_norm hy_supp
    s (fun k ↦ (‖w k‖ : 𝕜))
  simp only [div_one, Real.rpow_one] at hb
  rw [show (1 + 6 : ℝ) = 7 by norm_num, show (1 + 108 : ℝ) = 109 by norm_num,
    inv_mul_le_iff₀ (by norm_num : (0 : ℝ) < 7)] at hb
  simpa only [← hw_eq] using hb

private lemma unnorm_dual_block_bounds {𝕜 : Type*} [RCLike 𝕜]
    {pMin qMax : ℕ → ℕ} (hpq : ∀ k : ℕ, pMin k ≤ qMax k ∧ qMax k < pMin (k + 1))
    {Ψ : ℕ → StrongDual 𝕜 (TsirelsonSpace 𝕜)}
    (hΨ_supp : ∀ k n, n ∉ Finset.Icc (pMin k) (qMax k) →
      Ψ k (TsirelsonConvexified.basisVec 𝕜 1 n) = 0) (s : Finset ℕ) :
    ‖∑ k ∈ s, (‖Ψ k‖ : 𝕜) • TsirelsonConvexified.coordCLM 𝕜 1 (pMin k)‖ ≤ 218 * ‖∑ k ∈ s, Ψ k‖ ∧
      ‖∑ k ∈ s, Ψ k‖ ≤ 7 * ‖∑ k ∈ s, (‖Ψ k‖ : 𝕜) • TsirelsonConvexified.coordCLM 𝕜 1 (pMin k)‖ := by
  classical
  let z : ℕ → StrongDual 𝕜 (TsirelsonSpace 𝕜) := fun k ↦
    if Ψ k = 0 then TsirelsonConvexified.coordCLM 𝕜 1 (pMin k) else (((‖Ψ k‖ : ℝ) : 𝕜)⁻¹) • Ψ k
  have hz_norm : ∀ k, ‖z k‖ = 1 := fun k ↦ by
    dsimp only [z]; split_ifs with h0; · simp
    have hpos : 0 < ‖Ψ k‖ := norm_pos_iff.2 h0
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
  have hz_supp : ∀ k n, n ∉ Finset.Icc (pMin k) (qMax k) →
      z k (TsirelsonConvexified.basisVec 𝕜 1 n) = 0 := fun k n hn ↦ by
    dsimp only [z]; split_ifs with h0
    · have hne : pMin k ≠ n := fun h ↦ hn (by rw [← h]; exact Finset.left_mem_Icc.2 (hpq k).1)
      simp [TsirelsonConvexified.coordCLM_apply, TsirelsonConvexified.basisVec_apply, hne]
    · simp [hΨ_supp k n hn]
  have hΨ_eq (k : ℕ) : Ψ k = (‖Ψ k‖ : 𝕜) • z k := by
    dsimp only [z]; split_ifs with h0; · simp [h0]
    have hpos : (‖Ψ k‖ : 𝕜) ≠ 0 := mod_cast (norm_pos_iff.2 h0).ne'
    rw [smul_smul, mul_inv_cancel₀ hpos, one_smul]
  have hb := TsirelsonConvexified.norm_sum_dual_block_minSupp_bounds hpq hz_norm hz_supp
    s (fun k ↦ (‖Ψ k‖ : 𝕜))
  simp only [div_one, Real.rpow_one] at hb
  rw [show (2 * (1 + 108) : ℝ) = 218 by norm_num, show (1 + 6 : ℝ) = 7 by norm_num,
    inv_mul_le_iff₀ (by norm_num : (0 : ℝ) < 218)] at hb
  simpa only [← hΨ_eq] using hb

private lemma norm_sum_norm_coord_basisVec_le {𝕜 : Type*} [RCLike 𝕜] {φ : ℕ → ℕ}
    (hφ : Injective φ) (s : Finset ℕ) (x : TsirelsonSpace 𝕜) :
    ‖∑ k ∈ s, (‖x (φ k)‖ : 𝕜) • TsirelsonConvexified.basisVec 𝕜 1 (φ k)‖ ≤ ‖x‖ :=
  TsirelsonConvexified.norm_le_of_norm_coord_le fun n ↦ by
    rw [TsirelsonConvexified.finset_sum_apply]
    by_cases hex : ∃ k₀ ∈ s, n = φ k₀
    · obtain ⟨k₀, hk₀, rfl⟩ := hex
      rw [Finset.sum_eq_single k₀
        (fun k _ hne ↦ by
          simp [TsirelsonConvexified.smul_apply, TsirelsonConvexified.basisVec_apply,
            hφ.ne hne.symm])
        (fun h ↦ absurd hk₀ h)]
      simp [TsirelsonConvexified.smul_apply, TsirelsonConvexified.basisVec_apply]
    · push Not at hex
      rw [Finset.sum_eq_zero fun k hk ↦ by
        simp [TsirelsonConvexified.smul_apply, TsirelsonConvexified.basisVec_apply,
          hex k hk], norm_zero]
      exact norm_nonneg _

end BlockHelpers

section QuotientConstruction

private lemma sum_coord_le_two_mul_norm_of_admissible {𝕜 : Type*} [RCLike 𝕜] {M : ℕ}
    (hM : 1 ≤ M) {j : Fin M → ℕ} (hj_mono : StrictMono j)
    (hj0 : M ≤ j ⟨0, hM⟩) (x : TsirelsonSpace 𝕜) :
    ∑ m : Fin M, ‖x (j m)‖ ≤
      2 * ‖(TsirelsonConvexified.unconditionalBasis 𝕜 1).proj (Finset.univ.image j) x‖ := by
  let z := (TsirelsonConvexified.unconditionalBasis 𝕜 1).proj (Finset.univ.image j) x
  let E : Fin M → Finset ℕ := fun m ↦ {j m}
  have hE : Tsirelson.IsAdmissible E :=
    (Tsirelson.isAdmissible_iff E).2 ⟨hM, fun _ ↦ Finset.singleton_nonempty _,
      fun m n hn ↦ by
        rw [Finset.mem_singleton.1 hn]
        exact hj0.trans (hj_mono.monotone (Nat.zero_le m.1 : (⟨0, hM⟩ : Fin M) ≤ m)),
      fun hlt a ha b hb ↦ by
        rw [Finset.mem_singleton.1 ha, Finset.mem_singleton.1 hb]; exact hj_mono hlt⟩
  let term (k : ℕ) (E' : Fin k → Finset ℕ) : ℝ≥0∞ :=
    ((1 / 2 : ℝ≥0∞) *
      ∑ i : Fin k, (Tsirelson.convexENorm 1 (Tsirelson.restrict (E' i) z)) ^ (1 : ℝ)) ^
        (1 / (1 : ℝ))
  have hstep1 : term M E ≤ ⨆ (_ : Tsirelson.IsAdmissible E), term M E :=
    le_iSup (fun _ : Tsirelson.IsAdmissible E ↦ term M E) hE
  have hstep2 : (⨆ (_ : Tsirelson.IsAdmissible E), term M E) ≤
      ⨆ (E' : Fin M → Finset ℕ) (_ : Tsirelson.IsAdmissible E'), term M E' :=
    le_iSup (fun E' : Fin M → Finset ℕ ↦ ⨆ (_ : Tsirelson.IsAdmissible E'), term M E') E
  have hstep3 : (⨆ (E' : Fin M → Finset ℕ) (_ : Tsirelson.IsAdmissible E'), term M E') ≤
      ⨆ (k : ℕ) (E' : Fin k → Finset ℕ) (_ : Tsirelson.IsAdmissible E'), term k E' :=
    le_iSup (fun k : ℕ ↦
      ⨆ (E' : Fin k → Finset ℕ) (_ : Tsirelson.IsAdmissible E'), term k E') M
  have hle : (1 / 2 : ℝ≥0∞) *
      ∑ m : Fin M, Tsirelson.convexENorm 1 (Tsirelson.restrict (E m) z) ≤ ‖z‖ₑ := by
    rw [TsirelsonConvexified.enorm_eq_convexENorm, Tsirelson.convexENorm_eq (p := 1) z]
    have hchain := (hstep1.trans hstep2).trans hstep3
    dsimp only [term] at hchain
    simpa only [div_one, ENNReal.rpow_one] using hchain.trans (le_max_right _ _)
  have hcoord : (1 / 2 : ℝ≥0∞) * ∑ m : Fin M, ‖x (j m)‖ₑ ≤ ‖z‖ₑ := by
    refine (mul_le_mul_right (Finset.sum_le_sum fun m _ ↦ ?_) _).trans hle
    have hmem : j m ∈ Finset.univ.image j := Finset.mem_image_of_mem j (Finset.mem_univ m)
    have hzj : z (j m) = x (j m) := by
      dsimp only [z]
      rw [TsirelsonConvexified.unconditionalBasis_proj_apply, Tsirelson.restrict_apply]
      simp only [hmem, ↓reduceIte]
    have hrz : Tsirelson.restrict (E m) z (j m) = x (j m) := by
      rw [Tsirelson.restrict_apply]; simp only [E, Finset.mem_singleton_self, ↓reduceIte, hzj]
    simpa only [hrz] using Tsirelson.enorm_coord_le_convexENorm (p := 1)
      (Tsirelson.restrict (E m) z) (j m)
  have hto := ENNReal.toReal_mono eNorm_ne_top hcoord
  rw [ENNReal.toReal_mul, toReal_eNorm,
    show ((1 / 2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) by norm_num,
    ENNReal.toReal_sum fun _ _ ↦ eNorm_ne_top] at hto
  simp only [toReal_eNorm] at hto
  linarith

private lemma half_norm_le_dual_admissible_net {𝕜 : Type*} [RCLike 𝕜] {a b : ℕ} (hab : a < b)
    {j : Fin (intervalNetCard a b) → ℕ}
    {g : StrongDual 𝕜 (TsirelsonSpace 𝕜)}
    (hg_supp : ∀ n, n ∉ Finset.Ico a b → g (TsirelsonConvexified.basisVec 𝕜 1 n) = 0)
    {G : StrongDual 𝕜 (TsirelsonSpace 𝕜)}
    (hG_eval : ∀ m : Fin (intervalNetCard a b),
      G (TsirelsonConvexified.basisVec 𝕜 1 (j m)) = g (intervalNetVec 𝕜 a b m)) :
    (1 / 2 : ℝ) * ‖g‖ ≤ ‖G‖ := by
  by_cases hg0 : g = 0
  · simp [hg0]
  · have hex : ∃ u : TsirelsonSpace 𝕜, ‖u‖ ≤ 1 ∧ (3 / 4 : ℝ) * ‖g‖ < ‖g u‖ := by
      by_contra hno
      push Not at hno
      have hle : ‖g‖ ≤ (3 / 4 : ℝ) * ‖g‖ :=
        ContinuousLinearMap.opNorm_le_bound g (by positivity) fun x ↦ by
          by_cases hx : x = 0
          · simp [hx]
          · have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx
            have hu := hno (((‖x‖ : ℝ) : 𝕜)⁻¹ • x) (by
              rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hx_pos,
                inv_mul_cancel₀ hx_pos.ne'])
            rw [map_smul, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hx_pos,
              inv_mul_le_iff₀ hx_pos] at hu
            linarith
      linarith [norm_pos_iff.2 hg0]
    obtain ⟨u, hu_le, hu_gt⟩ := hex
    let P := (TsirelsonConvexified.unconditionalBasis 𝕜 1).proj (Finset.Ico a b)
    let v : TsirelsonSpace 𝕜 := P u
    have hv_le : ‖v‖ ≤ 1 :=
      ((P.le_opNorm u).trans (mul_le_mul
        (TsirelsonConvexified.norm_unconditionalBasis_proj_le 𝕜 1 _)
        hu_le (norm_nonneg _) zero_le_one)).trans_eq (one_mul 1)
    have hgv_gt : (3 / 4 : ℝ) * ‖g‖ < ‖g v‖ :=
      (TsirelsonConvexified.dual_block_eq_comp_proj g (Finset.Ico a b) hg_supp u).symm ▸ hu_gt
    have hv_pos : 0 < ‖v‖ := by
      by_contra h0
      rw [norm_le_zero_iff.1 (not_lt.1 h0), map_zero, norm_zero] at hgv_gt
      linarith [norm_nonneg g]
    let y : TsirelsonSpace 𝕜 := (((‖v‖ : ℝ) : 𝕜)⁻¹) • v
    have hy_norm : ‖y‖ = 1 := by
      rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hv_pos, inv_mul_cancel₀ hv_pos.ne']
    have hy_supp : ∀ n, n ∉ Finset.Ico a b → y n = 0 := fun n hn ↦ by
      dsimp only [y, v, P]
      rw [TsirelsonConvexified.smul_apply, TsirelsonConvexified.unconditionalBasis_proj_apply,
        Tsirelson.restrict_apply]
      simp only [hn, ↓reduceIte, mul_zero]
    have hgy_gt : (3 / 4 : ℝ) * ‖g‖ < ‖g y‖ := by
      rw [show y = (((‖v‖ : ℝ) : 𝕜)⁻¹) • v from rfl, map_smul, norm_smul, norm_inv,
        RCLike.norm_ofReal, abs_of_pos hv_pos]
      exact hgv_gt.trans_le ((one_mul _).symm.le.trans
        (mul_le_mul_of_nonneg_right ((one_le_inv₀ hv_pos).2 hv_le) (norm_nonneg _)))
    obtain ⟨m₀, hm₀⟩ := exists_intervalNetVec_approx hab hy_norm hy_supp
    have hdiff : ‖g y - g (intervalNetVec 𝕜 a b m₀)‖ ≤ (1 / 4 : ℝ) * ‖g‖ := by
      rw [← map_sub]
      exact ((g.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left hm₀ (norm_nonneg g))).trans_eq (by ring)
    have hgm₀ : (1 / 2 : ℝ) * ‖g‖ ≤ ‖g (intervalNetVec 𝕜 a b m₀)‖ := by
      linarith [norm_sub_norm_le (g y) (g (intervalNetVec 𝕜 a b m₀))]
    calc (1 / 2 : ℝ) * ‖g‖ ≤ ‖g (intervalNetVec 𝕜 a b m₀)‖ := hgm₀
      _ = ‖G (TsirelsonConvexified.basisVec 𝕜 1 (j m₀))‖ := by rw [hG_eval m₀]
      _ ≤ ‖G‖ * ‖TsirelsonConvexified.basisVec 𝕜 1 (j m₀)‖ := G.le_opNorm _
      _ = ‖G‖ := by rw [TsirelsonConvexified.norm_basisVec, mul_one]

private def cjtState (p : ℕ → ℕ) (hp : StrictMono p) :
    ℕ → { s : ℕ × ℕ // 1 ≤ s.1 ∧ s.1 < s.2 }
  | 0 => ⟨(1, max 2 (p 0 + 1)), ⟨le_rfl, by omega⟩⟩
  | k + 1 =>
    let prev := cjtState p hp k; let a := prev.1.1; let b := prev.1.2
    let M := intervalNetCard a b; have hM1 : 1 ≤ M := one_le_intervalNetCard prev.2.2
    let lastIdx := p (max b M + (M - 1))
    have hb_last : b ≤ lastIdx :=
      ((le_max_left b M).trans (Nat.le_add_right _ _)).trans (hp.id_le _)
    ⟨(b, lastIdx + 1), ⟨by omega, by omega⟩⟩

private def cjtCut (p : ℕ → ℕ) (hp : StrictMono p) (k : ℕ) : ℕ := (cjtState p hp k).1.1

private lemma cjtCut_zero (p : ℕ → ℕ) (hp : StrictMono p) : cjtCut p hp 0 = 1 := rfl

private lemma cjtCut_one (p : ℕ → ℕ) (hp : StrictMono p) : cjtCut p hp 1 = max 2 (p 0 + 1) := rfl

private lemma cjtCut_lt_succ (p : ℕ → ℕ) (hp : StrictMono p) (k : ℕ) :
    cjtCut p hp k < cjtCut p hp (k + 1) := (cjtState p hp k).2.2

private lemma cjtCut_strictMono (p : ℕ → ℕ) (hp : StrictMono p) : StrictMono (cjtCut p hp) :=
  strictMono_nat_of_lt_succ (cjtCut_lt_succ p hp)

private lemma add_one_le_cjtCut (p : ℕ → ℕ) (hp : StrictMono p) (k : ℕ) :
    k + 1 ≤ cjtCut p hp k := by
  induction k with
  | zero => exact le_rfl
  | succ k _ => have := cjtCut_lt_succ p hp k; omega

private def cjtCard (p : ℕ → ℕ) (hp : StrictMono p) (k : ℕ) : ℕ :=
  intervalNetCard (cjtCut p hp k) (cjtCut p hp (k + 1))

private lemma one_le_cjtCard (p : ℕ → ℕ) (hp : StrictMono p) (k : ℕ) : 1 ≤ cjtCard p hp k :=
  one_le_intervalNetCard (cjtCut_lt_succ p hp k)

private def cjtSlot (p : ℕ → ℕ) (hp : StrictMono p) (k : ℕ) (m : Fin (cjtCard p hp k)) : ℕ :=
  p (max (cjtCut p hp (k + 1)) (cjtCard p hp k) + m.1)

private lemma cjtSlot_strictMono (p : ℕ → ℕ) (hp : StrictMono p) (k : ℕ) :
    StrictMono (cjtSlot p hp k) := fun _ _ hlt ↦ hp (Nat.add_lt_add_left hlt _)

private lemma cjtCut_succ_le_cjtSlot (p : ℕ → ℕ) (hp : StrictMono p) (k : ℕ)
    (m : Fin (cjtCard p hp k)) : cjtCut p hp (k + 1) ≤ cjtSlot p hp k m :=
  ((le_max_left _ _).trans (Nat.le_add_right _ _)).trans (hp.id_le _)

private lemma cjtCard_le_cjtSlot_zero (p : ℕ → ℕ) (hp : StrictMono p) (k : ℕ) :
    cjtCard p hp k ≤ cjtSlot p hp k ⟨0, one_le_cjtCard p hp k⟩ :=
  ((le_max_right _ _).trans (Nat.le_add_right _ _)).trans (hp.id_le _)

private lemma cjtSlot_lt_cjtCut_add_two (p : ℕ → ℕ) (hp : StrictMono p) (k : ℕ)
    (m : Fin (cjtCard p hp k)) : cjtSlot p hp k m < cjtCut p hp (k + 2) := by
  have hm_le : m.1 ≤ cjtCard p hp k - 1 := by omega
  have hmono : cjtSlot p hp k m ≤
      p (max (cjtCut p hp (k + 1)) (cjtCard p hp k) + (cjtCard p hp k - 1)) :=
    hp.monotone (Nat.add_le_add_left hm_le _)
  have hcut : cjtCut p hp (k + 2) =
      p (max (cjtCut p hp (k + 1)) (cjtCard p hp k) + (cjtCard p hp k - 1)) + 1 := rfl
  omega

private lemma p_zero_lt_cjtSlot (p : ℕ → ℕ) (hp : StrictMono p) (k : ℕ)
    (m : Fin (cjtCard p hp k)) : p 0 < cjtSlot p hp k m :=
  lt_of_lt_of_le (by rw [cjtCut_one]; omega)
    (((cjtCut_strictMono p hp).monotone (by omega : 1 ≤ k + 1)).trans
      (cjtCut_succ_le_cjtSlot p hp k m))

private def cjtBlockMap (𝕜 : Type*) [RCLike 𝕜] (p : ℕ → ℕ) (hp : StrictMono p)
    (k : ℕ) (x : TsirelsonSpace 𝕜) : TsirelsonSpace 𝕜 :=
  ∑ m : Fin (cjtCard p hp k),
    x (cjtSlot p hp k m) • intervalNetVec 𝕜 (cjtCut p hp k) (cjtCut p hp (k + 1)) m

private lemma cjtBlockMap_supp {𝕜 : Type*} [RCLike 𝕜] {p : ℕ → ℕ} (hp : StrictMono p)
    (k : ℕ) (x : TsirelsonSpace 𝕜) {n : ℕ}
    (hn : n ∉ Finset.Icc (cjtCut p hp k) (cjtCut p hp (k + 1) - 1)) :
    cjtBlockMap 𝕜 p hp k x n = 0 := by
  have _ := cjtCut_lt_succ p hp k
  have hn' : n ∉ Finset.Ico (cjtCut p hp k) (cjtCut p hp (k + 1)) := fun hmem ↦ by
    rw [Finset.mem_Ico] at hmem; exact hn (Finset.mem_Icc.2 ⟨hmem.1, by omega⟩)
  dsimp only [cjtBlockMap]
  rw [TsirelsonConvexified.finset_sum_apply]
  exact Finset.sum_eq_zero fun m _ ↦ by
    rw [TsirelsonConvexified.smul_apply, intervalNetVec_supp m hn', mul_zero]

private lemma norm_cjtBlockMap_le {𝕜 : Type*} [RCLike 𝕜] {p : ℕ → ℕ} (hp : StrictMono p)
    (k : ℕ) (x : TsirelsonSpace 𝕜) :
    ‖cjtBlockMap 𝕜 p hp k x‖ ≤
      2 * ‖(TsirelsonConvexified.unconditionalBasis 𝕜 1).proj
        (Finset.Icc (cjtSlot p hp k ⟨0, one_le_cjtCard p hp k⟩)
          (cjtSlot p hp k ⟨cjtCard p hp k - 1, Nat.sub_lt (one_le_cjtCard p hp k) zero_lt_one⟩))
        x‖ := by
  let m0 : Fin (cjtCard p hp k) := ⟨0, one_le_cjtCard p hp k⟩
  let mLast : Fin (cjtCard p hp k) :=
    ⟨cjtCard p hp k - 1, Nat.sub_lt (one_le_cjtCard p hp k) zero_lt_one⟩
  let S_j : Finset ℕ := Finset.univ.image (cjtSlot p hp k)
  let I_j : Finset ℕ := Finset.Icc (cjtSlot p hp k m0) (cjtSlot p hp k mLast)
  have hsub : S_j ⊆ I_j := fun n hn ↦ by
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.1 hn
    exact Finset.mem_Icc.2 ⟨(cjtSlot_strictMono p hp k).monotone (Nat.zero_le m.1 : m0 ≤ m),
      (cjtSlot_strictMono p hp k).monotone (by change m.1 ≤ cjtCard p hp k - 1; omega)⟩
  have hproj_le :
      ‖(TsirelsonConvexified.unconditionalBasis 𝕜 1).proj S_j x‖ ≤
        ‖(TsirelsonConvexified.unconditionalBasis 𝕜 1).proj I_j x‖ :=
    TsirelsonConvexified.norm_le_of_norm_coord_le fun n ↦ by
      rw [TsirelsonConvexified.unconditionalBasis_proj_apply,
        TsirelsonConvexified.unconditionalBasis_proj_apply,
        Tsirelson.restrict_apply, Tsirelson.restrict_apply]
      by_cases hnS : n ∈ S_j
      · simp [hnS, hsub hnS]
      · split_ifs <;> simp
  calc ‖cjtBlockMap 𝕜 p hp k x‖
      ≤ ∑ m : Fin (cjtCard p hp k),
          ‖x (cjtSlot p hp k m) •
            intervalNetVec 𝕜 (cjtCut p hp k) (cjtCut p hp (k + 1)) m‖ := norm_sum_le _ _
    _ ≤ ∑ m : Fin (cjtCard p hp k), ‖x (cjtSlot p hp k m)‖ :=
        Finset.sum_le_sum fun m _ ↦ by
          rw [norm_smul]
          exact (mul_le_mul_of_nonneg_left (norm_intervalNetVec_le _ _ m) (norm_nonneg _)).trans_eq
            (mul_one _)
    _ ≤ 2 * ‖(TsirelsonConvexified.unconditionalBasis 𝕜 1).proj S_j x‖ :=
        sum_coord_le_two_mul_norm_of_admissible (one_le_cjtCard p hp k)
          (cjtSlot_strictMono p hp k) (cjtCard_le_cjtSlot_zero p hp k) x
    _ ≤ 2 * ‖(TsirelsonConvexified.unconditionalBasis 𝕜 1).proj I_j x‖ :=
        mul_le_mul_of_nonneg_left hproj_le (by norm_num)

private def cjtQuotSeq (𝕜 : Type*) [RCLike 𝕜] (p : ℕ → ℕ) (hp : StrictMono p)
    (x : TsirelsonSpace 𝕜) (n : ℕ) : 𝕜 :=
  if n = 0 then x (p 0)
  else ∑ k ∈ Finset.range n,
    if cjtCut p hp k ≤ n ∧ n < cjtCut p hp (k + 1) then cjtBlockMap 𝕜 p hp k x n else 0

private lemma cjtCut_unique_interval {p : ℕ → ℕ} (hp : StrictMono p) {k₁ k₂ n : ℕ}
    (h₁ : cjtCut p hp k₁ ≤ n ∧ n < cjtCut p hp (k₁ + 1))
    (h₂ : cjtCut p hp k₂ ≤ n ∧ n < cjtCut p hp (k₂ + 1)) : k₁ = k₂ := by
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · have := (cjtCut_strictMono p hp).monotone (by omega : k₁ + 1 ≤ k₂); omega
  · rfl
  · have := (cjtCut_strictMono p hp).monotone (by omega : k₂ + 1 ≤ k₁); omega

private lemma exists_cjtCut_interval {p : ℕ → ℕ} (hp : StrictMono p) {K n : ℕ}
    (hn0 : n ≠ 0) (hnK : n < cjtCut p hp K) :
    ∃ k₀ < K, cjtCut p hp k₀ ≤ n ∧ n < cjtCut p hp (k₀ + 1) := by
  let S := (Finset.range K).filter fun k ↦ cjtCut p hp k ≤ n
  have hSne : S.Nonempty := by
    have hK_pos : 0 < K := by
      by_contra hK0
      have hK0' : K = 0 := by omega
      subst hK0'; rw [cjtCut_zero] at hnK; omega
    exact ⟨0, Finset.mem_filter.2 ⟨Finset.mem_range.2 hK_pos, by rw [cjtCut_zero]; omega⟩⟩
  let k₀ := S.max' hSne
  obtain ⟨hk₀_lt, hk₀_le⟩ := Finset.mem_filter.1 (Finset.max'_mem S hSne)
  rw [Finset.mem_range] at hk₀_lt
  refine ⟨k₀, hk₀_lt, hk₀_le, ?_⟩
  by_contra hge
  push Not at hge
  by_cases hk1 : k₀ + 1 < K
  · have := Finset.le_max' S (k₀ + 1) (Finset.mem_filter.2 ⟨Finset.mem_range.2 hk1, hge⟩); omega
  · have hkEq : k₀ + 1 = K := by omega
    rw [hkEq] at hge; omega

private lemma cjtQuotSeq_restrict_cut {𝕜 : Type*} [RCLike 𝕜] {p : ℕ → ℕ} (hp : StrictMono p)
    (x : TsirelsonSpace 𝕜) (K : ℕ) :
    Tsirelson.restrict (Finset.range (cjtCut p hp K)) (cjtQuotSeq 𝕜 p hp x) =
      ⇑(x (p 0) • TsirelsonConvexified.basisVec 𝕜 1 0 +
        ∑ k ∈ Finset.range K, cjtBlockMap 𝕜 p hp k x) := by
  ext n
  rw [Tsirelson.restrict_apply, TsirelsonConvexified.add_apply, TsirelsonConvexified.smul_apply,
    TsirelsonConvexified.finset_sum_apply]
  by_cases hn0 : n = 0
  · subst hn0
    have hpos : 0 < cjtCut p hp K := by have := add_one_le_cjtCut p hp K; omega
    simp only [Finset.mem_range, hpos, ↓reduceIte, cjtQuotSeq,
      TsirelsonConvexified.basisVec_apply, Pi.single_eq_same, mul_one]
    symm; rw [add_eq_left]
    exact Finset.sum_eq_zero fun k _ ↦ cjtBlockMap_supp hp k x fun hmem ↦ by
      have := (Finset.mem_Icc.1 hmem).1; have := add_one_le_cjtCut p hp k; omega
  · have hb0 : TsirelsonConvexified.basisVec 𝕜 1 0 n = 0 := by
      simp [TsirelsonConvexified.basisVec_apply, hn0]
    rw [hb0, mul_zero, zero_add]
    by_cases hnK : n < cjtCut p hp K
    · simp only [Finset.mem_range, hnK, ↓reduceIte, cjtQuotSeq, hn0]
      obtain ⟨k₀, hk₀K, hk₀_lo, hk₀_hi⟩ := exists_cjtCut_interval hp hn0 hnK
      have hk₀_n : k₀ < n := by have := add_one_le_cjtCut p hp k₀; omega
      rw [Finset.sum_eq_single k₀, Finset.sum_eq_single k₀]
      · simp [hk₀_lo, hk₀_hi]
      · intro k _ hne
        refine cjtBlockMap_supp hp k x fun hmem ↦ hne ?_
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hmem
        have := cjtCut_lt_succ p hp k
        exact cjtCut_unique_interval hp ⟨h1, by omega⟩ ⟨hk₀_lo, hk₀_hi⟩
      · intro h; exact absurd (Finset.mem_range.2 hk₀K) h
      · intro k _ hne
        split_ifs with h
        · exact absurd (cjtCut_unique_interval hp h ⟨hk₀_lo, hk₀_hi⟩) hne
        · rfl
      · intro h; exact absurd (Finset.mem_range.2 hk₀_n) h
    · simp only [Finset.mem_range, hnK, ↓reduceIte]; symm
      exact Finset.sum_eq_zero fun k hk ↦ cjtBlockMap_supp hp k x fun hmem ↦ by
        have h2 := (Finset.mem_Icc.1 hmem).2
        have hk_le : cjtCut p hp (k + 1) ≤ cjtCut p hp K :=
          (cjtCut_strictMono p hp).monotone (by have := Finset.mem_range.1 hk; omega)
        have := cjtCut_lt_succ p hp k; omega

private lemma norm_sum_basisVec_one_eq_tNorm {𝕜 : Type*} [RCLike 𝕜] {s : Finset ℕ}
    {φ : ℕ → ℕ} (hφ : Set.InjOn φ s) {a : ℕ → ℝ} (ha : ∀ k ∈ s, 0 ≤ a k) :
    ‖∑ k ∈ s, (a k : 𝕜) • TsirelsonConvexified.basisVec 𝕜 1 (φ k)‖ =
      Tsirelson.tNorm (fun n ↦ ∑ k ∈ s, if n = φ k then a k else 0) := by
  rw [TsirelsonConvexified.norm_def, Tsirelson.tNorm_def]
  congr 1
  have h1 := Tsirelson.convexENorm_rpow_eq_one (p := 1)
    ⇑(∑ k ∈ s, (a k : 𝕜) • TsirelsonConvexified.basisVec 𝕜 1 (φ k))
  simp only [ENNReal.rpow_one, Real.rpow_one] at h1
  rw [h1]
  congr 1; ext n; rw [TsirelsonConvexified.finset_sum_apply]
  by_cases hex : ∃ k₀ ∈ s, n = φ k₀
  · obtain ⟨k₀, hk₀, hnk₀⟩ := hex
    rw [Finset.sum_eq_single k₀
          (fun k hk hne ↦ by
            have : n ≠ φ k := fun h ↦ hne (hφ hk hk₀ (h.symm.trans hnk₀))
            simp [TsirelsonConvexified.smul_apply, TsirelsonConvexified.basisVec_apply, this])
          (fun h ↦ absurd hk₀ h),
        Finset.sum_eq_single k₀
          (fun k hk hne ↦ by
            have : n ≠ φ k := fun h ↦ hne (hφ hk hk₀ (h.symm.trans hnk₀))
            simp [this])
          (fun h ↦ absurd hk₀ h)]
    simp [TsirelsonConvexified.smul_apply, TsirelsonConvexified.basisVec_apply, hnk₀,
      abs_of_nonneg (ha k₀ hk₀)]
  · push Not at hex
    rw [Finset.sum_eq_zero fun k hk ↦ by
          simp [TsirelsonConvexified.smul_apply, TsirelsonConvexified.basisVec_apply, hex k hk],
        Finset.sum_eq_zero fun k hk ↦ by simp [hex k hk], norm_zero]

private lemma norm_sum_basisVec_cjtCut_le_cjtSlot {𝕜 : Type*} [RCLike 𝕜] {p : ℕ → ℕ}
    (hp : StrictMono p) (K : ℕ) {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) :
    ‖∑ k ∈ Finset.range K, (a k : 𝕜) • TsirelsonConvexified.basisVec 𝕜 1 (cjtCut p hp k)‖ ≤
      ‖∑ k ∈ Finset.range K, (a k : 𝕜) •
        TsirelsonConvexified.basisVec 𝕜 1
          (cjtSlot p hp k ⟨0, one_le_cjtCard p hp k⟩)‖ := by
  let slot0 : ℕ → ℕ := fun k ↦ cjtSlot p hp k ⟨0, one_le_cjtCard p hp k⟩
  have hslot_mono : StrictMono slot0 := strictMono_nat_of_lt_succ fun k ↦
    lt_of_lt_of_le (cjtSlot_lt_cjtCut_add_two p hp k _) (cjtCut_succ_le_cjtSlot p hp (k + 1) _)
  rw [norm_sum_basisVec_one_eq_tNorm (cjtCut_strictMono p hp).injective.injOn (fun k _ ↦ ha k),
    norm_sum_basisVec_one_eq_tNorm hslot_mono.injective.injOn (fun k _ ↦ ha k),
    Tsirelson.tNorm_def, Tsirelson.tNorm_def]
  let S_slot : Finset ℕ := (Finset.range K).image slot0
  let x_slot : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range K, if n = slot0 k then a k else 0
  let ψ : ℕ → ℕ := fun n ↦ ∑ k ∈ Finset.range K, if n = slot0 k then cjtCut p hp k else 0
  have hψ_at (k : ℕ) (hk : k ∈ Finset.range K) : ψ (slot0 k) = cjtCut p hp k := by
    dsimp only [ψ]
    rw [Finset.sum_eq_single k (fun k' _ hne ↦ by simp [hslot_mono.injective.ne hne.symm])
      (fun h ↦ absurd hk h)]
    simp
  have hnn : ∀ n ∈ S_slot, 0 ≤ x_slot n := fun _ _ ↦
    Finset.sum_nonneg fun k _ ↦ by split_ifs <;> [exact ha k; exact le_rfl]
  have hleft := Tsirelson.tENorm_left_shift_le (A := S_slot)
    (fun n hn ↦ by
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hn
      have h1 := add_one_le_cjtCut p hp (k + 1)
      have h2 : cjtCut p hp (k + 1) ≤ slot0 k := cjtCut_succ_le_cjtSlot p hp k _
      omega)
    (φ := ψ)
    (fun n₁ hn₁ n₂ hn₂ hlt ↦ by
      obtain ⟨k₁, hk₁, rfl⟩ := Finset.mem_image.1 hn₁
      obtain ⟨k₂, hk₂, rfl⟩ := Finset.mem_image.1 hn₂
      rw [hψ_at k₁ hk₁, hψ_at k₂ hk₂]
      exact cjtCut_strictMono p hp (hslot_mono.lt_iff_lt.1 hlt))
    (fun n hn ↦ by
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hn
      rw [hψ_at k hk]; have := add_one_le_cjtCut p hp k; omega)
    (fun n hn ↦ by
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hn
      rw [hψ_at k hk]
      exact (cjtCut_lt_succ p hp k).le.trans (cjtCut_succ_le_cjtSlot p hp k _))
    (x := x_slot) hnn
  have hL : (fun m ↦ ∑ n ∈ S_slot, if m = ψ n then x_slot n else 0) =
      fun m ↦ ∑ k ∈ Finset.range K, if m = cjtCut p hp k then a k else 0 := by
    ext m; rw [Finset.sum_image fun k₁ _ k₂ _ h ↦ hslot_mono.injective h]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hψ_at k hk]
    have hx : x_slot (slot0 k) = a k := by
      dsimp only [x_slot]
      rw [Finset.sum_eq_single k (fun k' _ hne ↦ by simp [hslot_mono.injective.ne hne.symm])
        (fun h ↦ absurd hk h)]
      simp
    rw [hx]
  have hR : Tsirelson.restrict S_slot x_slot = x_slot := by
    ext m; rw [Tsirelson.restrict_apply]
    split_ifs with hm
    · rfl
    · symm
      exact Finset.sum_eq_zero fun k hk ↦ by
        have : m ≠ slot0 k := fun h ↦ hm (Finset.mem_image.2 ⟨k, hk, h.symm⟩)
        simp [this]
  rw [hL, hR] at hleft
  have hfin : Tsirelson.tENorm x_slot < ⊤ := by
    rw [← hR]; exact Tsirelson.tENorm_restrict_lt_top _ _
  exact ENNReal.toReal_mono hfin.ne hleft

private lemma cjtQuotSeq_enorm_le {𝕜 : Type*} [RCLike 𝕜] {p : ℕ → ℕ} (hp : StrictMono p)
    (x : TsirelsonSpace 𝕜) :
    Tsirelson.convexENorm 1 (cjtQuotSeq 𝕜 p hp x) ≤
      ENNReal.ofReal 1527 * ‖x‖ₑ := by
  classical
  rw [Tsirelson.convexENorm_eq_iSup_restrict_range]
  refine iSup_le fun N ↦ ?_
  have hsub : Finset.range N ⊆ Finset.range (cjtCut p hp N) :=
    Finset.range_mono (by have := add_one_le_cjtCut p hp N; omega)
  have hmono : Tsirelson.convexENorm 1 (Tsirelson.restrict (Finset.range N) (cjtQuotSeq 𝕜 p hp x)) ≤
      Tsirelson.convexENorm 1
        (Tsirelson.restrict (Finset.range (cjtCut p hp N)) (cjtQuotSeq 𝕜 p hp x)) :=
    Tsirelson.convexENorm_mono fun n ↦ by
      simp only [Tsirelson.restrict_apply]
      by_cases hn : n ∈ Finset.range N
      · simp [hn, hsub hn]
      · simp [hn]
  refine hmono.trans ?_
  rw [cjtQuotSeq_restrict_cut hp x N, ← TsirelsonConvexified.enorm_eq_convexENorm]
  set v : TsirelsonSpace 𝕜 :=
    x (p 0) • TsirelsonConvexified.basisVec 𝕜 1 0 +
      ∑ k ∈ Finset.range N, cjtBlockMap 𝕜 p hp k x
  suffices hnorm : ‖v‖ ≤ 1527 * ‖x‖ by
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal hnorm
  let pMin_I : ℕ → ℕ := cjtCut p hp
  let qMax_I : ℕ → ℕ := fun k ↦ cjtCut p hp (k + 1) - 1
  have hpq_I : ∀ k, pMin_I k ≤ qMax_I k ∧ qMax_I k < pMin_I (k + 1) := fun k ↦ by
    have := cjtCut_lt_succ p hp k; dsimp only [pMin_I, qMax_I]; omega
  let w : ℕ → TsirelsonSpace 𝕜 := fun k ↦ cjtBlockMap 𝕜 p hp k x
  have hsum_w : ‖∑ k ∈ Finset.range N, w k‖ ≤
      109 * ‖∑ k ∈ Finset.range N,
        (‖w k‖ : 𝕜) • TsirelsonConvexified.basisVec 𝕜 1 (pMin_I k)‖ :=
    (unnorm_primal_block_bounds hpq_I (fun k _ hn ↦ cjtBlockMap_supp hp k x hn)
      (Finset.range N)).2
  let pMin_B : ℕ → ℕ := fun k ↦ cjtSlot p hp k ⟨0, one_le_cjtCard p hp k⟩
  let qMax_B : ℕ → ℕ := fun k ↦
    cjtSlot p hp k ⟨cjtCard p hp k - 1, Nat.sub_lt (one_le_cjtCard p hp k) zero_lt_one⟩
  have hpq_B : ∀ k, pMin_B k ≤ qMax_B k ∧ qMax_B k < pMin_B (k + 1) := fun k ↦
    ⟨(cjtSlot_strictMono p hp k).monotone
      (Nat.zero_le _ : (⟨0, one_le_cjtCard p hp k⟩ : Fin (cjtCard p hp k)) ≤ _),
      lt_of_lt_of_le (cjtSlot_lt_cjtCut_add_two p hp k _) (cjtCut_succ_le_cjtSlot p hp (k + 1) _)⟩
  let x_B : ℕ → TsirelsonSpace 𝕜 := fun k ↦
    (TsirelsonConvexified.unconditionalBasis 𝕜 1).proj (Finset.Icc (pMin_B k) (qMax_B k)) x
  have hx_B_supp : ∀ k n, n ∉ Finset.Icc (pMin_B k) (qMax_B k) → x_B k n = 0 := fun k n hn ↦ by
    dsimp only [x_B]
    rw [TsirelsonConvexified.unconditionalBasis_proj_apply, Tsirelson.restrict_apply]
    simp only [hn, ↓reduceIte]
  have hsum_xB_le : ‖∑ k ∈ Finset.range N, x_B k‖ ≤ ‖x‖ := by
    have hdisj : Pairwise fun k₁ k₂ ↦
        Disjoint (Finset.Icc (pMin_B k₁) (qMax_B k₁)) (Finset.Icc (pMin_B k₂) (qMax_B k₂)) := by
      intro k₁ k₂ hne
      rw [Finset.disjoint_left]; intro n hn₁ hn₂
      rw [Finset.mem_Icc] at hn₁ hn₂
      have hm : StrictMono pMin_B :=
        strictMono_nat_of_lt_succ fun k ↦ lt_of_le_of_lt (hpq_B k).1 (hpq_B k).2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := (hpq_B k₁).2.trans_le (hm.monotone (by omega : k₁ + 1 ≤ k₂)); omega
      · have := (hpq_B k₂).2.trans_le (hm.monotone (by omega : k₂ + 1 ≤ k₁)); omega
    refine TsirelsonConvexified.norm_le_of_norm_coord_le fun n ↦ ?_
    rw [TsirelsonConvexified.finset_sum_apply]
    by_cases hex : ∃ k₀ ∈ Finset.range N, n ∈ Finset.Icc (pMin_B k₀) (qMax_B k₀)
    · obtain ⟨k₀, hk₀, hnk₀⟩ := hex
      rw [Finset.sum_eq_single k₀
        (fun k _ hne ↦ hx_B_supp k n (Finset.disjoint_right.1 (hdisj hne) hnk₀))
        (fun h ↦ absurd hk₀ h)]
      dsimp only [x_B]
      rw [TsirelsonConvexified.unconditionalBasis_proj_apply, Tsirelson.restrict_apply]
      simp only [hnk₀, ↓reduceIte, le_rfl]
    · push Not at hex
      rw [Finset.sum_eq_zero fun k hk ↦ hx_B_supp k n (hex k hk), norm_zero]
      exact norm_nonneg _
  have hw_le_2xB :
      ‖∑ k ∈ Finset.range N, (‖w k‖ : 𝕜) • TsirelsonConvexified.basisVec 𝕜 1 (pMin_I k)‖ ≤
        2 * ‖∑ k ∈ Finset.range N, (‖x_B k‖ : 𝕜) •
          TsirelsonConvexified.basisVec 𝕜 1 (pMin_I k)‖ := by
    have h2eq : (2 : ℝ) * ‖∑ k ∈ Finset.range N, (‖x_B k‖ : 𝕜) •
          TsirelsonConvexified.basisVec 𝕜 1 (pMin_I k)‖ =
        ‖∑ k ∈ Finset.range N, ((2 * ‖x_B k‖ : ℝ) : 𝕜) •
          TsirelsonConvexified.basisVec 𝕜 1 (pMin_I k)‖ := by
      have hsmul : (2 : 𝕜) • ∑ k ∈ Finset.range N, (‖x_B k‖ : 𝕜) •
            TsirelsonConvexified.basisVec 𝕜 1 (pMin_I k) =
          ∑ k ∈ Finset.range N, ((2 * ‖x_B k‖ : ℝ) : 𝕜) •
            TsirelsonConvexified.basisVec 𝕜 1 (pMin_I k) := by
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [smul_smul]; push_cast; rfl
      rw [← hsmul, norm_smul, RCLike.norm_ofNat]
    rw [h2eq]
    refine TsirelsonConvexified.norm_le_of_norm_coord_le fun n ↦ ?_
    simp only [TsirelsonConvexified.finset_sum_apply]
    by_cases hex : ∃ k₀ ∈ Finset.range N, n = pMin_I k₀
    · obtain ⟨k₀, hk₀, rfl⟩ := hex
      have hinj : Injective pMin_I := (cjtCut_strictMono p hp).injective
      rw [Finset.sum_eq_single k₀
            (fun k _ hne ↦ by
              simp [TsirelsonConvexified.smul_apply, TsirelsonConvexified.basisVec_apply,
                hinj.ne hne.symm])
            (fun h ↦ absurd hk₀ h),
          Finset.sum_eq_single k₀
            (fun k _ hne ↦ by
              simp [TsirelsonConvexified.smul_apply, TsirelsonConvexified.basisVec_apply,
                hinj.ne hne.symm])
            (fun h ↦ absurd hk₀ h)]
      simp only [TsirelsonConvexified.smul_apply, TsirelsonConvexified.basisVec_apply,
        Pi.single_eq_same, mul_one, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _),
        abs_of_nonneg (mul_nonneg zero_le_two (norm_nonneg _))]
      exact norm_cjtBlockMap_le hp k₀ x
    · push Not at hex
      rw [Finset.sum_eq_zero fun k hk ↦ by
            simp [TsirelsonConvexified.smul_apply, TsirelsonConvexified.basisVec_apply, hex k hk],
          Finset.sum_eq_zero fun k hk ↦ by
            simp [TsirelsonConvexified.smul_apply, TsirelsonConvexified.basisVec_apply, hex k hk]]
  have hshift_le := norm_sum_basisVec_cjtCut_le_cjtSlot (𝕜 := 𝕜) hp N
    (fun k ↦ norm_nonneg (x_B k))
  have hmin_B :
      ‖∑ k ∈ Finset.range N, (‖x_B k‖ : 𝕜) • TsirelsonConvexified.basisVec 𝕜 1 (pMin_B k)‖ ≤
        7 * ‖∑ k ∈ Finset.range N, x_B k‖ :=
    (unnorm_primal_block_bounds hpq_B hx_B_supp (Finset.range N)).1
  have hv_le : ‖v‖ ≤ ‖x (p 0) • TsirelsonConvexified.basisVec 𝕜 1 0‖ +
      ‖∑ k ∈ Finset.range N, w k‖ := norm_add_le _ _
  have h0_le : ‖x (p 0) • TsirelsonConvexified.basisVec 𝕜 1 0‖ ≤ ‖x‖ := by
    rw [norm_smul, TsirelsonConvexified.norm_basisVec, mul_one]
    exact TsirelsonConvexified.coord_norm_le_norm x (p 0)
  have htot : ‖∑ k ∈ Finset.range N, w k‖ ≤ 1526 * ‖x‖ := by
    calc ‖∑ k ∈ Finset.range N, w k‖
        ≤ 109 * (2 * ‖∑ k ∈ Finset.range N,
            (‖x_B k‖ : 𝕜) • TsirelsonConvexified.basisVec 𝕜 1 (pMin_I k)‖) :=
          hsum_w.trans (mul_le_mul_of_nonneg_left hw_le_2xB (by norm_num))
      _ ≤ 218 * ‖∑ k ∈ Finset.range N,
            (‖x_B k‖ : 𝕜) • TsirelsonConvexified.basisVec 𝕜 1 (pMin_B k)‖ := by
          linarith [mul_le_mul_of_nonneg_left hshift_le (by norm_num : (0 : ℝ) ≤ 218)]
      _ ≤ 218 * (7 * ‖x‖) :=
          mul_le_mul_of_nonneg_left (hmin_B.trans (mul_le_mul_of_nonneg_left hsum_xB_le
            (by norm_num))) (by norm_num)
      _ = 1526 * ‖x‖ := by ring
  linarith

private def cjtQuotCLM (𝕜 : Type*) [RCLike 𝕜] (p : ℕ → ℕ) (hp : StrictMono p) :
    TsirelsonSpace 𝕜 →L[𝕜] TsirelsonSpace 𝕜 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨cjtQuotSeq 𝕜 p hp x,
        lt_of_le_of_lt (cjtQuotSeq_enorm_le hp x)
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top eNorm_lt_top)⟩
      map_add' := fun x y ↦ by
        ext n; change cjtQuotSeq 𝕜 p hp (x + y) n = cjtQuotSeq 𝕜 p hp x n + cjtQuotSeq 𝕜 p hp y n
        dsimp only [cjtQuotSeq, cjtBlockMap]; split_ifs with hn0; · simp
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        split_ifs with hk
        · simp only [TsirelsonConvexified.finset_sum_apply, TsirelsonConvexified.smul_apply,
            TsirelsonConvexified.add_apply, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun m _ ↦ add_mul _ _ _
        · simp
      map_smul' := fun c x ↦ by
        ext n; change cjtQuotSeq 𝕜 p hp (c • x) n = c * cjtQuotSeq 𝕜 p hp x n
        dsimp only [cjtQuotSeq, cjtBlockMap]; split_ifs with hn0; · simp
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        split_ifs with hk
        · simp only [TsirelsonConvexified.finset_sum_apply, TsirelsonConvexified.smul_apply,
            Finset.mul_sum, mul_assoc]
        · simp }
    1527 (fun x ↦ by
      have h := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top eNorm_ne_top) (cjtQuotSeq_enorm_le hp x)
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num), toReal_eNorm] at h)

private lemma cjtQuotCLM_basisVec_of_not_mem_range {𝕜 : Type*} [RCLike 𝕜] {p : ℕ → ℕ}
    (hp : StrictMono p) {i : ℕ} (hi : i ∉ Set.range p) :
    cjtQuotCLM 𝕜 p hp (TsirelsonConvexified.basisVec 𝕜 1 i) = 0 := by
  ext n; change cjtQuotSeq 𝕜 p hp (TsirelsonConvexified.basisVec 𝕜 1 i) n = 0
  dsimp only [cjtQuotSeq, cjtBlockMap]
  split_ifs with hn0
  · simp [TsirelsonConvexified.basisVec_apply, show p 0 ≠ i from fun h ↦ hi ⟨0, h⟩]
  · refine Finset.sum_eq_zero fun k _ ↦ ?_
    split_ifs with hk
    · rw [TsirelsonConvexified.finset_sum_apply]
      exact Finset.sum_eq_zero fun m _ ↦ by
        rw [TsirelsonConvexified.smul_apply, TsirelsonConvexified.basisVec_apply,
          Pi.single_eq_of_ne (show cjtSlot p hp k m ≠ i from fun h ↦ hi ⟨_, h⟩), zero_mul]
    · rfl

private lemma norm_dual_cjtSlot_ge_ninth_cjtCut {𝕜 : Type*} [RCLike 𝕜] {p : ℕ → ℕ}
    (hp : StrictMono p) (K : ℕ) {d : ℕ → ℝ} (hd : ∀ k, 0 ≤ d k) :
    ‖∑ k ∈ Finset.range K, (d k : 𝕜) • TsirelsonConvexified.coordCLM 𝕜 1 (cjtCut p hp k)‖ ≤
      9 * ‖∑ k ∈ Finset.range K, (d k : 𝕜) •
        TsirelsonConvexified.coordCLM 𝕜 1
          (cjtSlot p hp k ⟨0, one_le_cjtCard p hp k⟩)‖ := by
  let slot0 : ℕ → ℕ := fun k ↦ cjtSlot p hp k ⟨0, one_le_cjtCard p hp k⟩
  have hslot_mono : StrictMono slot0 := strictMono_nat_of_lt_succ fun k ↦
    lt_of_lt_of_le (cjtSlot_lt_cjtCut_add_two p hp k _) (cjtCut_succ_le_cjtSlot p hp (k + 1) _)
  let F_cut : StrongDual 𝕜 (TsirelsonSpace 𝕜) :=
    ∑ k ∈ Finset.range K, (d k : 𝕜) • TsirelsonConvexified.coordCLM 𝕜 1 (cjtCut p hp k)
  let F_slot : StrongDual 𝕜 (TsirelsonSpace 𝕜) :=
    ∑ k ∈ Finset.range K, (d k : 𝕜) • TsirelsonConvexified.coordCLM 𝕜 1 (slot0 k)
  refine ContinuousLinearMap.opNorm_le_bound F_cut (mul_nonneg (by norm_num) (norm_nonneg F_slot))
    fun x ↦ ?_
  by_cases hK : K = 0
  · subst hK; simp [F_cut]
  · let m : ℕ := K - 1; have hm1 : m + 1 = K := by omega
    let p₁ : Fin (m + 1) → ℕ := fun j ↦ slot0 j.1
    let q₁ : Fin (m + 1) → ℕ := fun j ↦ cjtCut p hp (j.1 + 1)
    let p₂ : Fin (m + 1) → ℕ := fun j ↦ cjtCut p hp (j.1 + 1)
    let q₂ : Fin (m + 1) → ℕ := fun j ↦ cjtCut p hp j.1
    let a : Fin (m + 1) → ℝ := fun j ↦ ‖x (cjtCut p hp j.1)‖
    have hq₁_pos : 1 ≤ q₁ 0 :=
      Nat.le_trans (by decide : 1 ≤ 2) (add_one_le_cjtCut p hp 1)
    have hp₁_pos : 1 ≤ p₁ 0 := hq₁_pos.trans (cjtCut_succ_le_cjtSlot p hp 0 _)
    have hpb₁ := Tsirelson.tENorm_universal_pullback_le (m := m) (p := p₁) (q := q₁)
      (fun _ _ h ↦ hslot_mono h)
      (fun _ _ h ↦ cjtCut_strictMono p hp (Nat.add_lt_add_right h 1))
      hp₁_pos hq₁_pos (fun j ↦ (cjtSlot_lt_cjtCut_add_two p hp j.1 _).le)
      (a := a) (fun _ ↦ norm_nonneg _)
    have hpb₂ := Tsirelson.tENorm_universal_pullback_le (m := m) (p := p₂) (q := q₂)
      (fun _ _ h ↦ cjtCut_strictMono p hp (Nat.add_lt_add_right h 1))
      (fun _ _ h ↦ cjtCut_strictMono p hp h)
      hq₁_pos (by change 1 ≤ 1; exact le_rfl) (fun _ ↦ le_rfl) (a := a) (fun _ ↦ norm_nonneg _)
    let u_slot : TsirelsonSpace 𝕜 :=
      ∑ k ∈ Finset.range K, (‖x (cjtCut p hp k)‖ : 𝕜) • TsirelsonConvexified.basisVec 𝕜 1 (slot0 k)
    have hsum_fin (f : ℕ → ℕ) (n : ℕ) :
        (∑ j : Fin (m + 1), if n = f j.1 then a j else 0) =
          ∑ k ∈ Finset.range K, if n = f k then ‖x (cjtCut p hp k)‖ else 0 := by
      rw [← hm1, ← Fin.sum_univ_eq_sum_range (fun k ↦ if n = f k then ‖x (cjtCut p hp k)‖ else 0)]
    have henorm_le : Tsirelson.tENorm (fun n ↦ ∑ k ∈ Finset.range K,
        if n = slot0 k then ‖x (cjtCut p hp k)‖ else 0) ≤
        9 * Tsirelson.tENorm (fun n ↦ ∑ k ∈ Finset.range K,
          if n = cjtCut p hp k then ‖x (cjtCut p hp k)‖ else 0) := by
      calc _ = Tsirelson.tENorm (fun n ↦ ∑ j : Fin (m + 1), if n = p₁ j then a j else 0) := by
              simp only [p₁, hsum_fin]
        _ ≤ 3 * Tsirelson.tENorm (fun n ↦ ∑ j : Fin (m + 1), if n = q₁ j then a j else 0) := hpb₁
        _ ≤ 3 * (3 * Tsirelson.tENorm (fun n ↦ ∑ j : Fin (m + 1), if n = q₂ j then a j else 0)) :=
            mul_le_mul_right hpb₂ 3
        _ = 9 * Tsirelson.tENorm (fun n ↦ ∑ k ∈ Finset.range K,
              if n = cjtCut p hp k then ‖x (cjtCut p hp k)‖ else 0) := by
            rw [← mul_assoc]; norm_num; simp only [q₂, hsum_fin]
    have hu_slot_le : ‖u_slot‖ ≤ 9 * ‖x‖ := by
      have hn1 := norm_sum_basisVec_one_eq_tNorm (𝕜 := 𝕜) hslot_mono.injective.injOn
        (s := Finset.range K) (a := fun k ↦ ‖x (cjtCut p hp k)‖) (fun _ _ ↦ norm_nonneg _)
      have hn2 := norm_sum_basisVec_one_eq_tNorm (𝕜 := 𝕜) (cjtCut_strictMono p hp).injective.injOn
        (s := Finset.range K) (a := fun k ↦ ‖x (cjtCut p hp k)‖) (fun _ _ ↦ norm_nonneg _)
      have hfin : Tsirelson.tENorm (fun n ↦ ∑ k ∈ Finset.range K,
          if n = cjtCut p hp k then ‖x (cjtCut p hp k)‖ else 0) < ⊤ := by
        let S_c := (Finset.range K).image (cjtCut p hp)
        have heq : (fun n ↦ ∑ k ∈ Finset.range K,
            if n = cjtCut p hp k then ‖x (cjtCut p hp k)‖ else 0) =
            Tsirelson.restrict S_c (fun n ↦ ∑ k ∈ Finset.range K,
              if n = cjtCut p hp k then ‖x (cjtCut p hp k)‖ else 0) := by
          ext n; rw [Tsirelson.restrict_apply]; split_ifs with hn; · rfl
          exact Finset.sum_eq_zero fun k hk ↦ by
            simp [show n ≠ cjtCut p hp k from fun h ↦ hn (Finset.mem_image.2 ⟨k, hk, h.symm⟩)]
        rw [heq]; exact Tsirelson.tENorm_restrict_lt_top _ _
      have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hfin.ne) henorm_le
      rw [ENNReal.toReal_mul, show ((9 : ℝ≥0∞).toReal) = (9 : ℝ) by norm_num,
        ← Tsirelson.tNorm_def, ← Tsirelson.tNorm_def, ← hn1, ← hn2] at hto
      exact hto.trans (mul_le_mul_of_nonneg_left
        (norm_sum_norm_coord_basisVec_le (cjtCut_strictMono p hp).injective (Finset.range K) x)
        (by norm_num))
    have hF_eval : F_slot u_slot = (∑ k ∈ Finset.range K, d k * ‖x (cjtCut p hp k)‖ : ℝ) := by
      simp only [F_slot, FunLike.coe_sum, Finset.sum_apply, _root_.smul_apply, smul_eq_mul,
        TsirelsonConvexified.coordCLM_apply]; push_cast
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hu_at : u_slot (slot0 k) = (‖x (cjtCut p hp k)‖ : 𝕜) := by
        simp only [u_slot, TsirelsonConvexified.finset_sum_apply, TsirelsonConvexified.smul_apply,
          TsirelsonConvexified.basisVec_apply]
        rw [Finset.sum_eq_single k (fun k' _ hne ↦ by simp [hslot_mono.injective.ne hne])
          (fun h ↦ absurd hk h)]; simp
      rw [hu_at]
    have hFcut_le : ‖F_cut x‖ ≤ ∑ k ∈ Finset.range K, d k * ‖x (cjtCut p hp k)‖ := by
      simp only [F_cut, FunLike.coe_sum, Finset.sum_apply, _root_.smul_apply, smul_eq_mul,
        TsirelsonConvexified.coordCLM_apply]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by
        rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (hd k)])
    calc ‖F_cut x‖ ≤ ∑ k ∈ Finset.range K, d k * ‖x (cjtCut p hp k)‖ := hFcut_le
      _ = ‖F_slot u_slot‖ := by
          rw [hF_eval, RCLike.norm_ofReal, abs_of_nonneg (Finset.sum_nonneg fun k _ ↦
            mul_nonneg (hd k) (norm_nonneg _))]
      _ ≤ ‖F_slot‖ * ‖u_slot‖ := F_slot.le_opNorm u_slot
      _ ≤ ‖F_slot‖ * (9 * ‖x‖) := mul_le_mul_of_nonneg_left hu_slot_le (norm_nonneg _)
      _ = 9 * ‖F_slot‖ * ‖x‖ := by ring

private lemma norm_proj_cut_le_comp_cjtQuotCLM {𝕜 : Type*} [RCLike 𝕜] {p : ℕ → ℕ}
    (hp : StrictMono p) (f : StrongDual 𝕜 (TsirelsonSpace 𝕜)) (K : ℕ) :
    ‖f.comp ((TsirelsonConvexified.unconditionalBasis 𝕜 1).proj
        (Finset.range (cjtCut p hp K)))‖ ≤
      27469 * ‖f.comp (cjtQuotCLM 𝕜 p hp)‖ := by
  classical
  let b := TsirelsonConvexified.unconditionalBasis 𝕜 1
  set fK := f.comp (b.proj (Finset.range (cjtCut p hp K)))
  let S_K : Finset ℕ := insert (p 0)
    ((Finset.range K).biUnion fun k ↦ Finset.univ.image (cjtSlot p hp k))
  have hcomm (x : TsirelsonSpace 𝕜) :
      b.proj (Finset.range (cjtCut p hp K)) (cjtQuotCLM 𝕜 p hp x) =
        cjtQuotCLM 𝕜 p hp (b.proj S_K x) := by
    ext n
    rw [TsirelsonConvexified.unconditionalBasis_proj_apply,
      show ⇑(cjtQuotCLM 𝕜 p hp x) = cjtQuotSeq 𝕜 p hp x from rfl,
      cjtQuotSeq_restrict_cut hp x K]
    change _ = cjtQuotSeq 𝕜 p hp (b.proj S_K x) n
    have hp0_mem : p 0 ∈ S_K := Finset.mem_insert_self _ _
    have hslot_mem {k : ℕ} (hk : k ∈ Finset.range K) (m : Fin (cjtCard p hp k)) :
        cjtSlot p hp k m ∈ S_K :=
      Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨k, hk, Finset.mem_image_of_mem _
        (Finset.mem_univ m)⟩)
    have hslot_notMem {k : ℕ} (hk : k ∉ Finset.range K) (m : Fin (cjtCard p hp k)) :
        cjtSlot p hp k m ∉ S_K := by
      intro hmem
      rcases Finset.mem_insert.1 hmem with heq | hbi
      · exact (p_zero_lt_cjtSlot p hp k m).ne' heq
      · obtain ⟨k', hk', hm'⟩ := Finset.mem_biUnion.1 hbi
        obtain ⟨m', _, hEq⟩ := Finset.mem_image.1 hm'
        have hk'_lt : k' < K := Finset.mem_range.1 hk'
        have hk_ge : K ≤ k := not_lt.1 (mt Finset.mem_range.2 hk)
        have hlt_slot : cjtSlot p hp k' m' < cjtSlot p hp k m := by
          calc cjtSlot p hp k' m' < cjtCut p hp (k' + 2) := cjtSlot_lt_cjtCut_add_two p hp k' m'
            _ ≤ cjtCut p hp (k + 1) :=
              (cjtCut_strictMono p hp).monotone (by omega : k' + 2 ≤ k + 1)
            _ ≤ cjtSlot p hp k m := cjtCut_succ_le_cjtSlot p hp k m
        exact hlt_slot.ne hEq
    by_cases hnK : n < cjtCut p hp K
    · rw [← cjtQuotSeq_restrict_cut hp x K, Tsirelson.restrict_apply]
      simp only [Finset.mem_range, hnK, ↓reduceIte]
      dsimp only [cjtQuotSeq, cjtBlockMap]
      split_ifs with hn0
      · dsimp only [b]
        rw [TsirelsonConvexified.unconditionalBasis_proj_apply, Tsirelson.restrict_apply]
        simp only [hp0_mem, ↓reduceIte]
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        split_ifs with hcut
        · have hkK : k ∈ Finset.range K := by
            rw [Finset.mem_range]
            by_contra hge
            have := (cjtCut_strictMono p hp).monotone (not_lt.1 hge); omega
          simp only [TsirelsonConvexified.finset_sum_apply, TsirelsonConvexified.smul_apply]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          dsimp only [b]
          rw [TsirelsonConvexified.unconditionalBasis_proj_apply, Tsirelson.restrict_apply]
          simp only [hslot_mem hkK m, ↓reduceIte]
        · rfl
    · rw [← cjtQuotSeq_restrict_cut hp x K, Tsirelson.restrict_apply]
      simp only [Finset.mem_range, hnK, ↓reduceIte]
      have hn0 : n ≠ 0 := by have := add_one_le_cjtCut p hp K; omega
      dsimp only [cjtQuotSeq, cjtBlockMap]
      simp only [hn0, ↓reduceIte]; symm
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      split_ifs with hcut
      · have hk_not : k ∉ Finset.range K := fun hkK ↦ by
          have := (cjtCut_strictMono p hp).monotone
            (by have := Finset.mem_range.1 hkK; omega : k + 1 ≤ K)
          omega
        rw [TsirelsonConvexified.finset_sum_apply]
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        dsimp only [b]
        rw [TsirelsonConvexified.smul_apply, TsirelsonConvexified.unconditionalBasis_proj_apply,
          Tsirelson.restrict_apply]
        simp only [hslot_notMem hk_not m, ↓reduceIte, zero_mul]
      · rfl
  have hfK_comp : fK.comp (cjtQuotCLM 𝕜 p hp) = (f.comp (cjtQuotCLM 𝕜 p hp)).comp (b.proj S_K) := by
    ext x
    change f (b.proj (Finset.range (cjtCut p hp K)) (cjtQuotCLM 𝕜 p hp x)) =
      f (cjtQuotCLM 𝕜 p hp (b.proj S_K x))
    rw [hcomm x]
  have hfKQ_le : ‖fK.comp (cjtQuotCLM 𝕜 p hp)‖ ≤ ‖f.comp (cjtQuotCLM 𝕜 p hp)‖ := by
    rw [hfK_comp]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    calc ‖(f.comp (cjtQuotCLM 𝕜 p hp)) (b.proj S_K x)‖
        ≤ ‖f.comp (cjtQuotCLM 𝕜 p hp)‖ * ‖b.proj S_K x‖ :=
          (f.comp (cjtQuotCLM 𝕜 p hp)).le_opNorm _
      _ ≤ ‖f.comp (cjtQuotCLM 𝕜 p hp)‖ * ‖x‖ :=
          mul_le_mul_of_nonneg_left
            (((b.proj S_K).le_opNorm x).trans ((mul_le_mul_of_nonneg_right
              (TsirelsonConvexified.norm_unconditionalBasis_proj_le 𝕜 1 S_K)
              (norm_nonneg x)).trans_eq (one_mul _))) (norm_nonneg _)
  let I_k (k : ℕ) : Finset ℕ := Finset.Ico (cjtCut p hp k) (cjtCut p hp (k + 1))
  let fp (k : ℕ) : StrongDual 𝕜 (TsirelsonSpace 𝕜) := f.comp (b.proj (I_k k))
  let c0 : 𝕜 := f (TsirelsonConvexified.basisVec 𝕜 1 0)
  have hfK_decomp : fK = c0 • TsirelsonConvexified.coordCLM 𝕜 1 0 +
      ∑ k ∈ Finset.range K, fp k := by
    ext x
    have hproj_split : b.proj (Finset.range (cjtCut p hp K)) x =
        x 0 • TsirelsonConvexified.basisVec 𝕜 1 0 + ∑ k ∈ Finset.range K, b.proj (I_k k) x := by
      ext n; dsimp only [b]
      rw [TsirelsonConvexified.unconditionalBasis_proj_apply, Tsirelson.restrict_apply,
        TsirelsonConvexified.add_apply, TsirelsonConvexified.smul_apply,
        TsirelsonConvexified.basisVec_apply, TsirelsonConvexified.finset_sum_apply]
      by_cases hn0 : n = 0
      · subst hn0
        have hpos : 0 < cjtCut p hp K := by have := add_one_le_cjtCut p hp K; omega
        simp only [Finset.mem_range, hpos, ↓reduceIte, Pi.single_eq_same, mul_one]
        symm; rw [add_eq_left]
        exact Finset.sum_eq_zero fun k _ ↦ by
          have hnot : 0 ∉ I_k k := fun hm ↦ by
            have := (Finset.mem_Ico.1 hm).1; have := add_one_le_cjtCut p hp k; omega
          rw [TsirelsonConvexified.unconditionalBasis_proj_apply, Tsirelson.restrict_apply]
          simp only [hnot, ↓reduceIte]
      · rw [Pi.single_eq_of_ne hn0, mul_zero, zero_add]
        by_cases hnK : n < cjtCut p hp K
        · simp only [Finset.mem_range, hnK, ↓reduceIte]
          obtain ⟨k₀, hk₀K, hk₀_lo, hk₀_hi⟩ := exists_cjtCut_interval hp hn0 hnK
          rw [Finset.sum_eq_single k₀
            (fun k _ hne ↦ by
              have hnot : n ∉ I_k k := fun hm ↦
                hne (cjtCut_unique_interval hp (Finset.mem_Ico.1 hm) ⟨hk₀_lo, hk₀_hi⟩)
              rw [TsirelsonConvexified.unconditionalBasis_proj_apply, Tsirelson.restrict_apply]
              simp only [hnot, ↓reduceIte])
            (fun h ↦ absurd (Finset.mem_range.2 hk₀K) h)]
          rw [TsirelsonConvexified.unconditionalBasis_proj_apply, Tsirelson.restrict_apply]
          simp only [I_k, Finset.mem_Ico.2 ⟨hk₀_lo, hk₀_hi⟩, ↓reduceIte]
        · simp only [Finset.mem_range, hnK, ↓reduceIte]; symm
          exact Finset.sum_eq_zero fun k hk ↦ by
            have hnot : n ∉ I_k k := fun hm ↦ hnK (lt_of_lt_of_le (Finset.mem_Ico.1 hm).2
              ((cjtCut_strictMono p hp).monotone (by have := Finset.mem_range.1 hk; omega)))
            rw [TsirelsonConvexified.unconditionalBasis_proj_apply, Tsirelson.restrict_apply]
            simp only [hnot, ↓reduceIte]
    change f (b.proj (Finset.range (cjtCut p hp K)) x) = _
    rw [hproj_split, map_add, map_smul, map_sum]
    simp only [c0, fp, _root_.add_apply, _root_.smul_apply, TsirelsonConvexified.coordCLM_apply,
      smul_eq_mul, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply]
    ring
  let Ψ (k : ℕ) : StrongDual 𝕜 (TsirelsonSpace 𝕜) := (fp k).comp (cjtQuotCLM 𝕜 p hp)
  have hfp_supp (k n : ℕ) (hn : n ∉ I_k k) :
      fp k (TsirelsonConvexified.basisVec 𝕜 1 n) = 0 := by
    have hp0 : b.proj (I_k k) (TsirelsonConvexified.basisVec 𝕜 1 n) = 0 := by
      ext i; dsimp only [b]
      rw [TsirelsonConvexified.unconditionalBasis_proj_apply, Tsirelson.restrict_apply,
        TsirelsonConvexified.zero_apply]
      split_ifs with hi
      · have hne : i ≠ n := fun h ↦ hn (h ▸ hi)
        simp [TsirelsonConvexified.basisVec_apply, hne]
      · rfl
    change f (b.proj (I_k k) (TsirelsonConvexified.basisVec 𝕜 1 n)) = 0
    rw [hp0, map_zero]
  let pMin_B (k : ℕ) : ℕ := cjtSlot p hp k ⟨0, one_le_cjtCard p hp k⟩
  let qMax_B (k : ℕ) : ℕ :=
    cjtSlot p hp k ⟨cjtCard p hp k - 1, Nat.sub_lt (one_le_cjtCard p hp k) zero_lt_one⟩
  have hpq_B : ∀ k, pMin_B k ≤ qMax_B k ∧ qMax_B k < pMin_B (k + 1) := fun k ↦
    ⟨(cjtSlot_strictMono p hp k).monotone
      (Nat.zero_le _ : (⟨0, one_le_cjtCard p hp k⟩ : Fin (cjtCard p hp k)) ≤ _),
      lt_of_lt_of_le (cjtSlot_lt_cjtCut_add_two p hp k _) (cjtCut_succ_le_cjtSlot p hp (k + 1) _)⟩
  have hΨ_supp (k i : ℕ) (hi : i ∉ Finset.Icc (pMin_B k) (qMax_B k)) :
      Ψ k (TsirelsonConvexified.basisVec 𝕜 1 i) = 0 := by
    have hnot_slot : ∀ m : Fin (cjtCard p hp k), cjtSlot p hp k m ≠ i := fun m heq ↦ hi (heq ▸
      Finset.mem_Icc.2 ⟨(cjtSlot_strictMono p hp k).monotone (Nat.zero_le m.1 : _ ≤ m),
        (cjtSlot_strictMono p hp k).monotone (by change m.1 ≤ cjtCard p hp k - 1; omega)⟩)
    have hproj0 : b.proj (I_k k) (cjtQuotCLM 𝕜 p hp (TsirelsonConvexified.basisVec 𝕜 1 i)) = 0 := by
      ext n; dsimp only [b]
      rw [TsirelsonConvexified.unconditionalBasis_proj_apply, Tsirelson.restrict_apply,
        TsirelsonConvexified.zero_apply]
      split_ifs with hnI
      · obtain ⟨hn_lo, hn_hi⟩ := Finset.mem_Ico.1 hnI
        have hn0 : n ≠ 0 := by have := add_one_le_cjtCut p hp k; omega
        change cjtQuotSeq 𝕜 p hp (TsirelsonConvexified.basisVec 𝕜 1 i) n = 0
        dsimp only [cjtQuotSeq, cjtBlockMap]
        simp only [hn0, ↓reduceIte]
        refine Finset.sum_eq_zero fun k' _ ↦ ?_
        split_ifs with hk'
        · have hk_eq : k' = k := cjtCut_unique_interval hp hk' ⟨hn_lo, hn_hi⟩
          subst hk_eq
          rw [TsirelsonConvexified.finset_sum_apply]
          exact Finset.sum_eq_zero fun m _ ↦ by
            rw [TsirelsonConvexified.smul_apply, TsirelsonConvexified.basisVec_apply,
              Pi.single_eq_of_ne (hnot_slot m), zero_mul]
        · rfl
      · rfl
    change f (b.proj (I_k k) (cjtQuotCLM 𝕜 p hp (TsirelsonConvexified.basisVec 𝕜 1 i))) = 0
    rw [hproj0, map_zero]
  have hΨ_eval (k : ℕ) (m : Fin (cjtCard p hp k)) :
      Ψ k (TsirelsonConvexified.basisVec 𝕜 1 (cjtSlot p hp k m)) =
        fp k (intervalNetVec 𝕜 (cjtCut p hp k) (cjtCut p hp (k + 1)) m) := by
    have hproj_eq : b.proj (I_k k)
        (cjtQuotCLM 𝕜 p hp (TsirelsonConvexified.basisVec 𝕜 1 (cjtSlot p hp k m))) =
        intervalNetVec 𝕜 (cjtCut p hp k) (cjtCut p hp (k + 1)) m := by
      ext n; dsimp only [b]
      rw [TsirelsonConvexified.unconditionalBasis_proj_apply, Tsirelson.restrict_apply]
      split_ifs with hnI
      · obtain ⟨hn_lo, hn_hi⟩ := Finset.mem_Ico.1 hnI
        have hn0 : n ≠ 0 := by have := add_one_le_cjtCut p hp k; omega
        have hk_lt_n : k < n := by have := add_one_le_cjtCut p hp k; omega
        change cjtQuotSeq 𝕜 p hp _ n = _
        dsimp only [cjtQuotSeq, cjtBlockMap]
        simp only [hn0, ↓reduceIte]
        rw [Finset.sum_eq_single k
          (fun k' _ hne ↦ by
            split_ifs with hk'
            · exact absurd (cjtCut_unique_interval hp hk' ⟨hn_lo, hn_hi⟩) hne
            · rfl)
          (fun h ↦ absurd (Finset.mem_range.2 hk_lt_n) h)]
        simp only [hn_lo, hn_hi, and_self, ↓reduceIte, TsirelsonConvexified.finset_sum_apply]
        rw [Finset.sum_eq_single m
          (fun m' _ hne ↦ by
            rw [TsirelsonConvexified.smul_apply, TsirelsonConvexified.basisVec_apply,
              Pi.single_eq_of_ne ((cjtSlot_strictMono p hp k).injective.ne hne), zero_mul])
          (fun h ↦ absurd (Finset.mem_univ m) h)]
        simp [TsirelsonConvexified.basisVec_apply]
      · symm; exact intervalNetVec_supp m hnI
    change f (b.proj (I_k k) (cjtQuotCLM 𝕜 p hp _)) = f (b.proj (I_k k) _)
    rw [hproj_eq]
    congr 1; symm; ext n; dsimp only [b]
    rw [TsirelsonConvexified.unconditionalBasis_proj_apply, Tsirelson.restrict_apply]
    split_ifs with hnI
    · rfl
    · exact (intervalNetVec_supp m hnI).symm
  have hhalf_fp (k : ℕ) : (1 / 2 : ℝ) * ‖fp k‖ ≤ ‖Ψ k‖ :=
    half_norm_le_dual_admissible_net (cjtCut_lt_succ p hp k) (hfp_supp k) (hΨ_eval k)
  have hfKQ_decomp : fK.comp (cjtQuotCLM 𝕜 p hp) =
      c0 • TsirelsonConvexified.coordCLM 𝕜 1 (p 0) + ∑ k ∈ Finset.range K, Ψ k := by
    ext x
    change fK (cjtQuotCLM 𝕜 p hp x) = _
    rw [hfK_decomp]
    simp only [Ψ, _root_.add_apply, _root_.smul_apply, TsirelsonConvexified.coordCLM_apply,
      FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply]
    congr 2
  have hp0_not_B (k : ℕ) : p 0 ∉ Finset.Icc (pMin_B k) (qMax_B k) := fun hm ↦
    not_le.2 (p_zero_lt_cjtSlot p hp k ⟨0, one_le_cjtCard p hp k⟩) (Finset.mem_Icc.1 hm).1
  have hc0_le : ‖c0‖ ≤ ‖fK.comp (cjtQuotCLM 𝕜 p hp)‖ := by
    have hev : (fK.comp (cjtQuotCLM 𝕜 p hp)) (TsirelsonConvexified.basisVec 𝕜 1 (p 0)) = c0 := by
      rw [hfKQ_decomp, _root_.add_apply, _root_.smul_apply, FunLike.coe_sum, Finset.sum_apply]
      have hzero : ∑ k ∈ Finset.range K, Ψ k (TsirelsonConvexified.basisVec 𝕜 1 (p 0)) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ hΨ_supp k (p 0) (hp0_not_B k)
      rw [hzero, add_zero]
      simp [TsirelsonConvexified.coordCLM_apply, TsirelsonConvexified.basisVec_apply]
    calc ‖c0‖ = ‖(fK.comp (cjtQuotCLM 𝕜 p hp))
            (TsirelsonConvexified.basisVec 𝕜 1 (p 0))‖ := by rw [hev]
      _ ≤ ‖fK.comp (cjtQuotCLM 𝕜 p hp)‖ *
            ‖TsirelsonConvexified.basisVec 𝕜 1 (p 0)‖ := (fK.comp _).le_opNorm _
      _ = ‖fK.comp (cjtQuotCLM 𝕜 p hp)‖ := by rw [TsirelsonConvexified.norm_basisVec, mul_one]
  have hsumΨ_le : ‖∑ k ∈ Finset.range K, Ψ k‖ ≤ ‖fK.comp (cjtQuotCLM 𝕜 p hp)‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    let x' : TsirelsonSpace 𝕜 := x - b.proj {p 0} x
    have hx'_norm : ‖x'‖ ≤ ‖x‖ :=
      TsirelsonConvexified.norm_le_of_norm_coord_le fun n ↦ by
        dsimp only [x', b]
        rw [TsirelsonConvexified.sub_apply, TsirelsonConvexified.unconditionalBasis_proj_apply,
          Tsirelson.restrict_apply]
        split_ifs <;> simp
    have hx'_p0 : x' (p 0) = 0 := by
      dsimp only [x', b]
      rw [TsirelsonConvexified.sub_apply, TsirelsonConvexified.unconditionalBasis_proj_apply,
        Tsirelson.restrict_apply]
      simp only [Finset.mem_singleton, ↓reduceIte, sub_self]
    have hΨ_x' (k : ℕ) : Ψ k x' = Ψ k x := by
      have h0 : Ψ k (b.proj {p 0} x) = 0 := by
        rw [GeneralSchauderBasis.proj_singleton, ContinuousLinearMap.smulRight_apply, map_smul,
          TsirelsonConvexified.unconditionalBasis_apply 𝕜 1 (p 0),
          hΨ_supp k (p 0) (hp0_not_B k), smul_zero]
      dsimp only [x']
      rw [map_sub, h0, sub_zero]
    have hEq : (∑ k ∈ Finset.range K, Ψ k) x = (fK.comp (cjtQuotCLM 𝕜 p hp)) x' := by
      rw [hfKQ_decomp, _root_.add_apply, _root_.smul_apply,
        TsirelsonConvexified.coordCLM_apply, hx'_p0, smul_zero, zero_add]
      simp only [FunLike.coe_sum, Finset.sum_apply, hΨ_x']
    rw [hEq]
    exact ((fK.comp (cjtQuotCLM 𝕜 p hp)).le_opNorm x').trans
      (mul_le_mul_of_nonneg_left hx'_norm (norm_nonneg _))
  have hlow_B :
      ‖∑ k ∈ Finset.range K, (‖Ψ k‖ : 𝕜) • TsirelsonConvexified.coordCLM 𝕜 1 (pMin_B k)‖ ≤
        218 * ‖∑ k ∈ Finset.range K, Ψ k‖ :=
    (unnorm_dual_block_bounds hpq_B hΨ_supp (Finset.range K)).1
  have hmon_Ψ :
      (1 / 2 : ℝ) * ‖∑ k ∈ Finset.range K,
          (‖fp k‖ : 𝕜) • TsirelsonConvexified.coordCLM 𝕜 1 (pMin_B k)‖ ≤
        ‖∑ k ∈ Finset.range K,
          (‖Ψ k‖ : 𝕜) • TsirelsonConvexified.coordCLM 𝕜 1 (pMin_B k)‖ := by
    have hslot_mono : StrictMono pMin_B :=
      strictMono_nat_of_lt_succ fun k ↦ lt_of_le_of_lt (hpq_B k).1 (hpq_B k).2
    let F_fp : StrongDual 𝕜 (TsirelsonSpace 𝕜) :=
      ∑ k ∈ Finset.range K, (‖fp k‖ : 𝕜) • TsirelsonConvexified.coordCLM 𝕜 1 (pMin_B k)
    let F_Ψ : StrongDual 𝕜 (TsirelsonSpace 𝕜) :=
      ∑ k ∈ Finset.range K, (‖Ψ k‖ : 𝕜) • TsirelsonConvexified.coordCLM 𝕜 1 (pMin_B k)
    have hle2 : ‖F_fp‖ ≤ 2 * ‖F_Ψ‖ := by
      refine ContinuousLinearMap.opNorm_le_bound F_fp (by positivity) fun x ↦ ?_
      let u : TsirelsonSpace 𝕜 :=
        ∑ k ∈ Finset.range K, (‖x (pMin_B k)‖ : 𝕜) • TsirelsonConvexified.basisVec 𝕜 1 (pMin_B k)
      have hu_norm : ‖u‖ ≤ ‖x‖ :=
        norm_sum_norm_coord_basisVec_le hslot_mono.injective (Finset.range K) x
      have hFΨ_u : F_Ψ u = (∑ k ∈ Finset.range K, ‖Ψ k‖ * ‖x (pMin_B k)‖ : ℝ) := by
        simp only [F_Ψ, FunLike.coe_sum, Finset.sum_apply, _root_.smul_apply, smul_eq_mul,
          TsirelsonConvexified.coordCLM_apply]
        push_cast
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hu_at : u (pMin_B k) = (‖x (pMin_B k)‖ : 𝕜) := by
          simp only [u, TsirelsonConvexified.finset_sum_apply, TsirelsonConvexified.smul_apply,
            TsirelsonConvexified.basisVec_apply]
          rw [Finset.sum_eq_single k (fun k' _ hne ↦ by simp [hslot_mono.injective.ne hne])
            (fun h ↦ absurd hk h)]
          simp
        rw [hu_at]
      have hFfp_le : ‖F_fp x‖ ≤ 2 * ∑ k ∈ Finset.range K, ‖Ψ k‖ * ‖x (pMin_B k)‖ := by
        simp only [F_fp, FunLike.coe_sum, Finset.sum_apply, _root_.smul_apply, smul_eq_mul,
          TsirelsonConvexified.coordCLM_apply]
        calc ‖∑ k ∈ Finset.range K, (‖fp k‖ : 𝕜) * x (pMin_B k)‖
            ≤ ∑ k ∈ Finset.range K, ‖fp k‖ * ‖x (pMin_B k)‖ :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by simp [norm_mul])
          _ ≤ ∑ k ∈ Finset.range K, (2 * ‖Ψ k‖) * ‖x (pMin_B k)‖ :=
              Finset.sum_le_sum fun k _ ↦
                mul_le_mul_of_nonneg_right (by linarith [hhalf_fp k]) (norm_nonneg _)
          _ = 2 * ∑ k ∈ Finset.range K, ‖Ψ k‖ * ‖x (pMin_B k)‖ := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hnn : 0 ≤ ∑ k ∈ Finset.range K, ‖Ψ k‖ * ‖x (pMin_B k)‖ :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      calc ‖F_fp x‖ ≤ 2 * ∑ k ∈ Finset.range K, ‖Ψ k‖ * ‖x (pMin_B k)‖ := hFfp_le
        _ = 2 * ‖F_Ψ u‖ := by rw [hFΨ_u, RCLike.norm_ofReal, abs_of_nonneg hnn]
        _ ≤ 2 * (‖F_Ψ‖ * ‖u‖) := mul_le_mul_of_nonneg_left (F_Ψ.le_opNorm u) zero_le_two
        _ ≤ 2 * (‖F_Ψ‖ * ‖x‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hu_norm (norm_nonneg _)) zero_le_two
        _ = 2 * ‖F_Ψ‖ * ‖x‖ := by ring
    linarith
  let pMin_I (k : ℕ) : ℕ := cjtCut p hp k
  let qMax_I (k : ℕ) : ℕ := cjtCut p hp (k + 1) - 1
  have hpq_I : ∀ k, pMin_I k ≤ qMax_I k ∧ qMax_I k < pMin_I (k + 1) := fun k ↦ by
    have := cjtCut_lt_succ p hp k; dsimp only [pMin_I, qMax_I]; omega
  have hupp_I : ‖∑ k ∈ Finset.range K, fp k‖ ≤
      7 * ‖∑ k ∈ Finset.range K, (‖fp k‖ : 𝕜) • TsirelsonConvexified.coordCLM 𝕜 1 (pMin_I k)‖ :=
    (unnorm_dual_block_bounds hpq_I
      (fun k n hn ↦ hfp_supp k n fun hm ↦ hn (Finset.mem_Icc.2 ⟨(Finset.mem_Ico.1 hm).1, by
        have := (Finset.mem_Ico.1 hm).2; dsimp only [qMax_I]; omega⟩))
      (Finset.range K)).2
  have hninth := norm_dual_cjtSlot_ge_ninth_cjtCut (𝕜 := 𝕜) hp K fun k ↦ norm_nonneg (fp k)
  have hfK_le : ‖fK‖ ≤ ‖c0‖ + ‖∑ k ∈ Finset.range K, fp k‖ := by
    rw [hfK_decomp]
    exact (norm_add_le _ _).trans (add_le_add
      (by rw [norm_smul, TsirelsonConvexified.norm_coordCLM, mul_one]) le_rfl)
  linarith

private lemma norm_le_comp_cjtQuotCLM {𝕜 : Type*} [RCLike 𝕜] {p : ℕ → ℕ} (hp : StrictMono p)
    (f : StrongDual 𝕜 (TsirelsonSpace 𝕜)) :
    ‖f‖ ≤ 27469 * ‖f.comp (cjtQuotCLM 𝕜 p hp)‖ := by
  let b := TsirelsonConvexified.unconditionalBasis 𝕜 1
  refine ContinuousLinearMap.opNorm_le_bound f (by positivity) fun x ↦ ?_
  have htend_x : Tendsto (fun m : ℕ ↦ b.proj (Finset.range m) x) atTop (𝓝 x) := by
    simpa only [GeneralSchauderBasis.proj_apply] using (b.expansion x).tendsto_sum_nat
  have htend_K : Tendsto (fun K : ℕ ↦ ‖f (b.proj (Finset.range (cjtCut p hp K)) x)‖)
      atTop (𝓝 ‖f x‖) :=
    (tendsto_norm.comp (f.continuous.tendsto x |>.comp htend_x)).comp
      (cjtCut_strictMono p hp).tendsto_atTop
  refine le_of_tendsto htend_K (Filter.Eventually.of_forall fun K ↦ ?_)
  calc ‖(f.comp (b.proj (Finset.range (cjtCut p hp K)))) x‖
      ≤ ‖f.comp (b.proj (Finset.range (cjtCut p hp K)))‖ * ‖x‖ :=
        (f.comp (b.proj (Finset.range (cjtCut p hp K)))).le_opNorm x
    _ ≤ (27469 * ‖f.comp (cjtQuotCLM 𝕜 p hp)‖) * ‖x‖ :=
        mul_le_mul_of_nonneg_right (norm_proj_cut_le_comp_cjtQuotCLM hp f K) (norm_nonneg x)
    _ = 27469 * ‖f.comp (cjtQuotCLM 𝕜 p hp)‖ * ‖x‖ := by ring

private lemma mem_basisSpan_of_forall_coord_eq_zero {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (b : UnconditionalSchauderBasis ℕ 𝕜 X)
    {S : Set ℕ} {x : X} (hx : ∀ n, n ∉ S → b.coord n x = 0) :
    x ∈ b.basisSpan S := by
  refine (b.isClosed_basisSpan S).mem_of_tendsto (b.expansion x).tendsto_sum_nat
    (Filter.Eventually.of_forall fun m ↦ Submodule.sum_mem _ fun n _ ↦ ?_)
  by_cases hnS : n ∈ S
  · exact (b.basisSpan S).smul_mem _ (b.basis_mem_basisSpan hnS)
  · rw [hx n hnS, zero_smul]; exact (b.basisSpan S).zero_mem

private def dualConjCompCLM {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (e : Y ≃L[𝕜] StrongDual 𝕜 X) (Q : X →L[𝕜] X) : Y →L[𝕜] Y :=
  let fE : Y →L[𝕜] StrongDual 𝕜 X := e.toContinuousLinearMap
  let fS : StrongDual 𝕜 X →L[𝕜] Y := e.symm.toContinuousLinearMap
  LinearMap.mkContinuous
    { toFun := fun g ↦ fS ((fE g).comp Q)
      map_add' := fun g₁ g₂ ↦ by rw [← map_add]; congr 1; ext x; simp
      map_smul' := fun c g ↦ by rw [RingHom.id_apply, ← map_smul]; congr 1; ext x; simp }
    (‖fS‖ * ‖Q‖ * ‖fE‖)
    (fun g ↦ by
      calc ‖fS ((fE g).comp Q)‖
          ≤ ‖fS‖ * ‖(fE g).comp Q‖ := fS.le_opNorm _
        _ ≤ ‖fS‖ * (‖fE g‖ * ‖Q‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
        _ ≤ ‖fS‖ * ((‖fE‖ * ‖g‖) * ‖Q‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (fE.le_opNorm g) (norm_nonneg Q)) (norm_nonneg _)
        _ = _ := by ring)

private lemma exists_norm_le_dualConjCompCLM {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (e : Y ≃L[𝕜] StrongDual 𝕜 X) (Q : X →L[𝕜] X) {C : ℝ} (hC : 0 < C)
    (hQ : ∀ f : StrongDual 𝕜 X, ‖f‖ ≤ C * ‖f.comp Q‖) :
    ∃ K > 0, ∀ g : Y, ‖g‖ ≤ K * ‖dualConjCompCLM e Q g‖ := by
  let fE : Y →L[𝕜] StrongDual 𝕜 X := e.toContinuousLinearMap
  let fS : StrongDual 𝕜 X →L[𝕜] Y := e.symm.toContinuousLinearMap
  set K_e : ℝ := max ‖fE‖ 1
  set K_s : ℝ := max ‖fS‖ 1
  refine ⟨K_s * C * K_e, by positivity, fun g ↦ ?_⟩
  have hg_le : ‖g‖ ≤ K_s * ‖fE g‖ := by
    have hsymm : fS (fE g) = g := e.symm_apply_apply g
    calc ‖g‖ = ‖fS (fE g)‖ := congrArg norm hsymm.symm
      _ ≤ ‖fS‖ * ‖fE g‖ := fS.le_opNorm (fE g)
      _ ≤ K_s * ‖fE g‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  have hcomp_le : ‖(fE g).comp Q‖ ≤ K_e * ‖dualConjCompCLM e Q g‖ := by
    have heq : (fE g).comp Q = fE (dualConjCompCLM e Q g) :=
      (e.apply_symm_apply ((e g).comp Q)).symm
    rw [heq]
    exact (fE.le_opNorm _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  calc ‖g‖ ≤ K_s * (C * ‖(fE g).comp Q‖) :=
        hg_le.trans (mul_le_mul_of_nonneg_left (hQ (fE g)) (by positivity))
    _ ≤ K_s * (C * (K_e * ‖dualConjCompCLM e Q g‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcomp_le hC.le) (by positivity)
    _ = K_s * C * K_e * ‖dualConjCompCLM e Q g‖ := by ring

/-- For every strictly increasing `p : ℕ → ℕ`, the dual Tsirelson space `TsirelsonDual 𝕜 ⊤`
embeds topologically linearly into the closed span `(unconditionalBasis 𝕜 ⊤).basisSpan (range p)`
of the corresponding coordinate subsequence. -/
theorem embedsInto_basisSpan_range_top.{u} (𝕜 : Type u) [RCLike 𝕜]
    {p : ℕ → ℕ} (hp : StrictMono p) :
    NormedSpace.EmbedsInto 𝕜 (TsirelsonDual 𝕜 ⊤)
      ((unconditionalBasis 𝕜 ⊤).basisSpan (Set.range p)) := by
  let eTop := topEquivStrongDual 𝕜
  let Q := cjtQuotCLM 𝕜 p hp
  let U := (unconditionalBasis 𝕜 ⊤).basisSpan (Set.range p)
  let rawCLM := dualConjCompCLM eTop Q
  have hraw_apply (g : TsirelsonDual 𝕜 ⊤) : rawCLM g = eTop.symm ((eTop g).comp Q) := rfl
  have hmem (g : TsirelsonDual 𝕜 ⊤) : rawCLM g ∈ U := by
    refine mem_basisSpan_of_forall_coord_eq_zero (unconditionalBasis 𝕜 ⊤) fun n hn ↦ ?_
    rw [unconditionalBasis_coord_apply, hraw_apply, topEquivStrongDual_symm_apply]
    have hcast : TsirelsonConvexified.castExpEquiv (𝕜 := 𝕜) conjExp_top
        (TsirelsonConvexified.basisVec 𝕜 (conjExp ⊤) n) =
        TsirelsonConvexified.basisVec 𝕜 1 n := by
      ext m; simp [TsirelsonConvexified.castExpEquiv_apply, TsirelsonConvexified.basisVec_apply]
    rw [hcast, ContinuousLinearMap.comp_apply, cjtQuotCLM_basisVec_of_not_mem_range hp hn, map_zero]
  obtain ⟨K, hK, hbound⟩ := exists_norm_le_dualConjCompCLM eTop Q
    (by norm_num : (0 : ℝ) < 27469) (norm_le_comp_cjtQuotCLM hp)
  exact NormedSpace.embedsInto_of_clm_norm_le (T := rawCLM.codRestrict U hmem) hK hbound

/-- **Casazza–Johnson–Tzafriri minimality theorem for `TsirelsonDual 𝕜 ⊤`.** Over `𝕜 ∈ {ℝ, ℂ}`,
the dual Tsirelson space `TsirelsonDual 𝕜 ⊤` ($\mathcal{T}_*^{(\infty)}(\mathbb{K})$) is a minimal
Banach space. -/
theorem isMinimal_top.{u} (𝕜 : Type u) [RCLike 𝕜] :
    NormedSpace.IsMinimal 𝕜 (TsirelsonDual 𝕜 ⊤) := by
  rw [NormedSpace.isMinimal_def]
  intro W hW_closed hW_inf
  obtain ⟨pMin, qMax, z, N, hpq, hz_norm, _, hz_supp, hNW, _, _, ⟨eZN⟩⟩ :=
    (unconditionalBasis 𝕜 ⊤).exists_normalized_block_equiv_submodule hW_closed hW_inf
  have heq := areEquivalentSeq_of_block hpq hz_norm hz_supp
  obtain ⟨eUN⟩ := (unconditionalBasis 𝕜 ⊤).basisSpan_range_equiv_of_areEquivalentSeq heq
  have hp_mono : StrictMono pMin :=
    strictMono_nat_of_lt_succ fun r ↦ lt_of_le_of_lt (hpq r).1 (hpq r).2
  exact (embedsInto_basisSpan_range_top 𝕜 hp_mono).trans
    ((NormedSpace.embedsInto_of_continuousLinearEquiv (eUN.trans eZN)).trans
      (NormedSpace.embedsInto_of_le hNW))

end QuotientConstruction

end TsirelsonDual

end
