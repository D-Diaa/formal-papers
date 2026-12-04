module

public import PaperLib.Geometry.SpherePacking.DensestLattice
public import PaperLib.Meta.Megatheorem

import PaperLib.Geometry.SpherePacking.DelsarteBound
import PaperLib.NumberTheory.EpsteinZeta.UniversalOptimality
import TauCeti.NumberTheory.ModularForms.ThetaSeries.RankTwentyFour
import TauCeti.Topology.MetricSpace.DiscreteAddSubgroup

/-!
# Optimality and Uniqueness of the Leech Lattice Among $24$-Dimensional Lattices

This module derives the Cohn–Kumar theorem (2009) on the optimality and uniqueness of
`TauCeti.euclideanLeechLattice` among $24$-dimensional Euclidean lattices from the canonical
universal optimality pillar `ZLattice.ckmrv_leech_universally_optimal`
(`PaperLib.NumberTheory.EpsteinZeta.UniversalOptimality`, Cohn–Kumar–Miller–Radchenko–Viazovska
2022), records its density, uniqueness, Hermite-constant ($\gamma_{24} = 4$), and unimodular
systole corollaries, and provides $24$-dimensional strict-suboptimality and non-similarity
witnesses under standard Lean axioms separating $\mathbb{Z}^{24}$ from $\Lambda_{24}$.

The reduction from `ZLattice.ckmrv_leech_latticeTheta_ge` to `ZLattice.IsUniqueDensestLattice`
proceeds purely under standard Lean axioms:
1. Asymptotic Gaussian tail extraction on $\Theta_L(i(1 + u))$ as $u \to \infty$ shows that any
   unit-covolume lattice $L \le \mathbb{R}^{24}$ dominating $\Theta_{\Lambda_{24}}$ satisfies
   $\mathrm{minNorm}(L) \le 2$, and at equality $\mathrm{minNorm}(L) = 2$ its minimal shell
   $\mathrm{shell}(L, 4)$ has cardinality at least $196560$.
2. Delsarte's linear programming bound with the degree-$10$ Odlyzko–Sloane polynomial forces exact
   kissing size $196560$, integrality of pairwise inner products on $\mathrm{shell}(L, 4)$, and
   vanishing of all trace-free tensor sums of degrees $1 \le k \le 10$.
3. Evaluating the degree-$10$ polynomial $G(t) = t^2(t^2 - 1)(t^2 - 4)(t^2 - 9)(t^2 - 16)$ against
   $\mathrm{shell}(L, 4)$ shows that the full-rank even sublattice
   $M = \mathrm{span}_{\mathbb{Z}}(\mathrm{shell}(L, 4)) \le L$ has dual minimal norm at least $2$,
   hence unit covolume and self-duality $L^\vee \le M^\vee = M \le L$. Applying the same sandwich
   to $L^\vee$ yields $L = (L^\vee)^\vee \le L^\vee \le M \le L$, so $L = M$ is even, unimodular,
   and rootless.
4. Modularity of weight-$12$ level-one theta series (`E₄³ - 720 Δ`) identifies
   $\Theta_L(i) = \Theta_{\Lambda_{24}}(i)$, and Gaussian equality rigidity gives isometric
   equivalence with the Leech lattice.

## Main declarations

- **Leech lattice optimality and uniqueness (`@[megatheorem_corollary]`)**:
  - `ZLattice.ckmr_leech_unique_densest_lattice`: `TauCeti.euclideanLeechLattice` is the unique
    densest discrete full-rank $\mathbb{Z}$-lattice in `EuclideanSpace ℝ (Fin 24)` up to positive
    scaling and linear isometries.
  - `ZLattice.isDensestLattice_euclideanLeechLattice`: `TauCeti.euclideanLeechLattice` is a
    densest lattice in $\mathbb{R}^{24}$.
  - `ZLattice.canonicalPackingDensity_le_leech`, `ZLattice.packingDensity_le_leech`: sharp
    $\pi^{12} / 12!$ upper bound for every $24$-dimensional lattice sphere packing.
  - `ZLattice.canonicalPackingDensity_eq_leech_iff`,
    `ZLattice.isDensestLattice_twentyFour_iff_areSimilar_leech`: equality and optimality
    characterizations up to `ZLattice.AreSimilar`.
  - `ZLattice.minNorm_le_two_of_covolume_eq_one`,
    `ZLattice.minNorm_eq_two_iff_image_linearIsometryEquiv_leech`,
    `ZLattice.IsUnimodular.minNorm_le_two`: Hermite-constant bound $\gamma_{24} = 4$
    ($\mathrm{minNorm}(L) \le 2$ at covolume $1$, in particular for every unimodular lattice in
    $\mathbb{R}^{24}$) with isometric uniqueness at equality.
- **$24$-dimensional comparison and sharpness witnesses (under standard Lean axioms)**:
  - `ZLattice.canonicalPackingDensity_span_basisFun_twentyFour`,
    `ZLattice.canonicalPackingDensity_span_basisFun_twentyFour_lt_leech`,
    `ZLattice.not_isDensestLattice_span_basisFun_twentyFour`,
    `ZLattice.not_areSimilar_span_basisFun_twentyFour_leech`,
    `ZLattice.minNorm_three_smul_span_basisFun_twentyFour`,
    `ZLattice.exists_isZLattice_twentyFour_not_minNorm_le_two`.
-/

public section

noncomputable section

open EuclideanGeometry MeasureTheory Metric Module Set Submodule
open scoped Pointwise RealInnerProductSpace

namespace ZLattice

open PaperLib.ZLattice

/-! ### Unconditional Delsarte Tightness, Dual-Norm Polynomial, and Theta Asymptotics -/

section TightShellAndThetaRigidity

private lemma nontrivial_twentyFour : Nontrivial (EuclideanSpace ℝ (Fin 24)) :=
  ⟨0, EuclideanSpace.single 0 1, fun h ↦ by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 24) ↦ v.ofLp 0) h⟩

private lemma traceFreePoly_eval_eq_sum (d k : ℕ) (t : ℝ) :
    (traceFreePoly d k).eval t = ∑ r ∈ Finset.range (k / 2 + 1),
      traceFreeCoeff d k r * ((Nat.factorial k : ℝ) /
        ((2 ^ r * Nat.factorial r * Nat.factorial (k - 2 * r) : ℕ) : ℝ)) * t ^ (k - 2 * r) := by
  rw [traceFreePoly_def, ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr_le : 2 * r ≤ (Finset.univ : Finset (Fin k)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    have := Finset.mem_range.mp hr
    omega
  have hmul := mul_card_partialMatchings r (Finset.univ : Finset (Fin k)) hr_le
  rw [Finset.card_univ, Fintype.card_fin] at hmul
  have hmul_r : ((2 ^ r * Nat.factorial r * Nat.factorial (k - 2 * r) : ℕ) : ℝ) *
      ((partialMatchings (Finset.univ : Finset (Fin k)) r).card : ℝ) = (Nat.factorial k : ℝ) := by
    exact_mod_cast hmul
  have hcard : ((partialMatchings (Finset.univ : Finset (Fin k)) r).card : ℝ) =
      (Nat.factorial k : ℝ) / ((2 ^ r * Nat.factorial r * Nat.factorial (k - 2 * r) : ℕ) : ℝ) :=
    eq_div_of_mul_eq (by positivity) (by linarith)
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, hcard]

private def odlyzkoSloane24 : Fin 11 → ℝ :=
  ![15 / 1490944, 45 / 186368, 495 / 243712, 435 / 34816, 6927 / 139264,
    1467 / 8704, 17747 / 43776, 261 / 304, 5 / 4, 3 / 2, 1]

private def odlyzkoSloanePoly24 (t : ℝ) : ℝ :=
  (t + 1) * (t + 1 / 2) ^ 2 * (t + 1 / 4) ^ 2 * t ^ 2 * (t - 1 / 4) ^ 2 * (t - 1 / 2)

private lemma odlyzkoSloane24_pos (k : Fin 11) : 0 < odlyzkoSloane24 k := by
  fin_cases k <;> norm_num [odlyzkoSloane24]

private lemma sum_fin_eleven (g : Fin 11 → ℝ) :
    ∑ k : Fin 11, g k =
      g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 + g 9 + g 10 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change g 0 + (g 1 + (g 2 + (g 3 + (g 4 + (g 5 + (g 6 + (g 7 + (g 8 + (g 9 + g 10))))))))) = _
  ring

private lemma sum_odlyzkoSloane24_traceFreePoly (t : ℝ) :
    ∑ k : Fin 11, odlyzkoSloane24 k * (traceFreePoly 24 k.val).eval t =
      odlyzkoSloanePoly24 t := by
  rw [sum_fin_eleven]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 11).val = 3 from rfl, show (4 : Fin 11).val = 4 from rfl,
    show (5 : Fin 11).val = 5 from rfl, show (6 : Fin 11).val = 6 from rfl,
    show (7 : Fin 11).val = 7 from rfl, show (8 : Fin 11).val = 8 from rfl,
    show (9 : Fin 11).val = 9 from rfl, show (10 : Fin 11).val = 10 from rfl,
    traceFreePoly_eval_eq_sum, traceFreeCoeff_def, odlyzkoSloane24, odlyzkoSloanePoly24]
  norm_num [Finset.sum_range_succ, Finset.prod_range_succ, Nat.factorial]
  ring

private lemma odlyzkoSloanePoly24_nonpos {t : ℝ} (ht1 : -1 ≤ t) (ht2 : t ≤ 1 / 2) :
    odlyzkoSloanePoly24 t ≤ 0 := by
  unfold odlyzkoSloanePoly24
  have hnonneg : 0 ≤ (t + 1) * (t + 1 / 2) ^ 2 * (t + 1 / 4) ^ 2 * t ^ 2 * (t - 1 / 4) ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (sq_nonneg _))
      (sq_nonneg _)) (sq_nonneg _)
  exact mul_nonpos_of_nonneg_of_nonpos hnonneg (by linarith)

private lemma exists_int_four_mul_of_odlyzkoSloanePoly24_eq_zero {t : ℝ}
    (h0 : odlyzkoSloanePoly24 t = 0) : ∃ m : ℤ, 4 * t = m := by
  unfold odlyzkoSloanePoly24 at h0
  simp only [mul_eq_zero, sq_eq_zero_iff] at h0
  rcases h0 with (((((h | h) | h) | h) | h) | h)
  · exact ⟨-4, by push_cast; linarith⟩
  · exact ⟨-2, by push_cast; linarith⟩
  · exact ⟨-1, by push_cast; linarith⟩
  · exact ⟨0, by push_cast; linarith⟩
  · exact ⟨1, by push_cast; linarith⟩
  · exact ⟨2, by push_cast; linarith⟩

private lemma tight_kissing24_rigidity
    {F : Finset (EuclideanSpace ℝ (Fin 24))}
    (hnorm : ∀ u ∈ F, ‖u‖ = 1)
    (hinner : ∀ u ∈ F, ∀ v ∈ F, u ≠ v → ⟪u, v⟫ ≤ 1 / 2)
    (hcard : 196560 ≤ F.card) :
    F.card = 196560 ∧
      (∀ u ∈ F, ∀ v ∈ F, u ≠ v → ∃ m : ℤ, 4 * ⟪u, v⟫ = m) ∧
      (∀ k : Fin 11, k ≠ 0 →
        ∑ u ∈ F, ∑ v ∈ F, (traceFreePoly 24 k.val).eval ⟪u, v⟫ = 0) := by
  have hpt_nonpos : ∀ u ∈ F, ∀ v ∈ F.erase u, odlyzkoSloanePoly24 ⟪u, v⟫ ≤ 0 := by
    intro u hu v hv
    have hvF := Finset.mem_of_mem_erase hv
    have habs := abs_real_inner_le_norm u v
    rw [hnorm u hu, hnorm v hvF, mul_one] at habs
    exact odlyzkoSloanePoly24_nonpos (abs_le.mp habs).1
      (hinner u hu v hvF (Finset.mem_erase.mp hv).1.symm)
  have hrow_le : ∀ u ∈ F, ∑ v ∈ F, odlyzkoSloanePoly24 ⟪u, v⟫ ≤ odlyzkoSloanePoly24 1 := by
    intro u hu
    rw [← Finset.add_sum_erase F (fun v ↦ odlyzkoSloanePoly24 ⟪u, v⟫) hu,
      show ⟪u, u⟫ = 1 by rw [real_inner_self_eq_norm_sq, hnorm u hu, one_pow]]
    linarith [Finset.sum_nonpos (hpt_nonpos u hu)]
  have hhigh : ∑ u ∈ F, ∑ v ∈ F, odlyzkoSloanePoly24 ⟪u, v⟫ ≤
      (F.card : ℝ) * odlyzkoSloanePoly24 1 := by
    calc ∑ u ∈ F, ∑ v ∈ F, odlyzkoSloanePoly24 ⟪u, v⟫
        ≤ ∑ _u ∈ F, odlyzkoSloanePoly24 1 := Finset.sum_le_sum hrow_le
      _ = (F.card : ℝ) * odlyzkoSloanePoly24 1 := by simp
  have hexpand : ∑ u ∈ F, ∑ v ∈ F, odlyzkoSloanePoly24 ⟪u, v⟫ =
      odlyzkoSloane24 0 * (F.card : ℝ) ^ 2 +
        ∑ k ∈ Finset.univ.erase (0 : Fin 11),
          odlyzkoSloane24 k * ∑ u ∈ F, ∑ v ∈ F, (traceFreePoly 24 k.val).eval ⟪u, v⟫ := by
    have h1 : ∑ u ∈ F, ∑ v ∈ F, odlyzkoSloanePoly24 ⟪u, v⟫ =
        ∑ k : Fin 11, odlyzkoSloane24 k *
          ∑ u ∈ F, ∑ v ∈ F, (traceFreePoly 24 k.val).eval ⟪u, v⟫ := by
      calc ∑ u ∈ F, ∑ v ∈ F, odlyzkoSloanePoly24 ⟪u, v⟫
          = ∑ u ∈ F, ∑ v ∈ F, ∑ k : Fin 11,
              odlyzkoSloane24 k * (traceFreePoly 24 k.val).eval ⟪u, v⟫ := by
            simp_rw [sum_odlyzkoSloane24_traceFreePoly]
        _ = ∑ u ∈ F, ∑ k : Fin 11, ∑ v ∈ F,
              odlyzkoSloane24 k * (traceFreePoly 24 k.val).eval ⟪u, v⟫ :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ k : Fin 11, ∑ u ∈ F, ∑ v ∈ F,
              odlyzkoSloane24 k * (traceFreePoly 24 k.val).eval ⟪u, v⟫ := Finset.sum_comm
        _ = ∑ k : Fin 11, odlyzkoSloane24 k *
              ∑ u ∈ F, ∑ v ∈ F, (traceFreePoly 24 k.val).eval ⟪u, v⟫ := by
            refine Finset.sum_congr rfl fun _ _ ↦ ?_
            simp_rw [← Finset.mul_sum]
    rw [h1, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin 11))]
    have h0 : ∀ t : ℝ, (traceFreePoly 24 0).eval t = 1 := fun _ ↦ by simp [traceFreePoly_def]
    have h0_term : odlyzkoSloane24 0 *
        ∑ u ∈ F, ∑ v ∈ F, (traceFreePoly 24 (0 : Fin 11).val).eval ⟪u, v⟫ =
        odlyzkoSloane24 0 * (F.card : ℝ) ^ 2 := by
      rw [Fin.val_zero]
      simp only [h0, Finset.sum_const, nsmul_eq_mul, mul_one]
      ring
    rw [h0_term]
  have hterm_nn : ∀ k ∈ Finset.univ.erase (0 : Fin 11),
      0 ≤ odlyzkoSloane24 k * ∑ u ∈ F, ∑ v ∈ F, (traceFreePoly 24 k.val).eval ⟪u, v⟫ :=
    fun k _ ↦ mul_nonneg (odlyzkoSloane24_pos k).le
      (by simpa using sum_traceFreePoly_nonneg (by norm_num) k.val F (fun _ ↦ 1) id hnorm)
  have hsum_nn := Finset.sum_nonneg hterm_nn
  have hval1 : odlyzkoSloanePoly24 1 = 196560 * odlyzkoSloane24 0 := by
    norm_num [odlyzkoSloanePoly24, odlyzkoSloane24]
  have hc0 : 0 < odlyzkoSloane24 0 := odlyzkoSloane24_pos 0
  have hcard_pos : (0 : ℝ) < F.card := by
    have : 0 < F.card := by omega
    exact_mod_cast this
  have hcard_le : F.card ≤ 196560 := by
    have hhigh' : ∑ u ∈ F, ∑ v ∈ F, odlyzkoSloanePoly24 ⟪u, v⟫ ≤
        (F.card : ℝ) * (196560 * odlyzkoSloane24 0) := by rwa [hval1] at hhigh
    have hmul : odlyzkoSloane24 0 * (F.card : ℝ) ^ 2 ≤
        (F.card : ℝ) * (196560 * odlyzkoSloane24 0) := by linarith
    have hle_r : (F.card : ℝ) ≤ 196560 := by
      refine le_of_mul_le_mul_left ?_ (mul_pos hc0 hcard_pos)
      linarith [show odlyzkoSloane24 0 * (F.card : ℝ) * (F.card : ℝ) =
          odlyzkoSloane24 0 * (F.card : ℝ) ^ 2 by ring,
        show odlyzkoSloane24 0 * (F.card : ℝ) * 196560 =
          (F.card : ℝ) * (196560 * odlyzkoSloane24 0) by ring]
    exact_mod_cast hle_r
  have hcard_eq : F.card = 196560 := le_antisymm hcard_le hcard
  have htight : odlyzkoSloane24 0 * (F.card : ℝ) ^ 2 = (F.card : ℝ) * odlyzkoSloanePoly24 1 := by
    rw [hcard_eq, hval1]; ring
  have hrem_zero : ∑ k ∈ Finset.univ.erase (0 : Fin 11),
      odlyzkoSloane24 k * ∑ u ∈ F, ∑ v ∈ F, (traceFreePoly 24 k.val).eval ⟪u, v⟫ = 0 := by
    linarith
  have hhigh_eq : ∑ u ∈ F, ∑ v ∈ F, odlyzkoSloanePoly24 ⟪u, v⟫ =
      (F.card : ℝ) * odlyzkoSloanePoly24 1 := by linarith
  refine ⟨hcard_eq, ?_, ?_⟩
  · intro u hu v hv huv
    have hrow_diff :
        ∑ x ∈ F, (odlyzkoSloanePoly24 1 - ∑ y ∈ F, odlyzkoSloanePoly24 ⟪x, y⟫) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hhigh_eq, sub_self]
    have hrow_u : ∑ y ∈ F, odlyzkoSloanePoly24 ⟪u, y⟫ = odlyzkoSloanePoly24 1 := by
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun x hx ↦ sub_nonneg.mpr (hrow_le x hx))).mp hrow_diff u hu
      linarith
    rw [← Finset.add_sum_erase F (fun y ↦ odlyzkoSloanePoly24 ⟪u, y⟫) hu,
      show ⟪u, u⟫ = 1 by rw [real_inner_self_eq_norm_sq, hnorm u hu, one_pow]] at hrow_u
    have herase_zero : ∑ y ∈ F.erase u, (-odlyzkoSloanePoly24 ⟪u, y⟫) = 0 := by
      rw [Finset.sum_neg_distrib]; linarith
    have hv_mem : v ∈ F.erase u := Finset.mem_erase.mpr ⟨huv.symm, hv⟩
    have hv0 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun y hy ↦ neg_nonneg.mpr (hpt_nonpos u hu y hy))).mp herase_zero v hv_mem
    exact exists_int_four_mul_of_odlyzkoSloanePoly24_eq_zero (neg_eq_zero.mp hv0)
  · intro k hk0
    have hk_mem : k ∈ Finset.univ.erase (0 : Fin 11) :=
      Finset.mem_erase.mpr ⟨hk0, Finset.mem_univ k⟩
    have hk_mul := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hrem_zero k hk_mem
    exact (mul_eq_zero.mp hk_mul).resolve_left (odlyzkoSloane24_pos k).ne'

private lemma sum_traceFreePoly_unit_eq_zero
    {F : Finset (EuclideanSpace ℝ (Fin 24))}
    (hnorm : ∀ u ∈ F, ‖u‖ = 1) {k : ℕ}
    (hk : ∑ u ∈ F, ∑ v ∈ F, (traceFreePoly 24 k).eval ⟪u, v⟫ = 0)
    {w : EuclideanSpace ℝ (Fin 24)} (hw : ‖w‖ = 1) :
    ∑ u ∈ F, (traceFreePoly 24 k).eval ⟪w, u⟫ = 0 := by
  have hsq : ∑ α : Fin k → Fin 24, (∑ u ∈ F, traceFreeTensor k u α) ^ 2 = 0 := by
    rw [← hk]
    calc ∑ α : Fin k → Fin 24, (∑ u ∈ F, traceFreeTensor k u α) ^ 2
        = ∑ α : Fin k → Fin 24, ∑ u ∈ F, ∑ v ∈ F,
            traceFreeTensor k u α * traceFreeTensor k v α := by
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [sq, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
      _ = ∑ u ∈ F, ∑ v ∈ F, ∑ α : Fin k → Fin 24,
            traceFreeTensor k u α * traceFreeTensor k v α := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ u ∈ F, ∑ v ∈ F, (traceFreePoly 24 k).eval ⟪u, v⟫ :=
          Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦
            sum_traceFreeTensor_mul_traceFreeTensor (by norm_num) (hnorm u hu) (hnorm v hv)
  have hα0 : ∀ α : Fin k → Fin 24, ∑ u ∈ F, traceFreeTensor k u α = 0 := fun α ↦
    sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hsq α
      (Finset.mem_univ α))
  calc ∑ u ∈ F, (traceFreePoly 24 k).eval ⟪w, u⟫
      = ∑ u ∈ F, ∑ α : Fin k → Fin 24, traceFreeTensor k w α * traceFreeTensor k u α :=
        Finset.sum_congr rfl fun u hu ↦
          (sum_traceFreeTensor_mul_traceFreeTensor (by norm_num) hw (hnorm u hu)).symm
    _ = ∑ α : Fin k → Fin 24, traceFreeTensor k w α * ∑ u ∈ F, traceFreeTensor k u α := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
    _ = 0 := Finset.sum_eq_zero fun α _ ↦ by rw [hα0 α, mul_zero]

private def dualNormPoly (t : ℝ) : ℝ :=
  t ^ 2 * (t ^ 2 - 1) * (t ^ 2 - 4) * (t ^ 2 - 9) * (t ^ 2 - 16)

private lemma sq_eq_traceFreePoly24_two (x : ℝ) :
    x ^ 2 = 1 / 24 + (traceFreePoly 24 2).eval x := by
  rw [traceFreePoly_eval_eq_sum]
  norm_num [traceFreeCoeff_def, Finset.sum_range_succ, Finset.prod_range_succ, Nat.factorial]

private lemma dualNormPoly_expansion (r x : ℝ) :
    let a := r ^ 2
    dualNormPoly (2 * r * x) =
      ((3 / 52) * a ^ 5 - (20 / 13) * a ^ 4 + 15 * a ^ 3 - (820 / 13) * a ^ 2 + 96 * a) +
      ((90 / 17) * a ^ 5 - 120 * a ^ 4 + 936 * a ^ 3 - (19680 / 7) * a ^ 2 + 2304 * a) *
        (traceFreePoly 24 2).eval x +
      ((1400 / 17) * a ^ 5 - (25200 / 17) * a ^ 4 + 8190 * a ^ 3 - 13120 * a ^ 2) *
        (traceFreePoly 24 4).eval x +
      ((8960 / 19) * a ^ 5 - (17920 / 3) * a ^ 4 + 17472 * a ^ 3) *
        (traceFreePoly 24 6).eval x +
      (1152 * a ^ 5 - 7680 * a ^ 4) * (traceFreePoly 24 8).eval x +
      (1024 * a ^ 5) * (traceFreePoly 24 10).eval x := by
  dsimp only
  simp only [dualNormPoly, traceFreePoly_eval_eq_sum, traceFreeCoeff_def]
  norm_num [Finset.sum_range_succ, Finset.prod_range_succ, Nat.factorial]
  ring

private lemma sum_inner_sq_and_dualNormPoly_of_tight_kissing24
    {F : Finset (EuclideanSpace ℝ (Fin 24))}
    (hnorm : ∀ u ∈ F, ‖u‖ = 1)
    (hcard : F.card = 196560)
    (htf : ∀ k : Fin 11, k ≠ 0 →
      ∑ u ∈ F, ∑ v ∈ F, (traceFreePoly 24 k.val).eval ⟪u, v⟫ = 0)
    {y : EuclideanSpace ℝ (Fin 24)} (hy : y ≠ 0) :
    (∑ u ∈ F, ⟪y, (2 : ℝ) • u⟫ ^ 2 = 32760 * ‖y‖ ^ 2) ∧
      (∑ u ∈ F, dualNormPoly ⟪y, (2 : ℝ) • u⟫ =
        3780 * ‖y‖ ^ 2 * (4 - ‖y‖ ^ 2) * (6 - ‖y‖ ^ 2) *
          (8 - ‖y‖ ^ 2) * (26 - 3 * ‖y‖ ^ 2)) := by
  have hy_norm : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  let w : EuclideanSpace ℝ (Fin 24) := ‖y‖⁻¹ • y
  have hw : ‖w‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hy_norm]
  have hy_eq : ∀ u : EuclideanSpace ℝ (Fin 24), ⟪y, (2 : ℝ) • u⟫ = 2 * ‖y‖ * ⟪w, u⟫ := fun u ↦ by
    have h1 : ⟪w, u⟫ = ‖y‖⁻¹ * ⟪y, u⟫ := by simp [w, real_inner_smul_left]
    rw [real_inner_smul_right, h1]
    field_simp [hy_norm]
  have hz2 : ∑ u ∈ F, (traceFreePoly 24 2).eval ⟪w, u⟫ = 0 :=
    sum_traceFreePoly_unit_eq_zero hnorm (htf 2 (by decide)) hw
  have hz4 : ∑ u ∈ F, (traceFreePoly 24 4).eval ⟪w, u⟫ = 0 :=
    sum_traceFreePoly_unit_eq_zero hnorm (htf 4 (by decide)) hw
  have hz6 : ∑ u ∈ F, (traceFreePoly 24 6).eval ⟪w, u⟫ = 0 :=
    sum_traceFreePoly_unit_eq_zero hnorm (htf 6 (by decide)) hw
  have hz8 : ∑ u ∈ F, (traceFreePoly 24 8).eval ⟪w, u⟫ = 0 :=
    sum_traceFreePoly_unit_eq_zero hnorm (htf 8 (by decide)) hw
  have hz10 : ∑ u ∈ F, (traceFreePoly 24 10).eval ⟪w, u⟫ = 0 :=
    sum_traceFreePoly_unit_eq_zero hnorm (htf 10 (by decide)) hw
  constructor
  · have hterm : ∀ u ∈ F, ⟪y, (2 : ℝ) • u⟫ ^ 2 =
        4 * ‖y‖ ^ 2 * (1 / 24) + 4 * ‖y‖ ^ 2 * (traceFreePoly 24 2).eval ⟪w, u⟫ := fun u _ ↦ by
      rw [hy_eq u, mul_pow, sq_eq_traceFreePoly24_two ⟪w, u⟫]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum,
      hz2, hcard]
    norm_num [nsmul_eq_mul]
    ring
  · set a := ‖y‖ ^ 2
    have hterm : ∀ u ∈ F, dualNormPoly ⟪y, (2 : ℝ) • u⟫ =
        ((3 / 52) * a ^ 5 - (20 / 13) * a ^ 4 + 15 * a ^ 3 - (820 / 13) * a ^ 2 + 96 * a) +
        ((90 / 17) * a ^ 5 - 120 * a ^ 4 + 936 * a ^ 3 - (19680 / 7) * a ^ 2 + 2304 * a) *
          (traceFreePoly 24 2).eval ⟪w, u⟫ +
        ((1400 / 17) * a ^ 5 - (25200 / 17) * a ^ 4 + 8190 * a ^ 3 - 13120 * a ^ 2) *
          (traceFreePoly 24 4).eval ⟪w, u⟫ +
        ((8960 / 19) * a ^ 5 - (17920 / 3) * a ^ 4 + 17472 * a ^ 3) *
          (traceFreePoly 24 6).eval ⟪w, u⟫ +
        (1152 * a ^ 5 - 7680 * a ^ 4) * (traceFreePoly 24 8).eval ⟪w, u⟫ +
        (1024 * a ^ 5) * (traceFreePoly 24 10).eval ⟪w, u⟫ := fun u _ ↦ by
      rw [hy_eq u]; exact dualNormPoly_expansion ‖y‖ ⟪w, u⟫
    rw [Finset.sum_congr rfl hterm]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
      hz2, hz4, hz6, hz8, hz10, hcard]
    ring

private lemma isEven_span_of_norm_sq_four_of_inner_int
    {T : Set (EuclideanSpace ℝ (Fin 24))}
    (hnorm : ∀ v ∈ T, ‖v‖ ^ 2 = 4)
    (hinner : ∀ v ∈ T, ∀ w ∈ T, ∃ m : ℤ, ⟪v, w⟫ = m) :
    IsEven (Submodule.span ℤ T) := by
  let M := Submodule.span ℤ T
  have hInt : IsIntegral M := by
    rw [isIntegral_iff_le_dual, Submodule.span_le]
    intro v hv
    have hv_le : M ≤ dual (Submodule.span ℤ {v}) := by
      rw [Submodule.span_le]
      intro w hw
      rw [SetLike.mem_coe, mem_dual]
      intro z hz
      obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.mp hz
      obtain ⟨m, hm⟩ := hinner w hw v hv
      exact ⟨k * m, by
        rw [← Int.cast_smul_eq_zsmul ℝ k v, real_inner_smul_right, hm]
        push_cast; ring⟩
    exact le_dual_comm.mp hv_le (Submodule.mem_span_singleton_self v)
  rw [isEven_iff]
  intro x hx
  refine Submodule.span_induction (p := fun x _ ↦ ∃ m : ℤ, ‖x‖ ^ 2 = 2 * m)
    (fun v hv ↦ ⟨2, by rw [hnorm v hv]; norm_num⟩)
    ⟨0, by simp⟩
    (fun a b ha hb ⟨ma, hma⟩ ⟨mb, hmb⟩ ↦ ?_)
    (fun n a _ ⟨ma, hma⟩ ↦ ?_) hx
  · obtain ⟨mc, hmc⟩ := isIntegral_iff.mp hInt a ha b hb
    refine ⟨ma + mc + mb, ?_⟩
    rw [norm_add_sq_real, hma, hmb, hmc]
    push_cast; ring
  · refine ⟨n ^ 2 * ma, ?_⟩
    rw [← Int.cast_smul_eq_zsmul ℝ n a, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hma]
    push_cast; ring

private lemma span_shell_four_unimodular_and_dual_le
    {K : Submodule ℤ (EuclideanSpace ℝ (Fin 24))} [DiscreteTopology K]
    (hmin_bound : ∀ (N : Submodule ℤ (EuclideanSpace ℝ (Fin 24))) [DiscreteTopology N]
      [IsZLattice ℝ N], (minNorm N / 2) ^ 24 ≤ covolume N)
    (hminK : minNorm K = 2)
    (hcard_shell : 196560 ≤ (shell K 4).ncard) :
    IsEven (Submodule.span ℤ (shell K 4)) ∧
      IsUnimodular (Submodule.span ℤ (shell K 4)) ∧
      dual K ≤ Submodule.span ℤ (shell K 4) ∧
      Submodule.span ℤ (shell K 4) ≤ K := by
  classical
  have := nontrivial_twentyFour
  set T : Set (EuclideanSpace ℝ (Fin 24)) := shell K 4
  have hT_sub : T ⊆ K := shell_subset K 4
  have hT_fin : T.Finite := finite_shell K 4
  let S : Finset (EuclideanSpace ℝ (Fin 24)) := hT_fin.toFinset
  have hS_card : S.card = T.ncard := by
    rw [← Set.ncard_coe_finset, hT_fin.coe_toFinset]
  let halfMap : EuclideanSpace ℝ (Fin 24) → EuclideanSpace ℝ (Fin 24) := fun v ↦ (2⁻¹ : ℝ) • v
  have hhalf_inj : Function.Injective halfMap := smul_right_injective _ (by norm_num)
  let F : Finset (EuclideanSpace ℝ (Fin 24)) := S.image halfMap
  have hF_card_ge : 196560 ≤ F.card := by
    rwa [Finset.card_image_of_injective S hhalf_inj, hS_card]
  have hS_norm : ∀ v ∈ S, ‖v‖ = 2 := fun v hv ↦ by
    have hv4 : ‖v‖ ^ 2 = 4 := (mem_shell.mp (hT_fin.mem_toFinset.mp hv)).2
    nlinarith [norm_nonneg v]
  have hF_norm : ∀ u ∈ F, ‖u‖ = 1 := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨v, hv, rfl⟩
    rw [norm_smul, Real.norm_of_nonneg (by positivity), hS_norm v hv]; norm_num
  have hF_inner : ∀ u ∈ F, ∀ w ∈ F, u ≠ w → ⟪u, w⟫ ≤ 1 / 2 := by
    intro u hu w hw huw
    rcases Finset.mem_image.mp hu with ⟨v₁, hv₁, rfl⟩
    rcases Finset.mem_image.mp hw with ⟨v₂, hv₂, rfl⟩
    have hv_ne : v₁ ≠ v₂ := fun h ↦ huw (congrArg halfMap h)
    have hdiff_mem : v₁ - v₂ ∈ K :=
      K.sub_mem (hT_sub (hT_fin.mem_toFinset.mp hv₁)) (hT_sub (hT_fin.mem_toFinset.mp hv₂))
    have hdiff_norm : 2 ≤ ‖v₁ - v₂‖ := hminK ▸ minNorm_le_norm hdiff_mem (sub_ne_zero.mpr hv_ne)
    have hsq : 4 ≤ ‖v₁ - v₂‖ ^ 2 := by nlinarith [norm_nonneg (v₁ - v₂)]
    rw [norm_sub_sq_real, (mem_shell.mp (hT_fin.mem_toFinset.mp hv₁)).2,
      (mem_shell.mp (hT_fin.mem_toFinset.mp hv₂)).2] at hsq
    simp only [halfMap, real_inner_smul_left, real_inner_smul_right]
    linarith
  obtain ⟨hF_card, hF_int, hF_tf⟩ := tight_kissing24_rigidity hF_norm hF_inner hF_card_ge
  have hS_eq_image : S = F.image (fun u ↦ (2 : ℝ) • u) := by
    ext v
    simp only [F, halfMap, Finset.mem_image]
    refine ⟨fun hv ↦ ⟨(2⁻¹ : ℝ) • v, ⟨v, hv, rfl⟩, by simp⟩, ?_⟩
    rintro ⟨u, ⟨w, hw, rfl⟩, rfl⟩
    simpa using hw
  have hT_inner : ∀ v ∈ T, ∀ w ∈ T, ∃ m : ℤ, ⟪v, w⟫ = m := by
    intro v hv w hw
    by_cases hvw : v = w
    · subst hvw
      exact ⟨4, by rw [real_inner_self_eq_norm_sq, (mem_shell.mp hv).2]; norm_num⟩
    · have hu_mem : halfMap v ∈ F := Finset.mem_image_of_mem halfMap (hT_fin.mem_toFinset.mpr hv)
      have hw_mem : halfMap w ∈ F := Finset.mem_image_of_mem halfMap (hT_fin.mem_toFinset.mpr hw)
      obtain ⟨m, hm⟩ := hF_int _ hu_mem _ hw_mem (fun h ↦ hvw (hhalf_inj h))
      refine ⟨m, ?_⟩
      simp only [halfMap, real_inner_smul_left, real_inner_smul_right] at hm
      linarith
  set M : Submodule ℤ (EuclideanSpace ℝ (Fin 24)) := Submodule.span ℤ T
  have hMK : M ≤ K := Submodule.span_le.mpr hT_sub
  have hEven : IsEven M :=
    isEven_span_of_norm_sq_four_of_inner_int (fun _ hv ↦ (mem_shell.mp hv).2) hT_inner
  have hInt : IsIntegral M := hEven.isIntegral
  have : DiscreteTopology M := hEven.discreteTopology
  have hspan_top : Submodule.span ℝ (M : Set (EuclideanSpace ℝ (Fin 24))) = ⊤ := by
    rw [Submodule.span_span_of_tower ℤ ℝ T, ← Submodule.orthogonal_eq_bot_iff, eq_bot_iff]
    intro y hy
    rw [Submodule.mem_bot]
    by_contra hy0
    have hsum0 : ∑ u ∈ F, ⟪y, (2 : ℝ) • u⟫ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      have hvS : (2 : ℝ) • u ∈ S := hS_eq_image ▸ Finset.mem_image_of_mem _ hu
      have hvT : (2 : ℝ) • u ∈ T := hT_fin.mem_toFinset.mp hvS
      rw [Submodule.inner_left_of_mem_orthogonal (Submodule.subset_span hvT) hy, sq, mul_zero]
    have hsum_pos := (sum_inner_sq_and_dualNormPoly_of_tight_kissing24 hF_norm hF_card hF_tf hy0).1
    rw [hsum0] at hsum_pos
    have : ‖y‖ = 0 := by nlinarith [norm_nonneg y]
    exact hy0 (norm_eq_zero.mp this)
  have : IsZLattice ℝ M := ⟨hspan_top⟩
  have hdualM_min : 2 ≤ minNorm (dual M) := by
    rw [le_minNorm_iff (dual M)]
    intro z hz hz0
    by_contra hlt
    push Not at hlt
    have hsum_pos : 0 < ∑ u ∈ F, dualNormPoly ⟪z, (2 : ℝ) • u⟫ := by
      rw [(sum_inner_sq_and_dualNormPoly_of_tight_kissing24 hF_norm hF_card hF_tf hz0).2]
      have hz_sq_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz0)
      have hz_sq_lt : ‖z‖ ^ 2 < 4 := by nlinarith [norm_nonneg z]
      have f1 : 0 < 4 - ‖z‖ ^ 2 := by linarith
      have f2 : 0 < 6 - ‖z‖ ^ 2 := by linarith
      have f3 : 0 < 8 - ‖z‖ ^ 2 := by linarith
      have f4 : 0 < 26 - 3 * ‖z‖ ^ 2 := by linarith
      positivity
    have hsum_zero : ∑ u ∈ F, dualNormPoly ⟪z, (2 : ℝ) • u⟫ = 0 := by
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      have hvS : (2 : ℝ) • u ∈ S := hS_eq_image ▸ Finset.mem_image_of_mem _ hu
      have hvT : (2 : ℝ) • u ∈ T := hT_fin.mem_toFinset.mp hvS
      obtain ⟨m, hm⟩ := mem_dual.mp hz ((2 : ℝ) • u) (Submodule.subset_span hvT)
      have habs : |(m : ℝ)| < 4 := by
        rw [← hm]
        calc |⟪z, (2 : ℝ) • u⟫| ≤ ‖z‖ * ‖(2 : ℝ) • u‖ := abs_real_inner_le_norm z _
          _ = ‖z‖ * 2 := by rw [hS_norm _ hvS]
          _ < 4 := by linarith
      have hm_lt : -4 < m ∧ m < 4 := by
        obtain ⟨h1, h2⟩ := abs_lt.mp habs
        exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
      have hm_le : -3 ≤ m ∧ m ≤ 3 := ⟨by omega, by omega⟩
      rcases hm_le with ⟨hlo, hhi⟩
      rw [hm]
      interval_cases m <;> norm_num [dualNormPoly]
    linarith
  have hcov_dualM : 1 ≤ covolume (dual M) := by
    have hb := hmin_bound (dual M)
    have h1 : (1 : ℝ) ^ 24 ≤ (minNorm (dual M) / 2) ^ 24 :=
      pow_le_pow_left₀ zero_le_one (by linarith) 24
    linarith [show (1 : ℝ) ^ 24 = 1 by norm_num]
  have hM_min : 2 ≤ minNorm M := by
    rw [le_minNorm_iff M]
    intro v hv hv0
    exact hminK ▸ minNorm_le_norm (hMK hv) hv0
  have hcov_M_ge : 1 ≤ covolume M := by
    have hb := hmin_bound M
    have h1 : (1 : ℝ) ^ 24 ≤ (minNorm M / 2) ^ 24 :=
      pow_le_pow_left₀ zero_le_one (by linarith) 24
    linarith [show (1 : ℝ) ^ 24 = 1 by norm_num]
  have hcov_M_pos : 0 < covolume M := covolume_pos M volume
  have hcov_M_le : covolume M ≤ 1 := by
    rw [covolume_dual] at hcov_dualM
    exact (one_le_inv₀ hcov_M_pos).mp hcov_dualM
  have hcov_M : covolume M = 1 := le_antisymm hcov_M_le hcov_M_ge
  have hUni : IsUnimodular M := hInt.isUnimodular_iff_covolume_eq_one.mpr hcov_M
  exact ⟨hEven, hUni, hUni.dual_eq ▸ dual_anti hMK, hMK⟩

private lemma representationNumber_two_eq_zero_of_four_le_norm_sq
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin 24))}
    (h4 : ∀ v ∈ L, v ≠ 0 → (4 : ℝ) ≤ ‖v‖ ^ 2) :
    representationNumber L 2 = 0 := by
  have hempty : shell L 2 = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun v hv ↦ ?_
    obtain ⟨hvL, hsq⟩ := mem_shell.mp hv
    have hv0 : v ≠ 0 := by rintro rfl; norm_num at hsq
    linarith [h4 v hvL hv0]
  rw [representationNumber_def, hempty, Set.ncard_empty]

private lemma representationNumber_four_leechUnitLattice :
    representationNumber leechUnitLattice 4 = 196560 :=
  isEven_leechUnitLattice.representationNumber_four_of_rootless isUnimodular_leechUnitLattice
    finrank_euclideanSpace_fin
    (representationNumber_two_eq_zero_of_four_le_norm_sq
      fun _ ↦ four_le_norm_sq_of_mem_leechUnitLattice)

private lemma one_add_leech_shell_le_latticeTheta {t : ℝ} (ht : 0 < t) :
    1 + 196560 * Real.exp (-4 * Real.pi * t) ≤ latticeTheta leechUnitLattice t := by
  classical
  have hfin_shell : (shell leechUnitLattice 4).Finite := finite_shell leechUnitLattice 4
  let P : Set leechUnitLattice := Subtype.val ⁻¹' shell leechUnitLattice 4
  have hP_fin : P.Finite := hfin_shell.preimage Subtype.coe_injective.injOn
  let S₀ : Finset leechUnitLattice := hP_fin.toFinset
  have h0_notMem : (0 : leechUnitLattice) ∉ S₀ := by
    rw [hP_fin.mem_toFinset]
    intro h0
    have hsq := (mem_shell.mp h0).2
    simp at hsq
  have hcard : S₀.card = 196560 := by
    have himg : S₀.image Subtype.val = hfin_shell.toFinset := by
      ext v
      simp only [S₀, P, Finset.mem_image, hP_fin.mem_toFinset, hfin_shell.mem_toFinset]
      exact ⟨fun ⟨q, hq, hqv⟩ ↦ hqv ▸ hq, fun hv ↦ ⟨⟨v, (mem_shell.mp hv).1⟩, hv, rfl⟩⟩
    have hc1 : S₀.card = hfin_shell.toFinset.card := by
      rw [← himg, Finset.card_image_of_injective _ Subtype.coe_injective]
    rw [hc1, ← Set.ncard_coe_finset, hfin_shell.coe_toFinset, ← representationNumber_def,
      representationNumber_four_leechUnitLattice]
  rw [latticeTheta_def]
  have hle := Summable.sum_le_tsum (insert (0 : leechUnitLattice) S₀)
    (fun _ _ ↦ (Real.exp_pos _).le) (summable_latticeTheta leechUnitLattice ht)
  rw [Finset.sum_insert h0_notMem] at hle
  have hS₀_sum : ∑ q ∈ S₀, Real.exp (-Real.pi * ‖(q : EuclideanSpace ℝ (Fin 24))‖ ^ 2 * t) =
      196560 * Real.exp (-4 * Real.pi * t) := by
    have hcongr : ∀ q ∈ S₀, Real.exp (-Real.pi * ‖(q : EuclideanSpace ℝ (Fin 24))‖ ^ 2 * t) =
        Real.exp (-4 * Real.pi * t) := fun q hq ↦ by
      have hsq := (mem_shell.mp (hP_fin.mem_toFinset.mp hq)).2
      rw [hsq]; ring_nf
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hcard, nsmul_eq_mul]
    norm_num
  have h0_val :
      Real.exp (-Real.pi * ‖((0 : leechUnitLattice) : EuclideanSpace ℝ (Fin 24))‖ ^ 2 * t) = 1 := by
    simp
  linarith

private lemma ncard_shell_four_ge_of_minNorm_ge_two
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin 24))} [DiscreteTopology L]
    (hmin : ∀ v ∈ L, v ≠ 0 → 2 ≤ ‖v‖)
    (hθ : ∀ {t : ℝ}, 0 < t → latticeTheta leechUnitLattice t ≤ latticeTheta L t) :
    196560 ≤ (shell L 4).ncard := by
  classical
  let B : Set (EuclideanSpace ℝ (Fin 24)) :=
    (closedBall 0 3 ∩ (L : Set (EuclideanSpace ℝ (Fin 24)))) \ ({0} ∪ shell L 4)
  have hDiscAdd : DiscreteTopology L.toAddSubgroup := ‹DiscreteTopology L›
  have hB_fin : B.Finite := (L.toAddSubgroup.finite_inter isBounded_closedBall).sdiff
  have hgap : ∃ δ > (0 : ℝ), ∀ v ∈ L, v ≠ 0 → v ∉ shell L 4 → 4 + δ ≤ ‖v‖ ^ 2 := by
    by_cases hB : B.Nonempty
    · obtain ⟨v₀, hv₀B, hv₀_min⟩ := B.exists_min_image (fun v ↦ ‖v‖ ^ 2 - 4) hB_fin hB
      have hv₀L : v₀ ∈ L := hv₀B.1.2
      have hv₀0 : v₀ ≠ 0 := fun h ↦ hv₀B.2 (Or.inl h)
      have hv₀_not4 : ‖v₀‖ ^ 2 ≠ 4 := fun h ↦ hv₀B.2 (Or.inr (mem_shell.mpr ⟨hv₀L, h⟩))
      have hv₀_gt4 : 4 < ‖v₀‖ ^ 2 :=
        lt_of_le_of_ne (by nlinarith [hmin v₀ hv₀L hv₀0]) hv₀_not4.symm
      refine ⟨min (‖v₀‖ ^ 2 - 4) 1, lt_min (sub_pos.mpr hv₀_gt4) zero_lt_one,
        fun v hvL hv0 hv_sh ↦ ?_⟩
      by_cases hv3 : ‖v‖ ≤ 3
      · have hvB : v ∈ B := ⟨⟨by simpa [mem_closedBall_zero_iff] using hv3, hvL⟩,
          fun h ↦ h.elim hv0 hv_sh⟩
        linarith [min_le_left (‖v₀‖ ^ 2 - 4) 1, hv₀_min v hvB]
      · push Not at hv3
        have : 9 < ‖v‖ ^ 2 := by nlinarith
        linarith [min_le_right (‖v₀‖ ^ 2 - 4) 1]
    · refine ⟨1, zero_lt_one, fun v hvL hv0 hv_sh ↦ ?_⟩
      by_cases hv3 : ‖v‖ ≤ 3
      · exfalso
        exact hB ⟨v, ⟨⟨by simpa [mem_closedBall_zero_iff] using hv3, hvL⟩,
          fun h ↦ h.elim hv0 hv_sh⟩⟩
      · push Not at hv3
        nlinarith
  obtain ⟨δ, hδ, hδ_le⟩ := hgap
  have hfin_shell : (shell L 4).Finite := finite_shell L 4
  let P : Set L := Subtype.val ⁻¹' shell L 4
  have hP_fin : P.Finite := hfin_shell.preimage Subtype.coe_injective.injOn
  let S₀ : Finset L := hP_fin.toFinset
  have h0_notMem : (0 : L) ∉ S₀ := by
    rw [hP_fin.mem_toFinset]
    intro h0
    have hsq := (mem_shell.mp h0).2
    simp at hsq
  have hS₀_card : S₀.card = (shell L 4).ncard := by
    have himg : S₀.image Subtype.val = hfin_shell.toFinset := by
      ext v
      simp only [S₀, P, Finset.mem_image, hP_fin.mem_toFinset, hfin_shell.mem_toFinset]
      exact ⟨fun ⟨q, hq, hqv⟩ ↦ hqv ▸ hq, fun hv ↦ ⟨⟨v, (mem_shell.mp hv).1⟩, hv, rfl⟩⟩
    rw [← Set.ncard_coe_finset, ← hfin_shell.coe_toFinset]
    rw [Set.ncard_coe_finset, Set.ncard_coe_finset, ← himg,
      Finset.card_image_of_injective _ Subtype.coe_injective]
  let C : ℝ := Real.exp (4 * Real.pi) * latticeTheta L 1
  have hC_nn : 0 ≤ C := mul_nonneg (Real.exp_pos _).le (latticeTheta_nonneg L 1)
  have hπδ : 0 < Real.pi * δ := mul_pos Real.pi_pos hδ
  let u : ℝ := (C + 1) / (Real.pi * δ)
  have hu_nn : 0 ≤ u := div_nonneg (by linarith) hπδ.le
  have ht_pos : 0 < 1 + u := by linarith
  let A : Finset L := insert 0 S₀
  have hsplit : latticeTheta L (1 + u) =
      (∑ q ∈ A, Real.exp (-Real.pi * ‖(q : EuclideanSpace ℝ (Fin 24))‖ ^ 2 * (1 + u))) +
        ∑' q : {q : L // q ∉ A},
          Real.exp (-Real.pi * ‖(q.1 : EuclideanSpace ℝ (Fin 24))‖ ^ 2 * (1 + u)) := by
    rw [latticeTheta_def,
      ← (summable_latticeTheta L ht_pos).sum_add_tsum_subtype_compl A]
  have hA_sum : ∑ q ∈ A, Real.exp (-Real.pi * ‖(q : EuclideanSpace ℝ (Fin 24))‖ ^ 2 * (1 + u)) =
      1 + ((shell L 4).ncard : ℝ) * Real.exp (-4 * Real.pi * (1 + u)) := by
    rw [Finset.sum_insert h0_notMem]
    have h0_val : Real.exp
        (-Real.pi * ‖((0 : L) : EuclideanSpace ℝ (Fin 24))‖ ^ 2 * (1 + u)) = 1 := by simp
    have hS₀_val : ∑ q ∈ S₀,
        Real.exp (-Real.pi * ‖(q : EuclideanSpace ℝ (Fin 24))‖ ^ 2 * (1 + u)) =
        ((shell L 4).ncard : ℝ) * Real.exp (-4 * Real.pi * (1 + u)) := by
      have hcongr : ∀ q ∈ S₀,
          Real.exp (-Real.pi * ‖(q : EuclideanSpace ℝ (Fin 24))‖ ^ 2 * (1 + u)) =
          Real.exp (-4 * Real.pi * (1 + u)) := fun q hq ↦ by
        have hsq := (mem_shell.mp (hP_fin.mem_toFinset.mp hq)).2
        rw [hsq]; ring_nf
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hS₀_card, nsmul_eq_mul]
    rw [h0_val, hS₀_val]
  have htail_le : (∑' q : {q : L // q ∉ A},
        Real.exp (-Real.pi * ‖(q.1 : EuclideanSpace ℝ (Fin 24))‖ ^ 2 * (1 + u))) ≤
      Real.exp (-4 * Real.pi * (1 + u)) * (C * Real.exp (-Real.pi * δ * u)) := by
    let factor : ℝ := Real.exp (-4 * Real.pi * (1 + u)) * Real.exp (4 * Real.pi) *
      Real.exp (-Real.pi * δ * u)
    have hpt : ∀ q : {q : L // q ∉ A},
        Real.exp (-Real.pi * ‖(q.1 : EuclideanSpace ℝ (Fin 24))‖ ^ 2 * (1 + u)) ≤
          factor * Real.exp (-Real.pi * ‖(q.1 : EuclideanSpace ℝ (Fin 24))‖ ^ 2 * 1) := by
      intro q
      have hq0 : (q.1 : EuclideanSpace ℝ (Fin 24)) ≠ 0 := fun h0 ↦
        q.2 (Finset.mem_insert.mpr (Or.inl (Subtype.ext h0)))
      have hq_sh : (q.1 : EuclideanSpace ℝ (Fin 24)) ∉ shell L 4 := fun hsh ↦
        q.2 (Finset.mem_insert.mpr (Or.inr (hP_fin.mem_toFinset.mpr hsh)))
      have hsq_ge : 4 + δ ≤ ‖(q.1 : EuclideanSpace ℝ (Fin 24))‖ ^ 2 :=
        hδ_le _ q.1.2 hq0 hq_sh
      rw [show factor * Real.exp (-Real.pi * ‖(q.1 : EuclideanSpace ℝ (Fin 24))‖ ^ 2 * 1) =
          Real.exp ((-4 * Real.pi * (1 + u)) + (4 * Real.pi) + (-Real.pi * δ * u) +
            (-Real.pi * ‖(q.1 : EuclideanSpace ℝ (Fin 24))‖ ^ 2 * 1)) by
        simp only [factor, Real.exp_add], Real.exp_le_exp]
      have hmul_le : Real.pi * (4 + δ) * u ≤
          Real.pi * ‖(q.1 : EuclideanSpace ℝ (Fin 24))‖ ^ 2 * u :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_ge Real.pi_pos.le) hu_nn
      linarith
    have hsum1 := (summable_latticeTheta L zero_lt_one).subtype (· ∉ A)
    calc (∑' q : {q : L // q ∉ A},
            Real.exp (-Real.pi * ‖(q.1 : EuclideanSpace ℝ (Fin 24))‖ ^ 2 * (1 + u)))
        ≤ ∑' q : {q : L // q ∉ A},
            factor * Real.exp (-Real.pi * ‖(q.1 : EuclideanSpace ℝ (Fin 24))‖ ^ 2 * 1) :=
          Summable.tsum_le_tsum hpt ((summable_latticeTheta L ht_pos).subtype _)
            (hsum1.mul_left factor)
      _ = factor * ∑' q : {q : L // q ∉ A},
            Real.exp (-Real.pi * ‖(q.1 : EuclideanSpace ℝ (Fin 24))‖ ^ 2 * 1) := tsum_mul_left
      _ ≤ factor * latticeTheta L 1 := by
          have hsub_le : (∑' q : {q : L // q ∉ A},
              Real.exp (-Real.pi * ‖(q.1 : EuclideanSpace ℝ (Fin 24))‖ ^ 2 * 1)) ≤
              latticeTheta L 1 := by
            have h1 := (summable_latticeTheta L zero_lt_one).sum_add_tsum_subtype_compl A
            have h2 : 0 ≤ ∑ q ∈ A,
                Real.exp (-Real.pi * ‖(q : EuclideanSpace ℝ (Fin 24))‖ ^ 2 * 1) :=
              Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
            rw [latticeTheta_def]
            linarith
          exact mul_le_mul_of_nonneg_left hsub_le (by positivity)
      _ = Real.exp (-4 * Real.pi * (1 + u)) * (C * Real.exp (-Real.pi * δ * u)) := by
          simp only [factor, C]; ring
  have hlow := (one_add_leech_shell_le_latticeTheta ht_pos).trans (hθ ht_pos)
  rw [hsplit, hA_sum] at hlow
  have hexp_pos : 0 < Real.exp (-4 * Real.pi * (1 + u)) := Real.exp_pos _
  have hineq : 196560 * Real.exp (-4 * Real.pi * (1 + u)) ≤
      (((shell L 4).ncard : ℝ) + C * Real.exp (-Real.pi * δ * u)) *
        Real.exp (-4 * Real.pi * (1 + u)) := by linarith
  have hcancel : (196560 : ℝ) ≤ ((shell L 4).ncard : ℝ) + C * Real.exp (-Real.pi * δ * u) :=
    le_of_mul_le_mul_right hineq hexp_pos
  have hCu_lt_one : C * Real.exp (-Real.pi * δ * u) < 1 := by
    have hprod : Real.pi * δ * u = C + 1 := mul_div_cancel₀ (C + 1) hπδ.ne'
    rw [show -Real.pi * δ * u = -(Real.pi * δ * u) by ring, hprod, Real.exp_neg,
      ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    have h1 := Real.add_one_le_exp (C + 1)
    linarith
  have hlt_succ : (196560 : ℝ) < ((shell L 4).ncard : ℝ) + 1 := by linarith
  have hnat : 196560 < (shell L 4).ncard + 1 := by exact_mod_cast hlt_succ
  omega

private lemma latticeTheta_eq_leechUnitLattice_of_even_unimodular_rootless
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin 24))} [DiscreteTopology L] [IsZLattice ℝ L]
    (hEven : IsEven L) (hUni : IsUnimodular L) (hroot : representationNumber L 2 = 0) :
    latticeTheta L 1 = latticeTheta leechUnitLattice 1 := by
  have hroot_leech : representationNumber leechUnitLattice 2 = 0 :=
    representationNumber_two_eq_zero_of_four_le_norm_sq
      fun _ ↦ four_le_norm_sq_of_mem_leechUnitLattice
  rw [latticeTheta_eq_re_thetaSeries L zero_lt_one,
    latticeTheta_eq_re_thetaSeries leechUnitLattice zero_lt_one,
    hEven.thetaSeries_eq_E₄_cube_add_mul_discriminant hUni finrank_euclideanSpace_fin,
    isEven_leechUnitLattice.thetaSeries_eq_E₄_cube_add_mul_discriminant
      isUnimodular_leechUnitLattice finrank_euclideanSpace_fin,
    hroot, hroot_leech]

private lemma minNorm_le_two_and_isIsometric_of_theta_bound
    (hθ : ∀ {M : Submodule ℤ (EuclideanSpace ℝ (Fin 24))}, IsUnitCovolume M →
      ∀ {t : ℝ}, 0 < t →
        latticeTheta leechUnitLattice t ≤ latticeTheta M t ∧
          (latticeTheta M t = latticeTheta leechUnitLattice t ↔ IsIsometric M leechUnitLattice)) :
    (∀ (N : Submodule ℤ (EuclideanSpace ℝ (Fin 24))) [DiscreteTopology N] [IsZLattice ℝ N],
      (minNorm N / 2) ^ 24 ≤ covolume N) ∧
      ∀ {L : Submodule ℤ (EuclideanSpace ℝ (Fin 24))}, IsUnitCovolume L →
        minNorm L = 2 → IsIsometric L leechUnitLattice := by
  have := nontrivial_twentyFour
  have hunit_le : ∀ {M : Submodule ℤ (EuclideanSpace ℝ (Fin 24))}, IsUnitCovolume M →
      minNorm M ≤ 2 := by
    intro M hM
    have : DiscreteTopology M := hM.discreteTopology
    have : IsZLattice ℝ M := hM.isZLattice
    by_contra hgt
    push Not at hgt
    have hcard := ncard_shell_four_ge_of_minNorm_ge_two
      (fun v hv hv0 ↦ hgt.le.trans (minNorm_le_norm hv hv0))
      (fun ht ↦ (hθ hM ht).1)
    have hemp : shell M 4 = ∅ :=
      shell_eq_empty_of_lt_minNorm_sq M (by norm_num) (by nlinarith)
    rw [hemp, Set.ncard_empty] at hcard
    omega
  have hmin_bound : ∀ (N : Submodule ℤ (EuclideanSpace ℝ (Fin 24))) [DiscreteTopology N]
      [IsZLattice ℝ N], (minNorm N / 2) ^ 24 ≤ covolume N := by
    intro N _ _
    have hcov_pos : 0 < covolume N := covolume_pos N volume
    set c : ℝ := covolume N ^ (-(24 : ℝ)⁻¹)
    have hc_pos : 0 < c := Real.rpow_pos_of_pos hcov_pos _
    let N₁ : Submodule ℤ (EuclideanSpace ℝ (Fin 24)) := c • N
    have hunit : IsUnitCovolume N₁ := by
      simpa [N₁, c, finrank_euclideanSpace_fin] using
        isUnitCovolume_covolume_inv_pow_smul N (by simp)
    have : DiscreteTopology N₁ := hunit.discreteTopology
    have : IsZLattice ℝ N₁ := hunit.isZLattice
    have hle2 : minNorm N₁ ≤ 2 := hunit_le hunit
    let U := LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 24))
    have hset : (N₁ : Set (EuclideanSpace ℝ (Fin 24))) =
        c • (U '' (N : Set (EuclideanSpace ℝ (Fin 24)))) := by
      simp [N₁, U, Submodule.coe_pointwise_smul]
    rw [minNorm_eq_mul_of_similarity hc_pos hset] at hle2
    have hpow_c : c ^ 24 = (covolume N)⁻¹ := by
      rw [← Real.rpow_natCast c 24, ← Real.rpow_mul hcov_pos.le]
      norm_num
      exact Real.rpow_neg_one (covolume N)
    have hpow_le : (c * (minNorm N / 2)) ^ 24 ≤ 1 ^ 24 :=
      pow_le_pow_left₀ (mul_nonneg hc_pos.le (div_nonneg (minNorm_nonneg N) zero_le_two))
        (by linarith) 24
    rw [mul_pow, hpow_c, one_pow, inv_mul_le_iff₀ hcov_pos, mul_one] at hpow_le
    exact hpow_le
  refine ⟨hmin_bound, fun {L} hL hminL ↦ ?_⟩
  have : DiscreteTopology L := hL.discreteTopology
  have : IsZLattice ℝ L := hL.isZLattice
  have hcardL : 196560 ≤ (shell L 4).ncard :=
    ncard_shell_four_ge_of_minNorm_ge_two
      (fun v hv hv0 ↦ hminL ▸ minNorm_le_norm hv hv0)
      (fun ht ↦ (hθ hL ht).1)
  obtain ⟨hEvenM, hUniM, hdualL_le_M, hM_le_L⟩ :=
    span_shell_four_unimodular_and_dual_le hmin_bound hminL hcardL
  have hdualL_le_L : dual L ≤ L := hdualL_le_M.trans hM_le_L
  have hdualL_unit : IsUnitCovolume (dual L) := hL.dual
  have hmin_dualL : minNorm (dual L) = 2 := by
    refine le_antisymm (hunit_le hdualL_unit) ?_
    rw [le_minNorm_iff (dual L)]
    intro y hy hy0
    exact hminL ▸ minNorm_le_norm (hdualL_le_L hy) hy0
  have hcard_dualL : 196560 ≤ (shell (dual L) 4).ncard :=
    ncard_shell_four_ge_of_minNorm_ge_two
      (fun y hy hy0 ↦ hmin_dualL ▸ minNorm_le_norm hy hy0)
      (fun ht ↦ (hθ hdualL_unit ht).1)
  obtain ⟨-, -, hddL_le_M', hM'_le_dualL⟩ :=
    span_shell_four_unimodular_and_dual_le hmin_bound hmin_dualL hcard_dualL
  have hL_le_dualL : L ≤ dual L := by
    simpa [dual_dual L] using hddL_le_M'.trans hM'_le_dualL
  have hL_eq_M : L = Submodule.span ℤ (shell L 4) :=
    le_antisymm (hL_le_dualL.trans hdualL_le_M) hM_le_L
  have hEvenL : IsEven L := hL_eq_M ▸ hEvenM
  have hUniL : IsUnimodular L := hL_eq_M ▸ hUniM
  have hrootL : representationNumber L 2 = 0 :=
    representationNumber_two_eq_zero_of_four_le_norm_sq fun v hv hv0 ↦ by
      have h2 : 2 ≤ ‖v‖ := hminL ▸ minNorm_le_norm hv hv0
      nlinarith
  exact (hθ hL zero_lt_one).2.mp
    (latticeTheta_eq_leechUnitLattice_of_even_unimodular_rootless hEvenL hUniL hrootL)

private lemma areSimilar_of_isIsometric {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L₁ L₂ : Submodule ℤ E} (h : IsIsometric L₁ L₂) : AreSimilar L₁ L₂ := by
  obtain ⟨e, he⟩ := isIsometric_iff_forall_mem.mp h
  refine ⟨1, one_pos, e.symm, ?_⟩
  rw [one_smul]
  ext x
  simp only [SetLike.mem_coe, Set.mem_image]
  exact ⟨fun hx ↦ ⟨e x, (he x).mpr hx, e.symm_apply_apply x⟩,
    fun ⟨y, hy, hyx⟩ ↦ hyx ▸ (he (e.symm y)).mp (by simpa using hy)⟩

private theorem isUniqueDensestLattice_euclideanLeechLattice_of_theta_bound
    (hθ : ∀ {M : Submodule ℤ (EuclideanSpace ℝ (Fin 24))}, IsUnitCovolume M →
      ∀ {t : ℝ}, 0 < t →
        latticeTheta leechUnitLattice t ≤ latticeTheta M t ∧
          (latticeTheta M t = latticeTheta leechUnitLattice t ↔ IsIsometric M leechUnitLattice)) :
    IsUniqueDensestLattice TauCeti.euclideanLeechLattice := by
  have := nontrivial_twentyFour
  obtain ⟨hmin_bound, hiso_of_min2⟩ := minNorm_le_two_and_isIsometric_of_theta_bound hθ
  have heucl_unit : IsUnitCovolume TauCeti.euclideanLeechLattice :=
    ⟨inferInstance, TauCeti.span_real_euclideanLeechLattice,
      TauCeti.covolume_euclideanLeechLattice⟩
  have hiso_eucl : IsIsometric TauCeti.euclideanLeechLattice leechUnitLattice :=
    hiso_of_min2 heucl_unit TauCeti.minNorm_euclideanLeechLattice
  have hball_pos : 0 < Real.pi ^ 12 / (Nat.factorial 12 : ℝ) :=
    div_pos (pow_pos Real.pi_pos 12) (Nat.cast_pos.mpr (Nat.factorial_pos 12))
  intro L _ _
  have hcov_pos : 0 < covolume L := covolume_pos L volume
  have hdens_eq : canonicalPackingDensity L =
      ((minNorm L / 2) ^ 24 / covolume L) * (Real.pi ^ 12 / (Nat.factorial 12 : ℝ)) := by
    rw [canonicalPackingDensity_eq_mul_volume_unitBall (Nat.succ_pos 23) L,
      TauCeti.volume_real_unitBall_twentyFour, div_mul_eq_mul_div]
  have hratio_le : (minNorm L / 2) ^ 24 / covolume L ≤ 1 :=
    (div_le_one hcov_pos).mpr (hmin_bound L)
  have hle : canonicalPackingDensity L ≤ canonicalPackingDensity TauCeti.euclideanLeechLattice := by
    rw [hdens_eq, TauCeti.canonicalPackingDensity_euclideanLeechLattice]
    nlinarith
  refine ⟨hle, ⟨fun heq ↦ ?_, fun hsim ↦ hsim.canonicalPackingDensity_eq (Nat.succ_pos 23)⟩⟩
  set c : ℝ := covolume L ^ (-(24 : ℝ)⁻¹)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hcov_pos _
  let L₁ : Submodule ℤ (EuclideanSpace ℝ (Fin 24)) := c • L
  have hL₁_unit : IsUnitCovolume L₁ := by
    simpa [L₁, c, finrank_euclideanSpace_fin] using
      isUnitCovolume_covolume_inv_pow_smul L (by simp)
  have : DiscreteTopology L₁ := hL₁_unit.discreteTopology
  have : IsZLattice ℝ L₁ := hL₁_unit.isZLattice
  have hsim_c : AreSimilar L₁ L := AreSimilar.of_smul hc_pos L
  have hdens_L₁ : canonicalPackingDensity L₁ =
      Real.pi ^ 12 / (Nat.factorial 12 : ℝ) := by
    rw [hsim_c.canonicalPackingDensity_eq (Nat.succ_pos 23), heq,
      TauCeti.canonicalPackingDensity_euclideanLeechLattice]
  rw [canonicalPackingDensity_eq_mul_volume_unitBall (Nat.succ_pos 23) L₁,
    hL₁_unit.covolume_eq_one, div_one, TauCeti.volume_real_unitBall_twentyFour] at hdens_L₁
  have hpow1 : (minNorm L₁ / 2) ^ 24 = 1 ^ 24 := by
    rw [one_pow]
    exact mul_right_cancel₀ hball_pos.ne' (hdens_L₁.trans (one_mul _).symm)
  have hhalf1 : minNorm L₁ / 2 = 1 :=
    (pow_left_inj₀ (div_nonneg (minNorm_nonneg L₁) zero_le_two) zero_le_one
      (Nat.succ_ne_zero 23)).mp hpow1
  have hmin_L₁ : minNorm L₁ = 2 := by linarith
  have hiso_L₁ : IsIsometric L₁ TauCeti.euclideanLeechLattice :=
    (hiso_of_min2 hL₁_unit hmin_L₁).trans hiso_eucl.symm
  exact hsim_c.symm.trans (areSimilar_of_isIsometric hiso_L₁)

end TightShellAndThetaRigidity

/-! ### Cohn–Kumar Leech Lattice Optimality and Uniqueness -/

/-- **Optimality and Uniqueness of the Leech Lattice Among $24$-Dimensional Lattices**
(Cohn–Kumar 2009, *Ann. of Math.* (2) **170**, 1003–1050; Cohn–Kumar–Miller–Radchenko–Viazovska
2017, 2022): the Euclidean Leech lattice `TauCeti.euclideanLeechLattice`
($\Lambda_{24} \le \mathbb{R}^{24}$) is the unique densest discrete full-rank $\mathbb{Z}$-lattice
in `EuclideanSpace ℝ (Fin 24)` up to positive scaling and linear isometries, achieving canonical
lattice packing density $\pi^{12} / 12!$. -/
@[megatheorem_corollary]
theorem ckmr_leech_unique_densest_lattice :
    IsUniqueDensestLattice TauCeti.euclideanLeechLattice :=
  isUniqueDensestLattice_euclideanLeechLattice_of_theta_bound
    fun hM _ ht ↦ ckmrv_leech_latticeTheta_ge hM ht

/-! ### Corollaries: Optimal Density, Uniqueness, and Hermite Constant $\gamma_{24}$ -/

/-- The Euclidean Leech lattice is a densest discrete full-rank lattice in $\mathbb{R}^{24}$. -/
@[megatheorem_corollary]
theorem isDensestLattice_euclideanLeechLattice :
    IsDensestLattice TauCeti.euclideanLeechLattice :=
  ckmr_leech_unique_densest_lattice.isDensestLattice

/-- Every discrete full-rank lattice $L \le \mathbb{R}^{24}$ has canonical packing density at most
$\pi^{12} / 12!$. -/
@[megatheorem_corollary]
theorem canonicalPackingDensity_le_leech
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin 24))) [DiscreteTopology L] [IsZLattice ℝ L] :
    canonicalPackingDensity L ≤ Real.pi ^ 12 / (Nat.factorial 12 : ℝ) := by
  have h := (ckmr_leech_unique_densest_lattice L).1
  rwa [TauCeti.canonicalPackingDensity_euclideanLeechLattice] at h

/-- Every $24$-dimensional lattice sphere packing $(r, L)$ has packing density at most
$\pi^{12} / 12!$. -/
@[megatheorem_corollary]
theorem packingDensity_le_leech {r : ℝ}
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin 24))} [DiscreteTopology L] [IsZLattice ℝ L]
    (hP : IsSpherePacking r (L : Set (EuclideanSpace ℝ (Fin 24)))) :
    packingDensity r L ≤ Real.pi ^ 12 / (Nat.factorial 12 : ℝ) :=
  (packingDensity_le_canonicalPackingDensity (Nat.succ_pos 23) hP).trans
    (canonicalPackingDensity_le_leech L)

/-- A discrete full-rank lattice $L \le \mathbb{R}^{24}$ achieves canonical packing density
$\pi^{12} / 12!$ if and only if $L$ is similar to `TauCeti.euclideanLeechLattice`. -/
@[megatheorem_corollary]
theorem canonicalPackingDensity_eq_leech_iff
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin 24))) [DiscreteTopology L] [IsZLattice ℝ L] :
    canonicalPackingDensity L = Real.pi ^ 12 / (Nat.factorial 12 : ℝ) ↔
      AreSimilar L TauCeti.euclideanLeechLattice := by
  have h := (ckmr_leech_unique_densest_lattice L).2
  rwa [TauCeti.canonicalPackingDensity_euclideanLeechLattice] at h

/-- A discrete full-rank lattice $L \le \mathbb{R}^{24}$ is a densest lattice in $\mathbb{R}^{24}$
if and only if $L$ is similar to `TauCeti.euclideanLeechLattice`. -/
@[megatheorem_corollary]
theorem isDensestLattice_twentyFour_iff_areSimilar_leech
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin 24))) [DiscreteTopology L] [IsZLattice ℝ L] :
    IsDensestLattice L ↔ AreSimilar L TauCeti.euclideanLeechLattice :=
  ckmr_leech_unique_densest_lattice.isDensestLattice_iff_areSimilar L

/-- **Hermite's constant in dimension $24$ ($\gamma_{24} = 4$)**: every discrete full-rank lattice
$L \le \mathbb{R}^{24}$ of covolume $1$ has minimal nonzero norm at most $2$. -/
@[megatheorem_corollary]
theorem minNorm_le_two_of_covolume_eq_one
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin 24))} [DiscreteTopology L] [IsZLattice ℝ L]
    (hcov : covolume L = 1) :
    minNorm L ≤ 2 := by
  have hle := canonicalPackingDensity_le_leech L
  rw [canonicalPackingDensity_eq_mul_volume_unitBall (Nat.succ_pos 23) L, hcov, div_one,
    TauCeti.volume_real_unitBall_twentyFour] at hle
  have hball_pos : 0 < Real.pi ^ 12 / (Nat.factorial 12 : ℝ) :=
    div_pos (pow_pos Real.pi_pos 12) (Nat.cast_pos.mpr (Nat.factorial_pos 12))
  have hpow : (minNorm L / 2) ^ 24 ≤ 1 ^ 24 := by
    rw [one_pow]
    exact le_of_mul_le_mul_right (by rwa [one_mul]) hball_pos
  have hhalf : minNorm L / 2 ≤ 1 :=
    (pow_le_pow_iff_left₀ (div_nonneg (minNorm_nonneg L) zero_le_two) zero_le_one
      (Nat.succ_ne_zero 23)).mp hpow
  linarith

/-- **Isometric uniqueness of the Leech lattice at covolume $1$**: a discrete full-rank lattice
$L \le \mathbb{R}^{24}$ of covolume $1$ satisfies `minNorm L = 2` if and only if $L$ is the image
of `TauCeti.euclideanLeechLattice` under a linear isometric equivalence of $\mathbb{R}^{24}$. -/
@[megatheorem_corollary]
theorem minNorm_eq_two_iff_image_linearIsometryEquiv_leech
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin 24))} [DiscreteTopology L] [IsZLattice ℝ L]
    (hcov : covolume L = 1) :
    minNorm L = 2 ↔
      ∃ U : EuclideanSpace ℝ (Fin 24) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 24),
        (L : Set (EuclideanSpace ℝ (Fin 24))) =
          U '' (TauCeti.euclideanLeechLattice : Set (EuclideanSpace ℝ (Fin 24))) := by
  have := nontrivial_twentyFour
  constructor
  · intro hmin
    have hdens : canonicalPackingDensity L = Real.pi ^ 12 / (Nat.factorial 12 : ℝ) := by
      rw [canonicalPackingDensity_eq_mul_volume_unitBall (Nat.succ_pos 23) L, hmin,
        div_self two_ne_zero, one_pow, one_mul, hcov, div_one,
        TauCeti.volume_real_unitBall_twentyFour]
    obtain ⟨c, hc, U, hL⟩ := (canonicalPackingDensity_eq_leech_iff L).mp hdens
    have hc_pow : c ^ 24 = 1 := by
      have hcov_eq := covolume_eq_pow_mul_of_similarity hc hL
      rw [hcov, finrank_euclideanSpace_fin,
        TauCeti.covolume_euclideanLeechLattice, mul_one] at hcov_eq
      exact hcov_eq.symm
    have hc1 : c = 1 := (pow_eq_one_iff_of_nonneg hc.le (Nat.succ_ne_zero 23)).mp hc_pow
    rw [hc1, one_smul] at hL
    exact ⟨U, hL⟩
  · rintro ⟨U, hL⟩
    have hsim : (L : Set (EuclideanSpace ℝ (Fin 24))) =
        (1 : ℝ) • (U '' (TauCeti.euclideanLeechLattice : Set (EuclideanSpace ℝ (Fin 24)))) := by
      rw [one_smul, hL]
    rw [minNorm_eq_mul_of_similarity one_pos hsim, TauCeti.minNorm_euclideanLeechLattice, one_mul]

/-- Every unimodular $\mathbb{Z}$-lattice $L \le \mathbb{R}^{24}$ has minimal nonzero norm at most
$2$. -/
@[megatheorem_corollary]
theorem IsUnimodular.minNorm_le_two
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin 24))} (hL : IsUnimodular L) :
    minNorm L ≤ 2 := by
  have : DiscreteTopology L := hL.isIntegral.discreteTopology
  have : IsZLattice ℝ L := ⟨hL.span_eq_top⟩
  exact minNorm_le_two_of_covolume_eq_one hL.covolume_eq_one

/-! ### $24$-Dimensional Suboptimality and Non-Similarity Witnesses (under standard Lean axioms) -/

/-- Under standard Lean axioms, the standard $24$-dimensional integer lattice
$\mathbb{Z}^{24} \le \mathbb{R}^{24}$ has canonical packing density $2^{-24} \pi^{12} / 12!$. -/
theorem canonicalPackingDensity_span_basisFun_twentyFour :
    canonicalPackingDensity
        (Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin 24) ℝ))) =
      (1 / 2 : ℝ) ^ 24 * (Real.pi ^ 12 / (Nat.factorial 12 : ℝ)) := by
  rw [canonicalPackingDensity_span_basisFun (Nat.succ_pos 23),
    TauCeti.volume_real_unitBall_twentyFour]

/-- Under standard Lean axioms (without invoking `ckmr_leech_unique_densest_lattice`), the standard
integer lattice $\mathbb{Z}^{24} \le \mathbb{R}^{24}$ has strictly smaller canonical packing
density than `TauCeti.euclideanLeechLattice` by a factor of $2^{24}$. -/
theorem canonicalPackingDensity_span_basisFun_twentyFour_lt_leech :
    canonicalPackingDensity
        (Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin 24) ℝ))) <
      canonicalPackingDensity TauCeti.euclideanLeechLattice := by
  rw [canonicalPackingDensity_span_basisFun_twentyFour,
    TauCeti.canonicalPackingDensity_euclideanLeechLattice]
  have hpos : 0 < Real.pi ^ 12 / (Nat.factorial 12 : ℝ) :=
    div_pos (pow_pos Real.pi_pos 12) (Nat.cast_pos.mpr (Nat.factorial_pos 12))
  exact (mul_lt_iff_lt_one_left hpos).mpr (by norm_num)

/-- Under standard Lean axioms (without invoking `ckmr_leech_unique_densest_lattice`),
$\mathbb{Z}^{24}$ is not a densest lattice in $\mathbb{R}^{24}$. -/
theorem not_isDensestLattice_span_basisFun_twentyFour :
    ¬ IsDensestLattice
      (Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin 24) ℝ))) := by
  intro h
  exact canonicalPackingDensity_span_basisFun_twentyFour_lt_leech.not_ge
    (h TauCeti.euclideanLeechLattice)

/-- Under standard Lean axioms (without invoking `ckmr_leech_unique_densest_lattice`), the
unimodular lattices $\mathbb{Z}^{24}$ and `TauCeti.euclideanLeechLattice` in $\mathbb{R}^{24}$ are
not similar. -/
theorem not_areSimilar_span_basisFun_twentyFour_leech :
    ¬ AreSimilar
      (Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin 24) ℝ)))
      TauCeti.euclideanLeechLattice := by
  let b := EuclideanSpace.basisFun (Fin 24) ℝ
  let L : Submodule ℤ (EuclideanSpace ℝ (Fin 24)) := Submodule.span ℤ (Set.range b)
  have hUni := isUnimodular_span_orthonormalBasis b
  have : DiscreteTopology L := hUni.isIntegral.discreteTopology
  have : IsZLattice ℝ L := ⟨hUni.span_eq_top⟩
  intro hsim
  exact canonicalPackingDensity_span_basisFun_twentyFour_lt_leech.ne
    (hsim.canonicalPackingDensity_eq (Nat.succ_pos 23))

/-- Under standard Lean axioms, the dilated integer lattice $3\mathbb{Z}^{24} \le \mathbb{R}^{24}$
has minimal nonzero norm $3$. -/
theorem minNorm_three_smul_span_basisFun_twentyFour :
    minNorm ((3 : ℝ) • Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin 24) ℝ))) = 3 := by
  have := nontrivial_twentyFour
  let b := EuclideanSpace.basisFun (Fin 24) ℝ
  let Z24 : Submodule ℤ (EuclideanSpace ℝ (Fin 24)) := Submodule.span ℤ (Set.range b)
  let L : Submodule ℤ (EuclideanSpace ℝ (Fin 24)) := (3 : ℝ) • Z24
  have hUni := isUnimodular_span_orthonormalBasis b
  have : DiscreteTopology Z24 := hUni.isIntegral.discreteTopology
  have : IsZLattice ℝ Z24 := ⟨hUni.span_eq_top⟩
  have hSim : AreSimilar L Z24 := AreSimilar.of_smul (by norm_num : (0 : ℝ) < 3) Z24
  have : DiscreteTopology L := hSim.discreteTopology
  have : IsZLattice ℝ L := hSim.isZLattice
  let U : EuclideanSpace ℝ (Fin 24) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 24) :=
    LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 24))
  have hset : (L : Set (EuclideanSpace ℝ (Fin 24))) =
      (3 : ℝ) • (U '' (Z24 : Set (EuclideanSpace ℝ (Fin 24)))) := by
    simp [L, U, Submodule.coe_pointwise_smul]
  change minNorm L = 3
  rw [minNorm_eq_mul_of_similarity (by norm_num : (0 : ℝ) < 3) hset,
    minNorm_span_orthonormalBasis b, mul_one]

/-- Hypothesis-sharpness witness (under standard Lean axioms) for
`ZLattice.minNorm_le_two_of_covolume_eq_one`: omitting the unit-covolume hypothesis
`covolume L = 1` admits a discrete full-rank $\mathbb{Z}$-lattice in `EuclideanSpace ℝ (Fin 24)`
($3\mathbb{Z}^{24}$, of covolume $3^{24}$) with `minNorm L = 3` and `¬ minNorm L ≤ 2`. -/
theorem exists_isZLattice_twentyFour_not_minNorm_le_two :
    ∃ (L : Submodule ℤ (EuclideanSpace ℝ (Fin 24))) (_ : DiscreteTopology L)
      (_ : IsZLattice ℝ L), minNorm L = 3 ∧ ¬ minNorm L ≤ 2 := by
  let b := EuclideanSpace.basisFun (Fin 24) ℝ
  let Z24 : Submodule ℤ (EuclideanSpace ℝ (Fin 24)) := Submodule.span ℤ (Set.range b)
  let L : Submodule ℤ (EuclideanSpace ℝ (Fin 24)) := (3 : ℝ) • Z24
  have hUni := isUnimodular_span_orthonormalBasis b
  have : DiscreteTopology Z24 := hUni.isIntegral.discreteTopology
  have : IsZLattice ℝ Z24 := ⟨hUni.span_eq_top⟩
  have hSim : AreSimilar L Z24 := AreSimilar.of_smul (by norm_num : (0 : ℝ) < 3) Z24
  have hDisc : DiscreteTopology L := hSim.discreteTopology
  have hLat : IsZLattice ℝ L := hSim.isZLattice
  exact ⟨L, hDisc, hLat, minNorm_three_smul_span_basisFun_twentyFour, by
    change ¬ minNorm ((3 : ℝ) • Z24) ≤ 2
    rw [minNorm_three_smul_span_basisFun_twentyFour]; norm_num⟩

end ZLattice
