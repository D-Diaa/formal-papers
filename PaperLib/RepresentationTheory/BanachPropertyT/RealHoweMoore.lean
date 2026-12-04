module

public import PaperLib.RepresentationTheory.BanachPropertyT.SLRealRigidity

import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Normed.Module.Annihilator
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Matrix.SpecialLinearGroup
import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# Metric Mautner and Reflexive Howe--Moore Properties for `SL(n, ℝ)` (`2 ≤ n`)

This module proves unconditional metric Mautner and reflexive Howe--Moore rigidity for real special
linear groups `Matrix.SpecialLinearGroup (Fin n) ℝ` (`2 ≤ n`) under standard Lean axioms, using
Cartan / SVD
decomposition, `SL_2(ℝ)` metric Mautner, root propagation, and Haar-averaged `SO(n)` smoothing.

## Main declarations

- `BanachPropertyT.hasMetricMautnerProperty_slReal`
- `BanachPropertyT.hasReflexiveHoweMooreProperty_slReal`
- `BanachPropertyT.hasMetricMautner_and_reflexiveHoweMoore_sl2Real`
- `BanachPropertyT.not_hasMetricMautnerProperty_int_prod`
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal Matrix MatrixGroups

namespace BanachPropertyT

universe u

section HoweMooreAndMautner

private lemma continuous_transvection_sl_hm {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    Continuous (Matrix.SpecialLinearGroup.transvection hij :
      ℝ → Matrix.SpecialLinearGroup (Fin n) ℝ) := by
  refine continuous_induced_rng.mpr (continuous_pi_iff.mpr fun a ↦ continuous_pi_iff.mpr fun b ↦ ?_)
  change Continuous fun c : ℝ ↦ ((1 : Matrix (Fin n) (Fin n) ℝ) + Matrix.single i j c) a b
  by_cases hab : a = i ∧ b = j
  · rw [hab.1, hab.2]; simp only [Matrix.add_apply, Matrix.single_apply_same]; fun_prop
  · have hzero : (fun c : ℝ ↦ ((1 : Matrix (Fin n) (Fin n) ℝ) + Matrix.single i j c) a b) =
        fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ) a b := funext fun c ↦ by
      simp only [Matrix.add_apply, Matrix.single_apply]
      split_ifs with h
      · exact False.elim (hab ⟨h.1.symm, h.2.symm⟩)
      · exact add_zero _
    rw [hzero]; exact continuous_const

private lemma abs_entry_le_one_of_orth {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : Uᵀ * U = 1) (i j : Fin n) : |U i j| ≤ 1 := by
  have hcol : ∑ k : Fin n, U k j ^ 2 = 1 := by
    have h := congrFun (congrFun hU j) j
    simpa [Matrix.mul_apply, sq] using h
  have hsq : U i j ^ 2 ≤ 1 := hcol ▸
    Finset.single_le_sum (fun k _ ↦ sq_nonneg (U k j)) (Finset.mem_univ i)
  nlinarith [sq_abs (U i j), abs_nonneg (U i j)]

private lemma isCompact_slReal_entry_le {n : ℕ} (R : ℝ) :
    IsCompact {g : Matrix.SpecialLinearGroup (Fin n) ℝ | ∀ i j : Fin n, |g.1 i j| ≤ R} := by
  let B : Set (Matrix (Fin n) (Fin n) ℝ) :=
    Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Metric.closedBall (0 : ℝ) R
  have hB : IsCompact B :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 R
  let S : Set (Matrix.SpecialLinearGroup (Fin n) ℝ) := Subtype.val ⁻¹' B
  have hS_closed : IsClosed S :=
    hB.isClosed.preimage Matrix.SpecialLinearGroup.isClosedEmbedding_val.continuous
  have hS_comp : IsCompact S :=
    (Matrix.SpecialLinearGroup.isClosedEmbedding_val.isInducing.isCompact_iff).mpr
      (hB.of_isClosed_subset
        (Matrix.SpecialLinearGroup.isClosedEmbedding_val.isClosedMap _ hS_closed)
        (Set.image_preimage_subset _ _))
  have hS_eq : {g : Matrix.SpecialLinearGroup (Fin n) ℝ | ∀ i j : Fin n, |g.1 i j| ≤ R} = S := by
    ext g
    constructor
    · intro hg i _ j _
      change dist (g.1 i j) 0 ≤ R
      simpa [dist_zero_right] using hg i j
    · intro hg i j
      have hij := hg i (Set.mem_univ i) j (Set.mem_univ j)
      change dist (g.1 i j) 0 ≤ R at hij
      simpa [dist_zero_right] using hij
  exact hS_eq ▸ hS_comp

private lemma exists_cartan_svd_unbounded_seq {n : ℕ} (hn : 2 ≤ n)
    (gSeq : ℕ → Matrix.SpecialLinearGroup (Fin n) ℝ)
    (hg_unbdd : ∀ m : ℕ, ∃ i j : Fin n, (m : ℝ) + 1 < |(gSeq m).1 i j|) :
    ∃ (φ : ℕ → ℕ) (k₀ l₀ : Matrix.SpecialLinearGroup (Fin n) ℝ)
      (k a l : ℕ → Matrix.SpecialLinearGroup (Fin n) ℝ) (lam : ℕ → Fin n → ℝ),
      StrictMono φ ∧ (∀ m, gSeq (φ m) = k m * a m * l m) ∧
      (∀ m, (k m).1ᵀ * (k m).1 = 1) ∧ (∀ m, (l m).1ᵀ * (l m).1 = 1) ∧
      (∀ m i, 0 < lam m i) ∧ (∀ m, Antitone (lam m)) ∧
      (∀ m, (a m).1 = Matrix.diagonal (lam m)) ∧
      Tendsto k atTop (𝓝 k₀) ∧ Tendsto l atTop (𝓝 l₀) ∧
      Tendsto (fun m ↦ (lam m ⟨0, by omega⟩)⁻¹ * lam m ⟨n - 1, by omega⟩) atTop (𝓝 0) := by
  have : NeZero n := ⟨by omega⟩
  choose k_raw a_raw l_raw lam_raw hk_orth hl_orth hpos hanti hprod ha_diag hg_eq using
    fun m ↦ exists_cartan_svd_slReal (gSeq m)
  let SO : Set (Matrix.SpecialLinearGroup (Fin n) ℝ) := {k | k.1ᵀ * k.1 = 1}
  have hSO_seq : IsSeqCompact (SO ×ˢ SO) :=
    ((isCompact_specialOrthogonal_slReal n).prod
      (isCompact_specialOrthogonal_slReal n)).isSeqCompact
  obtain ⟨⟨k₀, l₀⟩, _, φ, hφ_mono, hφ_lim⟩ :=
    hSO_seq (x := fun m ↦ (k_raw m, l_raw m)) (fun m ↦ ⟨hk_orth m, hl_orth m⟩)
  refine ⟨φ, k₀, l₀, k_raw ∘ φ, a_raw ∘ φ, l_raw ∘ φ, lam_raw ∘ φ, hφ_mono,
    fun m ↦ hg_eq (φ m), fun m ↦ hk_orth (φ m), fun m ↦ hl_orth (φ m),
    fun m i ↦ hpos (φ m) i, fun m ↦ hanti (φ m), fun m ↦ ha_diag (φ m),
    (continuous_fst.tendsto _).comp hφ_lim, (continuous_snd.tendsto _).comp hφ_lim, ?_⟩
  let z₀ : Fin n := ⟨0, by omega⟩
  let last : Fin n := ⟨n - 1, by omega⟩
  have hlam_entry : ∀ m : ℕ, ((φ m : ℝ) + 1) / n < lam_raw (φ m) z₀ := by
    intro m
    obtain ⟨i, j, hij⟩ := hg_unbdd (φ m)
    have hmul_eq : (gSeq (φ m)).1 i j =
        ∑ p : Fin n, (k_raw (φ m)).1 i p * lam_raw (φ m) p * (l_raw (φ m)).1 p j := by
      rw [hg_eq (φ m), Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
        ha_diag (φ m)]
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
    have hle : |(gSeq (φ m)).1 i j| ≤ (n : ℝ) * lam_raw (φ m) z₀ := by
      rw [hmul_eq]
      calc |∑ p : Fin n, (k_raw (φ m)).1 i p * lam_raw (φ m) p * (l_raw (φ m)).1 p j|
          ≤ ∑ p : Fin n, |(k_raw (φ m)).1 i p * lam_raw (φ m) p * (l_raw (φ m)).1 p j| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p : Fin n, lam_raw (φ m) z₀ := by
            refine Finset.sum_le_sum fun p _ ↦ ?_
            rw [abs_mul, abs_mul, abs_of_pos (hpos (φ m) p)]
            calc |(k_raw (φ m)).1 i p| * lam_raw (φ m) p * |(l_raw (φ m)).1 p j|
                ≤ 1 * lam_raw (φ m) z₀ * 1 := mul_le_mul
                  (mul_le_mul (abs_entry_le_one_of_orth (hk_orth (φ m)) i p)
                    (hanti (φ m) (show z₀ ≤ p from Nat.zero_le p.val))
                    (hpos (φ m) p).le zero_le_one)
                  (abs_entry_le_one_of_orth (hl_orth (φ m)) p j) (abs_nonneg _)
                  (mul_nonneg zero_le_one (hpos (φ m) z₀).le)
              _ = lam_raw (φ m) z₀ := by ring
        _ = (n : ℝ) * lam_raw (φ m) z₀ := by simp
    have hn_pos : (0 : ℝ) < n := by positivity
    rw [div_lt_iff₀ hn_pos]; linarith [mul_comm (n : ℝ) (lam_raw (φ m) z₀)]
  have hlam_last : ∀ m : ℕ, lam_raw (φ m) last ≤ 1 := by
    intro m; by_contra! hgt
    have hpow : 1 < lam_raw (φ m) last ^ n := one_lt_pow₀ hgt (by omega)
    have hle_prod : lam_raw (φ m) last ^ n ≤ ∏ i : Fin n, lam_raw (φ m) i := by
      rw [show lam_raw (φ m) last ^ n = ∏ _i : Fin n, lam_raw (φ m) last by simp]
      refine Finset.induction_on (Finset.univ : Finset (Fin n)) (by simp) fun a s has ih ↦ ?_
      rw [Finset.prod_insert has, Finset.prod_insert has]
      exact mul_le_mul (hanti (φ m) (by change a.val ≤ n - 1; omega)) ih
        (Finset.prod_nonneg fun _ _ ↦ (hpos (φ m) last).le) (hpos (φ m) a).le
    linarith [hprod (φ m)]
  have hbound : ∀ m : ℕ, 0 ≤ (lam_raw (φ m) z₀)⁻¹ * lam_raw (φ m) last ∧
      (lam_raw (φ m) z₀)⁻¹ * lam_raw (φ m) last ≤ (n : ℝ) / ((m : ℝ) + 1) := fun m ↦ by
    have h0_pos := hpos (φ m) z₀
    have hl_pos := hpos (φ m) last
    refine ⟨by positivity, ?_⟩
    have hm_le : (m : ℝ) + 1 ≤ (φ m : ℝ) + 1 := by
      exact_mod_cast Nat.add_le_add_right (hφ_mono.id_le m) 1
    have h0_gt : ((m : ℝ) + 1) / n < lam_raw (φ m) z₀ :=
      lt_of_le_of_lt (div_le_div_of_nonneg_right hm_le (by positivity)) (hlam_entry m)
    calc (lam_raw (φ m) z₀)⁻¹ * lam_raw (φ m) last
        ≤ (lam_raw (φ m) z₀)⁻¹ * 1 := mul_le_mul_of_nonneg_left (hlam_last m) (by positivity)
      _ = (lam_raw (φ m) z₀)⁻¹ := mul_one _
      _ ≤ (((m : ℝ) + 1) / n)⁻¹ := inv_anti₀ (by positivity) h0_gt.le
      _ = (n : ℝ) / ((m : ℝ) + 1) := by rw [inv_div]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun m ↦ (hbound m).1) (fun m ↦ (hbound m).2)
  have ht : Tendsto (fun m : ℕ ↦ (n : ℝ) * (1 / ((m : ℝ) + 1))) atTop (𝓝 ((n : ℝ) * 0)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (n : ℝ)
  rw [mul_zero] at ht
  exact ht.congr fun m ↦ by ring

private lemma diag_conj_transvection_sl {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    {lam : Fin n → ℝ} (hpos : ∀ r, 0 < lam r) (a : Matrix.SpecialLinearGroup (Fin n) ℝ)
    (ha : a.1 = Matrix.diagonal lam) (t : ℝ) :
    a⁻¹ * Matrix.SpecialLinearGroup.transvection hij t * a =
      Matrix.SpecialLinearGroup.transvection hij ((lam i)⁻¹ * lam j * t) := by
  have hdet : (Matrix.diagonal (fun r ↦ (lam r)⁻¹)).det = 1 := by
    have ha_det : ∏ r : Fin n, lam r = 1 := by simpa [ha, Matrix.det_diagonal] using a.2
    rw [Matrix.det_diagonal, Finset.prod_inv_distrib, ha_det, inv_one]
  have h1 : Matrix.diagonal (fun r ↦ (lam r)⁻¹) * Matrix.diagonal lam = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext p q; rw [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with hpq
    · subst hpq; exact inv_mul_cancel₀ (hpos p).ne'
    · rfl
  let aInv : Matrix.SpecialLinearGroup (Fin n) ℝ := ⟨Matrix.diagonal (fun r ↦ (lam r)⁻¹), hdet⟩
  have ha_inv_eq : aInv * a = 1 := by
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_mul, ha, Matrix.SpecialLinearGroup.coe_one]
    exact h1
  have ha_inv_sl : a⁻¹ = aInv := inv_eq_of_mul_eq_one_left ha_inv_eq
  have ha_inv : a⁻¹.1 = Matrix.diagonal (fun r ↦ (lam r)⁻¹) :=
    congrArg (fun x : Matrix.SpecialLinearGroup (Fin n) ℝ ↦ x.1) ha_inv_sl
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.transvection_coe,
    ha_inv, ha, Matrix.add_mul, Matrix.mul_add, Matrix.mul_one]
  have h2 : Matrix.diagonal (fun r ↦ (lam r)⁻¹) * Matrix.single i j t * Matrix.diagonal lam =
      Matrix.single i j ((lam i)⁻¹ * lam j * t) := by
    ext p q; simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.single_apply]
    by_cases hp : i = p <;> by_cases hq : j = q
    · subst hp hq; simp; ring
    · simp [hp, hq]
    · simp [hp, hq]
    · simp [hp, hq]
  rw [h1, h2]

private lemma tendsto_conj_transvection_one {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    {a l : ℕ → Matrix.SpecialLinearGroup (Fin n) ℝ} {lam : ℕ → Fin n → ℝ}
    {l₀ : Matrix.SpecialLinearGroup (Fin n) ℝ} (hpos : ∀ m r, 0 < lam m r)
    (ha_diag : ∀ m, (a m).1 = Matrix.diagonal (lam m))
    (hl_tend : Tendsto l atTop (𝓝 l₀))
    (hlam_tend : Tendsto (fun m ↦ (lam m i)⁻¹ * lam m j) atTop (𝓝 0)) (t : ℝ) :
    Tendsto (fun m ↦ (l m)⁻¹ * ((a m)⁻¹ * Matrix.SpecialLinearGroup.transvection hij t * a m) *
      l m) atTop (𝓝 1) := by
  have hu_conj : Tendsto (fun m ↦ (a m)⁻¹ * Matrix.SpecialLinearGroup.transvection hij t * a m)
      atTop (𝓝 1) := by
    simp_rw [fun m ↦ diag_conj_transvection_sl hij (hpos m) (a m) (ha_diag m) t]
    have h0 : Matrix.SpecialLinearGroup.transvection hij (0 : ℝ) = 1 :=
      Subtype.ext (by simp)
    exact h0 ▸ (continuous_transvection_sl_hm hij).tendsto 0 |>.comp
      (by simpa [zero_mul] using hlam_tend.mul_const t)
  simpa only [mul_one, inv_mul_cancel] using (hl_tend.inv.mul hu_conj).mul hl_tend

/-- **Metric Mautner property for `SL(n, ℝ)` (`2 ≤ n`)**. -/
theorem hasMetricMautnerProperty_slReal {n : ℕ} (hn : 2 ≤ n) :
    HasMetricMautnerProperty.{u} (Matrix.SpecialLinearGroup (Fin n) ℝ) := by
  have : NeZero n := ⟨by omega⟩
  rw [hasMetricMautnerProperty_iff]
  intro X _ ρ hρ ⟨x₀, hnc⟩
  let S : Set (Matrix.SpecialLinearGroup (Fin n) ℝ) := {g | ρ g x₀ = x₀}
  have hS_closed : IsClosed S := isClosed_eq (hρ x₀) continuous_const
  have hg_unbdd : ∀ m : ℕ, ∃ g ∈ S, ∃ i j : Fin n, (m : ℝ) + 1 < |g.1 i j| := fun m ↦ by
    by_contra! hle
    exact hnc ((isCompact_slReal_entry_le ((m : ℝ) + 1)).of_isClosed_subset hS_closed
      (fun g hg i j ↦ hle g hg i j))
  choose gSeq hgS hg_unbdd using hg_unbdd
  obtain ⟨φ, k₀, l₀, k, a, l, lam, -, hg_eq, _, _, hpos, _, ha_diag, hk_tend, hl_tend,
    hlam_tend⟩ := exists_cartan_svd_unbounded_seq hn gSeq hg_unbdd
  let last : Fin n := ⟨n - 1, by omega⟩
  have h0last : (0 : Fin n) ≠ last := Fin.ne_of_lt (by change 0 < n - 1; omega)
  let w : X := ρ k₀⁻¹ x₀
  refine ⟨w, slReal_fix_of_transvection_fixed hn ρ hρ h0last fun t ↦ ?_⟩
  let u := Matrix.SpecialLinearGroup.transvection h0last t
  let y : ℕ → X := fun m ↦ ρ (a m * l m) x₀
  have hy_eq : ∀ m, y m = ρ (k m)⁻¹ x₀ := fun m ↦ by
    have hact : ρ (k m) (y m) = x₀ := by
      change (ρ (k m) * ρ (a m * l m)) x₀ = x₀
      rw [← map_mul, ← mul_assoc, ← hg_eq m]; exact hgS (φ m)
    rw [← hact, ← Function.comp_apply (f := ρ (k m)⁻¹) (g := ρ (k m)),
      ← IsometryEquiv.coe_mul, ← map_mul, inv_mul_cancel, map_one]; rfl
  have hy_tend : Tendsto y atTop (𝓝 w) := by
    rw [show y = fun m ↦ ρ (k m)⁻¹ x₀ from funext hy_eq]
    exact (hρ x₀).continuousAt.tendsto.comp hk_tend.inv
  let z : ℕ → Matrix.SpecialLinearGroup (Fin n) ℝ := fun m ↦ (l m)⁻¹ * ((a m)⁻¹ * u * a m) * l m
  have hz_tend : Tendsto z atTop (𝓝 1) :=
    tendsto_conj_transvection_one h0last hpos ha_diag hl_tend hlam_tend t
  have hstep_tend : Tendsto (fun m ↦ dist (ρ u (y m)) (y m)) atTop (𝓝 0) := by
    have hdist_eq : ∀ m, dist (ρ u (y m)) (y m) = dist (ρ (z m) x₀) x₀ := fun m ↦ by
      have huz : u * (a m * l m) = (a m * l m) * z m := by dsimp [z]; group
      have hact : ρ u (y m) = ρ (a m * l m) (ρ (z m) x₀) := by
        change (ρ u * ρ (a m * l m)) x₀ = (ρ (a m * l m) * ρ (z m)) x₀
        rw [← map_mul, ← map_mul, huz]
      rw [hact]; exact (ρ (a m * l m)).dist_eq _ _
    simp_rw [hdist_eq]
    have h0 : dist (ρ (1 : Matrix.SpecialLinearGroup (Fin n) ℝ) x₀) x₀ = 0 := by simp
    exact h0 ▸ (((hρ x₀).tendsto 1).comp hz_tend).dist tendsto_const_nhds
  have hdist_w : Tendsto (fun m ↦ dist (ρ u w) (ρ u (y m))) atTop (𝓝 0) := by
    simp_rw [(ρ u).dist_eq w _]
    have ht : Tendsto (fun m ↦ dist w (y m)) atTop (𝓝 (dist w w)) :=
      (tendsto_const_nhds (x := w)).dist hy_tend
    simpa only [dist_self] using ht
  have hle_tend : Tendsto (fun m ↦ dist (ρ u w) (ρ u (y m)) + dist (ρ u (y m)) (y m) +
      dist (y m) w) atTop (𝓝 0) := by
    have ht_w : Tendsto (fun m ↦ dist (y m) w) atTop (𝓝 (dist w w)) :=
      hy_tend.dist (tendsto_const_nhds (x := w))
    rw [dist_self] at ht_w
    simpa only [add_zero] using (hdist_w.add hstep_tend).add ht_w
  refine dist_eq_zero.mp (le_antisymm (ge_of_tendsto hle_tend (Eventually.of_forall fun m ↦
    (dist_triangle _ _ _).trans (add_le_add (dist_triangle _ _ _) le_rfl))) dist_nonneg)

private lemma continuous_dualLinearIsometryRep_specialUnitary {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    (π : Matrix.SpecialLinearGroup (Fin n) ℝ →* (E ≃ₗᵢ[ℝ] E))
    (hπ : IsStronglyContinuous π) (ψ : StrongDual ℝ E) :
    Continuous fun k : Matrix.specialUnitaryGroup (Fin n) ℝ ↦
      NormedSpace.dualLinearIsometryRep π
        (⟨k.1, (Matrix.mem_specialUnitaryGroup_iff.mp k.2).2⟩ :
          Matrix.SpecialLinearGroup (Fin n) ℝ)⁻¹ ψ := by
  let K := Matrix.specialUnitaryGroup (Fin n) ℝ
  let ιK : K →* Matrix.SpecialLinearGroup (Fin n) ℝ :=
    { toFun := fun k ↦ ⟨k.1, (Matrix.mem_specialUnitaryGroup_iff.mp k.2).2⟩
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  let πK : K →* (E ≃ₗᵢ[ℝ] E) := π.comp ιK
  have hπK : IsStronglyContinuous πK :=
    hπ.comp_continuousMonoidHom ιK (continuous_subtype_val.subtype_mk _)
  suffices h : Continuous fun k : K ↦ NormedSpace.dualLinearIsometryRep πK k⁻¹ ψ by
    refine h.congr fun k ↦ ?_
    change ((NormedSpace.dualLinearIsometryRep πK) k⁻¹) ψ =
      ((NormedSpace.dualLinearIsometryRep π) (ιK k)⁻¹) ψ
    ext y
    rw [NormedSpace.dualLinearIsometryRep_apply, NormedSpace.dualLinearIsometryRep_apply,
      inv_inv]
    change ψ ((π (ιK k)) y) = ψ ((π ((ιK k)⁻¹)⁻¹) y)
    rw [inv_inv]
  let S : Submodule ℝ (StrongDual ℝ E) :=
    { carrier := {φ | Continuous fun k : K ↦ NormedSpace.dualLinearIsometryRep πK k⁻¹ φ}
      add_mem' := fun {φ₁ φ₂} h₁ h₂ ↦ by
        change Continuous fun k : K ↦ NormedSpace.dualLinearIsometryRep πK k⁻¹ (φ₁ + φ₂)
        simp_rw [map_add]; exact h₁.add h₂
      zero_mem' := by
        change Continuous fun k : K ↦ NormedSpace.dualLinearIsometryRep πK k⁻¹ 0
        simp_rw [map_zero]; exact continuous_const
      smul_mem' := fun c {φ} hφ ↦ by
        change Continuous fun k : K ↦ NormedSpace.dualLinearIsometryRep πK k⁻¹ (c • φ)
        simp_rw [map_smul]; exact Continuous.const_smul hφ c }
  have hS_closed : IsClosed (S : Set (StrongDual ℝ E)) := by
    rw [← isSeqClosed_iff_isClosed]; intro u φ hu hlim
    change Continuous fun k : K ↦ NormedSpace.dualLinearIsometryRep πK k⁻¹ φ
    rw [continuous_iff_continuousAt]; intro k₀
    rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (ε / 3) (by positivity)
    filter_upwards [(Metric.tendsto_nhds.mp (hu N).continuousAt.tendsto) (ε / 3) (by positivity)]
      with k hk
    have h1 : dist (NormedSpace.dualLinearIsometryRep πK k⁻¹ φ)
        (NormedSpace.dualLinearIsometryRep πK k⁻¹ (u N)) < ε / 3 := by
      rw [dist_eq_norm, ← map_sub, (NormedSpace.dualLinearIsometryRep πK k⁻¹).norm_map,
        ← dist_eq_norm, dist_comm]
      exact hN N le_rfl
    have h3 : dist (NormedSpace.dualLinearIsometryRep πK k₀⁻¹ (u N))
        (NormedSpace.dualLinearIsometryRep πK k₀⁻¹ φ) < ε / 3 := by
      rw [dist_eq_norm, ← map_sub, (NormedSpace.dualLinearIsometryRep πK k₀⁻¹).norm_map,
        ← dist_eq_norm]
      exact hN N le_rfl
    linarith [dist_triangle4 (NormedSpace.dualLinearIsometryRep πK k⁻¹ φ)
      (NormedSpace.dualLinearIsometryRep πK k⁻¹ (u N))
      (NormedSpace.dualLinearIsometryRep πK k₀⁻¹ (u N))
      (NormedSpace.dualLinearIsometryRep πK k₀⁻¹ φ), hk]
  have hS_top : S = ⊤ := by
    rw [eq_top_iff]; intro φ _
    change φ ∈ (S : Set (StrongDual ℝ E))
    rw [← hS_closed.closure_eq]
    change φ ∈ S.topologicalClosure
    rw [Submodule.mem_topologicalClosure_iff_forall_dual_eq_zero]
    intro Φ hΦ
    obtain ⟨x, hx⟩ := hE Φ
    rw [← hx]
    by_contra hx0
    have hx_ne : x ≠ 0 := fun h ↦ hx0 (by simp [h])
    obtain ⟨ψ₀, _, hψ₀_x⟩ := exists_dual_vector ℝ x (norm_ne_zero_iff.mpr hx_ne)
    let _ : MeasurableSpace K := borel K; have _ : BorelSpace K := ⟨rfl⟩
    let μK : Measure K := Measure.haar
    have hμK_fin : μK Set.univ < ⊤ := isCompact_univ.measure_lt_top
    have : IsFiniteMeasure μK := ⟨hμK_fin⟩
    let U : Set K := (fun k : K ↦ ψ₀ (πK k⁻¹ x)) ⁻¹' Set.Ioi (‖x‖ / 2)
    have hU_open : IsOpen U := isOpen_Ioi.preimage
      (ψ₀.continuous.comp ((isStronglyContinuous_iff _).mp hπK x |>.comp continuous_inv))
    have h1U : (1 : K) ∈ U := by
      change ‖x‖ / 2 < ψ₀ (πK (1 : K)⁻¹ x)
      rw [inv_one, map_one]; simp [hψ₀_x, norm_pos_iff.mpr hx_ne]
    obtain ⟨f, hf_zero, hf_one, hf_range⟩ := exists_continuous_zero_one_of_isClosed
      hU_open.isClosed_compl isClosed_singleton (Set.disjoint_singleton_right.mpr
        (Set.notMem_compl_iff.mpr h1U))
    have hΨ_int : ∀ y : E, Integrable (fun k : K ↦ f k * ψ₀ (πK k⁻¹ y)) μK := fun y ↦
      (f.continuous.mul (ψ₀.continuous.comp
        ((isStronglyContinuous_iff _).mp hπK y |>.comp
          continuous_inv))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    let Ψ_lin : E →ₗ[ℝ] ℝ :=
      { toFun := fun y ↦ ∫ k : K, f k * ψ₀ (πK k⁻¹ y) ∂μK
        map_add' := fun y₁ y₂ ↦ by
          simp_rw [map_add, mul_add]; exact integral_add (hΨ_int y₁) (hΨ_int y₂)
        map_smul' := fun c y ↦ by
          simp_rw [map_smul, smul_eq_mul, mul_left_comm (f _)]; exact integral_const_mul c _ }
    let Ψ : StrongDual ℝ E := Ψ_lin.mkContinuous ((μK Set.univ).toReal * ‖ψ₀‖) fun y ↦ by
      rw [Real.norm_eq_abs]
      refine abs_integral_le_integral_abs.trans ?_
      calc ∫ k : K, |f k * ψ₀ (πK k⁻¹ y)| ∂μK
          ≤ ∫ _k : K, ‖ψ₀‖ * ‖y‖ ∂μK :=
            integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
              (integrable_const _) (Eventually.of_forall fun k ↦ by
                dsimp only
                rw [abs_mul, abs_of_nonneg (hf_range k).1]
                calc f k * |ψ₀ (πK k⁻¹ y)|
                    ≤ 1 * (‖ψ₀‖ * ‖πK k⁻¹ y‖) :=
                      mul_le_mul (hf_range k).2 (ψ₀.le_opNorm _) (abs_nonneg _) zero_le_one
                  _ = ‖ψ₀‖ * ‖y‖ := by rw [one_mul, (πK k⁻¹).norm_map])
        _ = ((μK Set.univ).toReal * ‖ψ₀‖) * ‖y‖ := by simp [Measure.real, mul_assoc]
    have hΨ_mem : Ψ ∈ S := by
      change Continuous fun k₀ : K ↦ NormedSpace.dualLinearIsometryRep πK k₀⁻¹ Ψ
      rw [continuous_iff_continuousAt]; intro k₀
      rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
      let δ : ℝ := (ε / 2) / (((μK Set.univ).toReal + 1) * (‖ψ₀‖ + 1))
      have hδ_pos : 0 < δ := by positivity
      let W : Set (K × K) := {p | |f (p.1 * p.2) - f (k₀ * p.2)| < δ}
      have hW_open : IsOpen W := isOpen_lt
        (((f.continuous.comp continuous_mul).sub
          (f.continuous.comp (continuous_const_mul k₀ |>.comp continuous_snd))).abs)
        continuous_const
      have hW_sub : ({k₀} ×ˢ (Set.univ : Set K)) ⊆ W := by
        rintro ⟨k₁, k⟩ ⟨hk₁, _⟩
        rw [Set.mem_singleton_iff] at hk₁
        subst hk₁
        simpa [W] using hδ_pos
      obtain ⟨U₁, _, hU₁_open, _, hk₀U₁, hV₁, hUV⟩ :=
        generalized_tube_lemma isCompact_singleton isCompact_univ hW_open hW_sub
      filter_upwards [hU₁_open.mem_nhds (hk₀U₁ (Set.mem_singleton k₀))] with k₁ hk₁
      have hk₁_bd : ∀ k : K, |f (k₁ * k) - f (k₀ * k)| ≤ δ := fun k ↦
        (hUV (Set.mk_mem_prod hk₁ (hV₁ (Set.mem_univ k)))).le
      have hint_diff : (∫ k : K, |f (k₁ * k) - f (k₀ * k)| ∂μK) * ‖ψ₀‖ < ε := by
        have hint_le : ∫ k : K, |f (k₁ * k) - f (k₀ * k)| ∂μK ≤ δ * (μK Set.univ).toReal := by
          calc ∫ k : K, |f (k₁ * k) - f (k₀ * k)| ∂μK
              ≤ ∫ _k : K, δ ∂μK :=
                integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
                  (integrable_const _) (Eventually.of_forall hk₁_bd)
            _ = δ * (μK Set.univ).toReal := by simp [Measure.real, mul_comm]
        calc (∫ k : K, |f (k₁ * k) - f (k₀ * k)| ∂μK) * ‖ψ₀‖
            ≤ (δ * (μK Set.univ).toReal) * ‖ψ₀‖ :=
              mul_le_mul_of_nonneg_right hint_le (norm_nonneg _)
          _ ≤ δ * (((μK Set.univ).toReal + 1) * (‖ψ₀‖ + 1)) := by
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul (by linarith) (by linarith) (norm_nonneg _) (by positivity)) hδ_pos.le
          _ = ε / 2 := by
              dsimp only [δ]
              rw [div_mul_cancel₀ _ (by positivity)]
          _ < ε := half_lt_self hε
      rw [dist_eq_norm]
      refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _
        (mul_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) (norm_nonneg _)) fun y ↦ ?_) hint_diff
      have hact : ∀ g : K, NormedSpace.dualLinearIsometryRep πK g⁻¹ Ψ y =
          ∫ k : K, f (g * k) * ψ₀ (πK k⁻¹ y) ∂μK := fun g ↦ by
        rw [NormedSpace.dualLinearIsometryRep_apply, inv_inv]
        change ∫ k : K, f k * ψ₀ (πK k⁻¹ (πK g y)) ∂μK = _
        have heq : (fun k : K ↦ f k * ψ₀ (πK k⁻¹ (πK g y))) =
            fun k : K ↦ f k * ψ₀ (πK (g⁻¹ * k)⁻¹ y) := funext fun k ↦ by
          congr 2; change (πK k⁻¹ * πK g) y = _; rw [← map_mul, mul_inv_rev, inv_inv]
        rw [heq, ← integral_mul_left_eq_self (fun k : K ↦ f k * ψ₀ (πK (g⁻¹ * k)⁻¹ y)) g]
        exact integral_congr_ae (Eventually.of_forall fun k ↦ by simp)
      have hfmul : ∀ g : K, Integrable (fun k : K ↦ f (g * k) * ψ₀ (πK k⁻¹ y)) μK := fun g ↦
        ((f.continuous.comp (continuous_const_mul g)).mul (ψ₀.continuous.comp
          ((isStronglyContinuous_iff _).mp hπK y |>.comp
            continuous_inv))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [sub_apply, hact k₁, hact k₀, ← integral_sub (hfmul k₁) (hfmul k₀), Real.norm_eq_abs]
      refine abs_integral_le_integral_abs.trans ?_
      calc ∫ k : K, |f (k₁ * k) * ψ₀ (πK k⁻¹ y) - f (k₀ * k) * ψ₀ (πK k⁻¹ y)| ∂μK
          ≤ ∫ k : K, |f (k₁ * k) - f (k₀ * k)| * (‖ψ₀‖ * ‖y‖) ∂μK := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
              (Eventually.of_forall fun k ↦ ?_)
            · exact (((f.continuous.comp (continuous_const_mul k₁)).sub
                (f.continuous.comp (continuous_const_mul k₀))).abs.mul_const
                _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
            · dsimp only; rw [← sub_mul, abs_mul]
              exact mul_le_mul_of_nonneg_left
                ((ψ₀.le_opNorm _).trans_eq (by rw [(πK k⁻¹).norm_map])) (abs_nonneg _)
        _ = (∫ k : K, |f (k₁ * k) - f (k₀ * k)| ∂μK) * ‖ψ₀‖ * ‖y‖ := by
            rw [integral_mul_const]; ring
    have hΨ_x_pos : 0 < Ψ x := by
      change 0 < ∫ k : K, f k * ψ₀ (πK k⁻¹ x) ∂μK
      have hf_pos : 0 < ∫ k : K, (‖x‖ / 2) * f k ∂μK := by
        rw [integral_const_mul]
        refine mul_pos (half_pos (norm_pos_iff.mpr hx_ne)) ?_
        have hf_int : Integrable f μK :=
          f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hV_open : IsOpen {k : K | 1 / 2 < f k} := isOpen_lt continuous_const f.continuous
        have hV_pos : 0 < (μK {k : K | 1 / 2 < f k}).toReal :=
          ENNReal.toReal_pos (hV_open.measure_pos μK ⟨1, by
            change 1 / 2 < f 1; rw [hf_one (Set.mem_singleton 1)]; norm_num⟩).ne'
            ((measure_mono (Set.subset_univ _)).trans_lt hμK_fin).ne
        calc 0 < (1 / 2 : ℝ) * (μK {k : K | 1 / 2 < f k}).toReal := mul_pos (by norm_num) hV_pos
          _ = ∫ k in {k : K | 1 / 2 < f k}, (1 / 2 : ℝ) ∂μK := by
              rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
          _ ≤ ∫ k in {k : K | 1 / 2 < f k}, f k ∂μK :=
              setIntegral_mono_on (integrableOn_const (measure_ne_top μK _)) hf_int.integrableOn
                hV_open.measurableSet fun k hk ↦ hk.le
          _ ≤ ∫ k : K, f k ∂μK :=
              setIntegral_le_integral hf_int (Eventually.of_forall fun k ↦ (hf_range k).1)
      refine lt_of_lt_of_le hf_pos (integral_mono
        ((f.continuous.const_mul (‖x‖ / 2)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)) (hΨ_int x) fun k ↦ ?_)
      by_cases hkU : k ∈ U
      · rw [mul_comm]; exact mul_le_mul_of_nonneg_left (le_of_lt hkU) (hf_range k).1
      · simp [hf_zero hkU]
    have hzero : Ψ x = 0 := by simpa [← hx] using hΦ Ψ hΨ_mem
    linarith
  have hmem : ψ ∈ S := hS_top.symm ▸ Submodule.mem_top
  exact hmem

private def slRealToSU {n : ℕ} (g : Matrix.SpecialLinearGroup (Fin n) ℝ) (hg : g.1ᵀ * g.1 = 1) :
    Matrix.specialUnitaryGroup (Fin n) ℝ :=
  ⟨g.1, Matrix.mem_specialUnitaryGroup_iff.mpr ⟨by
    rw [Matrix.mem_unitaryGroup_iff']
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hg,
    g.2⟩⟩

private lemma tendsto_dualLinearIsometryRep_of_orth {n : ℕ} {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    (π : Matrix.SpecialLinearGroup (Fin n) ℝ →* (E ≃ₗᵢ[ℝ] E))
    (hπ : IsStronglyContinuous π) (φ : StrongDual ℝ E)
    {k : ℕ → Matrix.SpecialLinearGroup (Fin n) ℝ} {k₀ : Matrix.SpecialLinearGroup (Fin n) ℝ}
    (hk_orth : ∀ m, (k m).1ᵀ * (k m).1 = 1) (hk_tend : Tendsto k atTop (𝓝 k₀)) :
    Tendsto (fun m ↦ NormedSpace.dualLinearIsometryRep π (k m)⁻¹ φ) atTop
      (𝓝 (NormedSpace.dualLinearIsometryRep π k₀⁻¹ φ)) := by
  have hk_val : Tendsto (fun m ↦ (k m).1) atTop (𝓝 k₀.1) :=
    (Matrix.SpecialLinearGroup.isClosedEmbedding_val.continuous.tendsto k₀).comp hk_tend
  have hk₀_orth : k₀.1ᵀ * k₀.1 = 1 :=
    (isCompact_specialOrthogonal_slReal n).isClosed.mem_of_tendsto hk_tend
      (Eventually.of_forall hk_orth)
  have hkSU_tend : Tendsto (fun m ↦ slRealToSU (k m) (hk_orth m)) atTop
      (𝓝 (slRealToSU k₀ hk₀_orth)) :=
    tendsto_subtype_rng.mpr hk_val
  have h1 := ((continuous_dualLinearIsometryRep_specialUnitary hE π hπ φ).tendsto
    (slRealToSU k₀ hk₀_orth)).comp hkSU_tend
  exact h1

private lemma slReal_fix_of_weak_limit {n : ℕ} (hn : 2 ≤ n) {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (π : Matrix.SpecialLinearGroup (Fin n) ℝ →* (E ≃ₗᵢ[ℝ] E))
    (hπ : IsStronglyContinuous π) {v w : E}
    {a l : ℕ → Matrix.SpecialLinearGroup (Fin n) ℝ} {lam : ℕ → Fin n → ℝ}
    {l₀ : Matrix.SpecialLinearGroup (Fin n) ℝ}
    (hpos : ∀ m r, 0 < lam m r) (ha_diag : ∀ m, (a m).1 = Matrix.diagonal (lam m))
    (hl_tend : Tendsto l atTop (𝓝 l₀))
    (hlam_tend : Tendsto (fun m ↦ (lam m ⟨0, by omega⟩)⁻¹ * lam m ⟨n - 1, by omega⟩)
      atTop (𝓝 0))
    (hw_eval : ∀ ψ : StrongDual ℝ E, Tendsto (fun m ↦ ψ (π (a m * l m) v)) atTop (𝓝 (ψ w))) :
    ∀ g : Matrix.SpecialLinearGroup (Fin n) ℝ, π g w = w := by
  have : NeZero n := ⟨by omega⟩
  have h0last : (0 : Fin n) ≠ ⟨n - 1, by omega⟩ :=
    Fin.ne_of_lt (by change 0 < n - 1; omega)
  let ρ : Matrix.SpecialLinearGroup (Fin n) ℝ →* (E ≃ᵢ E) :=
    { toFun := fun g ↦ (π g).toIsometryEquiv
      map_one' := by ext x; simp
      map_mul' := fun g h ↦ by ext x; simp [map_mul] }
  have hρ : ∀ x : E, Continuous fun g ↦ ρ g x := fun x ↦ (isStronglyContinuous_iff π).mp hπ x
  refine slReal_fix_of_transvection_fixed hn ρ hρ h0last fun t ↦ ?_
  let u := Matrix.SpecialLinearGroup.transvection h0last t
  let z : ℕ → Matrix.SpecialLinearGroup (Fin n) ℝ := fun m ↦
    (l m)⁻¹ * ((a m)⁻¹ * u * a m) * l m
  have hz_tend : Tendsto z atTop (𝓝 1) :=
    tendsto_conj_transvection_one h0last hpos ha_diag hl_tend hlam_tend t
  have hnorm_tend : Tendsto (fun m ↦ ‖π u (π (a m * l m) v) - π (a m * l m) v‖)
      atTop (𝓝 0) := by
    have heq : ∀ m, ‖π u (π (a m * l m) v) - π (a m * l m) v‖ = ‖π (z m) v - v‖ := fun m ↦ by
      have huz : u * (a m * l m) = (a m * l m) * z m := by
        calc u * (a m * l m) = u * a m * l m := (mul_assoc _ _ _).symm
          _ = a m * ((a m)⁻¹ * u * a m) * l m := by rw [← mul_assoc (a m), mul_inv_cancel_left]
          _ = a m * (l m * (l m)⁻¹) * ((a m)⁻¹ * u * a m) * l m := by
              rw [mul_inv_cancel, mul_one]
          _ = (a m * l m) * z m := by simp only [z, mul_assoc]
      rw [show π u (π (a m * l m) v) - π (a m * l m) v =
          π (a m * l m) (π (z m) v - v) from by
        rw [map_sub]; change (π u * π (a m * l m)) v - _ =
          (π (a m * l m) * π (z m)) v - _; rw [← map_mul, ← map_mul, huz],
        (π _).norm_map]
    simp_rw [heq]
    have h0 : ‖π (1 : Matrix.SpecialLinearGroup (Fin n) ℝ) v - v‖ = 0 := by simp
    exact h0 ▸ (((((isStronglyContinuous_iff π).mp hπ v).tendsto 1).comp hz_tend).sub
      tendsto_const_nhds).norm
  by_contra hne
  obtain ⟨ψ, -, hψ⟩ := exists_dual_vector ℝ (π u w - w) (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))
  have hlim1 : Tendsto (fun m ↦ ψ (π u (π (a m * l m) v))) atTop
      (𝓝 (ψ (π u w))) := by
    simpa [NormedSpace.dualLinearIsometryRep_apply] using
      hw_eval (NormedSpace.dualLinearIsometryRep π u⁻¹ ψ)
  have hlim2 : Tendsto (fun m ↦ ψ (π u (π (a m * l m) v)) -
      ψ (π (a m * l m) v)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds (by simpa only [mul_zero] using hnorm_tend.const_mul ‖ψ‖)
      (fun _ ↦ norm_nonneg _) fun m ↦ by
        rw [← map_sub]
        exact ψ.le_opNorm _)
  have hψ_eq : ψ (π u w) = ψ w := tendsto_nhds_unique hlim1 (by simpa using hlim2.add (hw_eval ψ))
  have hpos_norm : 0 < ‖π u w - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  rw [map_sub, hψ_eq, sub_self] at hψ
  have hzero : ‖π u w - w‖ = 0 := by simpa using hψ.symm
  linarith

private lemma exists_nonzero_inv_of_slReal_coeff_not_tendsto {n : ℕ} (hn : 2 ≤ n)
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    (π : Matrix.SpecialLinearGroup (Fin n) ℝ →* (E ≃ₗᵢ[ℝ] E))
    (hπ : IsStronglyContinuous π) (v : E) (φ : StrongDual ℝ E)
    (hntend : ¬ Tendsto (fun g ↦ φ (π g v)) (cocompact _) (𝓝 0)) :
    ∃ w : E, w ≠ 0 ∧ ∀ g : Matrix.SpecialLinearGroup (Fin n) ℝ, π g w = w := by
  have : NeZero n := ⟨by omega⟩
  rw [Metric.tendsto_nhds] at hntend; push Not at hntend
  obtain ⟨ε, hε, hfreq⟩ := hntend
  have hmem_cocomp : ∀ m : ℕ, ∃ g : Matrix.SpecialLinearGroup (Fin n) ℝ,
      (∃ i j : Fin n, (m : ℝ) + 1 < |g.1 i j|) ∧ ε ≤ |φ (π g v)| := fun m ↦ by
    obtain ⟨g, hge, hgK⟩ :=
      (hfreq.and_eventually (isCompact_slReal_entry_le ((m : ℝ) + 1)).compl_mem_cocompact).exists
    refine ⟨g, ?_, by simpa [Real.dist_eq] using hge⟩
    by_contra! hle; exact hgK hle
  choose gSeq hg_unbdd hg_eps using hmem_cocomp
  obtain ⟨φ₁, k₀, l₀, k, a, l, lam, -, hg_eq, hk_orth, _, hpos, _, ha_diag, hk_tend, hl_tend,
    hlam_tend⟩ := exists_cartan_svd_unbounded_seq hn gSeq hg_unbdd
  obtain ⟨w₀, _, φ₂, hφ₂, hw₀_weak⟩ :=
    (TauCeti.isSeqCompact_toWeakSpace_of_isCompact
      (TauCeti.isCompact_toWeakSpace_closedBall hE (0 : E) ‖v‖))
      (x := fun m ↦ toWeakSpace ℝ E (π (a m * l m) v)) (fun m ↦ Set.mem_image_of_mem _ (by
        simp [Metric.mem_closedBall, dist_zero_right, (π _).norm_map]))
  let q := φ₂
  let w : E := (toWeakSpace ℝ E).symm w₀
  have hw_eval : ∀ ψ : StrongDual ℝ E,
      Tendsto (fun m ↦ ψ (π (a (q m) * l (q m)) v)) atTop (𝓝 (ψ w)) := fun ψ ↦
    ((WeakBilin.eval_continuous (topDualPairing ℝ E).flip ψ).tendsto _).comp hw₀_weak
  have hdual_tend : Tendsto (fun m ↦ NormedSpace.dualLinearIsometryRep π (k (q m))⁻¹ φ) atTop
      (𝓝 (NormedSpace.dualLinearIsometryRep π k₀⁻¹ φ)) :=
    tendsto_dualLinearIsometryRep_of_orth hE π hπ φ (fun m ↦ hk_orth (q m))
      (hk_tend.comp hφ₂.tendsto_atTop)
  let ψ₀ := NormedSpace.dualLinearIsometryRep π k₀⁻¹ φ
  have hcoeff_tend : Tendsto (fun m ↦ φ (π (gSeq (φ₁ (q m))) v)) atTop (𝓝 (ψ₀ w)) := by
    have hsplit : ∀ m, φ (π (gSeq (φ₁ (q m))) v) =
        (NormedSpace.dualLinearIsometryRep π (k (q m))⁻¹ φ) (π (a (q m) * l (q m)) v) := fun m ↦ by
      rw [NormedSpace.dualLinearIsometryRep_apply, inv_inv]
      have hmul : k (q m) * (a (q m) * l (q m)) = gSeq (φ₁ (q m)) := by
        rw [← mul_assoc, ← hg_eq (q m)]
      rw [← hmul, map_mul]; rfl
    simp_rw [hsplit]
    have hsub_tend : Tendsto (fun m ↦
        ‖NormedSpace.dualLinearIsometryRep π (k (q m))⁻¹ φ - ψ₀‖ * ‖v‖) atTop (𝓝 0) := by
      have ht := ((hdual_tend.sub (tendsto_const_nhds (x := ψ₀))).norm).mul_const ‖v‖
      rwa [sub_self, norm_zero, zero_mul] at ht
    have hdiff1 : Tendsto (fun m ↦
        (NormedSpace.dualLinearIsometryRep π (k (q m))⁻¹ φ - ψ₀) (π (a (q m) * l (q m)) v))
        atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
        tendsto_const_nhds hsub_tend (fun _ ↦ norm_nonneg _) fun m ↦
          (ContinuousLinearMap.le_opNorm _ _).trans_eq (by rw [(π _).norm_map]))
    have hdiff2 : Tendsto (fun m ↦ ψ₀ (π (a (q m) * l (q m)) v) - ψ₀ w) atTop (𝓝 0) :=
      sub_self (ψ₀ w) ▸ (hw_eval ψ₀).sub (tendsto_const_nhds (x := ψ₀ w))
    have hsum := (hdiff1.add hdiff2).add (tendsto_const_nhds (x := ψ₀ w))
    rw [zero_add, zero_add] at hsum
    exact hsum.congr fun m ↦ by simp
  have hw_ne : w ≠ 0 := fun hw ↦ by
    have h0 : ψ₀ w = 0 := by simp [hw]
    rw [h0] at hcoeff_tend
    have hle : ε ≤ |(0 : ℝ)| :=
      ge_of_tendsto hcoeff_tend.abs (Eventually.of_forall fun m ↦ hg_eps (φ₁ (q m)))
    norm_num at hle
    linarith
  exact ⟨w, hw_ne, slReal_fix_of_weak_limit hn π hπ (fun m ↦ hpos (q m)) (fun m ↦ ha_diag (q m))
    (hl_tend.comp hφ₂.tendsto_atTop) (hlam_tend.comp hφ₂.tendsto_atTop) hw_eval⟩

/-- **Reflexive Howe--Moore property for `SL(n, ℝ)` (`2 ≤ n`)**. -/
theorem hasReflexiveHoweMooreProperty_slReal {n : ℕ} (hn : 2 ≤ n) :
    HasReflexiveHoweMooreProperty.{u} (Matrix.SpecialLinearGroup (Fin n) ℝ) := by
  rw [hasReflexiveHoweMooreProperty_iff]
  intro E _ _ _ hE π hπ hinv v φ
  by_contra hntend
  obtain ⟨w, hw_ne, hw_inv⟩ :=
    exists_nonzero_inv_of_slReal_coeff_not_tendsto hn hE π hπ v φ hntend
  have hw_mem : w ∈ NormedSpace.invariantSubmodule π :=
    (NormedSpace.mem_invariantSubmodule_iff π).mpr hw_inv
  rw [hinv, Submodule.mem_bot] at hw_mem
  exact hw_ne hw_mem

end HoweMooreAndMautner

section Witnesses

/-- Positive `[Nontrivial]` witness: `SL(2, ℝ)` satisfies both the metric Mautner property and
the reflexive Howe--Moore property. -/
theorem hasMetricMautner_and_reflexiveHoweMoore_sl2Real :
    HasMetricMautnerProperty.{u} (Matrix.SpecialLinearGroup (Fin 2) ℝ) ∧
      HasReflexiveHoweMooreProperty.{u} (Matrix.SpecialLinearGroup (Fin 2) ℝ) :=
  ⟨hasMetricMautnerProperty_slReal (by norm_num),
   hasReflexiveHoweMooreProperty_slReal (by norm_num)⟩

/-- Negative `[Nontrivial]` witness: the discrete non-compact group
`Multiplicative ℤ × Multiplicative ℤ` does not satisfy the metric Mautner property. -/
theorem not_hasMetricMautnerProperty_int_prod :
    ¬ HasMetricMautnerProperty.{0} (Multiplicative ℤ × Multiplicative ℤ) := by
  rw [hasMetricMautnerProperty_iff]
  intro hMM
  let ρ0 := AffineIsometryEquiv.intTranslationAction.comp
    (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ))
  let ρ : (Multiplicative ℤ × Multiplicative ℤ) →* (ℝ ≃ᵢ ℝ) :=
    { toFun := fun g ↦ (ρ0 g).toIsometryEquiv
      map_one' := by ext x; simp
      map_mul' := fun g h ↦ by ext x; simp }
  obtain ⟨x, hx⟩ := hMM ℝ ρ (fun _ ↦ continuous_of_discreteTopology) ⟨0, fun hcomp ↦ by
    have hinf : ({g : Multiplicative ℤ × Multiplicative ℤ | ρ g 0 = 0}).Infinite :=
      Set.infinite_of_injective_forall_mem
        (f := fun n : ℤ ↦ ((1 : Multiplicative ℤ), Multiplicative.ofAdd n))
        (fun a b h ↦ Multiplicative.ofAdd.injective (congrArg Prod.snd h)) fun n ↦ by
          simp [ρ, ρ0]
    rw [isCompact_iff_finite] at hcomp
    exact hinf hcomp⟩
  have h1 := hx (Multiplicative.ofAdd 1, 1)
  simp [ρ, ρ0] at h1

end Witnesses

end BanachPropertyT
