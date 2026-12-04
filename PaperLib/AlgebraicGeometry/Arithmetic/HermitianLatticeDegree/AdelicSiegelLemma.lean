/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.Arithmetic.HermitianLatticeDegree.SlopeSectionBounds

import PaperLib.NumberTheory.GeometryOfNumbers.EuclideanMinkowski
import TauCeti.Algebra.Module.ZLattice.SuccessiveMinima
import TauCeti.Analysis.Convex.Gauge.Basic
import TauCeti.NumberTheory.GeometryOfNumbers.MinkowskiSecond

/-!
# Adelic Bombieri–Vaaler Siegel Lemma and Hadamard Covolume Bounds

Building on `SlopeSectionBounds` and Minkowski's second theorem (`TauCeti`), this module
establishes:

* **Polydisc gauge and interior**: `HermitianLattice.zero_mem_interior_unitPolydiscBody`,
  `HermitianLattice.mem_unitPolydiscBody_smul_iff`, and
  `HermitianLattice.placeNorm_le_gauge_unitPolydiscBody`.
* **General adelic Bombieri–Vaaler / Siegel lemma**:
  `HermitianLattice.exists_linearIndependent_smallSections_prod_supNorm_le`,
  `HermitianLattice.exists_linearIndependent_smallSections_prod_adelicNorm_le`, and the
  Euclidean `L²` variant
  `HermitianLattice.exists_linearIndependent_smallSections_prod_globalNormSq_le`,
  producing `E.rank` `K`-linearly independent sections in `E.lattice` with explicit product-of-norms
  bounds in terms of `E.covolume`, `E.arakelovDeg`, and `|Δ_K|`.
* **Hadamard covolume inequality and standard lattices**:
  `HermitianLattice.covolume_le_prod_placeNorm_of_basis`, `HermitianLattice.standardLattice`,
  `HermitianLattice.mem_standardLattice_lattice`,
  `HermitianLattice.placeNorm_standardLattice_sq`, and `HermitianLattice.covolume_standardLattice`.

## Main definitions

- `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.standardLattice`: standard coordinatewise
  $\mathcal{O}_K$-lattice on `Fin n → K`.

## Main results

- `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.zero_mem_interior_unitPolydiscBody`,
  `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.mem_unitPolydiscBody_smul_iff`,
  `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.placeNorm_le_gauge_unitPolydiscBody`.
- In `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice`:
  `exists_linearIndependent_smallSections_prod_supNorm_le`,
  `exists_linearIndependent_smallSections_prod_adelicNorm_le`, and
  `exists_linearIndependent_smallSections_prod_globalNormSq_le`.
- `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.covolume_le_prod_placeNorm_of_basis`,
  `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.mem_standardLattice_lattice`,
  `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.placeNorm_standardLattice_sq`, and
  `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.covolume_standardLattice`.

## References

* E. Bombieri and J. D. Vaaler, *On Siegel's lemma*, Invent. Math. **73** (1983), 11--32.
* H. Gillet and C. Soulé, *On the number of lattice points in convex symmetric bodies and their
  duals*, Israel J. Math. **74** (1991), 347--357.
* J.-B. Bost, H. Gillet, and C. Soulé, *Heights of projective varieties and positive Green forms*,
  J. Amer. Math. Soc. **7** (1994), 903--1027.
* A. Moriwaki, *Arakelov Geometry*, Transl. Math. Monogr. **244**, Amer. Math. Soc., 2014.
-/

public section

open IsDedekindDomain MeasureTheory Module NumberField NumberField.InfinitePlace
open scoped Pointwise RealInnerProductSpace nonZeroDivisors

namespace PaperLib.AlgebraicGeometry.Hermitian

namespace HermitianLattice

section PolydiscGauge

variable {K V : Type*} [Field K] [NumberField K]
variable [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]

private lemma norm_realPart_le_norm' (E : HermitianLattice K V)
    (z : ambientArchSpace E.metric) (w : {w : InfinitePlace K // w.IsReal}) :
    ‖z.realPart w‖ ≤ ‖z‖ := by
  classical
  let _ : Fintype {w : InfinitePlace K // w.IsReal} := Fintype.ofFinite _
  let _ : Fintype {w : InfinitePlace K // w.IsComplex} := Fintype.ofFinite _
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ambientArchSpace.norm_sq_eq]
  have := Finset.single_le_sum (fun (u : {u : InfinitePlace K // u.IsReal}) _ ↦
    sq_nonneg ‖z.realPart u‖) (Finset.mem_univ w)
  linarith [Finset.sum_nonneg (s := Finset.univ)
    fun (u : {u : InfinitePlace K // u.IsComplex}) _ ↦ sq_nonneg ‖z.complexPart u‖]

private lemma norm_complexPart_le_norm' (E : HermitianLattice K V)
    (z : ambientArchSpace E.metric) (w : {w : InfinitePlace K // w.IsComplex}) :
    ‖z.complexPart w‖ ≤ ‖z‖ := by
  classical
  let _ : Fintype {w : InfinitePlace K // w.IsReal} := Fintype.ofFinite _
  let _ : Fintype {w : InfinitePlace K // w.IsComplex} := Fintype.ofFinite _
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ambientArchSpace.norm_sq_eq]
  have := Finset.single_le_sum (fun (u : {u : InfinitePlace K // u.IsComplex}) _ ↦
    sq_nonneg ‖z.complexPart u‖) (Finset.mem_univ w)
  linarith [Finset.sum_nonneg (s := Finset.univ)
    fun (u : {u : InfinitePlace K // u.IsReal}) _ ↦ sq_nonneg ‖z.realPart u‖]

/-- The origin lies in the interior of the unit polydisc body `E.unitPolydiscBody zero_le_one`. -/
theorem zero_mem_interior_unitPolydiscBody (E : HermitianLattice K V) :
    (0 : ambientArchSpace E.metric) ∈
      interior (E.unitPolydiscBody zero_le_one : Set (ambientArchSpace E.metric)) := by
  refine mem_interior.mpr ⟨Metric.ball 0 1, ?_, Metric.isOpen_ball, Metric.mem_ball_self one_pos⟩
  intro z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  rw [SetLike.mem_coe, mem_unitPolydiscBody_iff]
  have h12 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  refine ⟨fun w ↦ (E.norm_realPart_le_norm' z w).trans hz.le, fun w ↦ ?_⟩
  calc ‖z.complexPart w‖ ≤ ‖z‖ := E.norm_complexPart_le_norm' z w
    _ ≤ 1 := hz.le
    _ ≤ Real.sqrt 2 * 1 := by linarith

/-- Scaling characterization of the unit polydisc body: `archEmbed v ∈ t • B` iff every place
norm satisfies `placeNorm w v ≤ t`. -/
lemma mem_unitPolydiscBody_smul_iff (E : HermitianLattice K V) {t : ℝ} (ht : 0 < t) (v : V) :
    E.archEmbed v ∈ t • (E.unitPolydiscBody zero_le_one : Set (ambientArchSpace E.metric)) ↔
      ∀ w : InfinitePlace K, E.placeNorm w v ≤ t := by
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ ht.ne', SetLike.mem_coe, mem_unitPolydiscBody_iff]
  have hrw : ∀ w : InfinitePlace K, t⁻¹ * E.placeNorm w v ≤ 1 ↔ E.placeNorm w v ≤ t := fun w ↦ by
    rw [inv_mul_le_iff₀ ht, mul_one]
  constructor
  · rintro ⟨hr, hc⟩ w
    by_cases hw : w.IsReal
    · have h1 := hr ⟨w, hw⟩
      change ‖t⁻¹ • (E.archEmbed v).realPart ⟨w, hw⟩‖ ≤ 1 at h1
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le), archEmbed_realPart,
        ← E.placeNorm_of_isReal hw] at h1
      exact (hrw w).mp h1
    · have hwc := InfinitePlace.not_isReal_iff_isComplex.mp hw
      have h1 := hc ⟨w, hwc⟩
      change ‖t⁻¹ • (E.archEmbed v).complexPart ⟨w, hwc⟩‖ ≤ Real.sqrt 2 * 1 at h1
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le), archEmbed_complexPart, mul_one,
        ← sq_le_sq₀ (mul_nonneg (inv_nonneg.mpr ht.le) (norm_nonneg _)) (Real.sqrt_nonneg 2),
        mul_pow, WeightedComplexFiber.norm_of_sq_eq, Real.sq_sqrt zero_le_two,
        ← E.placeNorm_of_isComplex hwc] at h1
      have hsq : (t⁻¹ * E.placeNorm w v) ^ 2 ≤ 1 ^ 2 := by nlinarith
      have hle := (sq_le_sq₀ (mul_nonneg (inv_nonneg.mpr ht.le) (E.placeNorm_nonneg w v))
        zero_le_one).mp hsq
      exact (hrw w).mp hle
  · intro hv
    refine ⟨fun w ↦ ?_, fun w ↦ ?_⟩
    · change ‖t⁻¹ • (E.archEmbed v).realPart w‖ ≤ 1
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le), archEmbed_realPart,
        ← E.placeNorm_of_isReal w.2]
      exact (hrw w.1).mpr (hv w.1)
    · change ‖t⁻¹ • (E.archEmbed v).complexPart w‖ ≤ Real.sqrt 2 * 1
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le), archEmbed_complexPart, mul_one,
        ← sq_le_sq₀ (mul_nonneg (inv_nonneg.mpr ht.le) (norm_nonneg _)) (Real.sqrt_nonneg 2),
        mul_pow, WeightedComplexFiber.norm_of_sq_eq, Real.sq_sqrt zero_le_two,
        ← E.placeNorm_of_isComplex w.2]
      have hle : t⁻¹ * E.placeNorm w.1 v ≤ 1 := (hrw w.1).mpr (hv w.1)
      have hsq : (t⁻¹ * E.placeNorm w.1 v) ^ 2 ≤ 1 := by
        nlinarith [mul_nonneg (inv_nonneg.mpr ht.le) (E.placeNorm_nonneg w.1 v)]
      linarith

/-- Each archimedean place norm `placeNorm w v` is bounded by the Minkowski gauge of the unit
polydisc body evaluated at `archEmbed v`. -/
lemma placeNorm_le_gauge_unitPolydiscBody (E : HermitianLattice K V) (w : InfinitePlace K)
    (v : V) :
    E.placeNorm w v ≤
      gauge (E.unitPolydiscBody zero_le_one : Set (ambientArchSpace E.metric)) (E.archEmbed v) := by
  by_cases hv : v = 0
  · subst hv; simp
  · have hx0 : E.archEmbed v ≠ 0 := fun h0 ↦ hv (E.archEmbed_injective (h0.trans (map_zero _).symm))
    have hpos : 0 < gauge (E.unitPolydiscBody zero_le_one : Set (ambientArchSpace E.metric))
        (E.archEmbed v) :=
      (ConvexBody.gauge_pos_iff E.zero_mem_interior_unitPolydiscBody).mpr hx0
    have hmem := (ConvexBody.gauge_le_iff_mem_smul E.zero_mem_interior_unitPolydiscBody hpos).mp
      le_rfl
    exact (E.mem_unitPolydiscBody_smul_iff hpos v).mp hmem w

end PolydiscGauge

section FlagExtraction

variable {K V : Type*} [Field K] [NumberField K]
variable [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]

private lemma linearIndependent_snoc {K' V' : Type*} [DivisionRing K'] [AddCommGroup V']
    [Module K' V'] {m : ℕ} {f : Fin m → V'} (hf : LinearIndependent K' f) {x : V'}
    (hx : x ∉ Submodule.span K' (Set.range f)) :
    LinearIndependent K' (Fin.snoc f x) := by
  rw [Fintype.linearIndependent_iff] at hf ⊢
  intro g hg
  rw [Fin.sum_univ_castSucc] at hg
  simp only [Fin.snoc_castSucc, Fin.snoc_last] at hg
  have hlast : g (Fin.last m) = 0 := by
    by_contra hne
    have hx_mem : x ∈ Submodule.span K' (Set.range f) := by
      have h1 : x = (g (Fin.last m))⁻¹ • (-∑ i : Fin m, g i.castSucc • f i) := by
        have h2 : g (Fin.last m) • x = -∑ i : Fin m, g i.castSucc • f i :=
          eq_neg_of_add_eq_zero_right hg
        rw [← h2, smul_smul, inv_mul_cancel₀ hne, one_smul]
      rw [h1]
      refine Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.sum_mem _ fun i _ ↦ ?_))
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    exact hx hx_mem
  rw [hlast, zero_smul, add_zero] at hg
  have hcast := hf (fun i ↦ g i.castSucc) hg
  intro i
  induction i using Fin.lastCases with
  | last => exact hlast
  | cast j => exact hcast j

private lemma finrank_range_subspaceArchIsometry (E : HermitianLattice K V)
    (U : Submodule K V) :
    Module.finrank ℝ
        (LinearMap.range (HermitianMetric.subspaceArchIsometry E.metric U).toLinearMap) =
      Module.finrank ℚ K * Module.finrank K U := by
  let f : ambientArchSpace (E.metric.subspace U) →ₗ[ℝ] ambientArchSpace E.metric :=
    (HermitianMetric.subspaceArchIsometry E.metric U).toLinearMap
  have hinj : Function.Injective f := (HermitianMetric.subspaceArchIsometry E.metric U).injective
  rw [LinearMap.finrank_range_of_inj hinj, ← E.subspace_metric U,
    (E.subspace U).finrank_ambientArchSpace, rank_def]

private lemma exists_flag_step (E : HermitianLattice K V) [FiniteDimensional K V]
    {a : Fin (Module.finrank ℚ K * E.rank) → ambientArchSpace E.metric}
    (ha : LinearIndependent ℝ a) (haL : ∀ i, a i ∈ E.realLattice) :
    ∀ m : ℕ, m ≤ E.rank →
      ∃ (v : Fin m → E.lattice) (idx : Fin m → Fin (Module.finrank ℚ K * E.rank)),
        LinearIndependent K (fun k ↦ (v k : V)) ∧
        (∀ k, E.archEmbed (v k : V) = a (idx k)) ∧
        (∀ k : Fin m, (idx k : ℕ) ≤ Module.finrank ℚ K * (k : ℕ)) := by
  classical
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨Fin.elim0, Fin.elim0, linearIndependent_empty_type, fun k ↦ k.elim0, fun k ↦ k.elim0⟩
  | succ m ih =>
    intro hm
    obtain ⟨v, idx, hv_li, hv_emb, hidx⟩ := ih (Nat.le_of_succ_le hm)
    let U : Submodule K V := Submodule.span K (Set.range fun k ↦ (v k : V))
    let S : Submodule ℝ (ambientArchSpace E.metric) :=
      LinearMap.range (HermitianMetric.subspaceArchIsometry E.metric U).toLinearMap
    have hU_fin : Module.finrank K U = m := by
      rw [finrank_span_eq_card hv_li, Fintype.card_fin]
    have hS_fin : Module.finrank ℝ S = Module.finrank ℚ K * m := by
      rw [E.finrank_range_subspaceArchIsometry U, hU_fin]
    have hd_pos : 0 < Module.finrank ℚ K := Module.finrank_pos
    have hbound : Module.finrank ℚ K * m + 1 ≤ Module.finrank ℚ K * E.rank := by
      have h1 : Module.finrank ℚ K * m + Module.finrank ℚ K ≤ Module.finrank ℚ K * E.rank := by
        rw [← mul_add_one]
        exact Nat.mul_le_mul_left _ hm
      omega
    have hex_not_mem : ∃ t : Fin (Module.finrank ℚ K * m + 1),
        a (Fin.castLE hbound t) ∉ S := by
      by_contra hall
      push Not at hall
      let b : Fin (Module.finrank ℚ K * m + 1) → S := fun t ↦ ⟨a (Fin.castLE hbound t), hall t⟩
      have hb_li : LinearIndependent ℝ b := by
        have ha_sub : LinearIndependent ℝ (a ∘ Fin.castLE hbound) :=
          ha.comp _ (Fin.castLE_injective hbound)
        exact LinearIndependent.of_comp S.subtype ha_sub
      have hle_card := hb_li.fintype_card_le_finrank
      rw [Fintype.card_fin, hS_fin] at hle_card
      omega
    obtain ⟨t, ht_not⟩ := hex_not_mem
    let i_new : Fin (Module.finrank ℚ K * E.rank) := Fin.castLE hbound t
    let w_new : E.lattice := E.archEmbedEquivRealLattice.symm ⟨a i_new, haL i_new⟩
    have hw_emb : E.archEmbed (w_new : V) = a i_new := by
      rw [← E.archEmbedEquivRealLattice_apply w_new, LinearEquiv.apply_symm_apply]
    have hw_not_U : (w_new : V) ∉ U := by
      intro hwU
      apply ht_not
      rw [← hw_emb]
      let u : U := ⟨(w_new : V), hwU⟩
      let u_lat : (E.subspace U).lattice := ⟨u, (E.mem_subspace_lattice U u).mpr w_new.2⟩
      refine ⟨cast (congrArg ambientArchSpace (subspace_metric E U))
        ((E.subspace U).archEmbed (u : U)), ?_⟩
      exact E.archEmbed_subspace U u_lat
    let vs : Fin (m + 1) → E.lattice := Fin.snoc v w_new
    refine ⟨vs, Fin.snoc idx i_new, ?_, ?_, ?_⟩
    · have hfn : (fun k ↦ (vs k : V)) =
          Fin.snoc (α := fun _ ↦ V) (fun k ↦ (v k : V)) (w_new : V) := by
        ext k
        induction k using Fin.lastCases <;> simp [vs]
      rw [hfn]
      exact linearIndependent_snoc hv_li hw_not_U
    · intro k
      induction k using Fin.lastCases with
      | last => simp [vs, hw_emb]
      | cast j => simp [vs, hv_emb j]
    · intro k
      induction k using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last, Fin.val_last, i_new, Fin.val_castLE]
        omega
      | cast j =>
        simp only [Fin.snoc_castSucc, Fin.val_castSucc]
        exact hidx j

private def prodFinEquiv (r d : ℕ) : Fin r × Fin d ≃ Fin (d * r) where
  toFun p := ⟨d * p.1.1 + p.2.1, by
    have h1 : d * p.1.1 + p.2.1 < d * p.1.1 + d := Nat.add_lt_add_left p.2.2 _
    have h2 : d * p.1.1 + d ≤ d * r := by
      rw [← mul_add_one]
      exact Nat.mul_le_mul_left d p.1.2
    exact h1.trans_le h2⟩
  invFun m :=
    (⟨m.1 / d, (Nat.div_lt_iff_lt_mul (by
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · simp at m; exact m.elim0
      · exact hd)).mpr (m.2.trans_eq (mul_comm d r))⟩,
     ⟨m.1 % d, Nat.mod_lt m.1 (by
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · simp at m; exact m.elim0
      · exact hd)⟩)
  left_inv := fun ⟨k, t⟩ ↦ by
    have hd : 0 < d := lt_of_le_of_lt (Nat.zero_le _) t.2
    ext <;> dsimp only
    · rw [Nat.mul_add_div hd, Nat.div_eq_of_lt t.2, add_zero]
    · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt t.2]
  right_inv m := by
    ext; dsimp only
    exact Nat.div_add_mod m.1 d

private lemma prod_pow_le_prod_of_monotone {d r : ℕ} {lam : Fin (d * r) → ℝ}
    (hmono : Monotone lam) (hnn : ∀ i, 0 ≤ lam i) {idx : Fin r → Fin (d * r)}
    (hidx : ∀ k : Fin r, (idx k : ℕ) ≤ d * (k : ℕ)) :
    ∏ k : Fin r, lam (idx k) ^ d ≤ ∏ i : Fin (d * r), lam i := by
  have heq : ∏ i : Fin (d * r), lam i =
      ∏ k : Fin r, ∏ t : Fin d, lam (prodFinEquiv r d (k, t)) := by
    rw [Fintype.prod_equiv (prodFinEquiv r d).symm lam
      (fun p ↦ lam (prodFinEquiv r d p)) (fun i ↦ by simp), Fintype.prod_prod_type]
  rw [heq]
  refine Finset.prod_le_prod₀ (fun k _ ↦ pow_nonneg (hnn _) d) fun k _ ↦ ?_
  calc lam (idx k) ^ d
      = ∏ _ : Fin d, lam (idx k) := by rw [Finset.prod_const, Finset.card_fin]
    _ ≤ ∏ t : Fin d, lam (prodFinEquiv r d (k, t)) := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ hnn _) fun t _ ↦ hmono ?_
        change (idx k : ℕ) ≤ d * k.1 + t.1
        exact (hidx k).trans (Nat.le_add_right _ _)

end FlagExtraction

section AdelicSiegel

variable {K V : Type*} [Field K] [NumberField K]
variable [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]

/-- **General Adelic Bombieri–Vaaler / Siegel Lemma (sup-norm form)**: every positive-rank
adelic Hermitian lattice `E` admits `E.rank` `K`-linearly independent sections `v k ∈ E.lattice`
whose archimedean sup-norm product satisfies
$\prod_{k=1}^r \left(\max_{w \mid \infty} \lVert v_k \rVert_w\right)^{[K:\mathbb{Q}]} \le
\frac{2^{[K:\mathbb{Q}] r}}{\mathrm{polydiscVolumeFactor}(K, r)} \mathrm{covol}(\overline{E})$. -/
theorem exists_linearIndependent_smallSections_prod_supNorm_le (E : HermitianLattice K V)
    (hrk : 0 < E.rank) :
    ∃ v : Fin E.rank → E.lattice,
      LinearIndependent K (fun k ↦ (v k : V)) ∧
      ∏ k : Fin E.rank,
        (Finset.univ.sup' Finset.univ_nonempty
          (fun w : InfinitePlace K ↦ E.placeNorm w (v k : V))) ^ Module.finrank ℚ K ≤
        2 ^ (Module.finrank ℚ K * E.rank) / polydiscVolumeFactor K E.rank * E.covolume := by
  classical
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  have _ : Nontrivial (ambientArchSpace E.metric) := E.ambientArchSpace_nontrivial hrk
  have _ : DiscreteTopology E.realLattice := inferInstance
  have _ : IsZLattice ℝ E.realLattice := inferInstance
  let B := E.unitPolydiscBody zero_le_one
  have hB0 : (0 : ambientArchSpace E.metric) ∈ interior (B : Set (ambientArchSpace E.metric)) :=
    E.zero_mem_interior_unitPolydiscBody
  have hBs : ∀ x ∈ B, -x ∈ B := fun _ hx ↦ E.neg_mem_unitPolydiscBody zero_le_one hx
  obtain ⟨a_raw, ha_li_raw, ha_raw⟩ :=
    ZLattice.exists_linearIndependent_gauge_eq_successiveMin E.realLattice hB0
  let e_dim : Fin (Module.finrank ℚ K * E.rank) ≃ Fin (Module.finrank ℝ (ambientArchSpace E.metric))
    :=
    finCongr E.finrank_ambientArchSpace.symm
  let a : Fin (Module.finrank ℚ K * E.rank) → ambientArchSpace E.metric := a_raw ∘ e_dim
  have ha_li : LinearIndependent ℝ a := ha_li_raw.comp e_dim e_dim.injective
  have haL : ∀ i, a i ∈ E.realLattice := fun i ↦ (ha_raw (e_dim i)).1
  obtain ⟨v, idx, hv_li, hv_emb, hidx⟩ := E.exists_flag_step ha_li haL E.rank le_rfl
  refine ⟨v, hv_li, ?_⟩
  let lam : Fin (Module.finrank ℚ K * E.rank) → ℝ :=
    fun i ↦ ZLattice.successiveMin E.realLattice B (e_dim i)
  have hmono : Monotone lam := fun i j hij ↦
    ZLattice.monotone_successiveMin E.realLattice hB0 (by exact hij)
  have hnn : ∀ i, 0 ≤ lam i := fun i ↦ ZLattice.successiveMin_nonneg E.realLattice B (e_dim i)
  have hterm : ∀ k : Fin E.rank,
      (Finset.univ.sup' Finset.univ_nonempty
        (fun w : InfinitePlace K ↦ E.placeNorm w (v k : V))) ^ Module.finrank ℚ K ≤
      lam (idx k) ^ Module.finrank ℚ K := fun k ↦ by
    refine pow_le_pow_left₀ (Finset.le_sup'_of_le _ (Finset.mem_univ (Classical.arbitrary
      (InfinitePlace K))) (E.placeNorm_nonneg _ _)) ?_ _
    refine Finset.sup'_le _ _ fun w _ ↦ ?_
    have hg := E.placeNorm_le_gauge_unitPolydiscBody w (v k : V)
    rw [hv_emb k] at hg
    exact hg.trans_eq (ha_raw (e_dim (idx k))).2
  have hprod_idx := prod_pow_le_prod_of_monotone hmono hnn hidx
  have hmink := ZLattice.prod_successiveMin_mul_measureReal_le_two_pow_mul_covolume
    E.realLattice volume (K := B) hBs
  have hprod_eq : ∏ i : Fin (Module.finrank ℚ K * E.rank), lam i =
      ∏ i : Fin (Module.finrank ℝ (ambientArchSpace E.metric)),
        ZLattice.successiveMin E.realLattice B i :=
    Fintype.prod_equiv e_dim _ _ fun _ ↦ rfl
  rw [← hprod_eq, E.volume_real_unitPolydiscBody zero_le_one, one_pow, mul_one,
    E.finrank_ambientArchSpace, ← ambientVolume_def E.metric, ← E.covolume_def] at hmink
  have hV_pos : 0 < polydiscVolumeFactor K E.rank := polydiscVolumeFactor_pos K E.rank
  have hprod_lam : ∏ i : Fin (Module.finrank ℚ K * E.rank), lam i ≤
      2 ^ (Module.finrank ℚ K * E.rank) / polydiscVolumeFactor K E.rank * E.covolume := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hV_pos]
    exact hmink
  calc ∏ k : Fin E.rank,
        (Finset.univ.sup' Finset.univ_nonempty
          (fun w : InfinitePlace K ↦ E.placeNorm w (v k : V))) ^ Module.finrank ℚ K
      ≤ ∏ k : Fin E.rank, lam (idx k) ^ Module.finrank ℚ K :=
        Finset.prod_le_prod₀ (fun k _ ↦ pow_nonneg (Finset.le_sup'_of_le _
          (Finset.mem_univ (Classical.arbitrary (InfinitePlace K)))
          (E.placeNorm_nonneg _ _)) _) fun k _ ↦ hterm k
    _ ≤ ∏ i : Fin (Module.finrank ℚ K * E.rank), lam i := hprod_idx
    _ ≤ 2 ^ (Module.finrank ℚ K * E.rank) / polydiscVolumeFactor K E.rank * E.covolume := hprod_lam

/-- **General Adelic Bombieri–Vaaler / Siegel Lemma (Arakelov-degree form)**: every positive-rank
adelic Hermitian lattice `E` admits `E.rank` `K`-linearly independent sections `v k ∈ E.lattice`
such that
$\prod_{k=1}^r \prod_{w \mid \infty} \lVert v_k \rVert_w^{n_w} \le
\frac{2^{[K:\mathbb{Q}] r}}{\mathrm{polydiscVolumeFactor}(K, r)} \exp(-\widehat{\deg}(\overline{E}))
\lvert \Delta_K \rvert^{r/2}$. -/
theorem exists_linearIndependent_smallSections_prod_adelicNorm_le (E : HermitianLattice K V)
    (hrk : 0 < E.rank) :
    ∃ v : Fin E.rank → E.lattice,
      LinearIndependent K (fun k ↦ (v k : V)) ∧
      ∏ k : Fin E.rank, ∏ w : InfinitePlace K, E.placeNorm w (v k : V) ^ w.mult ≤
        2 ^ (Module.finrank ℚ K * E.rank) / polydiscVolumeFactor K E.rank *
          Real.exp (-E.arakelovDeg) *
          |(NumberField.discr K : ℝ)| ^ ((E.rank : ℝ) / 2) := by
  obtain ⟨v, hv_li, hsup⟩ := E.exists_linearIndependent_smallSections_prod_supNorm_le hrk
  refine ⟨v, hv_li, ?_⟩
  have hle_sup : ∀ k : Fin E.rank,
      ∏ w : InfinitePlace K, E.placeNorm w (v k : V) ^ w.mult ≤
        (Finset.univ.sup' Finset.univ_nonempty
          (fun w : InfinitePlace K ↦ E.placeNorm w (v k : V))) ^ Module.finrank ℚ K := fun k ↦ by
    calc ∏ w : InfinitePlace K, E.placeNorm w (v k : V) ^ w.mult
        ≤ ∏ w : InfinitePlace K,
            (Finset.univ.sup' Finset.univ_nonempty
              (fun u : InfinitePlace K ↦ E.placeNorm u (v k : V))) ^ w.mult :=
          Finset.prod_le_prod₀ (fun w _ ↦ pow_nonneg (E.placeNorm_nonneg w _) _) fun w _ ↦
            pow_le_pow_left₀ (E.placeNorm_nonneg w _)
              (Finset.le_sup' (fun u : InfinitePlace K ↦ E.placeNorm u (v k : V))
                (Finset.mem_univ w)) _
      _ = (Finset.univ.sup' Finset.univ_nonempty
            (fun u : InfinitePlace K ↦ E.placeNorm u (v k : V))) ^
            (∑ w : InfinitePlace K, w.mult) := by
          rw [Finset.prod_pow_eq_pow_sum]
      _ = _ := by rw [InfinitePlace.sum_mult_eq]
  have hΔ : (0 : ℝ) ≤ |(NumberField.discr K : ℝ)| := abs_nonneg _
  have hcov : E.covolume =
      Real.exp (-E.arakelovDeg) * |(NumberField.discr K : ℝ)| ^ ((E.rank : ℝ) / 2) := by
    rw [E.covolume_eq_exp_neg_arakelovDeg, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul hΔ]
    congr 2; ring
  calc ∏ k : Fin E.rank, ∏ w : InfinitePlace K, E.placeNorm w (v k : V) ^ w.mult
      ≤ ∏ k : Fin E.rank,
          (Finset.univ.sup' Finset.univ_nonempty
            (fun w : InfinitePlace K ↦ E.placeNorm w (v k : V))) ^ Module.finrank ℚ K :=
        Finset.prod_le_prod₀ (fun k _ ↦ Finset.prod_nonneg fun w _ ↦
          pow_nonneg (E.placeNorm_nonneg w _) _) fun k _ ↦ hle_sup k
    _ ≤ 2 ^ (Module.finrank ℚ K * E.rank) / polydiscVolumeFactor K E.rank * E.covolume := hsup
    _ = 2 ^ (Module.finrank ℚ K * E.rank) / polydiscVolumeFactor K E.rank *
          Real.exp (-E.arakelovDeg) *
          |(NumberField.discr K : ℝ)| ^ ((E.rank : ℝ) / 2) := by
        rw [hcov, mul_assoc]

/-- **Euclidean Minkowski Second Theorem / Siegel Lemma**: every positive-rank adelic Hermitian
lattice `E` admits `E.rank` `K`-linearly independent sections `v k ∈ E.lattice` whose global `L²`
norms satisfy
$\prod_{k=1}^r \lVert v_k \rVert_\infty^{[K:\mathbb{Q}]} \le
\frac{2^{[K:\mathbb{Q}] r}}{V_{[K:\mathbb{Q}] r}} \mathrm{covol}(\overline{E})$. -/
theorem exists_linearIndependent_smallSections_prod_globalNormSq_le (E : HermitianLattice K V)
    (hrk : 0 < E.rank) :
    ∃ v : Fin E.rank → E.lattice,
      LinearIndependent K (fun k ↦ (v k : V)) ∧
      ∏ k : Fin E.rank,
        (E.globalNormSq (v k : V)) ^ ((Module.finrank ℚ K : ℝ) / 2) ≤
        2 ^ (Module.finrank ℚ K * E.rank) /
          (Real.pi ^ (((Module.finrank ℚ K * E.rank : ℕ) : ℝ) / 2) /
            Real.Gamma (((Module.finrank ℚ K * E.rank : ℕ) : ℝ) / 2 + 1)) *
          E.covolume := by
  classical
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  have _ : Nontrivial (ambientArchSpace E.metric) := E.ambientArchSpace_nontrivial hrk
  let d : ℕ := Module.finrank ℚ K
  let D : ℕ := d * E.rank
  have hD_pos : 0 < D := mul_pos Module.finrank_pos hrk
  let o : OrthonormalBasis (Fin D) ℝ (ambientArchSpace E.metric) :=
    (stdOrthonormalBasis ℝ (ambientArchSpace E.metric)).reindex
      (finCongr E.finrank_ambientArchSpace)
  let L : Submodule ℤ (EuclideanSpace ℝ (Fin D)) :=
    ZLattice.comap ℝ E.realLattice o.repr.symm.toLinearMap
  have _ : DiscreteTopology L :=
    ZLattice.comap_discreteTopology ℝ E.realLattice o.repr.symm.continuous o.repr.symm.injective
  have _ : IsZLattice ℝ L :=
    ⟨ZLattice.comap_span_top ℝ E.realLattice
      (inferInstance : IsZLattice ℝ E.realLattice).span_top
      fun x _ ↦ ⟨o.repr x, o.repr.symm_apply_apply x⟩⟩
  have hcov : ZLattice.covolume L volume = E.covolume := by
    rw [E.covolume_def, ambientVolume_def]
    exact ZLattice.covolume_comap E.realLattice volume volume
      (e := o.repr.symm.toContinuousLinearEquiv) o.repr.symm.measurePreserving
  let B := ConvexBody.euclideanUnitBall D
  have hB0 : (0 : EuclideanSpace ℝ (Fin D)) ∈ interior (B : Set (EuclideanSpace ℝ (Fin D))) :=
    ConvexBody.zero_mem_interior_euclideanUnitBall D
  obtain ⟨a_E, haE_li, haE⟩ := ZLattice.exists_linearIndependent_gauge_eq_successiveMin L hB0
  let e_fin : Fin D ≃ Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin D))) :=
    finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := D)).symm
  let a : Fin D → ambientArchSpace E.metric := fun i ↦ o.repr.symm (a_E (e_fin i))
  have ha_li : LinearIndependent ℝ a :=
    (LinearMap.linearIndependent_iff o.repr.symm.toLinearMap
      (LinearMap.ker_eq_bot.mpr o.repr.symm.injective)).mpr
      (haE_li.comp e_fin e_fin.injective)
  have haL : ∀ i, a i ∈ E.realLattice := fun i ↦ by
    have hmem := (haE (e_fin i)).1
    rwa [← SetLike.mem_coe, ZLattice.coe_comap, Set.mem_preimage, SetLike.mem_coe] at hmem
  obtain ⟨v, idx, hv_li, hv_emb, hidx⟩ := E.exists_flag_step ha_li haL E.rank le_rfl
  refine ⟨v, hv_li, ?_⟩
  let lam : Fin D → ℝ := fun i ↦ ZLattice.successiveMin L B (e_fin i)
  have hmono : Monotone lam := fun i j hij ↦
    ZLattice.monotone_successiveMin L hB0 (by exact hij)
  have hnn : ∀ i, 0 ≤ lam i := fun i ↦ ZLattice.successiveMin_nonneg L B (e_fin i)
  have hterm : ∀ k : Fin E.rank,
      (E.globalNormSq (v k : V)) ^ ((d : ℝ) / 2) ≤ lam (idx k) ^ d := fun k ↦ by
    have hnorm : ‖E.archEmbed (v k : V)‖ = lam (idx k) := by
      rw [hv_emb k]
      change ‖o.repr.symm (a_E (e_fin (idx k)))‖ = _
      rw [o.repr.symm.norm_map, ← ConvexBody.gauge_euclideanUnitBall, (haE (e_fin (idx k))).2]
    have hsq : E.globalNormSq (v k : V) = lam (idx k) ^ 2 := by
      rw [← E.norm_archEmbed_sq, hnorm]
    exact le_of_eq (by
      rw [hsq, ← Real.rpow_natCast (lam (idx k)) d, ← Real.rpow_natCast (lam (idx k)) 2,
        ← Real.rpow_mul (hnn (idx k))]
      congr 1; ring)
  have hprod_idx := prod_pow_le_prod_of_monotone hmono hnn hidx
  have hmink := ZLattice.prod_successiveMin_mul_measureReal_le_two_pow_mul_covolume
    L volume (K := B) (fun _ hx ↦ ConvexBody.neg_mem_euclideanUnitBall hx)
  have hprod_eq : ∏ i : Fin D, lam i =
      ∏ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin D))), ZLattice.successiveMin L B i :=
    Fintype.prod_equiv e_fin _ _ fun _ ↦ rfl
  rw [← hprod_eq, ConvexBody.volume_real_euclideanUnitBall D, hcov,
    finrank_euclideanSpace_fin] at hmink
  have hV_pos : 0 < Real.pi ^ ((D : ℝ) / 2) / Real.Gamma ((D : ℝ) / 2 + 1) :=
    div_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos (by positivity))
  have hprod_lam : ∏ i : Fin D, lam i ≤
      2 ^ D / (Real.pi ^ ((D : ℝ) / 2) / Real.Gamma ((D : ℝ) / 2 + 1)) * E.covolume := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hV_pos]
    exact hmink
  calc ∏ k : Fin E.rank, (E.globalNormSq (v k : V)) ^ ((d : ℝ) / 2)
      ≤ ∏ k : Fin E.rank, lam (idx k) ^ d :=
        Finset.prod_le_prod₀ (fun k _ ↦ Real.rpow_nonneg (E.globalNormSq_nonneg _) _)
          fun k _ ↦ hterm k
    _ ≤ ∏ i : Fin D, lam i := hprod_idx
    _ ≤ 2 ^ D / (Real.pi ^ ((D : ℝ) / 2) / Real.Gamma ((D : ℝ) / 2 + 1)) * E.covolume :=
        hprod_lam

end AdelicSiegel

section HadamardAndKernelSiegel

variable {K : Type*} [Field K] [NumberField K]

private lemma innerProductSpaceCore_ext {𝕜 F : Type*} [RCLike 𝕜] [AddCommGroup F] [Module 𝕜 F]
    {c₁ c₂ : InnerProductSpace.Core 𝕜 F} (h : ∀ x y, c₁.inner x y = c₂.inner x y) : c₁ = c₂ := by
  rcases c₁ with ⟨⟨⟨f₁⟩, _⟩, _⟩
  rcases c₂ with ⟨⟨⟨f₂⟩, _⟩, _⟩
  have hfn : f₁ = f₂ := funext fun x ↦ funext (h x)
  subst hfn; rfl

/-- Hadamard covolume upper bound for any basis of `V` inside `E.lattice`:
$\mathrm{covol}(\overline{E}) \le \lvert \Delta_K \rvert^{m/2} \prod_{i=1}^m \prod_{w \mid \infty}
\lVert b_i \rVert_w^{n_w}$. -/
theorem covolume_le_prod_placeNorm_of_basis :
    ∀ (m : ℕ) {V : Type*} [AddCommGroup V] [Module K V] [Module (𝓞 K) V]
      [IsScalarTower (𝓞 K) K V] (E : HermitianLattice K V) (b : Module.Basis (Fin m) K V),
      (∀ i, b i ∈ E.lattice) →
      E.covolume ≤ Real.sqrt |(NumberField.discr K : ℝ)| ^ m *
        ∏ i : Fin m, ∏ w : InfinitePlace K, E.placeNorm w (b i) ^ w.mult
  | 0, V, _, _, _, _, E, b, _ => by
    have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
    have hrk : E.rank = 0 := by rw [rank_def, Module.finrank_eq_card_basis b, Fintype.card_fin]
    rw [E.covolume_of_rank_zero hrk]; simp
  | m + 1, V, _, _, _, _, E, b, hb => by
    classical
    let b' : Fin m → V := fun i ↦ b i.castSucc
    let U : Submodule K V := Submodule.span K (Set.range b')
    have hb'_li : LinearIndependent K b' :=
      b.linearIndependent.comp _ (fun _ _ h ↦ Fin.castSucc_inj.mp h)
    let bU : Module.Basis (Fin m) K U :=
      (Module.Basis.span hb'_li).map (LinearEquiv.ofEq _ _ rfl)
    have hbU_mem : ∀ i : Fin m, bU i ∈ (E.subspace U).lattice := fun i ↦ by
      rw [E.mem_subspace_lattice U (bU i)]
      simpa [bU, b'] using hb i.castSucc
    have hcov_U := covolume_le_prod_placeNorm_of_basis m (E.subspace U) bU hbU_mem
    have hU_prod : ∏ i : Fin m, ∏ w : InfinitePlace K, (E.subspace U).placeNorm w (bU i) ^ w.mult =
        ∏ i : Fin m, ∏ w : InfinitePlace K, E.placeNorm w (b i.castSucc) ^ w.mult := by
      refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun w _ ↦ ?_
      rw [E.placeNorm_subspace U w (bU i)]
      simp [bU, b']
    rw [hU_prod] at hcov_U
    let q0 : V ⧸ U := U.mkQ (b (Fin.last m))
    have hq0_ne : q0 ≠ 0 := by
      intro h0
      have hmem : b (Fin.last m) ∈ U := (Submodule.Quotient.mk_eq_zero U).mp h0
      exact b.linearIndependent.notMem_span_image
        (by simp : Fin.last m ∉ Set.univ \ {Fin.last m}) (by
        have him : b '' (Set.univ \ {Fin.last m}) = Set.range b' := by
          ext x; simp only [Set.mem_image, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff,
            true_and, Set.mem_range, b']
          constructor
          · rintro ⟨i, hi, rfl⟩
            refine ⟨⟨i.1, ?_⟩, rfl⟩
            have hi_lt : i.1 < m + 1 := i.2
            have hi_ne : i.1 ≠ m := fun h ↦ hi (Fin.ext h)
            omega
          · rintro ⟨j, rfl⟩
            exact ⟨j.castSucc, Fin.castSucc_ne_last j, rfl⟩
        rwa [him])
    have hQ_rk : (E.quotient U).rank = 1 := by
      have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
      have hadd := Submodule.finrank_quotient_add_finrank U
      have hV : Module.finrank K V = m + 1 := by
        rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
      have hU_rk : Module.finrank K U = m := by
        rw [Module.finrank_eq_card_basis bU, Fintype.card_fin]
      rw [rank_def]; omega
    let fQ : K →ₗ[K] (V ⧸ U) := LinearMap.toSpanSingleton K (V ⧸ U) q0
    have hfQ_inj : Function.Injective fQ :=
      LinearMap.ker_eq_bot.mp (LinearMap.ker_toSpanSingleton K hq0_ne)
    have hfQ_bij : Function.Bijective fQ := by
      have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
      refine ⟨hfQ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp hfQ_inj⟩
      rw [Module.finrank_self, ← (E.quotient U).rank_def, hQ_rk]
    let eQ : K ≃ₗ[K] (V ⧸ U) := LinearEquiv.ofBijective fQ hfQ_bij
    let EQ' : HermitianLattice K K := (E.quotient U).comapEquiv eQ
    let rQ : InfinitePlace K → ℝ := fun w ↦ (E.quotient U).placeNorm w q0
    have hrQ : ∀ w : InfinitePlace K, 0 < rQ w := fun w ↦
      lt_of_le_of_ne ((E.quotient U).placeNorm_nonneg w q0)
        (Ne.symm (((E.quotient U).placeNorm_eq_zero_iff w q0).ne.mpr hq0_ne))
    let E₀ : HermitianLattice K K := (HermitianLattice.trivial K).scaleMetric rQ hrQ
    have hm_Q : E₀.metric = EQ'.metric := by
      apply HermitianMetric.ext <;> funext w
      · apply innerProductSpaceCore_ext
        have h0 : (E₀.metric.realCore w).inner ((1 : ScalarLift _) ⊗ₜ[K] (1 : K))
            ((1 : ScalarLift _) ⊗ₜ[K] (1 : K)) = rQ w.1 ^ 2 := by
          rw [scaleMetric_metric, HermitianMetric.scale_realCore_inner, trivial_def,
            ofArakelovDivisor_metric, HermitianMetric.ofArakelovDivisor_realCore_inner]
          simp [ScalarLift.val_one]
        have he1 : eQ 1 = q0 := by change fQ 1 = q0; simp [fQ]
        have h' : (EQ'.metric.realCore w).inner ((1 : ScalarLift _) ⊗ₜ[K] (1 : K))
            ((1 : ScalarLift _) ⊗ₜ[K] (1 : K)) = rQ w.1 ^ 2 := by
          have hpn : EQ'.placeNorm w.1 1 = rQ w.1 := by
            dsimp only [EQ', rQ]; rw [placeNorm_comapEquiv, he1]
          rw [← hpn, EQ'.placeNorm_of_isReal w.2, norm_sq_eq_re_inner (𝕜 := ℝ),
            RCLike.re_to_real, ArchRealFiber.inner_of_eq]
        intro x y
        let e1 : PlaceFiber (w.1.embedding_of_isReal w.2) K := (1 : ScalarLift _) ⊗ₜ[K] (1 : K)
        have hx : x = placeFiberSelf _ x • e1 :=
          (placeFiberSelf _).injective (by simp [e1, ScalarLift.val_one])
        have hy : y = placeFiberSelf _ y • e1 :=
          (placeFiberSelf _).injective (by simp [e1, ScalarLift.val_one])
        conv_lhs => rw [hx, hy]
        conv_rhs => rw [hx, hy]
        rw [(E₀.metric.realCore w).smul_left, ← (E₀.metric.realCore w).conj_inner_symm,
          (E₀.metric.realCore w).smul_left, ← (E₀.metric.realCore w).conj_inner_symm,
          (EQ'.metric.realCore w).smul_left, ← (EQ'.metric.realCore w).conj_inner_symm,
          (EQ'.metric.realCore w).smul_left, ← (EQ'.metric.realCore w).conj_inner_symm, h0, h']
      · apply innerProductSpaceCore_ext
        have h0 : (E₀.metric.complexCore w).inner ((1 : ScalarLift _) ⊗ₜ[K] (1 : K))
            ((1 : ScalarLift _) ⊗ₜ[K] (1 : K)) = ((rQ w.1 ^ 2 : ℝ) : ℂ) := by
          rw [scaleMetric_metric, HermitianMetric.scale_complexCore_inner, trivial_def,
            ofArakelovDivisor_metric, HermitianMetric.ofArakelovDivisor_complexCore_inner]
          simp [ScalarLift.val_one]
        have he1 : eQ 1 = q0 := by change fQ 1 = q0; simp [fQ]
        have h' : (EQ'.metric.complexCore w).inner ((1 : ScalarLift _) ⊗ₜ[K] (1 : K))
            ((1 : ScalarLift _) ⊗ₜ[K] (1 : K)) = ((rQ w.1 ^ 2 : ℝ) : ℂ) := by
          have hpn : EQ'.placeNorm w.1 1 = rQ w.1 := by
            dsimp only [EQ', rQ]; rw [placeNorm_comapEquiv, he1]
          have hre : RCLike.re ((EQ'.metric.complexCore w).inner ((1 : ScalarLift _) ⊗ₜ[K] (1 : K))
              ((1 : ScalarLift _) ⊗ₜ[K] (1 : K))) = rQ w.1 ^ 2 := by
            rw [← hpn, EQ'.placeNorm_of_isComplex w.2, norm_sq_eq_re_inner (𝕜 := ℂ),
              ArchComplexFiber.inner_of_eq]
          have him : ((EQ'.metric.complexCore w).inner ((1 : ScalarLift _) ⊗ₜ[K] (1 : K))
              ((1 : ScalarLift _) ⊗ₜ[K] (1 : K))).im = 0 :=
            Complex.conj_eq_iff_im.mp ((EQ'.metric.complexCore w).conj_inner_symm _ _)
          exact Complex.ext hre him
        intro x y
        let e1 : PlaceFiber w.1.embedding K := (1 : ScalarLift _) ⊗ₜ[K] (1 : K)
        have hx : x = placeFiberSelf _ x • e1 :=
          (placeFiberSelf _).injective (by simp [e1, ScalarLift.val_one])
        have hy : y = placeFiberSelf _ y • e1 :=
          (placeFiberSelf _).injective (by simp [e1, ScalarLift.val_one])
        conv_lhs => rw [hx, hy]
        conv_rhs => rw [hx, hy]
        rw [(E₀.metric.complexCore w).smul_left, ← (E₀.metric.complexCore w).conj_inner_symm,
          (E₀.metric.complexCore w).smul_left, ← (E₀.metric.complexCore w).conj_inner_symm,
          (EQ'.metric.complexCore w).smul_left, ← (EQ'.metric.complexCore w).conj_inner_symm,
          (EQ'.metric.complexCore w).smul_left, ← (EQ'.metric.complexCore w).conj_inner_symm, h0,
            h']
    have hle_Q : E₀.lattice ≤ EQ'.lattice := by
      intro a ha
      have ha1 : a ∈ (1 : FractionalIdeal (𝓞 K)⁰ K) := by
        simpa [E₀, scaleMetric_lattice, trivial_def, ofArakelovDivisor_lattice,
          ArakelovDivisor.fractionalIdeal_zero] using ha
      obtain ⟨c, rfl⟩ := (FractionalIdeal.mem_one_iff (𝓞 K)⁰).mp ha1
      dsimp only [EQ']
      have he1 : eQ 1 = q0 := by change fQ 1 = q0; simp [fQ]
      rw [comapEquiv_lattice, Submodule.mem_comap, LinearMap.coe_restrictScalars,
        LinearEquiv.coe_coe, ← mul_one (algebraMap (𝓞 K) K c), ← smul_eq_mul, map_smul, he1,
        algebraMap_smul]
      exact (E.quotient U).lattice.smul_mem c ((E.mem_quotient_lattice U q0).mpr
        ⟨b (Fin.last m), hb (Fin.last m), rfl⟩)
    have hcov_EQ : (E.quotient U).covolume ≤ E₀.covolume := by
      rw [← covolume_comapEquiv (E.quotient U) eQ]
      change EQ'.covolume ≤ E₀.covolume
      have hrel := covolume_of_lattice_le hm_Q hle_Q
      have hpos : (1 : ℝ) ≤ Nat.card (EQ'.lattice ⧸ E₀.lattice.submoduleOf EQ'.lattice) := by
        exact_mod_cast natCard_quotient_pos_of_lattice_le hm_Q hle_Q
      have hmul : 1 * EQ'.covolume ≤ E₀.covolume := by
        rw [hrel]
        exact mul_le_mul_of_nonneg_right hpos EQ'.covolume_pos.le
      linarith
    have hcov_E0 : E₀.covolume =
        Real.sqrt |(NumberField.discr K : ℝ)| *
          ∏ w : InfinitePlace K, rQ w ^ w.mult := by
      dsimp only [E₀]
      rw [covolume_scaleMetric, covolume_trivial,
        show (HermitianLattice.trivial K).rank = 1 by rw [rank_def, Module.finrank_self]]
      simp_rw [mul_one]
      rw [mul_comm]
    have hq0_le : ∀ w : InfinitePlace K, rQ w ≤ E.placeNorm w (b (Fin.last m)) := fun w ↦
      E.placeNorm_quotient_le U w (b (Fin.last m))
    have hcov_Q_le : (E.quotient U).covolume ≤
        Real.sqrt |(NumberField.discr K : ℝ)| *
          ∏ w : InfinitePlace K, E.placeNorm w (b (Fin.last m)) ^ w.mult := by
      refine hcov_EQ.trans (hcov_E0.le.trans ?_)
      refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun w _ ↦ pow_nonneg (hrQ w).le _)
        fun w _ ↦ pow_le_pow_left₀ (hrQ w).le (hq0_le w) _) (Real.sqrt_nonneg _)
    calc E.covolume = (E.subspace U).covolume * (E.quotient U).covolume := E.covolume_exact U
      _ ≤ (Real.sqrt |(NumberField.discr K : ℝ)| ^ m *
            ∏ i : Fin m, ∏ w : InfinitePlace K, E.placeNorm w (b i.castSucc) ^ w.mult) *
          (Real.sqrt |(NumberField.discr K : ℝ)| *
            ∏ w : InfinitePlace K, E.placeNorm w (b (Fin.last m)) ^ w.mult) :=
          mul_le_mul hcov_U hcov_Q_le (E.quotient U).covolume_pos.le
            (mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) m)
              (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ pow_nonneg
                (E.placeNorm_nonneg _ _) _))
      _ = Real.sqrt |(NumberField.discr K : ℝ)| ^ (m + 1) *
            ∏ i : Fin (m + 1), ∏ w : InfinitePlace K, E.placeNorm w (b i) ^ w.mult := by
          rw [pow_succ, Fin.prod_univ_castSucc]; ring

end HadamardAndKernelSiegel

section StandardLattice

private lemma placeFiber_subsingleton_of_subsingleton {K 𝕜 V : Type*} [Field K] [NumberField K]
    [RCLike 𝕜] [AddCommGroup V] [Module K V] [Subsingleton V] (φ : K →+* 𝕜) :
    Subsingleton (PlaceFiber φ V) := by
  refine ⟨fun x y ↦ ?_⟩
  have hz : ∀ z : PlaceFiber φ V, z = 0 := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul a v => rw [Subsingleton.elim v 0, TensorProduct.tmul_zero]
    | add _ _ hx hy => rw [hx, hy, add_zero]
  rw [hz x, hz y]

/-- The standard rank-`n` adelic Hermitian lattice $\overline{\mathcal{O}}_K^{\oplus n}$ on
`Fin n → K`. -/
noncomputable def standardLattice (K : Type*) [Field K] [NumberField K] :
    (n : ℕ) → HermitianLattice K (Fin n → K)
  | 0 =>
    { lattice := ⊥
      isLattice :=
        { toIsLattice := Submodule.IsLattice.of_fg K ⟨∅, by simp⟩
          span_eq_top := by
            apply eq_top_iff.mpr; intro x _; simp [Subsingleton.elim x 0] }
      metric :=
        { realCore := fun w ↦
            { inner := fun _ _ ↦ 0
              conj_inner_symm := fun _ _ ↦ by simp
              re_inner_nonneg := fun _ ↦ le_rfl
              add_left := fun _ _ _ ↦ by simp
              smul_left := fun _ _ _ ↦ by simp
              definite := fun x _ ↦ by
                have _ := placeFiber_subsingleton_of_subsingleton
                  (V := Fin 0 → K) (w.1.embedding_of_isReal w.2)
                exact Subsingleton.elim _ _ }
          complexCore := fun w ↦
            { inner := fun _ _ ↦ 0
              conj_inner_symm := fun _ _ ↦ by simp
              re_inner_nonneg := fun _ ↦ le_rfl
              add_left := fun _ _ _ ↦ by simp
              smul_left := fun _ _ _ ↦ by simp
              definite := fun x _ ↦ by
                have _ := placeFiber_subsingleton_of_subsingleton
                  (V := Fin 0 → K) w.1.embedding
                exact Subsingleton.elim _ _ } } }
  | n + 1 =>
    ((HermitianLattice.trivial K).orthSum (standardLattice K n)).comapEquiv
      { toFun := fun x ↦ (x 0, fun i : Fin n ↦ x i.succ)
        invFun := fun p ↦ Fin.cons p.1 p.2
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun x ↦ by
          ext i
          induction i using Fin.cases with
          | zero => rfl
          | succ j => rfl
        right_inv := fun ⟨_, _⟩ ↦ by ext <;> simp }

private lemma standardLattice_zero_lattice (K : Type*) [Field K] [NumberField K] :
    (standardLattice K 0).lattice = ⊥ := rfl

private lemma standardLattice_succ_eq (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    standardLattice K (n + 1) =
      ((HermitianLattice.trivial K).orthSum (standardLattice K n)).comapEquiv
        { toFun := fun x ↦ (x 0, fun i : Fin n ↦ x i.succ)
          invFun := fun p ↦ Fin.cons p.1 p.2
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          left_inv := fun x ↦ by
            ext i
            induction i using Fin.cases with
            | zero => rfl
            | succ j => rfl
          right_inv := fun ⟨_, _⟩ ↦ by ext <;> simp } := rfl

/-- Coordinatewise `𝓞 K`-membership in `standardLattice K n`. -/
lemma mem_standardLattice_lattice (K : Type*) [Field K] [NumberField K] :
    ∀ (n : ℕ) (x : Fin n → K),
      x ∈ (standardLattice K n).lattice ↔ ∀ j : Fin n, ∃ a : 𝓞 K, algebraMap (𝓞 K) K a = x j
  | 0, x => by
    have : x = 0 := Subsingleton.elim _ _
    subst this
    rw [standardLattice_zero_lattice]
    simp
  | n + 1, x => by
    rw [standardLattice_succ_eq, comapEquiv_lattice, Submodule.mem_comap,
      LinearMap.coe_restrictScalars, LinearEquiv.coe_coe]
    change (x 0, fun i : Fin n ↦ x i.succ) ∈
      ((HermitianLattice.trivial K).orthSum (standardLattice K n)).lattice ↔ _
    rw [orthSum_lattice, Submodule.mem_prod, trivial_def, ofArakelovDivisor_lattice,
      ArakelovDivisor.fractionalIdeal_zero, Units.val_one, FractionalIdeal.mem_coeToSubmodule,
      FractionalIdeal.mem_one_iff, mem_standardLattice_lattice K n]
    constructor
    · rintro ⟨⟨a0, ha0⟩, hrest⟩ j
      induction j using Fin.cases with
      | zero => exact ⟨a0, ha0⟩
      | succ i => exact hrest i
    · intro hx
      exact ⟨hx 0, fun i ↦ hx i.succ⟩

/-- Placewise norm squared of `standardLattice K n` as sum of coordinate norms squared. -/
@[simp]
lemma placeNorm_standardLattice_sq (K : Type*) [Field K] [NumberField K] :
    ∀ (n : ℕ) (w : InfinitePlace K) (x : Fin n → K),
      (standardLattice K n).placeNorm w x ^ 2 = ∑ j : Fin n, w (x j) ^ 2
  | 0, w, x => by
    have : x = 0 := Subsingleton.elim _ _
    subst this
    simp
  | n + 1, w, x => by
    rw [standardLattice_succ_eq, placeNorm_comapEquiv]
    change ((HermitianLattice.trivial K).orthSum (standardLattice K n)).placeNorm w
        (x 0, fun i : Fin n ↦ x i.succ) ^ 2 = _
    rw [placeNorm_orthSum_sq, trivial_def, placeNorm_ofArakelovDivisor,
      ArakelovDivisor.zero_archNormAt, placeNorm_standardLattice_sq K n, Fin.sum_univ_succ]

/-- Canonical covolume of `standardLattice K n` equals `√|Δ_K| ^ n`. -/
@[simp]
lemma covolume_standardLattice (K : Type*) [Field K] [NumberField K] :
    ∀ (n : ℕ), (standardLattice K n).covolume = Real.sqrt |(NumberField.discr K : ℝ)| ^ n
  | 0 => by
    rw [pow_zero]
    exact (standardLattice K 0).covolume_of_rank_zero (by rw [rank_def, Module.finrank_fin_fun])
  | n + 1 => by
    rw [standardLattice_succ_eq, covolume_comapEquiv, covolume_orthSum, covolume_trivial,
      covolume_standardLattice K n, pow_succ']

/-- Standard Euclidean inner product formula on real-place fibers of `standardLattice K n`. -/
@[simp]
lemma standardLattice_realCore_inner (K : Type*) [Field K] [NumberField K] :
    ∀ (n : ℕ) (w : {w : InfinitePlace K // w.IsReal})
      (x y : PlaceFiber (w.1.embedding_of_isReal w.2) (Fin n → K)),
      ((standardLattice K n).metric.realCore w).inner x y =
        ∑ j : Fin n, placeFiberPi (w.1.embedding_of_isReal w.2) x j *
          placeFiberPi (w.1.embedding_of_isReal w.2) y j
  | 0, w, x, y => by
    have _ := placeFiber_subsingleton_of_subsingleton (V := Fin 0 → K)
      (w.1.embedding_of_isReal w.2)
    rw [Subsingleton.elim x 0, Subsingleton.elim y 0]
    have hz : ((standardLattice K 0).metric.realCore w).inner 0 0 = 0 := by
      have h0 := ((standardLattice K 0).metric.realCore w).smul_left 0 0 0
      simpa using h0
    simp [hz]
  | n + 1, w, x, y => by
    let φ := w.1.embedding_of_isReal w.2
    let _ : NormedAddCommGroup (PlaceFiber φ (Fin (n + 1) → K)) :=
      ((standardLattice K (n + 1)).metric.realCore w).toNormedAddCommGroup
    let _ : InnerProductSpace ℝ (PlaceFiber φ (Fin (n + 1) → K)) :=
      InnerProductSpace.ofCore ((standardLattice K (n + 1)).metric.realCore w).toCore
    change inner ℝ x y = _
    induction x using TensorProduct.inductionOn with
    | tmul a f =>
      induction y using TensorProduct.inductionOn with
      | tmul b g =>
        have hstep : inner ℝ (a ⊗ₜ[K] f) (b ⊗ₜ[K] g) =
            ((HermitianLattice.trivial K).metric.realCore w).inner
              (a ⊗ₜ[K] f 0) (b ⊗ₜ[K] g 0) +
            ((standardLattice K n).metric.realCore w).inner
              (a ⊗ₜ[K] fun i : Fin n ↦ f i.succ) (b ⊗ₜ[K] fun i : Fin n ↦ g i.succ) := by
          change ((standardLattice K (n + 1)).metric.realCore w).inner (a ⊗ₜ[K] f) (b ⊗ₜ[K] g) = _
          rw [standardLattice_succ_eq, comapEquiv_metric,
            HermitianMetric.comapLinearEquiv_realCore_inner, placeFiberEquiv_tmul,
            placeFiberEquiv_tmul, orthSum_metric, HermitianMetric.orthSum_realCore_inner,
            placeFiberProd_tmul, placeFiberProd_tmul]
          rfl
        rw [hstep, trivial_def, ofArakelovDivisor_metric,
          HermitianMetric.ofArakelovDivisor_realCore_inner, ArakelovDivisor.zero_infPart,
          Pi.zero_apply, neg_zero, Real.exp_zero, one_pow, one_mul, RCLike.inner_apply,
          starRingEnd_apply, star_trivial, placeFiberSelf_tmul, placeFiberSelf_tmul,
          standardLattice_realCore_inner K n w, Fin.sum_univ_succ]
        simp_rw [placeFiberPi_tmul]
        ring
      | add y₁ y₂ hy₁ hy₂ =>
        rw [inner_add_right, map_add, hy₁, hy₂]
        simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    | add x₁ x₂ hx₁ hx₂ =>
      rw [inner_add_left, map_add, hx₁, hx₂]
      simp_rw [Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Standard Hermitian inner product formula on complex-place fibers of `standardLattice K n`. -/
@[simp]
lemma standardLattice_complexCore_inner (K : Type*) [Field K] [NumberField K] :
    ∀ (n : ℕ) (w : {w : InfinitePlace K // w.IsComplex})
      (x y : PlaceFiber w.1.embedding (Fin n → K)),
      ((standardLattice K n).metric.complexCore w).inner x y =
        ∑ j : Fin n, star (placeFiberPi w.1.embedding x j) *
          placeFiberPi w.1.embedding y j
  | 0, w, x, y => by
    have _ := placeFiber_subsingleton_of_subsingleton (V := Fin 0 → K) w.1.embedding
    rw [Subsingleton.elim x 0, Subsingleton.elim y 0]
    have hz : ((standardLattice K 0).metric.complexCore w).inner 0 0 = 0 := by
      have h0 := ((standardLattice K 0).metric.complexCore w).smul_left 0 0 0
      simpa using h0
    simp [hz]
  | n + 1, w, x, y => by
    let φ := w.1.embedding
    let _ : NormedAddCommGroup (PlaceFiber φ (Fin (n + 1) → K)) :=
      ((standardLattice K (n + 1)).metric.complexCore w).toNormedAddCommGroup
    let _ : InnerProductSpace ℂ (PlaceFiber φ (Fin (n + 1) → K)) :=
      InnerProductSpace.ofCore ((standardLattice K (n + 1)).metric.complexCore w).toCore
    change inner ℂ x y = _
    induction x using TensorProduct.inductionOn with
    | tmul a f =>
      induction y using TensorProduct.inductionOn with
      | tmul b g =>
        have hstep : inner ℂ (a ⊗ₜ[K] f) (b ⊗ₜ[K] g) =
            ((HermitianLattice.trivial K).metric.complexCore w).inner
              (a ⊗ₜ[K] f 0) (b ⊗ₜ[K] g 0) +
            ((standardLattice K n).metric.complexCore w).inner
              (a ⊗ₜ[K] fun i : Fin n ↦ f i.succ) (b ⊗ₜ[K] fun i : Fin n ↦ g i.succ) := by
          change ((standardLattice K (n + 1)).metric.complexCore w).inner
            (a ⊗ₜ[K] f) (b ⊗ₜ[K] g) = _
          rw [standardLattice_succ_eq, comapEquiv_metric,
            HermitianMetric.comapLinearEquiv_complexCore_inner, placeFiberEquiv_tmul,
            placeFiberEquiv_tmul, orthSum_metric, HermitianMetric.orthSum_complexCore_inner,
            placeFiberProd_tmul, placeFiberProd_tmul]
          rfl
        rw [hstep, trivial_def, ofArakelovDivisor_metric,
          HermitianMetric.ofArakelovDivisor_complexCore_inner, ArakelovDivisor.zero_infPart,
          Pi.zero_apply, neg_zero, Real.exp_zero, one_pow, Complex.ofReal_one, one_mul,
          RCLike.inner_apply, placeFiberSelf_tmul, placeFiberSelf_tmul,
          standardLattice_complexCore_inner K n w, Fin.sum_univ_succ]
        simp_rw [placeFiberPi_tmul, RCLike.star_def, starRingEnd_apply]
        ring
      | add y₁ y₂ hy₁ hy₂ =>
        rw [inner_add_right, map_add, hy₁, hy₂]
        simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    | add x₁ x₂ hx₁ hx₂ =>
      rw [inner_add_left, map_add, hx₁, hx₂]
      simp_rw [Pi.add_apply, star_add, add_mul, Finset.sum_add_distrib]

/-- Non-degeneracy witness for `AdelicSiegelLemma`: `standardLattice ℚ 2` has rank `2`,
covolume `1`, and admits `2` linearly independent integral sections satisfying the polydisc Siegel
inequality. -/
private theorem exists_nondegenerate_adelic_siegel_witness :
    ∃ v : Fin 2 → (standardLattice ℚ 2).lattice,
      LinearIndependent ℚ (fun k ↦ (v k : Fin 2 → ℚ)) ∧
      ∏ k : Fin 2,
        (Finset.univ.sup' Finset.univ_nonempty
          (fun w : InfinitePlace ℚ ↦ (standardLattice ℚ 2).placeNorm w (v k : Fin 2 → ℚ))) ^
          Module.finrank ℚ ℚ ≤
        2 ^ (Module.finrank ℚ ℚ * 2) / polydiscVolumeFactor ℚ 2 *
          (standardLattice ℚ 2).covolume := by
  have hrk : (standardLattice ℚ 2).rank = 2 := by rw [rank_def, Module.finrank_fin_fun]
  obtain ⟨v, hv_li, hbd⟩ :=
    (standardLattice ℚ 2).exists_linearIndependent_smallSections_prod_supNorm_le
      (by rw [hrk]; omega)
  let e : Fin 2 ≃ Fin (standardLattice ℚ 2).rank := finCongr hrk.symm
  refine ⟨fun k ↦ v (e k), hv_li.comp e e.injective, ?_⟩
  have hprod :
      ∏ k : Fin 2,
        (Finset.univ.sup' Finset.univ_nonempty
          (fun w : InfinitePlace ℚ ↦ (standardLattice ℚ 2).placeNorm w (v (e k) : Fin 2 → ℚ))) ^
          Module.finrank ℚ ℚ =
      ∏ k : Fin (standardLattice ℚ 2).rank,
        (Finset.univ.sup' Finset.univ_nonempty
          (fun w : InfinitePlace ℚ ↦ (standardLattice ℚ 2).placeNorm w (v k : Fin 2 → ℚ))) ^
          Module.finrank ℚ ℚ :=
    Fintype.prod_equiv e _ _ fun _ ↦ rfl
  rw [hprod]
  refine hbd.trans_eq ?_
  rw [hrk]

end StandardLattice

end HermitianLattice

end PaperLib.AlgebraicGeometry.Hermitian
