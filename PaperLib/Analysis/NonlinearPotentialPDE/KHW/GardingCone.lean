/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.KHW.GardingHyperbolicity

import Mathlib.Analysis.MeanInequalities
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Gårding Cone Convexity, Concavity of $S_k^{1/k}$, Uniform Ellipticity, and Eigenvalue Bound

Consequences of Gårding hyperbolicity (`GardingHyperbolicity`) for the $k$-Hessian operator $S_k$
on real symmetric $N \times N$ matrices:

1. **Cone convexity, superadditivity, concavity, monotonicity, and uniform ellipticity**: strict
   negativity of roots on $\Gamma_k \times \Gamma_k$, additivity of $\Gamma_k$ and
   $\overline{\Gamma}_k$, superadditivity and concavity of $S_k^{1/k}$, linearized concavity
   $S_k(B)^{1/k} - S_k(A)^{1/k} \le \frac{1}{k} S_k(A)^{1/k - 1}\mathrm{tr}(T_{k-1}(A)(B - A))$,
   Gårding's mixed inequality, monotonicity under positive semidefinite perturbations, and uniform
   ellipticity of $T_m$ on compact subsets of $\Gamma_k$.
2. **Eigenvalue determinant bound**: for $1 \le k \le N$, $H \succeq 0$, $A > 0$ with
   $H - A I \notin \Gamma_k$, $\det H \le ((2^N + 2) A)^{N - k + 1} S_{k - 1}(H)$.

## Main declarations

* `TauCeti.PDE.linePolyR_roots_neg_of_isStrictKAdmissible`,
  `TauCeti.PDE.rpow_elemSymmMatrix_add_ge_and_pos`,
  `TauCeti.PDE.isStrictKAdmissibleMatrix_add`, `TauCeti.PDE.isStrictKAdmissibleMatrix_smul`,
  `TauCeti.PDE.isKAdmissibleMatrix_add`, `TauCeti.PDE.isKAdmissibleMatrix_smul`,
  `TauCeti.PDE.rpow_elemSymmMatrix_add_ge`, `TauCeti.PDE.concaveOn_rpow_elemSymmMatrix`,
  `TauCeti.PDE.rpow_elemSymmMatrix_sub_le_linear`, `TauCeti.PDE.rpow_elemSymmMatrix_le_linear`,
  `TauCeti.PDE.kw_isKAdm_of_posSemidef`,
  `TauCeti.PDE.elemSymmMatrix_le_add_posSemidef`,
  `TauCeti.PDE.trace_mul_nonneg_of_posSemidef`,
  `TauCeti.PDE.exists_uniform_ellipticity_newtonTensor_on_compact`,
  `TauCeti.PDE.det_le_pow_mul_elemSymmMatrix_pred`.

## Source correspondence

* L. Gårding (1959), J. Math. Mech. 8, 957–965;
  D. A. Labutin (2002), Duke Math. J. 111, 1–49;
  N. C. Phuc & I. E. Verbitsky (2008), Ann. of Math. 168, 859–914.
-/

noncomputable section

open Filter Matrix Polynomial Set
open scoped Matrix Matrix.Norms.Operator Topology

namespace TauCeti.PDE

/-! ### 1. Cone Convexity, Superadditivity, Concavity, Monotonicity, and Uniform Ellipticity -/

section ConeAndConcavity

variable {N : ℕ}

private lemma multiset_prod_le_prod' {ι : Type*} (m : Multiset ι) (f g : ι → ℝ)
    (hf : ∀ a ∈ m, 0 ≤ f a) (hfg : ∀ a ∈ m, f a ≤ g a) :
    (m.map f).prod ≤ (m.map g).prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    have ha0 : 0 ≤ f a := hf a (Multiset.mem_cons_self a m)
    have hag : f a ≤ g a := hfg a (Multiset.mem_cons_self a m)
    have hm0 : 0 ≤ (m.map f).prod := Multiset.prod_nonneg fun x hx ↦ by
      rcases Multiset.mem_map.mp hx with ⟨b, hb, rfl⟩
      exact hf b (Multiset.mem_cons_of_mem hb)
    have hmle : (m.map f).prod ≤ (m.map g).prod :=
      ih (fun b hb ↦ hf b (Multiset.mem_cons_of_mem hb))
        (fun b hb ↦ hfg b (Multiset.mem_cons_of_mem hb))
    exact mul_le_mul hag hmle hm0 (ha0.trans hag)

private lemma finset_prod_rpow_eq {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- For $1 \le k \le N$ and $A, B \in \Gamma_k$, every root of $t \mapsto S_k(t A + B)$ is
strictly negative. -/
public theorem linePolyR_roots_neg_of_isStrictKAdmissible {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {A B : Matrix (Fin N) (Fin N) ℝ} (hA : IsStrictKAdmKW k A)
    (hB : IsStrictKAdmKW k B) :
    ∀ r ∈ (linePolyR k A B).roots, r < 0 := by
  have hA' := (isStrictKAdmKW_iff k A).mp hA
  have hB' := (isStrictKAdmKW_iff k B).mp hB
  have hSA_pos : 0 < elemSymmMatrix k A := hA'.2 k hk1 le_rfl
  have hSA_ne : elemSymmMatrixR k A ≠ 0 := by
    rw [elemSymmMatrixR_real]; exact hSA_pos.ne'
  let P : ℝ → ℝ[X] := fun s ↦ linePolyR k A (B + s • 1)
  have hP_eval : ∀ (s t : ℝ), (P s).eval t = elemSymmMatrix k (t • A + B + s • 1) := fun s t ↦ by
    simp only [P, eval_linePolyR, elemSymmMatrixR_real, add_assoc]
  have hP_deg : ∀ s : ℝ, (P s).natDegree = k := fun s ↦ natDegree_linePolyR_eq hSA_ne
  have hP_lead : ∀ s : ℝ, (P s).leadingCoeff = elemSymmMatrix k A := fun s ↦ by
    rw [leadingCoeff_linePolyR hSA_ne, elemSymmMatrixR_real]
  have hP_splits : ∀ s : ℝ, (P s).Splits := fun s ↦ by
    have hBs : (B + s • 1).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, star_trivial,
        Matrix.conjTranspose_one, hB'.1]
    exact splits_linePoly_of_isStrictKAdmissible hk1 hkN hA hBs
  have hP_cont : Continuous fun p : ℝ × ℝ ↦ (P p.1).eval p.2 := by
    have heq : (fun p : ℝ × ℝ ↦ (P p.1).eval p.2) =
        fun p ↦ elemSymmMatrix k (p.2 • A + B + p.1 • 1) :=
      funext fun p ↦ hP_eval p.1 p.2
    rw [heq]
    refine (contDiff_elemSymmMatrix (r := (0 : WithTop ℕ∞)) k).continuous.comp ?_
    exact ((continuous_snd.smul continuous_const).add continuous_const).add
      (continuous_fst.smul continuous_const)
  have hno_zero : ∀ {s : ℝ}, 0 ≤ s → 0 < (P s).eval 0 := by
    intro s hs
    rw [hP_eval, zero_smul, zero_add]
    rcases eq_or_lt_of_le hs with rfl | hspos
    · rw [zero_smul, add_zero]; exact hB'.2 k hk1 le_rfl
    · exact ((isStrictKAdmKW_iff k _).mp
        (isStrictKAdmissibleMatrix_add_smul_one hkN hB.isKAdmissibleMatrix hspos)).2 k hk1 le_rfl
  have hlarge_S : ∃ S : ℝ, 0 < S ∧ ∀ s : ℝ, S ≤ s → ∀ t : ℝ, 0 ≤ t → 0 < (P s).eval t := by
    let F : ℝ × ℝ → ℝ := fun p ↦ elemSymmMatrix k (p.1 • A + (1 - p.1) • 1 + p.2 • B)
    have hF_cont : Continuous F := by
      refine (contDiff_elemSymmMatrix (r := (0 : WithTop ℕ∞)) k).continuous.comp ?_
      exact ((continuous_fst.smul continuous_const).add
        ((continuous_const.sub continuous_fst).smul continuous_const)).add
        (continuous_snd.smul continuous_const)
    have hF_pos : ∀ θ ∈ Set.Icc (0 : ℝ) 1, 0 < F (θ, 0) := fun θ hθ ↦ by
      simp only [F, zero_smul, add_zero]
      rcases eq_or_lt_of_le hθ.1 with rfl | hθpos
      · simp [Nat.choose_pos hkN]
      · rcases eq_or_lt_of_le hθ.2 with rfl | hθlt
        · simpa using hSA_pos
        · have hmat : θ • A + (1 - θ) • (1 : Matrix (Fin N) (Fin N) ℝ) =
              θ • (A + ((1 - θ) / θ) • 1) := by
            rw [smul_add, smul_smul, mul_div_cancel₀ _ hθpos.ne']
          rw [hmat, kw_elemSymm_smul]
          refine mul_pos (pow_pos hθpos k) ?_
          exact ((isStrictKAdmKW_iff k _).mp
            (isStrictKAdmissibleMatrix_add_smul_one hkN hA.isKAdmissibleMatrix
              (div_pos (sub_pos.mpr hθlt) hθpos))).2 k hk1 le_rfl
    have hnbhd : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∃ (U : Set ℝ) (δ : ℝ),
        IsOpen U ∧ θ ∈ U ∧ 0 < δ ∧ ∀ θ' ∈ U, ∀ u ∈ Metric.ball (0 : ℝ) δ, 0 < F (θ', u) := by
      intro θ hθ
      have hev : ∀ᶠ x in 𝓝 (θ, (0 : ℝ)), 0 < F x :=
        hF_cont.continuousAt.eventually (Ioi_mem_nhds (hF_pos θ hθ))
      rw [nhds_prod_eq, Filter.eventually_prod_iff] at hev
      rcases hev with ⟨P', hP', Q', hQ', hPQ⟩
      rcases mem_nhds_iff.mp hP' with ⟨U, hUP, hUo, hθU⟩
      rcases Metric.mem_nhds_iff.mp hQ' with ⟨δ, hδ, hball⟩
      exact ⟨U, δ, hUo, hθU, hδ, fun θ' hθ' u hu ↦ hPQ (hUP hθ') (hball hu)⟩
    choose U δ hUo hθU hδ hFU using hnbhd
    let U' : ℝ → Set ℝ := fun θ ↦ if hθ : θ ∈ Set.Icc (0 : ℝ) 1 then U θ hθ else ∅
    have hU'o : ∀ θ ∈ Set.Icc (0 : ℝ) 1, IsOpen (U' θ) := fun θ hθ ↦ by
      simp only [U', hθ, dite_true]; exact hUo θ hθ
    have hU'cov : Set.Icc (0 : ℝ) 1 ⊆ ⋃ θ ∈ Set.Icc (0 : ℝ) 1, U' θ := fun θ hθ ↦
      Set.mem_biUnion hθ (by simp only [U', hθ, dite_true]; exact hθU θ hθ)
    rcases isCompact_Icc.elim_finite_subcover_image hU'o hU'cov with ⟨fs_s, hfs_s, hfs_fin, hcover⟩
    let fs : Finset ℝ := hfs_fin.toFinset
    have hfs : ∀ θ ∈ fs, θ ∈ Set.Icc (0 : ℝ) 1 := fun θ hθ ↦ hfs_s (hfs_fin.mem_toFinset.mp hθ)
    have hfs_ne : fs.Nonempty := by
      rcases fs.eq_empty_or_nonempty with hempty | hne
      · exfalso
        have hmem := hcover (Set.left_mem_Icc.mpr zero_le_one)
        rw [Set.mem_iUnion₂] at hmem
        rcases hmem with ⟨θ₀, hθ₀s, _⟩
        have hθ₀fs : θ₀ ∈ fs := hfs_fin.mem_toFinset.mpr hθ₀s
        rw [hempty] at hθ₀fs
        exact Finset.notMem_empty _ hθ₀fs
      · exact hne
    set δ₀ : ℝ := fs.inf' hfs_ne fun θ ↦ if hθ : θ ∈ Set.Icc (0 : ℝ) 1 then δ θ hθ else 1
    have hδ₀_pos : 0 < δ₀ := by
      rw [Finset.lt_inf'_iff]
      intro θ hθ
      simp only [hfs θ hθ, dite_true]
      exact hδ θ (hfs θ hθ)
    refine ⟨δ₀⁻¹ + 1, by positivity, fun s hs t ht ↦ ?_⟩
    have hs_pos : 0 < s := by linarith [inv_pos.mpr hδ₀_pos]
    have hts_pos : 0 < t + s := by linarith
    set θ : ℝ := t / (t + s)
    have hθ_mem : θ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg ht hts_pos.le, (div_le_one hts_pos).mpr (by linarith)⟩
    have h1θ : 1 - θ = s / (t + s) := by dsimp only [θ]; field_simp [hts_pos.ne']; ring
    have hu_mem : (t + s)⁻¹ ∈ Metric.ball (0 : ℝ) δ₀ := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hts_pos)]
      have h1 : (t + s)⁻¹ ≤ s⁻¹ := inv_anti₀ hs_pos (by linarith)
      have h2 : s⁻¹ < δ₀ := by rw [inv_lt_comm₀ hs_pos hδ₀_pos]; linarith
      linarith
    have hFpos : 0 < F (θ, (t + s)⁻¹) := by
      have hmem := hcover hθ_mem
      rw [Set.mem_iUnion₂] at hmem
      rcases hmem with ⟨θ₀, hθ₀s, hθU₀⟩
      have hθ₀fs : θ₀ ∈ fs := hfs_fin.mem_toFinset.mpr hθ₀s
      simp only [U', hfs_s hθ₀s, dite_true] at hθU₀
      have hle : δ₀ ≤ δ θ₀ (hfs_s hθ₀s) := by
        have h1 := Finset.inf'_le
          (f := fun θ ↦ if hθ : θ ∈ Set.Icc (0 : ℝ) 1 then δ θ hθ else 1) hθ₀fs
        simp only [hfs_s hθ₀s, dite_true] at h1
        exact h1
      exact hFU θ₀ (hfs_s hθ₀s) θ hθU₀ (t + s)⁻¹ (Metric.ball_subset_ball hle hu_mem)
    have hmat : t • A + B + s • (1 : Matrix (Fin N) (Fin N) ℝ) =
        (t + s) • (θ • A + (1 - θ) • 1 + (t + s)⁻¹ • B) := by
      rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, h1θ,
        mul_div_cancel₀ _ hts_pos.ne', mul_div_cancel₀ _ hts_pos.ne',
        mul_inv_cancel₀ hts_pos.ne', one_smul]
      abel
    rw [hP_eval, hmat, kw_elemSymm_smul]
    exact mul_pos (pow_pos hts_pos k) hFpos
  rcases hlarge_S with ⟨S, hS_pos, hS_no⟩
  have hroot_bdd : ∃ R : ℝ, 0 < R ∧
      ∀ s ∈ Set.Icc (0 : ℝ) S, ∀ t : ℝ, (P s).eval t = 0 → |t| ≤ R := by
    have hcont' : Continuous fun p : ℝ × ℝ ↦ elemSymmMatrix k (A + p.1 • B + p.2 • 1) := by
      refine (contDiff_elemSymmMatrix (r := (0 : WithTop ℕ∞)) k).continuous.comp ?_
      exact (continuous_const.add (continuous_fst.smul continuous_const)).add
        (continuous_snd.smul continuous_const)
    have h0 : elemSymmMatrix k (A + (0 : ℝ) • B + (0 : ℝ) • 1) ≠ 0 := by
      simpa using hSA_pos.ne'
    have hev : ∀ᶠ p : ℝ × ℝ in 𝓝 ((0 : ℝ), (0 : ℝ)),
        elemSymmMatrix k (A + p.1 • B + p.2 • 1) ≠ 0 :=
      hcont'.continuousAt.eventually (isOpen_ne.mem_nhds h0)
    rcases Metric.mem_nhds_iff.mp hev with ⟨δ, hδ, hball⟩
    set R : ℝ := (max 1 S + 1) / δ
    refine ⟨R, by positivity, fun s hs t ht ↦ ?_⟩
    by_contra hgt
    push Not at hgt
    have ht_pos : 0 < |t| := lt_trans (by positivity) hgt
    have ht_ne : t ≠ 0 := abs_pos.mp ht_pos
    have hmem : (t⁻¹, t⁻¹ * s) ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) δ := by
      rw [Metric.mem_ball, Prod.dist_eq, dist_zero_right, dist_zero_right, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_inv, abs_mul, abs_inv, abs_of_nonneg hs.1]
      refine max_lt ?_ ?_
      · have h1 : R⁻¹ < δ := by
          have h1lt : (1 : ℝ) < max 1 S + 1 := by linarith [le_max_left (1 : ℝ) S]
          rw [inv_lt_comm₀ (by positivity) hδ]
          dsimp only [R]; rw [lt_div_iff₀ hδ, inv_mul_cancel₀ hδ.ne']
          exact h1lt
        have h2 : |t|⁻¹ < R⁻¹ := inv_strictAnti₀ (by positivity) hgt
        linarith
      · have h1 : R⁻¹ * S < δ := by
          have hSlt : S < max 1 S + 1 := by linarith [le_max_right (1 : ℝ) S]
          dsimp only [R]; rw [inv_div, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith
        have h2 : |t|⁻¹ * s ≤ R⁻¹ * S :=
          mul_le_mul (inv_anti₀ (by positivity) hgt.le) hs.2 hs.1 (inv_nonneg.mpr (by positivity))
        linarith
    have hne := hball hmem
    have hmat : t • A + B + s • (1 : Matrix (Fin N) (Fin N) ℝ) =
        t • (A + t⁻¹ • B + (t⁻¹ * s) • 1) := by
      rw [smul_add, smul_add, smul_smul, smul_smul, mul_inv_cancel₀ ht_ne, one_smul,
        ← mul_assoc, mul_inv_cancel₀ ht_ne, one_mul]
    rw [hP_eval, hmat, kw_elemSymm_smul] at ht
    exact mul_ne_zero (pow_ne_zero k ht_ne) hne ht
  rcases hroot_bdd with ⟨R, hR_pos, hR_bdd⟩
  have hopen_root : ∀ {s₁ t₁ : ℝ}, 0 < t₁ → (P s₁).eval t₁ = 0 →
      ∃ η : ℝ, 0 < η ∧ ∀ s : ℝ, |s - s₁| < η → ∃ α : ℝ, 0 < α ∧ (P s).eval α = 0 := by
    intro s₁ t₁ ht₁ hP1
    have hcont1 : Continuous fun s : ℝ ↦ |(P s).eval t₁| :=
      continuous_abs.comp (hP_cont.comp (continuous_id.prodMk continuous_const))
    have hbound_pos : 0 < elemSymmMatrix k A * (t₁ / 2) ^ k :=
      mul_pos hSA_pos (pow_pos (half_pos ht₁) k)
    have hev : ∀ᶠ s in 𝓝 s₁, |(P s).eval t₁| < elemSymmMatrix k A * (t₁ / 2) ^ k :=
      (hcont1.continuousAt (x := s₁)).eventually (by
        dsimp only; rw [hP1, abs_zero]; exact Iio_mem_nhds hbound_pos)
    rcases Metric.mem_nhds_iff.mp hev with ⟨η, hη, hball⟩
    refine ⟨η, hη, fun s hs ↦ ?_⟩
    have hsmall : |(P s).eval t₁| < elemSymmMatrix k A * (t₁ / 2) ^ k :=
      hball (by rwa [Metric.mem_ball, Real.dist_eq])
    have hspl := hP_splits s
    have hPs0 : P s ≠ 0 := fun h0 ↦ by
      have := hP_lead s; rw [h0, Polynomial.leadingCoeff_zero] at this; exact hSA_pos.ne this
    have hcard : (P s).roots.card = k := by
      rw [← hP_deg s]; exact hspl.natDegree_eq_card_roots.symm
    have hprod_abs : |(P s).eval t₁| =
        elemSymmMatrix k A * ((P s).roots.map fun α ↦ |t₁ - α|).prod := by
      conv_lhs => rw [hspl.eq_prod_roots]
      rw [hP_lead s, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
        abs_mul, abs_of_pos hSA_pos]
      congr 1
      have h1 : ∀ m : Multiset ℝ, |m.prod| = (m.map abs).prod := fun m ↦ by
        induction m using Multiset.induction_on with
        | empty => simp
        | cons a m ih => simp [abs_mul, ih]
      rw [h1, Multiset.map_map, Multiset.map_map]
      congr 1
      refine Multiset.map_congr rfl fun α _ ↦ by simp
    by_contra hno
    push Not at hno
    have hge_each : ∀ α ∈ (P s).roots, t₁ / 2 ≤ |t₁ - α| := fun α hα ↦ by
      have hα_root : (P s).eval α = 0 := (Polynomial.mem_roots hPs0).mp hα
      have hα_le : α ≤ 0 := by
        by_contra hpos; push Not at hpos; exact hno α hpos hα_root
      linarith [le_abs_self (t₁ - α)]
    have hprod_ge : (t₁ / 2) ^ k ≤ ((P s).roots.map fun α ↦ |t₁ - α|).prod := by
      calc (t₁ / 2) ^ k
          = ((P s).roots.map fun _ ↦ t₁ / 2).prod := by simp [hcard]
        _ ≤ ((P s).roots.map fun α ↦ |t₁ - α|).prod :=
            multiset_prod_le_prod' (P s).roots _ _ (fun _ _ ↦ by positivity) hge_each
    have hge : elemSymmMatrix k A * (t₁ / 2) ^ k ≤ |(P s).eval t₁| := by
      rw [hprod_abs]; exact mul_le_mul_of_nonneg_left hprod_ge hSA_pos.le
    linarith
  intro r hr
  have hp0 : linePolyR k A B ≠ 0 := fun h0 ↦ by
    have h := coeff_linePolyR_self k A B
    rw [h0, Polynomial.coeff_zero, elemSymmMatrixR_real] at h
    exact hSA_pos.ne h
  by_contra hr_ge
  push Not at hr_ge
  have hP0_eq : P 0 = linePolyR k A B := by simp [P]
  have hr_root : (P 0).eval r = 0 := by rw [hP0_eq]; exact (Polynomial.mem_roots hp0).mp hr
  have hr_pos : 0 < r := by
    rcases eq_or_lt_of_le hr_ge with rfl | hpos
    · exact absurd hr_root (hno_zero le_rfl).ne'
    · exact hpos
  let E : Set ℝ := {s ∈ Set.Icc 0 S | ∃ t : ℝ, 0 < t ∧ (P s).eval t = 0}
  have h0E : 0 ∈ E := ⟨⟨le_rfl, hS_pos.le⟩, r, hr_pos, hr_root⟩
  have hE_bdd : BddAbove E := ⟨S, fun _ hs ↦ hs.1.2⟩
  set sstar : ℝ := sSup E
  have hsstar_Icc : sstar ∈ Set.Icc 0 S :=
    ⟨le_csSup hE_bdd h0E, csSup_le ⟨0, h0E⟩ fun _ hs ↦ hs.1.2⟩
  have hseq : ∀ n : ℕ, ∃ s ∈ E, sstar - 1 / ((n : ℝ) + 1) < s := fun n ↦
    exists_lt_of_lt_csSup ⟨0, h0E⟩
      (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
  choose sSeq hsSeqE hsSeq_gt using hseq
  choose tSeq htSeq_pos htSeq_root using fun n ↦ (hsSeqE n).2
  have hsSeq_tend : Tendsto sSeq atTop (𝓝 sstar) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun n : ℕ ↦ sstar - 1 / ((n : ℝ) + 1)) (h := fun _ ↦ sstar) ?_ tendsto_const_nhds
      (fun n ↦ (hsSeq_gt n).le) (fun n ↦ le_csSup hE_bdd (hsSeqE n))
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [sub_zero] using tendsto_const_nhds.sub h0
  have htSeq_mem : ∀ n, tSeq n ∈ Set.Icc (-R) R := fun n ↦
    abs_le.mp (hR_bdd (sSeq n) (hsSeqE n).1 (tSeq n) (htSeq_root n))
  obtain ⟨tstar, _, φ, hφ_mono, ht_tend⟩ := isCompact_Icc.tendsto_subseq htSeq_mem
  have htstar_nn : 0 ≤ tstar :=
    ge_of_tendsto ht_tend (Eventually.of_forall fun n ↦ (htSeq_pos (φ n)).le)
  have hPstar : (P sstar).eval tstar = 0 := by
    have hpair : Tendsto (fun n ↦ (sSeq (φ n), tSeq (φ n))) atTop (𝓝 (sstar, tstar)) :=
      (hsSeq_tend.comp hφ_mono.tendsto_atTop).prodMk_nhds ht_tend
    have hlim : Tendsto (fun n ↦ (P (sSeq (φ n))).eval (tSeq (φ n))) atTop
        (𝓝 ((P sstar).eval tstar)) :=
      hP_cont.continuousAt.tendsto.comp hpair
    have hconst : (fun n ↦ (P (sSeq (φ n))).eval (tSeq (φ n))) = fun _ ↦ (0 : ℝ) :=
      funext fun n ↦ htSeq_root (φ n)
    rw [hconst] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have hsstar_lt_S : sstar < S := by
    rcases eq_or_lt_of_le hsstar_Icc.2 with hEq | hLt
    · exact absurd (hEq ▸ hPstar) (hS_no S le_rfl tstar htstar_nn).ne'
    · exact hLt
  have htstar_pos : 0 < tstar := by
    rcases eq_or_lt_of_le htstar_nn with rfl | hpos
    · exact absurd hPstar (hno_zero hsstar_Icc.1).ne'
    · exact hpos
  rcases hopen_root htstar_pos hPstar with ⟨η, hη, hnear⟩
  set s' : ℝ := min (sstar + η / 2) S
  have hs'_gt : sstar < s' := lt_min (by linarith) hsstar_lt_S
  have hs'_mem : s' ∈ E := ⟨⟨by linarith [hsstar_Icc.1], min_le_right _ _⟩,
    hnear s' (by
      rw [abs_of_pos (sub_pos.mpr hs'_gt)]
      linarith [min_le_left (sstar + η / 2) S])⟩
  exact not_lt_of_ge (le_csSup hE_bdd hs'_mem) hs'_gt

/-- **Superadditivity of $S_k^{1/k}$ on the open Gårding cone $\Gamma_k$**:
$S_k(A)^{1/k} + S_k(B)^{1/k} \le S_k(A + B)^{1/k}$ and $S_k(A + B) > 0$. -/
public theorem rpow_elemSymmMatrix_add_ge_and_pos {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {A B : Matrix (Fin N) (Fin N) ℝ} (hA : IsStrictKAdmKW k A)
    (hB : IsStrictKAdmKW k B) :
    0 < elemSymmMatrix k (A + B) ∧
      elemSymmMatrix k A ^ ((k : ℝ)⁻¹) + elemSymmMatrix k B ^ ((k : ℝ)⁻¹) ≤
        elemSymmMatrix k (A + B) ^ ((k : ℝ)⁻¹) := by
  have hA' := (isStrictKAdmKW_iff k A).mp hA
  have hB' := (isStrictKAdmKW_iff k B).mp hB
  have hSA_pos : 0 < elemSymmMatrix k A := hA'.2 k hk1 le_rfl
  have hSA_ne : elemSymmMatrixR k A ≠ 0 := by rw [elemSymmMatrixR_real]; exact hSA_pos.ne'
  set p := linePolyR k A B
  have hspl : p.Splits := splits_linePoly_of_isStrictKAdmissible hk1 hkN hA hB'.1
  have hdeg : p.natDegree = k := natDegree_linePolyR_eq hSA_ne
  have hlead : p.leadingCoeff = elemSymmMatrix k A := by
    rw [leadingCoeff_linePolyR hSA_ne, elemSymmMatrixR_real]
  have hcard : p.roots.card = k := by rw [← hdeg]; exact hspl.natDegree_eq_card_roots.symm
  have hneg : ∀ r ∈ p.roots, r < 0 := linePolyR_roots_neg_of_isStrictKAdmissible hk1 hkN hA hB
  set L : List ℝ := p.roots.toList
  have hL_len : L.length = k := by rw [Multiset.length_toList, hcard]
  let μ : Fin k → ℝ := fun i ↦ -L.get (i.cast hL_len.symm)
  have hμ_pos : ∀ i : Fin k, 0 < μ i := fun i ↦ by
    have hmem : L.get (i.cast hL_len.symm) ∈ p.roots :=
      Multiset.mem_toList.mp (List.get_mem L _)
    exact neg_pos.mpr (hneg _ hmem)
  have hprod_eval : ∀ x : ℝ, p.eval x = elemSymmMatrix k A * ∏ i : Fin k, (x + μ i) := fun x ↦ by
    conv_lhs => rw [hspl.eq_prod_roots]
    rw [hlead, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
      Multiset.map_map]
    congr 1
    have hm : p.roots = (L : Multiset ℝ) := (Multiset.coe_toList p.roots).symm
    rw [hm, Multiset.map_coe, Multiset.prod_coe, ← List.prod_ofFn]
    congr 1
    refine List.ext_getElem (by simp [hL_len]) fun i hi1 hi2 ↦ ?_
    simp only [List.getElem_map, List.getElem_ofFn, Function.comp_apply, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, μ, List.get_eq_getElem, Fin.val_cast]
    ring
  have hSAB : elemSymmMatrix k (A + B) = elemSymmMatrix k A * ∏ i : Fin k, (1 + μ i) := by
    have h := hprod_eval 1
    rw [eval_linePolyR, one_smul, elemSymmMatrixR_real] at h
    exact h
  have hSB : elemSymmMatrix k B = elemSymmMatrix k A * ∏ i : Fin k, μ i := by
    have h := hprod_eval 0
    rw [eval_linePolyR, zero_smul, zero_add, elemSymmMatrixR_real] at h
    simpa using h
  have hprod1_pos : 0 < ∏ i : Fin k, (1 + μ i) :=
    Finset.prod_pos fun i _ ↦ by linarith [hμ_pos i]
  have hSAB_pos : 0 < elemSymmMatrix k (A + B) := by
    rw [hSAB]; exact mul_pos hSA_pos hprod1_pos
  refine ⟨hSAB_pos, ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hw_sum : ∑ _i : Fin k, (k : ℝ)⁻¹ = 1 := by
    simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hk_pos.ne']
  have ham1 : ∏ i : Fin k, ((1 + μ i)⁻¹) ^ (k : ℝ)⁻¹ ≤ ∑ i : Fin k, (k : ℝ)⁻¹ * (1 + μ i)⁻¹ :=
    Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ ↦ (k : ℝ)⁻¹)
      (fun i ↦ (1 + μ i)⁻¹) (fun _ _ ↦ by positivity) hw_sum
      (fun i _ ↦ (inv_pos.mpr (by linarith [hμ_pos i])).le)
  have ham2 : ∏ i : Fin k, (μ i * (1 + μ i)⁻¹) ^ (k : ℝ)⁻¹ ≤
      ∑ i : Fin k, (k : ℝ)⁻¹ * (μ i * (1 + μ i)⁻¹) :=
    Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ ↦ (k : ℝ)⁻¹)
      (fun i ↦ μ i * (1 + μ i)⁻¹) (fun _ _ ↦ by positivity) hw_sum
      (fun i _ ↦ mul_nonneg (hμ_pos i).le (inv_pos.mpr (by linarith [hμ_pos i])).le)
  have hsum_eq1 : (∑ i : Fin k, (k : ℝ)⁻¹ * (1 + μ i)⁻¹) +
      (∑ i : Fin k, (k : ℝ)⁻¹ * (μ i * (1 + μ i)⁻¹)) = 1 := by
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ i : Fin k,
        (k : ℝ)⁻¹ * (1 + μ i)⁻¹ + (k : ℝ)⁻¹ * (μ i * (1 + μ i)⁻¹) = (k : ℝ)⁻¹ := fun i ↦ by
      have h1μ : (1 + μ i) ≠ 0 := by linarith [hμ_pos i]
      field_simp [h1μ]
    simp_rw [hterm]
    exact hw_sum
  have hprod1_eq : ∏ i : Fin k, ((1 + μ i)⁻¹) ^ (k : ℝ)⁻¹ =
      ((∏ i : Fin k, (1 + μ i)) ^ (k : ℝ)⁻¹)⁻¹ := by
    rw [← finset_prod_rpow_eq Finset.univ (fun i ↦ (1 + μ i)⁻¹)
        (fun i _ ↦ (inv_pos.mpr (by linarith [hμ_pos i])).le),
      Finset.prod_inv_distrib, Real.inv_rpow hprod1_pos.le]
  have hprod2_eq : ∏ i : Fin k, (μ i * (1 + μ i)⁻¹) ^ (k : ℝ)⁻¹ =
      (∏ i : Fin k, μ i) ^ (k : ℝ)⁻¹ * ((∏ i : Fin k, (1 + μ i)) ^ (k : ℝ)⁻¹)⁻¹ := by
    rw [← finset_prod_rpow_eq Finset.univ (fun i ↦ μ i * (1 + μ i)⁻¹)
        (fun i _ ↦ mul_nonneg (hμ_pos i).le (inv_pos.mpr (by linarith [hμ_pos i])).le),
      Finset.prod_mul_distrib, Finset.prod_inv_distrib,
      Real.mul_rpow (Finset.prod_nonneg fun i _ ↦ (hμ_pos i).le)
        (inv_nonneg.mpr hprod1_pos.le),
      Real.inv_rpow hprod1_pos.le]
  have hle1 : ((∏ i : Fin k, (1 + μ i)) ^ (k : ℝ)⁻¹)⁻¹ +
      (∏ i : Fin k, μ i) ^ (k : ℝ)⁻¹ * ((∏ i : Fin k, (1 + μ i)) ^ (k : ℝ)⁻¹)⁻¹ ≤ 1 := by
    rw [← hprod2_eq, ← hprod1_eq]
    linarith
  have hscale_pos : 0 < elemSymmMatrix k A ^ (k : ℝ)⁻¹ * (∏ i : Fin k, (1 + μ i)) ^ (k : ℝ)⁻¹ :=
    mul_pos (Real.rpow_pos_of_pos hSA_pos _) (Real.rpow_pos_of_pos hprod1_pos _)
  have hmul := mul_le_mul_of_nonneg_left hle1 hscale_pos.le
  rw [mul_one] at hmul
  rw [hSAB, hSB, Real.mul_rpow hSA_pos.le hprod1_pos.le,
    Real.mul_rpow hSA_pos.le (Finset.prod_nonneg fun i _ ↦ (hμ_pos i).le)]
  have hne : (∏ i : Fin k, (1 + μ i)) ^ (k : ℝ)⁻¹ ≠ 0 := (Real.rpow_pos_of_pos hprod1_pos _).ne'
  have hlhs : elemSymmMatrix k A ^ (k : ℝ)⁻¹ * (∏ i : Fin k, (1 + μ i)) ^ (k : ℝ)⁻¹ *
      (((∏ i : Fin k, (1 + μ i)) ^ (k : ℝ)⁻¹)⁻¹ +
        (∏ i : Fin k, μ i) ^ (k : ℝ)⁻¹ * ((∏ i : Fin k, (1 + μ i)) ^ (k : ℝ)⁻¹)⁻¹) =
      elemSymmMatrix k A ^ (k : ℝ)⁻¹ +
        elemSymmMatrix k A ^ (k : ℝ)⁻¹ * (∏ i : Fin k, μ i) ^ (k : ℝ)⁻¹ := by
    field_simp [hne]
  linarith

/-- The open Gårding cone $\Gamma_k$ is closed under addition ($k \le N$). -/
public theorem isStrictKAdmissibleMatrix_add {k : ℕ} (hkN : k ≤ N)
    {A B : Matrix (Fin N) (Fin N) ℝ} (hA : IsStrictKAdmKW k A)
    (hB : IsStrictKAdmKW k B) :
    IsStrictKAdmKW k (A + B) := by
  have hA' := (isStrictKAdmKW_iff k A).mp hA
  have hB' := (isStrictKAdmKW_iff k B).mp hB
  rw [isStrictKAdmKW_iff]
  refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_add, hA'.1, hB'.1], fun j hj1 hjk ↦ ?_⟩
  have hAj : IsStrictKAdmKW j A :=
    (isStrictKAdmKW_iff j A).mpr ⟨hA'.1, fun i hi1 hij ↦ hA'.2 i hi1 (hij.trans hjk)⟩
  have hBj : IsStrictKAdmKW j B :=
    (isStrictKAdmKW_iff j B).mpr ⟨hB'.1, fun i hi1 hij ↦ hB'.2 i hi1 (hij.trans hjk)⟩
  exact (rpow_elemSymmMatrix_add_ge_and_pos hj1 (hjk.trans hkN) hAj hBj).1

/-- The open Gårding cone $\Gamma_k$ is closed under positive scalar multiplication. -/
public theorem isStrictKAdmissibleMatrix_smul {k : ℕ} {c : ℝ} (hc : 0 < c)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : IsStrictKAdmKW k A) :
    IsStrictKAdmKW k (c • A) := by
  have hA' := (isStrictKAdmKW_iff k A).mp hA
  rw [isStrictKAdmKW_iff]
  refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hA'.1],
    fun j hj1 hjk ↦ ?_⟩
  rw [kw_elemSymm_smul]
  exact mul_pos (pow_pos hc j) (hA'.2 j hj1 hjk)

/-- The closed Gårding cone $\overline{\Gamma}_k$ is closed under addition ($k \le N$). -/
public theorem isKAdmissibleMatrix_add {k : ℕ} (hkN : k ≤ N)
    {A B : Matrix (Fin N) (Fin N) ℝ} (hA : IsKAdmissibleMatrix k A)
    (hB : IsKAdmissibleMatrix k B) :
    IsKAdmissibleMatrix k (A + B) := by
  rw [isKAdmissibleMatrix_iff] at hA hB ⊢
  refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_add, hA.1, hB.1], fun j hj1 hjk ↦ ?_⟩
  have hcont : Continuous fun t : ℝ ↦ elemSymmMatrix j ((A + B) + (2 * t) • 1) := by
    refine (contDiff_elemSymmMatrix (r := (0 : WithTop ℕ∞)) j).continuous.comp ?_
    exact continuous_const.add ((continuous_const.mul continuous_id).smul continuous_const)
  have htend : Tendsto (fun t : ℝ ↦ elemSymmMatrix j ((A + B) + (2 * t) • 1))
      (𝓝[>] (0 : ℝ)) (𝓝 (elemSymmMatrix j (A + B))) := by
    have h0 := (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa [mul_zero, zero_smul, add_zero] using h0
  refine ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
  have hAt := isStrictKAdmissibleMatrix_add_smul_one hkN ((isKAdmissibleMatrix_iff k A).mpr hA) ht
  have hBt := isStrictKAdmissibleMatrix_add_smul_one hkN ((isKAdmissibleMatrix_iff k B).mpr hB) ht
  have hsum := (isStrictKAdmKW_iff k _).mp (isStrictKAdmissibleMatrix_add hkN hAt hBt)
  have heq : (A + t • 1) + (B + t • 1) = (A + B) + (2 * t) • (1 : Matrix (Fin N) (Fin N) ℝ) := by
    rw [two_mul, add_smul]; abel
  rw [← heq]
  exact (hsum.2 j hj1 hjk).le

/-- The closed Gårding cone $\overline{\Gamma}_k$ is closed under nonnegative scalar multiplication.
-/
public theorem isKAdmissibleMatrix_smul {k : ℕ} {c : ℝ} (hc : 0 ≤ c)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : IsKAdmissibleMatrix k A) :
    IsKAdmissibleMatrix k (c • A) := by
  rw [isKAdmissibleMatrix_iff] at hA ⊢
  refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hA.1],
    fun j hj1 hjk ↦ ?_⟩
  rw [kw_elemSymm_smul]
  exact mul_nonneg (pow_nonneg hc j) (hA.2 j hj1 hjk)

/-- **Superadditivity of $S_k^{1/k}$ on the closed Gårding cone $\overline{\Gamma}_k$**:
$S_k(A)^{1/k} + S_k(B)^{1/k} \le S_k(A + B)^{1/k}$. -/
public theorem rpow_elemSymmMatrix_add_ge {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {A B : Matrix (Fin N) (Fin N) ℝ} (hA : IsKAdmissibleMatrix k A)
    (hB : IsKAdmissibleMatrix k B) :
    elemSymmMatrix k A ^ ((k : ℝ)⁻¹) + elemSymmMatrix k B ^ ((k : ℝ)⁻¹) ≤
      elemSymmMatrix k (A + B) ^ ((k : ℝ)⁻¹) := by
  have hk_pos : (0 : ℝ) < (k : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hcont_rpow : Continuous fun x : ℝ ↦ x ^ ((k : ℝ)⁻¹) :=
    continuous_id.rpow_const fun _ ↦ Or.inr hk_pos.le
  have hcont_A : Continuous fun t : ℝ ↦ elemSymmMatrix k (A + t • 1) ^ ((k : ℝ)⁻¹) :=
    hcont_rpow.comp ((contDiff_elemSymmMatrix (r := (0 : WithTop ℕ∞)) k).continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const)))
  have hcont_B : Continuous fun t : ℝ ↦ elemSymmMatrix k (B + t • 1) ^ ((k : ℝ)⁻¹) :=
    hcont_rpow.comp ((contDiff_elemSymmMatrix (r := (0 : WithTop ℕ∞)) k).continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const)))
  have hcont_AB : Continuous fun t : ℝ ↦
      elemSymmMatrix k ((A + B) + (2 * t) • 1) ^ ((k : ℝ)⁻¹) :=
    hcont_rpow.comp ((contDiff_elemSymmMatrix (r := (0 : WithTop ℕ∞)) k).continuous.comp
      (continuous_const.add ((continuous_const.mul continuous_id).smul continuous_const)))
  have htend_lhs : Tendsto (fun t : ℝ ↦ elemSymmMatrix k (A + t • 1) ^ ((k : ℝ)⁻¹) +
      elemSymmMatrix k (B + t • 1) ^ ((k : ℝ)⁻¹)) (𝓝[>] (0 : ℝ))
      (𝓝 (elemSymmMatrix k A ^ ((k : ℝ)⁻¹) + elemSymmMatrix k B ^ ((k : ℝ)⁻¹))) := by
    have h1 := (hcont_A.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    have h2 := (hcont_B.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa [zero_smul, add_zero] using h1.add h2
  have htend_rhs : Tendsto (fun t : ℝ ↦
      elemSymmMatrix k ((A + B) + (2 * t) • 1) ^ ((k : ℝ)⁻¹)) (𝓝[>] (0 : ℝ))
      (𝓝 (elemSymmMatrix k (A + B) ^ ((k : ℝ)⁻¹))) := by
    have h1 := (hcont_AB.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa [mul_zero, zero_smul, add_zero] using h1
  refine le_of_tendsto_of_tendsto htend_lhs htend_rhs
    (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
  have hAt := isStrictKAdmissibleMatrix_add_smul_one hkN hA ht
  have hBt := isStrictKAdmissibleMatrix_add_smul_one hkN hB ht
  have heq : (A + t • 1) + (B + t • 1) = (A + B) + (2 * t) • (1 : Matrix (Fin N) (Fin N) ℝ) := by
    rw [two_mul, add_smul]; abel
  have hstep := (rpow_elemSymmMatrix_add_ge_and_pos hk1 hkN hAt hBt).2
  rwa [heq] at hstep

/-- **Concavity of $S_k^{1/k}$ on the closed Gårding cone $\overline{\Gamma}_k$**:
for $A, B \in \overline{\Gamma}_k$ and $a, b \ge 0$ with $a + b = 1$,
$a S_k(A)^{1/k} + b S_k(B)^{1/k} \le S_k(a A + b B)^{1/k}$. -/
public theorem concaveOn_rpow_elemSymmMatrix {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    ConcaveOn ℝ {A : Matrix (Fin N) (Fin N) ℝ | IsKAdmissibleMatrix k A}
      (fun A ↦ elemSymmMatrix k A ^ ((k : ℝ)⁻¹)) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨fun A hA B hB a b ha hb _ ↦
    isKAdmissibleMatrix_add hkN (isKAdmissibleMatrix_smul ha hA) (isKAdmissibleMatrix_smul hb hB),
    fun A hA B hB a b ha hb _ ↦ ?_⟩
  have hSA_nn : 0 ≤ elemSymmMatrix k A := ((isKAdmissibleMatrix_iff k A).mp hA).2 k hk1 le_rfl
  have hSB_nn : 0 ≤ elemSymmMatrix k B := ((isKAdmissibleMatrix_iff k B).mp hB).2 k hk1 le_rfl
  have hscale : ∀ {c : ℝ} {M : Matrix (Fin N) (Fin N) ℝ}, 0 ≤ c → 0 ≤ elemSymmMatrix k M →
      elemSymmMatrix k (c • M) ^ ((k : ℝ)⁻¹) = c * elemSymmMatrix k M ^ ((k : ℝ)⁻¹) := by
    intro c M hc hM
    rw [kw_elemSymm_smul, Real.mul_rpow (pow_nonneg hc k) hM, ← Real.rpow_natCast c k,
      ← Real.rpow_mul hc, mul_inv_cancel₀ hk_ne, Real.rpow_one]
  simpa only [smul_eq_mul, ← hscale ha hSA_nn, ← hscale hb hSB_nn] using
    rpow_elemSymmMatrix_add_ge hk1 hkN (isKAdmissibleMatrix_smul ha hA)
      (isKAdmissibleMatrix_smul hb hB)

/-- **Linearized concavity of $S_k^{1/k}$**: for $A \in \Gamma_k$ and $B \in \overline{\Gamma}_k$,
$S_k(B)^{1/k} - S_k(A)^{1/k} \le \frac{1}{k} S_k(A)^{1/k - 1}\mathrm{tr}(T_{k-1}(A)(B - A))$. -/
public theorem rpow_elemSymmMatrix_sub_le_linear {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {A B : Matrix (Fin N) (Fin N) ℝ} (hA : IsStrictKAdmKW k A)
    (hB : IsKAdmissibleMatrix k B) :
    elemSymmMatrix k B ^ ((k : ℝ)⁻¹) - elemSymmMatrix k A ^ ((k : ℝ)⁻¹) ≤
      (k : ℝ)⁻¹ * elemSymmMatrix k A ^ ((k : ℝ)⁻¹ - 1) *
        (kwNewtonTensor (k - 1) A * (B - A)).trace := by
  have hA' := (isStrictKAdmKW_iff k A).mp hA
  have hSA_pos : 0 < elemSymmMatrix k A := hA'.2 k hk1 le_rfl
  let g : ℝ → ℝ := fun t ↦ elemSymmMatrix k (A + t • (B - A)) ^ ((k : ℝ)⁻¹)
  have hg_inner : HasDerivAt (fun t : ℝ ↦ elemSymmMatrix k (A + t • (B - A)))
      ((kwNewtonTensor (k - 1) A * (B - A)).trace) 0 := by
    have h := kw_hasDerivAt_elemSymm_add (k - 1) A (B - A) 0
    rw [Nat.sub_add_cancel hk1, zero_smul, add_zero] at h
    exact h
  have hg_deriv : HasDerivAt g
      ((k : ℝ)⁻¹ * elemSymmMatrix k A ^ ((k : ℝ)⁻¹ - 1) *
        (kwNewtonTensor (k - 1) A * (B - A)).trace) 0 := by
    have h0 : elemSymmMatrix k (A + (0 : ℝ) • (B - A)) = elemSymmMatrix k A := by simp
    have hrpow : HasDerivAt (fun x : ℝ ↦ x ^ ((k : ℝ)⁻¹))
        ((k : ℝ)⁻¹ * elemSymmMatrix k A ^ ((k : ℝ)⁻¹ - 1))
        (elemSymmMatrix k (A + (0 : ℝ) • (B - A))) := by
      rw [h0]
      simpa using Real.hasDerivAt_rpow_const (p := (k : ℝ)⁻¹) (Or.inl hSA_pos.ne')
    exact hrpow.comp 0 hg_inner
  have hslope_tend : Tendsto (fun t : ℝ ↦ t⁻¹ * (g t - g 0)) (𝓝[>] (0 : ℝ))
      (𝓝 ((k : ℝ)⁻¹ * elemSymmMatrix k A ^ ((k : ℝ)⁻¹ - 1) *
        (kwNewtonTensor (k - 1) A * (B - A)).trace)) := by
    have h := hg_deriv.tendsto_slope_zero_right
    simpa only [zero_add, smul_eq_mul] using h
  have hslope_ge : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      elemSymmMatrix k B ^ ((k : ℝ)⁻¹) - elemSymmMatrix k A ^ ((k : ℝ)⁻¹) ≤
        t⁻¹ * (g t - g 0) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hconc := (concaveOn_rpow_elemSymmMatrix hk1 hkN).2 hA.isKAdmissibleMatrix hB
      (show (0 : ℝ) ≤ 1 - t by linarith [ht.2]) ht.1.le (by ring)
    have hcomb : (1 - t) • A + t • B = A + t • (B - A) := by
      rw [sub_smul, one_smul, smul_sub]; abel
    rw [hcomb] at hconc
    simp only [smul_eq_mul] at hconc
    have hdiff : t * (elemSymmMatrix k B ^ ((k : ℝ)⁻¹) - elemSymmMatrix k A ^ ((k : ℝ)⁻¹)) ≤
        g t - g 0 := by
      have hg0 : g 0 = elemSymmMatrix k A ^ ((k : ℝ)⁻¹) := by simp [g]
      rw [hg0]
      dsimp only [g]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hdiff (inv_pos.mpr ht.1).le
    rwa [← mul_assoc, inv_mul_cancel₀ ht.1.ne', one_mul] at hmul
  exact ge_of_tendsto hslope_tend hslope_ge

/-- **Gårding mixed inequality**: for $A \in \Gamma_k$ and $B \in \overline{\Gamma}_k$,
$S_k(B)^{1/k} \le \frac{1}{k} S_k(A)^{1/k - 1} \mathrm{tr}(T_{k-1}(A) B)$. -/
public theorem rpow_elemSymmMatrix_le_linear {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {A B : Matrix (Fin N) (Fin N) ℝ} (hA : IsStrictKAdmKW k A)
    (hB : IsKAdmissibleMatrix k B) :
    elemSymmMatrix k B ^ ((k : ℝ)⁻¹) ≤
      (k : ℝ)⁻¹ * elemSymmMatrix k A ^ ((k : ℝ)⁻¹ - 1) * (kwNewtonTensor (k - 1) A * B).trace := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hSA_pos : 0 < elemSymmMatrix k A :=
    ((isStrictKAdmKW_iff k A).mp hA).2 k hk1 le_rfl
  have hlin := rpow_elemSymmMatrix_sub_le_linear hk1 hkN hA hB
  have htr_sub : (kwNewtonTensor (k - 1) A * (B - A)).trace =
      (kwNewtonTensor (k - 1) A * B).trace - (k : ℝ) * elemSymmMatrix k A := by
    rw [mul_sub, Matrix.trace_sub, trace_newtonTensor_mul, Nat.sub_add_cancel hk1]
  rw [htr_sub] at hlin
  have heuler : (k : ℝ)⁻¹ * elemSymmMatrix k A ^ ((k : ℝ)⁻¹ - 1) *
      ((k : ℝ) * elemSymmMatrix k A) = elemSymmMatrix k A ^ ((k : ℝ)⁻¹) := by
    have hrpow : elemSymmMatrix k A ^ ((k : ℝ)⁻¹ - 1) * elemSymmMatrix k A =
        elemSymmMatrix k A ^ ((k : ℝ)⁻¹) := by
      conv_lhs => rhs; rw [← Real.rpow_one (elemSymmMatrix k A)]
      rw [← Real.rpow_add hSA_pos, sub_add_cancel]
    calc (k : ℝ)⁻¹ * elemSymmMatrix k A ^ ((k : ℝ)⁻¹ - 1) * ((k : ℝ) * elemSymmMatrix k A)
        = ((k : ℝ)⁻¹ * (k : ℝ)) * (elemSymmMatrix k A ^ ((k : ℝ)⁻¹ - 1) * elemSymmMatrix k A) := by
          ring
      _ = elemSymmMatrix k A ^ ((k : ℝ)⁻¹) := by rw [inv_mul_cancel₀ hk_ne, one_mul, hrpow]
  linarith

/-- Every real symmetric positive semidefinite matrix belongs to $\overline{\Gamma}_k$. -/
public theorem kw_isKAdm_of_posSemidef (k : ℕ) {P : Matrix (Fin N) (Fin N) ℝ}
    (hP : P.IsHermitian) (hpsd : ∀ ξ : Fin N → ℝ, 0 ≤ ξ ⬝ᵥ (P *ᵥ ξ)) :
    IsKAdmissibleMatrix k P := by
  rw [isKAdmissibleMatrix_iff]
  refine ⟨hP, fun j _ _ ↦ ?_⟩
  rw [elemSymmMatrix_eq_esymm_eigenvalues hP j]
  refine Finset.sum_nonneg fun t _ ↦ Finset.prod_nonneg fun i _ ↦ ?_
  have heig : hP.eigenvalues i =
      (hP.eigenvectorBasis i).ofLp ⬝ᵥ (P *ᵥ (hP.eigenvectorBasis i).ofLp) := by
    simpa [RCLike.re_to_real, star_trivial] using hP.eigenvalues_eq i
  rw [heig]
  exact hpsd _

/-- Monotonicity of $S_j$ ($1 \le j \le k$) on $\overline{\Gamma}_k$ under adding a real
symmetric positive semidefinite matrix $P$. -/
public theorem elemSymmMatrix_le_add_posSemidef {k : ℕ} (hkN : k ≤ N)
    {A P : Matrix (Fin N) (Fin N) ℝ} (hA : IsKAdmissibleMatrix k A)
    (hP : P.IsHermitian) (hpsd : ∀ ξ : Fin N → ℝ, 0 ≤ ξ ⬝ᵥ (P *ᵥ ξ)) :
    IsKAdmissibleMatrix k (A + P) ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ k → elemSymmMatrix j A ≤ elemSymmMatrix j (A + P) := by
  have hP_adm : IsKAdmissibleMatrix k P := kw_isKAdm_of_posSemidef k hP hpsd
  have hAP_adm : IsKAdmissibleMatrix k (A + P) := isKAdmissibleMatrix_add hkN hA hP_adm
  refine ⟨hAP_adm, fun j hj1 hjk ↦ ?_⟩
  have hAj : IsKAdmissibleMatrix j A :=
    (isKAdmissibleMatrix_iff j A).mpr ⟨((isKAdmissibleMatrix_iff k A).mp hA).1,
      fun i hi1 hij ↦ ((isKAdmissibleMatrix_iff k A).mp hA).2 i hi1 (hij.trans hjk)⟩
  have hPj : IsKAdmissibleMatrix j P := kw_isKAdm_of_posSemidef j hP hpsd
  have hsup := rpow_elemSymmMatrix_add_ge hj1 (hjk.trans hkN) hAj hPj
  have hSA_nn : 0 ≤ elemSymmMatrix j A := ((isKAdmissibleMatrix_iff j A).mp hAj).2 j hj1 le_rfl
  have hSP_nn : 0 ≤ elemSymmMatrix j P := ((isKAdmissibleMatrix_iff j P).mp hPj).2 j hj1 le_rfl
  have hSAP_nn : 0 ≤ elemSymmMatrix j (A + P) :=
    ((isKAdmissibleMatrix_iff k (A + P)).mp hAP_adm).2 j hj1 hjk
  have hle_rpow : elemSymmMatrix j A ^ ((j : ℝ)⁻¹) ≤ elemSymmMatrix j (A + P) ^ ((j : ℝ)⁻¹) :=
    le_trans (le_add_of_nonneg_right (Real.rpow_nonneg hSP_nn _)) hsup
  have hj_ne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hSA_nn _) hle_rpow (Nat.cast_nonneg j)
  rwa [← Real.rpow_mul hSA_nn, ← Real.rpow_mul hSAP_nn, inv_mul_cancel₀ hj_ne,
    Real.rpow_one, Real.rpow_one] at hpow

/-- The trace of the product of two real symmetric positive semidefinite matrices is nonnegative. -/
public theorem trace_mul_nonneg_of_posSemidef {M P : Matrix (Fin N) (Fin N) ℝ}
    (hM_psd : ∀ ξ : Fin N → ℝ, 0 ≤ ξ ⬝ᵥ (M *ᵥ ξ))
    (hP : P.IsHermitian) (hP_psd : ∀ ξ : Fin N → ℝ, 0 ≤ ξ ⬝ᵥ (P *ᵥ ξ)) :
    0 ≤ (M * P).trace := by
  let b := hP.eigenvectorBasis
  let U : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦ (b j).ofLp i
  have hU_orth : Uᵀ * U = 1 := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.mul_apply, Matrix.transpose_apply, U, Matrix.of_apply, Matrix.one_apply]
    have hinner : ∑ k : Fin N, (b i).ofLp k * (b j).ofLp k = inner ℝ (b j) (b i) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun k _ ↦ by simp
    rw [hinner]
    by_cases hij : i = j
    · subst hij
      simp [b.orthonormal.1 i]
    · simp [hij, b.orthonormal.2 (Ne.symm hij)]
  have hU_orth' : U * Uᵀ = 1 := by
    have hdet_mul : Uᵀ.det * U.det = 1 := by
      rw [← Matrix.det_mul, hU_orth, Matrix.det_one]
    have hdet : IsUnit U.det := isUnit_iff_ne_zero.mpr fun h0 ↦ by
      rw [h0, mul_zero] at hdet_mul; exact zero_ne_one hdet_mul
    rw [← Matrix.inv_eq_left_inv hU_orth]
    exact Matrix.mul_nonsing_inv U hdet
  have hPU : P * U = U * Matrix.diagonal hP.eigenvalues := by
    refine Matrix.ext fun i j ↦ ?_
    have hcol := congrFun (hP.mulVec_eigenvectorBasis j) i
    simp only [Matrix.mul_apply, U, Matrix.of_apply, Matrix.diagonal_apply]
    symm
    rw [Finset.sum_eq_single j]
    · simp only [ite_true]
      simpa [b, Matrix.mulVec, dotProduct, mul_comm] using hcol.symm
    · intro k _ hkj; simp [hkj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have htr : (M * P).trace =
      ∑ j : Fin N, hP.eigenvalues j * ((b j).ofLp ⬝ᵥ (M *ᵥ (b j).ofLp)) := by
    calc (M * P).trace
        = (M * P * (U * Uᵀ)).trace := by rw [hU_orth', Matrix.mul_one]
      _ = (Uᵀ * (M * (P * U))).trace := by
          rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = ((Uᵀ * M * U) * Matrix.diagonal hP.eigenvalues).trace := by
          rw [hPU]; simp only [Matrix.mul_assoc]
      _ = ∑ j : Fin N, (Uᵀ * M * U) j j * hP.eigenvalues j := by
          simp [Matrix.trace, Matrix.diag, Matrix.mul_diagonal]
      _ = ∑ j : Fin N, hP.eigenvalues j * ((b j).ofLp ⬝ᵥ (M *ᵥ (b j).ofLp)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [mul_comm]
          congr 1
          simp only [Matrix.mul_apply, Matrix.transpose_apply, U, Matrix.of_apply, dotProduct,
            Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
  rw [htr]
  refine Finset.sum_nonneg fun j _ ↦ mul_nonneg ?_ (hM_psd _)
  have heig : hP.eigenvalues j = (b j).ofLp ⬝ᵥ (P *ᵥ (b j).ofLp) := by
    simpa [RCLike.re_to_real, star_trivial] using hP.eigenvalues_eq j
  rw [heig]
  exact hP_psd _

/-- **Uniform ellipticity of $T_m(A)$ on compact subsets of $\Gamma_k$**:
for $k \le N$, $m < k$, and any compact $K \subseteq \Gamma_k$, there exist
$0 < \lambda \le \Lambda$ such that
$\lambda \|\xi\|^2 \le \xi^\top T_m(A) \xi \le \Lambda \|\xi\|^2$ for all $A \in K$ and
$\xi \in \mathbb{R}^N$. -/
public theorem exists_uniform_ellipticity_newtonTensor_on_compact {k m : ℕ}
    (hkN : k ≤ N) (hm : m < k)
    {K : Set (Matrix (Fin N) (Fin N) ℝ)} (hK : IsCompact K)
    (hK_sub : ∀ A ∈ K, IsStrictKAdmKW k A) :
    ∃ lam Lam : ℝ, 0 < lam ∧ lam ≤ Lam ∧
      ∀ A ∈ K, ∀ ξ : Fin N → ℝ,
        lam * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (kwNewtonTensor m A *ᵥ ξ) ∧
        ξ ⬝ᵥ (kwNewtonTensor m A *ᵥ ξ) ≤ Lam * (ξ ⬝ᵥ ξ) := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, 1, one_pos, le_rfl, fun _ hA ↦ absurd hA (Set.notMem_empty _)⟩
  have hN_pos : 0 < N := by omega
  let S : Set (Fin N → ℝ) := {ξ | ξ ⬝ᵥ ξ = 1}
  have hS_ne : S.Nonempty := by
    refine ⟨Pi.single ⟨0, hN_pos⟩ (1 : ℝ), ?_⟩
    simp [S, dotProduct, Pi.single_apply]
  have hS_closed : IsClosed S := by
    refine isClosed_eq ?_ continuous_const
    simp only [dotProduct]
    exact continuous_finsetSum _ fun i _ ↦ (continuous_apply i).mul (continuous_apply i)
  have hS_sub : S ⊆ Set.pi Set.univ fun _ : Fin N ↦ Set.Icc (-1 : ℝ) 1 := by
    intro ξ hξ i _
    have hsq : (ξ i) ^ 2 ≤ 1 := by
      have h1 : (ξ i) ^ 2 ≤ ξ ⬝ᵥ ξ := by
        rw [dotProduct, sq]
        exact Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (ξ j)) (Finset.mem_univ i)
      linarith [show ξ ⬝ᵥ ξ = 1 from hξ]
    exact abs_le.mp (by nlinarith [sq_abs (ξ i)])
  have hS_comp : IsCompact S :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hS_closed hS_sub
  let q : Matrix (Fin N) (Fin N) ℝ × (Fin N → ℝ) → ℝ :=
    fun p ↦ p.2 ⬝ᵥ (kwNewtonTensor m p.1 *ᵥ p.2)
  have hq_cont : Continuous q := by
    simp only [q, dotProduct, Matrix.mulVec]
    have hT : Continuous (kwNewtonTensor (N := N) m) :=
      (contDiff_newtonTensor (r := (0 : WithTop ℕ∞)) m).continuous
    refine continuous_finsetSum _ fun i _ ↦
      ((continuous_apply i).comp continuous_snd).mul (continuous_finsetSum _ fun j _ ↦ ?_)
    exact (((continuous_apply j).comp ((continuous_apply i).comp (hT.comp continuous_fst))).mul
      ((continuous_apply j).comp continuous_snd))
  have hKS_comp : IsCompact (K ×ˢ S) := hK.prod hS_comp
  have hKS_ne : (K ×ˢ S).Nonempty := hKne.prod hS_ne
  obtain ⟨pmin, hpmin_mem, hpmin⟩ := hKS_comp.exists_isMinOn hKS_ne hq_cont.continuousOn
  obtain ⟨pmax, hpmax_mem, hpmax⟩ := hKS_comp.exists_isMaxOn hKS_ne hq_cont.continuousOn
  have hpmin_ne : pmin.2 ≠ 0 := by
    intro h0
    have h1 : pmin.2 ⬝ᵥ pmin.2 = 1 := hpmin_mem.2
    rw [h0, dotProduct_zero] at h1
    norm_num at h1
  have hlam_pos : 0 < q pmin :=
    newtonTensor_posDef_of_isStrictKAdmissible hkN (hK_sub pmin.1 hpmin_mem.1) hm pmin.2 hpmin_ne
  have hlam_le : q pmin ≤ q pmax := hpmin hpmax_mem
  refine ⟨q pmin, q pmax, hlam_pos, hlam_le, fun A hA ξ ↦ ?_⟩
  by_cases hξ : ξ = 0
  · subst hξ; simp
  · have hdot_pos : 0 < ξ ⬝ᵥ ξ := by
      have hex : ∃ i : Fin N, ξ i ≠ 0 := by
        by_contra hall; push Not at hall; exact hξ (funext hall)
      rcases hex with ⟨i₀, hi₀⟩
      have hterm : 0 < ξ i₀ * ξ i₀ := mul_self_pos.mpr hi₀
      exact lt_of_lt_of_le hterm (Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (ξ j))
        (Finset.mem_univ i₀))
    set r : ℝ := Real.sqrt (ξ ⬝ᵥ ξ)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hdot_pos
    set η : Fin N → ℝ := r⁻¹ • ξ
    have hη_mem : η ∈ S := by
      change (r⁻¹ • ξ) ⬝ᵥ (r⁻¹ • ξ) = 1
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq,
        inv_pow, Real.sq_sqrt hdot_pos.le, inv_mul_cancel₀ hdot_pos.ne']
    have hscale : ξ ⬝ᵥ (kwNewtonTensor m A *ᵥ ξ) = (ξ ⬝ᵥ ξ) * q (A, η) := by
      simp only [q, η, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      have hr2 : r ^ 2 = ξ ⬝ᵥ ξ := Real.sq_sqrt hdot_pos.le
      have hmul_eq : (ξ ⬝ᵥ ξ) * (r⁻¹ * (r⁻¹ * (ξ ⬝ᵥ (kwNewtonTensor m A *ᵥ ξ)))) =
          ((ξ ⬝ᵥ ξ) * (r ^ 2)⁻¹) * (ξ ⬝ᵥ (kwNewtonTensor m A *ᵥ ξ)) := by
        rw [sq, mul_inv]; ring
      rw [hmul_eq, hr2, mul_inv_cancel₀ hdot_pos.ne', one_mul]
    have hpair_mem : (A, η) ∈ K ×ˢ S := ⟨hA, hη_mem⟩
    rw [hscale]
    exact ⟨by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hpmin hpair_mem) hdot_pos.le,
      by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hpmax hpair_mem) hdot_pos.le⟩

end ConeAndConcavity

/-! ### 2. Eigenvalue Determinant Bound -/

section EigenvalueDetBound

variable {N : ℕ}

/-- **Eigenvalue determinant bound**: if $1 \le k \le N$, $H \succeq 0$ is real symmetric positive
semidefinite, $A > 0$, and $H - A I \notin \Gamma_k$, then
$\det H \le ((2^N + 2) A)^{N - k + 1} S_{k - 1}(H)$. -/
public theorem det_le_pow_mul_elemSymmMatrix_pred {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {H : Matrix (Fin N) (Fin N) ℝ} (hH : H.IsHermitian)
    (hpsd : ∀ ξ : Fin N → ℝ, 0 ≤ ξ ⬝ᵥ (H *ᵥ ξ)) {A : ℝ} (hA : 0 < A)
    (hnot : ¬ IsStrictKAdmKW k (H - A • 1)) :
    H.det ≤ (((2 : ℝ) ^ N + 2) * A) ^ (N - k + 1) * elemSymmMatrix (k - 1) H := by
  let lam : Fin N → ℝ := hH.eigenvalues
  have hlam_nn : ∀ i : Fin N, 0 ≤ lam i := fun i ↦ by
    have heig : lam i = (hH.eigenvectorBasis i).ofLp ⬝ᵥ (H *ᵥ (hH.eigenvectorBasis i).ofLp) := by
      simpa [lam, RCLike.re_to_real, star_trivial] using hH.eigenvalues_eq i
    rw [heig]
    exact hpsd _
  set M : ℝ := (2 : ℝ) ^ N + 2
  have hM1_gt : (2 : ℝ) ^ N < M - 1 := by dsimp only [M]; linarith
  have hM1_ge1 : (1 : ℝ) ≤ M - 1 := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ N := one_le_pow₀ (by norm_num)
    linarith
  have hM1_pos : 0 < M - 1 := lt_of_lt_of_le one_pos hM1_ge1
  let μ : Fin N → ℝ := fun i ↦ lam i - A
  have hS_shift : ∀ j : ℕ, elemSymmMatrix j (H - A • 1) =
      (Finset.univ.powersetCard j).sum fun t ↦ t.prod μ := fun j ↦ by
    have hchar : (H - A • 1).charpoly = ∏ i : Fin N, (Polynomial.X - C (μ i)) := by
      have h1 : (H - A • 1).charpoly = H.charpoly.comp (Polynomial.X + C A) := by
        rw [Matrix.charpoly, Matrix.charmatrix, Matrix.charpoly, Matrix.charmatrix]
        let φ : ℝ[X] →+* ℝ[X] := Polynomial.compRingHom (Polynomial.X + C A)
        have hmap : φ.mapMatrix (Matrix.scalar (Fin N) Polynomial.X - H.map C) =
            Matrix.scalar (Fin N) Polynomial.X - (H - A • 1).map C := by
          refine Matrix.ext fun i l ↦ ?_
          by_cases hil : i = l
          · subst hil
            simp [φ, RingHom.mapMatrix_apply, Matrix.scalar_apply]
            ring
          · simp [hil, φ, RingHom.mapMatrix_apply, Matrix.scalar_apply]
        have hdet := RingHom.map_det φ (Matrix.scalar (Fin N) Polynomial.X - H.map C)
        rw [hmap] at hdet
        simpa [φ] using hdet.symm
      rw [h1, hH.charpoly_eq, Polynomial.prod_comp]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp [μ, lam, sub_eq_add_neg, add_assoc]
    by_cases hjN : j ≤ N
    · rw [elemSymmMatrix_of_le hjN, hchar, ← Finset.esymm_map_val]
      set s : Multiset ℝ := Finset.univ.val.map μ
      have hcard : Multiset.card s = N := by simp [s]
      have hprod : (∏ i : Fin N, (Polynomial.X - C (μ i))) =
          (s.map fun a ↦ Polynomial.X - C a).prod := by
        rw [Finset.prod_eq_multiset_prod]; simp [s, Function.comp_def]
      rw [hprod, Multiset.prod_X_sub_C_coeff s (by omega), hcard, Nat.sub_sub_self hjN,
        ← mul_assoc, ← mul_pow]
      simp [s]
    · have hjgt : N < j := Nat.lt_of_not_ge hjN
      rw [elemSymmMatrix_of_gt hjgt,
        Finset.powersetCard_eq_empty.mpr (by simp [hjgt]), Finset.sum_empty]
  let S : Finset (Fin N) := Finset.univ.filter fun i ↦ M * A ≤ lam i
  have hS_card_lt : S.card < k := by
    by_contra hge
    push Not at hge
    apply hnot
    rw [isStrictKAdmKW_iff]
    refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
        star_trivial, Matrix.conjTranspose_one, hH], fun j hj1 hjk ↦ ?_⟩
    rw [hS_shift j]
    set U : Finset (Finset (Fin N)) := Finset.univ.powersetCard j
    set Upos : Finset (Finset (Fin N)) := U.filter fun t ↦ 0 ≤ t.prod μ
    set Uneg : Finset (Finset (Fin N)) := U.filter fun t ↦ ¬ 0 ≤ t.prod μ
    set Pj : ℝ := Upos.sum fun t ↦ t.prod μ
    set Nj : ℝ := Uneg.sum fun t ↦ -(t.prod μ)
    have hsplit : U.sum (fun t ↦ t.prod μ) = Pj - Nj := by
      rw [← Finset.sum_filter_add_sum_filter_not U (fun t ↦ 0 ≤ t.prod μ)]
      simp only [Pj, Nj, Upos, Uneg, Finset.sum_neg_distrib, sub_neg_eq_add]
    obtain ⟨t₀, ht₀S, ht₀card⟩ := Finset.exists_subset_card_eq (hjk.trans hge)
    have ht₀_pos : 0 < t₀.prod μ := Finset.prod_pos fun i hi ↦ by
      have hMA : M * A ≤ lam i := (Finset.mem_filter.mp (ht₀S hi)).2
      have : (M - 1) * A ≤ μ i := by dsimp only [μ]; linarith
      exact lt_of_lt_of_le (mul_pos hM1_pos hA) this
    have ht₀_mem : t₀ ∈ Upos := Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ t₀, ht₀card⟩, ht₀_pos.le⟩
    have hPj_pos : 0 < Pj := lt_of_lt_of_le ht₀_pos
      (Finset.single_le_sum (fun t ht ↦ (Finset.mem_filter.mp ht).2) ht₀_mem)
    have hterm_le : ∀ t ∈ Uneg, -(t.prod μ) ≤ (M - 1)⁻¹ * Pj := fun t ht ↦ by
      have htU : t ∈ U := (Finset.mem_filter.mp ht).1
      have ht_neg : t.prod μ < 0 := lt_of_not_ge (Finset.mem_filter.mp ht).2
      have ht_card : t.card = j := (Finset.mem_powersetCard.mp htU).2
      set tpos : Finset (Fin N) := t.filter fun i ↦ 0 ≤ μ i
      set tneg : Finset (Fin N) := t.filter fun i ↦ ¬ 0 ≤ μ i
      have hdisj : Disjoint tpos tneg := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
      have hunion : tpos ∪ tneg = t := Finset.filter_union_filter_not_eq _ _
      have hcard_sum : tpos.card + tneg.card = j := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion, ht_card]
      have htneg_pos : 1 ≤ tneg.card := by
        by_contra h0
        have hempty : tneg = ∅ := Finset.card_eq_zero.mp (by omega)
        have hnn : 0 ≤ t.prod μ := by
          rw [← hunion, hempty, Finset.union_empty]
          exact Finset.prod_nonneg fun i hi ↦ (Finset.mem_filter.mp hi).2
        linarith
      have hSdiff_card : tneg.card ≤ (S \ tpos).card := by
        have h1 : S.card - tpos.card ≤ (S \ tpos).card := Finset.le_card_sdiff tpos S
        omega
      obtain ⟨R, hRsub, hRcard⟩ := Finset.exists_subset_card_eq hSdiff_card
      have hdisjR : Disjoint tpos R :=
        Finset.disjoint_left.mpr fun i hi hR ↦ (Finset.mem_sdiff.mp (hRsub hR)).2 hi
      set t' : Finset (Fin N) := tpos ∪ R
      have ht'_card : t'.card = j := by
        rw [Finset.card_union_of_disjoint hdisjR, hRcard, hcard_sum]
      have ht'_nn : ∀ i ∈ t', 0 ≤ μ i := fun i hi ↦ by
        rcases Finset.mem_union.mp hi with h1 | h2
        · exact (Finset.mem_filter.mp h1).2
        · have hMA : M * A ≤ lam i :=
            (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hRsub h2)).1).2
          have : (M - 1) * A ≤ μ i := by dsimp only [μ]; linarith
          exact le_trans (mul_pos hM1_pos hA).le this
      have ht'_mem : t' ∈ Upos := Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ t', ht'_card⟩,
          Finset.prod_nonneg ht'_nn⟩
      have ht'_le_Pj : t'.prod μ ≤ Pj :=
        Finset.single_le_sum (fun s hs ↦ (Finset.mem_filter.mp hs).2) ht'_mem
      have htpos_nn : 0 ≤ tpos.prod μ :=
        Finset.prod_nonneg fun i hi ↦ (Finset.mem_filter.mp hi).2
      have hneg_abs : |tneg.prod μ| ≤ A ^ tneg.card := by
        rw [Finset.abs_prod]
        calc tneg.prod (fun i ↦ |μ i|)
            ≤ tneg.prod (fun _ ↦ A) := by
              gcongr with i hi
              have hlt : μ i < 0 := lt_of_not_ge (Finset.mem_filter.mp hi).2
              rw [abs_of_neg hlt]
              dsimp only [μ]
              linarith [hlam_nn i]
          _ = A ^ tneg.card := by simp
      have hR_ge : (M - 1) * A ^ tneg.card ≤ R.prod μ := by
        have h1 : ((M - 1) * A) ^ tneg.card ≤ R.prod μ := by
          calc ((M - 1) * A) ^ tneg.card
              = R.prod (fun _ ↦ (M - 1) * A) := by simp [hRcard]
            _ ≤ R.prod μ := by
                gcongr with i hi
                have hMA : M * A ≤ lam i :=
                  (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hRsub hi)).1).2
                dsimp only [μ]; linarith
        rw [mul_pow] at h1
        have hpow_ge : M - 1 ≤ (M - 1) ^ tneg.card := by
          simpa using pow_le_pow_right₀ hM1_ge1 htneg_pos
        exact le_trans (mul_le_mul_of_nonneg_right hpow_ge (pow_nonneg hA.le _)) h1
      have hprod_t : -(t.prod μ) = tpos.prod μ * |tneg.prod μ| := by
        have h1 : -(t.prod μ) = |t.prod μ| := (abs_of_neg ht_neg).symm
        rw [h1, ← hunion, Finset.prod_union hdisj, abs_mul, abs_of_nonneg htpos_nn]
      have hprod_t' : t'.prod μ = tpos.prod μ * R.prod μ := Finset.prod_union hdisjR
      have hkey : (M - 1) * (-(t.prod μ)) ≤ t'.prod μ := by
        rw [hprod_t, hprod_t']
        calc (M - 1) * (tpos.prod μ * |tneg.prod μ|)
            = tpos.prod μ * ((M - 1) * |tneg.prod μ|) := by ring
          _ ≤ tpos.prod μ * ((M - 1) * A ^ tneg.card) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hneg_abs hM1_pos.le) htpos_nn
          _ ≤ tpos.prod μ * R.prod μ := mul_le_mul_of_nonneg_left hR_ge htpos_nn
      have hmul := mul_le_mul_of_nonneg_left (hkey.trans ht'_le_Pj) (inv_pos.mpr hM1_pos).le
      rwa [← mul_assoc, inv_mul_cancel₀ hM1_pos.ne', one_mul] at hmul
    have hUneg_card : (Uneg.card : ℝ) ≤ (2 : ℝ) ^ N := by
      have hsub : Uneg ⊆ Finset.univ.powerset := fun t ht ↦
        Finset.mem_powerset.mpr (Finset.subset_univ t)
      have hle : Uneg.card ≤ 2 ^ N := by
        simpa [Finset.card_powerset, Fintype.card_fin] using Finset.card_le_card hsub
      exact_mod_cast hle
    have hNj_le : Nj ≤ (Uneg.card : ℝ) * ((M - 1)⁻¹ * Pj) := by
      calc Nj
          ≤ Uneg.sum (fun _ ↦ (M - 1)⁻¹ * Pj) := Finset.sum_le_sum hterm_le
        _ = (Uneg.card : ℝ) * ((M - 1)⁻¹ * Pj) := by simp [nsmul_eq_mul]
    have hNj_lt : Nj < Pj := by
      calc Nj
          ≤ (Uneg.card : ℝ) * ((M - 1)⁻¹ * Pj) := hNj_le
        _ ≤ (2 : ℝ) ^ N * ((M - 1)⁻¹ * Pj) :=
            mul_le_mul_of_nonneg_right hUneg_card (mul_nonneg (inv_pos.mpr hM1_pos).le hPj_pos.le)
        _ < (M - 1) * ((M - 1)⁻¹ * Pj) :=
            mul_lt_mul_of_pos_right hM1_gt (mul_pos (inv_pos.mpr hM1_pos) hPj_pos)
        _ = Pj := by rw [← mul_assoc, mul_inv_cancel₀ hM1_pos.ne', one_mul]
    linarith
  have hS_le : S.card ≤ k - 1 := by omega
  have hdiff_le : (k - 1) - S.card ≤ (Finset.univ \ S).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨E, hEsub, hEcard⟩ := Finset.exists_subset_card_eq hdiff_le
  have hSE_disj : Disjoint S E :=
    Finset.disjoint_left.mpr fun i hi hE ↦ (Finset.mem_sdiff.mp (hEsub hE)).2 hi
  set T : Finset (Fin N) := S ∪ E
  have hT_card : T.card = k - 1 := by
    rw [Finset.card_union_of_disjoint hSE_disj, hEcard]
    omega
  have hST : S ⊆ T := Finset.subset_union_left
  have hdet_eq : H.det = Finset.univ.prod lam := by
    rw [← elemSymmMatrix_self, elemSymmMatrix_eq_esymm_eigenvalues hH N]
    have hpc : Finset.univ.powersetCard N = {(Finset.univ : Finset (Fin N))} := by
      simpa [Fintype.card_fin] using Finset.powersetCard_self (Finset.univ : Finset (Fin N))
    rw [hpc, Finset.sum_singleton]
  have hcompl_card : (Finset.univ \ T).card = N - k + 1 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hT_card]
    omega
  have hcompl_le : (Finset.univ \ T).prod lam ≤ (M * A) ^ (N - k + 1) := by
    calc (Finset.univ \ T).prod lam
        ≤ (Finset.univ \ T).prod (fun _ ↦ M * A) := by
          simp only [Finset.prod_eq_multiset_prod]
          refine multiset_prod_le_prod' (Finset.univ \ T).val lam (fun _ ↦ M * A)
            (fun i _ ↦ hlam_nn i) fun i hi ↦ ?_
          have hiT : i ∉ T := (Finset.mem_sdiff.mp hi).2
          have hiS : i ∉ S := fun h ↦ hiT (hST h)
          have hlt : lam i < M * A := lt_of_not_ge fun h ↦
            hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
          exact hlt.le
      _ = (M * A) ^ (N - k + 1) := by rw [Finset.prod_const, hcompl_card]
  have hT_le : T.prod lam ≤ elemSymmMatrix (k - 1) H := by
    rw [elemSymmMatrix_eq_esymm_eigenvalues hH (k - 1)]
    exact Finset.single_le_sum (f := fun t : Finset (Fin N) ↦ t.prod lam)
      (fun t _ ↦ Finset.prod_nonneg fun i _ ↦ hlam_nn i)
      (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hT_card⟩)
  have hprod_split : Finset.univ.prod lam = T.prod lam * (Finset.univ \ T).prod lam := by
    rw [← Finset.prod_union Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset (Finset.subset_univ T)]
  rw [hdet_eq, hprod_split, mul_comm]
  exact mul_le_mul hcompl_le hT_le (Finset.prod_nonneg fun i _ ↦ hlam_nn i)
    (pow_nonneg (by positivity) _)

end EigenvalueDetBound

end TauCeti.PDE
