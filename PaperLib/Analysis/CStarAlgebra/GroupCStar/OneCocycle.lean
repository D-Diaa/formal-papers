/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CStarAlgebra.GroupCStar.RealSOS
public import TauCeti.GroupTheory.Amenable.DiscreteFoelner

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Orthogonal 1-Cocycles, Schoenberg's Theorem, and Augmentation Archimedean Closure

This module develops the theory of orthogonal 1-cocycles attached to positive self-adjoint
functionals on the real augmentation ideal `GroupAlgebraSOS.realAugIdeal G`: Schoenberg's
positive-definiteness theorem for cocycle exponential kernels, the GNS 1-cocycle construction,
Ozawa's augmentation Archimedean closure equivalence, structural rigidity of harmonic 1-cocycles,
and the existence of proper 1-cocycles on finitely generated amenable discrete groups.

## Main declarations

* `GroupAlgebraSOS.IsOneCocycle`, `GroupAlgebraSOS.IsHarmonicCocycle`,
  `GroupAlgebraSOS.functionalOfOneCocycle`: 1-cocycles for orthogonal group representations,
  harmonic 1-cocycles, and the associated positive self-adjoint functional on `realAugIdeal G`.
* `GroupAlgebraSOS.schoenberg_exp_posSemidef`: Schoenberg's theorem showing that
  `(g, h) ↦ exp (-t * ‖b (g⁻¹ * h)‖ ^ 2)` is positive semidefinite for every 1-cocycle `b` and
  `t > 0`.
* `GroupAlgebraSOS.exists_gns_oneCocycle`,
  `GroupAlgebraSOS.functional_eq_zero_iff_laplacian_eq_zero`: GNS realization of positive
  self-adjoint functionals on `realAugIdeal G` via 1-cocycles and faithful detection by
  `combinatorialLaplacian S`.
* `GroupAlgebraSOS.mem_augArchimedeanClosure_iff`: Ozawa's four-way equivalence between
  Archimedean closure in `augSosCone G`, positivity on positive functionals on `realAugIdeal G`,
  positivity in `CStarAlgebra.FullGroupCStar G`, and membership in `archimedeanSosClosure G`.
* `GroupAlgebraSOS.cocycle_factors_through_normal`, `GroupAlgebraSOS.harmonic_cocycle_center`,
  `GroupAlgebraSOS.harmonic_cocycle_abelian_isAddHom`: rigidity of harmonic 1-cocycles under
  normal subgroups, group centers, and abelian groups.
* `GroupAlgebraSOS.exists_proper_oneCocycle_of_fg_amenable`: every finitely generated amenable
  discrete group admits a proper orthogonal 1-cocycle.
* `GroupAlgebraSOS.int_harmonicCocycle_witness`: concrete positive and negative witnesses for
  `IsOneCocycle` and `IsHarmonicCocycle`.
-/

@[expose] public section

universe u

noncomputable section

namespace GroupAlgebraSOS

open scoped GroupStarAlgebra ComplexOrder InnerProductSpace Pointwise symmDiff

/-! ### 1-Cocycles, Schoenberg's Theorem, and Ozawa's Augmentation Closure -/

section OneCocyclesAndSchoenberg

variable {G : Type u} [Group G]

/-- A map `b : G → H` is a **1-cocycle** for an orthogonal representation
`σ : G →* (H ≃ₗᵢ[ℝ] H)` on a real inner product space `H` if `b (g * h) = b g + σ g (b h)` for
all `g, h : G`. -/
def IsOneCocycle {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (σ : G →* (H ≃ₗᵢ[ℝ] H)) (b : G → H) : Prop := ∀ g h : G, b (g * h) = b g + σ g (b h)

/-- Definitional characterization of `IsOneCocycle`. -/
theorem isOneCocycle_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (σ : G →* (H ≃ₗᵢ[ℝ] H)) (b : G → H) :
    IsOneCocycle σ b ↔ ∀ g h : G, b (g * h) = b g + σ g (b h) := Iff.rfl

/-- A 1-cocycle `b` is **harmonic** with respect to `S : Finset G` if `∑ s ∈ S, b s = 0`. -/
def IsHarmonicCocycle {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S : Finset G) (σ : G →* (H ≃ₗᵢ[ℝ] H)) (b : G → H) : Prop :=
  IsOneCocycle σ b ∧ ∑ s ∈ S, b s = 0

/-- Definitional characterization of `IsHarmonicCocycle`. -/
theorem isHarmonicCocycle_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S : Finset G) (σ : G →* (H ≃ₗᵢ[ℝ] H)) (b : G → H) :
    IsHarmonicCocycle S σ b ↔ IsOneCocycle σ b ∧ ∑ s ∈ S, b s = 0 := Iff.rfl

section CocycleAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {σ : G →* (H ≃ₗᵢ[ℝ] H)} {b : G → H}

/-- Every 1-cocycle vanishes at `1`. -/
theorem IsOneCocycle.map_one (hb : IsOneCocycle σ b) : b 1 = 0 := by
  have h := hb 1 1
  rw [mul_one, σ.map_one, LinearIsometryEquiv.coe_one, id_eq] at h
  exact left_eq_add.mp h

/-- Inversion identity for a 1-cocycle: `b g⁻¹ = - σ g⁻¹ (b g)`. -/
theorem IsOneCocycle.map_inv (hb : IsOneCocycle σ b) (g : G) : b g⁻¹ = -σ g⁻¹ (b g) := by
  have h := hb g⁻¹ g; rw [inv_mul_cancel, hb.map_one] at h; exact eq_neg_of_add_eq_zero_left h.symm

/-- Norm preservation under inversion for a 1-cocycle: `‖b g⁻¹‖ = ‖b g‖`. -/
theorem IsOneCocycle.norm_map_inv (hb : IsOneCocycle σ b) (g : G) : ‖b g⁻¹‖ = ‖b g‖ := by
  rw [hb.map_inv, norm_neg, LinearIsometryEquiv.norm_map]

/-- Translation distance formula for a 1-cocycle: `‖b (g⁻¹ * h)‖ = ‖b h - b g‖`. -/
theorem IsOneCocycle.norm_inv_mul (hb : IsOneCocycle σ b) (g h : G) :
    ‖b (g⁻¹ * h)‖ = ‖b h - b g‖ := by
  have h1 := hb g (g⁻¹ * h); rw [mul_inv_cancel_left] at h1
  rw [← (σ g).norm_map, eq_sub_of_add_eq' h1.symm]

/-- Squared-norm cocycle polarization identity:
`‖b (g⁻¹ * h)‖ ^ 2 = ‖b g‖ ^ 2 + ‖b h‖ ^ 2 - 2 * ⟪b g, b h⟫_ℝ`. -/
theorem IsOneCocycle.norm_inv_mul_sq (hb : IsOneCocycle σ b) (g h : G) :
    ‖b (g⁻¹ * h)‖ ^ 2 = ‖b g‖ ^ 2 + ‖b h‖ ^ 2 - 2 * ⟪b g, b h⟫_ℝ := by
  rw [hb.norm_inv_mul, norm_sub_sq_real, real_inner_comm]; ring

private lemma tendsto_finset_sum_aux {α β : Type*} [AddCommMonoid β] [TopologicalSpace β]
    [ContinuousAdd β] {l : Filter α} {ι : Type*} (s : Finset ι) (f : ι → α → β) (a : ι → β)
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (a i))) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma real_symm_quadForm_nonneg {ι : Type*} [Fintype ι]
    (M : ι → ι → ℝ) (hsym : ∀ i j, M i j = M j i)
    (hnonneg : ∀ r : ι → ℝ, 0 ≤ ∑ i, ∑ j, r i * M i j * r j) (c : ι → ℂ) :
    0 ≤ ∑ i, ∑ j, star (c i) * (M i j : ℂ) * c j := by
  have heq : ∑ i, ∑ j, star (c i) * (M i j : ℂ) * c j =
      ((∑ i, ∑ j, (c i).re * M i j * (c j).re +
        ∑ i, ∑ j, (c i).im * M i j * (c j).im : ℝ) : ℂ) := by
    apply Complex.ext
    · simp only [Complex.re_sum, Complex.ofReal_re, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re,
        Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]; ring
    · simp only [Complex.im_sum, Complex.ofReal_im]
      have hswap : ∑ i, ∑ j, (c i).im * M i j * (c j).re =
          ∑ i, ∑ j, (c i).re * M i j * (c j).im := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hsym j i]; ring
      have hzero : ∑ i, ∑ j, ((c i).re * (c j).im - (c i).im * (c j).re) * M i j = 0 := by
        have hsplit : ∑ i, ∑ j, ((c i).re * (c j).im - (c i).im * (c j).re) * M i j =
            (∑ i, ∑ j, (c i).re * M i j * (c j).im) - ∑ i, ∑ j, (c i).im * M i j * (c j).re := by
          simp_rw [sub_mul, Finset.sum_sub_distrib]
          congr 1 <;> exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hsplit, hswap, sub_self]
      rw [← hzero]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re,
        Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  rw [heq, Complex.nonneg_iff]
  exact ⟨add_nonneg (hnonneg fun i ↦ (c i).re) (hnonneg fun i ↦ (c i).im), rfl⟩

omit [Group G] in
private lemma cocycle_gram_quadForm_nonneg (b : G → H) (t : ℝ) (ht : 0 < t)
    {ι : Type} [Fintype ι] (v : ι → G) (r : ι → ℝ) :
    0 ≤ ∑ i : ι, ∑ j : ι, r i * (2 * t * ⟪b (v i), b (v j)⟫_ℝ) * r j := by
  have h1 := (TauCeti.posSemidef_iff_finite_sum.{0, u, 0}.mp
    (TauCeti.posSemidef_gram ℝ b)).2 v r
  have hrew : ∑ i : ι, ∑ j : ι, r i * (2 * t * ⟪b (v i), b (v j)⟫_ℝ) * r j =
      (2 * t) * ∑ i : ι, ∑ j : ι, star (r i) * Matrix.gram ℝ b (v i) (v j) * r j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [star_trivial, Matrix.gram_apply]; ring
  rw [hrew]; exact mul_nonneg (by positivity) h1

/-- **Schoenberg's theorem for 1-cocycles**: for any 1-cocycle `b : G → H` of an orthogonal
representation and any `t > 0`, the kernel `(g, h) ↦ exp (-t * ‖b (g⁻¹ * h)‖ ^ 2)` is positive
semidefinite over `ℂ`. -/
theorem schoenberg_exp_posSemidef (hb : IsOneCocycle σ b) {t : ℝ} (ht : 0 < t) :
    (Matrix.of fun g h : G ↦ (Real.exp (-t * ‖b (g⁻¹ * h)‖ ^ 2) : ℂ)).PosSemidef := by
  let K : G → G → ℂ := fun g h ↦ ((2 * t * ⟪b g, b h⟫_ℝ : ℝ) : ℂ)
  have hK : Matrix.PosSemidef K := by
    rw [TauCeti.posSemidef_iff_finite_sum.{0, u, 0}]
    refine ⟨fun g h ↦ by simp [K, real_inner_comm], fun {ι} _ v c ↦ ?_⟩
    exact real_symm_quadForm_nonneg (fun i j ↦ 2 * t * ⟪b (v i), b (v j)⟫_ℝ)
      (fun i j ↦ by rw [real_inner_comm]) (fun r ↦ cocycle_gram_quadForm_nonneg b t ht v r) c
  have hexpK : Matrix.PosSemidef (fun g h : G ↦ (Real.exp (2 * t * ⟪b g, b h⟫_ℝ) : ℂ)) := by
    rw [TauCeti.posSemidef_iff_finite_sum.{0, u, 0}]
    refine ⟨fun g h ↦ by rw [Complex.star_def, Complex.conj_ofReal, real_inner_comm],
      fun {ι} _ v c ↦ ?_⟩
    have hsum_part (N : ℕ) :
        0 ≤ ∑ i, ∑ j, star (c i) *
          (∑ k ∈ Finset.range N, ((k.factorial : ℝ)⁻¹ : ℂ) * K (v i) (v j) ^ k) * c j := by
      have hrew :
          ∑ i, ∑ j, star (c i) *
            (∑ k ∈ Finset.range N, ((k.factorial : ℝ)⁻¹ : ℂ) * K (v i) (v j) ^ k) * c j =
          ∑ k ∈ Finset.range N, ((k.factorial : ℝ)⁻¹ : ℂ) *
            ∑ i, ∑ j, star (c i) * K (v i) (v j) ^ k * c j := by
        calc ∑ i, ∑ j, star (c i) *
              (∑ k ∈ Finset.range N, ((k.factorial : ℝ)⁻¹ : ℂ) * K (v i) (v j) ^ k) * c j
            = ∑ i, ∑ j, ∑ k ∈ Finset.range N,
                ((k.factorial : ℝ)⁻¹ : ℂ) * (star (c i) * K (v i) (v j) ^ k * c j) :=
              Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
                rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
          _ = ∑ i, ∑ k ∈ Finset.range N, ∑ j,
                ((k.factorial : ℝ)⁻¹ : ℂ) * (star (c i) * K (v i) (v j) ^ k * c j) :=
              Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
          _ = ∑ k ∈ Finset.range N, ∑ i, ∑ j,
                ((k.factorial : ℝ)⁻¹ : ℂ) *
                  (star (c i) * K (v i) (v j) ^ k * c j) := Finset.sum_comm
          _ = ∑ k ∈ Finset.range N, ((k.factorial : ℝ)⁻¹ : ℂ) *
                ∑ i, ∑ j, star (c i) * K (v i) (v j) ^ k * c j :=
              Finset.sum_congr rfl fun k _ ↦ by simp_rw [← Finset.mul_sum]
      rw [hrew]; refine Finset.sum_nonneg fun k _ ↦ ?_
      have hk := (TauCeti.posSemidef_iff_finite_sum.{0, u, 0}.mp (hK.hadamard_pow k)).2 v c
      have hfac : (0 : ℂ) ≤ (((k.factorial : ℝ)⁻¹ : ℝ) : ℂ) :=
        Complex.nonneg_iff.mpr ⟨inv_nonneg.mpr (Nat.cast_nonneg _), rfl⟩
      simpa using mul_nonneg hfac hk
    have htend_entry (i j : ι) :
        Filter.Tendsto
          (fun N : ℕ ↦ ∑ k ∈ Finset.range N, ((k.factorial : ℝ)⁻¹ : ℂ) * K (v i) (v j) ^ k)
          Filter.atTop (nhds (Real.exp (2 * t * ⟪b (v i), b (v j)⟫_ℝ) : ℂ)) := by
      have h1 : HasSum (fun k : ℕ ↦ (K (v i) (v j)) ^ k / (k.factorial : ℂ))
          (Complex.exp (K (v i) (v j))) := by
        rw [Complex.exp_eq_exp_ℂ]; exact NormedSpace.expSeries_div_hasSum_exp (K (v i) (v j))
      have heq_fn :
          (fun N : ℕ ↦ ∑ k ∈ Finset.range N, ((k.factorial : ℝ)⁻¹ : ℂ) * K (v i) (v j) ^ k) =
          fun N : ℕ ↦ ∑ k ∈ Finset.range N, (K (v i) (v j)) ^ k / (k.factorial : ℂ) := by
        ext N; exact Finset.sum_congr rfl fun k _ ↦ by simp [div_eq_inv_mul]
      rw [heq_fn, show ((Real.exp (2 * t * ⟪b (v i), b (v j)⟫_ℝ) : ℝ) : ℂ) =
          Complex.exp (K (v i) (v j)) by simp [K, Complex.ofReal_exp]]
      exact h1.tendsto_sum_nat
    have htend : Filter.Tendsto
        (fun N : ℕ ↦ ∑ i : ι, ∑ j : ι, star (c i) *
          (∑ k ∈ Finset.range N, ((k.factorial : ℝ)⁻¹ : ℂ) * K (v i) (v j) ^ k) * c j)
        Filter.atTop
        (nhds (∑ i : ι, ∑ j : ι, star (c i) * (Real.exp (2 * t * ⟪b (v i), b (v j)⟫_ℝ) : ℂ) *
          c j)) :=
      tendsto_finset_sum_aux Finset.univ _ _ fun i _ ↦
        tendsto_finset_sum_aux Finset.univ _ _ fun j _ ↦
          (tendsto_const_nhds.mul (htend_entry i j)).mul tendsto_const_nhds
    have hre : 0 ≤ (∑ i : ι, ∑ j : ι,
        star (c i) * (Real.exp (2 * t * ⟪b (v i), b (v j)⟫_ℝ) : ℂ) * c j).re :=
      isClosed_Ici.mem_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp htend)
        (Filter.Eventually.of_forall fun N ↦ (Complex.nonneg_iff.mp (hsum_part N)).1)
    have him : (∑ i : ι, ∑ j : ι,
        star (c i) * (Real.exp (2 * t * ⟪b (v i), b (v j)⟫_ℝ) : ℂ) * c j).im = 0 := by
      have him_tend : Filter.Tendsto (fun N : ℕ ↦ (∑ i : ι, ∑ j : ι, star (c i) *
          (∑ k ∈ Finset.range N, ((k.factorial : ℝ)⁻¹ : ℂ) * K (v i) (v j) ^ k) * c j).im)
          Filter.atTop (nhds 0) :=
        Filter.Tendsto.congr' (Filter.Eventually.of_forall fun N ↦
          (Complex.nonneg_iff.mp (hsum_part N)).2) tendsto_const_nhds
      exact tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp htend) him_tend
    exact Complex.nonneg_iff.mpr ⟨hre, him.symm⟩
  let d : G → ℂ := fun g ↦ (Real.exp (-t * ‖b g‖ ^ 2) : ℂ)
  have hprod := (TauCeti.posSemidef_rankOne d).hadamard hexpK
  convert hprod using 1; ext g h
  change (Real.exp (-t * ‖b (g⁻¹ * h)‖ ^ 2) : ℂ) =
    (star (d g) * d h) * (Real.exp (2 * t * ⟪b g, b h⟫_ℝ) : ℂ)
  simp only [d, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 2; rw [hb.norm_inv_mul_sq]; ring

omit [InnerProductSpace ℝ H] in
/-- The positive self-adjoint linear functional `φ_b : realAugIdeal G →ₗ[ℝ] ℝ` attached to any
1-cocycle `b : G → H` via `φ_b (1 - single g 1) = (1 / 2) * ‖b g‖ ^ 2`. -/
def functionalOfOneCocycle (b : G → H) : realAugIdeal G →ₗ[ℝ] ℝ where
  toFun x := -(1 / 2 : ℝ) * (x : MonoidAlgebra ℝ G).coeff.sum fun g r ↦ r * ‖b g‖ ^ 2
  map_add' x y := by
    have hadd : ((x + y : realAugIdeal G) : MonoidAlgebra ℝ G).coeff =
        (x : MonoidAlgebra ℝ G).coeff + (y : MonoidAlgebra ℝ G).coeff := rfl
    rw [hadd, Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by ring), mul_add]
  map_smul' c x := by
    have hsmul : ((c • x : realAugIdeal G) : MonoidAlgebra ℝ G).coeff =
        c • (x : MonoidAlgebra ℝ G).coeff := rfl
    rw [hsmul, Finsupp.sum_smul_index' (fun _ ↦ by simp)]
    simp only [RingHom.id_apply, smul_eq_mul, mul_assoc, ← Finsupp.mul_sum]; ring

omit [InnerProductSpace ℝ H] in
/-- Definitional formula for `functionalOfOneCocycle b`. -/
theorem functionalOfOneCocycle_def (b : G → H) (x : realAugIdeal G) :
    functionalOfOneCocycle b x =
      -(1 / 2 : ℝ) * (x : MonoidAlgebra ℝ G).coeff.sum fun g r ↦ r * ‖b g‖ ^ 2 := rfl

omit [InnerProductSpace ℝ H] in
/-- Zero cocycle induces the zero functional on `realAugIdeal G`. -/
@[simp, grind =] theorem functionalOfOneCocycle_zero :
    functionalOfOneCocycle (0 : G → H) = 0 := by
  ext x; simp [functionalOfOneCocycle_def]

/-- Evaluation of `functionalOfOneCocycle b` on `1 - single g 1`. -/
theorem functionalOfOneCocycle_one_sub_single (hb : IsOneCocycle σ b) (g : G) :
    functionalOfOneCocycle b ⟨1 - MonoidAlgebra.single g 1, one_sub_single_mem_realAugIdeal g⟩ =
      (1 / 2 : ℝ) * ‖b g‖ ^ 2 := by
  have h1 : ((1 : MonoidAlgebra ℝ G) - MonoidAlgebra.single g 1).coeff =
      Finsupp.single (1 : G) (1 : ℝ) + Finsupp.single g (-1) := by
    ext k; simp [MonoidAlgebra.one_def, sub_eq_add_neg]
  rw [functionalOfOneCocycle_def, h1,
    Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by ring)]
  simp only [Finsupp.sum_single_index, zero_mul, hb.map_one, norm_zero, sq, mul_zero, zero_add]
  ring

/-- `functionalOfOneCocycle b` is self-adjoint on `realAugIdeal G`. -/
theorem functionalOfOneCocycle_star (hb : IsOneCocycle σ b) (x : realAugIdeal G) :
    functionalOfOneCocycle b ⟨star (x : MonoidAlgebra ℝ G), star_mem_realAugIdeal x.2⟩ =
      functionalOfOneCocycle b x := by
  have hmem : ∀ y : MonoidAlgebra ℝ G,
      (star y).coeff.sum (fun g r ↦ r * ‖b g‖ ^ 2) = y.coeff.sum (fun g r ↦ r * ‖b g‖ ^ 2) := by
    intro y; induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add y₁ y₂ hy₁ hy₂ =>
      have h1 : (star (y₁ + y₂)).coeff = (star y₁).coeff + (star y₂).coeff := by rw [star_add]; rfl
      have h2 : (y₁ + y₂).coeff = y₁.coeff + y₂.coeff := rfl
      rw [h1, h2, Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by ring),
        Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by ring), hy₁, hy₂]
    | single g r =>
      have h1 : (star (MonoidAlgebra.single g r)).coeff = Finsupp.single g⁻¹ r := by
        rw [MonoidAlgebra.star_single_of_group, star_trivial]; rfl
      have h2 : (MonoidAlgebra.single g r).coeff = Finsupp.single g r := rfl
      rw [h1, h2, Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
        hb.norm_map_inv]
  rw [functionalOfOneCocycle_def, functionalOfOneCocycle_def, hmem]

/-- `functionalOfOneCocycle b` computes inner products of cocycle linear combinations:
`φ_b ((1 - g)^* (1 - h)) = ⟪b g, b h⟫_ℝ`. -/
theorem functionalOfOneCocycle_star_one_sub_mul (hb : IsOneCocycle σ b) (g h : G) :
    functionalOfOneCocycle b
      ⟨star (1 - MonoidAlgebra.single g (1 : ℝ)) * (1 - MonoidAlgebra.single h (1 : ℝ)),
        mul_mem_realAugIdeal_left _ (one_sub_single_mem_realAugIdeal h)⟩ = ⟪b g, b h⟫_ℝ := by
  have hsub :
      (⟨star (1 - MonoidAlgebra.single g (1 : ℝ)) * (1 - MonoidAlgebra.single h (1 : ℝ)),
        mul_mem_realAugIdeal_left _ (one_sub_single_mem_realAugIdeal h)⟩ : realAugIdeal G) =
      ⟨1 - MonoidAlgebra.single g⁻¹ 1, one_sub_single_mem_realAugIdeal g⁻¹⟩ +
      ⟨1 - MonoidAlgebra.single h 1, one_sub_single_mem_realAugIdeal h⟩ -
      ⟨1 - MonoidAlgebra.single (g⁻¹ * h) 1, one_sub_single_mem_realAugIdeal (g⁻¹ * h)⟩ := by
    apply Subtype.ext
    change star (1 - MonoidAlgebra.single g (1 : ℝ)) * (1 - MonoidAlgebra.single h (1 : ℝ)) =
      (1 - MonoidAlgebra.single g⁻¹ 1) + (1 - MonoidAlgebra.single h 1) -
        (1 - MonoidAlgebra.single (g⁻¹ * h) 1)
    rw [star_sub, star_one, MonoidAlgebra.star_single_of_group, star_one,
      sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one,
      MonoidAlgebra.single_mul_single, mul_one]
    abel
  rw [hsub, map_sub, map_add, functionalOfOneCocycle_one_sub_single hb,
    functionalOfOneCocycle_one_sub_single hb, functionalOfOneCocycle_one_sub_single hb,
    hb.norm_map_inv, hb.norm_inv_mul_sq]
  ring

/-- `functionalOfOneCocycle b` is nonnegative on squares `star a * a` for `a ∈ realAugIdeal G`. -/
theorem functionalOfOneCocycle_star_mul_self_nonneg (hb : IsOneCocycle σ b)
    {a : MonoidAlgebra ℝ G} (ha : a ∈ realAugIdeal G) :
    0 ≤ functionalOfOneCocycle b ⟨star a * a, mul_mem_realAugIdeal_left _ ha⟩ := by
  have ha_eq := eq_sum_one_sub_single_of_mem_realAugIdeal ha
  let v : H := ∑ g ∈ a.coeff.support, (-a.coeff g) • b g
  have hprod : (⟨star a * a, mul_mem_realAugIdeal_left _ ha⟩ : realAugIdeal G) =
      ∑ g ∈ a.coeff.support, ∑ h ∈ a.coeff.support, ((-a.coeff g) * (-a.coeff h)) •
        ⟨star (1 - MonoidAlgebra.single g (1 : ℝ)) * (1 - MonoidAlgebra.single h (1 : ℝ)),
          mul_mem_realAugIdeal_left _ (one_sub_single_mem_realAugIdeal h)⟩ := by
    apply Subtype.ext; push_cast; conv_lhs => rw [ha_eq]
    rw [star_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun h _ ↦ by
      rw [star_smul, star_trivial (-a.coeff g), smul_mul_smul_comm]
  have heq : functionalOfOneCocycle b ⟨star a * a, mul_mem_realAugIdeal_left _ ha⟩ = ‖v‖ ^ 2 := by
    rw [hprod, map_sum]
    simp_rw [map_sum, map_smul, functionalOfOneCocycle_star_one_sub_mul hb, smul_eq_mul]
    rw [← real_inner_self_eq_norm_sq]
    simp only [v, sum_inner, inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun h _ ↦ by rw [real_inner_comm]; ring
  rw [heq]; positivity

end CocycleAlgebra

/-! ### GNS 1-Cocycle Construction from a Positive Functional on `realAugIdeal G` -/

private lemma gns_kernel_quadForm_nonneg (φ : realAugIdeal G →ₗ[ℝ] ℝ)
    (hpos : ∀ x : realAugIdeal G,
      0 ≤ φ ⟨star (x : MonoidAlgebra ℝ G) * x, mul_mem_realAugIdeal_left _ x.2⟩)
    {ι : Type*} [Fintype ι] (v : ι → G) (c : ι → ℝ) :
    0 ≤ ∑ i : ι, ∑ j : ι, star (c i) *
      φ ⟨star (1 - MonoidAlgebra.single (v i) (1 : ℝ)) *
          (1 - MonoidAlgebra.single (v j) (1 : ℝ)),
        mul_mem_realAugIdeal_left _ (one_sub_single_mem_realAugIdeal (v j))⟩ * c j := by
  let a : realAugIdeal G :=
    ∑ i : ι, c i • ⟨1 - MonoidAlgebra.single (v i) 1, one_sub_single_mem_realAugIdeal (v i)⟩
  have ha_coe : (a : MonoidAlgebra ℝ G) =
      ∑ i : ι, c i • ((1 : MonoidAlgebra ℝ G) - MonoidAlgebra.single (v i) 1) := by simp [a]
  have hprod : (⟨star (a : MonoidAlgebra ℝ G) * a, mul_mem_realAugIdeal_left _ a.2⟩ :
        realAugIdeal G) =
      ∑ i : ι, ∑ j : ι, (c i * c j) •
        ⟨star (1 - MonoidAlgebra.single (v i) (1 : ℝ)) * (1 - MonoidAlgebra.single (v j) (1 : ℝ)),
          mul_mem_realAugIdeal_left _ (one_sub_single_mem_realAugIdeal (v j))⟩ := by
    apply Subtype.ext; push_cast; rw [ha_coe, star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [star_smul, star_trivial (c i), smul_mul_smul_comm]
  have ha : φ ⟨star (a : MonoidAlgebra ℝ G) * a, mul_mem_realAugIdeal_left _ a.2⟩ =
      ∑ i : ι, ∑ j : ι, star (c i) *
        φ ⟨star (1 - MonoidAlgebra.single (v i) (1 : ℝ)) *
            (1 - MonoidAlgebra.single (v j) (1 : ℝ)),
          mul_mem_realAugIdeal_left _ (one_sub_single_mem_realAugIdeal (v j))⟩ * c j := by
    rw [hprod, map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul, star_trivial (c i)]; ring
  rw [← ha]; exact hpos a

private lemma gns_kernel_posSemidef (φ : realAugIdeal G →ₗ[ℝ] ℝ)
    (hsa : ∀ x : realAugIdeal G,
      φ ⟨star (x : MonoidAlgebra ℝ G), star_mem_realAugIdeal x.2⟩ = φ x)
    (hpos : ∀ x : realAugIdeal G,
      0 ≤ φ ⟨star (x : MonoidAlgebra ℝ G) * x, mul_mem_realAugIdeal_left _ x.2⟩) :
    (Matrix.of fun g h : G ↦
      φ ⟨star (1 - MonoidAlgebra.single g (1 : ℝ)) * (1 - MonoidAlgebra.single h (1 : ℝ)),
        mul_mem_realAugIdeal_left _ (one_sub_single_mem_realAugIdeal h)⟩).PosSemidef := by
  change Matrix.PosSemidef fun g h : G ↦
    φ ⟨star (1 - MonoidAlgebra.single g (1 : ℝ)) * (1 - MonoidAlgebra.single h (1 : ℝ)),
      mul_mem_realAugIdeal_left _ (one_sub_single_mem_realAugIdeal h)⟩
  rw [TauCeti.posSemidef_iff_finite_sum.{0, u, 0}]
  refine ⟨fun g h ↦ ?_, fun {ι} _ v c ↦ gns_kernel_quadForm_nonneg φ hpos v c⟩
  simp only [star_trivial]; rw [← hsa]; congr 1; apply Subtype.ext; simp [star_mul]

/-- **GNS 1-cocycle construction**: every positive self-adjoint linear functional
`φ : realAugIdeal G →ₗ[ℝ] ℝ` is realized by a real Hilbert space `H` (in universe `u`), an
orthogonal representation `σ : G →* (H ≃ₗᵢ[ℝ] H)`, and a 1-cocycle `b : G → H`. -/
theorem exists_gns_oneCocycle (φ : realAugIdeal G →ₗ[ℝ] ℝ)
    (hsa : ∀ x : realAugIdeal G,
      φ ⟨star (x : MonoidAlgebra ℝ G), star_mem_realAugIdeal x.2⟩ = φ x)
    (hpos : ∀ x : realAugIdeal G,
      0 ≤ φ ⟨star (x : MonoidAlgebra ℝ G) * x, mul_mem_realAugIdeal_left _ x.2⟩) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (σ : G →* (H ≃ₗᵢ[ℝ] H)) (b : G → H),
      IsOneCocycle σ b ∧ (∀ x : realAugIdeal G, φ x = functionalOfOneCocycle b x) ∧
      (∀ g : G, φ ⟨1 - MonoidAlgebra.single g 1, one_sub_single_mem_realAugIdeal g⟩ =
        (1 / 2 : ℝ) * ‖b g‖ ^ 2) ∧
      (∀ S : Finset G, φ ⟨combinatorialLaplacian S, combinatorialLaplacian_mem_realAugIdeal S⟩ =
        (1 / 2 : ℝ) * ∑ s ∈ S, ‖b s‖ ^ 2) ∧
      (∀ S : Finset G, (∀ s ∈ S, s⁻¹ ∈ S) →
        φ ⟨combinatorialLaplacian S ^ 2,
          mul_mem_realAugIdeal_left _ (combinatorialLaplacian_mem_realAugIdeal S)⟩ =
          ‖∑ s ∈ S, b s‖ ^ 2) := by
  let hK := gns_kernel_posSemidef φ hsa hpos
  let H := hK.KolmogorovSpace; let b : G → H := hK.kolmogorovFeature
  have hinner (g h : G) : ⟪b g, b h⟫_ℝ =
      φ ⟨star (1 - MonoidAlgebra.single g (1 : ℝ)) * (1 - MonoidAlgebra.single h (1 : ℝ)),
        mul_mem_realAugIdeal_left _ (one_sub_single_mem_realAugIdeal h)⟩ :=
    hK.inner_kolmogorovFeature g h
  have hb1 : b 1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp <| by
    rw [← real_inner_self_eq_norm_sq, hinner 1 1]
    have hsub : (⟨star (1 - MonoidAlgebra.single 1 (1 : ℝ)) * (1 - MonoidAlgebra.single 1 (1 : ℝ)),
        mul_mem_realAugIdeal_left _ (one_sub_single_mem_realAugIdeal 1)⟩ : realAugIdeal G) = 0 :=
      Subtype.ext (by simp [MonoidAlgebra.one_def])
    rw [hsub, map_zero])
  have hshift_inner (g x y : G) : ⟪b (g * x) - b g, b (g * y) - b g⟫_ℝ = ⟪b x, b y⟫_ℝ := by
    have hsub (z : G) : ((1 : MonoidAlgebra ℝ G) - MonoidAlgebra.single (g * z) 1) -
        (1 - MonoidAlgebra.single g 1) =
        MonoidAlgebra.single g 1 * (1 - MonoidAlgebra.single z 1) := by
      rw [mul_sub, mul_one, MonoidAlgebra.single_mul_single, mul_one]; abel
    rw [inner_sub_left, inner_sub_right, inner_sub_right, hinner, hinner, hinner, hinner, hinner,
      ← map_sub, ← map_sub, ← map_sub]
    congr 1; apply Subtype.ext; push_cast
    rw [← show star ((1 - MonoidAlgebra.single (g * x) (1 : ℝ)) -
            (1 - MonoidAlgebra.single g (1 : ℝ))) *
          ((1 - MonoidAlgebra.single (g * y) (1 : ℝ)) - (1 - MonoidAlgebra.single g (1 : ℝ))) =
        star (1 - MonoidAlgebra.single x (1 : ℝ)) * (1 - MonoidAlgebra.single y (1 : ℝ)) by
      rw [hsub x, hsub y, star_mul, MonoidAlgebra.star_single_of_group, star_one, mul_assoc,
        ← mul_assoc (MonoidAlgebra.single g⁻¹ (1 : ℝ)) (MonoidAlgebra.single g (1 : ℝ)),
        MonoidAlgebra.single_mul_single, inv_mul_cancel, mul_one, ← MonoidAlgebra.one_def, one_mul]]
    simp only [star_sub, sub_mul, mul_sub]; abel
  have hshift_dense (g : G) :
      (Submodule.span ℝ (Set.range fun x ↦ b (g * x) - b g)).topologicalClosure = ⊤ := by
    have hspan_eq : Submodule.span ℝ (Set.range fun x ↦ b (g * x) - b g) =
        Submodule.span ℝ (Set.range b) := by
      refine le_antisymm ?_ ?_
      · refine Submodule.span_le.mpr ?_
        rintro _ ⟨x, rfl⟩
        exact Submodule.sub_mem _ (Submodule.subset_span ⟨g * x, rfl⟩)
          (Submodule.subset_span ⟨g, rfl⟩)
      · refine Submodule.span_le.mpr ?_
        rintro _ ⟨y, rfl⟩
        have hbg : -b g ∈ Submodule.span ℝ (Set.range fun x ↦ b (g * x) - b g) := by
          have heq : b (g * g⁻¹) - b g = -b g := by rw [mul_inv_cancel, hb1, zero_sub]
          exact heq ▸ Submodule.subset_span ⟨g⁻¹, rfl⟩
        have hdiff : b y - b g ∈ Submodule.span ℝ (Set.range fun x ↦ b (g * x) - b g) := by
          have heq : b (g * (g⁻¹ * y)) - b g = b y - b g := by rw [mul_inv_cancel_left]
          exact heq ▸ Submodule.subset_span ⟨g⁻¹ * y, rfl⟩
        rw [show b y = (b y - b g) - (-b g) by abel]; exact Submodule.sub_mem _ hdiff hbg
    rw [hspan_eq]; exact hK.kolmogorovFeature_dense
  let T : G → (H ≃ₗᵢ[ℝ] H) := fun g ↦
    hK.kolmogorovEquiv (fun x ↦ b (g * x) - b g)
      (fun x y ↦ (hshift_inner g x y).trans (hinner x y)) (hshift_dense g)
  have hT_apply (g x : G) : T g (b x) = b (g * x) - b g := hK.kolmogorovEquiv_apply _ _ _ x
  have hdense : Dense (Submodule.span ℝ (Set.range b) : Set H) :=
    Submodule.dense_iff_topologicalClosure_eq_top.mpr hK.kolmogorovFeature_dense
  have hT_ext (A B : H ≃ₗᵢ[ℝ] H) (hAB : ∀ x : G, A (b x) = B (b x)) : A = B :=
    LinearIsometryEquiv.ext fun v ↦ DFunLike.congr_fun
      (ContinuousLinearMap.ext_on hdense (by rintro _ ⟨x, rfl⟩; exact hAB x) :
        A.toContinuousLinearEquiv.toContinuousLinearMap =
          B.toContinuousLinearEquiv.toContinuousLinearMap) v
  let σ : G →* (H ≃ₗᵢ[ℝ] H) :=
    { toFun := T
      map_one' := hT_ext _ _ fun x ↦ by rw [hT_apply, one_mul, hb1, sub_zero]; rfl
      map_mul' := fun g k ↦ hT_ext _ _ fun x ↦ by
        change T (g * k) (b x) = T g (T k (b x))
        rw [hT_apply, hT_apply, map_sub, hT_apply, hT_apply, mul_assoc]; abel }
  have hcocycle : IsOneCocycle σ b := fun g h ↦ by
    change b (g * h) = b g + T g (b h); rw [hT_apply]; abel
  have hphi_one_sub (g : G) :
      φ ⟨1 - MonoidAlgebra.single g 1, one_sub_single_mem_realAugIdeal g⟩ =
        (1 / 2 : ℝ) * ‖b g‖ ^ 2 := by
    let e_g : realAugIdeal G := ⟨1 - MonoidAlgebra.single g 1, one_sub_single_mem_realAugIdeal g⟩
    have hnorm : ‖b g‖ ^ 2 =
        φ ⟨star (e_g : MonoidAlgebra ℝ G) * e_g, mul_mem_realAugIdeal_left _ e_g.2⟩ := by
      rw [← real_inner_self_eq_norm_sq, hinner g g]
    have hsub : (⟨star (e_g : MonoidAlgebra ℝ G) * e_g, mul_mem_realAugIdeal_left _ e_g.2⟩ :
        realAugIdeal G) = e_g + ⟨star (e_g : MonoidAlgebra ℝ G), star_mem_realAugIdeal e_g.2⟩ := by
      apply Subtype.ext
      change star (1 - MonoidAlgebra.single g (1 : ℝ)) * (1 - MonoidAlgebra.single g (1 : ℝ)) =
        (1 - MonoidAlgebra.single g (1 : ℝ)) + star (1 - MonoidAlgebra.single g (1 : ℝ))
      rw [star_sub, star_one, MonoidAlgebra.star_single_of_group, star_one,
        sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, MonoidAlgebra.single_mul_single,
        inv_mul_cancel, mul_one, ← MonoidAlgebra.one_def]
      abel
    rw [hnorm, hsub, map_add, hsa e_g]; ring
  have hphi_eq (x : realAugIdeal G) : φ x = functionalOfOneCocycle b x := by
    rcases x with ⟨x, hx⟩
    have hsub : (⟨x, hx⟩ : realAugIdeal G) = ∑ g ∈ x.coeff.support,
        (-x.coeff g) • ⟨1 - MonoidAlgebra.single g 1, one_sub_single_mem_realAugIdeal g⟩ :=
      Subtype.ext (by simpa using eq_sum_one_sub_single_of_mem_realAugIdeal hx)
    rw [hsub, map_sum, map_sum]
    exact Finset.sum_congr rfl fun g _ ↦ by
      rw [map_smul, map_smul, hphi_one_sub g, functionalOfOneCocycle_one_sub_single hcocycle g]
  have hphi_lap (S : Finset G) :
      φ ⟨combinatorialLaplacian S, combinatorialLaplacian_mem_realAugIdeal S⟩ =
        (1 / 2 : ℝ) * ∑ s ∈ S, ‖b s‖ ^ 2 := by
    have hsub :
        (⟨combinatorialLaplacian S, combinatorialLaplacian_mem_realAugIdeal S⟩ : realAugIdeal G) =
        (1 / 2 : ℝ) • ∑ s ∈ S,
          ⟨star (1 - MonoidAlgebra.single s (1 : ℝ)) * (1 - MonoidAlgebra.single s (1 : ℝ)),
            mul_mem_realAugIdeal_left _ (one_sub_single_mem_realAugIdeal s)⟩ :=
      Subtype.ext (by simp [combinatorialLaplacian_def])
    rw [hsub, map_smul, map_sum, smul_eq_mul]
    congr 1; exact Finset.sum_congr rfl fun s _ ↦ by rw [← hinner s s, real_inner_self_eq_norm_sq]
  have hphi_lap_sq (S : Finset G) (hSsym : ∀ s ∈ S, s⁻¹ ∈ S) :
      φ ⟨combinatorialLaplacian S ^ 2,
          mul_mem_realAugIdeal_left _ (combinatorialLaplacian_mem_realAugIdeal S)⟩ =
        ‖∑ s ∈ S, b s‖ ^ 2 := by
    have hlap : combinatorialLaplacian S =
        ∑ s ∈ S, ((1 : MonoidAlgebra ℝ G) - MonoidAlgebra.single s 1) := by
      rw [combinatorialLaplacian_eq_sub_sum hSsym, Finset.sum_sub_distrib, Finset.sum_const,
        ← Nat.cast_smul_eq_nsmul ℝ]
    have hsq : combinatorialLaplacian S ^ 2 = ∑ s ∈ S, ∑ t ∈ S,
        star (1 - MonoidAlgebra.single s (1 : ℝ)) * (1 - MonoidAlgebra.single t (1 : ℝ)) := by
      rw [sq]; conv_lhs => lhs; rw [← star_combinatorialLaplacian S]
      rw [hlap, star_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun s _ ↦ Finset.mul_sum _ _ _
    have hsub :
        (⟨combinatorialLaplacian S ^ 2,
          mul_mem_realAugIdeal_left _ (combinatorialLaplacian_mem_realAugIdeal S)⟩ :
            realAugIdeal G) =
        ∑ s ∈ S, ∑ t ∈ S,
          ⟨star (1 - MonoidAlgebra.single s (1 : ℝ)) * (1 - MonoidAlgebra.single t (1 : ℝ)),
            mul_mem_realAugIdeal_left _ (one_sub_single_mem_realAugIdeal t)⟩ :=
      Subtype.ext (by simpa using hsq)
    rw [hsub, map_sum]; simp_rw [map_sum, ← hinner]
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    exact Finset.sum_congr rfl fun s _ ↦ (inner_sum _ _ _).symm
  exact ⟨H, inferInstance, inferInstance, inferInstance, σ, b, hcocycle, hphi_eq, hphi_one_sub,
    hphi_lap, hphi_lap_sq⟩

/-- A positive self-adjoint functional `φ` on `realAugIdeal G` vanishes on
`combinatorialLaplacian S` for a generating set `S` if and only if `φ = 0`. -/
theorem functional_eq_zero_iff_laplacian_eq_zero {S : Finset G}
    (hSgen : Subgroup.closure (S : Set G) = ⊤) (φ : realAugIdeal G →ₗ[ℝ] ℝ)
    (hsa : ∀ x : realAugIdeal G, φ ⟨star (x : MonoidAlgebra ℝ G), star_mem_realAugIdeal x.2⟩ = φ x)
    (hpos : ∀ x : realAugIdeal G,
      0 ≤ φ ⟨star (x : MonoidAlgebra ℝ G) * x, mul_mem_realAugIdeal_left _ x.2⟩) :
    φ ⟨combinatorialLaplacian S, combinatorialLaplacian_mem_realAugIdeal S⟩ = 0 ↔ φ = 0 := by
  refine ⟨fun hlap0 ↦ ?_, fun h ↦ by simp [h]⟩
  obtain ⟨H, _, _, _, σ, b, hb, hφeq, _, hφlap, _⟩ := exists_gns_oneCocycle φ hsa hpos
  rw [hφlap S] at hlap0
  have hsum0 : ∑ s ∈ S, ‖b s‖ ^ 2 = 0 := by linarith
  have hbS : ∀ s ∈ S, b s = 0 := fun s hs ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun t _ ↦ sq_nonneg _).mp hsum0 s hs))
  have hb_all : ∀ g : G, b g = 0 := fun g ↦
    Subgroup.closure_induction (p := fun g _ ↦ b g = 0) hbS hb.map_one
      (fun x y _ _ hx hy ↦ by rw [hb x y, hx, hy, map_zero, add_zero])
      (fun x _ hx ↦ by rw [hb.map_inv, hx, map_zero, neg_zero]) (hSgen ▸ Subgroup.mem_top g)
  ext x; rw [hφeq x, functionalOfOneCocycle_def]; simp [hb_all]

/-- **Ozawa's augmentation Archimedean closure theorem**: for a finite generating set `S` of `G`
and a hermitian element `x ∈ realAugIdeal G`, the following are equivalent:
1. `∀ ε > 0, x + ε • combinatorialLaplacian S ∈ augSosCone G`.
2. `0 ≤ φ x` for every positive self-adjoint linear functional `φ` on `realAugIdeal G`.
3. `0 ≤ CStarAlgebra.realToFullGroupCStar G x`.
4. `x ∈ archimedeanSosClosure G`. -/
theorem mem_augArchimedeanClosure_iff {S : Finset G} (hSgen : Subgroup.closure (S : Set G) = ⊤)
    {x : MonoidAlgebra ℝ G} (hxI : x ∈ realAugIdeal G) (hxsa : star x = x) :
    List.TFAE [
      ∀ ε > (0 : ℝ), x + ε • combinatorialLaplacian S ∈ augSosCone G,
      ∀ φ : realAugIdeal G →ₗ[ℝ] ℝ,
        (∀ a : realAugIdeal G, φ ⟨star (a : MonoidAlgebra ℝ G), star_mem_realAugIdeal a.2⟩ = φ a) →
        (∀ a : realAugIdeal G,
          0 ≤ φ ⟨star (a : MonoidAlgebra ℝ G) * a, mul_mem_realAugIdeal_left _ a.2⟩) →
        0 ≤ φ ⟨x, hxI⟩,
      0 ≤ CStarAlgebra.realToFullGroupCStar G x,
      x ∈ archimedeanSosClosure G
    ] := by
  tfae_have 1 ↔ 2 := by
    have harch := orderUnit_archimedean_iff
      (combinatorialLaplacian_isOrderUnit_augIdeal hSgen) ⟨x, hxI, hxsa⟩
    constructor
    · intro h1 φ _ hpos
      refine harch.mp h1
        (φ.comp (Submodule.inclusion (inf_le_left : hermitianAugIdeal G ≤ realAugIdeal G))) ?_
      rintro ⟨y, hyI, _⟩ ⟨n, f, hf, rfl⟩
      have hsum : (⟨∑ i : Fin n, star (f i) * f i, hyI⟩ : realAugIdeal G) =
          ∑ i : Fin n, ⟨star (f i) * f i, mul_mem_realAugIdeal_left _ (hf i)⟩ :=
        Subtype.ext (by simp)
      change 0 ≤ φ ⟨∑ i : Fin n, star (f i) * f i, hyI⟩
      rw [hsum, map_sum]; exact Finset.sum_nonneg fun i _ ↦ hpos ⟨f i, hf i⟩
    · intro h2; refine harch.mpr fun ψ hψ ↦ ?_
      let symMap : realAugIdeal G →ₗ[ℝ] hermitianAugIdeal G :=
        { toFun := fun a ↦ ⟨(1 / 2 : ℝ) • ((a : MonoidAlgebra ℝ G) + star (a : MonoidAlgebra ℝ G)),
            (realAugIdeal G).smul_mem _ ((realAugIdeal G).add_mem a.2 (star_mem_realAugIdeal a.2)),
            by simp [star_add, add_comm]⟩
          map_add' := fun a b ↦ Subtype.ext <| by simp [star_add, smul_add]; abel
          map_smul' := fun r a ↦ Subtype.ext <| by simp [star_smul, smul_add, smul_smul, mul_comm] }
      let φ : realAugIdeal G →ₗ[ℝ] ℝ := ψ.comp symMap
      have hφ_herm : ∀ y : hermitianAugIdeal G, φ ⟨y.1, y.2.1⟩ = ψ y := fun ⟨y, hyI, hysa⟩ ↦ by
        change ψ ⟨(1 / 2 : ℝ) • (y + star y), _⟩ = ψ ⟨y, hyI, hysa⟩
        congr 1; apply Subtype.ext; have hy_sa : star y = y := hysa
        change (1 / 2 : ℝ) • (y + star y) = y
        rw [hy_sa, ← two_smul ℝ y, smul_smul,
          one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), one_smul]
      have hφ_sa : ∀ a : realAugIdeal G,
          φ ⟨star (a : MonoidAlgebra ℝ G), star_mem_realAugIdeal a.2⟩ = φ a := fun a ↦ by
        change ψ ⟨(1 / 2 : ℝ) • (star (a : MonoidAlgebra ℝ G) + star (star _)), _⟩ =
          ψ ⟨(1 / 2 : ℝ) • ((a : MonoidAlgebra ℝ G) + star _), _⟩
        congr 1; apply Subtype.ext
        change (1 / 2 : ℝ) • (star (a : MonoidAlgebra ℝ G) + star (star (a : MonoidAlgebra ℝ G))) =
          (1 / 2 : ℝ) • ((a : MonoidAlgebra ℝ G) + star (a : MonoidAlgebra ℝ G))
        rw [star_star, add_comm]
      rw [← hφ_herm ⟨x, hxI, hxsa⟩]
      refine h2 φ hφ_sa fun a ↦ ?_
      have hsq : (⟨star (a : MonoidAlgebra ℝ G) * a, mul_mem_realAugIdeal_left _ a.2,
          by simp [star_mul]⟩ : hermitianAugIdeal G) ∈ hermitianAugSosCone G :=
        star_mul_self_mem_augSosCone a.2
      rw [hφ_herm ⟨star (a : MonoidAlgebra ℝ G) * a, mul_mem_realAugIdeal_left _ a.2,
        by simp [star_mul]⟩]
      exact hψ _ hsq
  tfae_have 1 → 3 := fun h1 ↦ by
    have htend : Filter.Tendsto (fun n : ℕ ↦ CStarAlgebra.realToFullGroupCStar G
        (x + (1 / ((n : ℝ) + 1)) • combinatorialLaplacian S))
        Filter.atTop (nhds (CStarAlgebra.realToFullGroupCStar G x)) := by
      have h0 : Filter.Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1) : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [map_add, map_smul, zero_smul, add_zero] using
        (tendsto_const_nhds.add (h0.smul tendsto_const_nhds) :
          Filter.Tendsto (fun n : ℕ ↦ CStarAlgebra.realToFullGroupCStar G x +
            (1 / ((n : ℝ) + 1) : ℝ) •
              CStarAlgebra.realToFullGroupCStar G (combinatorialLaplacian S))
            Filter.atTop (nhds (CStarAlgebra.realToFullGroupCStar G x +
              (0 : ℝ) • CStarAlgebra.realToFullGroupCStar G (combinatorialLaplacian S))))
    exact isClosed_Ici.mem_of_tendsto htend (Filter.Eventually.of_forall fun n ↦
      (mem_archimedeanSosClosure_iff_nonneg_fullGroupCStar
        (star_eq_self_of_mem_sosCone (mem_augSosCone_iff.mp (h1 _ (by positivity))).2)).mp
        ⟨star_eq_self_of_mem_sosCone (mem_augSosCone_iff.mp (h1 _ (by positivity))).2,
          fun δ hδ ↦ (sosCone _).add_mem (mem_augSosCone_iff.mp (h1 _ (by positivity))).2
            ((sosCone _).smul_mem hδ one_mem_sosCone)⟩)
  tfae_have 3 → 2 := fun h3 φ hsa hpos ↦ by
    obtain ⟨H, _, _, _, σ, b, hb, hφeq, _, _, _⟩ := exists_gns_oneCocycle φ hsa hpos
    have happrox (t : ℝ) (ht : 0 < t) :
        0 ≤ (1 / (2 * t)) * x.coeff.sum (fun g r ↦ r * Real.exp (-t * ‖b g‖ ^ 2)) := by
      let f : G → ℂ := fun g ↦ (Real.exp (-t * ‖b g‖ ^ 2) : ℂ)
      have hpsd : (Matrix.of fun g h : G ↦ f (g⁻¹ * h)).PosSemidef :=
        schoenberg_exp_posSemidef hb ht
      let Φ : MonoidAlgebra ℝ G →ₗ[ℝ] ℝ :=
        { toFun := fun a ↦ a.coeff.sum fun g r ↦ r * Real.exp (-t * ‖b g‖ ^ 2)
          map_add' := fun a₁ a₂ ↦ Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by ring)
          map_smul' := fun c a ↦ by
            change (c • a.coeff).sum (fun g r ↦ r * Real.exp (-t * ‖b g‖ ^ 2)) = _
            rw [Finsupp.sum_smul_index' (fun _ ↦ by simp)]
            simp only [RingHom.id_apply, smul_eq_mul, mul_assoc, ← Finsupp.mul_sum] }
      let π := hpsd.gnsRepresentation; have hπ := hpsd.isUnitary_gnsRepresentation
      let ξ := hpsd.gnsVector 1
      have hgen (g : G) : ⟪ξ, π g ξ⟫_ℂ = (Φ (MonoidAlgebra.single g 1) : ℂ) := by
        rw [hpsd.inner_gnsVector_one_gnsRepresentation g]
        change (Real.exp (-t * ‖b g‖ ^ 2) : ℂ) =
          (((Finsupp.single g (1 : ℝ)).sum fun k r ↦ r * Real.exp (-t * ‖b k‖ ^ 2) : ℝ) : ℂ)
        simp
      have hind : ∀ a : MonoidAlgebra ℝ G,
          ⟪ξ, CStarAlgebra.fullGroupCStarRep π hπ (CStarAlgebra.realToFullGroupCStar G a) ξ⟫_ℂ =
            (Φ a : ℂ) := by
        intro a; induction a using MonoidAlgebra.induction_linear with
        | zero => simp
        | add a₁ a₂ ha₁ ha₂ =>
          simp only [map_add, add_apply, inner_add_right, ha₁, ha₂, Complex.ofReal_add]
        | single g r =>
          rw [CStarAlgebra.fullGroupCStarRep_realToFullGroupCStar_single, smul_apply,
            inner_smul_right, hgen g, show MonoidAlgebra.single g r =
              r • MonoidAlgebra.single g (1 : ℝ) by
                rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one],
            map_smul, smul_eq_mul, Complex.ofReal_mul]
      have hnonneg : 0 ≤ ⟪ξ, CStarAlgebra.fullGroupCStarRep π hπ
          (CStarAlgebra.realToFullGroupCStar G x) ξ⟫_ℂ :=
        (CStarAlgebra.FullGroupCStar.nonneg_iff_forall_unitary_rep_inner _).mp h3
          hpsd.gnsSpace π hπ ξ
      rw [hind x, Complex.nonneg_iff] at hnonneg
      exact mul_nonneg (by positivity) hnonneg.1
    have hcoeff_sum : ∑ g ∈ x.coeff.support, x.coeff g = 0 := by
      have h0 := mem_realAugIdeal_iff.mp hxI
      conv_lhs at h0 => rw [← MonoidAlgebra.sum_coeff_single x, Finsupp.sum, map_sum]
      simpa only [MonoidAlgebra.augmentation_single] using h0
    have hterm_tend (g : G) :
        Filter.Tendsto (fun t : ℝ ↦ x.coeff g * ((Real.exp (-t * ‖b g‖ ^ 2) - 1) / (2 * t)))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (x.coeff g * (-(1 / 2 : ℝ) * ‖b g‖ ^ 2))) := by
      have hderiv : HasDerivAt (fun t : ℝ ↦ Real.exp (-t * ‖b g‖ ^ 2)) (-(‖b g‖ ^ 2)) 0 := by
        have hlin : HasDerivAt (fun t : ℝ ↦ -(‖b g‖ ^ 2) * t) (-(‖b g‖ ^ 2)) 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-(‖b g‖ ^ 2))
        have hexp := (Real.hasDerivAt_exp (-(‖b g‖ ^ 2) * 0)).comp 0 hlin
        refine hexp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_) |>.congr_deriv ?_
        · simp [mul_comm]
        · simp
      have hslope := hderiv.tendsto_slope_zero_right
      have hdiv : Filter.Tendsto (fun t : ℝ ↦ ((Real.exp (-t * ‖b g‖ ^ 2) - 1) / (2 * t)))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(1 / 2 : ℝ) * ‖b g‖ ^ 2)) := by
        have hhalf := (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul hslope
        have heq_fn : (fun t : ℝ ↦ (1 / 2 : ℝ) * t⁻¹ •
            (Real.exp (-(0 + t) * ‖b g‖ ^ 2) - Real.exp (-0 * ‖b g‖ ^ 2))) =
            fun t : ℝ ↦ ((Real.exp (-t * ‖b g‖ ^ 2) - 1) / (2 * t)) := by
          ext t; simp only [smul_eq_mul, zero_add, neg_zero, zero_mul, Real.exp_zero]; ring
        rw [heq_fn, show (1 / 2 : ℝ) * -(‖b g‖ ^ 2) = -(1 / 2 : ℝ) * ‖b g‖ ^ 2 by ring] at hhalf
        exact hhalf
      simpa [mul_assoc] using (tendsto_const_nhds.mul hdiv)
    have htend : Filter.Tendsto
        (fun t : ℝ ↦ (1 / (2 * t)) * x.coeff.sum (fun g r ↦ r * Real.exp (-t * ‖b g‖ ^ 2)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (functionalOfOneCocycle b ⟨x, hxI⟩)) := by
      have hsum_tend := tendsto_finset_sum_aux x.coeff.support _ _ fun g _ ↦ hterm_tend g
      have hlim : ∑ g ∈ x.coeff.support, x.coeff g * (-(1 / 2 : ℝ) * ‖b g‖ ^ 2) =
          functionalOfOneCocycle b ⟨x, hxI⟩ := by
        rw [functionalOfOneCocycle_def, Finsupp.sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun g _ ↦ by ring
      rw [hlim] at hsum_tend
      refine hsum_tend.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun t _ ↦ ?_)
      change ∑ g ∈ x.coeff.support, x.coeff g * ((Real.exp (-t * ‖b g‖ ^ 2) - 1) / (2 * t)) =
        (1 / (2 * t)) * ∑ g ∈ x.coeff.support, x.coeff g * Real.exp (-t * ‖b g‖ ^ 2)
      have hsub : ∑ g ∈ x.coeff.support, x.coeff g * ((Real.exp (-t * ‖b g‖ ^ 2) - 1) / (2 * t)) =
          (∑ g ∈ x.coeff.support, (1 / (2 * t)) * (x.coeff g * Real.exp (-t * ‖b g‖ ^ 2))) -
          (1 / (2 * t)) * ∑ g ∈ x.coeff.support, x.coeff g := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun g _ ↦ by ring
      rw [hsub, hcoeff_sum, mul_zero, sub_zero, Finset.mul_sum]
    rw [hφeq ⟨x, hxI⟩]
    exact isClosed_Ici.mem_of_tendsto htend
      (Filter.eventually_of_mem self_mem_nhdsWithin fun t (ht : 0 < t) ↦ happrox t ht)
  tfae_have 3 ↔ 4 := (mem_archimedeanSosClosure_iff_nonneg_fullGroupCStar hxsa).symm
  tfae_finish

end OneCocyclesAndSchoenberg

/-! ### Rigidity of Harmonic 1-Cocycles -/

section HarmonicRigidity

variable {G : Type u} [Group G] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- If a 1-cocycle `b` vanishes on a normal subgroup `N`, then `N` acts trivially on
`Submodule.span ℝ (Set.range b)`. -/
theorem cocycle_factors_through_normal {σ : G →* (H ≃ₗᵢ[ℝ] H)} {b : G → H}
    (hb : IsOneCocycle σ b) (N : Subgroup G) [hNnorm : N.Normal] (hN : ∀ n ∈ N, b n = 0) :
    ∀ n ∈ N, ∀ v ∈ Submodule.span ℝ (Set.range b), σ n v = v := by
  intro n hn v hv
  refine Submodule.span_induction ?_ (by simp)
    (fun x y _ _ hx hy ↦ by rw [map_add, hx, hy]) (fun r x _ hx ↦ by rw [map_smul, hx]) hv
  rintro _ ⟨g, rfl⟩
  have hconj : g⁻¹ * n * g ∈ N := by simpa [mul_assoc] using hNnorm.conj_mem n hn g⁻¹
  have h1 := hb n g; have h2 := hb g (g⁻¹ * n * g)
  rw [show g * (g⁻¹ * n * g) = n * g by group, hN _ hconj, map_zero, add_zero] at h2
  rw [hN n hn, zero_add] at h1; rw [← h1, h2]

private lemma eq_of_sum_eq_card_smul_and_norm_eq {ι : Type*} (S : Finset ι)
    (v : H) (w : ι → H) (hnorm : ∀ s ∈ S, ‖w s‖ = ‖v‖)
    (hsum : ∑ s ∈ S, w s = (S.card : ℝ) • v) : ∀ s ∈ S, w s = v := by
  have hsq : ∑ s ∈ S, ‖v - w s‖ ^ 2 = 0 := by
    have hexpand : ∑ s ∈ S, ‖v - w s‖ ^ 2 =
        (S.card : ℝ) * ‖v‖ ^ 2 - 2 * ⟪v, ∑ s ∈ S, w s⟫_ℝ + ∑ s ∈ S, ‖w s‖ ^ 2 := by
      rw [show ∑ s ∈ S, ‖v - w s‖ ^ 2 = ∑ s ∈ S, (‖v‖ ^ 2 - 2 * ⟪v, w s⟫_ℝ + ‖w s‖ ^ 2) from
          Finset.sum_congr rfl fun s _ ↦ norm_sub_sq_real v (w s),
        Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum, ← inner_sum]
    have hwnorm : ∑ s ∈ S, ‖w s‖ ^ 2 = (S.card : ℝ) * ‖v‖ ^ 2 := by
      rw [Finset.sum_congr rfl fun s hs ↦ by rw [hnorm s hs], Finset.sum_const, nsmul_eq_mul]
    rw [hexpand, hsum, inner_smul_right, real_inner_self_eq_norm_sq, hwnorm]; ring
  intro s hs
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun t _ ↦ sq_nonneg _).mp hsq s hs)))).symm

/-- **Central rigidity of harmonic 1-cocycles**: if `b` is a harmonic 1-cocycle for a finite
generating set `S`, then `Subgroup.center G` acts trivially on `Submodule.span ℝ (Set.range b)`
and `G` acts trivially on `Submodule.span ℝ (b '' Subgroup.center G)`. -/
theorem harmonic_cocycle_center {S : Finset G} (hSgen : Subgroup.closure (S : Set G) = ⊤)
    {σ : G →* (H ≃ₗᵢ[ℝ] H)} {b : G → H} (hb : IsHarmonicCocycle S σ b) :
    (∀ z ∈ Subgroup.center G, ∀ v ∈ Submodule.span ℝ (Set.range b), σ z v = v) ∧
    (∀ g : G, ∀ v ∈ Submodule.span ℝ (b '' (Subgroup.center G : Set G)), σ g v = v) := by
  have hcomm (g : G) {z : G} (hz : z ∈ Subgroup.center G) :
      b g - σ z (b g) = b z - σ g (b z) := by
    have h1 := hb.1 g z; have h2 := hb.1 z g
    rw [Subgroup.mem_center_iff.mp hz g] at h1
    have h3 : σ g (b z) + b g = σ z (b g) + b z := by
      rw [add_comm (σ g (b z)), add_comm (σ z (b g))]; exact h1.symm.trans h2
    exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm (b g), add_comm (b z)]; exact h3)
  have hG_fix_z (g : G) {z : G} (hz : z ∈ Subgroup.center G) : σ g (b z) = b z := by
    have hS_fix : ∀ s ∈ S, σ s (b z) = b z := by
      have hsum : ∑ s ∈ S, σ s (b z) = (S.card : ℝ) • b z := by
        have hdiff : (S.card : ℝ) • b z - ∑ s ∈ S, σ s (b z) = 0 := by
          calc (S.card : ℝ) • b z - ∑ s ∈ S, σ s (b z)
              = ∑ s ∈ S, (b z - σ s (b z)) := by
                rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
            _ = ∑ s ∈ S, (b s - σ z (b s)) := Finset.sum_congr rfl fun s _ ↦ (hcomm s hz).symm
            _ = ∑ s ∈ S, b s - σ z (∑ s ∈ S, b s) := by rw [Finset.sum_sub_distrib, map_sum]
            _ = 0 := by rw [hb.2, map_zero, sub_zero]
        exact (sub_eq_zero.mp hdiff).symm
      exact eq_of_sum_eq_card_smul_and_norm_eq S (b z) (fun s ↦ σ s (b z))
        (fun s _ ↦ (σ s).norm_map (b z)) hsum
    refine Subgroup.closure_induction (p := fun g _ ↦ σ g (b z) = b z) hS_fix (by simp)
      (fun x y _ _ hx hy ↦ by
        rw [map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply, hy, hx])
      (fun x _ hx ↦ by
        have h := congrArg (σ x⁻¹) hx
        rw [← Function.comp_apply (f := σ x⁻¹) (g := σ x), ← LinearIsometryEquiv.coe_mul,
          ← map_mul, inv_mul_cancel, map_one, LinearIsometryEquiv.coe_one, id_eq] at h
        exact h.symm)
      (hSgen ▸ Subgroup.mem_top g)
  refine ⟨fun z hz v hv ↦ ?_, fun g v hv ↦ ?_⟩
  · refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy ↦ by rw [map_add, hx, hy])
      (fun r x _ hx ↦ by rw [map_smul, hx]) hv
    rintro _ ⟨g, rfl⟩; have h := hcomm g hz; rw [hG_fix_z g hz, sub_self] at h
    exact (sub_eq_zero.mp h).symm
  · refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy ↦ by rw [map_add, hx, hy])
      (fun r x _ hx ↦ by rw [map_smul, hx]) hv
    rintro _ ⟨z, hz, rfl⟩; exact hG_fix_z g hz

/-- Every harmonic 1-cocycle on a finitely generated commutative group is an additive
homomorphism: `b (g * h) = b g + b h`. -/
theorem harmonic_cocycle_abelian_isAddHom {A : Type u} [CommGroup A]
    {S : Finset A} (hSgen : Subgroup.closure (S : Set A) = ⊤)
    {σ : A →* (H ≃ₗᵢ[ℝ] H)} {b : A → H} (hb : IsHarmonicCocycle S σ b) (g h : A) :
    b (g * h) = b g + b h := by
  have hcent : g ∈ Subgroup.center A := Subgroup.mem_center_iff.mpr fun k ↦ mul_comm k g
  have hfix := (harmonic_cocycle_center hSgen hb).1 g hcent (b h) (Submodule.subset_span ⟨h, rfl⟩)
  rw [hb.1 g h, hfix]

end HarmonicRigidity

/-! ### Proper 1-Cocycles on Finitely Generated Amenable Discrete Groups -/

section ProperCocycleAmenable

private def realLeftRegular (G : Type u) [Group G] (g : G) :
    lp (fun _ : G ↦ ℝ) 2 ≃ₗᵢ[ℝ] lp (fun _ : G ↦ ℝ) 2 where
  toFun f := ⟨fun x ↦ f (g⁻¹ * x), (memℓp_gen_iff (by norm_num)).mpr
    ((Equiv.mulLeft g⁻¹).summable_iff.mpr ((memℓp_gen_iff (by norm_num)).mp f.2))⟩
  invFun f := ⟨fun x ↦ f (g * x), (memℓp_gen_iff (by norm_num)).mpr
    ((Equiv.mulLeft g).summable_iff.mpr ((memℓp_gen_iff (by norm_num)).mp f.2))⟩
  left_inv f := by ext x; simp
  right_inv f := by ext x; simp
  map_add' _ _ := by ext x; rfl
  map_smul' _ _ := by ext x; rfl
  norm_map' f := by
    have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp]
    congr 1; exact (Equiv.mulLeft g⁻¹).tsum_eq fun x ↦ ‖f x‖ ^ (2 : ENNReal).toReal

private def diagLeftRegular (G : Type u) [Group G] (g : G) :
    lp (fun _ : ℕ ↦ lp (fun _ : G ↦ ℝ) 2) 2 ≃ₗᵢ[ℝ]
      lp (fun _ : ℕ ↦ lp (fun _ : G ↦ ℝ) 2) 2 where
  toFun f := ⟨fun n ↦ realLeftRegular G g (f n), (memℓp_gen_iff (by norm_num)).mpr <| by
    simpa only [LinearIsometryEquiv.norm_map] using (memℓp_gen_iff (by norm_num)).mp f.2⟩
  invFun f := ⟨fun n ↦ (realLeftRegular G g).symm (f n), (memℓp_gen_iff (by norm_num)).mpr <| by
    simpa only [LinearIsometryEquiv.norm_map] using (memℓp_gen_iff (by norm_num)).mp f.2⟩
  left_inv f := by
    ext n x
    exact congrArg (fun u : lp (fun _ : G ↦ ℝ) 2 ↦ u x) ((realLeftRegular G g).left_inv (f n))
  right_inv f := by
    ext n x
    exact congrArg (fun u : lp (fun _ : G ↦ ℝ) 2 ↦ u x) ((realLeftRegular G g).right_inv (f n))
  map_add' _ _ := by ext n x; rfl
  map_smul' _ _ := by ext n x; rfl
  norm_map' f := by
    have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp]
    congr 1; exact tsum_congr fun n ↦ by
      change ‖realLeftRegular G g (f n)‖ ^ (2 : ENNReal).toReal = _
      rw [LinearIsometryEquiv.norm_map]

private def diagLeftRegularHom (G : Type u) [Group G] :
    G →* (lp (fun _ : ℕ ↦ lp (fun _ : G ↦ ℝ) 2) 2 ≃ₗᵢ[ℝ]
      lp (fun _ : ℕ ↦ lp (fun _ : G ↦ ℝ) 2) 2) where
  toFun := diagLeftRegular G
  map_one' := by ext f n x; simp [diagLeftRegular, realLeftRegular]
  map_mul' g h := by ext f n x; simp [diagLeftRegular, realLeftRegular, mul_assoc]

private lemma norm_sub_indicator_sq {G : Type u} [Group G] [DecidableEq G]
    (F : Finset G) (hF : F.Nonempty) (g : G) :
    let v : lp (fun _ : G ↦ ℝ) 2 :=
      ⟨fun x ↦ if x ∈ F then (Real.sqrt (F.card : ℝ))⁻¹ else 0,
        (memℓp_gen_iff (by norm_num)).mpr <|
          summable_of_ne_finset_zero (s := F) fun x hx ↦ by simp [hx]⟩
    ‖realLeftRegular G g v - v‖ ^ 2 = (((g • F) ∆ F).card : ℝ) / (F.card : ℝ) := by
  intro v
  have hFpos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr hF.card_pos
  have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  rw [show ‖realLeftRegular G g v - v‖ ^ 2 =
      ∑' x : G, ‖(realLeftRegular G g v - v) x‖ ^ (2 : ENNReal).toReal by
    simpa using lp.norm_rpow_eq_tsum hp (realLeftRegular G g v - v)]
  have hterm (x : G) : ‖(realLeftRegular G g v - v) x‖ ^ (2 : ENNReal).toReal =
      if x ∈ (g • F) ∆ F then (F.card : ℝ)⁻¹ else 0 := by
    have hmem : g⁻¹ * x ∈ F ↔ x ∈ g • F := by
      rw [Finset.mem_smul_finset]
      exact ⟨fun h ↦ ⟨g⁻¹ * x, h, mul_inv_cancel_left g x⟩,
        fun ⟨y, hy, hyx⟩ ↦ by subst hyx; simpa using hy⟩
    have hval : (realLeftRegular G g v - v) x =
        (if x ∈ g • F then (Real.sqrt (F.card : ℝ))⁻¹ else 0) -
          (if x ∈ F then (Real.sqrt (F.card : ℝ))⁻¹ else 0) := by
      change (if g⁻¹ * x ∈ F then (Real.sqrt (F.card : ℝ))⁻¹ else 0) -
          (if x ∈ F then (Real.sqrt (F.card : ℝ))⁻¹ else 0) = _
      simp [hmem]
    rw [hval, Real.norm_eq_abs, show (2 : ENNReal).toReal = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    by_cases h1 : x ∈ g • F <;> by_cases h2 : x ∈ F
    · simp [Finset.mem_symmDiff, h1, h2]
    · simp only [h1, h2, ↓reduceIte, sub_zero, Finset.mem_symmDiff, not_false_eq_true, and_true,
        true_or, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
        Real.sq_sqrt hFpos.le]
    · simp only [h1, h2, ↓reduceIte, zero_sub, abs_neg, Finset.mem_symmDiff, not_false_eq_true,
        and_true, or_true, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
        Real.sq_sqrt hFpos.le]
    · simp [Finset.mem_symmDiff, h1, h2]
  simp_rw [hterm]
  rw [tsum_eq_sum (s := (g • F) ∆ F) (fun x hx ↦ ite_eq_right hx)]
  simp only [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

private def fgBall {G : Type u} [Group G] [DecidableEq G] (S : Finset G) : ℕ → Finset G
  | 0 => {1}
  | n + 1 => fgBall S n ∪ (fgBall S n * S)

private lemma fgBall_step {G : Type u} [Group G] [DecidableEq G] (S : Finset G) :
    Monotone (fgBall S) ∧ ∀ (n : ℕ) {w : G}, w ∈ fgBall S n → ∀ {s : G}, s ∈ S →
      w * s ∈ fgBall S (n + 1) ∧ s * w ∈ fgBall S (n + 1) := by
  have hmono : Monotone (fgBall S) := monotone_nat_of_le_succ fun n ↦ by
    rw [fgBall]; exact Finset.subset_union_left
  refine ⟨hmono, fun n w hw s hs ↦ ⟨?_, ?_⟩⟩
  · rw [fgBall]; exact Finset.mem_union_right _ (Finset.mem_mul.mpr ⟨w, hw, s, hs, rfl⟩)
  · revert w; induction n with
    | zero =>
      intro w hw; rw [fgBall, Finset.mem_singleton] at hw; subst hw; rw [mul_one, fgBall, fgBall]
      exact Finset.mem_union_right _
        (Finset.mem_mul.mpr ⟨1, Finset.mem_singleton_self 1, s, hs, one_mul s⟩)
    | succ n ih =>
      intro w hw; rw [fgBall] at hw; rcases Finset.mem_union.mp hw with hw' | hw'
      · exact hmono (Nat.le_succ _) (ih _ hw')
      · rcases Finset.mem_mul.mp hw' with ⟨u, hu, t, ht, rfl⟩
        rw [← mul_assoc, fgBall]
        exact Finset.mem_union_right _ (Finset.mem_mul.mpr ⟨s * u, ih _ hu, t, ht, rfl⟩)

private lemma fgBall_cover {G : Type u} [Group G] [DecidableEq G] (S : Finset G)
    (hSsym : ∀ s ∈ S, s⁻¹ ∈ S) (hSgen : Subgroup.closure (S : Set G) = ⊤) :
    ∀ g : G, ∃ N : ℕ, g ∈ fgBall S N := by
  obtain ⟨hmono, hstep⟩ := fgBall_step S
  have hsym : ∀ k : ℕ, ∀ z ∈ fgBall S k, z⁻¹ ∈ fgBall S k := by
    intro k; induction k with
    | zero =>
      intro z hz; rw [fgBall, Finset.mem_singleton] at hz; subst hz; rw [inv_one, fgBall]
      exact Finset.mem_singleton_self 1
    | succ k ih =>
      intro z hz; rw [fgBall] at hz; rcases Finset.mem_union.mp hz with hz' | hz'
      · exact hmono (Nat.le_succ _) (ih z hz')
      · rcases Finset.mem_mul.mp hz' with ⟨u, hu, s, hs, rfl⟩
        rw [mul_inv_rev]; exact (hstep k (ih u hu) (hSsym s hs)).2
  have hmul_right (Nx : ℕ) : ∀ k : ℕ, ∀ z ∈ fgBall S k, ∀ w ∈ fgBall S Nx,
      w * z ∈ fgBall S (Nx + k) := by
    intro k; induction k with
    | zero =>
      intro z hz w hw; rw [fgBall, Finset.mem_singleton] at hz; subst hz; rw [mul_one]; exact hw
    | succ k ih =>
      intro z hz w hw; rw [fgBall] at hz; rcases Finset.mem_union.mp hz with hz' | hz'
      · exact hmono (Nat.le_succ _) (ih z hz' w hw)
      · rcases Finset.mem_mul.mp hz' with ⟨u, hu, s, hs, rfl⟩
        rw [← mul_assoc]; exact (hstep (Nx + k) (ih u hu w hw) hs).1
  intro g
  refine Subgroup.closure_induction (p := fun g _ ↦ ∃ N : ℕ, g ∈ fgBall S N) ?_
    ⟨0, Finset.mem_singleton_self 1⟩ ?_ ?_ (hSgen ▸ Subgroup.mem_top g)
  · intro s hs; exact ⟨1, by simpa using (hstep 0 (Finset.mem_singleton_self 1) hs).2⟩
  · rintro x y _ _ ⟨Nx, hx⟩ ⟨Ny, hy⟩; exact ⟨Nx + Ny, hmul_right Nx Ny y hy x hx⟩
  · rintro x _ ⟨N, hN⟩; exact ⟨N, hsym N x hN⟩

/-- **Proper 1-cocycles on finitely generated amenable discrete groups**: if `G` is an amenable
discrete group with a finite symmetric generating set `S`, then there exist a real Hilbert space
`H`, an orthogonal representation `σ : G →* (H ≃ₗᵢ[ℝ] H)`, and a 1-cocycle `b : G → H` that is
**proper**, meaning `{g : G | ‖b g‖ ≤ M}.Finite` for every `M : ℝ`. -/
theorem exists_proper_oneCocycle_of_fg_amenable {G : Type u} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] [TauCeti.Amenable G] (S : Finset G)
    (hSsym : ∀ s ∈ S, s⁻¹ ∈ S) (hSgen : Subgroup.closure (S : Set G) = ⊤) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (σ : G →* (H ≃ₗᵢ[ℝ] H)) (b : G → H),
      IsOneCocycle σ b ∧ ∀ M : ℝ, {g : G | ‖b g‖ ≤ M}.Finite := by
  classical
  let ball := fgBall S
  have hball_mono : Monotone ball := (fgBall_step S).1
  have hball_cover := fgBall_cover S hSsym hSgen
  have hfoelner : ∀ n : ℕ, ∃ F : Finset G, F.Nonempty ∧
      ∀ g ∈ ball n, (((g • F) ∆ F).card : ℝ) < (1 / (4 : ℝ) ^ n) * (F.card : ℝ) := fun n ↦
    (TauCeti.amenable_iff_exists_finset.mp ‹TauCeti.Amenable G›) (ball n)
      (1 / (4 : ℝ) ^ n) (by positivity)
  choose F hFne hF using hfoelner
  let v : ℕ → lp (fun _ : G ↦ ℝ) 2 := fun n ↦
    ⟨fun x ↦ if x ∈ F n then (Real.sqrt ((F n).card : ℝ))⁻¹ else 0,
      (memℓp_gen_iff (by norm_num)).mpr <|
        summable_of_ne_finset_zero (s := F n) fun x hx ↦ by simp [hx]⟩
  have hv_diff (n : ℕ) (g : G) :
      ‖realLeftRegular G g (v n) - v n‖ ^ 2 = (((g • F n) ∆ F n).card : ℝ) / ((F n).card : ℝ) :=
    norm_sub_indicator_sq (F n) (hFne n) g
  let H := lp (fun _ : ℕ ↦ lp (fun _ : G ↦ ℝ) 2) 2
  let σ : G →* (H ≃ₗᵢ[ℝ] H) := diagLeftRegularHom G
  have hb_mem (g : G) : Memℓp (fun n : ℕ ↦ (Real.sqrt ((2 : ℝ) ^ n)) •
      (realLeftRegular G g (v n) - v n)) 2 := by
    rw [memℓp_gen_iff (by norm_num)]
    obtain ⟨N, hN⟩ := hball_cover g
    have hgeom : Summable fun n : ℕ ↦ ((1 / 2 : ℝ) ^ n) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    refine Summable.of_nonneg_of_le (f := fun n : ℕ ↦
        if n < N then ‖Real.sqrt ((2 : ℝ) ^ n) • (realLeftRegular G g (v n) - v n)‖ ^ (2 : ℝ)
        else (1 / 2 : ℝ) ^ n)
      (fun _ ↦ by positivity) (fun n ↦ ?_) ?_
    · by_cases hn : n < N
      · simp [hn]
      · simp only [hn, ↓reduceIte]
        have hgn : g ∈ ball n := hball_mono (not_lt.mp hn) hN
        have hFpos : (0 : ℝ) < ((F n).card : ℝ) := Nat.cast_pos.mpr (hFne n).card_pos
        have hlt := (div_lt_iff₀ hFpos).mpr (hF n g hgn)
        rw [show (2 : ENNReal).toReal = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, norm_smul,
          Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
          Real.sq_sqrt (by positivity), hv_diff n g]
        calc (2 : ℝ) ^ n * ((((g • F n) ∆ F n).card : ℝ) / ((F n).card : ℝ))
            ≤ (2 : ℝ) ^ n * (1 / (4 : ℝ) ^ n) := mul_le_mul_of_nonneg_left hlt.le (by positivity)
          _ = (1 / 2 : ℝ) ^ n := by
              rw [show (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n by rw [← mul_pow]; norm_num,
                one_div, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity),
                one_mul, one_div, inv_pow]
    · have hfin : Summable fun n : ℕ ↦
          if n < N then ‖Real.sqrt ((2 : ℝ) ^ n) • (realLeftRegular G g (v n) - v n)‖ ^ (2 : ℝ) -
            (1 / 2 : ℝ) ^ n else 0 :=
        summable_of_ne_finset_zero (s := Finset.range N) fun n hn ↦ by
          simp [Finset.mem_range.not.mp hn]
      exact (hfin.add hgeom).congr fun n ↦ by by_cases hn : n < N <;> simp [hn]
  let b : G → H := fun g ↦
    ⟨fun n ↦ Real.sqrt ((2 : ℝ) ^ n) • (realLeftRegular G g (v n) - v n), hb_mem g⟩
  refine ⟨H, inferInstance, inferInstance, inferInstance, σ, b, ?_, ?_⟩
  · intro g h; ext n x
    change Real.sqrt ((2 : ℝ) ^ n) * ((v n) ((g * h)⁻¹ * x) - (v n) x) =
      Real.sqrt ((2 : ℝ) ^ n) * ((v n) (g⁻¹ * x) - (v n) x) +
      Real.sqrt ((2 : ℝ) ^ n) * ((v n) (h⁻¹ * (g⁻¹ * x)) - (v n) (g⁻¹ * x))
    rw [mul_inv_rev, mul_assoc]; ring
  · intro M
    obtain ⟨N, hN⟩ : ∃ N : ℕ, M ^ 2 < 2 * (2 : ℝ) ^ N := by
      obtain ⟨N, hN⟩ := exists_nat_gt (M ^ 2); refine ⟨N, hN.trans_le ?_⟩
      have h1 : (N : ℝ) ≤ (2 : ℝ) ^ N := by
        exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := N))
      linarith
    refine ((F N * (F N)⁻¹ : Finset G).finite_toSet).subset fun g hg ↦ ?_
    change ‖b g‖ ≤ M at hg
    have hNle : ‖b g N‖ ^ 2 ≤ ‖b g‖ ^ 2 := by
      have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
      have htsum : ‖b g‖ ^ 2 = ∑' n : ℕ, ‖b g n‖ ^ (2 : ENNReal).toReal := by
        simpa using lp.norm_rpow_eq_tsum hp (b g)
      rw [htsum]
      exact by simpa using ((memℓp_gen_iff hp).mp (b g).2).le_tsum N (fun _ _ ↦ by positivity)
    have hbgN : ‖b g N‖ ^ 2 =
        (2 : ℝ) ^ N * ((((g • F N) ∆ F N).card : ℝ) / ((F N).card : ℝ)) := by
      change ‖Real.sqrt ((2 : ℝ) ^ N) • (realLeftRegular G g (v N) - v N)‖ ^ 2 = _
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (by positivity), hv_diff N g]
    have hcard_lt : (((g • F N) ∆ F N).card : ℝ) / ((F N).card : ℝ) < 2 := by
      have hMle : ‖b g‖ ^ 2 ≤ M ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _)]; exact hg.trans (le_abs_self M))
      have hprod_lt : (2 : ℝ) ^ N * ((((g • F N) ∆ F N).card : ℝ) / ((F N).card : ℝ)) <
          (2 : ℝ) ^ N * 2 := by linarith
      exact lt_of_mul_lt_mul_left hprod_lt (by positivity)
    have hinter : ((g • F N) ∩ F N).Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hdisj : Disjoint (g • F N) (F N) := Finset.disjoint_iff_inter_eq_empty.mpr hempty
      have hsymm : ((g • F N) ∆ F N).card = 2 * (F N).card := by
        rw [symmDiff_def, Finset.card_union_of_disjoint
            (hdisj.mono Finset.sdiff_subset Finset.sdiff_subset),
          hdisj.sdiff_eq_left, hdisj.symm.sdiff_eq_left, Finset.card_smul_finset, two_mul]
      have hFpos : (0 : ℝ) < ((F N).card : ℝ) := Nat.cast_pos.mpr (hFne N).card_pos
      rw [hsymm, Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_right₀ _ hFpos.ne'] at hcard_lt
      exact lt_irrefl 2 hcard_lt
    obtain ⟨y, hy⟩ := hinter; obtain ⟨hy1, hy2⟩ := Finset.mem_inter.mp hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_smul_finset.mp hy1
    exact Finset.mem_coe.mpr (Finset.mem_mul.mpr ⟨g * x, hy2, x⁻¹,
      Finset.mem_inv.mpr (by simpa using hx), by simp⟩)

end ProperCocycleAmenable

/-! ### Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete witness for `IsHarmonicCocycle` on `Multiplicative ℤ`: the additive character
`ofAdd n ↦ (n : ℝ)` is a nontrivial harmonic 1-cocycle with respect to `{±1}` and trivial
orthogonal action, whereas the constant function `1` is not a 1-cocycle. -/
theorem int_harmonicCocycle_witness :
    let S : Finset (Multiplicative ℤ) :=
      {Multiplicative.ofAdd (1 : ℤ), Multiplicative.ofAdd (-1 : ℤ)}
    let σ : Multiplicative ℤ →* (ℝ ≃ₗᵢ[ℝ] ℝ) := 1
    let b : Multiplicative ℤ → ℝ := fun g ↦ ((Multiplicative.toAdd g : ℤ) : ℝ)
    IsHarmonicCocycle S σ b ∧ b (Multiplicative.ofAdd 1) ≠ 0 ∧
      ¬ IsOneCocycle σ (fun _ : Multiplicative ℤ ↦ (1 : ℝ)) := by
  intro S σ b
  have hcoc : IsOneCocycle σ b := fun g h ↦ by
    simp only [σ, b, MonoidHom.one_apply, LinearIsometryEquiv.coe_one, id_eq, toAdd_mul,
      Int.cast_add]
  have hne : Multiplicative.ofAdd (1 : ℤ) ≠ Multiplicative.ofAdd (-1 : ℤ) := fun h ↦ by
    have := congrArg (Multiplicative.toAdd : Multiplicative ℤ → ℤ) h; norm_num at this
  refine ⟨⟨hcoc, ?_⟩, by simp [b], fun h1 ↦ ?_⟩
  · rw [Finset.sum_pair hne]
    change (((Multiplicative.toAdd (Multiplicative.ofAdd (1 : ℤ)) : ℤ) : ℝ) +
      ((Multiplicative.toAdd (Multiplicative.ofAdd (-1 : ℤ)) : ℤ) : ℝ)) = 0
    norm_num
  · have h0 := h1.map_one; norm_num at h0

end Witnesses

end GroupAlgebraSOS

end
