/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Teichmuller.InfiniteSurface.AffineDiffeo

import PaperLib.Dynamics.Teichmuller.InfiniteSurface.Cylinders

/-!
# Parabolic Shear Divisibility and Stabilizer Obstructions on Infinite Translation Surfaces

Theory of parabolic affine diffeomorphisms stabilizing flat cylinders on
`PaperLib.Dynamics.Teichmuller.InfiniteSurface.InfiniteTranslationSurface`, proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Dynamics.Teichmuller.InfiniteSurface.parabolicSquareShear`: the unipotent square shear
  scalar $p = e_\theta \cdot ((B^2) e_\theta^\perp)$ of $B \in \mathrm{SL}_2(\mathbb{R})$ relative
  to direction $\theta$.

## Main results

* `PaperLib.Dynamics.Teichmuller.InfiniteSurface.parabolicSquareShear_eq_of_isParallelDir`:
  invariance of `parabolicSquareShear` under parallel directions.
* `PaperLib.Dynamics.Teichmuller.InfiniteSurface.parabolic_square_action`,
  `PaperLib.Dynamics.Teichmuller.InfiniteSurface.stretchFactor_eq_one_of_isParabolic`: any
  parabolic matrix $B \in \mathrm{SL}_2(\mathbb{R})$ preserving direction $\theta$ up to
  parallelism has unit stretching factor along $\theta$, fixes `dirVec θ` under $B^2$, and shears
  `perpDirVec θ` by a nonzero multiple `parabolicSquareShear B θ` of `dirVec θ`.
* `PaperLib.Dynamics.Teichmuller.InfiniteSurface`
  `.exists_int_mul_invModulus_of_parabolic_fixes_cylinder`,
  `PaperLib.Dynamics.Teichmuller.InfiniteSurface`
  `.exists_int_eq_mul_modulus_of_parabolic_fixes_cylinder`: geometric parabolic shear divisibility
  laws $(N_b N_t) \cdot \mathrm{parabolicSquareShear}(D\phi, C.\mathrm{angle}) = n \cdot m^{-1}(C)$
  and $(N_b N_t) \cdot \mathrm{parabolicSquareShear}(D\phi, C.\mathrm{angle}) \cdot m(C) = n$ for
  a nonzero integer $n \in \mathbb{Z}$, where $m^{-1}(C) = c / w$ is the inverse modulus and
  $m(C) = w / c$ is the conformal modulus.
* `PaperLib.Dynamics.Teichmuller.InfiniteSurface`
  `.no_parabolic_stabilizer_of_unbounded_invModuli_bdd_sing`,
  `PaperLib.Dynamics.Teichmuller.InfiniteSurface.no_parabolic_stabilizer_of_rigidSpine_bdd_sing`,
  `PaperLib.Dynamics.Teichmuller.InfiniteSurface.no_parabolic_stabilizer_of_rigidSpine`,
  `PaperLib.Dynamics.Teichmuller.InfiniteSurface`
  `.no_parabolic_set_stabilizer_of_distinct_circ_unbounded_invModuli`: non-existence of parabolic
  affine stabilizers of cylinder decompositions with diverging inverse moduli
  $m^{-1}(C_{u_n}) = c_{u_n} / w_{u_n} \to +\infty$ and bounded boundary singularities, or
  unconditionally in the presence of a rigid spine on a finite-area surface.

## References

* K. Strebel, *Quadratic Differentials*, Ergebnisse der Mathematik und ihrer Grenzgebiete **5**,
  Springer-Verlag, Berlin, 1984, `doi:10.1007/978-3-662-02414-0`.
* P. Hubert and T. A. Schmidt, *Infinitely generated Veech groups*, Duke Math. J. **123** (2004),
  no. 1, 49–69, `doi:10.1215/s0012-7094-04-12312-8`.
* P. Hubert and E. Lanneau, *Veech groups without parabolic elements*, Duke Math. J. **133**
  (2006), no. 2, 335–346, `doi:10.1215/s0012-7094-06-13326-4`.
* P. Hubert and G. Schmithüsen, *Infinite translation surfaces with infinitely generated Veech
  groups*, J. Mod. Dyn. **4** (2010), no. 4, 715–732, `doi:10.3934/jmd.2010.4.715`.
* B. Farb and D. Margalit, *A Primer on Mapping Class Groups*, Princeton Mathematical Series **49**,
  Princeton University Press, 2011, `doi:10.1515/9781400839049`.

## Tags

translation surface, Veech group, parabolic element, cylinder decomposition, rigid spine
-/

public section

noncomputable section

universe u v

open Filter MeasureTheory Set Topology
open scoped Matrix MatrixGroups Topology

namespace PaperLib.Dynamics.Teichmuller.InfiniteSurface

/-! ### 1. Parabolic Shear Algebra and Cylinder Boundary Divisibility -/

private lemma eqOn_Icc_of_eqOn_Ioo {α : Type*} [TopologicalSpace α] [T2Space α]
    {a b : ℝ} (hab : a < b) {f₁ f₂ : ℝ → α}
    (hf₁ : ContinuousOn f₁ (Set.Icc a b)) (hf₂ : ContinuousOn f₂ (Set.Icc a b))
    (heq : ∀ u ∈ Set.Ioo a b, f₁ u = f₂ u) :
    ∀ t ∈ Set.Icc a b, f₁ t = f₂ t := fun t ht ↦ by
  have hne : (𝓝[Set.Ioo a b] t).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rwa [closure_Ioo hab.ne])
  exact tendsto_nhds_unique
    ((hf₁ t ht).mono_left (nhdsWithin_mono _ Set.Ioo_subset_Icc_self))
    (((hf₂ t ht).mono_left (nhdsWithin_mono _ Set.Ioo_subset_Icc_self)).congr'
      (eventually_nhdsWithin_of_forall fun u hu ↦ (heq u hu).symm))

private lemma sub_floor_div_mul_mem_Ico {c : ℝ} (hc : 0 < c) (x : ℝ) :
    x - (⌊x / c⌋ : ℝ) * c ∈ Set.Ico 0 c :=
  ⟨by have := (le_div_iff₀ hc).mp (Int.floor_le (x / c)); linarith,
   by have := (div_lt_iff₀ hc).mp (Int.lt_floor_add_one (x / c)); linarith⟩

private lemma isParallelDir_mapAngle_cyl {X : InfiniteTranslationSurface.{u}}
    {θ : ℝ} (D : InfCylinderDecomposition.{u, v} X θ) (B : SL(2, ℝ))
    (hfixDir : IsParallelDir (AffineDiffeo.mapAngle B θ) θ) (i : D.Index) :
    IsParallelDir (AffineDiffeo.mapAngle B (D.cyl i).angle) (D.cyl i).angle :=
  isParallelDir_trans (isParallelDir_trans (AffineDiffeo.isParallelDir_mapAngle B
    (D.parallel i)) hfixDir) (isParallelDir_symm (D.parallel i))

/-- The unipotent square shear parameter $p = e_\theta \cdot ((B^2) e_\theta^\perp)$ of a matrix
$B \in \mathrm{SL}_2(\mathbb{R})$ relative to direction $\theta$. -/
def parabolicSquareShear (B : SL(2, ℝ)) (θ : ℝ) : ℝ :=
  dotProduct (dirVec θ) (((B ^ 2 : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).mulVec (perpDirVec θ))

lemma parabolicSquareShear_def (B : SL(2, ℝ)) (θ : ℝ) :
    parabolicSquareShear B θ =
      dotProduct (dirVec θ)
        (((B ^ 2 : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).mulVec (perpDirVec θ)) := by rfl

lemma parabolicSquareShear_eq_of_isParallelDir (B : SL(2, ℝ)) {θ₁ θ₂ : ℝ}
    (h : IsParallelDir θ₁ θ₂) :
    parabolicSquareShear B θ₁ = parabolicSquareShear B θ₂ := by
  obtain ⟨ε, hε, hdir⟩ := dirVec_eq_sign_of_isParallelDir h
  have hperp : perpDirVec θ₁ = ε • perpDirVec θ₂ := by
    have h0 := congrFun hdir 0
    have h1 := congrFun hdir 1
    simp only [Pi.smul_apply, smul_eq_mul, dirVec_zero, dirVec_one] at h0 h1
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, smul_eq_mul, perpDirVec_zero, h1]; ring
    · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, smul_eq_mul, perpDirVec_one, h0]
  rw [parabolicSquareShear_def, parabolicSquareShear_def, hdir, hperp, Matrix.mulVec_smul,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc]
  rcases hε with rfl | rfl <;> ring

private lemma parabolic_sl2_decomp {B : SL(2, ℝ)}
    (hB : (B : Matrix (Fin 2) (Fin 2) ℝ).IsParabolic) :
    ∃ (ε : ℝ) (N : Matrix (Fin 2) (Fin 2) ℝ),
      (ε = 1 ∨ ε = -1) ∧ B.1 = ε • (1 : Matrix (Fin 2) (Fin 2) ℝ) + N ∧
      N ≠ 0 ∧ N * N = 0 := by
  obtain ⟨a, N, hEq, hN0, hN2⟩ := Matrix.isParabolic_iff_exists.mp hB
  have htrN : Matrix.trace N = 0 := (Matrix.isNilpotent_trace_of_isNilpotent ⟨2, hN2⟩).eq_zero
  have hdetN : N.det = 0 := by
    have h2 : (N ^ 2).det = 0 := by rw [hN2, Matrix.det_zero]
    rw [Matrix.det_pow, sq, mul_self_eq_zero] at h2
    exact h2
  have ha_sq : a ^ 2 = 1 := by
    have hdet1 : B.1.det = 1 := B.2
    rw [hEq, Matrix.det_fin_two] at hdet1
    rw [Matrix.det_fin_two] at hdetN
    rw [Matrix.trace_fin_two] at htrN
    simp only [Matrix.add_apply, Matrix.scalar_apply, Matrix.diagonal_apply, ↓reduceIte,
      Fin.isValue, zero_ne_one, one_ne_zero, zero_add] at hdet1
    linear_combination hdet1 - hdetN - a * htrN
  have hscalar : ∀ c : ℝ, Matrix.scalar (Fin 2) c = c • (1 : Matrix (Fin 2) (Fin 2) ℝ) := fun c ↦ by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply]
  rcases sq_eq_one_iff.mp ha_sq with rfl | rfl
  · exact ⟨1, N, Or.inl rfl, by rwa [hscalar] at hEq, hN0, by rwa [sq] at hN2⟩
  · exact ⟨-1, N, Or.inr rfl, by rwa [hscalar] at hEq, hN0, by rwa [sq] at hN2⟩

/-- A parabolic element $B \in \mathrm{SL}_2(\mathbb{R})$ preserving direction $\theta$ up to
parallelism has unit stretching factor along $\theta$, fixes `dirVec θ` under $B^2$, and shears
`perpDirVec θ` by a nonzero multiple `parabolicSquareShear B θ` of `dirVec θ`. -/
theorem parabolic_square_action {B : SL(2, ℝ)}
    (hB : (B : Matrix (Fin 2) (Fin 2) ℝ).IsParabolic) {θ : ℝ}
    (hfix : IsParallelDir (AffineDiffeo.mapAngle B θ) θ) :
    AffineDiffeo.stretchFactor B θ = 1 ∧
    parabolicSquareShear B θ ≠ 0 ∧
    ((B ^ 2 : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).mulVec (dirVec θ) = dirVec θ ∧
    ((B ^ 2 : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).mulVec (perpDirVec θ) =
      parabolicSquareShear B θ • dirVec θ + perpDirVec θ := by
  -- Step 1: Decompose `B = εI + N` and deduce `stretchFactor B θ = 1` and `N e_θ = 0`.
  obtain ⟨ε, N, hε, hBeq, hN0, hN2⟩ := parabolic_sl2_decomp hB
  obtain ⟨η, hη, hdir_map⟩ := dirVec_eq_sign_of_isParallelDir hfix
  have hBv : B.1.mulVec (dirVec θ) = (AffineDiffeo.stretchFactor B θ * η) • dirVec θ := by
    rw [← AffineDiffeo.stretchFactor_smul_dirVec_mapAngle B θ, hdir_map, smul_smul]
  have hNv : N.mulVec (dirVec θ) = (AffineDiffeo.stretchFactor B θ * η - ε) • dirVec θ := by
    have h1 : B.1.mulVec (dirVec θ) = ε • dirVec θ + N.mulVec (dirVec θ) := by
      rw [hBeq, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [hBv] at h1
    rw [sub_smul]
    exact eq_sub_iff_add_eq'.mpr h1.symm
  have hN2v : (AffineDiffeo.stretchFactor B θ * η - ε) ^ 2 • dirVec θ = 0 := by
    have h0 : (N * N).mulVec (dirVec θ) = 0 := by rw [hN2, Matrix.zero_mulVec]
    rw [← Matrix.mulVec_mulVec, hNv, Matrix.mulVec_smul, hNv, smul_smul, ← sq] at h0
    exact h0
  have heig : AffineDiffeo.stretchFactor B θ * η = ε := by
    have hsq := (smul_eq_zero.mp hN2v).resolve_right (dirVec_ne_zero θ)
    nlinarith
  have hs1 : AffineDiffeo.stretchFactor B θ = 1 := by
    have hpos := AffineDiffeo.stretchFactor_pos B θ
    rcases hε with rfl | rfl <;> rcases hη with rfl | rfl <;> linarith
  have hNv0 : N.mulVec (dirVec θ) = 0 := by rw [hNv, heig, sub_self, zero_smul]
  -- Step 2: Square `B` to obtain `B^2 = I + M` with `M = 2εN`, `M^2 = 0`, and `M e_θ = 0`.
  let M : Matrix (Fin 2) (Fin 2) ℝ := (2 * ε) • N
  have hε_sq : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hM0 : M ≠ 0 := smul_ne_zero (by rcases hε with rfl | rfl <;> norm_num) hN0
  have hM2 : M * M = 0 := by
    dsimp only [M]; rw [Matrix.smul_mul, Matrix.mul_smul, hN2, smul_zero, smul_zero]
  have hB2 : ((B ^ 2 : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = 1 + M := by
    rw [sq, Matrix.SpecialLinearGroup.coe_mul, hBeq]
    ext i j
    simp only [M, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, hN2, add_zero, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]
    linear_combination (1 : Matrix (Fin 2) (Fin 2) ℝ) i j * hε_sq
  have hMv0 : M.mulVec (dirVec θ) = 0 := by
    dsimp only [M]; rw [Matrix.smul_mulVec, hNv0, smul_zero]
  have hB2_dir : ((B ^ 2 : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).mulVec (dirVec θ) = dirVec θ := by
    rw [hB2, Matrix.add_mulVec, Matrix.one_mulVec, hMv0, add_zero]
  -- Step 3: Expand `M e_θ^⊥` in `(e_θ, e_θ^⊥)` and rule out the `e_θ^⊥` component.
  have horth : ∀ w : Fin 2 → ℝ,
      w = dotProduct (dirVec θ) w • dirVec θ + dotProduct (perpDirVec θ) w • perpDirVec θ := by
    intro w
    have hcs := Real.cos_sq_add_sin_sq θ
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul, dotProduct,
        Fin.sum_univ_two, dirVec_zero, dirVec_one, perpDirVec_zero, perpDirVec_one]
      linear_combination -w 0 * hcs
    · simp only [Fin.mk_one, Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul, dotProduct,
        Fin.sum_univ_two, dirVec_zero, dirVec_one, perpDirVec_zero, perpDirVec_one]
      linear_combination -w 1 * hcs
  set w := M.mulVec (perpDirVec θ)
  have hw_ne : w ≠ 0 := by
    intro hw0
    have hw0' : M.mulVec (perpDirVec θ) = 0 := hw0
    apply hM0
    have hM_all : ∀ v : Fin 2 → ℝ, M.mulVec v = 0 := fun v ↦ by
      rw [horth v, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hMv0, hw0',
        smul_zero, smul_zero, add_zero]
    ext i j
    fin_cases j
    · have := congrFun (hM_all ![1, 0]) i
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
    · have := congrFun (hM_all ![0, 1]) i
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  have hMw : M.mulVec w = 0 := by
    change M.mulVec (M.mulVec (perpDirVec θ)) = 0
    rw [Matrix.mulVec_mulVec, hM2, Matrix.zero_mulVec]
  have hw_col : w = dotProduct (dirVec θ) w • dirVec θ := by
    have hdecomp := horth w
    have hβ : dotProduct (perpDirVec θ) w • w = 0 := by
      have := congrArg M.mulVec hdecomp
      rw [hMw, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hMv0, smul_zero,
        zero_add] at this
      exact this.symm
    have hβ0 : dotProduct (perpDirVec θ) w = 0 := (smul_eq_zero.mp hβ).resolve_right hw_ne
    rw [hβ0, zero_smul, add_zero] at hdecomp
    exact hdecomp
  have hp_eq : parabolicSquareShear B θ = dotProduct (dirVec θ) w := by
    rw [parabolicSquareShear_def, hB2, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add]
    have hdot0 : dotProduct (dirVec θ) (perpDirVec θ) = 0 := by
      simp only [dotProduct, Fin.sum_univ_two, dirVec_zero, dirVec_one, perpDirVec_zero,
        perpDirVec_one]
      ring
    rw [hdot0, zero_add]
  have hp_ne : parabolicSquareShear B θ ≠ 0 := by
    rw [hp_eq]
    intro h0
    apply hw_ne
    rw [hw_col, h0, zero_smul]
  have hB2_perp : ((B ^ 2 : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).mulVec (perpDirVec θ) =
      parabolicSquareShear B θ • dirVec θ + perpDirVec θ := by
    rw [hB2, Matrix.add_mulVec, Matrix.one_mulVec, hp_eq, ← hw_col, add_comm]
  exact ⟨hs1, hp_ne, hB2_dir, hB2_perp⟩

/-- Any parabolic element of $\mathrm{SL}_2(\mathbb{R})$ preserving direction $\theta$ has
unit stretching factor `stretchFactor B θ = 1`. -/
theorem stretchFactor_eq_one_of_isParabolic {B : SL(2, ℝ)}
    (hB : (B : Matrix (Fin 2) (Fin 2) ℝ).IsParabolic) {θ : ℝ}
    (hfix : IsParallelDir (AffineDiffeo.mapAngle B θ) θ) :
    AffineDiffeo.stretchFactor B θ = 1 :=
  (parabolic_square_action hB hfix).1

private lemma exists_shift_eqOn_cylinder {X : InfiniteTranslationSurface.{u}}
    {C₁ C₂ : InfFlatCylinder X} (hdir : dirVec C₁.angle = dirVec C₂.angle)
    (hw : C₁.width = C₂.width) (himg : C₁.openImage = C₂.openImage) :
    ∃ s₀ : ℝ, ∀ s : ℝ, ∀ t ∈ Set.Icc 0 C₂.width, C₁.extFun (s, t) = C₂.extFun (s + s₀, t) := by
  -- Step 1: Identify `C₁` and a shifted `C₂` on an open middle strip `ℝ × (a, b)`.
  have hframe : ∀ a b, dirFrame C₁.angle a b = dirFrame C₂.angle a b := fun a b ↦ by
    have h0 := congrFun hdir 0
    have h1 := congrFun hdir 1
    simp only [dirVec_zero, dirVec_one] at h0 h1
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, dirFrame_zero, h0, h1]
    · simp only [Fin.mk_one, Fin.isValue, dirFrame_one, h0, h1]
  have hmid₁ : C₂.width / 2 ∈ Set.Ioo 0 C₁.width := by
    rw [hw]; exact ⟨half_pos C₂.width_pos, half_lt_self C₂.width_pos⟩
  have hmem : C₁.toFun (0, C₂.width / 2) ∈ C₂.openImage := by
    rw [← himg]; exact (InfFlatCylinder.mem_openImage_iff C₁).mpr ⟨0, C₂.width / 2, hmid₁, rfl⟩
  obtain ⟨s₂, t₂, ht₂, heq₀⟩ := (InfFlatCylinder.mem_openImage_iff C₂).mp hmem
  let a := max 0 (C₂.width / 2 - t₂)
  let b := min C₂.width (C₂.width + C₂.width / 2 - t₂)
  have hab : a < b := by
    dsimp only [a, b]
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    exact ⟨⟨C₂.width_pos, by linarith [ht₂.2, C₂.width_pos]⟩,
      ⟨by linarith [ht₂.1, C₂.width_pos], by linarith [C₂.width_pos]⟩⟩
  have hmid_ab : C₂.width / 2 ∈ Set.Ioo a b := by
    dsimp only [a, b]
    exact ⟨max_lt (half_pos C₂.width_pos) (by linarith [ht₂.1]),
      lt_min (half_lt_self C₂.width_pos) (by linarith [ht₂.2])⟩
  let Ω : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Ioo a b
  have hΩ_conn : IsConnected Ω := isConnected_univ.prod (isConnected_Ioo hab)
  have hΩ_sub1 : ∀ p ∈ Ω, p.2 ∈ Set.Ioo 0 C₁.width := fun p hp ↦ by
    rw [hw]
    exact ⟨lt_of_le_of_lt (le_max_left _ _) hp.2.1, lt_of_lt_of_le hp.2.2 (min_le_left _ _)⟩
  have hΩ_sub2 : ∀ p ∈ Ω, p.2 + t₂ - C₂.width / 2 ∈ Set.Ioo 0 C₂.width := fun p hp ↦
    ⟨by have := lt_of_le_of_lt (le_max_right _ _) hp.2.1; linarith,
     by have := lt_of_lt_of_le hp.2.2 (min_le_right _ _); linarith⟩
  let g : ℝ × ℝ → X.Carrier := fun p ↦ C₂.toFun (p.1 + s₂, p.2 + t₂ - C₂.width / 2)
  have hc1 : ContinuousOn C₁.toFun Ω :=
    C₁.openImage_continuousOn.mono fun p hp ↦ ⟨trivial, hΩ_sub1 p hp⟩
  have hc2 : ContinuousOn g Ω :=
    C₂.openImage_continuousOn.comp
      ((continuous_fst.add continuous_const).prodMk
        ((continuous_snd.add continuous_const).sub continuous_const)).continuousOn
      fun p hp ↦ ⟨trivial, hΩ_sub2 p hp⟩
  let E : Set Ω := { p | C₁.toFun p.1 = g p.1 }
  have hE_closed : IsClosed E := isClosed_eq hc1.domRestrict hc2.domRestrict
  have hE_open : IsOpen E := by
    rw [isOpen_iff_mem_nhds]
    intro p₀ hp₀
    have hloc1 := C₁.local_translation p₀.1.1 p₀.1.2 (hΩ_sub1 p₀.1 p₀.2)
    have hshift_cont : ContinuousAt
        (fun p : ℝ × ℝ ↦ (p.1 + s₂, p.2 + t₂ - C₂.width / 2)) p₀.1 :=
      ((continuous_fst.add continuous_const).prodMk
        ((continuous_snd.add continuous_const).sub continuous_const)).continuousAt
    have hloc2 := hshift_cont.eventually
      (C₂.local_translation (p₀.1.1 + s₂) (p₀.1.2 + t₂ - C₂.width / 2) (hΩ_sub2 p₀.1 p₀.2))
    have hpeq : C₁.toFun p₀.1 = C₂.toFun (p₀.1.1 + s₂, p₀.1.2 + t₂ - C₂.width / 2) := hp₀
    set e := chartAt (Fin 2 → ℝ) (C₁.toFun p₀.1)
    have hloc2' : ∀ᶠ p in 𝓝 p₀.1, g p ∈ e.source ∧
        e (g p) = e (C₁.toFun p₀.1) + dirFrame C₂.angle (p.1 - p₀.1.1) (p.2 - p₀.1.2) := by
      filter_upwards [hloc2] with p ⟨hp_src, hp_eq⟩
      rw [← hpeq] at hp_src hp_eq
      refine ⟨hp_src, ?_⟩
      change e (C₂.toFun (p.1 + s₂, p.2 + t₂ - C₂.width / 2)) = _
      rw [hp_eq]
      congr 2 <;> ring
    have hev : ∀ᶠ p in 𝓝 p₀.1, C₁.toFun p = g p := by
      filter_upwards [hloc1, hloc2'] with p ⟨hp1, heq1⟩ ⟨hp2, heq2⟩
      exact e.injOn hp1 hp2 (heq1.trans (by rw [hframe]; exact heq2.symm))
    exact continuous_subtype_val.continuousAt.eventually hev
  have hE_ne : E.Nonempty := ⟨⟨(0, C₂.width / 2), ⟨trivial, hmid_ab⟩⟩, by
    change C₁.toFun (0, C₂.width / 2) = C₂.toFun (0 + s₂, C₂.width / 2 + t₂ - C₂.width / 2)
    simpa [zero_add, add_sub_cancel_left] using heq₀.symm⟩
  have hconn : ConnectedSpace Ω := Subtype.connectedSpace hΩ_conn
  have hE_univ : E = Set.univ := IsClopen.eq_univ ⟨hE_closed, hE_open⟩ hE_ne
  have heq_open : ∀ s : ℝ, ∀ t ∈ Set.Ioo a b,
      C₁.extFun (s, t) = C₂.extFun (s + s₂, t + t₂ - C₂.width / 2) := fun s t ht ↦ by
    have hmemE : (⟨(s, t), ⟨trivial, ht⟩⟩ : Ω) ∈ E := hE_univ ▸ Set.mem_univ _
    rw [C₁.ext_eq_on_open s t (hΩ_sub1 (s, t) ⟨trivial, ht⟩),
      C₂.ext_eq_on_open (s + s₂) (t + t₂ - C₂.width / 2) (hΩ_sub2 (s, t) ⟨trivial, ht⟩)]
    exact congrArg X.toCompletion hmemE
  -- Step 2: Pass to boundary limits on `ℝ × [a, b]` by continuity into `X.Completion`.
  have heq_closed : ∀ s : ℝ, ∀ t ∈ Set.Icc a b,
      C₁.extFun (s, t) = C₂.extFun (s + s₂, t + t₂ - C₂.width / 2) := fun s t ht ↦ by
    refine eqOn_Icc_of_eqOn_Ioo hab
      (C₁.continuousOn_ext.comp (continuous_const.prodMk continuous_id).continuousOn fun u hu ↦ by
        rw [hw]
        exact ⟨trivial, le_trans (le_max_left _ _) hu.1, le_trans hu.2 (min_le_left _ _)⟩)
      (C₂.continuousOn_ext.comp
        (continuous_const.prodMk
          ((continuous_id.add continuous_const).sub continuous_const)).continuousOn
        fun u hu ↦ ⟨trivial,
          by dsimp only [Pi.sub_apply, Pi.add_apply, id_eq]
             have := le_trans (le_max_right _ _) hu.1; linarith,
          by dsimp only [Pi.sub_apply, Pi.add_apply, id_eq]
             have := le_trans hu.2 (min_le_right _ _); linarith⟩)
      (fun u hu ↦ heq_open s u hu) t ht
  -- Step 3: Force `t₂ = C₂.width / 2` because bottom singularities cannot enter open cores.
  have ht₂_eq : t₂ = C₂.width / 2 := by
    rcases lt_trichotomy t₂ (C₂.width / 2) with hlt | heq | hgt
    · obtain ⟨sb, _, hsb⟩ := C₂.bot_singular
      rw [InfiniteTranslationSurface.mem_singularSet_iff] at hsb
      have ha_eq : a = C₂.width / 2 - t₂ := max_eq_right (by linarith)
      have ha_ioo : a ∈ Set.Ioo 0 C₁.width := by
        rw [ha_eq, hw]; exact ⟨by linarith, by linarith [ht₂.1, C₂.width_pos]⟩
      have h := heq_closed (sb - s₂) a ⟨le_rfl, hab.le⟩
      rw [show sb - s₂ + s₂ = sb by ring, show a + t₂ - C₂.width / 2 = 0 by linarith [ha_eq],
        C₁.ext_eq_on_open (sb - s₂) a ha_ioo] at h
      exact absurd ⟨C₁.toFun (sb - s₂, a), h⟩ hsb
    · exact heq
    · obtain ⟨sb, _, hsb⟩ := C₁.bot_singular
      rw [InfiniteTranslationSurface.mem_singularSet_iff] at hsb
      have ha_eq : a = 0 := max_eq_left (by linarith)
      have h0_mem : (0 : ℝ) ∈ Set.Icc a b := ⟨ha_eq.le, ha_eq ▸ hab.le⟩
      have ht_ioo : (0 : ℝ) + t₂ - C₂.width / 2 ∈ Set.Ioo 0 C₂.width :=
        ⟨by linarith, by linarith [ht₂.2, C₂.width_pos]⟩
      have h := heq_closed sb 0 h0_mem
      rw [C₂.ext_eq_on_open (sb + s₂) _ ht_ioo] at h
      exact absurd ⟨C₂.toFun (sb + s₂, 0 + t₂ - C₂.width / 2), h.symm⟩ hsb
  refine ⟨s₂, fun s t ht ↦ ?_⟩
  have ha0 : a = 0 := by dsimp only [a]; rw [ht₂_eq, sub_self, max_self]
  have hbw : b = C₂.width := by dsimp only [b]; rw [ht₂_eq]; simp
  have h := heq_closed s t (by rwa [ha0, hbw])
  rwa [ht₂_eq, add_sub_cancel_right] at h

private lemma circle_shift_card_mul_eq_int_mul {c : ℝ} (hc : 0 < c) {F : Finset ℝ}
    (hF_sub : ∀ x ∈ F, x ∈ Set.Ico 0 c) {Δ : ℝ}
    (hF_inv : ∀ x ∈ F, x + Δ - (⌊(x + Δ) / c⌋ : ℝ) * c ∈ F) :
    ∃ k : ℤ, (F.card : ℝ) * Δ = (k : ℝ) * c := by
  let f : ℝ → ℝ := fun x ↦ x + Δ - (⌊(x + Δ) / c⌋ : ℝ) * c
  have hf_inj : Set.InjOn f F := by
    intro x hx y hy hxy
    have hx_ico := hF_sub x hx
    have hy_ico := hF_sub y hy
    let m : ℤ := ⌊(x + Δ) / c⌋ - ⌊(y + Δ) / c⌋
    have hdiff : x - y = (m : ℝ) * c := by
      dsimp only [f] at hxy
      dsimp only [m]
      push_cast
      linarith
    have hlt : |x - y| < c := by
      rw [abs_lt]; exact ⟨by linarith [hx_ico.1, hy_ico.2], by linarith [hx_ico.2, hy_ico.1]⟩
    have hm0 : m = 0 := by
      by_contra hne
      have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      rw [hdiff, abs_mul, abs_of_pos hc] at hlt
      nlinarith
    rw [hm0, Int.cast_zero, zero_mul] at hdiff
    linarith
  have himg_eq : F.image f = F :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hF_inv)
      (by rw [Finset.card_image_of_injOn hf_inj])
  have hsum_eq : ∑ x ∈ F, f x = ∑ x ∈ F, x := by
    have h := Finset.sum_image (f := fun x : ℝ ↦ x) (g := f) (s := F)
      (fun x hx y hy hxy ↦ hf_inj hx hy hxy)
    rw [himg_eq] at h
    exact h.symm
  have hsum_expand : ∑ x ∈ F, f x =
      (∑ x ∈ F, x) + (F.card : ℝ) * Δ - ((∑ x ∈ F, ⌊(x + Δ) / c⌋ : ℤ) : ℝ) * c := by
    dsimp only [f]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.sum_mul, Int.cast_sum]
  refine ⟨∑ x ∈ F, ⌊(x + Δ) / c⌋, ?_⟩
  linarith

private lemma exists_square_shift_of_parabolic_fixes_cylinder {X : InfiniteTranslationSurface.{u}}
    (φ : AffineDiffeo X) (hpar : (φ.deriv : Matrix (Fin 2) (Fin 2) ℝ).IsParabolic)
    (C : InfFlatCylinder X)
    (hfixDir : IsParallelDir (AffineDiffeo.mapAngle φ.deriv C.angle) C.angle)
    (hfixCyl : φ.toHomeomorph '' C.openImage = C.openImage) :
    parabolicSquareShear φ.deriv C.angle ≠ 0 ∧
      ∃ s₀ : ℝ, ∀ s : ℝ, ∀ t ∈ Set.Icc 0 C.width,
        (φ.comp φ).extHomeomorph (C.extFun (s, t)) =
          C.extFun (s + s₀ + parabolicSquareShear φ.deriv C.angle * t, t) := by
  obtain ⟨_, hp_ne, hB2_dir, hB2_perp⟩ := parabolic_square_action hpar hfixDir
  let p := parabolicSquareShear φ.deriv C.angle
  let ψ := φ.comp φ
  have hψ_deriv : ψ.deriv = φ.deriv ^ 2 := by simp [ψ, sq]
  have hψ_s : AffineDiffeo.stretchFactor ψ.deriv C.angle = 1 := by
    rw [AffineDiffeo.stretchFactor_def, hψ_deriv, hB2_dir, AffineDiffeo.vecNorm_def]
    simp [Real.cos_sq_add_sin_sq]
  have hψ_dir : dirVec (AffineDiffeo.mapAngle ψ.deriv C.angle) = dirVec C.angle := by
    have h := AffineDiffeo.stretchFactor_smul_dirVec_mapAngle ψ.deriv C.angle
    rw [hψ_s, one_smul, hψ_deriv, hB2_dir] at h
    rw [hψ_deriv]
    exact h
  have hψ_cyl : ψ.toHomeomorph '' C.openImage = C.openImage := by
    rw [AffineDiffeo.comp_toHomeomorph]
    change (φ.toHomeomorph ∘ φ.toHomeomorph) '' C.openImage = C.openImage
    rw [Set.image_comp, hfixCyl, hfixCyl]
  let C' := ψ.mapCylinder C
  have hC'_dir : dirVec C'.angle = dirVec C.angle := by
    rw [AffineDiffeo.mapCylinder_angle]
    exact hψ_dir
  have hC'_w : C'.width = C.width := by
    rw [AffineDiffeo.mapCylinder_width, hψ_s, inv_one, one_mul]
  have hC'_img : C'.openImage = C.openImage := by
    rw [AffineDiffeo.mapCylinder_openImage, hψ_cyl]
  obtain ⟨s₀, hshift⟩ := exists_shift_eqOn_cylinder hC'_dir hC'_w hC'_img
  have hα_eq : (ψ.deriv.1.mulVec (perpDirVec C.angle)) 0 *
        Real.cos (AffineDiffeo.mapAngle ψ.deriv C.angle) +
      (ψ.deriv.1.mulVec (perpDirVec C.angle)) 1 *
        Real.sin (AffineDiffeo.mapAngle ψ.deriv C.angle) = p := by
    have hc := congrFun hψ_dir 0
    have hs := congrFun hψ_dir 1
    simp only [dirVec_zero, dirVec_one] at hc hs
    rw [hc, hs, hψ_deriv, hB2_perp]
    have hcs := Real.cos_sq_add_sin_sq C.angle
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dirVec_zero, dirVec_one,
      perpDirVec_zero, perpDirVec_one]
    linear_combination p * hcs
  refine ⟨hp_ne, s₀, fun s t ht ↦ ?_⟩
  have h1 := hshift (s + p * t) t ht
  rw [AffineDiffeo.mapCylinder_extFun ψ C (s + p * t) t] at h1
  simp only [hψ_s, hα_eq] at h1
  have harg : s + p * t + s₀ = s + s₀ + p * t := by ring
  simpa only [mul_one, one_mul, div_one, add_sub_cancel_right, harg] using h1

/-- **Geometric parabolic shear divisibility**: if a parabolic affine diffeomorphism `φ` fixes
direction `C.angle` up to parallelism and fixes the open core `C.openImage` of a flat cylinder
`C` whose bottom and top boundary singular parameter sets are finite of sizes $N_b, N_t \ge 1$,
then $(N_b N_t) \cdot \mathrm{parabolicSquareShear}(D\phi, C.\mathrm{angle}) = n \cdot m^{-1}(C)$
for a nonzero integer $n \in \mathbb{Z}$, where $m^{-1}(C) = c / w$ is the inverse modulus. -/
theorem exists_int_mul_invModulus_of_parabolic_fixes_cylinder
    {X : InfiniteTranslationSurface.{u}}
    (φ : AffineDiffeo X) (hpar : (φ.deriv : Matrix (Fin 2) (Fin 2) ℝ).IsParabolic)
    (C : InfFlatCylinder X)
    (hfixDir : IsParallelDir (AffineDiffeo.mapAngle φ.deriv C.angle) C.angle)
    (hfixCyl : φ.toHomeomorph '' C.openImage = C.openImage)
    (hbot : C.botSingSet.Finite) (htop : C.topSingSet.Finite) :
    ∃ n : ℤ, n ≠ 0 ∧
      ((hbot.toFinset.card * htop.toFinset.card : ℕ) : ℝ) *
        parabolicSquareShear φ.deriv C.angle = (n : ℝ) * C.invModulus := by
  -- Step 1: Extract the square-action shift `s₀` and shear `p` on the closed strip of `C`.
  let p := parabolicSquareShear φ.deriv C.angle
  let ψ := φ.comp φ
  obtain ⟨hp_ne, s₀, hψ_ext⟩ :=
    exists_square_shift_of_parabolic_fixes_cylinder φ hpar C hfixDir hfixCyl
  -- Step 2: Deduce that modulo-`c` shifts by `s₀` and `s₀ + p * width` preserve `botSingSet` and
  -- `topSingSet`, yielding integer multiples `N_b s₀ = k_b c` and `N_t (s₀ + p w) = k_t c`.
  have hred_inv : ∀ t₀ Δ : ℝ, t₀ ∈ Set.Icc 0 C.width →
      (∀ s : ℝ, ψ.extHomeomorph (C.extFun (s, t₀)) = C.extFun (s + Δ, t₀)) →
      ∀ s : ℝ, C.extFun (s, t₀) ∈ X.singularSet →
        C.extFun (s + Δ - (⌊(s + Δ) / C.circumference⌋ : ℝ) * C.circumference, t₀) ∈
          X.singularSet := fun t₀ Δ ht₀ hstep s hs ↦ by
    have hper := C.ext_periodic_zsmul (-⌊(s + Δ) / C.circumference⌋) (s + Δ) t₀ ht₀
    have harg : s + Δ + ((-⌊(s + Δ) / C.circumference⌋ : ℤ) : ℝ) * C.circumference =
        s + Δ - (⌊(s + Δ) / C.circumference⌋ : ℝ) * C.circumference := by push_cast; ring
    rw [← harg, hper, ← hstep s]
    exact ψ.extHomeomorph_maps_singularSet hs
  have hbot_inv : ∀ x ∈ hbot.toFinset,
      x + s₀ - (⌊(x + s₀) / C.circumference⌋ : ℝ) * C.circumference ∈ hbot.toFinset := by
    intro x hx
    rw [Set.Finite.mem_toFinset, InfFlatCylinder.mem_botSingSet_iff] at hx ⊢
    refine ⟨sub_floor_div_mul_mem_Ico C.circumference_pos (x + s₀),
      hred_inv 0 s₀ ⟨le_rfl, C.width_pos.le⟩
        (fun s ↦ by
          have h := hψ_ext s 0 ⟨le_rfl, C.width_pos.le⟩
          simpa only [mul_zero, add_zero] using h) x hx.2⟩
  have htop_inv : ∀ x ∈ htop.toFinset,
      x + (s₀ + p * C.width) -
        (⌊(x + (s₀ + p * C.width)) / C.circumference⌋ : ℝ) * C.circumference ∈ htop.toFinset := by
    intro x hx
    rw [Set.Finite.mem_toFinset, InfFlatCylinder.mem_topSingSet_iff] at hx ⊢
    refine ⟨sub_floor_div_mul_mem_Ico C.circumference_pos (x + (s₀ + p * C.width)),
      hred_inv C.width (s₀ + p * C.width) ⟨C.width_pos.le, le_rfl⟩
        (fun s ↦ by
          have h := hψ_ext s C.width ⟨C.width_pos.le, le_rfl⟩
          rwa [add_assoc] at h) x hx.2⟩
  obtain ⟨kb, hkb⟩ := circle_shift_card_mul_eq_int_mul C.circumference_pos
    (fun x hx ↦
      ((InfFlatCylinder.mem_botSingSet_iff C).mp ((Set.Finite.mem_toFinset hbot).mp hx)).1)
    hbot_inv
  obtain ⟨kt, hkt⟩ := circle_shift_card_mul_eq_int_mul C.circumference_pos
    (fun x hx ↦
      ((InfFlatCylinder.mem_topSingSet_iff C).mp ((Set.Finite.mem_toFinset htop).mp hx)).1)
    htop_inv
  -- Step 3: Eliminate `s₀` to obtain `(N_b N_t) p = (N_b k_t - N_t k_b) m⁻¹(C)` with `n ≠ 0`.
  let Nb : ℕ := hbot.toFinset.card
  let Nt : ℕ := htop.toFinset.card
  have hNb_pos : 0 < Nb := Finset.card_pos.mpr <| by
    obtain ⟨s, hs⟩ := C.botSingSet_nonempty
    exact ⟨s, (Set.Finite.mem_toFinset hbot).mpr hs⟩
  have hNt_pos : 0 < Nt := Finset.card_pos.mpr <| by
    obtain ⟨s, hs⟩ := C.topSingSet_nonempty
    exact ⟨s, (Set.Finite.mem_toFinset htop).mpr hs⟩
  let n : ℤ := (Nb : ℤ) * kt - (Nt : ℤ) * kb
  have hrel : ((Nb * Nt : ℕ) : ℝ) * p = (n : ℝ) * C.invModulus := by
    rw [InfFlatCylinder.invModulus_def]
    have hw_ne : C.width ≠ 0 := C.width_pos.ne'
    have hcomb : ((Nb : ℝ) * (Nt : ℝ)) * (p * C.width) = (n : ℝ) * C.circumference := by
      dsimp only [n]
      push_cast
      linear_combination (Nb : ℝ) * hkt - (Nt : ℝ) * hkb
    rw [Nat.cast_mul]
    field_simp [hw_ne]
    linarith
  have hn_ne : n ≠ 0 := by
    intro hn0
    rw [hn0, Int.cast_zero, zero_mul] at hrel
    have hprod_ne : ((Nb * Nt : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.mul_pos hNb_pos hNt_pos).ne'
    exact hp_ne ((mul_eq_zero.mp hrel).resolve_left hprod_ne)
  exact ⟨n, hn_ne, hrel⟩

/-- **Conformal-modulus form of parabolic shear divisibility**: in terms of the standard conformal
modulus $m(C) = w / c = m^{-1}(C)^{-1}$,
$(N_b N_t) \cdot \mathrm{parabolicSquareShear}(D\phi, C.\mathrm{angle}) \cdot m(C) = n$ for a
nonzero integer $n \in \mathbb{Z}$. -/
theorem exists_int_eq_mul_modulus_of_parabolic_fixes_cylinder
    {X : InfiniteTranslationSurface.{u}}
    (φ : AffineDiffeo X) (hpar : (φ.deriv : Matrix (Fin 2) (Fin 2) ℝ).IsParabolic)
    (C : InfFlatCylinder X)
    (hfixDir : IsParallelDir (AffineDiffeo.mapAngle φ.deriv C.angle) C.angle)
    (hfixCyl : φ.toHomeomorph '' C.openImage = C.openImage)
    (hbot : C.botSingSet.Finite) (htop : C.topSingSet.Finite) :
    ∃ n : ℤ, n ≠ 0 ∧
      ((hbot.toFinset.card * htop.toFinset.card : ℕ) : ℝ) *
        parabolicSquareShear φ.deriv C.angle * C.modulus = (n : ℝ) := by
  obtain ⟨n, hn, hrel⟩ :=
    exists_int_mul_invModulus_of_parabolic_fixes_cylinder φ hpar C hfixDir hfixCyl hbot htop
  refine ⟨n, hn, ?_⟩
  rw [hrel, mul_assoc, mul_comm C.invModulus C.modulus, C.modulus_mul_invModulus, mul_one]

/-! ### 2. Parabolic Stabilizer Obstructions -/

/-- **Unbounded-inverse-moduli obstruction (bounded boundary singularities)**: if a cylinder
decomposition `D` in direction `θ` has a subsequence of cylinders whose inverse moduli
`invModulus = c / w` tend to `+∞` and whose bottom and top boundary singular sets have uniformly
bounded finite cardinalities `≤ K`, then no parabolic affine diffeomorphism fixes direction `θ`
and stabilizes every cylinder of `D`. -/
theorem no_parabolic_stabilizer_of_unbounded_invModuli_bdd_sing
    {X : InfiniteTranslationSurface.{u}} {θ : ℝ} (D : InfCylinderDecomposition.{u, v} X θ)
    (u : ℕ → D.Index) (hmod : Tendsto (fun n ↦ (D.cyl (u n)).invModulus) atTop atTop)
    {K : ℕ} (hbdd : ∀ n, ∃ (hb : (D.cyl (u n)).botSingSet.Finite)
      (ht : (D.cyl (u n)).topSingSet.Finite), hb.toFinset.card ≤ K ∧ ht.toFinset.card ≤ K) :
    ¬ ∃ φ : AffineDiffeo X,
        (φ.deriv : Matrix (Fin 2) (Fin 2) ℝ).IsParabolic ∧
        IsParallelDir (AffineDiffeo.mapAngle φ.deriv θ) θ ∧
        (∀ i : D.Index, φ.toHomeomorph '' (D.cyl i).openImage = (D.cyl i).openImage) := by
  rintro ⟨φ, hpar, hfixDir, hfixAll⟩
  let p := parabolicSquareShear φ.deriv θ
  let B : ℝ := ((K * K : ℕ) : ℝ) * |p|
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hmod.eventually_gt_atTop B)
  obtain ⟨hb, ht, hbc, htc⟩ := hbdd N
  have hfixC : IsParallelDir (AffineDiffeo.mapAngle φ.deriv (D.cyl (u N)).angle)
      (D.cyl (u N)).angle :=
    isParallelDir_mapAngle_cyl D φ.deriv hfixDir (u N)
  obtain ⟨n, hn_ne, hrel⟩ := exists_int_mul_invModulus_of_parabolic_fixes_cylinder φ hpar
    (D.cyl (u N)) hfixC (hfixAll (u N)) hb ht
  have hp_eq : parabolicSquareShear φ.deriv (D.cyl (u N)).angle = p :=
    parabolicSquareShear_eq_of_isParallelDir φ.deriv (D.parallel (u N))
  rw [hp_eq] at hrel
  have hm_pos : 0 < (D.cyl (u N)).invModulus := (D.cyl (u N)).invModulus_pos
  have hn_ge : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn_ne
  have habs : ((hb.toFinset.card * ht.toFinset.card : ℕ) : ℝ) * |p| =
      |(n : ℝ)| * (D.cyl (u N)).invModulus := by
    have h1 := congrArg abs hrel
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_mul, abs_of_pos hm_pos] at h1
    exact h1
  have hcard_le : ((hb.toFinset.card * ht.toFinset.card : ℕ) : ℝ) ≤ ((K * K : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul hbc htc
  have hle_B : ((hb.toFinset.card * ht.toFinset.card : ℕ) : ℝ) * |p| ≤ B :=
    mul_le_mul_of_nonneg_right hcard_le (abs_nonneg p)
  have hgt : B < (D.cyl (u N)).invModulus := hN N le_rfl
  nlinarith

/-- **Rigid-spine parabolic obstruction**: on a finite-area infinite-type translation surface `X`,
if a cylinder decomposition `D` in direction `θ` admits a rigid spine `σ` and has uniformly bounded
boundary-singularity counts on its cylinders, then no parabolic affine diffeomorphism fixes
direction `θ` and stabilizes the cylinders of `D`. -/
theorem no_parabolic_stabilizer_of_rigidSpine_bdd_sing {X : InfiniteTranslationSurface.{u}}
    (hfin : X.HasFiniteArea) {θ : ℝ} (D : InfCylinderDecomposition.{u, v} X θ)
    {σ : SaddleConnection X} (hspine : IsRigidSpine D σ)
    {K : ℕ} (hbdd : ∀ i : D.Index, ∃ (hb : (D.cyl i).botSingSet.Finite)
      (ht : (D.cyl i).topSingSet.Finite), hb.toFinset.card ≤ K ∧ ht.toFinset.card ≤ K) :
    ¬ ∃ φ : AffineDiffeo X,
        (φ.deriv : Matrix (Fin 2) (Fin 2) ℝ).IsParabolic ∧
        IsParallelDir (AffineDiffeo.mapAngle φ.deriv θ) θ ∧
        (∀ i : D.Index, φ.toHomeomorph '' (D.cyl i).openImage = (D.cyl i).openImage) := by
  obtain ⟨u, _, _, hmod, _⟩ :=
    D.exists_injective_tendsto_invModulus_atTop_of_isRigidSpine hfin hspine
  exact no_parabolic_stabilizer_of_unbounded_invModuli_bdd_sing D u hmod (fun n ↦ hbdd (u n))

private lemma chart_boundary_sing_gap {X : InfiniteTranslationSurface.{u}}
    {e : OpenPartialHomeomorph X.Carrier (Fin 2 → ℝ)}
    (he : e ∈ ChartedSpace.atlas (H := Fin 2 → ℝ) (M := X.Carrier))
    {c₀ : Fin 2 → ℝ} {r : ℝ} (hr : 0 < r) (hball : Metric.ball c₀ r ⊆ e.target)
    {C : InfFlatCylinder X} (hw : C.width < r / 4)
    {s₀ t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo 0 C.width)
    (hz_src : C.toFun (s₀, t₀) ∈ e.source)
    (hz_ball : e (C.toFun (s₀, t₀)) ∈ Metric.ball c₀ (r / 2)) :
    ∀ s ∈ Set.Icc (s₀ - r / 4) (s₀ + r / 4),
      C.extFun (s, 0) ∉ X.singularSet ∧ C.extFun (s, C.width) ∉ X.singularSet := by
  let z := C.toFun (s₀, t₀)
  let f : ℝ × ℝ → Fin 2 → ℝ := fun p ↦ e z + dirFrame C.angle (p.1 - s₀) (p.2 - t₀)
  let g : ℝ × ℝ → X.Carrier := fun p ↦ e.symm (f p)
  have hdirFrame_norm : ∀ a b : ℝ, ‖dirFrame C.angle a b‖ ≤ |a| + |b| := fun a b ↦ by
    rw [pi_norm_le_iff_of_nonneg (add_nonneg (abs_nonneg a) (abs_nonneg b))]
    intro i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Real.norm_eq_abs, dirFrame_zero]
      have h1 : |a * Real.cos C.angle - b * Real.sin C.angle| ≤
          |a * Real.cos C.angle| + |b * Real.sin C.angle| := abs_sub _ _
      rw [abs_mul, abs_mul] at h1
      have h2 : |a| * |Real.cos C.angle| ≤ |a| * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
      have h3 : |b| * |Real.sin C.angle| ≤ |b| * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
      linarith
    · simp only [Fin.mk_one, Fin.isValue, Real.norm_eq_abs, dirFrame_one]
      have h1 : |a * Real.sin C.angle + b * Real.cos C.angle| ≤
          |a * Real.sin C.angle| + |b * Real.cos C.angle| := abs_add_le _ _
      rw [abs_mul, abs_mul] at h1
      have h2 : |a| * |Real.sin C.angle| ≤ |a| * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
      have h3 : |b| * |Real.cos C.angle| ≤ |b| * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
      linarith
  let Rcl : Set (ℝ × ℝ) := Set.Icc (s₀ - r / 4) (s₀ + r / 4) ×ˢ Set.Icc 0 C.width
  have hf_ball : ∀ p ∈ Rcl, f p ∈ Metric.ball c₀ r := fun p hp ↦ by
    rw [Metric.mem_ball] at hz_ball ⊢
    have hds : |p.1 - s₀| ≤ r / 4 := abs_le.mpr ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
    have hdt : |p.2 - t₀| < r / 4 := abs_lt.mpr
      ⟨by linarith [hp.2.1, ht₀.2, hw], by linarith [hp.2.2, ht₀.1, hw]⟩
    calc dist (f p) c₀
        ≤ dist (f p) (e z) + dist (e z) c₀ := dist_triangle _ _ _
      _ = ‖dirFrame C.angle (p.1 - s₀) (p.2 - t₀)‖ + dist (e z) c₀ := by
          simp only [f, dist_eq_norm, add_sub_cancel_left]
      _ ≤ |p.1 - s₀| + |p.2 - t₀| + dist (e z) c₀ := by
          linarith [hdirFrame_norm (p.1 - s₀) (p.2 - t₀)]
      _ < r / 4 + r / 4 + r / 2 := by linarith
      _ = r := by ring
  have hf_tgt : ∀ p ∈ Rcl, f p ∈ e.target := fun p hp ↦ hball (hf_ball p hp)
  have hf_cont : Continuous f := by
    have h1 : Continuous (fun p : ℝ × ℝ ↦ (p.1 - s₀) • dirVec C.angle) :=
      (continuous_fst.sub continuous_const).smul continuous_const
    have h2 : Continuous (fun p : ℝ × ℝ ↦ (p.2 - t₀) • perpDirVec C.angle) :=
      (continuous_snd.sub continuous_const).smul continuous_const
    dsimp only [f]
    simp_rw [dirFrame_def]
    exact continuous_const.add (h1.add h2)
  have hg_cont : ContinuousOn g Rcl := e.continuousOn_symm.comp hf_cont.continuousOn hf_tgt
  let Ω : Set (ℝ × ℝ) := Set.Icc (s₀ - r / 4) (s₀ + r / 4) ×ˢ Set.Ioo 0 C.width
  have hΩ_sub : Ω ⊆ Rcl := Set.prod_mono Subset.rfl Set.Ioo_subset_Icc_self
  have hΩ_conn : IsConnected Ω :=
    (isConnected_Icc (by linarith)).prod (isConnected_Ioo C.width_pos)
  have hc1 : ContinuousOn C.toFun Ω :=
    C.openImage_continuousOn.mono fun p hp ↦ ⟨trivial, hp.2⟩
  have hc2 : ContinuousOn g Ω := hg_cont.mono hΩ_sub
  let E : Set Ω := { p | C.toFun p.1 = g p.1 }
  have hE_closed : IsClosed E := isClosed_eq hc1.domRestrict hc2.domRestrict
  have hE_ne : E.Nonempty := ⟨⟨(s₀, t₀), ⟨⟨by linarith, by linarith⟩, ht₀⟩⟩, by
    change C.toFun (s₀, t₀) = e.symm (e z + dirFrame C.angle (s₀ - s₀) (t₀ - t₀))
    simp only [sub_self, dirFrame_zero_zero, add_zero]
    exact (e.left_inv hz_src).symm⟩
  have hE_open : IsOpen E := by
    rw [isOpen_iff_mem_nhds]
    intro p₀ hp₀
    have hp₀_eq : C.toFun p₀.1 = e.symm (f p₀.1) := hp₀
    have hp₀_tgt : f p₀.1 ∈ e.target := hf_tgt p₀.1 (hΩ_sub p₀.2)
    set e₀ := chartAt (Fin 2 → ℝ) (C.toFun p₀.1)
    have hp₀_src : f p₀.1 ∈ (e.symm.trans e₀).source := by
      refine ⟨hp₀_tgt, ?_⟩
      change e.symm (f p₀.1) ∈ e₀.source
      rw [← hp₀_eq]
      exact mem_chart_source _ _
    obtain ⟨c, hc⟩ := X.trans_translation e he e₀ (chart_mem_atlas _ _) (f p₀.1) hp₀_src
    have hc_val : e₀ (C.toFun p₀.1) = f p₀.1 + c := by
      have h0 := hc.self_of_nhds
      change e₀ (e.symm (f p₀.1)) = f p₀.1 + c at h0
      rwa [← hp₀_eq] at h0
    have htrans_ev : ∀ᶠ p in 𝓝 p₀.1, f p ∈ (e.symm.trans e₀).source ∧
        (e.symm.trans e₀) (f p) = f p + c :=
      hf_cont.continuousAt.eventually
        (Filter.Eventually.and ((e.symm.trans e₀).open_source.mem_nhds hp₀_src) hc)
    have hloc := C.local_translation p₀.1.1 p₀.1.2 p₀.2.2
    have hdiff_f : ∀ p : ℝ × ℝ,
        f p - f p₀.1 = dirFrame C.angle (p.1 - p₀.1.1) (p.2 - p₀.1.2) := fun p ↦ by
      ext i; fin_cases i
      · simp only [f, Pi.sub_apply, Pi.add_apply, Fin.zero_eta, Fin.isValue, dirFrame_zero]
        ring
      · simp only [f, Pi.sub_apply, Pi.add_apply, Fin.mk_one, Fin.isValue, dirFrame_one]
        ring
    have hev : ∀ᶠ p in 𝓝 p₀.1, C.toFun p = g p := by
      filter_upwards [hloc, htrans_ev] with p ⟨hp1, heq1⟩ ⟨hp2, heq2⟩
      have hg_src : g p ∈ e₀.source := hp2.2
      have hg_eq : e₀ (g p) =
          e₀ (C.toFun p₀.1) + dirFrame C.angle (p.1 - p₀.1.1) (p.2 - p₀.1.2) := by
        change (e.symm.trans e₀) (f p) = _
        rw [heq2, hc_val, ← hdiff_f p]
        abel
      exact e₀.injOn hp1 hg_src (heq1.trans hg_eq.symm)
    exact continuous_subtype_val.continuousAt.eventually hev
  have hconn : ConnectedSpace Ω := Subtype.connectedSpace hΩ_conn
  have hE_univ : E = Set.univ := IsClopen.eq_univ ⟨hE_closed, hE_open⟩ hE_ne
  have heq_closed : ∀ s ∈ Set.Icc (s₀ - r / 4) (s₀ + r / 4), ∀ t ∈ Set.Icc 0 C.width,
      C.extFun (s, t) = X.toCompletion (g (s, t)) := fun s hs t ht ↦ by
    refine eqOn_Icc_of_eqOn_Ioo C.width_pos
      (C.continuousOn_ext.comp (continuous_const.prodMk continuous_id).continuousOn
        fun u hu ↦ ⟨trivial, hu⟩)
      (X.isEmbedding_toCompletion.continuous.comp_continuousOn <|
        hg_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun u hu ↦ ⟨hs, hu⟩)
      (fun u hu ↦ by
        have hmemE : (⟨(s, u), ⟨hs, hu⟩⟩ : Ω) ∈ E := hE_univ ▸ Set.mem_univ _
        exact (C.ext_eq_on_open s u hu).trans (congrArg X.toCompletion hmemE))
      t ht
  intro s hs
  refine ⟨?_, ?_⟩
  · rw [InfiniteTranslationSurface.mem_singularSet_iff, not_not]
    exact ⟨g (s, 0), (heq_closed s hs 0 ⟨le_rfl, C.width_pos.le⟩).symm⟩
  · rw [InfiniteTranslationSurface.mem_singularSet_iff, not_not]
    exact ⟨g (s, C.width), (heq_closed s hs C.width ⟨C.width_pos.le, le_rfl⟩).symm⟩

private lemma exists_small_denom_of_periodic_gap {c δ Δ a : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    {S : Set ℝ} (hS_ne : S.Nonempty)
    (hS_c : ∀ x ∈ S, x + c ∈ S ∧ x - c ∈ S)
    (hS_Δ : ∀ x ∈ S, x + Δ ∈ S ∧ x - Δ ∈ S)
    (hgap : ∀ x ∈ Set.Icc a (a + δ), x ∉ S) :
    ∃ (q : ℕ) (m : ℤ), 1 ≤ q ∧ (q : ℝ) ≤ 2 * c / δ ∧ (q : ℝ) * Δ = (m : ℝ) * c := by
  -- Step 1: Show every positive lattice generator `g` of `S` satisfies `δ ≤ g`, hence `δ ≤ c`.
  have hshift_z : ∀ (d : ℝ), (∀ x ∈ S, x + d ∈ S ∧ x - d ∈ S) →
      ∀ (k : ℤ) (x : ℝ), x ∈ S → x + (k : ℝ) * d ∈ S := fun d hd k ↦ by
    refine Int.induction_on k ?_ ?_ ?_
    · intro x hx; simpa using hx
    · intro n ih x hx
      have h1 := (hd _ (ih x hx)).1
      have harg : x + ((n : ℤ) : ℝ) * d + d = x + (((n : ℤ) + 1 : ℤ) : ℝ) * d := by
        push_cast; ring
      rwa [← harg]
    · intro n ih x hx
      have h1 := (hd _ (ih x hx)).2
      have harg : x + ((-n : ℤ) : ℝ) * d - d = x + (((-n : ℤ) - 1 : ℤ) : ℝ) * d := by
        push_cast; ring
      rwa [← harg]
  obtain ⟨x₀, hx₀⟩ := hS_ne
  have hlat : ∀ u v : ℤ, x₀ + (u : ℝ) * Δ + (v : ℝ) * c ∈ S := fun u v ↦
    hshift_z c hS_c v _ (hshift_z Δ hS_Δ u x₀ hx₀)
  have hstep_ge : ∀ g : ℝ, 0 < g → (∀ k : ℤ, x₀ + (k : ℝ) * g ∈ S) → δ ≤ g := by
    intro g hg hper
    by_contra hlt
    push Not at hlt
    let k : ℤ := ⌊(a - x₀) / g⌋ + 1
    have hlow : a < x₀ + (k : ℝ) * g := by
      have h1 : (a - x₀) / g < (k : ℝ) := by
        dsimp only [k]; push_cast; exact Int.lt_floor_add_one _
      have h2 := (div_lt_iff₀ hg).mp h1
      linarith
    have hhi : x₀ + (k : ℝ) * g < a + δ := by
      have h1 : (⌊(a - x₀) / g⌋ : ℝ) ≤ (a - x₀) / g := Int.floor_le _
      have h2 := (le_div_iff₀ hg).mp h1
      have hk : (k : ℝ) = (⌊(a - x₀) / g⌋ : ℝ) + 1 := by dsimp only [k]; push_cast; rfl
      rw [hk]
      linarith
    exact hgap (x₀ + (k : ℝ) * g) ⟨hlow.le, hhi.le⟩ (hper k)
  have hδ_le_c : δ ≤ c := hstep_ge c hc fun k ↦ by
    simpa using hlat 0 k
  -- Step 2: Partition `[0, c)` into `N = ⌊c / δ⌋ + 1` buckets of width `< δ` and apply pigeonhole.
  let N : ℕ := Nat.floor (c / δ) + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hN_pos_r : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hstep_lt : c / (N : ℝ) < δ := by
    rw [div_lt_iff₀ hN_pos_r]
    have hlt : c / δ < (N : ℝ) := by
      dsimp only [N]; push_cast; exact Nat.lt_floor_add_one (c / δ)
    have := (div_lt_iff₀ hδ).mp hlt
    linarith
  have hN_le : (N : ℝ) ≤ 2 * c / δ := by
    have hfl : (Nat.floor (c / δ) : ℝ) ≤ c / δ := Nat.floor_le (div_pos hc hδ).le
    have h1 : (1 : ℝ) ≤ c / δ := (one_le_div hδ).mpr hδ_le_c
    have hN_cast : (N : ℝ) = (Nat.floor (c / δ) : ℝ) + 1 := by dsimp only [N]; push_cast; rfl
    have h2 : 2 * c / δ = c / δ + c / δ := by ring
    linarith
  let y : Fin (N + 1) → ℝ := fun k ↦ (k.val : ℝ) * Δ - (⌊(k.val : ℝ) * Δ / c⌋ : ℝ) * c
  have hy_mem : ∀ k : Fin (N + 1), y k ∈ Set.Ico 0 c := fun k ↦
    sub_floor_div_mul_mem_Ico hc ((k.val : ℝ) * Δ)
  have hstep_pos : 0 < c / (N : ℝ) := div_pos hc hN_pos_r
  let bucket : Fin (N + 1) → Fin N := fun k ↦
    ⟨Nat.floor (y k / (c / (N : ℝ))), by
      rw [Nat.floor_lt (div_nonneg (hy_mem k).1 hstep_pos.le)]
      rw [div_lt_iff₀ hstep_pos]
      have hmul : (N : ℝ) * (c / (N : ℝ)) = c := mul_div_cancel₀ c hN_pos_r.ne'
      linarith [(hy_mem k).2]⟩
  have hcard_lt : Fintype.card (Fin N) < Fintype.card (Fin (N + 1)) := by simp
  obtain ⟨k₁, k₂, hne, hbeq⟩ := Fintype.exists_ne_map_eq_of_card_lt bucket hcard_lt
  -- Step 3: Any collision in the same bucket gives `|q Δ - m c| < δ`, forcing `q Δ = m c`.
  have hmain : ∀ a₁ a₂ : Fin (N + 1), a₁.val < a₂.val → bucket a₁ = bucket a₂ →
      ∃ (q : ℕ) (m : ℤ), 1 ≤ q ∧ (q : ℝ) ≤ 2 * c / δ ∧ (q : ℝ) * Δ = (m : ℝ) * c := by
    intro a₁ a₂ hlt heq_b
    let q : ℕ := a₂.val - a₁.val
    let m : ℤ := ⌊(a₂.val : ℝ) * Δ / c⌋ - ⌊(a₁.val : ℝ) * Δ / c⌋
    have hq_ge : 1 ≤ q := Nat.sub_pos_of_lt hlt
    have hq_le_N : q ≤ N := by omega
    have hq_le : (q : ℝ) ≤ 2 * c / δ :=
      le_trans (by exact_mod_cast hq_le_N) hN_le
    have hdiff_eq : (q : ℝ) * Δ - (m : ℝ) * c = y a₂ - y a₁ := by
      have hq_cast : (q : ℝ) = (a₂.val : ℝ) - (a₁.val : ℝ) := by
        dsimp only [q]; exact Nat.cast_sub hlt.le
      dsimp only [m, y]
      rw [hq_cast]
      push_cast
      ring
    have hfl_eq : Nat.floor (y a₁ / (c / (N : ℝ))) = Nat.floor (y a₂ / (c / (N : ℝ))) :=
      congrArg Fin.val heq_b
    have h1_lo : (Nat.floor (y a₁ / (c / (N : ℝ))) : ℝ) ≤ y a₁ / (c / (N : ℝ)) :=
      Nat.floor_le (div_nonneg (hy_mem a₁).1 hstep_pos.le)
    have h1_hi : y a₁ / (c / (N : ℝ)) < (Nat.floor (y a₁ / (c / (N : ℝ))) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have h2_lo : (Nat.floor (y a₁ / (c / (N : ℝ))) : ℝ) ≤ y a₂ / (c / (N : ℝ)) := by
      rw [hfl_eq]; exact Nat.floor_le (div_nonneg (hy_mem a₂).1 hstep_pos.le)
    have h2_hi : y a₂ / (c / (N : ℝ)) < (Nat.floor (y a₁ / (c / (N : ℝ))) : ℝ) + 1 := by
      rw [hfl_eq]; exact Nat.lt_floor_add_one _
    have hdiv_abs : |y a₂ / (c / (N : ℝ)) - y a₁ / (c / (N : ℝ))| < 1 :=
      abs_lt.mpr ⟨by linarith, by linarith⟩
    have hy_abs : |y a₂ - y a₁| < c / (N : ℝ) := by
      have hrew : y a₂ / (c / (N : ℝ)) - y a₁ / (c / (N : ℝ)) = (y a₂ - y a₁) / (c / (N : ℝ)) := by
        ring
      rw [hrew, abs_div, abs_of_pos hstep_pos, div_lt_one hstep_pos] at hdiv_abs
      exact hdiv_abs
    let d : ℝ := (q : ℝ) * Δ - (m : ℝ) * c
    have hd_lt : |d| < δ := by
      have hd_eq : d = y a₂ - y a₁ := hdiff_eq
      rw [hd_eq]
      exact lt_trans hy_abs hstep_lt
    have hd_zero : d = 0 := by
      by_contra hd_ne
      have habs_pos : 0 < |d| := abs_pos.mpr hd_ne
      have hper_abs : ∀ k : ℤ, x₀ + (k : ℝ) * |d| ∈ S := by
        intro k
        rcases le_or_gt 0 d with hd_nn | hd_neg
        · rw [abs_of_nonneg hd_nn]
          have harg : x₀ + (k : ℝ) * d =
              x₀ + ((k * (q : ℤ) : ℤ) : ℝ) * Δ + ((k * (-m) : ℤ) : ℝ) * c := by
            dsimp only [d]; push_cast; ring
          rw [harg]
          exact hlat (k * (q : ℤ)) (k * (-m))
        · rw [abs_of_neg hd_neg]
          have harg : x₀ + (k : ℝ) * (-d) =
              x₀ + (((-k) * (q : ℤ) : ℤ) : ℝ) * Δ + (((-k) * (-m) : ℤ) : ℝ) * c := by
            dsimp only [d]; push_cast; ring
          rw [harg]
          exact hlat ((-k) * (q : ℤ)) ((-k) * (-m))
      exact absurd (hstep_ge |d| habs_pos hper_abs) (not_le.mpr hd_lt)
    exact ⟨q, m, hq_ge, hq_le, sub_eq_zero.mp hd_zero⟩
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact hmain k₁ k₂ hlt hbeq
  · exact hmain k₂ k₁ hgt hbeq.symm

/-- **Unconditional rigid-spine parabolic obstruction**: on a finite-area infinite-type translation
surface `X`, if a cylinder decomposition `D` in direction `θ` admits a rigid spine `σ`, then no
parabolic affine diffeomorphism fixes direction `θ` and stabilizes every cylinder of `D`. -/
theorem no_parabolic_stabilizer_of_rigidSpine {X : InfiniteTranslationSurface.{u}}
    (hfin : X.HasFiniteArea) {θ : ℝ} (D : InfCylinderDecomposition.{u, v} X θ)
    {σ : SaddleConnection X} (hspine : IsRigidSpine D σ) :
    ¬ ∃ φ : AffineDiffeo X,
        (φ.deriv : Matrix (Fin 2) (Fin 2) ℝ).IsParabolic ∧
        IsParallelDir (AffineDiffeo.mapAngle φ.deriv θ) θ ∧
        (∀ i : D.Index, φ.toHomeomorph '' (D.cyl i).openImage = (D.cyl i).openImage) := by
  classical
  rintro ⟨φ, hpar, hfixDir, hfixAll⟩
  -- Step 1: Choose a chart ball `W` around the midpoint `p₀` of `σ` and build an injective
  -- sequence `u : ℕ → D.Index` of cylinders meeting `W`.
  let p := parabolicSquareShear φ.deriv θ
  have hp_ne : p ≠ 0 := (parabolic_square_action hpar hfixDir).2.1
  let p₀ : X.Carrier := σ.toFun (σ.length / 2)
  have hp₀_img : p₀ ∈ σ.image :=
    (SaddleConnection.mem_image_iff σ).mpr
      ⟨σ.length / 2, ⟨half_pos σ.length_pos, half_lt_self σ.length_pos⟩, rfl⟩
  have hp₀_not_cyl : ∀ i : D.Index, p₀ ∉ (D.cyl i).closedSet := fun i hi ↦ by
    have hdisj := ((isRigidSpine_iff D σ).mp hspine).2
    rw [InfCylinderDecomposition.unionClosed_def] at hdisj
    exact Set.disjoint_left.mp hdisj hp₀_img (Set.mem_iUnion.mpr ⟨i, hi⟩)
  set e := chartAt (Fin 2 → ℝ) p₀
  have he_atlas : e ∈ ChartedSpace.atlas (H := Fin 2 → ℝ) (M := X.Carrier) := chart_mem_atlas _ p₀
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp e.open_target (e p₀)
    (e.map_source (mem_chart_source _ p₀))
  let W : Set X.Carrier := e.source ∩ e ⁻¹' Metric.ball (e p₀) (r / 2)
  have hW_open : IsOpen W :=
    e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball
  have hp₀_W : p₀ ∈ W := ⟨mem_chart_source _ p₀, Metric.mem_ball_self (half_pos hr_pos)⟩
  have hex_next : ∀ (S : Finset D.Index), ∃ i : D.Index,
      i ∉ S ∧ (W ∩ (D.cyl i).openImage).Nonempty := by
    intro S
    let F : Set X.Carrier := ⋃ j ∈ S, (D.cyl j).closedSet
    have hF_closed : IsClosed F :=
      S.finite_toSet.isClosed_biUnion fun j _ ↦ (D.cyl j).isClosed_closedSet
    have hp₀_not_F : p₀ ∉ F := by
      simp only [F, Set.mem_iUnion, exists_prop, not_exists, not_and]
      exact fun j _ ↦ hp₀_not_cyl j
    have hU_open : IsOpen (W \ F) := hW_open.sdiff hF_closed
    have hp₀_U : p₀ ∈ W \ F := ⟨hp₀_W, hp₀_not_F⟩
    have hdense : p₀ ∈ closure D.unionOpen := D.dense_unionOpen ▸ Set.mem_univ p₀
    obtain ⟨z, ⟨hz_W, hz_not_F⟩, hz_open⟩ := mem_closure_iff.mp hdense _ hU_open hp₀_U
    rw [InfCylinderDecomposition.unionOpen_def] at hz_open
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz_open
    refine ⟨i, ?_, z, hz_W, hi⟩
    intro hiS
    apply hz_not_F
    exact Set.mem_biUnion hiS ((InfFlatCylinder.closedSet_def _).symm ▸ subset_closure hi)
  let nextIdx : Finset D.Index → D.Index := fun S ↦ Classical.choose (hex_next S)
  have hnext_not : ∀ S, nextIdx S ∉ S := fun S ↦ (Classical.choose_spec (hex_next S)).1
  have hnext_W : ∀ S, (W ∩ (D.cyl (nextIdx S)).openImage).Nonempty :=
    fun S ↦ (Classical.choose_spec (hex_next S)).2
  let build : ∀ n : ℕ, Fin n → D.Index := Nat.rec Fin.elim0 fun m f ↦
    Fin.snoc (α := fun _ ↦ D.Index) f (nextIdx (Finset.univ.image f))
  have hbuild_step : ∀ m k (h : k < m),
      build (m + 1) ⟨k, Nat.lt_succ_of_lt h⟩ = build m ⟨k, h⟩ := fun m k h ↦ by
    change Fin.snoc (α := fun _ ↦ D.Index) (build m)
      (nextIdx (Finset.univ.image (build m))) (Fin.castSucc ⟨k, h⟩) = _
    exact Fin.snoc_castSucc (α := fun _ ↦ D.Index) _ _ _
  have hbuild_last : ∀ m,
      build (m + 1) (Fin.last m) = nextIdx (Finset.univ.image (build m)) :=
    fun m ↦ Fin.snoc_last (α := fun _ ↦ D.Index) _ _
  let u : ℕ → D.Index := fun n ↦ build (n + 1) (Fin.last n)
  have hu_eq : ∀ m k (h : k < m), build m ⟨k, h⟩ = u k := by
    intro m
    induction m with
    | zero => intro k h; omega
    | succ m ih =>
      intro k h
      by_cases hk : k = m
      · subst hk; rfl
      · have hlt : k < m := by omega
        exact (hbuild_step m k hlt).trans (ih k hlt)
  have hu_inj : Function.Injective u := by
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmem : u a ∈ Finset.univ.image (build b) :=
        Finset.mem_image.mpr ⟨⟨a, hlt⟩, Finset.mem_univ _, hu_eq b a hlt⟩
      have hnot : u b ∉ Finset.univ.image (build b) := by
        simpa only [u, hbuild_last] using hnext_not (Finset.univ.image (build b))
      exact hnot (hab ▸ hmem)
    · have hmem : u b ∈ Finset.univ.image (build a) :=
        Finset.mem_image.mpr ⟨⟨b, hgt⟩, Finset.mem_univ _, hu_eq a b hgt⟩
      have hnot : u a ∉ Finset.univ.image (build a) := by
        simpa only [u, hbuild_last] using hnext_not (Finset.univ.image (build a))
      exact hnot (hab.symm ▸ hmem)
  have hu_W : ∀ n, (W ∩ (D.cyl (u n)).openImage).Nonempty := fun n ↦ by
    simpa only [u, hbuild_last] using hnext_W (Finset.univ.image (build n))
  -- Step 2: Lower-bound circumferences by `r / 2` and deduce widths and areas tend to `0`.
  have hcirc : ∀ n, r / 2 ≤ (D.cyl (u n)).circumference := fun n ↦ by
    obtain ⟨z, ⟨hz_src, hz_ball⟩, hz_cyl⟩ := hu_W n
    exact InfFlatCylinder.circumference_ge_of_chart_inter he_atlas hr_pos hr_sub hz_cyl hz_src
      hz_ball
  have hwidth_zero : Tendsto (fun n ↦ (D.cyl (u n)).width) atTop (𝓝 0) :=
    (D.tendsto_invModulus_atTop_of_finiteArea_and_circumference_ge hfin hu_inj (half_pos hr_pos)
      hcirc).1
  have harea_zero : Tendsto (fun n ↦ (D.cyl (u n)).area) atTop (𝓝 0) := by
    have hdisj : Pairwise fun a b ↦ Disjoint (D.cyl (u a)).openImage (D.cyl (u b)).openImage :=
      fun a b hab ↦ D.pairwise_disjoint (hu_inj.ne hab)
    have hmeas : ∀ n, MeasurableSet (D.cyl (u n)).openImage :=
      fun n ↦ (D.cyl (u n)).measurableSet_openImage
    have htsum_le : ∑' n : ℕ, ENNReal.ofReal (D.cyl (u n)).area ≤ X.totalArea := by
      have heq : ∑' n : ℕ, ENNReal.ofReal (D.cyl (u n)).area =
          X.areaMeasure (⋃ n : ℕ, (D.cyl (u n)).openImage) := by
        rw [MeasureTheory.measure_iUnion hdisj hmeas]
        congr 1; ext n
        exact (D.cyl (u n)).areaMeasure_openImage.symm
      rw [heq, InfiniteTranslationSurface.totalArea_def]
      exact measure_mono (Set.subset_univ _)
    have hsummable : Summable (fun n : ℕ ↦ (D.cyl (u n)).area) := by
      let fNN : ℕ → NNReal := fun n ↦ ⟨(D.cyl (u n)).area, (D.cyl (u n)).area_pos.le⟩
      have hcoe : ∑' n : ℕ, (fNN n : ENNReal) ≠ ⊤ := by
        have heq_f : (fun n : ℕ ↦ (fNN n : ENNReal)) =
            fun n : ℕ ↦ ENNReal.ofReal (D.cyl (u n)).area := by
          ext n; exact (ENNReal.ofReal_eq_coe_nnreal (D.cyl (u n)).area_pos.le).symm
        rw [heq_f]
        have hfin_ne : X.totalArea ≠ ⊤ :=
          ((InfiniteTranslationSurface.hasFiniteArea_iff X).mp hfin).ne
        exact ne_top_of_le_ne_top hfin_ne htsum_le
      exact NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hcoe)
    exact hsummable.tendsto_atTop_zero
  -- Step 3: Pick a thin, small-area cylinder `C` meeting `W` and extract a singularity-free gap.
  let δ : ℝ := r / 2
  have hδ_pos : 0 < δ := half_pos hr_pos
  have hev_w : ∀ᶠ n in atTop, (D.cyl (u n)).width < r / 4 := by
    have h1 := (Metric.tendsto_atTop.mp hwidth_zero) (r / 4) (by linarith)
    refine Filter.eventually_atTop.mpr ⟨h1.choose, fun n hn ↦ ?_⟩
    have hdist := h1.choose_spec n hn
    rwa [Real.dist_eq, sub_zero, abs_of_pos (D.cyl (u n)).width_pos] at hdist
  have hbd_pos : 0 < δ ^ 2 / (4 * |p|) := div_pos (sq_pos_of_pos hδ_pos) (by positivity)
  have hev_a : ∀ᶠ n in atTop, (D.cyl (u n)).area < δ ^ 2 / (4 * |p|) := by
    have h1 := (Metric.tendsto_atTop.mp harea_zero) (δ ^ 2 / (4 * |p|)) hbd_pos
    refine Filter.eventually_atTop.mpr ⟨h1.choose, fun n hn ↦ ?_⟩
    have hdist := h1.choose_spec n hn
    rwa [Real.dist_eq, sub_zero, abs_of_pos (D.cyl (u n)).area_pos] at hdist
  obtain ⟨n, hw_lt, ha_lt⟩ := (hev_w.and hev_a).exists
  let C := D.cyl (u n)
  obtain ⟨z, ⟨hz_src, hz_ball⟩, hz_cyl⟩ := hu_W n
  obtain ⟨s₀, t₀, ht₀, rfl⟩ := (InfFlatCylinder.mem_openImage_iff C).mp hz_cyl
  have hgap := chart_boundary_sing_gap he_atlas hr_pos hr_sub hw_lt ht₀ hz_src hz_ball
  -- Step 4: Apply the periodic-gap pigeonhole lemma to bottom and top singular sets of `C`.
  have hfixC : IsParallelDir (AffineDiffeo.mapAngle φ.deriv C.angle) C.angle :=
    isParallelDir_mapAngle_cyl D φ.deriv hfixDir (u n)
  obtain ⟨_, s₁, hψ_ext⟩ :=
    exists_square_shift_of_parabolic_fixes_cylinder φ hpar C hfixC (hfixAll (u n))
  have hp_eq : parabolicSquareShear φ.deriv C.angle = p :=
    parabolicSquareShear_eq_of_isParallelDir φ.deriv (D.parallel (u n))
  rw [hp_eq] at hψ_ext
  let ψ := φ.comp φ
  have hper_inv : ∀ t : ℝ, t ∈ Set.Icc 0 C.width → ∀ s : ℝ,
      C.extFun (s, t) ∈ X.singularSet →
        C.extFun (s + C.circumference, t) ∈ X.singularSet ∧
        C.extFun (s - C.circumference, t) ∈ X.singularSet := fun t ht s hs ↦ by
    refine ⟨by simpa only [C.ext_periodic s t ht] using hs, ?_⟩
    have h1 := C.ext_periodic (s - C.circumference) t ht
    rw [sub_add_cancel] at h1
    rwa [← h1]
  have hshift_inv : ∀ t Δ : ℝ, t ∈ Set.Icc 0 C.width →
      (∀ s : ℝ, ψ.extHomeomorph (C.extFun (s, t)) = C.extFun (s + Δ, t)) →
      ∀ s : ℝ, C.extFun (s, t) ∈ X.singularSet →
        C.extFun (s + Δ, t) ∈ X.singularSet ∧ C.extFun (s - Δ, t) ∈ X.singularSet := by
    intro t Δ _ hstep s hs
    refine ⟨hstep s ▸ ψ.extHomeomorph_maps_singularSet hs, ?_⟩
    have hback : ψ.symm.extHomeomorph (C.extFun (s, t)) = C.extFun (s - Δ, t) := by
      rw [AffineDiffeo.symm_extHomeomorph]
      apply ψ.extHomeomorph.injective
      rw [Homeomorph.apply_symm_apply, hstep (s - Δ), sub_add_cancel]
    exact hback ▸ ψ.symm.extHomeomorph_maps_singularSet hs
  have hgap_rew : s₀ - r / 4 + δ = s₀ + r / 4 := by dsimp only [δ]; ring
  let Sb : Set ℝ := { s : ℝ | C.extFun (s, 0) ∈ X.singularSet }
  let St : Set ℝ := { s : ℝ | C.extFun (s, C.width) ∈ X.singularSet }
  have hSb_ne : Sb.Nonempty := by
    obtain ⟨s, _, hs⟩ := C.bot_singular; exact ⟨s, hs⟩
  have hSt_ne : St.Nonempty := by
    obtain ⟨s, _, hs⟩ := C.top_singular; exact ⟨s, hs⟩
  obtain ⟨q₁, m₁, hq₁_ge, hq₁_le, hq₁_eq⟩ := exists_small_denom_of_periodic_gap
    C.circumference_pos hδ_pos hSb_ne
    (hper_inv 0 ⟨le_rfl, C.width_pos.le⟩)
    (hshift_inv 0 s₁ ⟨le_rfl, C.width_pos.le⟩ fun s ↦ by
      have h := hψ_ext s 0 ⟨le_rfl, C.width_pos.le⟩
      simpa only [mul_zero, add_zero] using h)
    (fun s hs ↦ (hgap s (by rwa [hgap_rew] at hs)).1)
  obtain ⟨q₂, m₂, hq₂_ge, hq₂_le, hq₂_eq⟩ := exists_small_denom_of_periodic_gap
    C.circumference_pos hδ_pos hSt_ne
    (hper_inv C.width ⟨C.width_pos.le, le_rfl⟩)
    (hshift_inv C.width (s₁ + p * C.width) ⟨C.width_pos.le, le_rfl⟩ fun s ↦ by
      have h := hψ_ext s C.width ⟨C.width_pos.le, le_rfl⟩
      rwa [add_assoc] at h)
    (fun s hs ↦ (hgap s (by rwa [hgap_rew] at hs)).2)
  -- Step 5: Combine the two rational relations to lower-bound `C.area ≥ δ² / (4|p|)`.
  let k : ℤ := (q₁ : ℤ) * m₂ - (q₂ : ℤ) * m₁
  have hcomb : ((q₁ : ℝ) * (q₂ : ℝ)) * (p * C.width) = (k : ℝ) * C.circumference := by
    dsimp only [k]
    push_cast
    linear_combination (q₁ : ℝ) * hq₂_eq - (q₂ : ℝ) * hq₁_eq
  have hk_ne : k ≠ 0 := by
    intro hk0
    rw [hk0, Int.cast_zero, zero_mul] at hcomb
    have hq₁_pos : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hq₁_ge)
    have hq₂_pos : (0 : ℝ) < (q₂ : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hq₂_ge)
    have hlhs_ne : ((q₁ : ℝ) * (q₂ : ℝ)) * (p * C.width) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hq₁_pos.ne' hq₂_pos.ne') (mul_ne_zero hp_ne C.width_pos.ne')
    exact hlhs_ne hcomb
  have hk_ge : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk_ne
  have habs_comb : ((q₁ : ℝ) * (q₂ : ℝ)) * (|p| * C.width) = |(k : ℝ)| * C.circumference := by
    have h1 := congrArg abs hcomb
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg q₁),
      abs_of_nonneg (Nat.cast_nonneg q₂), abs_of_pos C.width_pos,
      abs_of_pos C.circumference_pos] at h1
    exact h1
  have hq_prod_le : (q₁ : ℝ) * (q₂ : ℝ) ≤ (2 * C.circumference / δ) ^ 2 := by
    rw [sq]
    exact mul_le_mul hq₁_le hq₂_le (Nat.cast_nonneg _)
      (div_nonneg (mul_nonneg (by norm_num) C.circumference_pos.le) hδ_pos.le)
  have hcirc_le : C.circumference ≤ (2 * C.circumference / δ) ^ 2 * (|p| * C.width) := by
    calc C.circumference = 1 * C.circumference := (one_mul _).symm
      _ ≤ |(k : ℝ)| * C.circumference :=
          mul_le_mul_of_nonneg_right hk_ge C.circumference_pos.le
      _ = ((q₁ : ℝ) * (q₂ : ℝ)) * (|p| * C.width) := habs_comb.symm
      _ ≤ (2 * C.circumference / δ) ^ 2 * (|p| * C.width) :=
          mul_le_mul_of_nonneg_right hq_prod_le (mul_nonneg (abs_nonneg p) C.width_pos.le)
  have harea_ge : δ ^ 2 / (4 * |p|) ≤ C.area := by
    rw [InfFlatCylinder.area_def, div_le_iff₀ (by positivity)]
    have hmul : C.circumference * δ ^ 2 ≤ 4 * C.circumference ^ 2 * (|p| * C.width) := by
      have hsq : (2 * C.circumference / δ) ^ 2 * (|p| * C.width) =
          4 * C.circumference ^ 2 * (|p| * C.width) / δ ^ 2 := by ring
      rw [hsq, le_div_iff₀ (sq_pos_of_pos hδ_pos)] at hcirc_le
      exact hcirc_le
    nlinarith [C.circumference_pos]
  linarith [ha_lt]

/-- **Setwise parabolic stabilizer obstruction for distinct-circumference decompositions**: if a
cylinder decomposition `D` has pairwise distinct cylinder circumferences, an unbounded subsequence
of inverse moduli `invModulus = c / w`, and uniformly bounded boundary-singularity counts along
that subsequence, then no parabolic affine diffeomorphism preserves `D` even setwise (permuting
cylinders). -/
theorem no_parabolic_set_stabilizer_of_distinct_circ_unbounded_invModuli
    {X : InfiniteTranslationSurface.{u}} {θ : ℝ} (D : InfCylinderDecomposition.{u, v} X θ)
    (hcirc_inj : Function.Injective fun i : D.Index ↦ (D.cyl i).circumference)
    (u : ℕ → D.Index) (hmod : Tendsto (fun n ↦ (D.cyl (u n)).invModulus) atTop atTop)
    {K : ℕ} (hbdd : ∀ n, ∃ (hb : (D.cyl (u n)).botSingSet.Finite)
      (ht : (D.cyl (u n)).topSingSet.Finite), hb.toFinset.card ≤ K ∧ ht.toFinset.card ≤ K) :
    ¬ ∃ φ : AffineDiffeo X,
        (φ.deriv : Matrix (Fin 2) (Fin 2) ℝ).IsParabolic ∧
        IsParallelDir (AffineDiffeo.mapAngle φ.deriv θ) θ ∧
        (∀ i : D.Index, ∃ j : D.Index,
          φ.toHomeomorph '' (D.cyl i).openImage = (D.cyl j).openImage) := by
  rintro ⟨φ, hpar, hfixDir, hperm⟩
  apply no_parabolic_stabilizer_of_unbounded_invModuli_bdd_sing D u hmod hbdd
  refine ⟨φ, hpar, hfixDir, fun i ↦ ?_⟩
  obtain ⟨j, hj⟩ := hperm i
  have hfix_i : IsParallelDir (AffineDiffeo.mapAngle φ.deriv (D.cyl i).angle) (D.cyl i).angle :=
    isParallelDir_mapAngle_cyl D φ.deriv hfixDir i
  have hs1 : AffineDiffeo.stretchFactor φ.deriv (D.cyl i).angle = 1 :=
    stretchFactor_eq_one_of_isParabolic hpar hfix_i
  have hpar_ij : IsParallelDir (φ.mapCylinder (D.cyl i)).angle (D.cyl j).angle := by
    rw [AffineDiffeo.mapCylinder_angle]
    exact isParallelDir_trans (isParallelDir_trans (AffineDiffeo.isParallelDir_mapAngle φ.deriv
      (D.parallel i)) hfixDir) (isParallelDir_symm (D.parallel j))
  have hcirc_eq : (D.cyl i).circumference = (D.cyl j).circumference := by
    by_contra hne
    have hcirc_map : (φ.mapCylinder (D.cyl i)).circumference = (D.cyl i).circumference := by
      rw [AffineDiffeo.mapCylinder_circumference, hs1, one_mul]
    have hdisj := InfFlatCylinder.disjoint_openImage_of_ne_circumference hpar_ij
      (hcirc_map.symm ▸ hne)
    rw [AffineDiffeo.mapCylinder_openImage, hj] at hdisj
    have hne_cyl : ((D.cyl j).openImage).Nonempty :=
      ⟨(D.cyl j).toFun (0, (D.cyl j).width / 2), (InfFlatCylinder.mem_openImage_iff _).mpr
        ⟨0, (D.cyl j).width / 2, ⟨half_pos (D.cyl j).width_pos, half_lt_self (D.cyl j).width_pos⟩,
          rfl⟩⟩
    exact Set.not_disjoint_iff_nonempty_inter.mpr (by simpa using hne_cyl) hdisj
  have hij : i = j := hcirc_inj hcirc_eq
  rwa [← hij] at hj

end PaperLib.Dynamics.Teichmuller.InfiniteSurface
