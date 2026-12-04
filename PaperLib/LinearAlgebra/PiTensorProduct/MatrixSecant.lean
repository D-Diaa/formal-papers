module

public import PaperLib.LinearAlgebra.PiTensorProduct.SegreCone
public import PaperLib.LinearAlgebra.PiTensorProduct.SmoothLocus

import PaperLib.LinearAlgebra.PiTensorProduct.SegreSubmanifold
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Rank-One Singular Inclusion and Matrix Rank-Two Secant Geometry

This module establishes the rank-one singularity criterion for rank-at-most-two secant loci in
arbitrary tensor order together with the complete smooth-locus, singular-locus, $2 \times 2$
saturation, and Hausdorff-dimension theory of matrix rank-at-most-two secant loci ($|\iota| = 2$):
1. Whenever $\iota$ is nonempty and `rankTwoDim κ` is strictly smaller than the ambient coordinate
   dimension $\prod_{i \in \iota} |\kappa_i|$, every rank-at-most-one coordinate tensor in
   `PiTensorProduct.coordSegreCone` belongs to the `rankTwoDim κ`-dimensional singular locus of
   `PiTensorProduct.coordSigmaLocus ℝ κ 2` because its curve-velocity tangent space spans the entire
   ambient array space (`PiTensorProduct.segreCone_subset_singularLocusOfDim_of_rankTwoDim_lt`).
2. For $|\iota| = 2$, Schur-complement $2 \times 2$-minor cross charts show that every strictly
   rank-two matrix in `coordSigmaLocus ℝ κ 2 \ coordSegreCone ℝ κ` is a smooth point of dimension
   `rankTwoDim κ` (`PiTensorProduct.diff_segreCone_subset_smoothLocus_of_card_eq_two`), with
   explicit nonemptiness when $|\kappa_i| \ge 2$
   (`PiTensorProduct.nonempty_diff_segreCone_of_card_eq_two`,
   `PiTensorProduct.nonempty_smoothLocusOfDim_coordSigmaTwo_of_card_eq_two`).
3. For $|\iota| = 2$, the singular locus equals `coordSegreCone ℝ κ` whenever $|\kappa_i| \ge 3$
   (`PiTensorProduct.singularLocusOfDim_coordSigmaTwo_eq_segreCone`), whereas for $2 \times 2$
   matrices ($|\kappa_i| = 2$), `coordSigmaLocus K κ 2 = Set.univ` over any commutative semiring $K$
   and the singular locus over $\mathbb{R}$ is empty
   (`PiTensorProduct.coordSigmaLocus_two_eq_univ_of_card_eq_two`,
   `PiTensorProduct.singularLocusOfDim_coordSigmaTwo_eq_empty_of_card_eq_two`).
4. For $|\iota| = 2$ and $|\kappa_i| \ge 2$, `coordSigmaLocus ℝ κ 2` has exact Hausdorff dimension
   `rankTwoDim κ` and its singular locus has strictly smaller Hausdorff dimension
   (`PiTensorProduct.dimH_coordSigmaLocus_two_of_card_eq_two`,
   `PiTensorProduct.dimH_singularLocusOfDim_lt_of_card_eq_two`).

## Main declarations

* `PiTensorProduct.segreCone_subset_singularLocusOfDim_of_rankTwoDim_lt`: rank-one singular locus
  inclusion $\Sigma_1(\kappa) \subseteq (\Sigma_2(\kappa))_{\mathrm{sing}, d_2(\kappa)}$ whenever
  $\iota$ is nonempty and $d_2(\kappa) < \prod_{i \in \iota} |\kappa_i|$.
* `PiTensorProduct.diff_segreCone_subset_smoothLocus_of_card_eq_two`,
  `PiTensorProduct.nonempty_diff_segreCone_of_card_eq_two`,
  `PiTensorProduct.nonempty_smoothLocusOfDim_coordSigmaTwo_of_card_eq_two`: Schur-complement cross
  charts and nonemptiness of the smooth locus for $|\iota| = 2$.
* `PiTensorProduct.singularLocusOfDim_coordSigmaTwo_eq_segreCone`,
  `PiTensorProduct.coordSigmaLocus_two_eq_univ_of_card_eq_two`,
  `PiTensorProduct.singularLocusOfDim_coordSigmaTwo_eq_empty_of_card_eq_two`: exact matrix singular
  locus for $|\kappa_i| \ge 3$ and $2 \times 2$ saturation for $|\kappa_i| = 2$.
* `PiTensorProduct.dimH_coordSigmaLocus_two_of_card_eq_two`,
  `PiTensorProduct.dimH_singularLocusOfDim_lt_of_card_eq_two`: matrix Hausdorff dimension formulas
  and strict singular-locus codimension bound.
-/

open Set Filter
open scoped ContDiff ENNReal Topology

namespace PiTensorProduct

section RankOneSingularInclusion

/-- Whenever $\iota$ is nonempty and `rankTwoDim κ` is strictly less than the ambient tensor space
dimension $\prod_{i \in \iota} |\kappa_i|$, every rank-at-most-one coordinate tensor in
`PiTensorProduct.coordSegreCone ℝ κ` belongs to the `rankTwoDim κ`-dimensional singular locus of
`PiTensorProduct.coordSigmaLocus ℝ κ 2` because its curve-velocity tangent space spans the entire
ambient space. -/
public theorem segreCone_subset_singularLocusOfDim_of_rankTwoDim_lt {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι]
    {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (hlt : rankTwoDim κ < ∏ i, Fintype.card (κ i)) :
    coordSegreCone ℝ κ ⊆ singularLocusOfDim (rankTwoDim κ) (coordSigmaLocus ℝ κ 2) := by
  classical
  intro T₀ hT₀
  rcases mem_coordSegreCone_iff.mp hT₀ with ⟨h₀, rfl⟩
  rw [mem_singularLocusOfDim_iff]
  refine ⟨coordSegreCone_subset_coordSigmaLocus_two hT₀, fun hsm ↦ ?_⟩
  have hdim_tan :
      Module.finrank ℝ
        (submanifoldTangentSpace (coordSigmaLocus ℝ κ 2) (coordSegreMap ℝ κ h₀)) =
        rankTwoDim κ :=
    hsm.finrank_submanifoldTangentSpace
  have hsub_tan :
      submanifoldTangentSpace (coordSigmaLocus ℝ κ 2) (coordSegreMap ℝ κ h₀) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv_sum : v = ∑ p : ∀ i, κ i, v p • Pi.single p (1 : ℝ) := by
      ext q
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hv_sum]
    refine Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ ?_
    apply IsTangentVectorAt.mem_submanifoldTangentSpace
    let γ : ℝ → ((∀ i, κ i) → ℝ) := fun t ↦ coordSegreMap ℝ κ h₀ + t • Pi.single p (1 : ℝ)
    have hγ_mem : ∀ t : ℝ, γ t ∈ coordSigmaLocus ℝ κ 2 := fun t ↦ by
      obtain ⟨j₀⟩ := ‹Nonempty ι›
      let ep : ∀ i, κ i → ℝ := fun i ↦ Pi.single (p i) (1 : ℝ)
      refine mem_coordSigmaLocus_two_iff.mpr ⟨h₀, Function.update ep j₀ (t • ep j₀), ?_⟩
      ext q
      simp only [γ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, coordSegreMap_apply]
      congr 1
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀), Function.update_self,
        Pi.smul_apply, smul_eq_mul, mul_assoc]
      congr 1
      have her : (∏ i ∈ Finset.univ.erase j₀, Function.update ep j₀ (t • ep j₀) i (q i)) =
          ∏ i ∈ Finset.univ.erase j₀, ep i (q i) :=
        Finset.prod_congr rfl fun i hi ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      rw [her, Finset.mul_prod_erase Finset.univ (fun i ↦ ep i (q i)) (Finset.mem_univ j₀)]
      by_cases hpq : q = p
      · subst hpq
        simp [ep]
      · obtain ⟨i, hi⟩ := Function.ne_iff.mp hpq
        rw [Pi.single_eq_of_ne (M := fun _ ↦ ℝ) hpq]
        exact Finset.prod_eq_zero (Finset.mem_univ i)
          (Pi.single_eq_of_ne (M := fun _ ↦ ℝ) hi 1)
    have hd : HasDerivAt γ (Pi.single p (1 : ℝ)) 0 := by
      simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const
        (Pi.single (M := fun _ : ∀ i, κ i ↦ ℝ) p (1 : ℝ))).const_add (coordSegreMap ℝ κ h₀)
    rw [isTangentVectorAt_iff]
    exact ⟨γ, (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffAt, by simp [γ],
      Eventually.of_forall hγ_mem, hd⟩
  rw [hsub_tan, finrank_top, Module.finrank_pi, Fintype.card_pi] at hdim_tan
  omega

end RankOneSingularInclusion

section MatrixCrossChartHelpers

private lemma finTwo_apply_zero_ne_one {ι : Type*} (e : Fin 2 ≃ ι) : e 0 ≠ e 1 := fun h ↦ by
  have := congrArg (Fin.val ∘ e.symm) h
  simp at this

private lemma finTwo_eq_zero_or_eq_one {ι : Type*} (e : Fin 2 ≃ ι) (i : ι) :
    i = e 0 ∨ i = e 1 := by
  rcases Fin.eq_zero_or_eq_succ (e.symm i) with h0 | ⟨j, hj⟩
  · exact Or.inl (by simpa using congrArg e h0)
  · rw [Fin.eq_zero j] at hj
    exact Or.inr (by simpa using congrArg e hj)

private def mkTwoIdx {ι : Type*} [DecidableEq ι] {κ : ι → Type*} (e : Fin 2 ≃ ι)
    (r : κ (e 0)) (c : κ (e 1)) (i : ι) : κ i :=
  if h : i = e 0 then h ▸ r else ((finTwo_eq_zero_or_eq_one e i).resolve_left h) ▸ c

private lemma mkTwoIdx_zero {ι : Type*} [DecidableEq ι] {κ : ι → Type*} (e : Fin 2 ≃ ι)
    (r : κ (e 0)) (c : κ (e 1)) : mkTwoIdx e r c (e 0) = r := by
  simp [mkTwoIdx]

private lemma mkTwoIdx_one {ι : Type*} [DecidableEq ι] {κ : ι → Type*} (e : Fin 2 ≃ ι)
    (r : κ (e 0)) (c : κ (e 1)) : mkTwoIdx e r c (e 1) = c := by
  simp [mkTwoIdx, (finTwo_apply_zero_ne_one e).symm]

private lemma mkTwoIdx_eta {ι : Type*} [DecidableEq ι] {κ : ι → Type*} (e : Fin 2 ≃ ι)
    (p : ∀ i, κ i) : mkTwoIdx e (p (e 0)) (p (e 1)) = p :=
  funext fun i ↦ by
    rcases finTwo_eq_zero_or_eq_one e i with rfl | rfl
    · exact mkTwoIdx_zero e _ _
    · exact mkTwoIdx_one e _ _

private lemma card_cross_eq_rankTwoDim {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : ι → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (hι : Fintype.card ι = 2) (e : Fin 2 ≃ ι)
    {r₀ r₁ : κ (e 0)} {c₀ c₁ : κ (e 1)} (hr₁_ne : r₁ ≠ r₀) (hc₁_ne : c₁ ≠ c₀) :
    Fintype.card {p : ∀ i, κ i // p (e 0) = r₀ ∨ p (e 0) = r₁ ∨ p (e 1) = c₀ ∨ p (e 1) = c₁} =
      rankTwoDim κ := by
  let i₀ := e 0
  let i₁ := e 1
  let mkIdx : κ i₀ → κ i₁ → ∀ i, κ i := mkTwoIdx e
  have hmk_0 : ∀ r c, mkIdx r c i₀ = r := mkTwoIdx_zero e
  have hmk_1 : ∀ r c, mkIdx r c i₁ = c := mkTwoIdx_one e
  have hmk_eta : ∀ p : ∀ i, κ i, mkIdx (p i₀) (p i₁) = p := mkTwoIdx_eta e
  let IsCross : (∀ i, κ i) → Prop := fun p ↦ p i₀ = r₀ ∨ p i₀ = r₁ ∨ p i₁ = c₀ ∨ p i₁ = c₁
  let eqv : {p : ∀ i, κ i // ¬ IsCross p} ≃
      {r : κ i₀ // r ≠ r₀ ∧ r ≠ r₁} × {c : κ i₁ // c ≠ c₀ ∧ c ≠ c₁} :=
    { toFun := fun ⟨p, hp⟩ ↦ by
        simp only [IsCross, not_or] at hp
        exact ⟨⟨p i₀, hp.1, hp.2.1⟩, ⟨p i₁, hp.2.2.1, hp.2.2.2⟩⟩
      invFun := fun ⟨⟨r, hr⟩, ⟨c, hc⟩⟩ ↦ ⟨mkIdx r c,
        by simp [IsCross, hmk_0, hmk_1, hr.1, hr.2, hc.1, hc.2]⟩
      left_inv := fun ⟨p, _⟩ ↦ Subtype.ext (hmk_eta p)
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ by ext <;> simp [hmk_0, hmk_1] }
  let s_r : Finset (κ i₀) := (Finset.univ.erase r₀).erase r₁
  have hc_r : Fintype.card {r : κ i₀ // r ≠ r₀ ∧ r ≠ r₁} = Fintype.card (κ i₀) - 2 := by
    rw [Fintype.card_subtype]
    have hset : (Finset.univ.filter fun r : κ i₀ ↦ r ≠ r₀ ∧ r ≠ r₁) = s_r := by
      ext z
      simp [s_r, and_comm]
    rw [hset]
    have h2 : s_r.card = Fintype.card (κ i₀) - 1 - 1 := by
      simp [s_r, Finset.card_erase_of_mem, hr₁_ne]
    omega
  let s_c : Finset (κ i₁) := (Finset.univ.erase c₀).erase c₁
  have hc_c : Fintype.card {c : κ i₁ // c ≠ c₀ ∧ c ≠ c₁} = Fintype.card (κ i₁) - 2 := by
    rw [Fintype.card_subtype]
    have hset : (Finset.univ.filter fun c : κ i₁ ↦ c ≠ c₀ ∧ c ≠ c₁) = s_c := by
      ext z
      simp [s_c, and_comm]
    rw [hset]
    have h2 : s_c.card = Fintype.card (κ i₁) - 1 - 1 := by
      simp [s_c, Finset.card_erase_of_mem, hc₁_ne]
    omega
  have htot : Fintype.card {p // IsCross p} +
      (Fintype.card (κ i₀) - 2) * (Fintype.card (κ i₁) - 2) =
      Fintype.card (κ i₀) * Fintype.card (κ i₁) := by
    rw [← hc_r, ← hc_c, ← Fintype.card_prod, ← Fintype.card_congr eqv]
    have hadd := Fintype.card_subtype_compl IsCross
    have hle := Fintype.card_subtype_le IsCross
    have hpi : Fintype.card (∀ i, κ i) = Fintype.card (κ i₀) * Fintype.card (κ i₁) := by
      rw [Fintype.card_pi, ← e.prod_comp (fun i ↦ Fintype.card (κ i)), Fin.prod_univ_two]
    change Fintype.card {x // IsCross x} + Fintype.card {x // ¬ IsCross x} = _
    omega
  have ha2 : 2 ≤ Fintype.card (κ i₀) :=
    Finset.one_lt_card.mpr ⟨r₀, Finset.mem_univ _, r₁, Finset.mem_univ _, hr₁_ne.symm⟩
  have hb2 : 2 ≤ Fintype.card (κ i₁) :=
    Finset.one_lt_card.mpr ⟨c₀, Finset.mem_univ _, c₁, Finset.mem_univ _, hc₁_ne.symm⟩
  obtain ⟨ka, hka⟩ := Nat.exists_eq_add_of_le ha2
  obtain ⟨kb, hkb⟩ := Nat.exists_eq_add_of_le hb2
  rw [rankTwoDim_of_card_eq_two hι, ← e.sum_comp (fun i ↦ 2 * (Fintype.card (κ i) - 1)),
    Fin.sum_univ_two]
  change Fintype.card {p // IsCross p} =
    2 * (Fintype.card (κ i₀) - 1) + 2 * (Fintype.card (κ i₁) - 1)
  have hka' : Fintype.card (κ i₀) - 1 = 1 + ka := by omega
  have hkb' : Fintype.card (κ i₁) - 1 = 1 + kb := by omega
  have hka2 : Fintype.card (κ i₀) - 2 = ka := by omega
  have hkb2 : Fintype.card (κ i₁) - 2 = kb := by omega
  rw [hka2, hkb2, hka, hkb] at htot
  rw [hka', hkb']
  nlinarith

end MatrixCrossChartHelpers

section MatrixSecantLociAndDimensions

/-- For $|\iota| = 2$, every matrix in `coordSigmaLocus ℝ κ 2 \ coordSegreCone ℝ κ` is a smooth
point of dimension `rankTwoDim κ` of `coordSigmaLocus ℝ κ 2`. -/
public theorem diff_segreCone_subset_smoothLocus_of_card_eq_two {ι : Type*} [Fintype ι]
    [DecidableEq ι] {κ : ι → Type*} [∀ i, Fintype (κ i)] (hι : Fintype.card ι = 2) :
    coordSigmaLocus ℝ κ 2 \ coordSegreCone ℝ κ ⊆
      smoothLocusOfDim (rankTwoDim κ) (coordSigmaLocus ℝ κ 2) := by
  classical
  let e : Fin 2 ≃ ι := (Fintype.equivFinOfCardEq hι).symm
  let i₀ := e 0
  let i₁ := e 1
  have hi₀₁ : i₀ ≠ i₁ := finTwo_apply_zero_ne_one e
  have huniv : ∀ i : ι, i = i₀ ∨ i = i₁ := finTwo_eq_zero_or_eq_one e
  have hseg : ∀ g : ∀ i, κ i → ℝ, ∀ p : ∀ i, κ i,
      coordSegreMap ℝ κ g p = g i₀ (p i₀) * g i₁ (p i₁) := fun g p ↦ by
    rw [coordSegreMap_apply, ← e.prod_comp (fun i ↦ g i (p i)), Fin.prod_univ_two]
  let mkIdx : κ i₀ → κ i₁ → ∀ i, κ i := mkTwoIdx e
  have hmk_0 : ∀ r c, mkIdx r c i₀ = r := mkTwoIdx_zero e
  have hmk_1 : ∀ r c, mkIdx r c i₁ = c := mkTwoIdx_one e
  have hmk_eta : ∀ p : ∀ i, κ i, mkIdx (p i₀) (p i₁) = p := mkTwoIdx_eta e
  rintro T₀ ⟨hT₀_sig, hT₀_not⟩
  have : Nonempty ι := ⟨i₀⟩
  have hT₀_ne : T₀ ≠ 0 := fun h0 ↦ hT₀_not (h0 ▸ zero_mem_coordSegreCone)
  obtain ⟨p₀, hp₀⟩ := Function.ne_iff.mp hT₀_ne
  let r₀ := p₀ i₀
  let c₀ := p₀ i₁
  have hr₀c₀ : T₀ (mkIdx r₀ c₀) ≠ 0 := by rwa [hmk_eta]
  have hex_minor : ∃ (r₁ : κ i₀) (c₁ : κ i₁),
      T₀ (mkIdx r₀ c₀) * T₀ (mkIdx r₁ c₁) - T₀ (mkIdx r₀ c₁) * T₀ (mkIdx r₁ c₀) ≠ 0 := by
    by_contra! hall
    refine hT₀_not (mem_coordSegreCone_iff.mpr
      ⟨fun i x ↦ if h : i = i₀ then T₀ (mkIdx (h ▸ x) c₀)
        else T₀ (mkIdx r₀ ((huniv i |>.resolve_left h) ▸ x)) / T₀ (mkIdx r₀ c₀), funext fun p ↦ ?_⟩)
    rw [hseg]
    simp only [↓reduceDIte, hi₀₁.symm]
    have hm := hall (p i₀) (p i₁)
    rw [show mkIdx (p i₀) (p i₁) = p from hmk_eta p] at hm
    rw [mul_div_assoc', div_eq_iff hr₀c₀]
    linarith
  rcases hex_minor with ⟨r₁, c₁, hmin₀⟩
  have hr₁_ne : r₁ ≠ r₀ := fun h ↦ hmin₀ (by subst h; ring)
  have hc₁_ne : c₁ ≠ c₀ := fun h ↦ hmin₀ (by subst h; ring)
  let IsCross : (∀ i, κ i) → Prop := fun p ↦ p i₀ = r₀ ∨ p i₀ = r₁ ∨ p i₁ = c₀ ∨ p i₁ = c₁
  let Cross := {p : ∀ i, κ i // IsCross p}
  have hcard_cross : Fintype.card Cross = rankTwoDim κ :=
    card_cross_eq_rankTwoDim hι e hr₁_ne hc₁_ne
  let d := rankTwoDim κ
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = Module.finrank ℝ (Cross → ℝ) := by
    rw [finrank_euclideanSpace_fin, Module.finrank_pi, hcard_cross]
  let eCr : EuclideanSpace ℝ (Fin d) ≃L[ℝ] (Cross → ℝ) := ContinuousLinearEquiv.ofFinrankEq hfin
  let valU : EuclideanSpace ℝ (Fin d) → Cross → ℝ := fun u q ↦ eCr u q + T₀ q.1
  let qR0 : κ i₀ → Cross := fun r ↦ ⟨mkIdx r c₀, Or.inr (Or.inr (Or.inl (hmk_1 r c₀)))⟩
  let qR1 : κ i₀ → Cross := fun r ↦ ⟨mkIdx r c₁, Or.inr (Or.inr (Or.inr (hmk_1 r c₁)))⟩
  let qC0 : κ i₁ → Cross := fun c ↦ ⟨mkIdx r₀ c, Or.inl (hmk_0 r₀ c)⟩
  let qC1 : κ i₁ → Cross := fun c ↦ ⟨mkIdx r₁ c, Or.inr (Or.inl (hmk_0 r₁ c))⟩
  let detU : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦
    valU u (qC0 c₀) * valU u (qC1 c₁) - valU u (qC0 c₁) * valU u (qC1 c₀)
  let detT : ((∀ i, κ i) → ℝ) → ℝ := fun T ↦
    T (mkIdx r₀ c₀) * T (mkIdx r₁ c₁) - T (mkIdx r₀ c₁) * T (mkIdx r₁ c₀)
  let dom : Set (EuclideanSpace ℝ (Fin d)) := {u | detU u ≠ 0}
  let cod : Set ((∀ i, κ i) → ℝ) := {T | detT T ≠ 0}
  let param : EuclideanSpace ℝ (Fin d) → ((∀ i, κ i) → ℝ) := fun u p ↦
    ((valU u (qC1 c₁) * valU u (qR0 (p i₀)) - valU u (qC1 c₀) * valU u (qR1 (p i₀))) *
        valU u (qC0 (p i₁)) +
      (-valU u (qC0 c₁) * valU u (qR0 (p i₀)) + valU u (qC0 c₀) * valU u (qR1 (p i₀))) *
        valU u (qC1 (p i₁))) / detU u
  let retract : ((∀ i, κ i) → ℝ) → EuclideanSpace ℝ (Fin d) := fun T ↦
    eCr.symm (fun q : Cross ↦ T q.1 - T₀ q.1)
  have hval_s : ∀ q : Cross, ContDiff ℝ ∞ (fun u ↦ valU u q) := fun q ↦
    ((ContinuousLinearMap.proj q).comp eCr.toContinuousLinearMap).contDiff.add contDiff_const
  have hdetU_s : ContDiff ℝ ∞ detU :=
    ((hval_s (qC0 c₀)).mul (hval_s (qC1 c₁))).sub ((hval_s (qC0 c₁)).mul (hval_s (qC1 c₀)))
  have hparam_s : ContDiffOn ℝ ∞ param dom := by
    rw [contDiffOn_pi]
    intro p
    exact (((((hval_s (qC1 c₁)).mul (hval_s (qR0 (p i₀)))).sub
      ((hval_s (qC1 c₀)).mul (hval_s (qR1 (p i₀))))).mul (hval_s (qC0 (p i₁)))).add
      ((((hval_s (qC0 c₁)).neg.mul (hval_s (qR0 (p i₀)))).add
        ((hval_s (qC0 c₀)).mul (hval_s (qR1 (p i₀))))).mul
        (hval_s (qC1 (p i₁))))).contDiffOn.div hdetU_s.contDiffOn fun _ hu ↦ hu
  have hretract_s : ContDiff ℝ ∞ retract :=
    eCr.symm.contDiff.comp (contDiff_pi.mpr fun q ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ∀ i, κ i ↦ ℝ) q.1).contDiff.sub
        contDiff_const)
  have hparam_cross : ∀ u ∈ dom, ∀ q : Cross, param u q.1 = valU u q := by
    intro u hu ⟨p, hp⟩
    dsimp only [param]
    rcases hp with h | h | h | h
    · have e1 : qR0 (p i₀) = qC0 c₀ := Subtype.ext (by rw [h])
      have e2 : qR1 (p i₀) = qC0 c₁ := Subtype.ext (by rw [h])
      have e3 : qC0 (p i₁) = ⟨p, Or.inl h⟩ :=
        Subtype.ext (by dsimp [qC0]; rw [← h, hmk_eta])
      rw [e1, e2, div_eq_iff hu]; dsimp only [detU]; rw [e3]; ring
    · have e1 : qR0 (p i₀) = qC1 c₀ := Subtype.ext (by rw [h])
      have e2 : qR1 (p i₀) = qC1 c₁ := Subtype.ext (by rw [h])
      have e3 : qC1 (p i₁) = ⟨p, Or.inr (Or.inl h)⟩ :=
        Subtype.ext (by dsimp [qC1]; rw [← h, hmk_eta])
      rw [e1, e2, div_eq_iff hu]; dsimp only [detU]; rw [e3]; ring
    · have e1 : qC0 (p i₁) = qC0 c₀ := by rw [h]
      have e2 : qC1 (p i₁) = qC1 c₀ := by rw [h]
      have e3 : qR0 (p i₀) = ⟨p, Or.inr (Or.inr (Or.inl h))⟩ :=
        Subtype.ext (by dsimp [qR0]; rw [← h, hmk_eta])
      rw [e1, e2, div_eq_iff hu]; dsimp only [detU]; rw [e3]; ring
    · have e1 : qC0 (p i₁) = qC0 c₁ := by rw [h]
      have e2 : qC1 (p i₁) = qC1 c₁ := by rw [h]
      have e3 : qR1 (p i₀) = ⟨p, Or.inr (Or.inr (Or.inr h))⟩ :=
        Subtype.ext (by dsimp [qR1]; rw [← h, hmk_eta])
      rw [e1, e2, div_eq_iff hu]; dsimp only [detU]; rw [e3]; ring
  have hparam_mem : ∀ u ∈ dom, param u ∈ coordSigmaLocus ℝ κ 2 ∩ cod := by
    intro u hu
    refine ⟨mem_coordSigmaLocus_two_iff.mpr ?_, ?_⟩
    · refine ⟨fun i z ↦ if h : i = i₀ then
          (valU u (qC1 c₁) * valU u (qR0 (h ▸ z)) - valU u (qC1 c₀) * valU u (qR1 (h ▸ z))) /
            detU u else valU u (qC0 ((huniv i |>.resolve_left h) ▸ z)),
        fun i z ↦ if h : i = i₀ then
          (-valU u (qC0 c₁) * valU u (qR0 (h ▸ z)) + valU u (qC0 c₀) * valU u (qR1 (h ▸ z))) /
            detU u else valU u (qC1 ((huniv i |>.resolve_left h) ▸ z)),
        funext fun p ↦ ?_⟩
      simp only [Pi.add_apply, hseg, ↓reduceDIte, hi₀₁.symm, param]
      ring
    · change detT (param u) ≠ 0
      dsimp only [detT]
      rw [show mkIdx r₀ c₀ = (qC0 c₀).1 from rfl, show mkIdx r₀ c₁ = (qC0 c₁).1 from rfl,
        show mkIdx r₁ c₀ = (qC1 c₀).1 from rfl, show mkIdx r₁ c₁ = (qC1 c₁).1 from rfl,
        hparam_cross u hu (qC0 c₀), hparam_cross u hu (qC0 c₁),
        hparam_cross u hu (qC1 c₀), hparam_cross u hu (qC1 c₁)]
      exact hu
  have hright : ∀ T ∈ coordSigmaLocus ℝ κ 2 ∩ cod, param (retract T) = T := by
    rintro T ⟨hT2, hTdet : detT T ≠ 0⟩
    obtain ⟨x, y, rfl⟩ := mem_coordSigmaLocus_two_iff.mp hT2
    have hval_ret : ∀ q : Cross, valU (retract (coordSegreMap ℝ κ x + coordSegreMap ℝ κ y)) q =
        (coordSegreMap ℝ κ x + coordSegreMap ℝ κ y) q.1 := fun q ↦ by
      dsimp only [valU, retract]
      rw [congrFun (eCr.apply_symm_apply _) q, sub_add_cancel]
    ext p
    dsimp only [param]
    have hdet_ret : detU (retract (coordSegreMap ℝ κ x + coordSegreMap ℝ κ y)) =
        detT (coordSegreMap ℝ κ x + coordSegreMap ℝ κ y) := by
      dsimp only [detU, detT]
      simp_rw [hval_ret]
      rfl
    rw [hdet_ret, div_eq_iff hTdet]
    simp_rw [hval_ret]
    dsimp only [qR0, qR1, qC0, qC1, detT, Pi.add_apply]
    simp only [hseg, hmk_0, hmk_1]
    ring
  have hret0 : retract T₀ = 0 := by
    dsimp only [retract]
    convert eCr.symm.map_zero using 2
    ext q
    exact sub_self _
  have h0dom : (0 : EuclideanSpace ℝ (Fin d)) ∈ dom := by
    change detU 0 ≠ 0
    have hv0 : ∀ q : Cross, valU 0 q = T₀ q.1 := fun q ↦ by simp [valU]
    dsimp only [detU]
    simp_rw [hv0]
    exact hmin₀
  rw [mem_smoothLocusOfDim_iff, isSmoothPointOfDim_iff]
  refine ⟨hT₀_sig, dom, cod, param, retract,
    isOpen_compl_singleton.preimage hdetU_s.continuous, h0dom,
    isOpen_compl_singleton.preimage (((continuous_apply (mkIdx r₀ c₀)).mul
      (continuous_apply (mkIdx r₁ c₁))).sub
      ((continuous_apply (mkIdx r₀ c₁)).mul (continuous_apply (mkIdx r₁ c₀)))),
    hmin₀, hparam_s, hretract_s.contDiffOn,
    by rw [← hret0]; exact hright T₀ ⟨hT₀_sig, hmin₀⟩, hret0, ?_, ?_, hright⟩
  · ext T
    refine ⟨fun ⟨u, hu, h⟩ ↦ h ▸ hparam_mem u hu, fun hT ↦ ⟨retract T, ?_, hright T hT⟩⟩
    change detU (retract T) ≠ 0
    have hv : ∀ q : Cross, valU (retract T) q = T q.1 := fun q ↦ by
      dsimp only [valU, retract]
      rw [congrFun (eCr.apply_symm_apply _) q, sub_add_cancel]
    dsimp only [detU]
    simp_rw [hv]
    exact hT.2
  · intro u hu
    refine eCr.injective (funext fun q ↦ ?_)
    dsimp only [retract]
    rw [congrFun (eCr.apply_symm_apply _) q, hparam_cross u hu q]
    simp [valU]

/-- Nonemptiness of `coordSigmaLocus ℝ κ 2 \ coordSegreCone ℝ κ` when $|\iota| = 2$ and
$|\kappa_i| \ge 2$ for every $i \in \iota$. -/
public theorem nonempty_diff_segreCone_of_card_eq_two {ι : Type*} [Fintype ι]
    {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (hι : Fintype.card ι = 2) (hκ : ∀ i, 2 ≤ Fintype.card (κ i)) :
    (coordSigmaLocus ℝ κ 2 \ coordSegreCone ℝ κ).Nonempty := by
  classical
  choose a b hab using fun i ↦ Fintype.exists_pair_of_one_lt_card (hκ i)
  refine ⟨stdRankTwo ℝ κ a b, mem_coordSigmaLocus_two_iff.mpr ⟨_, _, (stdRankTwo_def ℝ κ a b).symm⟩,
    ?_⟩
  intro hcone
  rcases mem_coordSegreCone_iff.mp hcone with ⟨g, hg⟩
  let e : Fin 2 ≃ ι := (Fintype.equivFinOfCardEq hι).symm
  let i₀ := e 0
  let i₁ := e 1
  have hi₀₁ : i₀ ≠ i₁ := finTwo_apply_zero_ne_one e
  have hseg : ∀ h : ∀ i, κ i → ℝ, ∀ p : ∀ i, κ i,
      coordSegreMap ℝ κ h p = h i₀ (p i₀) * h i₁ (p i₁) := fun h p ↦ by
    rw [coordSegreMap_apply, ← e.prod_comp (fun i ↦ h i (p i)), Fin.prod_univ_two]
  have ha_eq := congrFun hg a
  have hb_eq := congrFun hg b
  have hm_eq := congrFun hg (Function.update a i₀ (b i₀))
  rw [stdRankTwo_def] at ha_eq hb_eq hm_eq
  simp only [Pi.add_apply, hseg, Pi.single_eq_same,
    Pi.single_eq_of_ne (M := fun _ ↦ ℝ) (hab _),
    Pi.single_eq_of_ne (M := fun _ ↦ ℝ) (hab _).symm, Function.update_self,
    Function.update_of_ne hi₀₁.symm] at ha_eq hb_eq hm_eq
  rcases mul_eq_zero.mp (by linarith : g i₀ (b i₀) * g i₁ (a i₁) = 0) with hb0 | ha1
  · linarith [show g i₀ (b i₀) * g i₁ (b i₁) = 0 by rw [hb0, zero_mul]]
  · linarith [show g i₀ (a i₀) * g i₁ (a i₁) = 0 by rw [ha1, mul_zero]]

/-- Exact singular locus $(\Sigma_2(\kappa))_{\mathrm{sing}, d_2(\kappa)} = \Sigma_1(\kappa)$ for
matrix spaces with $|\iota| = 2$ and $|\kappa_i| \ge 3$ for every $i \in \iota$. -/
public theorem singularLocusOfDim_coordSigmaTwo_eq_segreCone {ι : Type*} [Fintype ι]
    [DecidableEq ι] {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (hι : Fintype.card ι = 2) (hκ : ∀ i, 3 ≤ Fintype.card (κ i)) :
    singularLocusOfDim (rankTwoDim κ) (coordSigmaLocus ℝ κ 2) = coordSegreCone ℝ κ := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  refine Subset.antisymm (fun T hT ↦ ?_) ?_
  · rw [mem_singularLocusOfDim_iff] at hT
    by_contra hnot
    exact hT.2 (diff_segreCone_subset_smoothLocus_of_card_eq_two hι ⟨hT.1, hnot⟩)
  · apply segreCone_subset_singularLocusOfDim_of_rankTwoDim_lt
    let e : Fin 2 ≃ ι := (Fintype.equivFinOfCardEq hι).symm
    rw [rankTwoDim_of_card_eq_two hι, ← e.prod_comp (fun i ↦ Fintype.card (κ i)),
      ← e.sum_comp (fun i ↦ 2 * (Fintype.card (κ i) - 1)), Fin.prod_univ_two, Fin.sum_univ_two]
    have ha1 : 1 ≤ Fintype.card (κ (e 0)) := by have := hκ (e 0); omega
    have hb1 : 1 ≤ Fintype.card (κ (e 1)) := by have := hκ (e 1); omega
    have ha3 := hκ (e 0)
    have hb3 := hκ (e 1)
    zify [ha1, hb1] at ha3 hb3 ⊢
    nlinarith

/-- For $|\iota| = 2$ and $|\kappa_i| \ge 2$, the matrix rank-at-most-two secant locus
`coordSigmaLocus ℝ κ 2` has exact Hausdorff dimension `rankTwoDim κ`. -/
public theorem dimH_coordSigmaLocus_two_of_card_eq_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (hι : Fintype.card ι = 2) (hκ : ∀ i, 2 ≤ Fintype.card (κ i)) :
    dimH (coordSigmaLocus ℝ κ 2) = rankTwoDim κ := by
  classical
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have : ∀ i, Nonempty (κ i) := fun i ↦ Fintype.card_pos_iff.mp (by have := hκ i; omega)
  have hdiff_ne : (coordSigmaLocus ℝ κ 2 \ coordSegreCone ℝ κ).Nonempty :=
    nonempty_diff_segreCone_of_card_eq_two hι hκ
  have hsm_sub := diff_segreCone_subset_smoothLocus_of_card_eq_two (κ := κ) hι
  have hsm_ne : (smoothLocusOfDim (rankTwoDim κ) (coordSigmaLocus ℝ κ 2)).Nonempty :=
    hdiff_ne.mono hsm_sub
  have hunion : coordSigmaLocus ℝ κ 2 =
      smoothLocusOfDim (rankTwoDim κ) (coordSigmaLocus ℝ κ 2) ∪ coordSegreCone ℝ κ := by
    ext T
    constructor
    · intro hT
      by_cases h1 : T ∈ coordSegreCone ℝ κ
      · exact Or.inr h1
      · exact Or.inl (hsm_sub ⟨hT, h1⟩)
    · rintro (hsm | h1)
      · exact smoothLocusOfDim_subset _ _ hsm
      · exact coordSegreCone_subset_coordSigmaLocus_two h1
  rw [hunion, dimH_union, dimH_smoothLocusOfDim_eq hsm_ne, dimH_coordSegreCone_eq κ, max_eq_left]
  have hle : segreDim κ ≤ rankTwoDim κ := by
    let e : Fin 2 ≃ ι := (Fintype.equivFinOfCardEq hι).symm
    rw [segreDim_def, rankTwoDim_of_card_eq_two hι,
      ← e.sum_comp (fun i ↦ Fintype.card (κ i) - 1),
      ← e.sum_comp (fun i ↦ 2 * (Fintype.card (κ i) - 1)), Fin.sum_univ_two, Fin.sum_univ_two]
    have h0 : 1 ≤ Fintype.card (κ (e 0)) - 1 := by have := hκ (e 0); omega
    have h1 : 1 ≤ Fintype.card (κ (e 1)) - 1 := by have := hκ (e 1); omega
    omega
  exact_mod_cast hle

/-- For $|\iota| = 2$ and $|\kappa_i| \ge 2$, the `rankTwoDim κ`-dimensional singular locus of
`coordSigmaLocus ℝ κ 2` has Hausdorff dimension strictly less than
`dimH (coordSigmaLocus ℝ κ 2)`. -/
public theorem dimH_singularLocusOfDim_lt_of_card_eq_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (hι : Fintype.card ι = 2) (hκ : ∀ i, 2 ≤ Fintype.card (κ i)) :
    dimH (singularLocusOfDim (rankTwoDim κ) (coordSigmaLocus ℝ κ 2)) <
      dimH (coordSigmaLocus ℝ κ 2) := by
  classical
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have : ∀ i, Nonempty (κ i) := fun i ↦ Fintype.card_pos_iff.mp (by have := hκ i; omega)
  have hsing_sub : singularLocusOfDim (rankTwoDim κ) (coordSigmaLocus ℝ κ 2) ⊆
      coordSegreCone ℝ κ := fun T hT ↦ by
    rw [mem_singularLocusOfDim_iff] at hT
    by_contra hnot
    exact hT.2 (diff_segreCone_subset_smoothLocus_of_card_eq_two hι ⟨hT.1, hnot⟩)
  have hlt_nat : segreDim κ < rankTwoDim κ := by
    let e : Fin 2 ≃ ι := (Fintype.equivFinOfCardEq hι).symm
    rw [segreDim_def, rankTwoDim_of_card_eq_two hι,
      ← e.sum_comp (fun i ↦ Fintype.card (κ i) - 1),
      ← e.sum_comp (fun i ↦ 2 * (Fintype.card (κ i) - 1)), Fin.sum_univ_two, Fin.sum_univ_two]
    have h0 : 1 ≤ Fintype.card (κ (e 0)) - 1 := by have := hκ (e 0); omega
    have h1 : 1 ≤ Fintype.card (κ (e 1)) - 1 := by have := hκ (e 1); omega
    omega
  calc dimH (singularLocusOfDim (rankTwoDim κ) (coordSigmaLocus ℝ κ 2))
      ≤ dimH (coordSegreCone ℝ κ) := dimH_mono hsing_sub
    _ = segreDim κ := dimH_coordSegreCone_eq κ
    _ < rankTwoDim κ := by exact_mod_cast hlt_nat
    _ = dimH (coordSigmaLocus ℝ κ 2) := (dimH_coordSigmaLocus_two_of_card_eq_two hι hκ).symm

/-- Nonemptiness of the smooth locus `smoothLocusOfDim (rankTwoDim κ) (coordSigmaLocus ℝ κ 2)` when
$|\iota| = 2$ and $|\kappa_i| \ge 2$ for every $i \in \iota$. -/
public theorem nonempty_smoothLocusOfDim_coordSigmaTwo_of_card_eq_two {ι : Type*} [Fintype ι]
    [DecidableEq ι]
    {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (hι : Fintype.card ι = 2) (hκ : ∀ i, 2 ≤ Fintype.card (κ i)) :
    (smoothLocusOfDim (rankTwoDim κ) (coordSigmaLocus ℝ κ 2)).Nonempty :=
  (nonempty_diff_segreCone_of_card_eq_two hι hκ).mono
    (diff_segreCone_subset_smoothLocus_of_card_eq_two hι)

/-- For $2 \times 2$ coordinate matrices ($|\iota| = 2$ and $|\kappa_i| = 2$) over any commutative
semiring $K$, every matrix is a sum of two pure tensors, so `coordSigmaLocus K κ 2 = Set.univ`. -/
public theorem coordSigmaLocus_two_eq_univ_of_card_eq_two {K : Type*} [CommSemiring K] {ι : Type*}
    [Fintype ι] {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (hι : Fintype.card ι = 2) (hκ : ∀ i, Fintype.card (κ i) = 2) :
    coordSigmaLocus K κ 2 = Set.univ := by
  classical
  let e : Fin 2 ≃ ι := (Fintype.equivFinOfCardEq hι).symm
  let i₀ := e 0
  let i₁ := e 1
  have hi₀₁ : i₀ ≠ i₁ := finTwo_apply_zero_ne_one e
  have huniv : ∀ i : ι, i = i₀ ∨ i = i₁ := finTwo_eq_zero_or_eq_one e
  let eq₀ : Fin 2 ≃ κ i₀ := (Fintype.equivFinOfCardEq (hκ i₀)).symm
  let r₀ := eq₀ 0
  let r₁ := eq₀ 1
  have hr₀₁ : r₀ ≠ r₁ := finTwo_apply_zero_ne_one eq₀
  have hr_all : ∀ r : κ i₀, r = r₀ ∨ r = r₁ := finTwo_eq_zero_or_eq_one eq₀
  let mkIdx : κ i₀ → κ i₁ → ∀ i, κ i := mkTwoIdx e
  have hmk_eta : ∀ p : ∀ i, κ i, mkIdx (p i₀) (p i₁) = p := mkTwoIdx_eta e
  ext T
  simp only [mem_univ, iff_true, mem_coordSigmaLocus_two_iff]
  refine ⟨fun i z ↦ if h : i = i₀ then Pi.single (M := fun _ ↦ K) r₀ 1 (h ▸ z)
      else T (mkIdx r₀ ((huniv i |>.resolve_left h) ▸ z)),
    fun i z ↦ if h : i = i₀ then Pi.single (M := fun _ ↦ K) r₁ 1 (h ▸ z)
      else T (mkIdx r₁ ((huniv i |>.resolve_left h) ▸ z)),
    funext fun p ↦ ?_⟩
  simp only [Pi.add_apply, coordSegreMap_apply, ← e.prod_comp, Fin.prod_univ_two]
  change (if h : i₀ = i₀ then Pi.single (M := fun _ ↦ K) r₀ 1 (h ▸ p i₀) else _) *
      (if h : i₁ = i₀ then _ else T (mkIdx r₀ ((huniv i₁ |>.resolve_left h) ▸ p i₁))) +
    (if h : i₀ = i₀ then Pi.single (M := fun _ ↦ K) r₁ 1 (h ▸ p i₀) else _) *
      (if h : i₁ = i₀ then _ else T (mkIdx r₁ ((huniv i₁ |>.resolve_left h) ▸ p i₁))) = T p
  simp only [↓reduceDIte, hi₀₁.symm]
  rcases hr_all (p i₀) with hp0 | hp1
  · rw [hp0, Pi.single_eq_same, Pi.single_eq_of_ne hr₀₁, one_mul, zero_mul, add_zero]
    exact congrArg T (by simpa [← hp0] using hmk_eta p)
  · rw [hp1, Pi.single_eq_of_ne hr₀₁.symm, Pi.single_eq_same, zero_mul, one_mul, zero_add]
    exact congrArg T (by simpa [← hp1] using hmk_eta p)

/-- For $2 \times 2$ real matrices ($|\iota| = 2$ and $|\kappa_i| = 2$), `coordSigmaLocus ℝ κ 2`
equals the entire $4$-dimensional ambient matrix space, so its $4$-dimensional singular locus is
empty. -/
public theorem singularLocusOfDim_coordSigmaTwo_eq_empty_of_card_eq_two {ι : Type*} [Fintype ι]
    [DecidableEq ι]
    {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (hι : Fintype.card ι = 2) (hκ : ∀ i, Fintype.card (κ i) = 2) :
    singularLocusOfDim (rankTwoDim κ) (coordSigmaLocus ℝ κ 2) = ∅ := by
  have huniv := coordSigmaLocus_two_eq_univ_of_card_eq_two (K := ℝ) hι hκ
  have hd_eq : rankTwoDim κ = Module.finrank ℝ ((∀ i, κ i) → ℝ) := by
    let e : Fin 2 ≃ ι := (Fintype.equivFinOfCardEq hι).symm
    rw [rankTwoDim_of_card_eq_two hι, Module.finrank_pi, Fintype.card_pi, ← e.prod_comp,
      ← e.sum_comp (fun i ↦ 2 * (Fintype.card (κ i) - 1)), Fin.sum_univ_two, Fin.prod_univ_two]
    simp [hκ]
  ext T
  simp only [mem_singularLocusOfDim_iff, mem_empty_iff_false, iff_false, not_and, not_not]
  intro _
  rw [huniv, hd_eq, isSmoothPointOfDim_iff]
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ ((∀ i, κ i) → ℝ)))) =
      Module.finrank ℝ ((∀ i, κ i) → ℝ) := finrank_euclideanSpace_fin
  let eF : EuclideanSpace ℝ (Fin (Module.finrank ℝ ((∀ i, κ i) → ℝ))) ≃L[ℝ] ((∀ i, κ i) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq hfin
  refine ⟨mem_univ T, Set.univ, Set.univ, fun u ↦ eF u + T, fun y ↦ eF.symm (y - T),
    isOpen_univ, mem_univ _, isOpen_univ, mem_univ _,
    (eF.contDiff.add contDiff_const).contDiffOn,
    (eF.symm.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn,
    by simp, by simp, ?_, fun u _ ↦ by simp, fun y _ ↦ by simp⟩
  ext y
  simp only [mem_image, mem_univ, true_and, inter_self, iff_true]
  exact ⟨eF.symm (y - T), by simp⟩

end MatrixSecantLociAndDimensions

end PiTensorProduct
