module

public import PaperLib.Optimization.LatticeFree.CornerRayHull

/-!
# BCCZ Corner-Ray Extremality and Lattice-Vertex Polyhedra

Basu–Conforti–Cornuéjols–Zambelli (BCCZ) corner-ray extremality characterization for maximal
affine-lattice-free convex sets $K = P + L \subseteq \mathbb{R}^n$ ($0 \in \mathrm{int}(K)$,
$L = \mathrm{lin}(K)$, $P = K \cap L^\perp$), together with polytope/bounded specializations,
sharp lattice-vertex extremality theorems, and `Fin 2 → ℝ` witnesses:

1. **BCCZ corner-ray extremality equivalence** (`\label{thm:corner-rays}`): for a maximal
   $(b + \mathbb{Z}^n)$-free convex set $K$ with $0 \in \mathrm{int}(K)$, $r : \mathrm{Fin}\,k \to
   \mathbb{R}^n$ enumerating $P.\mathrm{extremePoints}\,\mathbb{R}$, and $l : \mathrm{Fin}\,h \to
   \mathbb{R}^n$ a rational spanning family (in particular, rational basis) of $L$, `gauge K` is an
   extreme continuous cut-generating function for `affineLattice b` if and only if
   $\sum_{i=1}^k s_i \ge 1$ is an extreme cut inequality on
   $\mathrm{conv}(C_{b + \mathbb{Z}^n}(r, l))$ (and equivalently on the signed ray family
   $(r, l, -l)$), specializing for bounded sets and polytopes to
   $\mathrm{conv}(C_{b + \mathbb{Z}^n}(r))$ and to `IsCutFacet`
   (`isExtremeCCGF_gauge_iff_isExtremeCutIneq_cornerRays`,
   `isExtremeCCGF_gauge_iff_extremePoints_and_rationalBasis`,
   `isExtremeCCGF_gauge_iff_extremePoints_and_signedBasis`,
   `isExtremeCCGF_gauge_iff_isExtremeCutIneq_of_isBounded`,
   `isExtremeCCGF_gauge_iff_isExtremeCutIneq_of_isPolytope`,
   `isExtremeCCGF_gauge_iff_isCutFacet_of_isBounded`).
2. **Lattice-vertex extremality** (sharp repair of the lattice-vertex remark): every maximal
   $(b + \mathbb{Z}^n)$-free convex set $K$ with $0 \in \mathrm{int}(K)$ whose orthogonal-slice
   extreme points lie in $b + \mathbb{Z}^n$ (in particular, every maximal $(b + \mathbb{Z}^n)$-free
   polytope with $K.\mathrm{extremePoints}\,\mathbb{R} \subseteq b + \mathbb{Z}^n$) yields an
   extreme CCGF `gauge K` (`isExtremeCCGF_gauge_of_slice_extremePoints_subset`,
   `isExtremeCCGF_gauge_of_isBounded_extremePoints_subset`,
   `isExtremeCCGF_gauge_of_isPolytope_extremePoints_subset`).
3. **Nontrivial witnesses on `Fin 2 → ℝ`**: positive witness via the centered unit strip
   $[-1/2, 1/2] \times \mathbb{R}$, and sharpness counterexample via the non-maximal lattice-vertex
   square $[-1/2, 1/2]^2$ for $b = (1/2, 1/2)$.

## Main declarations

- `Optimization.LatticeFree.isExtremeCCGF_gauge_iff_isExtremeCutIneq_cornerRays`,
  `Optimization.LatticeFree.isExtremeCCGF_gauge_iff_extremePoints_and_rationalBasis`,
  `Optimization.LatticeFree.isExtremeCCGF_gauge_iff_extremePoints_and_signedBasis`,
  `Optimization.LatticeFree.isExtremeCCGF_gauge_iff_isExtremeCutIneq_of_isBounded`,
  `Optimization.LatticeFree.isExtremeCCGF_gauge_iff_isExtremeCutIneq_of_isPolytope`,
  `Optimization.LatticeFree.isExtremeCCGF_gauge_iff_isCutFacet_of_isBounded`.
- `Optimization.LatticeFree.isExtremeCCGF_gauge_of_slice_extremePoints_subset`,
  `Optimization.LatticeFree.isExtremeCCGF_gauge_of_isBounded_extremePoints_subset`,
  `Optimization.LatticeFree.isExtremeCCGF_gauge_of_isPolytope_extremePoints_subset`.
- `Optimization.LatticeFree.exists_maximalLatticeFree_isExtremeCCGF_gauge_fin_two`,
  `Optimization.LatticeFree.exists_isPolytope_extremePoints_subset_not_isExtremeCCGF_fin_two`.
-/

@[expose] public section

open Set Filter Topology PaperLib.Optimization.CutGenerating
open scoped Pointwise Matrix

namespace Optimization.LatticeFree

/-! ### Private algebraic and conic helpers -/

section Helpers

private lemma rat_vec_exists_nat_smul_intCastVec {n : ℕ} {v : Fin n → ℝ}
    (hv : ∃ q : Fin n → ℚ, v = fun i ↦ (q i : ℝ)) :
    ∃ (m : ℕ) (z : Fin n → ℤ), 0 < m ∧ (m : ℝ) • v = intCastVec z := by
  obtain ⟨q, rfl⟩ := hv
  let m : ℕ := ∏ i : Fin n, (q i).den
  have hm_pos : 0 < m := Finset.prod_pos fun i _ ↦ (q i).pos
  have hdvd : ∀ i : Fin n, (q i).den ∣ m := fun i ↦ Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  choose c hc using hdvd
  refine ⟨m, fun i ↦ (c i : ℤ) * (q i).num, hm_pos, ?_⟩
  ext i
  simp only [Pi.smul_apply, smul_eq_mul, intCastVec_apply, Int.cast_mul, Int.cast_natCast,
    Rat.cast_def]
  have hden_ne : ((q i).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (q i).den_nz
  have hm_cast : (m : ℝ) = ((q i).den : ℝ) * (c i : ℝ) := by exact_mod_cast hc i
  rw [hm_cast]; field_simp [hden_ne]

private lemma sub_decompose_orthogonal_lineality' {n : ℕ} (K : Set (Fin n → ℝ)) (x : Fin n → ℝ) :
    ∃ p v : Fin n → ℝ, p ∈ dotOrthogonal (linealitySubmodule K) ∧
      v ∈ linealitySubmodule K ∧ x = p + v := by
  have htop := (isCompl_linealitySubmodule_dotOrthogonal K).codisjoint.eq_top
  obtain ⟨v, hv, p, hp, hvp⟩ := Submodule.mem_sup.mp (htop ▸ Submodule.mem_top (x := x))
  exact ⟨p, v, hp, hv, by rw [← hvp, add_comm]⟩

private lemma isMinimalCCGF_of_midpoint_left {ι : Type*} {S : Set (ι → ℝ)}
    {ψ ψ₁ ψ₂ : (ι → ℝ) → ℝ} (hmin : IsMinimalCCGF S ψ)
    (h₁ : IsContinuousCGF S ψ₁) (h₂ : IsContinuousCGF S ψ₂)
    (hmid : ∀ r, ψ r = (ψ₁ r + ψ₂ r) / 2) :
    IsMinimalCCGF S ψ₁ := by
  refine isMinimalCCGF_iff.mpr ⟨h₁, fun φ hφ hle ↦ ?_⟩
  let χ : (ι → ℝ) → ℝ := (1 / 2 : ℝ) • φ + (1 / 2 : ℝ) • ψ₂
  have hχ : IsContinuousCGF S χ :=
    convex_setOf_isContinuousCGF S hφ h₂ (by norm_num) (by norm_num) (by norm_num)
  have hχ_le : ∀ r, χ r ≤ ψ r := fun r ↦ by
    have hm := hmid r; have hlr := hle r
    simp only [χ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
  have hχ_eq : χ = ψ := (isMinimalCCGF_iff.mp hmin).2 χ hχ hχ_le
  funext r
  have hr := congrFun hχ_eq r
  simp only [χ, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hr
  linarith [hmid r]

private lemma sum_smul_sublinear_le' {ι κ : Type*} [Fintype κ] {ψ : (ι → ℝ) → ℝ}
    (hsub : Subadditive.IsSublinear ψ) (w : κ → ℝ) (hw : ∀ i, 0 ≤ w i) (u : κ → ι → ℝ) :
    ψ (∑ i, w i • u i) ≤ ∑ i, w i * ψ (u i) := by
  have haux : ∀ s : Finset κ, ψ (∑ i ∈ s, w i • u i) ≤ ∑ i ∈ s, w i * ψ (u i) := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => simp [hsub.map_zero]
    | cons a s _ ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      calc ψ (w a • u a + ∑ i ∈ s, w i • u i)
          ≤ ψ (w a • u a) + ψ (∑ i ∈ s, w i • u i) := hsub.subadditive _ _
        _ = w a * ψ (u a) + ψ (∑ i ∈ s, w i • u i) := by rw [hsub.map_smul_of_nonneg (hw a)]
        _ ≤ w a * ψ (u a) + ∑ i ∈ s, w i * ψ (u i) := add_le_add le_rfl ih
  exact haux Finset.univ

private lemma exists_mem_continuousFeasibleSet_cornerRays_of_mem {n k h : ℕ} {b : Fin n → ℝ}
    {K : Set (Fin n → ℝ)} (hmax : IsMaximalLatticeFreeConvex (affineLattice b) K)
    (h0 : (0 : Fin n → ℝ) ∈ interior K) {r : Fin k → Fin n → ℝ} {l : Fin h → Fin n → ℝ}
    (hr_hull : convexHull ℝ (Set.range r) =
      K ∩ (dotOrthogonal (linealitySubmodule K) : Set (Fin n → ℝ)))
    (hl_span : Submodule.span ℝ (Set.range l) = linealitySubmodule K)
    (hl_int : ∀ j : Fin h, ∃ (m : ℕ) (z : Fin n → ℤ), 0 < m ∧ (m : ℝ) • l j = intCastVec z)
    {w : Fin n → ℝ} (hw : w ∈ affineLattice b) :
    ∃ (lam : Fin k → ℝ) (t : Fin h → ℝ),
      Fin.append lam t ∈ continuousFeasibleSet (affineLattice b) (Fin.append r l) := by
  obtain ⟨p, v, hpO, hvL, rfl⟩ := sub_decompose_orthogonal_lineality' K w
  obtain ⟨lam, hlam_nn, hlam_eq, _⟩ := exists_orthogonal_conic_rep_gauge_eq hmax h0 hr_hull hpO
  obtain ⟨y, hy_eq⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hl_span.symm ▸ hvL)
  choose m z hm_pos hml using hl_int
  let N : Fin h → ℕ := fun j ↦ ⌈max (-y j) 0⌉₊
  let t : Fin h → ℝ := fun j ↦ y j + (N j : ℝ) * (m j : ℝ)
  have ht_nn : ∀ j : Fin h, 0 ≤ t j := fun j ↦ by
    have hm1 : (1 : ℝ) ≤ (m j : ℝ) := by exact_mod_cast hm_pos j
    have hN_ge : -y j ≤ (N j : ℝ) := (le_max_left (-y j) 0).trans (Nat.le_ceil _)
    dsimp only [t]; nlinarith [Nat.cast_nonneg (α := ℝ) (N j)]
  refine ⟨lam, t, mem_continuousFeasibleSet_iff.mpr ⟨fun q ↦ ?_, ?_⟩⟩
  · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) q
    · simpa using hlam_nn i
    · simpa using ht_nn j
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    have hsum_t : ∑ j : Fin h, t j • l j =
        v + intCastVec (∑ j : Fin h, (N j : ℤ) • z j) := by
      have hterm : ∀ j : Fin h, t j • l j = y j • l j + ((N j : ℝ) • intCastVec (z j)) :=
        fun j ↦ by dsimp only [t]; rw [add_smul, mul_smul, hml j]
      simp_rw [hterm, Finset.sum_add_distrib, hy_eq]
      congr 1; ext a; simp [Finset.sum_apply]
    rw [hlam_eq, hsum_t, ← add_assoc]
    obtain ⟨z₀, hz₀⟩ := mem_affineLattice_iff.mp hw
    refine mem_affineLattice_iff.mpr ⟨z₀ + ∑ j : Fin h, (N j : ℤ) • z j, ?_⟩
    rw [hz₀, add_assoc, intCastVec_add]

private lemma nonneg_lineality_of_isCutIneq {n k h : ℕ} {b : Fin n → ℝ}
    {r : Fin k → Fin n → ℝ} {l : Fin h → Fin n → ℝ}
    (hl_int : ∀ j : Fin h, ∃ (m : ℕ) (z : Fin n → ℤ), 0 < m ∧ (m : ℝ) • l j = intCastVec z)
    (hne : (continuousFeasibleSet (affineLattice b) (Fin.append r l)).Nonempty)
    {c : Fin (k + h) → ℝ}
    (hc : IsCutIneq (continuousFeasibleSet (affineLattice b) (Fin.append r l)) c)
    (j : Fin h) :
    0 ≤ c (Fin.natAdd k j) := by
  classical
  obtain ⟨s₀, hs₀⟩ := hne
  obtain ⟨m, z, hm_pos, hml⟩ := hl_int j
  by_contra hneg; push Not at hneg
  have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hden : 0 < -(c (Fin.natAdd k j) * (m : ℝ)) :=
    neg_pos.mpr (mul_neg_of_neg_of_pos hneg hm_real)
  let B : ℝ := |c ⬝ᵥ s₀| + 2
  let N : ℕ := ⌈B / (-(c (Fin.natAdd k j) * (m : ℝ)))⌉₊
  have hN_ge : B ≤ (N : ℝ) * (-(c (Fin.natAdd k j) * (m : ℝ))) :=
    (div_le_iff₀ hden).mp (Nat.le_ceil _)
  let sN : Fin (k + h) → ℝ := s₀ + ((N : ℝ) * (m : ℝ)) • Pi.single (Fin.natAdd k j) (1 : ℝ)
  have hsN : sN ∈ continuousFeasibleSet (affineLattice b) (Fin.append r l) := by
    rw [mem_continuousFeasibleSet_iff]
    refine ⟨fun q ↦ ?_, ?_⟩
    · have h1 : 0 ≤ s₀ q := (mem_continuousFeasibleSet_iff.mp hs₀).1 q
      have h2 : 0 ≤ (Pi.single (Fin.natAdd k j) (1 : ℝ) : Fin (k + h) → ℝ) q := by
        by_cases hq : q = Fin.natAdd k j <;> simp [hq]
      dsimp only [sN, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; positivity
    · have hsum : ∑ q, sN q • Fin.append r l q =
          (∑ q, s₀ q • Fin.append r l q) + (N : ℝ) • intCastVec z := by
        simp only [sN, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single (Fin.natAdd k j) (fun q _ hq ↦ by simp [hq]) (by simp)]
        simp [mul_smul, hml]
      rw [hsum]
      obtain ⟨z₀, hz₀⟩ := mem_affineLattice_iff.mp (mem_continuousFeasibleSet_iff.mp hs₀).2
      refine mem_affineLattice_iff.mpr ⟨z₀ + (N : ℤ) • z, ?_⟩
      rw [hz₀, add_assoc]; congr 1; ext a; simp
  have hval := isCutIneq_iff.mp hc sN hsN
  have hdot : c ⬝ᵥ sN = c ⬝ᵥ s₀ + (N : ℝ) * (c (Fin.natAdd k j) * (m : ℝ)) := by
    simp only [sN, dotProduct_add, dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul]; ring
  rw [hdot] at hval
  have habs : c ⬝ᵥ s₀ ≤ |c ⬝ᵥ s₀| := le_abs_self _
  dsimp only [B] at hN_ge
  linarith

private lemma nonneg_kernel_of_isCutIneq {n k h : ℕ} {b : Fin n → ℝ}
    {r : Fin k → Fin n → ℝ} {l : Fin h → Fin n → ℝ}
    (hne : (continuousFeasibleSet (affineLattice b) (Fin.append r l)).Nonempty)
    {c : Fin (k + h) → ℝ}
    (hc : IsCutIneq (continuousFeasibleSet (affineLattice b) (Fin.append r l)) c)
    {μ : Fin k → ℝ} (hμ_nn : ∀ i, 0 ≤ μ i) (hμ_zero : ∑ i, μ i • r i = 0) :
    0 ≤ ∑ i, c (Fin.castAdd h i) * μ i := by
  obtain ⟨s₀, hs₀⟩ := hne
  by_contra hneg; push Not at hneg
  let T : ℝ := (|c ⬝ᵥ s₀| + 2) / (-(∑ i, c (Fin.castAdd h i) * μ i))
  have hT_pos : 0 < T := div_pos (by positivity) (neg_pos.mpr hneg)
  let sT : Fin (k + h) → ℝ := s₀ + T • Fin.append μ (0 : Fin h → ℝ)
  have hsT : sT ∈ continuousFeasibleSet (affineLattice b) (Fin.append r l) := by
    rw [mem_continuousFeasibleSet_iff]
    refine ⟨fun q ↦ ?_, ?_⟩
    · have h1 := (mem_continuousFeasibleSet_iff.mp hs₀).1 q
      have h2 : 0 ≤ Fin.append μ (0 : Fin h → ℝ) q := by
        refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) q
        · simpa using hμ_nn i
        · simp
      dsimp only [sT, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; positivity
    · have hsum : ∑ q, sT q • Fin.append r l q = ∑ q, s₀ q • Fin.append r l q := by
        simp only [sT, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, Finset.sum_add_distrib]
        have hzero : ∑ q, (T * Fin.append μ (0 : Fin h → ℝ) q) • Fin.append r l q = 0 := by
          rw [Fin.sum_univ_add]
          simp only [Fin.append_left, Fin.append_right, Pi.zero_apply, mul_zero, zero_smul,
            Finset.sum_const_zero, add_zero, mul_smul, ← Finset.smul_sum, hμ_zero, smul_zero]
        rw [hzero, add_zero]
      rw [hsum]; exact (mem_continuousFeasibleSet_iff.mp hs₀).2
  have hval := isCutIneq_iff.mp hc sT hsT
  have hdot : c ⬝ᵥ sT = c ⬝ᵥ s₀ + T * ∑ i, c (Fin.castAdd h i) * μ i := by
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    congr 2
    simp only [dotProduct, Fin.sum_univ_add, Fin.append_left, Fin.append_right, Pi.zero_apply,
      mul_zero, Finset.sum_const_zero, add_zero]
  rw [hdot] at hval
  have hmul : T * ∑ i, c (Fin.castAdd h i) * μ i = -(|c ⬝ᵥ s₀| + 2) := by
    dsimp only [T]; field_simp [hneg.ne]
  have habs : c ⬝ᵥ s₀ ≤ |c ⬝ᵥ s₀| := le_abs_self _
  linarith

end Helpers

/-! ### 1. BCCZ corner-ray extremality equivalence -/

section CornerRayExtremality

private def cornerRayCostSet {n k h : ℕ} (K : Set (Fin n → ℝ)) (r : Fin k → Fin n → ℝ)
    (c : Fin (k + h) → ℝ) (x : Fin n → ℝ) : Set ℝ :=
  {val | ∃ (lam : Fin k → ℝ) (v : Fin n → ℝ),
    (∀ i, 0 ≤ lam i) ∧ v ∈ linealitySubmodule K ∧ (∑ i, lam i • r i) + v = x ∧
    val = ∑ i, c (Fin.castAdd h i) * lam i}

private lemma cornerRayCostSet_nonempty {n k h : ℕ} {b : Fin n → ℝ} {K : Set (Fin n → ℝ)}
    (hmax : IsMaximalLatticeFreeConvex (affineLattice b) K)
    (h0 : (0 : Fin n → ℝ) ∈ interior K)
    {r : Fin k → Fin n → ℝ}
    (hr_hull : convexHull ℝ (Set.range r) =
      K ∩ (dotOrthogonal (linealitySubmodule K) : Set (Fin n → ℝ)))
    (c : Fin (k + h) → ℝ) (x : Fin n → ℝ) :
    (cornerRayCostSet K r c x).Nonempty := by
  obtain ⟨p, v, hpO, hvL, rfl⟩ := sub_decompose_orthogonal_lineality' K x
  obtain ⟨lam, hlam_nn, hlam_eq, _⟩ := exists_orthogonal_conic_rep_gauge_eq hmax h0 hr_hull hpO
  exact ⟨∑ i, c (Fin.castAdd h i) * lam i, lam, v, hlam_nn, hvL, by rw [hlam_eq], rfl⟩

private lemma bddBelow_cornerRayCostSet {n k h : ℕ} {b : Fin n → ℝ} {K : Set (Fin n → ℝ)}
    (hmax : IsMaximalLatticeFreeConvex (affineLattice b) K)
    (h0 : (0 : Fin n → ℝ) ∈ interior K)
    {r : Fin k → Fin n → ℝ} {l : Fin h → Fin n → ℝ}
    (hr_hull : convexHull ℝ (Set.range r) =
      K ∩ (dotOrthogonal (linealitySubmodule K) : Set (Fin n → ℝ)))
    (hne : (continuousFeasibleSet (affineLattice b) (Fin.append r l)).Nonempty)
    {c : Fin (k + h) → ℝ}
    (hc : IsCutIneq (continuousFeasibleSet (affineLattice b) (Fin.append r l)) c)
    (x : Fin n → ℝ) :
    BddBelow (cornerRayCostSet K r c x) := by
  set L := linealitySubmodule K
  have hr_mem_P : ∀ i : Fin k, r i ∈ K ∩ (dotOrthogonal L : Set (Fin n → ℝ)) := fun i ↦
    hr_hull ▸ subset_convexHull ℝ (Set.range r) ⟨i, rfl⟩
  obtain ⟨p, v, hpO, hvL, rfl⟩ := sub_decompose_orthogonal_lineality' K x
  obtain ⟨β, hβ_nn, hβ_eq, _⟩ :=
    exists_orthogonal_conic_rep_gauge_eq hmax h0 hr_hull ((dotOrthogonal L).neg_mem hpO)
  refine ⟨-(∑ i, c (Fin.castAdd h i) * β i), ?_⟩
  rintro _ ⟨lam, v', hlam_nn, hv'L, hsum_x, rfl⟩
  have hsum_p : ∑ i, lam i • r i = p := by
    have h1 : (∑ i, lam i • r i) - p ∈ dotOrthogonal L :=
      (dotOrthogonal L).sub_mem
        ((dotOrthogonal L).sum_mem fun i _ ↦ (dotOrthogonal L).smul_mem _ (hr_mem_P i).2) hpO
    have h2 : (∑ i, lam i • r i) - p ∈ L := by
      have heq : (∑ i, lam i • r i) - p = v - v' := by
        calc (∑ i, lam i • r i) - p = ((∑ i, lam i • r i) + v') - p - v' := by abel
          _ = (p + v) - p - v' := by rw [hsum_x]
          _ = v - v' := by abel
      rw [heq]; exact L.sub_mem hvL hv'L
    exact sub_eq_zero.mp (Submodule.disjoint_def.mp
      (isCompl_linealitySubmodule_dotOrthogonal K).disjoint _ h2 h1)
  have hμ_zero : ∑ i, (lam i + β i) • r i = 0 := by
    simp only [add_smul, Finset.sum_add_distrib, hsum_p, hβ_eq, add_neg_cancel]
  have hker := nonneg_kernel_of_isCutIneq hne hc (fun i ↦ add_nonneg (hlam_nn i) (hβ_nn i)) hμ_zero
  simp only [mul_add, Finset.sum_add_distrib] at hker; linarith

private lemma isContinuousCGF_sInf_cornerRayCostSet {n k h : ℕ} {b : Fin n → ℝ}
    {K : Set (Fin n → ℝ)}
    (hmax : IsMaximalLatticeFreeConvex (affineLattice b) K)
    (h0 : (0 : Fin n → ℝ) ∈ interior K)
    {r : Fin k → Fin n → ℝ} {l : Fin h → Fin n → ℝ}
    (hr_hull : convexHull ℝ (Set.range r) =
      K ∩ (dotOrthogonal (linealitySubmodule K) : Set (Fin n → ℝ)))
    (hl_span : Submodule.span ℝ (Set.range l) = linealitySubmodule K)
    (hl_int : ∀ j : Fin h, ∃ (m : ℕ) (z : Fin n → ℤ), 0 < m ∧ (m : ℝ) • l j = intCastVec z)
    {c : Fin (k + h) → ℝ}
    (hc : IsCutIneq (continuousFeasibleSet (affineLattice b) (Fin.append r l)) c)
    (hc0 : ∀ j : Fin h, c (Fin.natAdd k j) = 0) :
    IsContinuousCGF (affineLattice b) (fun x ↦ sInf (cornerRayCostSet K r c x)) := by
  classical
  rw [isContinuousCGF_iff]
  intro m u s hs
  set S := affineLattice b
  set L := linealitySubmodule K
  set R : Fin (k + h) → Fin n → ℝ := Fin.append r l
  rw [mem_continuousFeasibleSet_iff] at hs
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let Ssum : ℝ := ∑ a : Fin m, s a
  have hSsum_nn : 0 ≤ Ssum := Finset.sum_nonneg fun a _ ↦ hs.1 a
  let ε : ℝ := δ / (Ssum + 1)
  have hε_pos : 0 < ε := div_pos hδ (by positivity)
  have hex_a : ∀ a : Fin m, ∃ (lam : Fin k → ℝ) (v : Fin n → ℝ),
      (∀ i, 0 ≤ lam i) ∧ v ∈ L ∧ (∑ i, lam i • r i) + v = u a ∧
      ∑ i, c (Fin.castAdd h i) * lam i < sInf (cornerRayCostSet K r c (u a)) + ε := fun a ↦ by
    obtain ⟨val, ⟨lam, v, hlam_nn, hvL, hsum, rfl⟩, hlt⟩ :=
      exists_lt_of_csInf_lt (cornerRayCostSet_nonempty hmax h0 hr_hull c (u a))
        (lt_add_of_pos_right _ hε_pos)
    exact ⟨lam, v, hlam_nn, hvL, hsum, hlt⟩
  choose lamA vA hlamA_nn hvA_L hsumA hltA using hex_a
  let Lam : Fin k → ℝ := fun i ↦ ∑ a : Fin m, s a * lamA a i
  let V : Fin n → ℝ := ∑ a : Fin m, s a • vA a
  have hLam_nn : ∀ i, 0 ≤ Lam i := fun i ↦
    Finset.sum_nonneg fun a _ ↦ mul_nonneg (hs.1 a) (hlamA_nn a i)
  have hVL : V ∈ L := L.sum_mem fun a _ ↦ L.smul_mem (s a) (hvA_L a)
  obtain ⟨y, hy_eq⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hl_span.symm ▸ hVL)
  choose mJ zJ hmJ_pos hmJl using hl_int
  let NJ : Fin h → ℕ := fun j ↦ ⌈max (-y j) 0⌉₊
  let tJ : Fin h → ℝ := fun j ↦ y j + (NJ j : ℝ) * (mJ j : ℝ)
  have htJ_nn : ∀ j : Fin h, 0 ≤ tJ j := fun j ↦ by
    have hm1 : (1 : ℝ) ≤ (mJ j : ℝ) := by exact_mod_cast hmJ_pos j
    have hN_ge : -y j ≤ (NJ j : ℝ) := (le_max_left (-y j) 0).trans (Nat.le_ceil _)
    dsimp only [tJ]; nlinarith [Nat.cast_nonneg (α := ℝ) (NJ j)]
  have hmem : Fin.append Lam tJ ∈ continuousFeasibleSet S R := by
    rw [mem_continuousFeasibleSet_iff]
    refine ⟨Fin.addCases (fun i ↦ by simpa using hLam_nn i) (fun j ↦ by simpa using htJ_nn j), ?_⟩
    rw [Fin.sum_univ_add]
    simp only [R, Fin.append_left, Fin.append_right]
    have hLsum : ∑ i : Fin k, Lam i • r i =
        ∑ a : Fin m, s a • ∑ i : Fin k, lamA a i • r i := by
      simp only [Lam, Finset.sum_smul, mul_smul, Finset.smul_sum]
      exact Finset.sum_comm
    have htSum : ∑ j : Fin h, tJ j • l j =
        V + intCastVec (∑ j : Fin h, (NJ j : ℤ) • zJ j) := by
      have hterm : ∀ j : Fin h, tJ j • l j = y j • l j + (NJ j : ℝ) • intCastVec (zJ j) :=
        fun j ↦ by dsimp only [tJ]; rw [add_smul, mul_smul, hmJl j]
      simp_rw [hterm, Finset.sum_add_distrib, hy_eq]
      congr 1; ext idx; simp [Finset.sum_apply]
    have hLV : (∑ i : Fin k, Lam i • r i) + V = ∑ a : Fin m, s a • u a := by
      rw [hLsum]; dsimp only [V]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ by rw [← smul_add, hsumA a]
    rw [htSum, ← add_assoc, hLV]
    obtain ⟨z₀, hz₀⟩ := mem_affineLattice_iff.mp hs.2
    refine mem_affineLattice_iff.mpr ⟨z₀ + ∑ j : Fin h, (NJ j : ℤ) • zJ j, ?_⟩
    rw [hz₀, add_assoc, intCastVec_add]
  have hcut := isCutIneq_iff.mp hc (Fin.append Lam tJ) hmem
  have hdot : c ⬝ᵥ Fin.append Lam tJ =
      ∑ a : Fin m, s a * ∑ i : Fin k, c (Fin.castAdd h i) * lamA a i := by
    simp only [dotProduct, Fin.sum_univ_add, Fin.append_left, Fin.append_right, hc0, zero_mul,
      Finset.sum_const_zero, add_zero, Lam, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hdot] at hcut
  have hle_sum : ∑ a : Fin m, s a * ∑ i : Fin k, c (Fin.castAdd h i) * lamA a i ≤
      (∑ a : Fin m, sInf (cornerRayCostSet K r c (u a)) * s a) + ε * Ssum := by
    calc ∑ a : Fin m, s a * ∑ i : Fin k, c (Fin.castAdd h i) * lamA a i
        ≤ ∑ a : Fin m, s a * (sInf (cornerRayCostSet K r c (u a)) + ε) :=
          Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hltA a).le (hs.1 a)
      _ = (∑ a : Fin m, sInf (cornerRayCostSet K r c (u a)) * s a) + ε * Ssum := by
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, Ssum]
          exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun a _ ↦ mul_comm _ _) (mul_comm _ _)
  have hεS : ε * Ssum ≤ δ := by
    dsimp only [ε]
    calc (δ / (Ssum + 1)) * Ssum ≤ (δ / (Ssum + 1)) * (Ssum + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) hε_pos.le
      _ = δ := div_mul_cancel₀ δ (by positivity)
  linarith

private lemma isExtremeCutIneq_cornerRays_of_isExtremeCCGF_gauge {n k h : ℕ}
    {b : Fin n → ℝ} {K : Set (Fin n → ℝ)}
    (hmax : IsMaximalLatticeFreeConvex (affineLattice b) K)
    (h0 : (0 : Fin n → ℝ) ∈ interior K)
    {r : Fin k → Fin n → ℝ} {l : Fin h → Fin n → ℝ}
    (hr_hull : convexHull ℝ (Set.range r) =
      K ∩ (dotOrthogonal (linealitySubmodule K) : Set (Fin n → ℝ)))
    (hr_bdry : ∀ i : Fin k, r i ∉ interior K)
    (hl_span : Submodule.span ℝ (Set.range l) = linealitySubmodule K)
    (hl_int : ∀ j : Fin h, ∃ (m : ℕ) (z : Fin n → ℤ), 0 < m ∧ (m : ℝ) • l j = intCastVec z)
    (hext : IsExtremeCCGF (affineLattice b) (gauge K)) :
    IsExtremeCutIneq (continuousFeasibleSet (affineLattice b) (Fin.append r l))
      (Fin.append (fun _ : Fin k ↦ (1 : ℝ)) (fun _ : Fin h ↦ (0 : ℝ))) := by
  classical
  set S := affineLattice b
  set L := linealitySubmodule K
  set R : Fin (k + h) → Fin n → ℝ := Fin.append r l
  set cK : Fin (k + h) → ℝ := Fin.append (fun _ : Fin k ↦ (1 : ℝ)) (fun _ : Fin h ↦ (0 : ℝ))
  have hminK : IsMinimalCCGF S (gauge K) :=
    isMinimalCCGF_gauge_of_isMaximalLatticeFreeConvex hmax h0
  have hr_mem_P : ∀ i : Fin k, r i ∈ K ∩ (dotOrthogonal L : Set (Fin n → ℝ)) := fun i ↦
    hr_hull ▸ subset_convexHull ℝ (Set.range r) ⟨i, rfl⟩
  have hgr : ∀ i : Fin k, gauge K (r i) = 1 := fun i ↦ by
    have hge : 1 ≤ gauge K (r i) := by
      by_contra hlt; push Not at hlt
      exact hr_bdry i ((gauge_lt_one_iff_mem_interior hmax.convex
        (mem_interior_iff_mem_nhds.mp h0)).mp hlt)
    exact le_antisymm (gauge_le_one_of_mem (hr_mem_P i).1) hge
  have hgl : ∀ j : Fin h, gauge K (l j) = 0 := fun j ↦ by
    have hlj : l j ∈ L := hl_span ▸ Submodule.subset_span ⟨j, rfl⟩
    exact (gauge_eq_zero_iff_mem_linealitySubmodule hmax h0).mpr hlj
  have hgR : ∀ q : Fin (k + h), gauge K (R q) = cK q :=
    Fin.addCases (fun i ↦ by simpa [R, cK] using hgr i) (fun j ↦ by simpa [R, cK] using hgl j)
  have hcK_valid : IsCutIneq (continuousFeasibleSet S R) cK := isCutIneq_iff.mpr fun s hs ↦ by
    simpa [dotProduct, hgR] using isContinuousCGF_iff.mp hminK.isContinuousCGF (k + h) R s hs
  have hne : (continuousFeasibleSet S R).Nonempty := by
    obtain ⟨lam, t, hmem⟩ := exists_mem_continuousFeasibleSet_cornerRays_of_mem hmax h0 hr_hull
      hl_span hl_int (self_mem_affineLattice b)
    exact ⟨Fin.append lam t, hmem⟩
  refine isExtremeCutIneq_iff.mpr ⟨hcK_valid, fun c₁ c₂ hc₁ hc₂ hmid ↦ ?_⟩
  have hc_right : ∀ j : Fin h, c₁ (Fin.natAdd k j) = 0 ∧ c₂ (Fin.natAdd k j) = 0 := fun j ↦ by
    have h1 := nonneg_lineality_of_isCutIneq hl_int hne hc₁ j
    have h2 := nonneg_lineality_of_isCutIneq hl_int hne hc₂ j
    have hm : (0 : ℝ) = (c₁ (Fin.natAdd k j) + c₂ (Fin.natAdd k j)) / 2 := by
      simpa [cK] using hmid (Fin.natAdd k j)
    exact ⟨by linarith, by linarith⟩
  let ψ₁ : (Fin n → ℝ) → ℝ := fun x ↦ sInf (cornerRayCostSet K r c₁ x)
  let ψ₂ : (Fin n → ℝ) → ℝ := fun x ↦ sInf (cornerRayCostSet K r c₂ x)
  have hψ₁ : IsContinuousCGF S ψ₁ :=
    isContinuousCGF_sInf_cornerRayCostSet hmax h0 hr_hull hl_span hl_int hc₁ fun j ↦ (hc_right j).1
  have hψ₂ : IsContinuousCGF S ψ₂ :=
    isContinuousCGF_sInf_cornerRayCostSet hmax h0 hr_hull hl_span hl_int hc₂ fun j ↦ (hc_right j).2
  have hmid_le : ∀ x, (ψ₁ x + ψ₂ x) / 2 ≤ gauge K x := fun x ↦ by
    obtain ⟨p, v, hpO, hvL, rfl⟩ := sub_decompose_orthogonal_lineality' K x
    obtain ⟨lam, hlam_nn, hlam_eq, hlam_sum⟩ :=
      exists_orthogonal_conic_rep_gauge_eq hmax h0 hr_hull hpO
    have h1 : ψ₁ (p + v) ≤ ∑ i, c₁ (Fin.castAdd h i) * lam i :=
      csInf_le (bddBelow_cornerRayCostSet hmax h0 hr_hull hne hc₁ (p + v))
        ⟨lam, v, hlam_nn, hvL, by rw [hlam_eq], rfl⟩
    have h2 : ψ₂ (p + v) ≤ ∑ i, c₂ (Fin.castAdd h i) * lam i :=
      csInf_le (bddBelow_cornerRayCostSet hmax h0 hr_hull hne hc₂ (p + v))
        ⟨lam, v, hlam_nn, hvL, by rw [hlam_eq], rfl⟩
    have havg : (∑ i, c₁ (Fin.castAdd h i) * lam i + ∑ i, c₂ (Fin.castAdd h i) * lam i) / 2 =
        ∑ i, lam i := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hm : (1 : ℝ) = (c₁ (Fin.castAdd h i) + c₂ (Fin.castAdd h i)) / 2 := by
        simpa [cK] using hmid (Fin.castAdd h i)
      linear_combination -(lam i) * hm
    rw [gauge_add_of_mem_linealitySubmodule hmax.convex h0 hvL p, ← hlam_sum]; linarith
  let φ : (Fin n → ℝ) → ℝ := (1 / 2 : ℝ) • ψ₁ + (1 / 2 : ℝ) • ψ₂
  have hφ : IsContinuousCGF S φ :=
    convex_setOf_isContinuousCGF S hψ₁ hψ₂ (by norm_num) (by norm_num) (by norm_num)
  have hφ_eq : φ = gauge K := (isMinimalCCGF_iff.mp hminK).2 φ hφ fun x ↦ by
    have := hmid_le x
    simp only [φ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
  have hmid_eq : ∀ x, gauge K x = (ψ₁ x + ψ₂ x) / 2 := fun x ↦ by
    have hx := congrFun hφ_eq x
    simp only [φ, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx; linarith
  have hψ_eq : ψ₁ = ψ₂ := (isExtremeCCGF_iff.mp hext).2 ψ₁ ψ₂ hψ₁ hψ₂ hmid_eq
  have hψ₁_g : ∀ x, ψ₁ x = gauge K x := fun x ↦ by
    have := hmid_eq x; rw [hψ_eq] at this ⊢; linarith
  funext q
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) q
  · have h1 : gauge K (r i) ≤ c₁ (Fin.castAdd h i) := by
      rw [← hψ₁_g (r i)]
      refine csInf_le (bddBelow_cornerRayCostSet hmax h0 hr_hull hne hc₁ (r i))
        ⟨Pi.single i (1 : ℝ), 0, fun i' ↦ by by_cases hi : i' = i <;> simp [hi], L.zero_mem, ?_, ?_⟩
      · rw [Finset.sum_eq_single i (fun i' _ hi ↦ by simp [hi]) (by simp)]; simp
      · rw [Finset.sum_eq_single i (fun i' _ hi ↦ by simp [hi]) (by simp)]; simp
    have h2 : gauge K (r i) ≤ c₂ (Fin.castAdd h i) := by
      rw [← hψ₁_g (r i), hψ_eq]
      refine csInf_le (bddBelow_cornerRayCostSet hmax h0 hr_hull hne hc₂ (r i))
        ⟨Pi.single i (1 : ℝ), 0, fun i' ↦ by by_cases hi : i' = i <;> simp [hi], L.zero_mem, ?_, ?_⟩
      · rw [Finset.sum_eq_single i (fun i' _ hi ↦ by simp [hi]) (by simp)]; simp
      · rw [Finset.sum_eq_single i (fun i' _ hi ↦ by simp [hi]) (by simp)]; simp
    have hm : (1 : ℝ) = (c₁ (Fin.castAdd h i) + c₂ (Fin.castAdd h i)) / 2 := by
      simpa [cK] using hmid (Fin.castAdd h i)
    rw [hgr i] at h1 h2; linarith
  · rw [(hc_right j).1, (hc_right j).2]

private lemma isExtremeCCGF_gauge_of_isExtremeCutIneq_cornerRays {n k h : ℕ}
    {b : Fin n → ℝ} {K : Set (Fin n → ℝ)}
    (hmax : IsMaximalLatticeFreeConvex (affineLattice b) K)
    (h0 : (0 : Fin n → ℝ) ∈ interior K)
    {r : Fin k → Fin n → ℝ} {l : Fin h → Fin n → ℝ}
    (hr_hull : convexHull ℝ (Set.range r) =
      K ∩ (dotOrthogonal (linealitySubmodule K) : Set (Fin n → ℝ)))
    (hr_bdry : ∀ i : Fin k, r i ∉ interior K)
    (hl_span : Submodule.span ℝ (Set.range l) = linealitySubmodule K)
    (hext : IsExtremeCutIneq (continuousFeasibleSet (affineLattice b) (Fin.append r l))
      (Fin.append (fun _ : Fin k ↦ (1 : ℝ)) (fun _ : Fin h ↦ (0 : ℝ)))) :
    IsExtremeCCGF (affineLattice b) (gauge K) := by
  set S := affineLattice b
  set L := linealitySubmodule K
  set R : Fin (k + h) → Fin n → ℝ := Fin.append r l
  set cK : Fin (k + h) → ℝ := Fin.append (fun _ : Fin k ↦ (1 : ℝ)) (fun _ : Fin h ↦ (0 : ℝ))
  have hminK : IsMinimalCCGF S (gauge K) :=
    isMinimalCCGF_gauge_of_isMaximalLatticeFreeConvex hmax h0
  have hr_mem_P : ∀ i : Fin k, r i ∈ K ∩ (dotOrthogonal L : Set (Fin n → ℝ)) := fun i ↦
    hr_hull ▸ subset_convexHull ℝ (Set.range r) ⟨i, rfl⟩
  have hgr : ∀ i : Fin k, gauge K (r i) = 1 := fun i ↦ by
    have hge : 1 ≤ gauge K (r i) := by
      by_contra hlt; push Not at hlt
      exact hr_bdry i ((gauge_lt_one_iff_mem_interior hmax.convex
        (mem_interior_iff_mem_nhds.mp h0)).mp hlt)
    exact le_antisymm (gauge_le_one_of_mem (hr_mem_P i).1) hge
  have hgl : ∀ j : Fin h, gauge K (l j) = 0 := fun j ↦ by
    have hlj : l j ∈ L := hl_span ▸ Submodule.subset_span ⟨j, rfl⟩
    exact (gauge_eq_zero_iff_mem_linealitySubmodule hmax h0).mpr hlj
  have hgR : ∀ q : Fin (k + h), gauge K (R q) = cK q :=
    Fin.addCases (fun i ↦ by simpa [R, cK] using hgr i) (fun j ↦ by simpa [R, cK] using hgl j)
  refine isExtremeCCGF_iff.mpr ⟨hminK.isContinuousCGF, fun ψ₁ ψ₂ hψ₁ hψ₂ hmid ↦ ?_⟩
  have hmin₁ : IsMinimalCCGF S ψ₁ := isMinimalCCGF_of_midpoint_left hminK hψ₁ hψ₂ hmid
  have hmin₂ : IsMinimalCCGF S ψ₂ :=
    isMinimalCCGF_of_midpoint_left hminK hψ₂ hψ₁ fun x ↦ by linarith [hmid x]
  have hc₁ : IsCutIneq (continuousFeasibleSet S R) (fun q ↦ ψ₁ (R q)) :=
    isCutIneq_iff.mpr fun s hs ↦ by
      simpa [dotProduct] using isContinuousCGF_iff.mp hψ₁ (k + h) R s hs
  have hc₂ : IsCutIneq (continuousFeasibleSet S R) (fun q ↦ ψ₂ (R q)) :=
    isCutIneq_iff.mpr fun s hs ↦ by
      simpa [dotProduct] using isContinuousCGF_iff.mp hψ₂ (k + h) R s hs
  have hc_eq : (fun q ↦ ψ₁ (R q)) = (fun q ↦ ψ₂ (R q)) :=
    (isExtremeCutIneq_iff.mp hext).2 _ _ hc₁ hc₂ fun q ↦ by rw [← hgR q]; exact hmid (R q)
  have hψ₁_r : ∀ i : Fin k, ψ₁ (r i) = 1 := fun i ↦ by
    have h12 : ψ₁ (r i) = ψ₂ (r i) := by simpa [R] using congrFun hc_eq (Fin.castAdd h i)
    have hm := hmid (r i); rw [hgr i] at hm; linarith
  have hψ₁_L : ∀ v ∈ L, ψ₁ v = 0 := fun v hvL ↦ by
    have hg0 : gauge K v = 0 := (gauge_eq_zero_iff_mem_linealitySubmodule hmax h0).mpr hvL
    have h1 := nonneg_of_isMinimalCCGF_affineLattice hmin₁ v
    have h2 := nonneg_of_isMinimalCCGF_affineLattice hmin₂ v
    linarith [hmid v]
  have hψ₁_le : ∀ x, ψ₁ x ≤ gauge K x := fun x ↦ by
    obtain ⟨p, v, hpO, hvL, rfl⟩ := sub_decompose_orthogonal_lineality' K x
    obtain ⟨lam, hlam_nn, hlam_eq, hlam_sum⟩ :=
      exists_orthogonal_conic_rep_gauge_eq hmax h0 hr_hull hpO
    have hsub₁ := isSublinear_of_isMinimalCCGF hmin₁
    calc ψ₁ (p + v) ≤ ψ₁ p + ψ₁ v := hsub₁.subadditive p v
      _ = ψ₁ p := by rw [hψ₁_L v hvL, add_zero]
      _ = ψ₁ (∑ i, lam i • r i) := by rw [hlam_eq]
      _ ≤ ∑ i, lam i * ψ₁ (r i) := sum_smul_sublinear_le' hsub₁ lam hlam_nn r
      _ = ∑ i, lam i := Finset.sum_congr rfl fun i _ ↦ by rw [hψ₁_r i, mul_one]
      _ = gauge K p := hlam_sum
      _ = gauge K (p + v) := (gauge_add_of_mem_linealitySubmodule hmax.convex h0 hvL p).symm
  have hψ₁_eq : ψ₁ = gauge K := (isMinimalCCGF_iff.mp hminK).2 ψ₁ hψ₁ hψ₁_le
  funext x; linarith [congrFun hψ₁_eq x, hmid x]

/-- **General BCCZ corner-ray extremality equivalence**: for a maximal `(affineLattice b)`-free
convex set `K ⊆ (Fin n → ℝ)` with `0 ∈ interior K`, any finite family `r : Fin k → Fin n → ℝ` of
boundary points whose convex hull equals the orthogonal slice `K ∩ (linealitySubmodule K)⊥`, and
any rational spanning family `l : Fin h → Fin n → ℝ` of `linealitySubmodule K`, `gauge K` is an
extreme CCGF for `affineLattice b` iff `∑ i, s i ≥ 1` is an extreme cut inequality on
`convexHull ℝ (continuousFeasibleSet (affineLattice b) (Fin.append r l))`. -/
theorem isExtremeCCGF_gauge_iff_isExtremeCutIneq_cornerRays {n k h : ℕ}
    {b : Fin n → ℝ} {K : Set (Fin n → ℝ)}
    (hmax : IsMaximalLatticeFreeConvex (affineLattice b) K)
    (h0 : (0 : Fin n → ℝ) ∈ interior K)
    {r : Fin k → Fin n → ℝ} {l : Fin h → Fin n → ℝ}
    (hr_hull : convexHull ℝ (Set.range r) =
      K ∩ (dotOrthogonal (linealitySubmodule K) : Set (Fin n → ℝ)))
    (hr_bdry : ∀ i : Fin k, r i ∉ interior K)
    (hl_span : Submodule.span ℝ (Set.range l) = linealitySubmodule K)
    (hl_int : ∀ j : Fin h, ∃ (m : ℕ) (z : Fin n → ℤ), 0 < m ∧ (m : ℝ) • l j = intCastVec z) :
    IsExtremeCCGF (affineLattice b) (gauge K) ↔
      IsExtremeCutIneq
        (convexHull ℝ (continuousFeasibleSet (affineLattice b) (Fin.append r l)))
        (Fin.append (fun _ : Fin k ↦ (1 : ℝ)) (fun _ : Fin h ↦ (0 : ℝ))) := by
  rw [isExtremeCutIneq_convexHull_iff]
  exact ⟨isExtremeCutIneq_cornerRays_of_isExtremeCCGF_gauge hmax h0 hr_hull hr_bdry hl_span hl_int,
    isExtremeCCGF_gauge_of_isExtremeCutIneq_cornerRays hmax h0 hr_hull hr_bdry hl_span⟩

/-- **BCCZ Corner-Ray Extremality Theorem**: for a maximal `(affineLattice b)`-free convex set
`K ⊆ (Fin n → ℝ)` with `0 ∈ interior K`, `r : Fin k → Fin n → ℝ` enumerating the extreme points of
`K ∩ (linealitySubmodule K)⊥`, and `l : Fin h → Fin n → ℝ` a rational spanning family (in
particular, a rational basis) of `linealitySubmodule K`, `gauge K` is an extreme continuous CGF for
`affineLattice b` if and only if `∑ i, s i ≥ 1` is an extreme cut inequality on
`convexHull ℝ (continuousFeasibleSet (affineLattice b) (Fin.append r l))`. -/
theorem isExtremeCCGF_gauge_iff_extremePoints_and_rationalBasis {n k h : ℕ}
    {b : Fin n → ℝ} {K : Set (Fin n → ℝ)}
    (hmax : IsMaximalLatticeFreeConvex (affineLattice b) K)
    (h0 : (0 : Fin n → ℝ) ∈ interior K)
    {r : Fin k → Fin n → ℝ} {l : Fin h → Fin n → ℝ}
    (hr : Set.range r =
      (K ∩ (dotOrthogonal (linealitySubmodule K) : Set (Fin n → ℝ))).extremePoints ℝ)
    (hl_span : Submodule.span ℝ (Set.range l) = linealitySubmodule K)
    (hl_rat : ∀ j : Fin h, ∃ q : Fin n → ℚ, l j = fun i ↦ (q i : ℝ)) :
    IsExtremeCCGF (affineLattice b) (gauge K) ↔
      IsExtremeCutIneq
        (convexHull ℝ (continuousFeasibleSet (affineLattice b) (Fin.append r l)))
        (Fin.append (fun _ : Fin k ↦ (1 : ℝ)) (fun _ : Fin h ↦ (0 : ℝ))) := by
  have hpoly_P := isPolytope_orthogonalSlice_of_maximalLatticeFree hmax ⟨0, h0⟩
  have hr_hull : convexHull ℝ (Set.range r) =
      K ∩ (dotOrthogonal (linealitySubmodule K) : Set (Fin n → ℝ)) := by
    rw [hr, ← hpoly_P.convexHull_extremePoints]
  exact isExtremeCCGF_gauge_iff_isExtremeCutIneq_cornerRays hmax h0 hr_hull
    (fun i ↦ notMem_interior_of_mem_extremePoints_orthogonalSlice hmax.isLatticeFreeOn
      (hr ▸ ⟨i, rfl⟩))
    hl_span (fun j ↦ rat_vec_exists_nat_smul_intCastVec (hl_rat j))

/-- Signed-basis form of the BCCZ corner-ray extremality theorem using the explicit ray family
`Fin.append r (Fin.append l (-l))` of slice extreme points and signed rational basis directions
`± l_j` of `linealitySubmodule K`. -/
theorem isExtremeCCGF_gauge_iff_extremePoints_and_signedBasis {n k h : ℕ}
    {b : Fin n → ℝ} {K : Set (Fin n → ℝ)}
    (hmax : IsMaximalLatticeFreeConvex (affineLattice b) K)
    (h0 : (0 : Fin n → ℝ) ∈ interior K)
    {r : Fin k → Fin n → ℝ} {l : Fin h → Fin n → ℝ}
    (hr : Set.range r =
      (K ∩ (dotOrthogonal (linealitySubmodule K) : Set (Fin n → ℝ))).extremePoints ℝ)
    (hl_span : Submodule.span ℝ (Set.range l) = linealitySubmodule K)
    (hl_rat : ∀ j : Fin h, ∃ q : Fin n → ℚ, l j = fun i ↦ (q i : ℝ)) :
    IsExtremeCCGF (affineLattice b) (gauge K) ↔
      IsExtremeCutIneq
        (convexHull ℝ
          (continuousFeasibleSet (affineLattice b) (Fin.append r (Fin.append l (fun j ↦ -l j)))))
        (Fin.append (fun _ : Fin k ↦ (1 : ℝ)) (fun _ : Fin (h + h) ↦ (0 : ℝ))) := by
  have hspan_pm : Submodule.span ℝ (Set.range (Fin.append l (fun j ↦ -l j))) =
      linealitySubmodule K := by
    refine le_antisymm (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨q, rfl⟩
      refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) q
      · rw [Fin.append_left]
        exact hl_span ▸ Submodule.subset_span ⟨j, rfl⟩
      · rw [Fin.append_right]
        exact (linealitySubmodule K).neg_mem (hl_span ▸ Submodule.subset_span ⟨j, rfl⟩)
    · rw [← hl_span]
      refine Submodule.span_mono ?_
      rintro _ ⟨j, rfl⟩; exact ⟨Fin.castAdd h j, by simp⟩
  have hrat_pm : ∀ q : Fin (h + h), ∃ u : Fin n → ℚ,
      Fin.append l (fun j ↦ -l j) q = fun i ↦ (u i : ℝ) :=
    Fin.addCases (fun j ↦ by rw [Fin.append_left]; exact hl_rat j) fun j ↦ by
      obtain ⟨u, hu⟩ := hl_rat j
      refine ⟨fun i ↦ -u i, ?_⟩
      rw [Fin.append_right, hu]; ext i; simp
  exact isExtremeCCGF_gauge_iff_extremePoints_and_rationalBasis hmax h0 hr hspan_pm hrat_pm

/-- **Bounded / polytope specialization of BCCZ corner-ray extremality**: for a bounded maximal
`(affineLattice b)`-free convex set `K ⊆ (Fin n → ℝ)` with `0 ∈ interior K` and
`r : Fin k → Fin n → ℝ` enumerating `K.extremePoints ℝ`, `gauge K` is an extreme CCGF for
`affineLattice b` iff `∑ i, s i ≥ 1` is an extreme cut inequality on
`convexHull ℝ (continuousFeasibleSet (affineLattice b) r)`. -/
theorem isExtremeCCGF_gauge_iff_isExtremeCutIneq_of_isBounded {n k : ℕ}
    {b : Fin n → ℝ} {K : Set (Fin n → ℝ)}
    (hmax : IsMaximalLatticeFreeConvex (affineLattice b) K)
    (h0 : (0 : Fin n → ℝ) ∈ interior K)
    (hbdd : Bornology.IsBounded K)
    {r : Fin k → Fin n → ℝ} (hr : Set.range r = K.extremePoints ℝ) :
    IsExtremeCCGF (affineLattice b) (gauge K) ↔
      IsExtremeCutIneq (convexHull ℝ (continuousFeasibleSet (affineLattice b) r)) (fun _ ↦ 1) := by
  have hL : linealitySubmodule K = ⊥ :=
    linealitySubmodule_eq_bot_of_isBounded hbdd ⟨0, interior_subset h0⟩
  have hslice : K ∩ (dotOrthogonal (linealitySubmodule K) : Set (Fin n → ℝ)) = K := by
    ext x; simp [hL]
  have hr_slice : Set.range r =
      (K ∩ (dotOrthogonal (linealitySubmodule K) : Set (Fin n → ℝ))).extremePoints ℝ := by
    rwa [hslice]
  have hl_span : Submodule.span ℝ (Set.range (Fin.elim0 : Fin 0 → Fin n → ℝ)) =
      linealitySubmodule K := by
    rw [hL, Set.range_eq_empty, Submodule.span_empty]
  have hiff := isExtremeCCGF_gauge_iff_extremePoints_and_rationalBasis hmax h0 hr_slice hl_span
    (fun j ↦ Fin.elim0 j)
  have hr_eq : (Fin.append r (Fin.elim0 : Fin 0 → Fin n → ℝ) : Fin k → Fin n → ℝ) = r :=
    funext fun i ↦ by simp
  have hc_eq : (Fin.append (fun _ : Fin k ↦ (1 : ℝ)) (fun _ : Fin 0 ↦ (0 : ℝ)) : Fin k → ℝ) =
      fun _ ↦ 1 :=
    funext fun i ↦ by
      have h := Fin.append_left (fun _ : Fin k ↦ (1 : ℝ)) (fun _ : Fin 0 ↦ (0 : ℝ)) i
      simpa using h
  change IsExtremeCCGF (affineLattice b) (gauge K) ↔
    IsExtremeCutIneq
      (convexHull ℝ (continuousFeasibleSet (affineLattice b)
        (Fin.append r (Fin.elim0 : Fin 0 → Fin n → ℝ) : Fin k → Fin n → ℝ)))
      (Fin.append (fun _ : Fin k ↦ (1 : ℝ)) (fun _ : Fin 0 ↦ (0 : ℝ)) : Fin k → ℝ) at hiff
  rw [hr_eq, hc_eq] at hiff
  exact hiff

/-- Polytope specialization of `isExtremeCCGF_gauge_iff_isExtremeCutIneq_of_isBounded`. -/
theorem isExtremeCCGF_gauge_iff_isExtremeCutIneq_of_isPolytope {n k : ℕ}
    {b : Fin n → ℝ} {K : Set (Fin n → ℝ)}
    (hpoly : Convex.IsPolytope K)
    (hmax : IsMaximalLatticeFreeConvex (affineLattice b) K)
    (h0 : (0 : Fin n → ℝ) ∈ interior K)
    {r : Fin k → Fin n → ℝ} (hr : Set.range r = K.extremePoints ℝ) :
    IsExtremeCCGF (affineLattice b) (gauge K) ↔
      IsExtremeCutIneq (convexHull ℝ (continuousFeasibleSet (affineLattice b) r)) (fun _ ↦ 1) :=
  isExtremeCCGF_gauge_iff_isExtremeCutIneq_of_isBounded hmax h0 hpoly.isCompact.isBounded hr

/-- **Bounded BCCZ cut-facet equivalence**: for a bounded maximal `(affineLattice b)`-free convex
set `K ⊆ (Fin n → ℝ)` with `0 ∈ interior K` and `r : Fin k → Fin n → ℝ` enumerating
`K.extremePoints ℝ`, `gauge K` is an extreme CCGF for `affineLattice b` if and only if
`∑ i, s i ≥ 1` defines a cut facet of `continuousFeasibleSet (affineLattice b) r`. -/
theorem isExtremeCCGF_gauge_iff_isCutFacet_of_isBounded {n k : ℕ}
    {b : Fin n → ℝ} {K : Set (Fin n → ℝ)}
    (hmax : IsMaximalLatticeFreeConvex (affineLattice b) K)
    (h0 : (0 : Fin n → ℝ) ∈ interior K)
    (hbdd : Bornology.IsBounded K)
    {r : Fin k → Fin n → ℝ} (hr : Set.range r = K.extremePoints ℝ) :
    IsExtremeCCGF (affineLattice b) (gauge K) ↔
      IsCutFacet (continuousFeasibleSet (affineLattice b) r) (fun _ ↦ 1) := by
  rw [isExtremeCCGF_gauge_iff_isExtremeCutIneq_of_isBounded hmax h0 hbdd hr,
    isExtremeCutIneq_convexHull_iff,
    isExtremeCutIneq_continuousFeasibleSet_iff_isCutFacet_of_isBounded hmax h0 hbdd hr]

end CornerRayExtremality

/-! ### 2. Lattice-vertex extremality theorems -/

section LatticeVertexExtremality

/-- **Lattice-vertex extremality for maximal lattice-free convex sets**: if `K ⊆ (Fin n → ℝ)` is a
maximal `(affineLattice b)`-free convex set (bounded or unbounded) with `0 ∈ interior K` and every
extreme point of the orthogonal slice `K ∩ (linealitySubmodule K)⊥` belongs to `affineLattice b`,
then `gauge K` is an extreme continuous CGF for `affineLattice b`. -/
theorem isExtremeCCGF_gauge_of_slice_extremePoints_subset {n : ℕ} {b : Fin n → ℝ}
    {K : Set (Fin n → ℝ)} (hmax : IsMaximalLatticeFreeConvex (affineLattice b) K)
    (h0 : (0 : Fin n → ℝ) ∈ interior K)
    (hverts : (K ∩ (dotOrthogonal (linealitySubmodule K) : Set (Fin n → ℝ))).extremePoints ℝ ⊆
      affineLattice b) :
    IsExtremeCCGF (affineLattice b) (gauge K) := by
  classical
  set P := K ∩ (dotOrthogonal (linealitySubmodule K) : Set (Fin n → ℝ))
  have hpoly_P : Convex.IsPolytope P :=
    isPolytope_orthogonalSlice_of_maximalLatticeFree hmax ⟨0, h0⟩
  have hfin : (P.extremePoints ℝ).Finite := hpoly_P.extremePoints_finite
  let _ := hfin.fintype
  let k : ℕ := Fintype.card (P.extremePoints ℝ)
  let e : Fin k ≃ P.extremePoints ℝ := (Fintype.equivFin (P.extremePoints ℝ)).symm
  let r : Fin k → Fin n → ℝ := fun i ↦ (e i).1
  have hr_range : Set.range r = P.extremePoints ℝ := by
    ext x; simp only [Set.mem_range, r]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
  obtain ⟨l, _, hl_span, hl_int_vec⟩ := exists_rational_basis_linealitySubmodule hmax ⟨0, h0⟩
  have hl_int : ∀ j, ∃ (m : ℕ) (z : Fin n → ℤ), 0 < m ∧ (m : ℝ) • l j = intCastVec z := fun j ↦ by
    obtain ⟨z, hz⟩ := hl_int_vec j
    exact ⟨1, z, zero_lt_one, by simpa using hz.symm⟩
  have hr_hull : convexHull ℝ (Set.range r) = P := by
    rw [hr_range, ← hpoly_P.convexHull_extremePoints]
  rw [isExtremeCCGF_gauge_iff_isExtremeCutIneq_cornerRays hmax h0 hr_hull
      (fun i ↦ notMem_interior_of_mem_extremePoints_orthogonalSlice hmax.isLatticeFreeOn (e i).2)
      hl_span hl_int,
    isExtremeCutIneq_convexHull_iff]
  set S := affineLattice b
  set R := Fin.append r l
  set cK : Fin (k + Module.finrank ℝ (linealitySubmodule K)) → ℝ :=
    Fin.append (fun _ : Fin k ↦ (1 : ℝ)) (fun _ ↦ (0 : ℝ))
  have hminK : IsMinimalCCGF S (gauge K) :=
    isMinimalCCGF_gauge_of_isMaximalLatticeFreeConvex hmax h0
  have hgR : ∀ q, gauge K (R q) = cK q :=
    Fin.addCases
      (fun i ↦ by
        simpa [R, cK] using gauge_eq_one_of_mem_extremePoints_orthogonalSlice hmax h0 (e i).2)
      (fun j ↦ by
        simpa [R, cK] using (gauge_eq_zero_iff_mem_linealitySubmodule hmax h0).mpr
          (hl_span ▸ Submodule.subset_span ⟨j, rfl⟩))
  have hcK_valid : IsCutIneq (continuousFeasibleSet S R) cK := isCutIneq_iff.mpr fun s hs ↦ by
    simpa [dotProduct, hgR] using isContinuousCGF_iff.mp hminK.isContinuousCGF _ R s hs
  have hne : (continuousFeasibleSet S R).Nonempty := by
    obtain ⟨lam, t, hmem⟩ := exists_mem_continuousFeasibleSet_cornerRays_of_mem hmax h0 hr_hull
      hl_span hl_int (self_mem_affineLattice b)
    exact ⟨Fin.append lam t, hmem⟩
  refine isExtremeCutIneq_iff.mpr ⟨hcK_valid, fun c₁ c₂ hc₁ hc₂ hmid ↦ ?_⟩
  funext q
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) q
  · have hunit : Pi.single (Fin.castAdd _ i) (1 : ℝ) ∈ continuousFeasibleSet S R := by
      rw [mem_continuousFeasibleSet_iff]
      refine ⟨fun q' ↦ by by_cases hq : q' = Fin.castAdd _ i <;> simp [hq], ?_⟩
      rw [Finset.sum_eq_single (Fin.castAdd _ i) (fun q' _ hq ↦ by simp [hq]) (by simp)]
      simpa [R] using hverts (e i).2
    have h1 : 1 ≤ c₁ (Fin.castAdd _ i) := by simpa using isCutIneq_iff.mp hc₁ _ hunit
    have h2 : 1 ≤ c₂ (Fin.castAdd _ i) := by simpa using isCutIneq_iff.mp hc₂ _ hunit
    have hm : (1 : ℝ) = (c₁ (Fin.castAdd _ i) + c₂ (Fin.castAdd _ i)) / 2 := by
      simpa [cK] using hmid (Fin.castAdd _ i)
    linarith
  · have h1 := nonneg_lineality_of_isCutIneq hl_int hne hc₁ j
    have h2 := nonneg_lineality_of_isCutIneq hl_int hne hc₂ j
    have hm : (0 : ℝ) = (c₁ (Fin.natAdd k j) + c₂ (Fin.natAdd k j)) / 2 := by
      simpa [cK] using hmid (Fin.natAdd k j)
    linarith

/-- Bounded specialization of `isExtremeCCGF_gauge_of_slice_extremePoints_subset`. -/
theorem isExtremeCCGF_gauge_of_isBounded_extremePoints_subset {n : ℕ} {b : Fin n → ℝ}
    {K : Set (Fin n → ℝ)} (hbdd : Bornology.IsBounded K)
    (hmax : IsMaximalLatticeFreeConvex (affineLattice b) K)
    (h0 : (0 : Fin n → ℝ) ∈ interior K)
    (hverts : K.extremePoints ℝ ⊆ affineLattice b) :
    IsExtremeCCGF (affineLattice b) (gauge K) := by
  have hL : linealitySubmodule K = ⊥ :=
    linealitySubmodule_eq_bot_of_isBounded hbdd ⟨0, interior_subset h0⟩
  have hslice : K ∩ (dotOrthogonal (linealitySubmodule K) : Set (Fin n → ℝ)) = K := by
    ext x; simp [hL]
  exact isExtremeCCGF_gauge_of_slice_extremePoints_subset hmax h0 (hslice.symm ▸ hverts)

/-- **Polytope lattice-vertex extremality**: every maximal `(affineLattice b)`-free polytope
`K ⊆ (Fin n → ℝ)` with `0 ∈ interior K` and `K.extremePoints ℝ ⊆ affineLattice b` induces an
extreme continuous CGF `gauge K` for `affineLattice b`. -/
theorem isExtremeCCGF_gauge_of_isPolytope_extremePoints_subset {n : ℕ} {b : Fin n → ℝ}
    {K : Set (Fin n → ℝ)} (hpoly : Convex.IsPolytope K)
    (hmax : IsMaximalLatticeFreeConvex (affineLattice b) K)
    (h0 : (0 : Fin n → ℝ) ∈ interior K)
    (hverts : K.extremePoints ℝ ⊆ affineLattice b) :
    IsExtremeCCGF (affineLattice b) (gauge K) :=
  isExtremeCCGF_gauge_of_isBounded_extremePoints_subset hpoly.isCompact.isBounded hmax h0 hverts

end LatticeVertexExtremality

/-! ### 3. Nontrivial witnesses and sharpness counterexample on `Fin 2 → ℝ` -/

section Witnesses

private def stripRowsFin2 : Fin 2 → Fin 2 → ℝ :=
  fun i j ↦ if j = 0 then (if i = 0 then -2 else 2) else 0

private lemma stripRowsFin2_irredundant :
    IsIrredundantHalfspaceRep stripRowsFin2 (fun _ ↦ 1) := by
  rw [isIrredundantHalfspaceRep_iff]
  refine ⟨fun i h0 ↦ ?_, ⟨0, fun i ↦ by simp⟩, fun i ↦ ?_⟩
  · fin_cases i <;> (have := congrFun h0 0; norm_num [stripRowsFin2] at this)
  · fin_cases i
    · refine ⟨![-1 / 2, 0], by norm_num [stripRowsFin2, dotProduct, Fin.sum_univ_two],
        fun j hj ↦ ?_⟩
      fin_cases j <;> first | exact absurd rfl hj |
        norm_num [stripRowsFin2, dotProduct, Fin.sum_univ_two]
    · refine ⟨![1 / 2, 0], by norm_num [stripRowsFin2, dotProduct, Fin.sum_univ_two],
        fun j hj ↦ ?_⟩
      fin_cases j <;> first | exact absurd rfl hj |
        norm_num [stripRowsFin2, dotProduct, Fin.sum_univ_two]

private lemma strip_isMaximalLatticeFreeConvex_fin2 :
    IsMaximalLatticeFreeConvex (affineLattice (![1 / 2, 0] : Fin 2 → ℝ))
      (halfspaceInter stripRowsFin2 (fun _ ↦ 1)) := by
  refine isMaximalLatticeFreeConvex_halfspaceInter_of_facet_points stripRowsFin2_irredundant ?_ ?_
  · rw [isLatticeFreeOn_iff, interior_halfspaceInter_eq stripRowsFin2_irredundant.2.1,
      Set.disjoint_left]
    intro x hx hlat
    obtain ⟨z, rfl⟩ := mem_affineLattice_iff.mp hlat
    have h0 := hx 0; have h1 := hx 1
    norm_num [stripRowsFin2, dotProduct, Fin.sum_univ_two] at h0 h1
    have hgt : (-1 : ℤ) < z 0 := by exact_mod_cast (by linarith : (-1 : ℝ) < (z 0 : ℝ))
    have hlt : z 0 < (0 : ℤ) := by exact_mod_cast (by linarith : (z 0 : ℝ) < 0)
    omega
  · intro i; fin_cases i
    · refine ⟨![-1 / 2, 0],
        (mem_intrinsicInterior_halfspaceFacet_iff stripRowsFin2_irredundant 0).mpr
          ⟨by norm_num [stripRowsFin2, dotProduct, Fin.sum_univ_two], fun j hj ↦ ?_⟩,
        mem_affineLattice_iff.mpr ⟨![-1, 0], by ext k; fin_cases k <;> norm_num⟩⟩
      fin_cases j <;> first | exact absurd rfl hj |
        norm_num [stripRowsFin2, dotProduct, Fin.sum_univ_two]
    · refine ⟨![1 / 2, 0],
        (mem_intrinsicInterior_halfspaceFacet_iff stripRowsFin2_irredundant 1).mpr
          ⟨by norm_num [stripRowsFin2, dotProduct, Fin.sum_univ_two], fun j hj ↦ ?_⟩,
        mem_affineLattice_iff.mpr ⟨0, by ext k; fin_cases k <;> norm_num⟩⟩
      fin_cases j <;> first | exact absurd rfl hj |
        norm_num [stripRowsFin2, dotProduct, Fin.sum_univ_two]

/-- Positive witness on `Fin 2 → ℝ`: the centered vertical strip `[-1/2, 1/2] × ℝ` is a maximal
`((1/2, 0) + ℤ²)`-free convex set containing `0` in its interior whose orthogonal slice
`[-1/2, 1/2] × {0}` has all extreme points in `(1/2, 0) + ℤ²`, so `gauge K` is an extreme CCGF. -/
theorem exists_maximalLatticeFree_isExtremeCCGF_gauge_fin_two :
    ∃ (b : Fin 2 → ℝ) (K : Set (Fin 2 → ℝ)),
      IsMaximalLatticeFreeConvex (affineLattice b) K ∧
      (0 : Fin 2 → ℝ) ∈ interior K ∧
      IsExtremeCCGF (affineLattice b) (gauge K) := by
  let b : Fin 2 → ℝ := ![1 / 2, 0]
  set K : Set (Fin 2 → ℝ) := halfspaceInter stripRowsFin2 (fun _ ↦ 1)
  have hmax : IsMaximalLatticeFreeConvex (affineLattice b) K :=
    strip_isMaximalLatticeFreeConvex_fin2
  have h0 : (0 : Fin 2 → ℝ) ∈ interior K := zero_mem_interior_halfspaceInter_one stripRowsFin2
  refine ⟨b, K, hmax, h0, isExtremeCCGF_gauge_of_slice_extremePoints_subset hmax h0 ?_⟩
  intro x hx
  have hL : (![0, 1] : Fin 2 → ℝ) ∈ linealitySubmodule K := by
    change (![0, 1] : Fin 2 → ℝ) ∈ (linealitySubmodule K : Set (Fin 2 → ℝ))
    rw [linealitySubmodule_halfspaceInter stripRowsFin2_irredundant.nonempty]
    intro i; fin_cases i <;> norm_num [stripRowsFin2, dotProduct, Fin.sum_univ_two]
  have hx1 : x 1 = 0 := by
    have hdot := mem_dotOrthogonal_iff.mp hx.1.2 ![0, 1] hL
    simpa [dotProduct, Fin.sum_univ_two] using hdot
  have hx0_lo : -1 / 2 ≤ x 0 := by
    have h := mem_halfspaceInter_iff.mp hx.1.1 0
    norm_num [stripRowsFin2, dotProduct, Fin.sum_univ_two] at h; linarith
  have hx0_hi : x 0 ≤ 1 / 2 := by
    have h := mem_halfspaceInter_iff.mp hx.1.1 1
    norm_num [stripRowsFin2, dotProduct, Fin.sum_univ_two] at h; linarith
  have hnot_int := notMem_interior_of_mem_extremePoints_orthogonalSlice hmax.isLatticeFreeOn hx
  rw [interior_halfspaceInter_eq stripRowsFin2_irredundant.2.1] at hnot_int
  simp only [mem_ofPred_eq, not_forall, not_lt] at hnot_int
  obtain ⟨i, hi⟩ := hnot_int
  fin_cases i
  · norm_num [stripRowsFin2, dotProduct, Fin.sum_univ_two] at hi
    have hx0 : x 0 = -1 / 2 := by linarith
    exact mem_affineLattice_iff.mpr ⟨![-1, 0], by
      ext j; fin_cases j <;> simp [b, hx0, hx1]; norm_num⟩
  · norm_num [stripRowsFin2, dotProduct, Fin.sum_univ_two] at hi
    have hx0 : x 0 = 1 / 2 := by linarith
    exact mem_affineLattice_iff.mpr ⟨0, by ext j; fin_cases j <;> simp [b, hx0, hx1]⟩

/-- Sharpness counterexample on `Fin 2 → ℝ` (Erratum 7): for `b = (1/2, 1/2)`, the centered square
`K = [-1/2, 1/2]²` is a full-dimensional `(b + ℤ²)`-free polytope with `0 ∈ interior K` and
nonempty extreme-point set `K.extremePoints ℝ ⊆ b + ℤ²`, yet `K` is not maximal and `gauge K` is
neither minimal nor extreme. -/
theorem exists_isPolytope_extremePoints_subset_not_isExtremeCCGF_fin_two :
    ∃ (b : Fin 2 → ℝ) (K : Set (Fin 2 → ℝ)),
      Convex.IsPolytope K ∧
      (0 : Fin 2 → ℝ) ∈ interior K ∧
      IsLatticeFreeOn (affineLattice b) K ∧
      (K.extremePoints ℝ).Nonempty ∧
      K.extremePoints ℝ ⊆ affineLattice b ∧
      ¬ IsMinimalCCGF (affineLattice b) (gauge K) ∧
      ¬ IsExtremeCCGF (affineLattice b) (gauge K) := by
  let b : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let a : Fin 4 → Fin 2 → ℝ := ![![-2, 0], ![2, 0], ![0, -2], ![0, 2]]
  set K : Set (Fin 2 → ℝ) := halfspaceInter a (fun _ ↦ 1)
  have hK_iff : ∀ x : Fin 2 → ℝ, x ∈ K ↔ |x 0| ≤ 1 / 2 ∧ |x 1| ≤ 1 / 2 := fun x ↦ by
    rw [mem_halfspaceInter_iff, abs_le, abs_le]
    constructor
    · intro h
      have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
      norm_num [a, dotProduct, Fin.sum_univ_two] at h0 h1 h2 h3
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · rintro ⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩⟩ i
      fin_cases i <;> (norm_num [a, dotProduct, Fin.sum_univ_two]; linarith)
  have h0 : (0 : Fin 2 → ℝ) ∈ interior K := zero_mem_interior_halfspaceInter_one a
  have hK_bdd : Bornology.IsBounded K :=
    Metric.isBounded_iff_subset_closedBall (c := (0 : Fin 2 → ℝ)).mpr ⟨1 / 2, fun x hx ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun j ↦ by
        rw [Real.norm_eq_abs]; fin_cases j <;> [exact (hK_iff x).mp hx |>.1;
          exact (hK_iff x).mp hx |>.2]⟩
  have hpoly : Convex.IsPolytope K :=
    (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp
      ⟨⟨0, interior_subset h0⟩,
        Metric.isCompact_of_isClosed_isBounded (isClosed_halfspaceInter a _) hK_bdd,
        isConvexPolyhedron_halfspaceInter a _⟩).2
  set S_strip : Set (Fin 2 → ℝ) := halfspaceInter stripRowsFin2 (fun _ ↦ 1)
  have hstrip_lf : IsLatticeFreeOn (affineLattice b) S_strip := by
    rw [isLatticeFreeOn_iff, interior_halfspaceInter_eq stripRowsFin2_irredundant.2.1,
      Set.disjoint_left]
    intro x hx hlat
    obtain ⟨z, rfl⟩ := mem_affineLattice_iff.mp hlat
    have h0' := hx 0; have h1' := hx 1
    norm_num [stripRowsFin2, b, dotProduct, Fin.sum_univ_two] at h0' h1'
    have hgt : (-1 : ℤ) < z 0 := by exact_mod_cast (by linarith : (-1 : ℝ) < (z 0 : ℝ))
    have hlt : z 0 < (0 : ℤ) := by exact_mod_cast (by linarith : (z 0 : ℝ) < 0)
    omega
  have hsub : K ⊆ S_strip := fun x hx ↦ mem_halfspaceInter_iff.mpr fun i ↦ by
    have h := (hK_iff x).mp hx
    obtain ⟨h0a, h0b⟩ := abs_le.mp h.1
    fin_cases i <;>
      [norm_num [stripRowsFin2, dotProduct, Fin.sum_univ_two];
       norm_num [stripRowsFin2, dotProduct, Fin.sum_univ_two]] <;> linarith
  have hlf : IsLatticeFreeOn (affineLattice b) K := hstrip_lf.mono_set hsub
  have hne_ext : (K.extremePoints ℝ).Nonempty := by
    refine ⟨![1 / 2, 1 / 2], mem_extremePoints_iff_left.mpr ⟨(hK_iff _).mpr (by norm_num),
      fun x hx y hy ⟨c₁, c₂, hc₁, hc₂, hc12, hcomb⟩ ↦ ?_⟩⟩
    have hx' := (hK_iff x).mp hx; have hy' := (hK_iff y).mp hy
    obtain ⟨_, hx0b⟩ := abs_le.mp hx'.1; obtain ⟨_, hx1b⟩ := abs_le.mp hx'.2
    obtain ⟨_, hy0b⟩ := abs_le.mp hy'.1; obtain ⟨_, hy1b⟩ := abs_le.mp hy'.2
    have h0c := congrFun hcomb 0; have h1c := congrFun hcomb 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h0c h1c
    ext j; fin_cases j <;> simp <;> nlinarith
  have hverts : K.extremePoints ℝ ⊆ affineLattice b := fun x hx ↦ by
    have hxK := (hK_iff x).mp hx.1
    have hcoord : ∀ j : Fin 2, |x j| = 1 / 2 := fun j ↦ by
      by_contra hne
      have hlt : |x j| < 1 / 2 :=
        lt_of_le_of_ne (by fin_cases j <;> [exact hxK.1; exact hxK.2]) hne
      let ε : ℝ := (1 / 2 - |x j|) / 2
      have hε : 0 < ε := by dsimp only [ε]; linarith
      have hε_sum : |x j| + |ε| ≤ 1 / 2 := by rw [abs_of_pos hε]; dsimp only [ε]; linarith
      let e : Fin 2 → ℝ := Pi.single j ε
      have hp : x + e ∈ K := (hK_iff _).mpr <| by
        fin_cases j
        · exact ⟨(abs_add_le (x 0) ε).trans (by simpa using hε_sum), by simpa [e] using hxK.2⟩
        · exact ⟨by simpa [e] using hxK.1, (abs_add_le (x 1) ε).trans (by simpa using hε_sum)⟩
      have hm : x - e ∈ K := (hK_iff _).mpr <| by
        fin_cases j
        · exact ⟨(abs_sub (x 0) ε).trans (by simpa using hε_sum), by simpa [e] using hxK.2⟩
        · exact ⟨by simpa [e] using hxK.1, (abs_sub (x 1) ε).trans (by simpa using hε_sum)⟩
      have hseg : x ∈ openSegment ℝ (x + e) (x - e) :=
        ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
          ext k; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring⟩
      have heq := (mem_extremePoints_iff_left.mp hx).2 (x + e) hp (x - e) hm hseg
      have hj := congrFun heq j
      simp only [Pi.add_apply, e, Pi.single_eq_same] at hj; linarith
    have h0abs := hcoord 0; have h1abs := hcoord 1
    rw [abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h0abs h1abs
    rcases h0abs with h0v | h0v <;> rcases h1abs with h1v | h1v
    · exact mem_affineLattice_iff.mpr ⟨0, by ext j; fin_cases j <;> simp [b, h0v, h1v]⟩
    · exact mem_affineLattice_iff.mpr ⟨![0, -1], by
        ext j; fin_cases j <;> simp [b, h0v, h1v]; norm_num⟩
    · exact mem_affineLattice_iff.mpr ⟨![-1, 0], by
        ext j; fin_cases j <;> simp [b, h0v, h1v]; norm_num⟩
    · exact mem_affineLattice_iff.mpr ⟨![-1, -1], by
        ext j; fin_cases j <;> simp [b, h0v, h1v] <;> norm_num⟩
  have hnot_min : ¬ IsMinimalCCGF (affineLattice b) (gauge K) := fun hmin ↦ by
    have hcgf_s : IsContinuousCGF (affineLattice b) (gauge S_strip) :=
      (isContinuousCGF_gauge_iff (convex_halfspaceInter stripRowsFin2 _)
        (zero_mem_interior_halfspaceInter_one stripRowsFin2)).mpr (isLatticeFreeOn_iff.mp hstrip_lf)
    have hle : ∀ r, gauge S_strip r ≤ gauge K r :=
      gauge_mono (absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp h0)) hsub
    have heq : gauge S_strip = gauge K := (isMinimalCCGF_iff.mp hmin).2 _ hcgf_s hle
    have hval := congrFun heq ![0, 1]
    have hs0 : gauge S_strip ![0, 1] = 0 := by
      rw [gauge_halfspaceInter_one_eq_max_sup' stripRowsFin2 Finset.univ_nonempty]
      have hsup : Finset.univ.sup' (Finset.univ_nonempty : (Finset.univ : Finset (Fin 2)).Nonempty)
          (fun i ↦ stripRowsFin2 i ⬝ᵥ (![0, 1] : Fin 2 → ℝ)) = 0 := by
        refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
        · fin_cases i <;> norm_num [stripRowsFin2, dotProduct, Fin.sum_univ_two]
        · exact (show (0 : ℝ) ≤ stripRowsFin2 0 ⬝ᵥ (![0, 1] : Fin 2 → ℝ) by
            norm_num [stripRowsFin2, dotProduct, Fin.sum_univ_two]).trans
            (Finset.le_sup' (fun i : Fin 2 ↦ stripRowsFin2 i ⬝ᵥ (![0, 1] : Fin 2 → ℝ))
              (Finset.mem_univ (0 : Fin 2)))
      rw [hsup, max_self]
    have hk2 : gauge K ![0, 1] = 2 := by
      rw [gauge_halfspaceInter_one_eq_max_sup' a Finset.univ_nonempty]
      have hsup : Finset.univ.sup' (Finset.univ_nonempty : (Finset.univ : Finset (Fin 4)).Nonempty)
          (fun i ↦ a i ⬝ᵥ (![0, 1] : Fin 2 → ℝ)) = 2 := by
        refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
        · fin_cases i <;> norm_num [a, dotProduct, Fin.sum_univ_two]
        · exact (show (2 : ℝ) ≤ a 3 ⬝ᵥ (![0, 1] : Fin 2 → ℝ) by
            norm_num [a, dotProduct, Fin.sum_univ_two]).trans
            (Finset.le_sup' (fun i : Fin 4 ↦ a i ⬝ᵥ (![0, 1] : Fin 2 → ℝ))
              (Finset.mem_univ (3 : Fin 4)))
      rw [hsup]; norm_num
    linarith
  exact ⟨b, K, hpoly, h0, hlf, hne_ext, hverts, hnot_min, fun hext ↦ hnot_min hext.isMinimalCCGF⟩

end Witnesses

end Optimization.LatticeFree
