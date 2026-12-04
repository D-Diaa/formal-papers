module

public import PaperLib.Combinatorics.SpectralGraph.GroundedLaplacian.Defs

/-!
# Collatz–Wielandt and Spectral-Gap Eigenvector Enclosure

This module establishes:

1. **Collatz–Wielandt enclosure**: lower and upper bounds on
   `PaperLib.SimpleGraph.groundedFiedlerValue` from
   `(PaperLib.SimpleGraph.groundedLaplacian G d *ᵥ w) v / w v` for any entrywise positive
   vector `w`.
2. **Spectral-gap eigenvector enclosure**:
   `PaperLib.Matrix.IsHermitian.dotProduct_sub_eigenvector_sq_le_of_gap` and
   `PaperLib.Matrix.IsHermitian.abs_sub_eigenvector_le_of_gap` bounding `‖w - v₁‖₂²` and
   `‖w - v₁‖_∞` by `√2 ‖(M - μ I) w‖₂ / (λ₂ - μ)`.
3. **Witnesses and sharpness**: explicit evaluation on `⊤ : SimpleGraph (Fin 2)` with `S = {0}`
   (`λ₁ = (3 - √5)/2 ∈ (0, 1/2]`, `λ₂ = (3 + √5)/2 > 2`) alongside sharpness witnesses
   `PaperLib.SimpleGraph.groundedFiedlerValue_empty_fin_two` and
   `PaperLib.SimpleGraph.groundedFiedlerValue_bot_fin_two`.

## Main results

- `PaperLib.SimpleGraph.inf'_div_le_groundedFiedlerValue`,
  `PaperLib.SimpleGraph.groundedFiedlerValue_le_sup'_div`
- `PaperLib.Matrix.IsHermitian.dotProduct_sub_eigenvector_sq_le_of_gap`,
  `PaperLib.Matrix.IsHermitian.abs_sub_eigenvector_le_of_gap`
- `PaperLib.SimpleGraph.groundedFiedlerValue_top_fin_two_singleton`,
  `PaperLib.SimpleGraph.eigenvaluesInc_one_top_fin_two_singleton`,
  `PaperLib.SimpleGraph.groundedFiedlerValue_top_fin_two_singleton_bounds`,
  `PaperLib.SimpleGraph.groundedFiedlerValue_empty_fin_two`,
  `PaperLib.SimpleGraph.groundedFiedlerValue_bot_fin_two`

## References

- Abraham Berman and Robert J. Plemmons, *Nonnegative Matrices in the Mathematical Sciences*,
  Academic Press, 1979. DOI: 10.1016/c2013-0-10361-3.
- Roger A. Horn and Charles R. Johnson, *Matrix Analysis*, Cambridge University Press, 1985.
  DOI: 10.1017/cbo9780511810817.
- Chandler Davis and W. M. Kahan, "The Rotation of Eigenvectors by a Perturbation. III",
  *SIAM Journal on Numerical Analysis* (1970). DOI: 10.1137/0707001.
- Ulla Miekkala, "Graph properties for splitting with grounded Laplacian matrices", *BIT* 33
  (1993), 485–495. DOI: 10.1007/bf01990530.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph
open scoped InnerProductSpace Matrix

/-! ### 1. Collatz–Wielandt Enclosure -/

section CollatzWielandt

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma dotProduct_groundedFiedlerVec_mulVec (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) [Nontrivial V] {d : V → ℝ} (hd : ∀ v, 0 ≤ d v)
    (hd0 : ∃ v₀, 0 < d v₀) (w : V → ℝ) :
    groundedFiedlerVec G d ⬝ᵥ (groundedLaplacian G d *ᵥ w) =
      groundedFiedlerValue G d * (groundedFiedlerVec G d ⬝ᵥ w) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    (isSymm_groundedLaplacian G d).eq, groundedLaplacian_mulVec_groundedFiedlerVec G hG hd hd0,
    smul_dotProduct, smul_eq_mul]

/-- **Collatz–Wielandt lower bound**: for any entrywise strictly positive vector `w : V → ℝ`,
`min_v (L_d(G) w)_v / w_v ≤ λ₁(L_d(G))`. -/
theorem inf'_div_le_groundedFiedlerValue (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) [Nontrivial V] {d : V → ℝ} (hd : ∀ v, 0 ≤ d v) (hd0 : ∃ v₀, 0 < d v₀)
    {w : V → ℝ} (hw : ∀ v, 0 < w v) :
    Finset.univ.inf' Finset.univ_nonempty (fun v ↦ (groundedLaplacian G d *ᵥ w) v / w v) ≤
      groundedFiedlerValue G d := by
  set m : ℝ :=
    Finset.univ.inf' Finset.univ_nonempty (fun v ↦ (groundedLaplacian G d *ᵥ w) v / w v)
  set vF : V → ℝ := groundedFiedlerVec G d
  have hvF_pos : ∀ v, 0 < vF v := groundedFiedlerVec_pos G hG hd hd0
  have hvFw_pos : 0 < vF ⬝ᵥ w :=
    Finset.sum_pos (fun v _ ↦ mul_pos (hvF_pos v) (hw v)) Finset.univ_nonempty
  have hpt : ∀ v, m * (vF v * w v) ≤ vF v * (groundedLaplacian G d *ᵥ w) v := fun v ↦ by
    have hm : m ≤ (groundedLaplacian G d *ᵥ w) v / w v :=
      Finset.inf'_le (fun u ↦ (groundedLaplacian G d *ᵥ w) u / w u) (Finset.mem_univ v)
    have hmw : m * w v ≤ (groundedLaplacian G d *ᵥ w) v := (le_div_iff₀ (hw v)).mp hm
    nlinarith [hvF_pos v]
  have hsum : m * (vF ⬝ᵥ w) ≤ vF ⬝ᵥ (groundedLaplacian G d *ᵥ w) := by
    simpa only [dotProduct, Finset.mul_sum] using Finset.sum_le_sum fun v _ ↦ hpt v
  rw [dotProduct_groundedFiedlerVec_mulVec G hG hd hd0 w] at hsum
  exact le_of_mul_le_mul_right hsum hvFw_pos

/-- **Collatz–Wielandt upper bound**: for any entrywise strictly positive vector `w : V → ℝ`,
`λ₁(L_d(G)) ≤ max_v (L_d(G) w)_v / w_v`. -/
theorem groundedFiedlerValue_le_sup'_div (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) [Nontrivial V] {d : V → ℝ} (hd : ∀ v, 0 ≤ d v) (hd0 : ∃ v₀, 0 < d v₀)
    {w : V → ℝ} (hw : ∀ v, 0 < w v) :
    groundedFiedlerValue G d ≤
      Finset.univ.sup' Finset.univ_nonempty (fun v ↦ (groundedLaplacian G d *ᵥ w) v / w v) := by
  set M : ℝ :=
    Finset.univ.sup' Finset.univ_nonempty (fun v ↦ (groundedLaplacian G d *ᵥ w) v / w v)
  set vF : V → ℝ := groundedFiedlerVec G d
  have hvF_pos : ∀ v, 0 < vF v := groundedFiedlerVec_pos G hG hd hd0
  have hvFw_pos : 0 < vF ⬝ᵥ w :=
    Finset.sum_pos (fun v _ ↦ mul_pos (hvF_pos v) (hw v)) Finset.univ_nonempty
  have hpt : ∀ v, vF v * (groundedLaplacian G d *ᵥ w) v ≤ M * (vF v * w v) := fun v ↦ by
    have hM : (groundedLaplacian G d *ᵥ w) v / w v ≤ M :=
      Finset.le_sup' (fun u ↦ (groundedLaplacian G d *ᵥ w) u / w u) (Finset.mem_univ v)
    have hMw : (groundedLaplacian G d *ᵥ w) v ≤ M * w v := (div_le_iff₀ (hw v)).mp hM
    nlinarith [hvF_pos v]
  have hsum : vF ⬝ᵥ (groundedLaplacian G d *ᵥ w) ≤ M * (vF ⬝ᵥ w) := by
    simpa only [dotProduct, Finset.mul_sum] using Finset.sum_le_sum fun v _ ↦ hpt v
  rw [dotProduct_groundedFiedlerVec_mulVec G hG hd hd0 w] at hsum
  exact le_of_mul_le_mul_right hsum hvFw_pos

end CollatzWielandt

end PaperLib.SimpleGraph

/-! ### 2. Spectral-Gap Eigenvector Enclosure -/

namespace PaperLib.Matrix

open _root_.Matrix
open scoped InnerProductSpace _root_.Matrix

section EigenvectorEnclosure

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
private lemma bddBelow_minMaxSet_gl {M : _root_.Matrix V V ℝ} (hM : M.IsHermitian) {k : ℕ}
    (hk : 1 ≤ k) :
    BddBelow {r : ℝ | ∃ F : Submodule ℝ (V → ℝ),
      Module.finrank ℝ F = k ∧ subspaceSupNonZero (rayleighQuotient M) F = r} := by
  obtain ⟨m, hm⟩ := hM.bddBelow_rayleighQuotient ⊤
  refine ⟨m, fun _ ⟨F, hFk, hr⟩ ↦ hr ▸ ?_⟩
  have hFne : F ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hFk; omega
  obtain ⟨v, hvF, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hFne
  rw [subspaceSupNonZero_def]
  exact (hm ⟨v, trivial, hv0, rfl⟩).trans
    (le_csSup (hM.bddAbove_rayleighQuotient F) ⟨v, hvF, hv0, rfl⟩)

omit [DecidableEq V] in
private lemma dotProduct_self_pos_mat {x : V → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ x := by
  refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _) fun h ↦
    hx (funext fun i ↦ mul_self_eq_zero.mp ?_)
  exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ mul_self_nonneg _).mp
    h.symm i (Finset.mem_univ i)

/-- **Spectral-gap Euclidean eigenvector enclosure**: for a real symmetric matrix `M` on `V`
(`|V| ≥ 2`), unit eigenvector `v₁` for `λ₁`, unit vector `w` with `v₁ ⬝ᵥ w ≥ 0`, and `μ < λ₂`,
`(w - v₁) ⬝ᵥ (w - v₁) ≤ 2 * ‖(M - μ • 1) *ᵥ w‖₂² / (λ₂ - μ)²`. -/
theorem IsHermitian.dotProduct_sub_eigenvector_sq_le_of_gap [Nontrivial V]
    {M : _root_.Matrix V V ℝ} (hM : M.IsHermitian) {v₁ w : V → ℝ}
    (hv₁_norm : v₁ ⬝ᵥ v₁ = 1)
    (hv₁_eig : M *ᵥ v₁ = hM.eigenvaluesInc ⟨0, Fintype.card_pos⟩ • v₁)
    (hw_norm : w ⬝ᵥ w = 1) (hv₁w : 0 ≤ v₁ ⬝ᵥ w) {μ : ℝ}
    (hμ : μ < hM.eigenvaluesInc ⟨1, Fintype.one_lt_card⟩) :
    (w - v₁) ⬝ᵥ (w - v₁) ≤
      2 * (((M - μ • 1) *ᵥ w) ⬝ᵥ ((M - μ • 1) *ᵥ w)) /
        (hM.eigenvaluesInc ⟨1, Fintype.one_lt_card⟩ - μ) ^ 2 := by
  set lam₁ : ℝ := hM.eigenvaluesInc ⟨0, Fintype.card_pos⟩
  set lam₂ : ℝ := hM.eigenvaluesInc ⟨1, Fintype.one_lt_card⟩
  set c₁ : ℝ := v₁ ⬝ᵥ w
  set z : V → ℝ := w - c₁ • v₁
  have hz_orth : v₁ ⬝ᵥ z = 0 := by
    simp only [z, dotProduct_sub, dotProduct_smul, smul_eq_mul, hv₁_norm, mul_one, c₁, sub_self]
  have hw_split : w = c₁ • v₁ + z := by simp [z]
  have hw_norm_split : c₁ ^ 2 + z ⬝ᵥ z = 1 := by
    calc c₁ ^ 2 + z ⬝ᵥ z
        = (c₁ • v₁ + z) ⬝ᵥ (c₁ • v₁ + z) := by
          simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
            smul_eq_mul, hv₁_norm, hz_orth, dotProduct_comm z v₁]
          ring
      _ = w ⬝ᵥ w := by rw [← hw_split]
      _ = 1 := hw_norm
  have hc₁_le : c₁ ≤ 1 := by
    have hzz : 0 ≤ z ⬝ᵥ z := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    nlinarith
  have hdiff_le : (w - v₁) ⬝ᵥ (w - v₁) ≤ 2 * (z ⬝ᵥ z) := by
    have hexp : (w - v₁) ⬝ᵥ (w - v₁) = (1 - c₁) ^ 2 + z ⬝ᵥ z := by
      have hwv : w - v₁ = (c₁ - 1) • v₁ + z := by rw [hw_split]; ext i; simp; ring
      rw [hwv]
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        hv₁_norm, hz_orth, dotProduct_comm z v₁]
      ring
    have hc_sq : (1 - c₁) ^ 2 ≤ 1 - c₁ ^ 2 := by nlinarith [hv₁w, hc₁_le]
    nlinarith
  set A : _root_.Matrix V V ℝ := M - μ • 1
  have hsym : ∀ x y : V → ℝ, x ⬝ᵥ (M *ᵥ y) = (M *ᵥ x) ⬝ᵥ y := fun x y ↦ by
    rw [dotProduct_mulVec, ← mulVec_transpose, show Mᵀ = M from hM.eq]
  have hAv₁ : A *ᵥ v₁ = (lam₁ - μ) • v₁ := by
    rw [sub_mulVec, smul_mulVec, one_mulVec, hv₁_eig, sub_smul]
  have hAz_orth : v₁ ⬝ᵥ (A *ᵥ z) = 0 := by
    calc v₁ ⬝ᵥ (A *ᵥ z) = v₁ ⬝ᵥ (M *ᵥ z) - μ * (v₁ ⬝ᵥ z) := by
          rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      _ = (M *ᵥ v₁) ⬝ᵥ z - μ * (v₁ ⬝ᵥ z) := by rw [hsym]
      _ = 0 := by rw [hv₁_eig, smul_dotProduct, smul_eq_mul, hz_orth]; ring
  have hAw_norm : (A *ᵥ w) ⬝ᵥ (A *ᵥ w) = c₁ ^ 2 * (lam₁ - μ) ^ 2 + (A *ᵥ z) ⬝ᵥ (A *ᵥ z) := by
    conv_lhs => rw [hw_split, mulVec_add, mulVec_smul, hAv₁]
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hv₁_norm, hAz_orth, dotProduct_comm (A *ᵥ z) v₁]
    ring
  have hgap_z : (lam₂ - μ) ^ 2 * (z ⬝ᵥ z) ≤ (A *ᵥ z) ⬝ᵥ (A *ᵥ z) := by
    by_cases hz0 : z = 0
    · simp [hz0]
    have hz_pos : 0 < z ⬝ᵥ z := dotProduct_self_pos_mat hz0
    have hlam₂_le_ray : lam₂ ≤ rayleighQuotient M z := by
      let F : Submodule ℝ (V → ℝ) := Submodule.span ℝ ({v₁, z} : Set (V → ℝ))
      have hlin : LinearIndependent ℝ ![v₁, z] := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have h0 : g 0 • v₁ + g 1 • z = 0 := by simpa [Fin.sum_univ_two] using hg
        have hg0 : g 0 = 0 := by
          have hdot := congrArg (v₁ ⬝ᵥ ·) h0
          simpa [dotProduct_add, dotProduct_smul, smul_eq_mul, hv₁_norm, hz_orth] using hdot
        have hg1 : g 1 = 0 := by
          have hdot := congrArg (z ⬝ᵥ ·) h0
          rw [hg0, zero_smul, zero_add, dotProduct_smul, smul_eq_mul, dotProduct_zero] at hdot
          exact (mul_eq_zero.mp hdot).resolve_right hz_pos.ne'
        intro i; fin_cases i <;> [exact hg0; exact hg1]
      have hFdim : Module.finrank ℝ F = 2 := by
        have hrange : Set.range ![v₁, z] = ({v₁, z} : Set (V → ℝ)) := by ext x; simp [or_comm]
        rw [show F = Submodule.span ℝ (Set.range ![v₁, z]) by rw [hrange],
          finrank_span_eq_card hlin, Fintype.card_fin]
      have hlam₂_le : lam₂ ≤ subspaceSupNonZero (rayleighQuotient M) F := by
        rw [show lam₂ = hM.eigenvaluesInc ⟨1, Fintype.one_lt_card⟩ from rfl,
          hM.eigenvaluesInc_eq_minMaxFunctional, minMaxFunctional_def]
        exact csInf_le (bddBelow_minMaxSet_gl hM (by omega)) ⟨F, hFdim, rfl⟩
      refine hlam₂_le.trans ?_
      have hFne : F ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hFdim; omega
      obtain ⟨u₀, hu₀F, hu₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hFne
      rw [subspaceSupNonZero_def]
      refine csSup_le ⟨_, u₀, hu₀F, hu₀0, rfl⟩ fun _ ⟨u, huF, hu0, hrq⟩ ↦ ?_
      rw [← hrq, rayleighQuotient_le_iff hu0]
      obtain ⟨a, b, rfl⟩ : ∃ a b : ℝ, a • v₁ + b • z = u := Submodule.mem_span_pair.mp huF
      have hM_orth : v₁ ⬝ᵥ (M *ᵥ z) = 0 := by
        rw [hsym, hv₁_eig, smul_dotProduct, smul_eq_mul, hz_orth, mul_zero]
      have huMu : (a • v₁ + b • z) ⬝ᵥ (M *ᵥ (a • v₁ + b • z)) =
          lam₁ * a ^ 2 + b ^ 2 * (z ⬝ᵥ (M *ᵥ z)) := by
        simp only [mulVec_add, mulVec_smul, hv₁_eig, add_dotProduct, dotProduct_add,
          smul_dotProduct, dotProduct_smul, smul_eq_mul, hv₁_norm, hM_orth,
          dotProduct_comm z v₁, hz_orth]
        ring
      have huu : (a • v₁ + b • z) ⬝ᵥ (a • v₁ + b • z) = a ^ 2 + b ^ 2 * (z ⬝ᵥ z) := by
        simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
          hv₁_norm, hz_orth, dotProduct_comm z v₁]
        ring
      have hlam₁_le : lam₁ ≤ rayleighQuotient M z :=
        hM.eigenvaluesInc_zero_le_rayleighQuotient hz0
      have hz_eq : z ⬝ᵥ (M *ᵥ z) = rayleighQuotient M z * (z ⬝ᵥ z) := by
        rw [rayleighQuotient_def, div_mul_cancel₀ _ hz_pos.ne']
      rw [huMu, huu, hz_eq]
      nlinarith [sq_nonneg a]
    have hzMz : lam₂ * (z ⬝ᵥ z) ≤ z ⬝ᵥ (M *ᵥ z) := (le_rayleighQuotient_iff hz0).mp hlam₂_le_ray
    have hAz_dot : z ⬝ᵥ (A *ᵥ z) = z ⬝ᵥ (M *ᵥ z) - μ * (z ⬝ᵥ z) := by
      rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    have hgap_dot : (lam₂ - μ) * (z ⬝ᵥ z) ≤ z ⬝ᵥ (A *ᵥ z) := by
      rw [hAz_dot]
      linarith
    have hgap_nonneg : 0 ≤ (lam₂ - μ) * (z ⬝ᵥ z) :=
      mul_nonneg (sub_pos.mpr hμ).le hz_pos.le
    have hsq : ((lam₂ - μ) * (z ⬝ᵥ z)) ^ 2 ≤ (z ⬝ᵥ (A *ᵥ z)) ^ 2 :=
      pow_le_pow_left₀ hgap_nonneg hgap_dot 2
    have hcs : (z ⬝ᵥ (A *ᵥ z)) ^ 2 ≤ (z ⬝ᵥ z) * ((A *ᵥ z) ⬝ᵥ (A *ᵥ z)) := by
      simpa only [dotProduct, sq] using
        Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V) z (A *ᵥ z)
    have hmul : (z ⬝ᵥ z) * ((lam₂ - μ) ^ 2 * (z ⬝ᵥ z)) ≤
        (z ⬝ᵥ z) * ((A *ᵥ z) ⬝ᵥ (A *ᵥ z)) := by
      calc (z ⬝ᵥ z) * ((lam₂ - μ) ^ 2 * (z ⬝ᵥ z)) = ((lam₂ - μ) * (z ⬝ᵥ z)) ^ 2 := by ring
        _ ≤ (z ⬝ᵥ (A *ᵥ z)) ^ 2 := hsq
        _ ≤ (z ⬝ᵥ z) * ((A *ᵥ z) ⬝ᵥ (A *ᵥ z)) := hcs
    exact le_of_mul_le_mul_left hmul hz_pos
  have hgap_w : (lam₂ - μ) ^ 2 * (z ⬝ᵥ z) ≤ (A *ᵥ w) ⬝ᵥ (A *ᵥ w) := by
    rw [hAw_norm]
    exact le_add_of_nonneg_of_le (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hgap_z
  have hden_pos : 0 < (lam₂ - μ) ^ 2 := sq_pos_of_pos (sub_pos.mpr hμ)
  have hz_bound : z ⬝ᵥ z ≤ ((A *ᵥ w) ⬝ᵥ (A *ᵥ w)) / (lam₂ - μ) ^ 2 := by
    rwa [le_div_iff₀ hden_pos, mul_comm]
  calc (w - v₁) ⬝ᵥ (w - v₁) ≤ 2 * (z ⬝ᵥ z) := hdiff_le
    _ ≤ 2 * (((A *ᵥ w) ⬝ᵥ (A *ᵥ w)) / (lam₂ - μ) ^ 2) := by linarith
    _ = 2 * ((A *ᵥ w) ⬝ᵥ (A *ᵥ w)) / (lam₂ - μ) ^ 2 := by ring

/-- **Spectral-gap uniform eigenvector enclosure**: under the hypotheses of
`PaperLib.Matrix.IsHermitian.dotProduct_sub_eigenvector_sq_le_of_gap`, for every coordinate
`i : V`, `|w i - v₁ i| ≤ √2 * ‖(M - μ • 1) *ᵥ w‖₂ / (λ₂ - μ)`. -/
theorem IsHermitian.abs_sub_eigenvector_le_of_gap [Nontrivial V]
    {M : _root_.Matrix V V ℝ} (hM : M.IsHermitian) {v₁ w : V → ℝ}
    (hv₁_norm : v₁ ⬝ᵥ v₁ = 1)
    (hv₁_eig : M *ᵥ v₁ = hM.eigenvaluesInc ⟨0, Fintype.card_pos⟩ • v₁)
    (hw_norm : w ⬝ᵥ w = 1) (hv₁w : 0 ≤ v₁ ⬝ᵥ w) {μ : ℝ}
    (hμ : μ < hM.eigenvaluesInc ⟨1, Fintype.one_lt_card⟩) (i : V) :
    |w i - v₁ i| ≤
      Real.sqrt 2 * Real.sqrt (((M - μ • 1) *ᵥ w) ⬝ᵥ ((M - μ • 1) *ᵥ w)) /
        (hM.eigenvaluesInc ⟨1, Fintype.one_lt_card⟩ - μ) := by
  have hsq := IsHermitian.dotProduct_sub_eigenvector_sq_le_of_gap hM
    hv₁_norm hv₁_eig hw_norm hv₁w hμ
  have hcoord : (w i - v₁ i) ^ 2 ≤ (w - v₁) ⬝ᵥ (w - v₁) := by
    have hs := Finset.single_le_sum (f := fun j ↦ (w j - v₁ j) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    simpa only [dotProduct, Pi.sub_apply, sq] using hs
  have hsqrt := Real.sqrt_le_sqrt (hcoord.trans hsq)
  rw [Real.sqrt_sq_eq_abs] at hsqrt
  have hgap_pos : 0 < hM.eigenvaluesInc ⟨1, Fintype.one_lt_card⟩ - μ := sub_pos.mpr hμ
  have hres_nn : 0 ≤ ((M - μ • 1) *ᵥ w) ⬝ᵥ ((M - μ • 1) *ᵥ w) :=
    Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  rw [Real.sqrt_div (mul_nonneg (by norm_num) hres_nn), Real.sqrt_sq hgap_pos.le,
    Real.sqrt_mul (by norm_num)] at hsqrt
  exact hsqrt

end EigenvectorEnclosure

end PaperLib.Matrix

/-! ### 3. Witnesses and Sharpness -/

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph
open scoped InnerProductSpace _root_.Matrix

section GroundedLaplacianWitnesses

private lemma fin_two_grounded_top_eigenvaluesInc (i : Fin (Fintype.card (Fin 2))) :
    (isHermitian_groundedLaplacian (⊤ : SimpleGraph (Fin 2))
      (fun v ↦ if v ∈ ({0} : Finset (Fin 2)) then 1 else 0)).eigenvaluesInc i =
      ![(3 - Real.sqrt 5) / 2, (3 + Real.sqrt 5) / 2] (Fin.cast (Fintype.card_fin 2) i) := by
  set d : Fin 2 → ℝ := fun v ↦ if v ∈ ({0} : Finset (Fin 2)) then 1 else 0
  set L : _root_.Matrix (Fin 2) (Fin 2) ℝ := groundedLaplacian (⊤ : SimpleGraph (Fin 2)) d
  set hL := isHermitian_groundedLaplacian (⊤ : SimpleGraph (Fin 2)) d
  set s : ℝ := Real.sqrt 5
  have hs2 : s ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs_gt : 2 < s := by
    have hlt : (2 : ℝ) ^ 2 < 5 := by norm_num
    simpa [s] using (Real.lt_sqrt_of_sq_lt hlt)
  have hs_lt : s < 3 := by
    have hlt : (5 : ℝ) < 3 ^ 2 := by norm_num
    simpa [s] using (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 3)).mpr hlt
  set lam₀ : ℝ := (3 - s) / 2
  set lam₁ : ℝ := (3 + s) / 2
  set n₀ : ℝ := (5 + s) / 2
  set n₁ : ℝ := (5 - s) / 2
  have hn₀_pos : 0 < n₀ := by dsimp [n₀]; linarith
  have hn₁_pos : 0 < n₁ := by dsimp [n₁]; linarith
  set r₀ : ℝ := (Real.sqrt n₀)⁻¹
  set r₁ : ℝ := (Real.sqrt n₁)⁻¹
  have hr₀2 : r₀ ^ 2 = n₀⁻¹ := by
    rw [show r₀ = (Real.sqrt n₀)⁻¹ from rfl, inv_pow, Real.sq_sqrt hn₀_pos.le]
  have hr₁2 : r₁ ^ 2 = n₁⁻¹ := by
    rw [show r₁ = (Real.sqrt n₁)⁻¹ from rfl, inv_pow, Real.sq_sqrt hn₁_pos.le]
  set u₀ : Fin 2 → ℝ := ![1, (1 + s) / 2]
  set u₁ : Fin 2 → ℝ := ![1, (1 - s) / 2]
  set Q : _root_.Matrix (Fin 2) (Fin 2) ℝ :=
    _root_.Matrix.of fun a b ↦ if b = 0 then r₀ * u₀ a else r₁ * u₁ a
  have hL00 : L 0 0 = 2 := by
    simp only [L, groundedLaplacian_apply_same, d, Finset.mem_singleton, ↓reduceIte]
    have hdeg : (⊤ : SimpleGraph (Fin 2)).degree 0 = 1 := by simp
    rw [hdeg]; norm_num
  have hL11 : L 1 1 = 1 := by
    simp only [L, groundedLaplacian_apply_same, d, Finset.mem_singleton]
    have hdeg : (⊤ : SimpleGraph (Fin 2)).degree 1 = 1 := by simp
    rw [hdeg]; norm_num
  have hL01 : L 0 1 = -1 := by
    simp [L, groundedLaplacian_apply_of_ne _ d (by decide : (0 : Fin 2) ≠ 1)]
  have hL10 : L 1 0 = -1 := by
    simp [L, groundedLaplacian_apply_of_ne _ d (by decide : (1 : Fin 2) ≠ 0)]
  have hQ_unit : Qᴴ * Q = 1 := by
    refine _root_.Matrix.ext fun a b ↦ ?_
    have hu₀ : u₀ 0 ^ 2 + u₀ 1 ^ 2 = n₀ := by dsimp [u₀, n₀]; linear_combination hs2 / 4
    have hu₁ : u₁ 0 ^ 2 + u₁ 1 ^ 2 = n₁ := by dsimp [u₁, n₁]; linear_combination hs2 / 4
    have hu₀₁ : u₀ 0 * u₁ 0 + u₀ 1 * u₁ 1 = 0 := by dsimp [u₀, u₁]; linear_combination -hs2 / 4
    revert a b
    simp only [Fin.forall_fin_two, _root_.Matrix.mul_apply, _root_.Matrix.conjTranspose_apply,
      Fin.sum_univ_two, star_trivial]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · simp only [Q, _root_.Matrix.of_apply, ↓reduceIte, _root_.Matrix.one_apply_eq]
      calc r₀ * u₀ 0 * (r₀ * u₀ 0) + r₀ * u₀ 1 * (r₀ * u₀ 1)
          = r₀ ^ 2 * (u₀ 0 ^ 2 + u₀ 1 ^ 2) := by ring
        _ = 1 := by rw [hr₀2, hu₀, inv_mul_cancel₀ hn₀_pos.ne']
    · simp only [Q, _root_.Matrix.of_apply, ↓reduceIte, Fin.reduceEq,
        _root_.Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)]
      calc r₀ * u₀ 0 * (r₁ * u₁ 0) + r₀ * u₀ 1 * (r₁ * u₁ 1)
          = r₀ * r₁ * (u₀ 0 * u₁ 0 + u₀ 1 * u₁ 1) := by ring
        _ = 0 := by rw [hu₀₁, mul_zero]
    · simp only [Q, _root_.Matrix.of_apply, Fin.reduceEq, ↓reduceIte,
        _root_.Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
      calc r₁ * u₁ 0 * (r₀ * u₀ 0) + r₁ * u₁ 1 * (r₀ * u₀ 1)
          = r₁ * r₀ * (u₀ 0 * u₁ 0 + u₀ 1 * u₁ 1) := by ring
        _ = 0 := by rw [hu₀₁, mul_zero]
    · simp only [Q, _root_.Matrix.of_apply, Fin.reduceEq, ↓reduceIte, _root_.Matrix.one_apply_eq]
      calc r₁ * u₁ 0 * (r₁ * u₁ 0) + r₁ * u₁ 1 * (r₁ * u₁ 1)
          = r₁ ^ 2 * (u₁ 0 ^ 2 + u₁ 1 ^ 2) := by ring
        _ = 1 := by rw [hr₁2, hu₁, inv_mul_cancel₀ hn₁_pos.ne']
  have hQ_diag : Qᴴ * L * Q = _root_.Matrix.diagonal ![lam₀, lam₁] := by
    have hLQ : L * Q = Q * _root_.Matrix.diagonal ![lam₀, lam₁] := by
      refine _root_.Matrix.ext fun a b ↦ ?_
      revert a b
      simp only [Fin.forall_fin_two, _root_.Matrix.mul_apply, Fin.sum_univ_two]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · simp [Q, hL00, hL01, u₀, lam₀]; ring
      · simp [Q, hL00, hL01, u₁, lam₁]; ring
      · simp [Q, hL10, hL11, u₀, lam₀]; linear_combination r₀ * hs2 / 4
      · simp [Q, hL10, hL11, u₁, lam₁]; linear_combination r₁ * hs2 / 4
    rw [_root_.Matrix.mul_assoc, hLQ, ← _root_.Matrix.mul_assoc, hQ_unit, _root_.Matrix.one_mul]
  have hmono : Monotone ![lam₀, lam₁] := fun a b hab ↦ by
    revert a b hab
    simp only [Fin.forall_fin_two]
    exact ⟨⟨fun _ ↦ le_rfl, fun _ ↦ by dsimp [lam₀, lam₁]; linarith⟩,
      ⟨fun h ↦ absurd h (by decide), fun _ ↦ le_rfl⟩⟩
  have hcongr := (_root_.Matrix.IsHermitian.eigenvaluesInc_conjTranspose_mul_mul_of_unitary
    hL hQ_unit i).symm
  rw [_root_.Matrix.IsHermitian.eigenvaluesInc_congr hQ_diag
    (_root_.Matrix.isHermitian_conjTranspose_mul_mul Q hL) (_root_.Matrix.isHermitian_diagonal _),
    _root_.Matrix.IsHermitian.eigenvaluesInc_diagonal hmono] at hcongr
  exact hcongr

/-- Positive witness on `K₂ = ⊤ : SimpleGraph (Fin 2)` with grounded vertex `S = {0}`:
`λ₁(L_S(K₂)) = (3 - √5) / 2`. -/
theorem groundedFiedlerValue_top_fin_two_singleton :
    groundedFiedlerValue (⊤ : SimpleGraph (Fin 2))
      (fun v ↦ if v ∈ ({0} : Finset (Fin 2)) then 1 else 0) = (3 - Real.sqrt 5) / 2 := by
  rw [groundedFiedlerValue_eq_eigenvaluesInc_zero, fin_two_grounded_top_eigenvaluesInc]
  rfl

/-- Second eigenvalue witness on `K₂ = ⊤ : SimpleGraph (Fin 2)` with grounded vertex `S = {0}`:
`λ₂(L_S(K₂)) = (3 + √5) / 2`. -/
theorem eigenvaluesInc_one_top_fin_two_singleton :
    (isHermitian_groundedLaplacian (⊤ : SimpleGraph (Fin 2))
      (fun v ↦ if v ∈ ({0} : Finset (Fin 2)) then 1 else 0)).eigenvaluesInc
        ⟨1, by decide⟩ = (3 + Real.sqrt 5) / 2 := by
  rw [fin_two_grounded_top_eigenvaluesInc]
  rfl

/-- Quantitative spectral bounds for `L_{0}(K₂)`: `0 < λ₁ ≤ 1 / 2` and `2 < λ₂`. -/
theorem groundedFiedlerValue_top_fin_two_singleton_bounds :
    0 < groundedFiedlerValue (⊤ : SimpleGraph (Fin 2))
        (fun v ↦ if v ∈ ({0} : Finset (Fin 2)) then 1 else 0) ∧
      groundedFiedlerValue (⊤ : SimpleGraph (Fin 2))
        (fun v ↦ if v ∈ ({0} : Finset (Fin 2)) then 1 else 0) ≤ 1 / 2 ∧
      2 < (isHermitian_groundedLaplacian (⊤ : SimpleGraph (Fin 2))
        (fun v ↦ if v ∈ ({0} : Finset (Fin 2)) then 1 else 0)).eigenvaluesInc ⟨1, by decide⟩ := by
  rw [groundedFiedlerValue_top_fin_two_singleton, eigenvaluesInc_one_top_fin_two_singleton]
  have hs_gt : 2 < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hs_lt : Real.sqrt 5 < 3 := (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 3)).mpr (by norm_num)
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Sharpness witness showing that positive grounding `∃ v₀, 0 < d v₀` cannot be omitted:
for `S = ∅` on `K₂`, `λ₁(L_∅(K₂)) = 0`. -/
theorem groundedFiedlerValue_empty_fin_two :
    groundedFiedlerValue (⊤ : SimpleGraph (Fin 2))
      (fun v ↦ if v ∈ (∅ : Finset (Fin 2)) then 1 else 0) = 0 := by
  have hnn : 0 ≤ groundedFiedlerValue (⊤ : SimpleGraph (Fin 2))
      (fun v ↦ if v ∈ (∅ : Finset (Fin 2)) then 1 else 0) := by
    rw [groundedFiedlerValue_eq_eigenvaluesInc_zero]
    exact (posSemidef_groundedLaplacian (⊤ : SimpleGraph (Fin 2))
      (fun v ↦ by simp)).eigenvaluesInc_nonneg _
  have hle := groundedFiedlerValue_groundedSet_le_card_div_card (⊤ : SimpleGraph (Fin 2)) ∅
  simp only [Finset.card_empty, Nat.cast_zero, zero_div] at hle
  exact le_antisymm hle hnn

/-- Sharpness witness showing that connectivity cannot be omitted: on the edgeless graph
`⊥ : SimpleGraph (Fin 2)` with `S = {0}`, `λ₁(L_S(⊥)) = 0`. -/
theorem groundedFiedlerValue_bot_fin_two :
    groundedFiedlerValue (⊥ : SimpleGraph (Fin 2))
      (fun v ↦ if v ∈ ({0} : Finset (Fin 2)) then 1 else 0) = 0 := by
  rw [groundedFiedlerValue_eq_eigenvaluesInc_zero]
  set d : Fin 2 → ℝ := fun v ↦ if v ∈ ({0} : Finset (Fin 2)) then 1 else 0
  have hnn : 0 ≤ (isHermitian_groundedLaplacian (⊥ : SimpleGraph (Fin 2)) d).eigenvaluesInc
      ⟨0, Fintype.card_pos⟩ :=
    (posSemidef_groundedLaplacian (⊥ : SimpleGraph (Fin 2))
      (fun v ↦ by dsimp [d]; split_ifs <;> norm_num)).eigenvaluesInc_nonneg _
  have hne : (Pi.single 1 1 : Fin 2 → ℝ) ≠ 0 := fun h ↦ by
    have h1 := congrFun h 1
    simp at h1
  have hle := (isHermitian_groundedLaplacian (⊥ : SimpleGraph (Fin 2)) d)
    |>.eigenvaluesInc_zero_le_rayleighQuotient hne
  have hmul : groundedLaplacian (⊥ : SimpleGraph (Fin 2)) d *ᵥ (Pi.single 1 1 : Fin 2 → ℝ) = 0 := by
    ext i
    rw [groundedLaplacian_mulVec_apply]
    fin_cases i
    · simp [d]
    · simp [d]
  rw [_root_.Matrix.rayleighQuotient_def, hmul, dotProduct_zero, zero_div] at hle
  exact le_antisymm hle hnn

end GroundedLaplacianWitnesses

end PaperLib.SimpleGraph
