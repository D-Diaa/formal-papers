module

public import PaperLib.Combinatorics.DistanceRegular.SquareGrid
public import PaperLib.Combinatorics.SpectralGraph.SpectralProjection
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Spherical Eigenspace Embeddings and Shifted Integral Gram Lattices of Strongly Regular Graphs

Bose–Mesner quadratic algebra, primitivity and connectedness criteria, closed-form orthogonal
spectral projectors, normalized spherical eigenspace embeddings, induced subgraph Gram matrices,
and shifted integral Gram lattices of strongly regular graphs.

## Main declarations

- `SimpleGraph.IsSRGWith.adjMatrix_sq_eq`, `SimpleGraph.IsSRGWith.adjMatrix_mul_ones`,
  `SimpleGraph.IsSRGWith.ones_mul_adjMatrix`, `SimpleGraph.IsSRGWith.ones_mul_ones`: Bose–Mesner
  algebra identities.
- `SimpleGraph.IsSRGWith.connected_of_pos`, `SimpleGraph.IsSRGWith.connected_compl_of_pos`:
  primitivity and connectedness criteria for a strongly regular graph and its complement.
- `SimpleGraph.IsSRGWith.spectralProj_eq`, `SimpleGraph.IsSRGWith.spectralProj_diag`,
  `SimpleGraph.IsSRGWith.finrank_adjEuclideanEigenspace_eq`: closed-form spectral projector and
  eigenspace multiplicity formula.
- `SimpleGraph.srgSphericalVec`, `SimpleGraph.IsSRGWith.inner_srgSphericalVec`,
  `SimpleGraph.IsSRGWith.inner_srgSphericalVec_eq_ratio`,
  `SimpleGraph.gram_srgSphericalVec_comp_embedding`,
  `SimpleGraph.finrank_orthogonal_span_srgSphericalVec_of_posDef`: normalized spherical embedding
  and induced subgraph Gram matrix theory.
- `SimpleGraph.srgShiftedGramInt`, `SimpleGraph.srgIntegralVec`, `SimpleGraph.srgIntegralCentroid`,
  `SimpleGraph.IsSRGWith.inner_srgIntegralVec`,
  `SimpleGraph.IsSRGWith.sum_sq_srgShiftedGramInt_mulVec`,
  `SimpleGraph.even_srgShiftedQuadForm_sub_sum`,
  `SimpleGraph.IsSRGWith.sum_mul_sub_one_srgShiftedGramInt_mulVec_eq`: shifted integral Gram
  lattice, moment identities, parity congruence, and integrality gap.
-/

@[expose] public section

open scoped InnerProductSpace Matrix

namespace SimpleGraph

/-! ### 1. Bose–Mesner Algebra & Primitivity of Strongly Regular Graphs -/

section BoseMesner

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {v k lam mu : ℕ}

/-- Action of `G.adjMatrix R` on the all-ones vector of a `(v, k, lam, mu)`-SRG. -/
theorem IsSRGWith.adjMatrix_mulVec_ones {R : Type*} [Semiring R] (h : G.IsSRGWith v k lam mu) :
    G.adjMatrix R *ᵥ (fun _ : V ↦ (1 : R)) = fun _ ↦ (k : R) := by
  funext x
  have hdeg : (Finset.univ.filter (G.Adj x)).card = k := by
    rw [← h.regular x, ← G.card_neighborFinset_eq_degree]; congr 1; ext y; simp
  simp [Matrix.mulVec, dotProduct, adjMatrix_apply, hdeg]

/-- Right multiplication of `G.adjMatrix R` by `J` equals `k • J`. -/
theorem IsSRGWith.adjMatrix_mul_ones {R : Type*} [Semiring R] (h : G.IsSRGWith v k lam mu) :
    G.adjMatrix R * Matrix.of (fun _ _ : V ↦ (1 : R)) =
      (k : R) • Matrix.of (fun _ _ ↦ 1) := by
  ext x y; simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using
    congrFun (h.adjMatrix_mulVec_ones (R := R)) x

/-- Left multiplication of `G.adjMatrix R` by `J` equals `k • J`. -/
theorem IsSRGWith.ones_mul_adjMatrix {R : Type*} [Semiring R] (h : G.IsSRGWith v k lam mu) :
    Matrix.of (fun _ _ : V ↦ (1 : R)) * G.adjMatrix R =
      (k : R) • Matrix.of (fun _ _ ↦ 1) := by
  ext x y; simp only [Matrix.mul_apply, Matrix.of_apply, one_mul, Matrix.smul_apply, smul_eq_mul,
    mul_one]
  simpa [Matrix.mulVec, dotProduct, adj_comm] using congrFun (h.adjMatrix_mulVec_ones (R := R)) y

/-- The square of the all-ones matrix on a `(v, k, lam, mu)`-SRG equals `v • J`. -/
theorem IsSRGWith.ones_mul_ones {R : Type*} [Semiring R] (h : G.IsSRGWith v k lam mu) :
    Matrix.of (fun _ _ : V ↦ (1 : R)) * Matrix.of (fun _ _ : V ↦ (1 : R)) =
      (v : R) • Matrix.of (fun _ _ ↦ 1) := by
  ext x y; simp [Matrix.mul_apply, h.card]

/-- **Bose–Mesner quadratic identity**: `A ^ 2 = (k - mu) • I + (lam - mu) • A + mu • J`. -/
theorem IsSRGWith.adjMatrix_sq_eq [DecidableEq V] {R : Type*} [CommRing R]
    (h : G.IsSRGWith v k lam mu) :
    G.adjMatrix R ^ 2 = ((k : R) - (mu : R)) • (1 : Matrix V V R) +
      ((lam : R) - (mu : R)) • G.adjMatrix R + (mu : R) • Matrix.of (fun _ _ ↦ 1) := by
  classical
  have hcompl :
      Gᶜ.adjMatrix R = Matrix.of (fun _ _ ↦ 1) - (1 : Matrix V V R) - G.adjMatrix R := by
    ext x y; simp only [adjMatrix_apply, compl_adj, Matrix.sub_apply, Matrix.of_apply,
      Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy; simp
    · by_cases hadj : G.Adj x y <;> simp [hxy, hadj]
  have hm := h.matrix_eq (α := R); rw [hcompl] at hm; ext x y
  have hxy := congrArg (fun M : Matrix V V R ↦ M x y) hm
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    ← Nat.cast_smul_eq_nsmul R] at hxy ⊢
  linear_combination hxy

/-- Every vertex of a `(v, k, lam, mu)`-SRG with `0 < v` has degree `k < v`. -/
theorem IsSRGWith.deg_lt_verts (h : G.IsSRGWith v k lam mu) (hv : 0 < v) : k < v := by
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (h.card ▸ hv)
  exact h.regular x ▸ h.card ▸ G.degree_lt_card_verts x

/-- **Primitivity degree positivity (`0 < k`)** for `2 ≤ v` and `0 < mu`. -/
theorem IsSRGWith.deg_pos_of_two_le (h : G.IsSRGWith v k lam mu) (hv : 2 ≤ v) (hmu : 0 < mu) :
    0 < k := by
  by_contra hk0; have hk : k = 0 := by omega
  have hparam := h.param_eq G (by omega); rw [hk, zero_mul] at hparam
  rcases Nat.mul_eq_zero.mp hparam.symm with h1 | h2 <;> omega

/-- Valency positivity `0 < k` on a `[Nontrivial V]` strongly regular graph with `0 < mu`. -/
theorem IsSRGWith.deg_pos [Nontrivial V] (h : G.IsSRGWith v k lam mu) (hmu : 0 < mu) : 0 < k :=
  h.deg_pos_of_two_le (h.card ▸ Fintype.one_lt_card) hmu

/-- **Primitivity non-completeness bound (`k + 1 < v`)** for `2 ≤ v`, `0 < mu`, and
`0 < (v : ℤ) - 2 * k + lam`. -/
theorem IsSRGWith.deg_add_one_lt_of_two_le (h : G.IsSRGWith v k lam mu) (hv : 2 ≤ v)
    (hmu : 0 < mu) (hcompl_mu : 0 < (v : ℤ) - 2 * (k : ℤ) + (lam : ℤ)) : k + 1 < v := by
  classical
  have hkpos := h.deg_pos_of_two_le hv hmu; have hlt := h.deg_lt_verts (by omega)
  by_contra hge; have hkv : v = k + 1 := by omega
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by rw [h.card]; omega)
  obtain ⟨x, y, hxy⟩ := exists_pair_ne V
  have htop : ∀ a b : V, a ≠ b → G.Adj a b := fun a b hne ↦
    (G.degree_eq_card_sub_one a).mp (by rw [h.regular a, h.card, hkv]; omega) hne
  have hcn : Fintype.card (G.commonNeighbors x y) = Fintype.card V - 2 := by
    rw [← G.card_neighborFinset_inter_eq_card_commonNeighbors]
    have heq : G.neighborFinset x ∩ G.neighborFinset y = (Finset.univ.erase x).erase y := by
      ext z; simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_erase, Finset.mem_univ,
        and_true]
      exact ⟨fun ⟨hx, hy⟩ ↦ ⟨hy.ne.symm, hx.ne.symm⟩,
        fun ⟨hy, hx⟩ ↦ ⟨htop x z hx.symm, htop y z hy.symm⟩⟩
    rw [heq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩),
      Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Nat.sub_sub]
  have hlam : lam = v - 2 := by rw [← h.of_adj x y (htop x y hxy), hcn, h.card]
  omega

/-- Non-completeness bound `k + 1 < v` on `[Nontrivial V]` when `0 < mu` and
`0 < (v : ℤ) - 2 * k + lam`. -/
theorem IsSRGWith.deg_add_one_lt [Nontrivial V] (h : G.IsSRGWith v k lam mu) (hmu : 0 < mu)
    (hcompl_mu : 0 < (v : ℤ) - 2 * (k : ℤ) + (lam : ℤ)) : k + 1 < v :=
  h.deg_add_one_lt_of_two_le (h.card ▸ Fintype.one_lt_card) hmu hcompl_mu

/-- Under `2 ≤ v`, `0 < mu`, and `0 < (v : ℤ) - 2 * k + lam`, `G ≠ ⊤`. -/
theorem IsSRGWith.ne_top_of_two_le (h : G.IsSRGWith v k lam mu) (hv : 2 ≤ v) (hmu : 0 < mu)
    (hcompl_mu : 0 < (v : ℤ) - 2 * (k : ℤ) + (lam : ℤ)) : G ≠ ⊤ := by
  have hklt := h.deg_add_one_lt_of_two_le hv hmu hcompl_mu
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (h.card ▸ (by omega : 0 < v))
  intro htop; have hdeg : G.degree x < Fintype.card V - 1 := by rw [h.regular x, h.card]; omega
  obtain ⟨y, hxy, hnadj⟩ : ∃ y : V, x ≠ y ∧ ¬ G.Adj x y := by
    by_contra h'; push Not at h'; have := (G.degree_eq_card_sub_one x).mpr h'; omega
  exact hnadj (htop ▸ (top_adj x y).mpr hxy)

/-- Under `[Nontrivial V]`, `0 < mu`, and `0 < (v : ℤ) - 2 * k + lam`, `G ≠ ⊤`. -/
theorem IsSRGWith.ne_top_of_mu_pos [Nontrivial V] (h : G.IsSRGWith v k lam mu) (hmu : 0 < mu)
    (hcompl_mu : 0 < (v : ℤ) - 2 * (k : ℤ) + (lam : ℤ)) : G ≠ ⊤ :=
  h.ne_top_of_two_le (h.card ▸ Fintype.one_lt_card) hmu hcompl_mu

private lemma ne_bot_of_two_le (h : G.IsSRGWith v k lam mu) (hv : 2 ≤ v) (hmu : 0 < mu) :
    G ≠ ⊥ := by
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (h.card ▸ (by omega : 0 < v))
  obtain ⟨y, hy⟩ := Finset.card_pos.mp
    (by rw [G.card_neighborFinset_eq_degree, h.regular x]; exact h.deg_pos_of_two_le hv hmu)
  have hadj := (G.mem_neighborFinset x y).mp hy; intro hbot; rw [hbot] at hadj; exact hadj

/-- Under `2 ≤ v` and `0 < mu`, `Gᶜ ≠ ⊤`. -/
theorem IsSRGWith.compl_ne_top_of_two_le (h : G.IsSRGWith v k lam mu) (hv : 2 ≤ v)
    (hmu : 0 < mu) : Gᶜ ≠ ⊤ := fun hc ↦
  ne_bot_of_two_le h hv hmu (by rw [← compl_compl G, hc, compl_top])

/-- Under `[Nontrivial V]` and `0 < mu`, `Gᶜ ≠ ⊤`. -/
theorem IsSRGWith.compl_ne_top_of_mu_pos [Nontrivial V] (h : G.IsSRGWith v k lam mu)
    (hmu : 0 < mu) : Gᶜ ≠ ⊤ :=
  h.compl_ne_top_of_two_le (h.card ▸ Fintype.one_lt_card) hmu

/-- Under `0 < v`, `0 < mu`, and `0 < (v : ℤ) - 2 * k + lam`, `G` is connected. -/
theorem IsSRGWith.connected_of_pos (h : G.IsSRGWith v k lam mu) (hv : 0 < v) (hmu : 0 < mu)
    (hcompl_mu : 0 < (v : ℤ) - 2 * (k : ℤ) + (lam : ℤ)) : G.Connected := by
  have : Nonempty V := Fintype.card_pos_iff.mp (h.card ▸ hv)
  rcases lt_or_ge v 2 with hlt | hle
  · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by rw [h.card]; omega)
    exact Connected.of_subsingleton
  · have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by rw [h.card]; omega)
    have hed : G.ediam = 2 := h.ediam_eq_two (h.ne_top_of_two_le hle hmu hcompl_mu) (by omega)
    exact ⟨G.preconnected_of_ediam_ne_top (by rw [hed]; exact ENat.natCast_ne_top 2)⟩

/-- Under `0 < v`, `0 < mu`, and `0 < (v : ℤ) - 2 * k + lam`, `Gᶜ` is connected. -/
theorem IsSRGWith.connected_compl_of_pos (h : G.IsSRGWith v k lam mu) (hv : 0 < v) (hmu : 0 < mu)
    (hcompl_mu : 0 < (v : ℤ) - 2 * (k : ℤ) + (lam : ℤ)) : Gᶜ.Connected := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (h.card ▸ hv)
  rcases lt_or_ge v 2 with hlt | hle
  · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by rw [h.card]; omega)
    exact Connected.of_subsingleton
  · have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by rw [h.card]; omega)
    have hlam_le : lam ≤ 2 * k := by
      by_cases hex : ∃ u w : V, G.Adj u w
      · obtain ⟨u, w, huw⟩ := hex; have hle' := G.card_commonNeighbors_le_degree_left u w
        rw [h.of_adj u w huw, h.regular u] at hle'; omega
      · push Not at hex; exact (ne_bot_of_two_le h hle hmu (by ext u w; simp [hex u w])).elim
    have hed : Gᶜ.ediam = 2 := h.compl.ediam_eq_two (h.compl_ne_top_of_two_le hle hmu) (by omega)
    exact ⟨Gᶜ.preconnected_of_ediam_ne_top (by rw [hed]; exact ENat.natCast_ne_top 2)⟩

end BoseMesner

/-! ### 2. Restricted Eigenvalues & Closed-Form Spectral Projector -/

section SpectralProjector

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {v k lam mu : ℕ}

private lemma adjMatrix_add_smul_sq [DecidableEq V] {R : Type*} [CommRing R] (c : R) :
    (G.adjMatrix R + c • (1 : Matrix V V R)) ^ 2 =
      G.adjMatrix R ^ 2 + (2 * c) • G.adjMatrix R + c ^ 2 • (1 : Matrix V V R) := by
  rw [sq, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, ← sq, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, smul_smul, Matrix.mul_one]
  ext x y; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

private lemma srg_quad_factor [DecidableEq V] (h : G.IsSRGWith v k lam mu) {r s : ℝ}
    (hsum : r + s = (lam : ℝ) - (mu : ℝ)) (hprod : r * s = (mu : ℝ) - (k : ℝ)) :
    (G.adjMatrix ℝ - r • (1 : Matrix V V ℝ)) * (G.adjMatrix ℝ - s • (1 : Matrix V V ℝ)) =
      (mu : ℝ) • Matrix.of (fun _ _ ↦ 1) := by
  have hexp : (G.adjMatrix ℝ - r • (1 : Matrix V V ℝ)) *
      (G.adjMatrix ℝ - s • (1 : Matrix V V ℝ)) =
      G.adjMatrix ℝ ^ 2 - (r + s) • G.adjMatrix ℝ + (r * s) • (1 : Matrix V V ℝ) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, sq, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, smul_smul, Matrix.mul_one]
    ext x y; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [hexp, h.adjMatrix_sq_eq (R := ℝ), hsum, hprod]
  ext x y; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring

private lemma srg_mu_mul_verts (h : G.IsSRGWith v k lam mu) (hv : 0 < v) {r s : ℝ}
    (hsum : r + s = (lam : ℝ) - (mu : ℝ)) (hprod : r * s = (mu : ℝ) - (k : ℝ)) :
    (mu : ℝ) * (v : ℝ) = ((k : ℝ) - r) * ((k : ℝ) - s) := by
  classical
  have hAJ := h.adjMatrix_mul_ones (R := ℝ)
  have hsubJ : ∀ c : ℝ,
      (G.adjMatrix ℝ - c • (1 : Matrix V V ℝ)) * Matrix.of (fun _ _ ↦ (1 : ℝ)) =
        ((k : ℝ) - c) • Matrix.of (fun _ _ ↦ 1) := fun c ↦ by
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, hAJ, ← sub_smul]
  have hmulJ := congrArg (fun M : Matrix V V ℝ ↦ M * Matrix.of (fun _ _ ↦ 1))
    (srg_quad_factor h hsum hprod)
  rw [Matrix.mul_assoc, hsubJ s, Matrix.mul_smul, hsubJ r, smul_smul, Matrix.smul_mul,
    h.ones_mul_ones (R := ℝ), smul_smul] at hmulJ
  obtain ⟨x₀⟩ := Fintype.card_pos_iff.mp (h.card ▸ hv)
  have hentry : ((k : ℝ) - s) * ((k : ℝ) - r) = (mu : ℝ) * (v : ℝ) := by
    simpa using congrArg (fun M : Matrix V V ℝ ↦ M x₀ x₀) hmulJ
  linarith

/-- Specialization of restricted SRG eigenvalues to `s = -(m : ℝ)`. -/
theorem IsSRGWith.restricted_eigenvalue_of_neg_nat (h : G.IsSRGWith v k lam mu) (hv : 0 < v)
    {r : ℝ} {m : ℕ} (hsum : r + -(m : ℝ) = (lam : ℝ) - (mu : ℝ))
    (hprod : r * -(m : ℝ) = (mu : ℝ) - (k : ℝ)) :
    r = (lam : ℝ) - (mu : ℝ) + (m : ℝ) ∧
      (k : ℝ) = (m : ℝ) * r + (mu : ℝ) ∧ (k : ℝ) < (v : ℝ) :=
  ⟨by linarith, by linarith, Nat.cast_lt.mpr (h.deg_lt_verts hv)⟩

/-- Specialization of restricted SRG eigenvalues to `s = -3`. -/
theorem IsSRGWith.restricted_eigenvalue_of_neg_three (h : G.IsSRGWith v k lam mu) (hv : 0 < v)
    {r : ℝ} (hsum : r + (-3) = (lam : ℝ) - (mu : ℝ)) (hprod : r * (-3) = (mu : ℝ) - (k : ℝ)) :
    r = (lam : ℝ) - (mu : ℝ) + 3 ∧ (k : ℝ) = 3 * r + (mu : ℝ) ∧ (k : ℝ) < (v : ℝ) :=
  ⟨by linarith, by linarith, Nat.cast_lt.mpr (h.deg_lt_verts hv)⟩

/-- **Closed-form spectral projector**:
`G.spectralProj r = (1 / (r - s)) • (G.adjMatrix ℝ - s • 1 - ((k - s) / v) • J)`. -/
theorem IsSRGWith.spectralProj_eq [DecidableEq V] (h : G.IsSRGWith v k lam mu) {r s : ℝ}
    (hv : 0 < v) (hrs : r ≠ s) (hrk : r ≠ (k : ℝ))
    (hsum : r + s = (lam : ℝ) - (mu : ℝ)) (hprod : r * s = (mu : ℝ) - (k : ℝ)) :
    G.spectralProj r = (1 / (r - s)) • (G.adjMatrix ℝ - s • (1 : Matrix V V ℝ) -
      (((k : ℝ) - s) / (v : ℝ)) • Matrix.of (fun _ _ ↦ 1)) := by
  let P : Matrix V V ℝ := (1 / (r - s)) • (G.adjMatrix ℝ - s • (1 : Matrix V V ℝ) -
    (((k : ℝ) - s) / (v : ℝ)) • Matrix.of (fun _ _ ↦ 1))
  have hv0 : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hv.ne'
  have hrs0 : r - s ≠ 0 := sub_ne_zero.mpr hrs
  have hrk0 : (k : ℝ) - r ≠ 0 := sub_ne_zero.mpr hrk.symm
  have hArJ : (G.adjMatrix ℝ - r • (1 : Matrix V V ℝ)) * Matrix.of (fun _ _ ↦ (1 : ℝ)) =
      ((k : ℝ) - r) • Matrix.of (fun _ _ ↦ 1) := by
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, h.adjMatrix_mul_ones, ← sub_smul]
  have hPA : G.adjMatrix ℝ * P = r • P := by
    have hsub : (G.adjMatrix ℝ - r • (1 : Matrix V V ℝ)) * P = 0 := by
      change (G.adjMatrix ℝ - r • (1 : Matrix V V ℝ)) * ((1 / (r - s)) •
        (G.adjMatrix ℝ - s • (1 : Matrix V V ℝ) -
          (((k : ℝ) - s) / (v : ℝ)) • Matrix.of (fun _ _ ↦ 1))) = 0
      rw [Matrix.mul_smul, Matrix.mul_sub, srg_quad_factor h hsum hprod, Matrix.mul_smul, hArJ,
        smul_smul]; ext x y
      simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.zero_apply, smul_eq_mul,
        Matrix.of_apply, mul_one]
      field_simp [hv0, hrs0]; linear_combination srg_mu_mul_verts h hv hsum hprod
    exact sub_eq_zero.mp (by simpa [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul] using hsub)
  have hPsymm : Pᵀ = P := by ext x y; dsimp [P]; simp only [Matrix.one_apply, adj_comm, eq_comm]
  apply Matrix.ext_col; intro u; let w : V → ℝ := P *ᵥ Pi.single u 1
  have hw_eig : G.adjMatrix ℝ *ᵥ w = r • w := by
    change G.adjMatrix ℝ *ᵥ (P *ᵥ Pi.single u 1) = r • (P *ᵥ Pi.single u 1)
    rw [Matrix.mulVec_mulVec, hPA, Matrix.smul_mulVec]
  have hw_orth :
      ∀ z : V → ℝ, G.adjMatrix ℝ *ᵥ z = r • z → (Pi.single u 1 - w) ⬝ᵥ z = 0 := by
    intro z hz
    have hsum_z : ∑ x : V, z x = 0 := by
      have h1 : (fun _ : V ↦ (1 : ℝ)) ⬝ᵥ (G.adjMatrix ℝ *ᵥ z) =
          (G.adjMatrix ℝ *ᵥ (fun _ : V ↦ (1 : ℝ))) ⬝ᵥ z := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, G.transpose_adjMatrix]
      rw [hz, h.adjMatrix_mulVec_ones, dotProduct_smul] at h1
      have h2 : ((k : ℝ) - r) * ∑ x : V, z x = 0 := by
        simp only [dotProduct, one_mul, smul_eq_mul] at h1
        linarith [(Finset.mul_sum Finset.univ z (k : ℝ)).symm]
      exact (mul_eq_zero.mp h2).resolve_left hrk0
    have hJz : Matrix.of (fun _ _ : V ↦ (1 : ℝ)) *ᵥ z = 0 :=
      funext fun _ ↦ by simpa [Matrix.mulVec, dotProduct] using hsum_z
    have hPz : P *ᵥ z = z := by
      have h1 : (G.adjMatrix ℝ - s • (1 : Matrix V V ℝ) -
          (((k : ℝ) - s) / (v : ℝ)) • Matrix.of (fun _ _ ↦ 1)) *ᵥ z = (r - s) • z := by
        rw [Matrix.sub_mulVec, Matrix.sub_mulVec, hz, Matrix.smul_mulVec, Matrix.one_mulVec,
          Matrix.smul_mulVec, hJz, smul_zero, sub_zero, ← sub_smul]
      change ((1 / (r - s)) • (G.adjMatrix ℝ - s • (1 : Matrix V V ℝ) -
          (((k : ℝ) - s) / (v : ℝ)) • Matrix.of (fun _ _ ↦ 1))) *ᵥ z = z
      rw [Matrix.smul_mulVec, h1, smul_smul]; field_simp [hrs0]; exact one_smul ℝ z
    have hdot : w ⬝ᵥ z = (Pi.single u 1) ⬝ᵥ z := by
      change (P *ᵥ Pi.single u 1) ⬝ᵥ z = (Pi.single u 1) ⬝ᵥ z
      rw [← Matrix.vecMul_transpose, hPsymm, ← Matrix.dotProduct_mulVec, hPz]
    rw [sub_dotProduct, hdot, sub_self]
  funext x
  simpa [w, P, Function.swap] using
    congrFun (G.spectralProj_mulVec_eq_of_eigenvector hw_eig hw_orth) x

/-- Diagonal entry `G.spectralProj r x x = (-s * (v - 1) - k) / (v * (r - s))`. -/
theorem IsSRGWith.spectralProj_diag [DecidableEq V] (h : G.IsSRGWith v k lam mu) {r s : ℝ}
    (hv : 0 < v) (hrs : r ≠ s) (hrk : r ≠ (k : ℝ))
    (hsum : r + s = (lam : ℝ) - (mu : ℝ)) (hprod : r * s = (mu : ℝ) - (k : ℝ)) (x : V) :
    G.spectralProj r x x = (-s * ((v : ℝ) - 1) - (k : ℝ)) / ((v : ℝ) * (r - s)) := by
  have hv0 : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hv.ne'
  have hrs0 : r - s ≠ 0 := sub_ne_zero.mpr hrs
  rw [h.spectralProj_eq hv hrs hrk hsum hprod]
  simp only [Matrix.smul_apply, Matrix.sub_apply, adjMatrix_apply, Matrix.one_apply_eq,
    Matrix.of_apply, smul_eq_mul, mul_one, G.loopless.irrefl x, ↓reduceIte]
  field_simp [hv0, hrs0]; ring

/-- Multiplicity formula: `finrank (adjEuclideanEigenspace r) = (-s * (v - 1) - k) / (r - s)`. -/
theorem IsSRGWith.finrank_adjEuclideanEigenspace_eq [DecidableEq V] (h : G.IsSRGWith v k lam mu)
    {r s : ℝ} (hv : 0 < v) (hrs : r ≠ s) (hrk : r ≠ (k : ℝ))
    (hsum : r + s = (lam : ℝ) - (mu : ℝ)) (hprod : r * s = (mu : ℝ) - (k : ℝ)) :
    (Module.finrank ℝ (G.adjEuclideanEigenspace r) : ℝ) =
      (-s * ((v : ℝ) - 1) - (k : ℝ)) / (r - s) := by
  have hv0 : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hv.ne'
  have hrs0 : r - s ≠ 0 := sub_ne_zero.mpr hrs
  rw [← G.trace_spectralProj_eq_finrank r, Matrix.trace]
  simp_rw [Matrix.diag_apply, h.spectralProj_diag hv hrs hrk hsum hprod]
  rw [Finset.sum_const, Finset.card_univ, h.card, nsmul_eq_mul]; field_simp [hv0, hrs0]

/-- Diagonal entry of `G.spectralProj r` equals `finrank / v`. -/
theorem IsSRGWith.spectralProj_diag_eq_finrank_div [DecidableEq V] (h : G.IsSRGWith v k lam mu)
    {r s : ℝ} (hv : 0 < v) (hrs : r ≠ s) (hrk : r ≠ (k : ℝ))
    (hsum : r + s = (lam : ℝ) - (mu : ℝ)) (hprod : r * s = (mu : ℝ) - (k : ℝ)) (x : V) :
    G.spectralProj r x x = (Module.finrank ℝ (G.adjEuclideanEigenspace r) : ℝ) / (v : ℝ) := by
  rw [h.spectralProj_diag hv hrs hrk hsum hprod,
    h.finrank_adjEuclideanEigenspace_eq hv hrs hrk hsum hprod, div_div, mul_comm (v : ℝ)]

/-- Closed-form spectral projector at least eigenvalue `-3`. -/
theorem IsSRGWith.spectralProj_eq_of_neg_three [DecidableEq V] (h : G.IsSRGWith v k lam mu)
    {r : ℝ} (hv : 0 < v) (hr3 : r ≠ -3) (hrk : r ≠ (k : ℝ))
    (hsum : r + (-3) = (lam : ℝ) - (mu : ℝ)) (hprod : r * (-3) = (mu : ℝ) - (k : ℝ)) :
    G.spectralProj r = (1 / (r + 3)) • (G.adjMatrix ℝ + (3 : ℝ) • (1 : Matrix V V ℝ) -
      (((k : ℝ) + 3) / (v : ℝ)) • Matrix.of (fun _ _ ↦ 1)) := by
  rw [h.spectralProj_eq hv hr3 hrk hsum hprod]
  ext x y; simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]; ring

/-- Multiplicity formula at least eigenvalue `-3`: `(3 * (v - 1) - k) / (r + 3)`. -/
theorem IsSRGWith.finrank_adjEuclideanEigenspace_eq_of_neg_three [DecidableEq V]
    (h : G.IsSRGWith v k lam mu) {r : ℝ} (hv : 0 < v) (hr3 : r ≠ -3) (hrk : r ≠ (k : ℝ))
    (hsum : r + (-3) = (lam : ℝ) - (mu : ℝ)) (hprod : r * (-3) = (mu : ℝ) - (k : ℝ)) :
    (Module.finrank ℝ (G.adjEuclideanEigenspace r) : ℝ) =
      (3 * ((v : ℝ) - 1) - (k : ℝ)) / (r + 3) := by
  rw [h.finrank_adjEuclideanEigenspace_eq hv hr3 hrk hsum hprod]; ring

end SpectralProjector

/-! ### 3. Normalized Spherical Eigenspace Embedding & Induced Subgraph Gram Matrices -/

section SphericalEmbeddingCore

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The **normalized spherical eigenspace vector** `p_x ∈ G.adjEuclideanEigenspace r` of vertex
`x`, scaling `orthogonalProjectionOnto (EuclideanSpace.single x 1)` by
`(Real.sqrt (G.spectralProj r x x))⁻¹`. -/
noncomputable def srgSphericalVec (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℝ) (x : V) :
    G.adjEuclideanEigenspace r :=
  (Real.sqrt (G.spectralProj r x x))⁻¹ •
    (G.adjEuclideanEigenspace r).orthogonalProjectionOnto (EuclideanSpace.single x 1)

/-- Definitional expansion of `SimpleGraph.srgSphericalVec`. -/
theorem srgSphericalVec_def (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℝ) (x : V) :
    G.srgSphericalVec r x = (Real.sqrt (G.spectralProj r x x))⁻¹ •
      (G.adjEuclideanEigenspace r).orthogonalProjectionOnto (EuclideanSpace.single x 1) := rfl

@[simp, grind =]
theorem coe_srgSphericalVec (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℝ) (x : V) :
    (G.srgSphericalVec r x : EuclideanSpace ℝ V) = (Real.sqrt (G.spectralProj r x x))⁻¹ •
      (G.adjEuclideanEigenspace r).starProjection (EuclideanSpace.single x 1) := by
  rw [srgSphericalVec_def, Submodule.coe_smul_of_tower,
    Submodule.coe_orthogonalProjectionOnto_apply]

/-- Coordinate evaluation of a spherical eigenspace vector in terms of the spectral projector. -/
theorem srgSphericalVec_apply (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℝ) (x y : V) :
    (G.srgSphericalVec r x : EuclideanSpace ℝ V) y =
      (Real.sqrt (G.spectralProj r x x))⁻¹ * G.spectralProj r y x := by
  have hs : EuclideanSpace.single x (1 : ℝ) = WithLp.toLp 2 (Pi.single x 1) := rfl
  rw [G.coe_srgSphericalVec, PiLp.smul_apply, smul_eq_mul, hs, ← G.spectralProj_apply r y x]

/-- General inner product of two spherical vectors before SRG specialization. -/
theorem inner_srgSphericalVec_eq_div (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℝ) (x y : V) :
    ⟪G.srgSphericalVec r x, G.srgSphericalVec r y⟫_ℝ =
      G.spectralProj r x y / Real.sqrt (G.spectralProj r x x * G.spectralProj r y y) := by
  have hproj : ⟪(G.adjEuclideanEigenspace r).orthogonalProjectionOnto (EuclideanSpace.single x 1),
      (G.adjEuclideanEigenspace r).orthogonalProjectionOnto (EuclideanSpace.single y 1)⟫_ℝ =
      G.spectralProj r x y := by
    have hsx : EuclideanSpace.single x (1 : ℝ) = WithLp.toLp 2 (Pi.single x 1) := rfl
    have hsy : EuclideanSpace.single y (1 : ℝ) = WithLp.toLp 2 (Pi.single y 1) := rfl
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
      Submodule.coe_orthogonalProjectionOnto_apply, hsy, PiLp.inner_apply]
    simp only [Pi.single_apply, RCLike.inner_apply, conj_trivial, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsx, ← G.spectralProj_apply r y x]
    simpa using (congrArg (fun M : Matrix V V ℝ ↦ M y x) (G.spectralProj_transpose r)).symm
  rw [srgSphericalVec_def, srgSphericalVec_def, inner_smul_left, inner_smul_right, hproj,
    conj_trivial, Real.sqrt_mul (G.spectralProj_diag_nonneg r x)]; ring

/-- Unit norm `‖G.srgSphericalVec r x‖ = 1` whenever `0 < G.spectralProj r x x`. -/
theorem norm_srgSphericalVec_of_pos (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℝ} {x : V}
    (hpos : 0 < G.spectralProj r x x) : ‖G.srgSphericalVec r x‖ = 1 := by
  have hsq : ‖G.srgSphericalVec r x‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, G.inner_srgSphericalVec_eq_div, ← sq,
      Real.sqrt_sq hpos.le, div_self hpos.ne']
  nlinarith [norm_nonneg (G.srgSphericalVec r x)]

/-- **Induced subgraph Gram matrix** for `φ : H ↪g G` under three-value cosines `(1, β, α)`. -/
theorem gram_srgSphericalVec_comp_embedding {W : Type*} [DecidableEq W]
    (G : SimpleGraph V) [DecidableRel G.Adj] {H : SimpleGraph W} [DecidableRel H.Adj]
    (φ : H ↪g G) {r α β : ℝ}
    (hinner : ∀ x y : V, ⟪G.srgSphericalVec r x, G.srgSphericalVec r y⟫_ℝ =
      if x = y then 1 else if G.Adj x y then β else α) :
    Matrix.gram ℝ (fun i : W ↦ G.srgSphericalVec r (φ i)) =
      (1 - α) • (1 : Matrix W W ℝ) + α • Matrix.of (fun _ _ ↦ 1) +
        (β - α) • H.adjMatrix ℝ := by
  ext i j; rw [Matrix.gram_apply, hinner (φ i) (φ j)]
  simp only [φ.injective.eq_iff, φ.map_adj_iff, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.of_apply, adjMatrix_apply, smul_eq_mul, mul_one]
  by_cases hij : i = j
  · subst hij; simp
  · by_cases hadj : H.Adj i j <;> simp [hij, hadj]

/-- Positive definiteness of the induced subgraph Gram matrix implies linear independence of
`i ↦ G.srgSphericalVec r (φ i)`. -/
theorem linearIndependent_srgSphericalVec_of_posDef {W : Type*} [Finite W] [DecidableEq W]
    (G : SimpleGraph V) [DecidableRel G.Adj] {H : SimpleGraph W} [DecidableRel H.Adj]
    (φ : H ↪g G) {r α β : ℝ}
    (hinner : ∀ x y : V, ⟪G.srgSphericalVec r x, G.srgSphericalVec r y⟫_ℝ =
      if x = y then 1 else if G.Adj x y then β else α)
    (hpos : ((1 - α) • (1 : Matrix W W ℝ) + α • Matrix.of (fun _ _ ↦ 1) +
      (β - α) • H.adjMatrix ℝ).PosDef) :
    LinearIndependent ℝ (fun i : W ↦ G.srgSphericalVec r (φ i)) := by
  rw [← G.gram_srgSphericalVec_comp_embedding φ hinner] at hpos
  exact Matrix.linearIndependent_of_posDef_gram hpos

/-- Orthogonal-complement dimension `finrank (span {p_{φ i}})ᗮ = finrank (E_r) - n` under a
positive-definite induced subgraph Gram matrix on `Fin n`. -/
theorem finrank_orthogonal_span_srgSphericalVec_of_posDef {n : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    (φ : H ↪g G) {r α β : ℝ}
    (hinner : ∀ x y : V, ⟪G.srgSphericalVec r x, G.srgSphericalVec r y⟫_ℝ =
      if x = y then 1 else if G.Adj x y then β else α)
    (hpos : ((1 - α) • (1 : Matrix (Fin n) (Fin n) ℝ) + α • Matrix.of (fun _ _ ↦ 1) +
      (β - α) • H.adjMatrix ℝ).PosDef) :
    n ≤ Module.finrank ℝ (G.adjEuclideanEigenspace r) ∧
      Module.finrank ℝ
        (Submodule.span ℝ (Set.range (fun i : Fin n ↦ G.srgSphericalVec r (φ i))))ᗮ =
        Module.finrank ℝ (G.adjEuclideanEigenspace r) - n := by
  have hli := G.linearIndependent_srgSphericalVec_of_posDef φ hinner hpos
  let Wsub : Submodule ℝ (G.adjEuclideanEigenspace r) :=
    Submodule.span ℝ (Set.range (fun i : Fin n ↦ G.srgSphericalVec r (φ i)))
  have hadd := Wsub.finrank_add_finrank_orthogonal
  rw [finrank_span_eq_card hli, Fintype.card_fin] at hadd
  exact ⟨Nat.le.intro hadd, Nat.eq_sub_of_add_eq' hadd⟩

/-- **Adjacency-profile cross-inner-product**: for `z ∉ Set.range φ`,
`⟪p_z, p_{φ i}⟫ = α + (β - α) * (if G.Adj z (φ i) then 1 else 0)`. -/
theorem inner_srgSphericalVec_embedding_of_notMem {W : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] {H : SimpleGraph W} (φ : H ↪g G) {r α β : ℝ}
    (hinner : ∀ x y : V, ⟪G.srgSphericalVec r x, G.srgSphericalVec r y⟫_ℝ =
      if x = y then 1 else if G.Adj x y then β else α)
    {z : V} (hz : z ∉ Set.range φ) (i : W) :
    ⟪G.srgSphericalVec r z, G.srgSphericalVec r (φ i)⟫_ℝ =
      α + (β - α) * (if G.Adj z (φ i) then 1 else 0) := by
  have hne : z ≠ φ i := fun h ↦ hz ⟨i, h.symm⟩
  rw [hinner z (φ i), ite_eq_right_iff.mpr fun h ↦ (hne h).elim]
  by_cases hadj : G.Adj z (φ i) <;> simp [hadj]

end SphericalEmbeddingCore

section SphericalEmbeddingSRG

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {v k lam mu : ℕ}

/-- Strict positivity of `G.spectralProj r x x` when the `r`-eigenspace is nontrivial. -/
theorem IsSRGWith.spectralProj_diag_pos (h : G.IsSRGWith v k lam mu) {r s : ℝ}
    (hv : 0 < v) (hrs : r ≠ s) (hrk : r ≠ (k : ℝ))
    (hsum : r + s = (lam : ℝ) - (mu : ℝ)) (hprod : r * s = (mu : ℝ) - (k : ℝ))
    (hd : 0 < Module.finrank ℝ (G.adjEuclideanEigenspace r)) (x : V) :
    0 < G.spectralProj r x x := by
  rw [h.spectralProj_diag_eq_finrank_div hv hrs hrk hsum hprod]
  exact div_pos (Nat.cast_pos.mpr hd) (Nat.cast_pos.mpr hv)

/-- Strict positivity of `G.spectralProj r x x` from `s < r` and `(k : ℝ) < -s * (v - 1)`. -/
theorem IsSRGWith.spectralProj_diag_pos_of_lt (h : G.IsSRGWith v k lam mu) {r s : ℝ}
    (hv : 0 < v) (hsr : s < r) (hrk : r ≠ (k : ℝ))
    (hsum : r + s = (lam : ℝ) - (mu : ℝ)) (hprod : r * s = (mu : ℝ) - (k : ℝ))
    (hnum : (k : ℝ) < -s * ((v : ℝ) - 1)) (x : V) : 0 < G.spectralProj r x x := by
  rw [h.spectralProj_diag hv hsr.ne' hrk hsum hprod]
  exact div_pos (by linarith) (mul_pos (Nat.cast_pos.mpr hv) (sub_pos.mpr hsr))

/-- Unit norm `‖G.srgSphericalVec r x‖ = 1` on a `(v, k, lam, mu)`-SRG. -/
theorem IsSRGWith.norm_srgSphericalVec (h : G.IsSRGWith v k lam mu) {r s : ℝ}
    (hv : 0 < v) (hrs : r ≠ s) (hrk : r ≠ (k : ℝ))
    (hsum : r + s = (lam : ℝ) - (mu : ℝ)) (hprod : r * s = (mu : ℝ) - (k : ℝ))
    (hd : 0 < Module.finrank ℝ (G.adjEuclideanEigenspace r)) (x : V) :
    ‖G.srgSphericalVec r x‖ = 1 :=
  G.norm_srgSphericalVec_of_pos (h.spectralProj_diag_pos hv hrs hrk hsum hprod hd x)

private lemma srg_den_ne_zero (h : G.IsSRGWith v k lam mu) {r s : ℝ}
    (hv : 0 < v) (hrs : r ≠ s) (hrk : r ≠ (k : ℝ))
    (hsum : r + s = (lam : ℝ) - (mu : ℝ)) (hprod : r * s = (mu : ℝ) - (k : ℝ))
    (hd : 0 < Module.finrank ℝ (G.adjEuclideanEigenspace r)) :
    -s * ((v : ℝ) - 1) - (k : ℝ) ≠ 0 := by
  have hd_eq := h.finrank_adjEuclideanEigenspace_eq hv hrs hrk hsum hprod
  intro h0; rw [h0, zero_div] at hd_eq; exact (Nat.cast_ne_zero.mpr hd.ne') hd_eq

/-- **Pairwise spherical inner product formula** for restricted eigenvalues `r, s`. -/
theorem IsSRGWith.inner_srgSphericalVec (h : G.IsSRGWith v k lam mu) {r s : ℝ}
    (hv : 0 < v) (hrs : r ≠ s) (hrk : r ≠ (k : ℝ))
    (hsum : r + s = (lam : ℝ) - (mu : ℝ)) (hprod : r * s = (mu : ℝ) - (k : ℝ))
    (hd : 0 < Module.finrank ℝ (G.adjEuclideanEigenspace r)) (x y : V) :
    ⟪G.srgSphericalVec r x, G.srgSphericalVec r y⟫_ℝ =
      if x = y then 1
      else if G.Adj x y then ((v : ℝ) - ((k : ℝ) - s)) / (-s * ((v : ℝ) - 1) - (k : ℝ))
      else -((k : ℝ) - s) / (-s * ((v : ℝ) - 1) - (k : ℝ)) := by
  have hv0 : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hv.ne'
  have hrs0 : r - s ≠ 0 := sub_ne_zero.mpr hrs
  have hdiag_pos := h.spectralProj_diag_pos hv hrs hrk hsum hprod hd x
  have hdiag_eq : G.spectralProj r y y = G.spectralProj r x x := by
    rw [h.spectralProj_diag hv hrs hrk hsum hprod y, h.spectralProj_diag hv hrs hrk hsum hprod x]
  have hden_ne := srg_den_ne_zero h hv hrs hrk hsum hprod hd
  rw [G.inner_srgSphericalVec_eq_div, hdiag_eq, ← sq, Real.sqrt_sq hdiag_pos.le]
  by_cases hxy : x = y
  · subst hxy; simp [div_self hdiag_pos.ne']
  · simp only [hxy, ↓reduceIte]
    rw [h.spectralProj_diag hv hrs hrk hsum hprod x, h.spectralProj_eq hv hrs hrk hsum hprod]
    simp only [Matrix.smul_apply, Matrix.sub_apply, adjMatrix_apply, Matrix.one_apply_ne hxy,
      Matrix.of_apply, smul_eq_mul, mul_one]
    by_cases hadj : G.Adj x y <;> simp only [hadj, ↓reduceIte] <;>
      field_simp [hv0, hrs0, hden_ne] <;> ring

/-- Equivalence of the adjacent spherical cosine `β` with `r / k`. -/
theorem IsSRGWith.sphericalCosine_adj_eq (h : G.IsSRGWith v k lam mu) {r s : ℝ}
    (hv : 0 < v) (hrs : r ≠ s) (hrk : r ≠ (k : ℝ)) (hk : 0 < k)
    (hsum : r + s = (lam : ℝ) - (mu : ℝ)) (hprod : r * s = (mu : ℝ) - (k : ℝ))
    (hd : 0 < Module.finrank ℝ (G.adjEuclideanEigenspace r)) :
    ((v : ℝ) - ((k : ℝ) - s)) / (-s * ((v : ℝ) - 1) - (k : ℝ)) = r / (k : ℝ) := by
  apply (div_eq_div_iff (srg_den_ne_zero h hv hrs hrk hsum hprod hd)
    (Nat.cast_ne_zero.mpr hk.ne')).mpr
  linear_combination srg_mu_mul_verts h hv hsum hprod + (v : ℝ) * hprod

/-- Equivalence of the non-adjacent spherical cosine `α` with `-(r + 1) / (v - k - 1)`. -/
theorem IsSRGWith.sphericalCosine_nonadj_eq (h : G.IsSRGWith v k lam mu) {r s : ℝ}
    (hv : 0 < v) (hrs : r ≠ s) (hrk : r ≠ (k : ℝ)) (hklt : k + 1 < v)
    (hsum : r + s = (lam : ℝ) - (mu : ℝ)) (hprod : r * s = (mu : ℝ) - (k : ℝ))
    (hd : 0 < Module.finrank ℝ (G.adjEuclideanEigenspace r)) :
    -((k : ℝ) - s) / (-s * ((v : ℝ) - 1) - (k : ℝ)) = -(r + 1) / ((v : ℝ) - (k : ℝ) - 1) := by
  have hvk0 : (v : ℝ) - (k : ℝ) - 1 ≠ 0 := by
    have hlt : (k : ℝ) + 1 < (v : ℝ) := by exact_mod_cast hklt
    linarith
  apply (div_eq_div_iff (srg_den_ne_zero h hv hrs hrk hsum hprod hd) hvk0).mpr
  linear_combination -srg_mu_mul_verts h hv hsum hprod - (v : ℝ) * hprod

/-- Pairwise spherical inner product in ratio form (`β = r / k`, `α = -(r + 1) / (v - k - 1)`). -/
theorem IsSRGWith.inner_srgSphericalVec_eq_ratio (h : G.IsSRGWith v k lam mu) {r s : ℝ}
    (hv : 0 < v) (hrs : r ≠ s) (hrk : r ≠ (k : ℝ)) (hk : 0 < k) (hklt : k + 1 < v)
    (hsum : r + s = (lam : ℝ) - (mu : ℝ)) (hprod : r * s = (mu : ℝ) - (k : ℝ))
    (hd : 0 < Module.finrank ℝ (G.adjEuclideanEigenspace r)) (x y : V) :
    ⟪G.srgSphericalVec r x, G.srgSphericalVec r y⟫_ℝ =
      if x = y then 1 else if G.Adj x y then r / (k : ℝ)
      else -(r + 1) / ((v : ℝ) - (k : ℝ) - 1) := by
  rw [h.inner_srgSphericalVec hv hrs hrk hsum hprod hd x y,
    h.sphericalCosine_adj_eq hv hrs hrk hk hsum hprod hd,
    h.sphericalCosine_nonadj_eq hv hrs hrk hklt hsum hprod hd]

/-- Pairwise spherical inner product formula at `s = -(m : ℝ)`. -/
theorem IsSRGWith.inner_srgSphericalVec_of_neg_nat (h : G.IsSRGWith v k lam mu) {r : ℝ} {m : ℕ}
    (hv : 0 < v) (hrm : r ≠ -(m : ℝ)) (hrk : r ≠ (k : ℝ))
    (hsum : r + -(m : ℝ) = (lam : ℝ) - (mu : ℝ))
    (hprod : r * -(m : ℝ) = (mu : ℝ) - (k : ℝ))
    (hd : 0 < Module.finrank ℝ (G.adjEuclideanEigenspace r)) (x y : V) :
    ⟪G.srgSphericalVec r x, G.srgSphericalVec r y⟫_ℝ =
      if x = y then 1
      else if G.Adj x y then
        ((v : ℝ) - (k : ℝ) - (m : ℝ)) / ((m : ℝ) * (v : ℝ) - (k : ℝ) - (m : ℝ))
      else -((k : ℝ) + (m : ℝ)) / ((m : ℝ) * (v : ℝ) - (k : ℝ) - (m : ℝ)) := by
  rw [h.inner_srgSphericalVec hv hrm hrk hsum hprod hd x y]
  by_cases hxy : x = y
  · simp [hxy]
  · by_cases hadj : G.Adj x y <;> simp only [hxy, hadj, ↓reduceIte] <;> ring

/-- Equivalence of both cosine expressions at `s = -(m : ℝ)` with `r / k` and
`-(r + 1) / (v - k - 1)`. -/
theorem IsSRGWith.sphericalCosines_of_neg_nat_eq (h : G.IsSRGWith v k lam mu) {r : ℝ} {m : ℕ}
    (hv : 0 < v) (hrm : r ≠ -(m : ℝ)) (hrk : r ≠ (k : ℝ)) (hk : 0 < k) (hklt : k + 1 < v)
    (hsum : r + -(m : ℝ) = (lam : ℝ) - (mu : ℝ))
    (hprod : r * -(m : ℝ) = (mu : ℝ) - (k : ℝ))
    (hd : 0 < Module.finrank ℝ (G.adjEuclideanEigenspace r)) :
    ((v : ℝ) - (k : ℝ) - (m : ℝ)) / ((m : ℝ) * (v : ℝ) - (k : ℝ) - (m : ℝ)) =
        r / (k : ℝ) ∧
      -((k : ℝ) + (m : ℝ)) / ((m : ℝ) * (v : ℝ) - (k : ℝ) - (m : ℝ)) =
        -(r + 1) / ((v : ℝ) - (k : ℝ) - 1) :=
  ⟨by rw [← h.sphericalCosine_adj_eq hv hrm hrk hk hsum hprod hd]; ring,
    by rw [← h.sphericalCosine_nonadj_eq hv hrm hrk hklt hsum hprod hd]; ring⟩

/-- Pairwise spherical inner product formula at least eigenvalue `s = -3`. -/
theorem IsSRGWith.inner_srgSphericalVec_of_neg_three (h : G.IsSRGWith v k lam mu) {r : ℝ}
    (hv : 0 < v) (hr3 : r ≠ -3) (hrk : r ≠ (k : ℝ))
    (hsum : r + (-3) = (lam : ℝ) - (mu : ℝ)) (hprod : r * (-3) = (mu : ℝ) - (k : ℝ))
    (hd : 0 < Module.finrank ℝ (G.adjEuclideanEigenspace r)) (x y : V) :
    ⟪G.srgSphericalVec r x, G.srgSphericalVec r y⟫_ℝ =
      if x = y then 1
      else if G.Adj x y then ((v : ℝ) - (k : ℝ) - 3) / (3 * (v : ℝ) - (k : ℝ) - 3)
      else -((k : ℝ) + 3) / (3 * (v : ℝ) - (k : ℝ) - 3) := by
  simpa using h.inner_srgSphericalVec_of_neg_nat hv (m := 3)
    (by simpa using hr3) hrk (by simpa using hsum) (by simpa using hprod) hd x y

/-- **Zero-sum property of spherical vectors**: `∑ x : V, G.srgSphericalVec r x = 0`. -/
theorem IsSRGWith.sum_srgSphericalVec_eq_zero (h : G.IsSRGWith v k lam mu) {r s : ℝ}
    (hv : 0 < v) (hrs : r ≠ s) (hrk : r ≠ (k : ℝ))
    (hsum : r + s = (lam : ℝ) - (mu : ℝ)) (hprod : r * s = (mu : ℝ) - (k : ℝ)) :
    ∑ x : V, G.srgSphericalVec r x = 0 := by
  apply (G.adjEuclideanEigenspace r).injective_subtype
  rw [map_sum, map_zero]; ext y; rw [PiLp.zero_apply]
  let c : ℝ := (Real.sqrt ((-s * ((v : ℝ) - 1) - (k : ℝ)) / ((v : ℝ) * (r - s))))⁻¹
  have hsum_y : WithLp.ofLp (∑ x : V, (G.srgSphericalVec r x : EuclideanSpace ℝ V)) y =
      c * (G.spectralProj r *ᵥ (fun _ : V ↦ (1 : ℝ))) y := by
    rw [WithLp.ofLp_sum, Finset.sum_apply,
      show c * (G.spectralProj r *ᵥ (fun _ : V ↦ (1 : ℝ))) y =
        ∑ x : V, c * G.spectralProj r y x by simp [Matrix.mulVec, dotProduct, Finset.mul_sum]]
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [G.srgSphericalVec_apply, h.spectralProj_diag hv hrs hrk hsum hprod]
  have hproj_ones : G.spectralProj r *ᵥ (fun _ : V ↦ (1 : ℝ)) = 0 := by
    have hmul := G.spectralProj_mulVec_eq_smul r (fun _ : V ↦ (1 : ℝ))
    have hones : (fun _ : V ↦ (k : ℝ)) = (k : ℝ) • fun _ : V ↦ (1 : ℝ) :=
      funext fun _ ↦ (mul_one _).symm
    have hcomm : G.adjMatrix ℝ *ᵥ (G.spectralProj r *ᵥ (fun _ : V ↦ (1 : ℝ))) =
        (k : ℝ) • (G.spectralProj r *ᵥ (fun _ : V ↦ (1 : ℝ))) := by
      rw [Matrix.mulVec_mulVec, G.adjMatrix_mul_spectralProj, ← G.spectralProj_mul_adjMatrix,
        ← Matrix.mulVec_mulVec, h.adjMatrix_mulVec_ones, hones, Matrix.mulVec_smul]
    have hdiff : ((k : ℝ) - r) • (G.spectralProj r *ᵥ (fun _ : V ↦ (1 : ℝ))) = 0 := by
      rw [sub_smul, ← hcomm, hmul, sub_self]
    exact (smul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hrk.symm)
  change WithLp.ofLp (∑ x : V, (G.srgSphericalVec r x : EuclideanSpace ℝ V)) y = 0
  rw [hsum_y, hproj_ones, Pi.zero_apply, mul_zero]

/-- Induced subgraph Gram matrix on `Fin n` for a `(v, k, lam, mu)`-SRG. -/
theorem IsSRGWith.gram_srgSphericalVec_comp_embedding {n : ℕ}
    (h : G.IsSRGWith v k lam mu) {H : SimpleGraph (Fin n)} [DecidableRel H.Adj] (φ : H ↪g G)
    {r s : ℝ} (hv : 0 < v) (hrs : r ≠ s) (hrk : r ≠ (k : ℝ))
    (hsum : r + s = (lam : ℝ) - (mu : ℝ)) (hprod : r * s = (mu : ℝ) - (k : ℝ))
    (hd : 0 < Module.finrank ℝ (G.adjEuclideanEigenspace r)) :
    let β := ((v : ℝ) - ((k : ℝ) - s)) / (-s * ((v : ℝ) - 1) - (k : ℝ))
    let α := -((k : ℝ) - s) / (-s * ((v : ℝ) - 1) - (k : ℝ))
    Matrix.gram ℝ (fun i : Fin n ↦ G.srgSphericalVec r (φ i)) =
      (1 - α) • (1 : Matrix (Fin n) (Fin n) ℝ) + α • Matrix.of (fun _ _ ↦ 1) +
        (β - α) • H.adjMatrix ℝ :=
  G.gram_srgSphericalVec_comp_embedding φ (h.inner_srgSphericalVec hv hrs hrk hsum hprod hd)

end SphericalEmbeddingSRG

/-! ### 4. Shifted Integral Gram Matrix and Euclidean Lattice Realization -/

section ShiftedGramDefs

variable {V : Type*} [DecidableEq V]

/-- The **shifted integral Gram matrix** `B_ℤ = G.adjMatrix ℤ + m • I` with shift `m`. -/
def srgShiftedGramInt (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) : Matrix V V ℤ :=
  G.adjMatrix ℤ + (m : ℤ) • (1 : Matrix V V ℤ)

/-- Definitional expansion of `SimpleGraph.srgShiftedGramInt`. -/
theorem srgShiftedGramInt_def (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) :
    G.srgShiftedGramInt m = G.adjMatrix ℤ + (m : ℤ) • (1 : Matrix V V ℤ) := rfl

@[simp, grind =]
theorem srgShiftedGramInt_apply (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) (x y : V) :
    G.srgShiftedGramInt m x y = if x = y then (m : ℤ) else if G.Adj x y then 1 else 0 := by
  rw [srgShiftedGramInt_def, Matrix.add_apply, Matrix.smul_apply, adjMatrix_apply,
    Matrix.one_apply, smul_eq_mul]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp [hxy]

/-- `G.srgShiftedGramInt m` is symmetric. -/
theorem srgShiftedGramInt_transpose (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) :
    (G.srgShiftedGramInt m)ᵀ = G.srgShiftedGramInt m := by
  ext x y; simp [srgShiftedGramInt_apply, adj_comm, eq_comm]

end ShiftedGramDefs

section ShiftedLatticeCore

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The **Euclidean lattice basis vector** `b_x ∈ WithLp 2 (G.adjEuclideanEigenspace r × ℝ)`
realizing `B_ℤ = A + m • I` with centroid weight `ρ = (k + m) / v`. -/
noncomputable def srgIntegralVec (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℝ) (m v k : ℕ)
    (x : V) : WithLp 2 (G.adjEuclideanEigenspace r × ℝ) :=
  WithLp.toLp 2 (Real.sqrt ((m : ℝ) - ((k : ℝ) + (m : ℝ)) / (v : ℝ)) • G.srgSphericalVec r x,
    Real.sqrt (((k : ℝ) + (m : ℝ)) / (v : ℝ)))

/-- Definitional expansion of `SimpleGraph.srgIntegralVec`. -/
theorem srgIntegralVec_def (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℝ) (m v k : ℕ) (x : V) :
    G.srgIntegralVec r m v k x = WithLp.toLp 2
      (Real.sqrt ((m : ℝ) - ((k : ℝ) + (m : ℝ)) / (v : ℝ)) • G.srgSphericalVec r x,
        Real.sqrt (((k : ℝ) + (m : ℝ)) / (v : ℝ))) := rfl

@[simp, grind =]
theorem srgIntegralVec_fst (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℝ) (m v k : ℕ) (x : V) :
    (G.srgIntegralVec r m v k x).fst =
      Real.sqrt ((m : ℝ) - ((k : ℝ) + (m : ℝ)) / (v : ℝ)) • G.srgSphericalVec r x := rfl

@[simp, grind =]
theorem srgIntegralVec_snd (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℝ) (m v k : ℕ) (x : V) :
    (G.srgIntegralVec r m v k x).snd =
      Real.sqrt (((k : ℝ) + (m : ℝ)) / (v : ℝ)) := rfl

/-- The **centroid vector** `δ = (0, √ρ)` in `WithLp 2 (G.adjEuclideanEigenspace r × ℝ)`. -/
noncomputable def srgIntegralCentroid (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℝ)
    (m v k : ℕ) : WithLp 2 (G.adjEuclideanEigenspace r × ℝ) :=
  WithLp.toLp 2 (0, Real.sqrt (((k : ℝ) + (m : ℝ)) / (v : ℝ)))

/-- Definitional expansion of `SimpleGraph.srgIntegralCentroid`. -/
theorem srgIntegralCentroid_def (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℝ) (m v k : ℕ) :
    G.srgIntegralCentroid r m v k =
      WithLp.toLp 2 (0, Real.sqrt (((k : ℝ) + (m : ℝ)) / (v : ℝ))) := rfl

@[simp, grind =]
theorem srgIntegralCentroid_fst (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℝ) (m v k : ℕ) :
    (G.srgIntegralCentroid r m v k).fst = 0 := rfl

@[simp, grind =]
theorem srgIntegralCentroid_snd (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℝ) (m v k : ℕ) :
    (G.srgIntegralCentroid r m v k).snd =
      Real.sqrt (((k : ℝ) + (m : ℝ)) / (v : ℝ)) := rfl

/-- Inner product `⟪b_x, δ⟫ = (k + m) / v`. -/
theorem inner_srgIntegralVec_srgIntegralCentroid (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℝ) (m v k : ℕ) (x : V) :
    ⟪G.srgIntegralVec r m v k x, G.srgIntegralCentroid r m v k⟫_ℝ =
      ((k : ℝ) + (m : ℝ)) / (v : ℝ) := by
  rw [WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_fst, WithLp.ofLp_snd, WithLp.ofLp_snd,
    G.srgIntegralVec_fst, G.srgIntegralCentroid_fst, inner_zero_right, zero_add,
    G.srgIntegralVec_snd, G.srgIntegralCentroid_snd, RCLike.inner_apply, conj_trivial,
    Real.mul_self_sqrt (by positivity)]

/-- Squared Euclidean norm `‖δ‖ ^ 2 = (k + m) / v`. -/
theorem norm_sq_srgIntegralCentroid (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℝ) (m v k : ℕ) :
    ‖G.srgIntegralCentroid r m v k‖ ^ 2 = ((k : ℝ) + (m : ℝ)) / (v : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd,
    G.srgIntegralCentroid_fst, inner_zero_left, zero_add, G.srgIntegralCentroid_snd,
    RCLike.inner_apply, conj_trivial, Real.mul_self_sqrt (by positivity)]

/-- Inner product `⟪∑ x, w x • b_x, δ⟫ = ρ * τ`. -/
theorem inner_sum_srgIntegralVec_srgIntegralCentroid (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℝ) (m v k : ℕ) (w : V → ℤ) :
    ⟪∑ x : V, (w x : ℝ) • G.srgIntegralVec r m v k x, G.srgIntegralCentroid r m v k⟫_ℝ =
      (((k : ℝ) + (m : ℝ)) / (v : ℝ)) * ((∑ x : V, w x : ℤ) : ℝ) := by
  rw [sum_inner, Int.cast_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [inner_smul_left, conj_trivial, G.inner_srgIntegralVec_srgIntegralCentroid]; ring

/-- Representation-independence of `τ = ∑ x, w x` from `q = ∑ x, w x • b_x`. -/
theorem sum_eq_of_sum_srgIntegralVec_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℝ) {m v k : ℕ} (hv : 0 < v) (hkm : 0 < k + m) {w₁ w₂ : V → ℤ}
    (hq : ∑ x : V, (w₁ x : ℝ) • G.srgIntegralVec r m v k x =
      ∑ x : V, (w₂ x : ℝ) • G.srgIntegralVec r m v k x) : ∑ x : V, w₁ x = ∑ x : V, w₂ x := by
  have hinner := congrArg (fun u ↦ ⟪u, G.srgIntegralCentroid r m v k⟫_ℝ) hq
  rw [G.inner_sum_srgIntegralVec_srgIntegralCentroid,
    G.inner_sum_srgIntegralVec_srgIntegralCentroid] at hinner
  have hrho_ne : ((k : ℝ) + (m : ℝ)) / (v : ℝ) ≠ 0 :=
    (div_pos (by exact_mod_cast hkm) (Nat.cast_pos.mpr hv)).ne'
  exact_mod_cast mul_left_cancel₀ hrho_ne hinner

/-- **Parity congruence**: when `Odd (m : ℤ)` (in particular for `m = 3`), `Even (Q - τ)`. -/
theorem even_srgShiftedQuadForm_sub_sum (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ}
    (hm_odd : Odd (m : ℤ)) (w : V → ℤ) :
    Even (w ⬝ᵥ (G.srgShiftedGramInt m *ᵥ w) - ∑ x : V, w x) := by
  have hexp : w ⬝ᵥ (G.srgShiftedGramInt m *ᵥ w) =
      w ⬝ᵥ (G.adjMatrix ℤ *ᵥ w) + (m : ℤ) * ∑ x : V, (w x) ^ 2 := by
    rw [srgShiftedGramInt_def, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]; congr 1; simp [dotProduct, sq]
  have hadj_even : Even (w ⬝ᵥ (G.adjMatrix ℤ *ᵥ w)) := by
    let e := Fintype.equivFin V
    have hsplit : ∀ x y : V, w x * (G.adjMatrix ℤ x y * w y) =
        (if G.Adj x y ∧ e x < e y then w x * w y else 0) +
        (if G.Adj x y ∧ e y < e x then w x * w y else 0) := fun x y ↦ by
      by_cases hxy : G.Adj x y
      · rcases lt_trichotomy (e x) (e y) with hlt | heq | hgt
        · simp [adjMatrix_apply, hxy, hlt, hlt.not_gt]
        · exact (G.loopless.irrefl x (e.injective heq ▸ hxy)).elim
        · simp [adjMatrix_apply, hxy, hgt, hgt.not_gt]
      · simp [adjMatrix_apply, hxy]
    have hsym : ∑ x : V, ∑ y : V, (if G.Adj x y ∧ e y < e x then w x * w y else 0) =
        ∑ x : V, ∑ y : V, (if G.Adj x y ∧ e x < e y then w x * w y else 0) := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by simp [adj_comm, mul_comm]
    refine ⟨∑ x : V, ∑ y : V, (if G.Adj x y ∧ e x < e y then w x * w y else 0), ?_⟩
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, hsplit, Finset.sum_add_distrib, hsym]
  obtain ⟨t, ht⟩ := hm_odd; obtain ⟨u, hu⟩ := hadj_even
  obtain ⟨s, hs⟩ : Even (∑ x : V, ((w x) ^ 2 - w x)) := by
    refine Finset.sum_induction _ Even (fun _ _ ha hb ↦ ha.add hb) Even.zero fun x _ ↦ ?_
    rw [show (w x) ^ 2 - w x = w x * (w x - 1) by ring]
    rcases Int.even_or_odd (w x) with he | ho
    · exact he.mul_right _
    · exact (ho.sub_odd odd_one).mul_left _
  have hsum_sub : ∑ x : V, (w x) ^ 2 - ∑ x : V, w x = s + s := by
    rw [← Finset.sum_sub_distrib, hs]
  refine ⟨u + t * ∑ x : V, (w x) ^ 2 + s, ?_⟩; rw [hexp, hu, ht]; linarith

/-- Modular congruence form: when `Odd (m : ℤ)`, `Q ≡ τ [ZMOD 2]`. -/
theorem srgShiftedQuadForm_modEq_two (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ}
    (hm_odd : Odd (m : ℤ)) (w : V → ℤ) :
    w ⬝ᵥ (G.srgShiftedGramInt m *ᵥ w) ≡ ∑ x : V, w x [ZMOD 2] := by
  rw [Int.modEq_iff_dvd]; obtain ⟨k', hk'⟩ := G.even_srgShiftedQuadForm_sub_sum hm_odd w
  exact ⟨-k', by linarith⟩

/-- **Integrality gap nonnegativity**: `0 ≤ ∑ x : V, z x * (z x - 1)`. -/
theorem sum_mul_sub_one_srgShiftedGramInt_mulVec_nonneg (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : ℕ) (w : V → ℤ) :
    0 ≤ ∑ x : V, (G.srgShiftedGramInt m *ᵥ w) x * ((G.srgShiftedGramInt m *ᵥ w) x - 1) := by
  refine Finset.sum_nonneg fun x _ ↦ ?_
  set a : ℤ := (G.srgShiftedGramInt m *ᵥ w) x
  rcases le_or_gt a 0 with ha0 | ha1
  · exact mul_nonneg_of_nonpos_of_nonpos ha0 (by omega)
  · exact mul_nonneg (by omega) (by omega)

end ShiftedLatticeCore

section ShiftedIntegralLattice

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {v k lam mu m : ℕ}

/-- **Integral Gram inner product identity**: `⟪b_x, b_y⟫ = (B_ℤ x y : ℝ)`. -/
theorem IsSRGWith.inner_srgIntegralVec (h : G.IsSRGWith v k lam mu) {r : ℝ}
    (hv : 0 < v) (hm : 1 ≤ m) (hrm : r ≠ -(m : ℝ)) (hrk : r ≠ (k : ℝ))
    (hsum : r + -(m : ℝ) = (lam : ℝ) - (mu : ℝ))
    (hprod : r * -(m : ℝ) = (mu : ℝ) - (k : ℝ))
    (hd : 0 < Module.finrank ℝ (G.adjEuclideanEigenspace r)) (x y : V) :
    ⟪G.srgIntegralVec r m v k x, G.srgIntegralVec r m v k y⟫_ℝ =
      (G.srgShiftedGramInt m x y : ℝ) := by
  have hv0 : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hv.ne'
  have hrho_nonneg : 0 ≤ ((k : ℝ) + (m : ℝ)) / (v : ℝ) := by positivity
  have hm_sub_pos : 0 < (m : ℝ) * (v : ℝ) - (k : ℝ) - (m : ℝ) := by
    have hd_pos : (0 : ℝ) < (Module.finrank ℝ (G.adjEuclideanEigenspace r) : ℝ) :=
      Nat.cast_pos.mpr hd
    rw [h.finrank_adjEuclideanEigenspace_eq hv hrm hrk hsum hprod] at hd_pos
    have hklt : (k : ℝ) + 1 ≤ (v : ℝ) := by exact_mod_cast h.deg_lt_verts hv
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
    by_cases hlt : -(m : ℝ) < r
    · linarith [(div_pos_iff_of_pos_right (by linarith : 0 < r - -(m : ℝ))).mp hd_pos]
    · have hr_lt : r < -(m : ℝ) := lt_of_le_of_ne (not_lt.mp hlt) hrm
      have hnum : 0 ≤ -(-(m : ℝ)) * ((v : ℝ) - 1) - (k : ℝ) := by nlinarith
      have hnonpos := div_nonpos_of_nonneg_of_nonpos hnum (by linarith : r - -(m : ℝ) ≤ 0)
      linarith
  have hsub_nonneg : 0 ≤ (m : ℝ) - ((k : ℝ) + (m : ℝ)) / (v : ℝ) := by
    rw [sub_nonneg, div_le_iff₀ (Nat.cast_pos.mpr hv)]; linarith
  have hden_ne : (m : ℝ) * (v : ℝ) - (k : ℝ) - (m : ℝ) ≠ 0 := hm_sub_pos.ne'
  rw [WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_fst, WithLp.ofLp_snd, WithLp.ofLp_snd,
    G.srgIntegralVec_fst, G.srgIntegralVec_fst, G.srgIntegralVec_snd, G.srgIntegralVec_snd,
    inner_smul_left, inner_smul_right, RCLike.inner_apply, conj_trivial, conj_trivial, ← mul_assoc,
    Real.mul_self_sqrt hsub_nonneg, Real.mul_self_sqrt hrho_nonneg,
    h.inner_srgSphericalVec_of_neg_nat hv hrm hrk hsum hprod hd x y, G.srgShiftedGramInt_apply]
  by_cases hxy : x = y
  · subst hxy; simp only [↓reduceIte, Int.cast_natCast]; ring
  · by_cases hadj : G.Adj x y <;>
      simp only [hxy, hadj, ↓reduceIte, Int.cast_one, Int.cast_zero] <;>
      field_simp [hv0, hden_ne] <;> ring

/-- **Centroid formula**: `δ = v⁻¹ • ∑ x : V, b_x`. -/
theorem IsSRGWith.srgIntegralCentroid_eq_smul_sum (h : G.IsSRGWith v k lam mu) {r : ℝ}
    (hv : 0 < v) (hrm : r ≠ -(m : ℝ)) (hrk : r ≠ (k : ℝ))
    (hsum : r + -(m : ℝ) = (lam : ℝ) - (mu : ℝ))
    (hprod : r * -(m : ℝ) = (mu : ℝ) - (k : ℝ)) :
    G.srgIntegralCentroid r m v k = (v : ℝ)⁻¹ • ∑ x : V, G.srgIntegralVec r m v k x := by
  have hv0 : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hv.ne'
  apply WithLp.ofLp_injective 2; ext
  · simp only [WithLp.ofLp_fst, G.srgIntegralCentroid_fst, WithLp.ofLp_smul, WithLp.ofLp_sum,
      Prod.smul_fst, Prod.fst_sum, G.srgIntegralVec_fst, ← Finset.smul_sum,
      h.sum_srgSphericalVec_eq_zero hv hrm hrk hsum hprod, smul_zero]
  · simp only [WithLp.ofLp_snd, G.srgIntegralCentroid_snd, WithLp.ofLp_smul, WithLp.ofLp_sum,
      Prod.smul_snd, Prod.snd_sum, G.srgIntegralVec_snd, Finset.sum_const, Finset.card_univ,
      h.card, nsmul_eq_mul, smul_eq_mul]; field_simp [hv0]

/-- **Shifted Bose–Mesner quadratic identity**: `B ^ 2 = (r + m) • B + mu • J`. -/
theorem IsSRGWith.shiftedAdjMatrix_sq_eq (h : G.IsSRGWith v k lam mu) {r : ℝ}
    (hsum : r + -(m : ℝ) = (lam : ℝ) - (mu : ℝ))
    (hprod : r * -(m : ℝ) = (mu : ℝ) - (k : ℝ)) :
    (G.adjMatrix ℝ + (m : ℝ) • (1 : Matrix V V ℝ)) ^ 2 =
      (r + (m : ℝ)) • (G.adjMatrix ℝ + (m : ℝ) • (1 : Matrix V V ℝ)) +
        (mu : ℝ) • Matrix.of (fun _ _ ↦ 1) := by
  rw [adjMatrix_add_smul_sq, h.adjMatrix_sq_eq]; ext x y
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination -(G.adjMatrix ℝ x y) * hsum + ((1 : Matrix V V ℝ) x y) * hprod

/-- **Centered shifted idempotent identity**: `(B - ρ • J) ^ 2 = (r + m) • (B - ρ • J)`. -/
theorem IsSRGWith.shiftedAdjMatrix_sub_ones_sq_eq (h : G.IsSRGWith v k lam mu) {r : ℝ}
    (hv : 0 < v) (hsum : r + -(m : ℝ) = (lam : ℝ) - (mu : ℝ))
    (hprod : r * -(m : ℝ) = (mu : ℝ) - (k : ℝ)) :
    let B := G.adjMatrix ℝ + (m : ℝ) • (1 : Matrix V V ℝ)
    let ρ := ((k : ℝ) + (m : ℝ)) / (v : ℝ)
    let J : Matrix V V ℝ := Matrix.of (fun _ _ ↦ 1)
    (B - ρ • J) ^ 2 = (r + (m : ℝ)) • (B - ρ • J) := by
  intro B ρ J; have hv0 : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hv.ne'
  have hBJ : B * J = ((k : ℝ) + (m : ℝ)) • J := by
    change (G.adjMatrix ℝ + (m : ℝ) • (1 : Matrix V V ℝ)) * Matrix.of (fun _ _ ↦ 1) =
      ((k : ℝ) + (m : ℝ)) • Matrix.of (fun _ _ ↦ 1)
    rw [Matrix.add_mul, h.adjMatrix_mul_ones, Matrix.smul_mul, Matrix.one_mul, ← add_smul]
  have hJB : J * B = ((k : ℝ) + (m : ℝ)) • J := by
    change Matrix.of (fun _ _ ↦ (1 : ℝ)) * (G.adjMatrix ℝ + (m : ℝ) • (1 : Matrix V V ℝ)) =
      ((k : ℝ) + (m : ℝ)) • Matrix.of (fun _ _ ↦ 1)
    rw [Matrix.mul_add, h.ones_mul_adjMatrix, Matrix.mul_smul, Matrix.mul_one, ← add_smul]
  have hB2 : B ^ 2 = (r + (m : ℝ)) • B + (mu : ℝ) • J := h.shiftedAdjMatrix_sq_eq hsum hprod
  have hexp : (B - ρ • J) ^ 2 = B ^ 2 - ρ • (B * J) - ρ • (J * B) + (ρ * ρ) • (J * J) := by
    rw [sq, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    ext x y; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, ← sq]; ring
  rw [hexp, hB2, hBJ, hJB, h.ones_mul_ones]; ext x y
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, ρ, J,
    Matrix.of_apply, mul_one]; field_simp [hv0]; linear_combination srg_mu_mul_verts h hv hsum hprod

/-- Integer Bose–Mesner identity `B_ℤ ^ 2 = (r_ℤ + m) • B_ℤ + mu • J`. -/
theorem IsSRGWith.srgShiftedGramInt_sq_eq (h : G.IsSRGWith v k lam mu) :
    let r_int : ℤ := (lam : ℤ) - (mu : ℤ) + (m : ℤ)
    (k : ℤ) = (m : ℤ) * r_int + (mu : ℤ) →
      (G.srgShiftedGramInt m) ^ 2 = (r_int + (m : ℤ)) • G.srgShiftedGramInt m +
        (mu : ℤ) • Matrix.of (fun _ _ ↦ (1 : ℤ)) := by
  intro r_int hk_eq
  rw [srgShiftedGramInt_def, adjMatrix_add_smul_sq, h.adjMatrix_sq_eq (R := ℤ)]; ext x y
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, r_int]
  linear_combination ((1 : Matrix V V ℤ) x y) * hk_eq

/-- Action of `G.srgShiftedGramInt m` on the all-ones vector equals `(k + m) • 1`. -/
theorem IsSRGWith.srgShiftedGramInt_mulVec_ones (h : G.IsSRGWith v k lam mu) :
    G.srgShiftedGramInt m *ᵥ (fun _ : V ↦ (1 : ℤ)) = fun _ ↦ (k : ℤ) + (m : ℤ) := by
  funext x; rw [srgShiftedGramInt_def, Matrix.add_mulVec, h.adjMatrix_mulVec_ones,
    Matrix.smul_mulVec, Matrix.one_mulVec]; simp

/-- **Lattice quadratic form equals squared Euclidean norm**. -/
theorem IsSRGWith.norm_sq_sum_srgIntegralVec (h : G.IsSRGWith v k lam mu) {r : ℝ}
    (hv : 0 < v) (hm : 1 ≤ m) (hrm : r ≠ -(m : ℝ)) (hrk : r ≠ (k : ℝ))
    (hsum : r + -(m : ℝ) = (lam : ℝ) - (mu : ℝ))
    (hprod : r * -(m : ℝ) = (mu : ℝ) - (k : ℝ))
    (hd : 0 < Module.finrank ℝ (G.adjEuclideanEigenspace r)) (w : V → ℤ) :
    ((w ⬝ᵥ (G.srgShiftedGramInt m *ᵥ w) : ℤ) : ℝ) =
      ‖∑ x : V, (w x : ℝ) • G.srgIntegralVec r m v k x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner, dotProduct]; push_cast
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [inner_sum, Matrix.mulVec, dotProduct, Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [inner_smul_left, inner_smul_right, conj_trivial,
    h.inner_srgIntegralVec hv hm hrm hrk hsum hprod hd x y]; push_cast; ring

/-- Nonnegativity of the integral quadratic form `Q = w ⬝ᵥ (B_ℤ *ᵥ w)`. -/
theorem IsSRGWith.srgShiftedQuadForm_nonneg (h : G.IsSRGWith v k lam mu) {r : ℝ}
    (hv : 0 < v) (hm : 1 ≤ m) (hrm : r ≠ -(m : ℝ)) (hrk : r ≠ (k : ℝ))
    (hsum : r + -(m : ℝ) = (lam : ℝ) - (mu : ℝ))
    (hprod : r * -(m : ℝ) = (mu : ℝ) - (k : ℝ))
    (hd : 0 < Module.finrank ℝ (G.adjEuclideanEigenspace r)) (w : V → ℤ) :
    0 ≤ w ⬝ᵥ (G.srgShiftedGramInt m *ᵥ w) := by
  have hcast : (0 : ℝ) ≤ ((w ⬝ᵥ (G.srgShiftedGramInt m *ᵥ w) : ℤ) : ℝ) := by
    rw [h.norm_sq_sum_srgIntegralVec hv hm hrm hrk hsum hprod hd w]; exact sq_nonneg _
  exact_mod_cast hcast

/-- Inner product `⟪∑ y, w y • b_y, b_x⟫ = ((B_ℤ *ᵥ w) x : ℝ)`. -/
theorem IsSRGWith.inner_sum_srgIntegralVec (h : G.IsSRGWith v k lam mu) {r : ℝ}
    (hv : 0 < v) (hm : 1 ≤ m) (hrm : r ≠ -(m : ℝ)) (hrk : r ≠ (k : ℝ))
    (hsum : r + -(m : ℝ) = (lam : ℝ) - (mu : ℝ))
    (hprod : r * -(m : ℝ) = (mu : ℝ) - (k : ℝ))
    (hd : 0 < Module.finrank ℝ (G.adjEuclideanEigenspace r)) (w : V → ℤ) (x : V) :
    ⟪∑ y : V, (w y : ℝ) • G.srgIntegralVec r m v k y, G.srgIntegralVec r m v k x⟫_ℝ =
      ((G.srgShiftedGramInt m *ᵥ w) x : ℝ) := by
  rw [sum_inner, Matrix.mulVec, dotProduct, Int.cast_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [inner_smul_left, conj_trivial, h.inner_srgIntegralVec hv hm hrm hrk hsum hprod hd y x]
  have hsym := congrArg (fun M : Matrix V V ℤ ↦ M x y) (G.srgShiftedGramInt_transpose m)
  dsimp at hsym; rw [hsym]; push_cast; ring

/-- **First moment identity**: `∑ x : V, (B_ℤ *ᵥ w) x = (k + m) * ∑ x : V, w x`. -/
theorem IsSRGWith.sum_srgShiftedGramInt_mulVec (h : G.IsSRGWith v k lam mu) (w : V → ℤ) :
    ∑ x : V, (G.srgShiftedGramInt m *ᵥ w) x = ((k : ℤ) + (m : ℤ)) * ∑ x : V, w x := by
  have h1 : (fun _ : V ↦ (1 : ℤ)) ⬝ᵥ (G.srgShiftedGramInt m *ᵥ w) =
      (G.srgShiftedGramInt m *ᵥ (fun _ : V ↦ (1 : ℤ))) ⬝ᵥ w := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, G.srgShiftedGramInt_transpose]
  rw [h.srgShiftedGramInt_mulVec_ones] at h1; simpa [dotProduct, Finset.mul_sum] using h1

/-- **Second moment identity**: `∑ x : V, (z x) ^ 2 = (r_ℤ + m) * Q + mu * τ ^ 2`. -/
theorem IsSRGWith.sum_sq_srgShiftedGramInt_mulVec (h : G.IsSRGWith v k lam mu)
    (hk_eq : (k : ℤ) = (m : ℤ) * ((lam : ℤ) - (mu : ℤ) + (m : ℤ)) + (mu : ℤ))
    (w : V → ℤ) :
    let z := G.srgShiftedGramInt m *ᵥ w
    let Q := w ⬝ᵥ z
    let τ := ∑ x : V, w x
    let r_int : ℤ := (lam : ℤ) - (mu : ℤ) + (m : ℤ)
    ∑ x : V, (z x) ^ 2 = (r_int + (m : ℤ)) * Q + (mu : ℤ) * τ ^ 2 := by
  intro z Q τ r_int
  have hsq_dot : ∑ x : V, (z x) ^ 2 = w ⬝ᵥ ((G.srgShiftedGramInt m ^ 2) *ᵥ w) := by
    have hz_dot : ∑ x : V, (z x) ^ 2 = z ⬝ᵥ z := by simp [dotProduct, sq]
    rw [hz_dot]; change (G.srgShiftedGramInt m *ᵥ w) ⬝ᵥ (G.srgShiftedGramInt m *ᵥ w) = _
    rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, G.srgShiftedGramInt_transpose,
      Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ← sq]
  rw [hsq_dot, h.srgShiftedGramInt_sq_eq hk_eq, Matrix.add_mulVec, dotProduct_add,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul]; congr 2
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, one_mul, ← Finset.sum_mul, sq, τ]

/-- **Adjacency action**: `G.adjMatrix ℤ *ᵥ z = r_ℤ • z + (mu * τ) • 1`. -/
theorem IsSRGWith.adjMatrix_mulVec_srgShiftedGramInt_mulVec (h : G.IsSRGWith v k lam mu)
    (hk_eq : (k : ℤ) = (m : ℤ) * ((lam : ℤ) - (mu : ℤ) + (m : ℤ)) + (mu : ℤ))
    (w : V → ℤ) :
    let z := G.srgShiftedGramInt m *ᵥ w
    let τ := ∑ x : V, w x
    let r_int : ℤ := (lam : ℤ) - (mu : ℤ) + (m : ℤ)
    G.adjMatrix ℤ *ᵥ z = r_int • z + ((mu : ℤ) * τ) • (fun _ : V ↦ (1 : ℤ)) := by
  intro z τ r_int
  have hB2 := congrArg (fun M : Matrix V V ℤ ↦ M *ᵥ w) (h.srgShiftedGramInt_sq_eq hk_eq)
  have hlhs : (G.srgShiftedGramInt m ^ 2) *ᵥ w = G.adjMatrix ℤ *ᵥ z + (m : ℤ) • z := by
    rw [sq, ← Matrix.mulVec_mulVec]; change G.srgShiftedGramInt m *ᵥ z = _
    rw [srgShiftedGramInt_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hrhs : ((r_int + (m : ℤ)) • G.srgShiftedGramInt m +
      (mu : ℤ) • Matrix.of (fun _ _ ↦ (1 : ℤ))) *ᵥ w =
      (r_int + (m : ℤ)) • z + ((mu : ℤ) * τ) • (fun _ : V ↦ (1 : ℤ)) := by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]; congr 1
    funext x; simp [Matrix.mulVec, dotProduct, τ]
  rw [hlhs, hrhs] at hB2; funext x
  have hx := congrFun hB2 x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx ⊢; linarith

/-- Neighbor-sum form: `∑ y ∈ G.neighborFinset x, z y = r_ℤ * z x + mu * τ`. -/
theorem IsSRGWith.sum_neighborFinset_srgShiftedGramInt_mulVec (h : G.IsSRGWith v k lam mu)
    (hk_eq : (k : ℤ) = (m : ℤ) * ((lam : ℤ) - (mu : ℤ) + (m : ℤ)) + (mu : ℤ))
    (w : V → ℤ) (x : V) :
    let z := G.srgShiftedGramInt m *ᵥ w
    let τ := ∑ y : V, w y
    let r_int : ℤ := (lam : ℤ) - (mu : ℤ) + (m : ℤ)
    ∑ y ∈ G.neighborFinset x, z y = r_int * z x + (mu : ℤ) * τ := by
  intro z τ r_int
  have hx := congrFun (h.adjMatrix_mulVec_srgShiftedGramInt_mulVec hk_eq w) x
  have hadj_sum : (G.adjMatrix ℤ *ᵥ z) x = ∑ y ∈ G.neighborFinset x, z y := by
    simp only [Matrix.mulVec, dotProduct, adjMatrix_apply, ite_mul, one_mul, zero_mul,
      ← Finset.sum_filter]; congr 1; ext y; simp
  rw [← hadj_sum, hx]; simp [r_int, z, τ]

/-- **Cauchy–Schwarz lower bound**: `((k + m) / v) * τ ^ 2 ≤ Q`. -/
theorem IsSRGWith.mul_sq_le_srgShiftedQuadForm (h : G.IsSRGWith v k lam mu) {r : ℝ}
    (hv : 0 < v) (hm : 1 ≤ m) (hrm : r ≠ -(m : ℝ)) (hrk : r ≠ (k : ℝ))
    (hsum : r + -(m : ℝ) = (lam : ℝ) - (mu : ℝ))
    (hprod : r * -(m : ℝ) = (mu : ℝ) - (k : ℝ))
    (hd : 0 < Module.finrank ℝ (G.adjEuclideanEigenspace r)) (w : V → ℤ) :
    (((k : ℝ) + (m : ℝ)) / (v : ℝ)) * ((∑ x : V, w x : ℤ) : ℝ) ^ 2 ≤
      ((w ⬝ᵥ (G.srgShiftedGramInt m *ᵥ w) : ℤ) : ℝ) := by
  let q := ∑ x : V, (w x : ℝ) • G.srgIntegralVec r m v k x
  let δ := G.srgIntegralCentroid r m v k
  let ρ := ((k : ℝ) + (m : ℝ)) / (v : ℝ)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hrho_pos : 0 < ρ := div_pos (by linarith) (Nat.cast_pos.mpr hv)
  have hcs : |⟪q, δ⟫_ℝ| ^ 2 ≤ (‖q‖ * ‖δ‖) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm q δ) 2
  rw [sq_abs, mul_pow, G.inner_sum_srgIntegralVec_srgIntegralCentroid,
    G.norm_sq_srgIntegralCentroid, ← h.norm_sq_sum_srgIntegralVec hv hm hrm hrk hsum hprod hd w]
    at hcs
  change ρ * ((∑ x : V, w x : ℤ) : ℝ) ^ 2 ≤ _; nlinarith

/-- **Integrality gap identity**:
`∑ x : V, z x * (z x - 1) = (r_ℤ + m) * Q + mu * τ ^ 2 - (k + m) * τ`. -/
theorem IsSRGWith.sum_mul_sub_one_srgShiftedGramInt_mulVec_eq (h : G.IsSRGWith v k lam mu)
    (hk_eq : (k : ℤ) = (m : ℤ) * ((lam : ℤ) - (mu : ℤ) + (m : ℤ)) + (mu : ℤ))
    (w : V → ℤ) :
    let z := G.srgShiftedGramInt m *ᵥ w
    let Q := w ⬝ᵥ z
    let τ := ∑ x : V, w x
    let r_int : ℤ := (lam : ℤ) - (mu : ℤ) + (m : ℤ)
    ∑ x : V, z x * (z x - 1) =
      (r_int + (m : ℤ)) * Q + (mu : ℤ) * τ ^ 2 - ((k : ℤ) + (m : ℤ)) * τ := by
  intro z Q τ r_int
  have hsplit : ∑ x : V, z x * (z x - 1) = ∑ x : V, (z x) ^ 2 - ∑ x : V, z x := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsplit, h.sum_sq_srgShiftedGramInt_mulVec hk_eq w, h.sum_srgShiftedGramInt_mulVec w]

end ShiftedIntegralLattice

/-! ### 5. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Concrete `[Nontrivial]` positive witness: `(squareGridGraph (Fin 4))ᶜ` is a primitive SRG
with parameters `(16, 9, 4, 6)` and least eigenvalue `-3` (`r = 1`, multiplicity `d = 9`). -/
theorem isSRGWith_compl_squareGridGraph_fin_four :
    (squareGridGraph (Fin 4))ᶜ.IsSRGWith 16 9 4 6 := by
  have hgrid : (squareGridGraph (Fin 4)).IsSRGWith 16 6 2 2 := by
    simpa using isSRGWith_squareGridGraph (α := Fin 4) (by decide)
  simpa using hgrid.compl

/-- Both `(squareGridGraph (Fin 4))ᶜ` and its complement `squareGridGraph (Fin 4)` are
connected. -/
theorem connected_compl_squareGridGraph_fin_four :
    (squareGridGraph (Fin 4))ᶜ.Connected ∧ (squareGridGraph (Fin 4))ᶜᶜ.Connected := by
  have hsrg := isSRGWith_compl_squareGridGraph_fin_four
  exact ⟨hsrg.connected_of_pos (by decide) (by decide) (by decide),
    hsrg.connected_compl_of_pos (by decide) (by decide) (by decide)⟩

/-- On `(squareGridGraph (Fin 4))ᶜ`, the `1`-eigenspace has dimension `9`, every spherical vector
has norm `1`, and every lattice basis vector has squared norm `3`. -/
theorem finrank_adjEuclideanEigenspace_compl_squareGridGraph_fin_four :
    Module.finrank ℝ ((squareGridGraph (Fin 4))ᶜ.adjEuclideanEigenspace 1) = 9 ∧
      ∀ p : Fin 4 × Fin 4,
        ‖(squareGridGraph (Fin 4))ᶜ.srgSphericalVec 1 p‖ = 1 ∧
        ⟪(squareGridGraph (Fin 4))ᶜ.srgIntegralVec 1 3 16 9 p,
          (squareGridGraph (Fin 4))ᶜ.srgIntegralVec 1 3 16 9 p⟫_ℝ = 3 := by
  have hsrg := isSRGWith_compl_squareGridGraph_fin_four
  have hdim_real :
      (Module.finrank ℝ ((squareGridGraph (Fin 4))ᶜ.adjEuclideanEigenspace 1) : ℝ) = 9 := by
    have hf := hsrg.finrank_adjEuclideanEigenspace_eq_of_neg_three (r := 1)
      (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num at hf; exact hf
  have hdim : Module.finrank ℝ ((squareGridGraph (Fin 4))ᶜ.adjEuclideanEigenspace 1) = 9 := by
    exact_mod_cast hdim_real
  refine ⟨hdim, fun p ↦ ⟨?_, ?_⟩⟩
  · exact hsrg.norm_srgSphericalVec (r := 1) (s := -3)
      (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega) p
  · simpa using hsrg.inner_srgIntegralVec (r := 1) (m := 3)
      (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by omega) p p

/-- Concrete `[Nontrivial]` negative witness: `⊥` on `Fin 4` is strongly regular (`(4, 0, 0, 0)`)
but fails primitivity (`mu = 0`) and is disconnected. -/
theorem isSRGWith_bot_fin_four_and_not_connected :
    (⊥ : SimpleGraph (Fin 4)).IsSRGWith 4 0 0 0 ∧ ¬ (⊥ : SimpleGraph (Fin 4)).Connected := by
  refine ⟨by simpa using bot_strongly_regular (V := Fin 4) (ℓ := 0), fun hconn ↦ ?_⟩
  obtain ⟨w⟩ := hconn.preconnected (0 : Fin 4) (1 : Fin 4)
  cases w with
  | cons hadj _ => exact hadj

end Witnesses

end SimpleGraph
