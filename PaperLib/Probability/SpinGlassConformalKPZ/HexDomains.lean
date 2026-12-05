module

public import PaperLib.Probability.SpinGlassConformalKPZ.HexExplore

/-!
# Concrete Hexagonal Jordan Domains and Three-Corner Duality

This module proves:
1. `hex_three_corner_dichotomy`: four-arc exploration dichotomy requiring only convex corners at
   `0`, `k₂`, `k₄` (used on the RSW symmetric domain `K` whose bottom symmetry vertex may be
   concave).
2. Explicit boundary-cycle identification lemmas (`bdryNext_iterate_eq_of_cycle`,
   `bdryOrbitLen_eq_of_cycle`) and the six directed boundary edges of a single face.
3. Concrete `IsHexJordanDomain` and `IsFourArcCorners` instances for the rhombus `hexRhombus n`
   (with `Prod.swap` symmetry) and the rectangular domain `hexRect w m` (with vertical reflection
   symmetry, doubling decomposition, and rhombus-to-rectangle crossing inclusion).
-/

@[expose] public section

namespace ProbabilityTheory

open Set Finset

/-! ### Section 1: Three-Corner Dichotomy and Explicit Cycle Helpers -/

section ThreeCornerAndCycle

/-- Four-arc exploration dichotomy requiring only convex corners at `0`, `k₂`, `k₄`: for every
configuration `σ`, either there is a `true` crossing from `[0, k₂)` to `[k₃, k₄)`, or there is a
`false` crossing from `[k₂, k₃ + 1)` to `[k₄, N)`. -/
theorem hex_three_corner_dichotomy {D : Finset (ℤ × ℤ)} (hD : IsHexJordanDomain D)
    {e₀ : HexDirEdge} (he₀ : e₀ ∈ bdryEdges D) {k₂ k₃ k₄ : ℕ}
    (hk2 : 0 < k₂) (hk23 : k₂ < k₃) (hk34 : k₃ < k₄) (hk4N : k₄ < bdryOrbitLen D e₀)
    (hcor0 : hexLeft ((bdryNext D)^[bdryOrbitLen D e₀ - 1] e₀) = hexLeft e₀)
    (hcor2 : hexLeft ((bdryNext D)^[k₂ - 1] e₀) = hexLeft ((bdryNext D)^[k₂] e₀))
    (hcor4 : hexLeft ((bdryNext D)^[k₄ - 1] e₀) = hexLeft ((bdryNext D)^[k₄] e₀))
    (σ : (ℤ × ℤ) → Bool) :
    HasPrimalWalk D σ true (edgeFaces (bdryArc D e₀ 0 k₂)) (edgeFaces (bdryArc D e₀ k₃ k₄)) ∨
    HasPrimalWalk D σ false (edgeFaces (bdryArc D e₀ k₂ (k₃ + 1)))
      (edgeFaces (bdryArc D e₀ k₄ (bdryOrbitLen D e₀))) := by
  set N := bdryOrbitLen D e₀
  set β := bdryBeta D e₀ k₂
  set e_s := startEdge D e₀ k₂ σ
  set stop : HexDirEdge → Bool := fun e ↦ decide (e ∈ bdryArc D e₀ k₃ k₄)
  set W := exploreWalkAux D β σ stop (inDomEdges D).card e_s
  have hW_len : W.length = (exploreWalkAux D β σ stop (inDomEdges D).card e_s).length := rfl
  have hW_len' :
      W.length = (exploreWalk D (bdryBeta D e₀ k₂) σ stop (startEdge D e₀ k₂ σ)).length := rfl
  have hMN : k₂ < N := by omega
  have hne := exploreWalkAux_ne_nil D β σ stop (inDomEdges D).card e_s
  have hlen : 0 < W.length := List.length_pos_iff.mpr hne
  have hlast_eq : W.getLast hne = W[W.length - 1]'(by omega) := List.getLast_eq_getElem hne
  have hcolors := exploreWalkAux_left_true_right_false (D := D) (β := β) (σ := σ) (stop := stop)
    (n := (inDomEdges D).card) (invTgt_startEdge he₀ hk2 hMN σ)
  by_cases hhit : W.getLast hne ∈ bdryArc D e₀ k₃ k₄
  · left
    rw [hlast_eq] at hhit
    have hL_in : hexLeft (W[W.length - 1]'(by omega)) ∈ D := by
      rw [mem_bdryArc_iff] at hhit; obtain ⟨k, _, _, hkeq⟩ := hhit
      exact hkeq ▸ (mem_bdryEdges_iff.mp (bdryNext_iterate_mem he₀ k)).1
    obtain ⟨u, hu, w, hw⟩ := exists_true_walk_in_leftFaces hD he₀ hk2 hMN hcor0
      (stop := stop) (b := W.length - 1) (by omega) hL_in
    exact ⟨u, hu, _, mem_edgeFaces.mpr ⟨_, hhit, rfl⟩, w,
      fun p hp ↦ ⟨(mem_leftFaces_iff.mp (hw p hp)).2, hcolors.1 p (hw p hp)⟩⟩
  · right
    have hterm := exploreWalk_terminated (D := D) (β := β) (σ := σ) (stop := stop)
      (startEdge_mem_inDomEdges he₀ k₂ σ) (invSrc_startEdge he₀ hk2 hMN σ)
    have hinvF : invTgt D β σ (W.getLast hne) = false := by
      rcases hterm with hstop | hinvF
      · exfalso; exact hhit (of_decide_eq_true hstop)
      · exact hinvF
    have hlen2 : 2 ≤ W.length := by
      by_contra hlt
      have hidx0 : W.length - 1 = 0 := by omega
      have hW0 : W.getLast hne = e_s := by
        rw [hlast_eq]; simp only [hidx0]; exact exploreWalkAux_getElem_zero _ _
      rw [hW0, invTgt_startEdge he₀ hk2 hMN σ] at hinvF
      exact Bool.noConfusion hinvF
    have hst := exploreWalkAux_getElem_succ (D := D) (β := β) (σ := σ) (stop := stop)
      (n := (inDomEdges D).card) (e := e_s) (i := W.length - 2) (by omega)
    have hlast_next : W[W.length - 1]'(by omega) =
        exploreNext D β σ (W[W.length - 2]'(by omega)) := by
      have hidx : W.length - 2 + 1 = W.length - 1 := by omega
      simpa [hidx] using hst.2.2
    have hend : W[W.length - 1]'(by omega) = endEdge D e₀ σ :=
      eq_endEdge_of_invSrc_not_invTgt hD he₀ hk2 hMN
        (exploreWalkAux_subset_inDomEdges (startEdge_mem_inDomEdges he₀ k₂ σ) _
          (List.getElem_mem (l := W) (n := W.length - 1) (by omega)))
        (hlast_next ▸ exploreNext_invSrc hst.2.1) (hlast_eq ▸ hinvF)
    refine exists_false_walk_of_prefix_no_A2 hD he₀ hk2 hk23 hk34 hk4N hcor2 hcor4
      (stop := stop) (c₀ := W.length - 1) (by omega) (Or.inr hend) (fun i hi hmem ↦ ?_)
    have hsi := exploreWalkAux_getElem_succ (D := D) (β := β) (σ := σ) (stop := stop)
      (n := (inDomEdges D).card) (e := e_s) (i := i) (by omega)
    exact (of_decide_eq_false hsi.1) hmem

/-- Identify iterates `(bdryNext D)^[k] (γ 0) = γ k` along an explicit sequence `γ`. -/
theorem bdryNext_iterate_eq_of_cycle {D : Finset (ℤ × ℤ)} {N : ℕ} {γ : ℕ → HexDirEdge}
    (hstep : ∀ k < N, bdryNext D (γ k) = γ (k + 1)) :
    ∀ k ≤ N, (bdryNext D)^[k] (γ 0) = γ k := by
  intro k hk
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih (by omega), hstep m (by omega)]

/-- Identify `bdryOrbitLen D (γ 0) = N` from an explicit return cycle `γ` of period `N`. -/
theorem bdryOrbitLen_eq_of_cycle {D : Finset (ℤ × ℤ)} {N : ℕ} {γ : ℕ → HexDirEdge}
    (hN : 0 < N) (h0 : γ 0 ∈ bdryEdges D)
    (hstep : ∀ k < N, bdryNext D (γ k) = γ (k + 1))
    (hret : γ N = γ 0) (hne : ∀ k, 0 < k → k < N → γ k ≠ γ 0) :
    bdryOrbitLen D (γ 0) = N := by
  have hiter := bdryNext_iterate_eq_of_cycle hstep
  have hspec := bdryOrbitLen_spec h0
  have hle : bdryOrbitLen D (γ 0) ≤ N := by
    by_contra hgt
    exact hspec.2.2 N hN (by omega) (by rw [hiter N le_rfl, hret])
  by_contra hneN
  have hlt : bdryOrbitLen D (γ 0) < N := lt_of_le_of_ne hle hneN
  exact hne (bdryOrbitLen D (γ 0)) hspec.1 hlt (by rw [← hiter _ hle, hspec.2.1])

/-- 0th CCW directed dual edge around face `p : ℤ × ℤ` (with `hexLeft = p`). -/
def hexEdge0 (p : ℤ × ℤ) : HexDirEdge := (((p.1 - 1, p.2 - 1), true), 0)

/-- 1st CCW directed dual edge around face `p : ℤ × ℤ` (with `hexLeft = p`). -/
def hexEdge1 (p : ℤ × ℤ) : HexDirEdge := (((p.1, p.2 - 1), false), 1)

/-- 2nd CCW directed dual edge around face `p : ℤ × ℤ` (with `hexLeft = p`). -/
def hexEdge2 (p : ℤ × ℤ) : HexDirEdge := (((p.1, p.2), true), 1)

/-- 3rd CCW directed dual edge around face `p : ℤ × ℤ` (with `hexLeft = p`). -/
def hexEdge3 (p : ℤ × ℤ) : HexDirEdge := (((p.1, p.2), false), 2)

/-- 4th CCW directed dual edge around face `p : ℤ × ℤ` (with `hexLeft = p`). -/
def hexEdge4 (p : ℤ × ℤ) : HexDirEdge := (((p.1 - 1, p.2), true), 2)

/-- 5th CCW directed dual edge around face `p : ℤ × ℤ` (with `hexLeft = p`). -/
def hexEdge5 (p : ℤ × ℤ) : HexDirEdge := (((p.1 - 1, p.2 - 1), false), 0)

@[simp] theorem hexLeft_hexEdge0 (p : ℤ × ℤ) : hexLeft (hexEdge0 p) = p := by
  cases p; simp [hexEdge0, hexLeft_def]

@[simp] theorem hexRight_hexEdge0 (p : ℤ × ℤ) : hexRight (hexEdge0 p) = (p.1, p.2 - 1) := by
  cases p; simp [hexEdge0, hexRight_def]

@[simp] theorem hexLeft_hexEdge1 (p : ℤ × ℤ) : hexLeft (hexEdge1 p) = p := by
  cases p; simp [hexEdge1, hexLeft_def]

@[simp] theorem hexRight_hexEdge1 (p : ℤ × ℤ) : hexRight (hexEdge1 p) = (p.1 + 1, p.2) := by
  cases p; simp [hexEdge1, hexRight_def]

@[simp] theorem hexLeft_hexEdge2 (p : ℤ × ℤ) : hexLeft (hexEdge2 p) = p := by
  cases p; simp [hexEdge2, hexLeft_def]

@[simp] theorem hexRight_hexEdge2 (p : ℤ × ℤ) : hexRight (hexEdge2 p) = (p.1 + 1, p.2 + 1) := by
  cases p; simp [hexEdge2, hexRight_def]

@[simp] theorem hexLeft_hexEdge3 (p : ℤ × ℤ) : hexLeft (hexEdge3 p) = p := by
  cases p; simp [hexEdge3, hexLeft_def]

@[simp] theorem hexRight_hexEdge3 (p : ℤ × ℤ) : hexRight (hexEdge3 p) = (p.1, p.2 + 1) := by
  cases p; simp [hexEdge3, hexRight_def]

@[simp] theorem hexLeft_hexEdge4 (p : ℤ × ℤ) : hexLeft (hexEdge4 p) = p := by
  cases p; simp [hexEdge4, hexLeft_def]

@[simp] theorem hexRight_hexEdge4 (p : ℤ × ℤ) : hexRight (hexEdge4 p) = (p.1 - 1, p.2) := by
  cases p; simp [hexEdge4, hexRight_def]

@[simp] theorem hexLeft_hexEdge5 (p : ℤ × ℤ) : hexLeft (hexEdge5 p) = p := by
  cases p; simp [hexEdge5, hexLeft_def]

@[simp] theorem hexRight_hexEdge5 (p : ℤ × ℤ) : hexRight (hexEdge5 p) = (p.1 - 1, p.2 - 1) := by
  cases p; simp [hexEdge5, hexRight_def]

theorem bdryNext_hexEdge0 (D : Finset (ℤ × ℤ)) (p : ℤ × ℤ) :
    bdryNext D (hexEdge0 p) =
      if (p.1 + 1, p.2) ∈ D then hexEdge5 (p.1 + 1, p.2) else hexEdge1 p := by
  cases p; rw [bdryNext_def]; simp [hexEdge0, hexEdge5, hexEdge1, hexTarget_def]

theorem bdryNext_hexEdge1 (D : Finset (ℤ × ℤ)) (p : ℤ × ℤ) :
    bdryNext D (hexEdge1 p) =
      if (p.1 + 1, p.2 + 1) ∈ D then hexEdge0 (p.1 + 1, p.2 + 1) else hexEdge2 p := by
  cases p; rw [bdryNext_def]; simp [hexEdge1, hexEdge0, hexEdge2, hexTarget_def]

theorem bdryNext_hexEdge2 (D : Finset (ℤ × ℤ)) (p : ℤ × ℤ) :
    bdryNext D (hexEdge2 p) =
      if (p.1, p.2 + 1) ∈ D then hexEdge1 (p.1, p.2 + 1) else hexEdge3 p := by
  cases p; rw [bdryNext_def]; simp [hexEdge2, hexEdge1, hexEdge3, hexTarget_def]

theorem bdryNext_hexEdge3 (D : Finset (ℤ × ℤ)) (p : ℤ × ℤ) :
    bdryNext D (hexEdge3 p) =
      if (p.1 - 1, p.2) ∈ D then hexEdge2 (p.1 - 1, p.2) else hexEdge4 p := by
  cases p; rw [bdryNext_def]; simp [hexEdge3, hexEdge2, hexEdge4, hexTarget_def, sub_eq_add_neg]

theorem bdryNext_hexEdge4 (D : Finset (ℤ × ℤ)) (p : ℤ × ℤ) :
    bdryNext D (hexEdge4 p) =
      if (p.1 - 1, p.2 - 1) ∈ D then hexEdge3 (p.1 - 1, p.2 - 1) else hexEdge5 p := by
  cases p; rw [bdryNext_def]; simp [hexEdge4, hexEdge3, hexEdge5, hexTarget_def, sub_eq_add_neg]

theorem bdryNext_hexEdge5 (D : Finset (ℤ × ℤ)) (p : ℤ × ℤ) :
    bdryNext D (hexEdge5 p) =
      if (p.1, p.2 - 1) ∈ D then hexEdge4 (p.1, p.2 - 1) else hexEdge0 p := by
  cases p; rw [bdryNext_def]; simp [hexEdge5, hexEdge4, hexEdge0, hexTarget_def]

/-- Basic single-step adjacencies in `SimpleGraph.triangularLatticeGraph`. -/
lemma triAdj_right (p : ℤ × ℤ) :
    SimpleGraph.triangularLatticeGraph.Adj p (p.1 + 1, p.2) := by
  rw [triangularLatticeGraph_adj_iff_dist_triangularEmbed_eq_one, Complex.dist_eq]
  have h : triangularEmbed p - triangularEmbed (p.1 + 1, p.2) = (-1 : ℂ) := by
    apply Complex.ext <;> simp [triangularEmbed_def]
  rw [h, norm_neg, norm_one]

lemma triAdj_left (p : ℤ × ℤ) :
    SimpleGraph.triangularLatticeGraph.Adj p (p.1 - 1, p.2) := by
  simpa using (triAdj_right (p.1 - 1, p.2)).symm

lemma triAdj_up (p : ℤ × ℤ) :
    SimpleGraph.triangularLatticeGraph.Adj p (p.1, p.2 + 1) := by
  rw [triangularLatticeGraph_adj_iff_dist_triangularEmbed_eq_one, Complex.dist_eq]
  have h : ‖triangularEmbed p - triangularEmbed (p.1, p.2 + 1)‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, triangularEmbed_def, Int.cast_add, Int.cast_one]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  nlinarith [norm_nonneg (triangularEmbed p - triangularEmbed (p.1, p.2 + 1))]

lemma triAdj_down (p : ℤ × ℤ) :
    SimpleGraph.triangularLatticeGraph.Adj p (p.1, p.2 - 1) := by
  simpa using (triAdj_up (p.1, p.2 - 1)).symm

lemma triAdj_diagUp (p : ℤ × ℤ) :
    SimpleGraph.triangularLatticeGraph.Adj p (p.1 + 1, p.2 + 1) := by
  rw [triangularLatticeGraph_adj_iff_dist_triangularEmbed_eq_one, Complex.dist_eq]
  have h : ‖triangularEmbed p - triangularEmbed (p.1 + 1, p.2 + 1)‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, triangularEmbed_def, Int.cast_add, Int.cast_one]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  nlinarith [norm_nonneg (triangularEmbed p - triangularEmbed (p.1 + 1, p.2 + 1))]

lemma triAdj_diagDown (p : ℤ × ℤ) :
    SimpleGraph.triangularLatticeGraph.Adj p (p.1 - 1, p.2 - 1) := by
  simpa using (triAdj_diagUp (p.1 - 1, p.2 - 1)).symm

lemma exists_horiz_walk_right (a b : ℤ) (d : ℕ) :
    ∃ w : SimpleGraph.triangularLatticeGraph.Walk (a, b) (a + d, b),
      ∀ p ∈ w.support, p.2 = b ∧ a ≤ p.1 ∧ p.1 ≤ a + d := by
  induction d generalizing a with
  | zero =>
    refine ⟨SimpleGraph.Walk.nil.copy rfl (by simp), fun p hp ↦ ?_⟩
    simp only [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_nil,
      List.mem_singleton] at hp
    subst hp; omega
  | succ k ih =>
    obtain ⟨w, hw⟩ := ih (a + 1)
    refine ⟨(SimpleGraph.Walk.cons (triAdj_right (a, b)) w).copy rfl
      (Prod.ext (by push_cast; ring) rfl), fun p hp ↦ ?_⟩
    rw [SimpleGraph.Walk.support_copy] at hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · omega
    · obtain ⟨h1, h2, h3⟩ := hw p hp'; omega

/-- Horizontal primal walk from `(a₁, b)` to `(a₂, b)` staying on row `b` within `[min, max]`. -/
lemma exists_horiz_walk (a₁ a₂ b : ℤ) :
    ∃ w : SimpleGraph.triangularLatticeGraph.Walk (a₁, b) (a₂, b),
      ∀ p ∈ w.support, p.2 = b ∧ min a₁ a₂ ≤ p.1 ∧ p.1 ≤ max a₁ a₂ := by
  rcases le_or_gt a₁ a₂ with hle | hlt
  · obtain ⟨w, hw⟩ := exists_horiz_walk_right a₁ b (a₂ - a₁).toNat
    refine ⟨w.copy rfl (Prod.ext (by omega) rfl), fun p hp ↦ ?_⟩
    rw [SimpleGraph.Walk.support_copy] at hp
    obtain ⟨h1, h2, h3⟩ := hw p hp; omega
  · obtain ⟨w, hw⟩ := exists_horiz_walk_right a₂ b (a₁ - a₂).toNat
    refine ⟨w.reverse.copy (Prod.ext (by omega) rfl) rfl, fun p hp ↦ ?_⟩
    rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_reverse, List.mem_reverse] at hp
    obtain ⟨h1, h2, h3⟩ := hw p hp; omega

lemma exists_vert_walk_up (a b : ℤ) (d : ℕ) :
    ∃ w : SimpleGraph.triangularLatticeGraph.Walk (a, b) (a, b + d),
      ∀ p ∈ w.support, p.1 = a ∧ b ≤ p.2 ∧ p.2 ≤ b + d := by
  induction d generalizing b with
  | zero =>
    refine ⟨SimpleGraph.Walk.nil.copy rfl (by simp), fun p hp ↦ ?_⟩
    simp only [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_nil,
      List.mem_singleton] at hp
    subst hp; omega
  | succ k ih =>
    obtain ⟨w, hw⟩ := ih (b + 1)
    refine ⟨(SimpleGraph.Walk.cons (triAdj_up (a, b)) w).copy rfl
      (Prod.ext rfl (by push_cast; ring)), fun p hp ↦ ?_⟩
    rw [SimpleGraph.Walk.support_copy] at hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · omega
    · obtain ⟨h1, h2, h3⟩ := hw p hp'; omega

/-- Vertical primal walk from `(a, b₁)` to `(a, b₂)` staying on column `a` within `[min, max]`. -/
lemma exists_vert_walk (a b₁ b₂ : ℤ) :
    ∃ w : SimpleGraph.triangularLatticeGraph.Walk (a, b₁) (a, b₂),
      ∀ p ∈ w.support, p.1 = a ∧ min b₁ b₂ ≤ p.2 ∧ p.2 ≤ max b₁ b₂ := by
  rcases le_or_gt b₁ b₂ with hle | hlt
  · obtain ⟨w, hw⟩ := exists_vert_walk_up a b₁ (b₂ - b₁).toNat
    refine ⟨w.copy rfl (Prod.ext rfl (by omega)), fun p hp ↦ ?_⟩
    rw [SimpleGraph.Walk.support_copy] at hp
    obtain ⟨h1, h2, h3⟩ := hw p hp; omega
  · obtain ⟨w, hw⟩ := exists_vert_walk_up a b₂ (b₁ - b₂).toNat
    refine ⟨w.reverse.copy (Prod.ext rfl (by omega)) rfl, fun p hp ↦ ?_⟩
    rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_reverse, List.mem_reverse] at hp
    obtain ⟨h1, h2, h3⟩ := hw p hp; omega

end ThreeCornerAndCycle

/-! ### Section 2: Coordinate Swap and the Hexagonal Rhombus `hexRhombus n` -/

section HexRhombus

/-- Graph automorphism of `SimpleGraph.triangularLatticeGraph` swapping the two coordinates. -/
def triangularSwapIso :
    SimpleGraph.triangularLatticeGraph ≃g SimpleGraph.triangularLatticeGraph where
  toFun := Prod.swap
  invFun := Prod.swap
  left_inv := Prod.swap_swap
  right_inv := Prod.swap_swap
  map_rel_iff' := by
    intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [Equiv.coe_fn_mk, Prod.swap_prod_mk,
      triangularLatticeGraph_adj_iff_dist_triangularEmbed_eq_one, Complex.dist_eq]
    have hsq : ‖triangularEmbed (b₁, a₁) - triangularEmbed (b₂, a₂)‖ ^ 2 =
        ‖triangularEmbed (a₁, b₁) - triangularEmbed (a₂, b₂)‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, triangularEmbed_def]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    have heq : ‖triangularEmbed (b₁, a₁) - triangularEmbed (b₂, a₂)‖ =
        ‖triangularEmbed (a₁, b₁) - triangularEmbed (a₂, b₂)‖ := by
      nlinarith [norm_nonneg (triangularEmbed (b₁, a₁) - triangularEmbed (b₂, a₂)),
        norm_nonneg (triangularEmbed (a₁, b₁) - triangularEmbed (a₂, b₂))]
    rw [heq]

@[simp] theorem triangularSwapIso_apply (p : ℤ × ℤ) :
    triangularSwapIso p = Prod.swap p := rfl

/-- The `(n + 1) × (n + 1)` hexagonal rhombus `[0, n] × [0, n]` in triangular coordinates. -/
def hexRhombus (n : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (0 : ℤ) n) ×ˢ (Finset.Icc (0 : ℤ) n)

@[simp] theorem mem_hexRhombus_iff {n : ℕ} {p : ℤ × ℤ} :
    p ∈ hexRhombus n ↔ 0 ≤ p.1 ∧ p.1 ≤ n ∧ 0 ≤ p.2 ∧ p.2 ≤ n := by
  simp [hexRhombus, and_assoc]

theorem swap_mem_hexRhombus_iff {n : ℕ} {p : ℤ × ℤ} :
    Prod.swap p ∈ hexRhombus n ↔ p ∈ hexRhombus n := by
  simp only [mem_hexRhombus_iff, Prod.fst_swap, Prod.snd_swap]; tauto

/-- `hexRhombus n` is a hexagonal Jordan domain for every `n : ℕ`. -/
theorem isHexJordanDomain_hexRhombus (n : ℕ) : IsHexJordanDomain (hexRhombus n) := by
  refine ⟨⟨(0, 0), by simp⟩, ?_, ?_⟩
  · have hto0 : ∀ p ∈ (hexRhombus n : Set (ℤ × ℤ)),
        ∃ w : SimpleGraph.triangularLatticeGraph.Walk p (0, 0),
          ∀ q ∈ w.support, q ∈ (hexRhombus n : Set (ℤ × ℤ)) := by
      rintro ⟨a, b⟩ hp
      simp only [Finset.mem_coe, mem_hexRhombus_iff] at hp
      obtain ⟨w1, hw1⟩ := exists_horiz_walk a 0 b
      obtain ⟨w2, hw2⟩ := exists_vert_walk 0 b 0
      refine ⟨w1.append w2, fun q hq ↦ ?_⟩
      rw [SimpleGraph.Walk.support_append] at hq
      simp only [Finset.mem_coe, mem_hexRhombus_iff]
      rcases List.mem_append.mp hq with h1 | h2
      · obtain ⟨h2b, h1l, h1u⟩ := hw1 q h1; omega
      · obtain ⟨h1a, h2l, h2u⟩ := hw2 q (List.mem_of_mem_tail h2); omega
    intro u hu v hv
    obtain ⟨wu, hwu⟩ := hto0 u hu
    obtain ⟨wv, hwv⟩ := hto0 v hv
    refine ⟨wu.append wv.reverse, fun q hq ↦ ?_⟩
    rw [SimpleGraph.Walk.support_append] at hq
    rcases List.mem_append.mp hq with h1 | h2
    · exact hwu q h1
    · have hmem := List.mem_of_mem_tail h2
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hmem
      exact hwv q hmem
  · have hto_out : ∀ p ∈ ((hexRhombus n : Set (ℤ × ℤ))ᶜ),
        ∃ w : SimpleGraph.triangularLatticeGraph.Walk p (-1, -1),
          ∀ q ∈ w.support, q ∈ ((hexRhombus n : Set (ℤ × ℤ))ᶜ) := by
      rintro ⟨a, b⟩ hp
      simp only [Set.mem_compl_iff, Finset.mem_coe, mem_hexRhombus_iff] at hp
      have hbelow : ∀ (x y : ℤ), y < 0 →
          ∃ w : SimpleGraph.triangularLatticeGraph.Walk (x, y) (-1, -1),
            ∀ q ∈ w.support, q ∈ ((hexRhombus n : Set (ℤ × ℤ))ᶜ) := by
        intro x y hy
        obtain ⟨w1, hw1⟩ := exists_horiz_walk x (-1) y
        obtain ⟨w2, hw2⟩ := exists_vert_walk (-1) y (-1)
        refine ⟨w1.append w2, fun q hq ↦ ?_⟩
        rw [SimpleGraph.Walk.support_append] at hq
        simp only [Set.mem_compl_iff, Finset.mem_coe, mem_hexRhombus_iff]
        rcases List.mem_append.mp hq with h1 | h2
        · obtain ⟨h2y, _, _⟩ := hw1 q h1; omega
        · obtain ⟨h1x, _, _⟩ := hw2 q (List.mem_of_mem_tail h2); omega
      by_cases hb0 : b < 0
      · exact hbelow a b hb0
      · by_cases ha_out : a < 0 ∨ (n : ℤ) < a
        · obtain ⟨w1, hw1⟩ := exists_vert_walk a b (-1)
          obtain ⟨w2, hw2⟩ := hbelow a (-1) (by omega)
          refine ⟨w1.append w2, fun q hq ↦ ?_⟩
          rw [SimpleGraph.Walk.support_append] at hq
          rcases List.mem_append.mp hq with h1 | h2
          · obtain ⟨h1a, _, _⟩ := hw1 q h1
            simp only [Set.mem_compl_iff, Finset.mem_coe, mem_hexRhombus_iff]; omega
          · exact hw2 q (List.mem_of_mem_tail h2)
        · have hbn : (n : ℤ) < b := by omega
          obtain ⟨w1, hw1⟩ := exists_horiz_walk a (-1) b
          obtain ⟨w2, hw2⟩ := exists_vert_walk (-1) b (-1)
          refine ⟨w1.append w2, fun q hq ↦ ?_⟩
          rw [SimpleGraph.Walk.support_append] at hq
          simp only [Set.mem_compl_iff, Finset.mem_coe, mem_hexRhombus_iff]
          rcases List.mem_append.mp hq with h1 | h2
          · obtain ⟨h2b, _, _⟩ := hw1 q h1; omega
          · obtain ⟨h1a, _, _⟩ := hw2 q (List.mem_of_mem_tail h2); omega
    intro u hu v hv
    obtain ⟨wu, hwu⟩ := hto_out u hu
    obtain ⟨wv, hwv⟩ := hto_out v hv
    refine ⟨wu.append wv.reverse, fun q hq ↦ ?_⟩
    rw [SimpleGraph.Walk.support_append] at hq
    rcases List.mem_append.mp hq with h1 | h2
    · exact hwu q h1
    · have hmem := List.mem_of_mem_tail h2
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hmem
      exact hwv q hmem

/-- Explicit CCW boundary cycle of `hexRhombus n` of length `8 * n + 6` starting at
`hexEdge5 (0, 0)`. -/
def rhombusCycle (n : ℕ) (k : ℕ) : HexDirEdge :=
  if k < 2 * n + 2 then
    if k % 2 = 0 then hexEdge5 ((k / 2 : ℕ), 0) else hexEdge0 ((k / 2 : ℕ), 0)
  else if k < 4 * n + 3 then
    if (k - (2 * n + 2)) % 2 = 0 then hexEdge1 (n, ((k - (2 * n + 2)) / 2 : ℕ))
    else hexEdge2 (n, ((k - (2 * n + 2)) / 2 : ℕ))
  else if k < 6 * n + 5 then
    if (k - (4 * n + 3)) % 2 = 0 then hexEdge2 ((n : ℤ) - ((k - (4 * n + 3)) / 2 : ℕ), n)
    else hexEdge3 ((n : ℤ) - ((k - (4 * n + 3)) / 2 : ℕ), n)
  else if k < 8 * n + 6 then
    if (k - (6 * n + 5)) % 2 = 0 then hexEdge4 (0, (n : ℤ) - ((k - (6 * n + 5)) / 2 : ℕ))
    else hexEdge5 (0, (n : ℤ) - ((k - (6 * n + 5)) / 2 : ℕ))
  else hexEdge5 (0, 0)

theorem rhombusCycle_zero (n : ℕ) : rhombusCycle n 0 = hexEdge5 (0, 0) := by
  simp [rhombusCycle]

theorem rhombusCycle_zero_mem (n : ℕ) : hexEdge5 (0, 0) ∈ bdryEdges (hexRhombus n) := by
  rw [mem_bdryEdges_iff]; simp

theorem rhombusCycle_step (n : ℕ) :
    ∀ k < 8 * n + 6, bdryNext (hexRhombus n) (rhombusCycle n k) = rhombusCycle n (k + 1) := by
  intro k hk
  unfold rhombusCycle
  split_ifs <;> try omega
  all_goals first
    | (rw [bdryNext_hexEdge5]; split_ifs with hmem
       · simp only [mem_hexRhombus_iff] at hmem; omega
       · congr 1; ext <;> omega)
    | (rw [bdryNext_hexEdge5]; split_ifs with hmem
       · congr 1; ext <;> omega
       · simp only [mem_hexRhombus_iff] at hmem; omega)
    | (rw [bdryNext_hexEdge0]; split_ifs with hmem
       · first | (congr 1; ext <;> omega) | (simp only [mem_hexRhombus_iff] at hmem; omega)
       · first | (congr 1; ext <;> omega) | (simp only [mem_hexRhombus_iff] at hmem; omega))
    | (rw [bdryNext_hexEdge1]; split_ifs with hmem
       · simp only [mem_hexRhombus_iff] at hmem; omega
       · congr 1; ext <;> omega)
    | (rw [bdryNext_hexEdge2]; split_ifs with hmem
       · first | (congr 1; ext <;> omega) | (simp only [mem_hexRhombus_iff] at hmem; omega)
       · first | (congr 1; ext <;> omega) | (simp only [mem_hexRhombus_iff] at hmem; omega))
    | (rw [bdryNext_hexEdge3]; split_ifs with hmem
       · first | (congr 1; ext <;> omega) | (simp only [mem_hexRhombus_iff] at hmem; omega)
       · first | (congr 1; ext <;> omega) | (simp only [mem_hexRhombus_iff] at hmem; omega))
    | (rw [bdryNext_hexEdge4]; split_ifs with hmem
       · simp only [mem_hexRhombus_iff] at hmem; omega
       · congr 1; ext <;> omega)

theorem rhombusCycle_ne_zero (n : ℕ) {k : ℕ} (hk0 : 0 < k) (hkN : k < 8 * n + 6) :
    rhombusCycle n k ≠ hexEdge5 (0, 0) := by
  intro heq
  unfold rhombusCycle at heq
  split_ifs at heq
  all_goals first
    | (have := congrArg hexLeft heq; simp at this; omega)
    | simp [hexEdge0, hexEdge1, hexEdge2, hexEdge3, hexEdge4, hexEdge5] at heq

theorem bdryOrbitLen_hexRhombus (n : ℕ) :
    bdryOrbitLen (hexRhombus n) (hexEdge5 (0, 0)) = 8 * n + 6 := by
  have h0 : rhombusCycle n 0 = hexEdge5 (0, 0) := rhombusCycle_zero n
  rw [← h0]
  exact bdryOrbitLen_eq_of_cycle (by omega) (h0.symm ▸ rhombusCycle_zero_mem n)
    (rhombusCycle_step n) (by unfold rhombusCycle; split_ifs <;> first | rfl | omega)
    (fun k hk0 hkN ↦ h0.symm ▸ rhombusCycle_ne_zero n hk0 hkN)

theorem bdryNext_iterate_hexRhombus (n : ℕ) {k : ℕ} (hk : k ≤ 8 * n + 6) :
    (bdryNext (hexRhombus n))^[k] (hexEdge5 (0, 0)) = rhombusCycle n k := by
  rw [← rhombusCycle_zero n]
  exact bdryNext_iterate_eq_of_cycle (rhombusCycle_step n) k hk

theorem isFourArcCorners_hexRhombus (n : ℕ) :
    IsFourArcCorners (hexRhombus n) (hexEdge5 (0, 0)) (2 * n + 2) (4 * n + 3) (6 * n + 5) where
  k2_pos := by omega
  k2_lt_k3 := by omega
  k3_lt_k4 := by omega
  k4_lt_N := by rw [bdryOrbitLen_hexRhombus]; omega
  corner0 := by
    rw [bdryOrbitLen_hexRhombus, bdryNext_iterate_hexRhombus n (by omega)]
    have h1 : ¬ (8 * n + 6 - 1 < 2 * n + 2) := by omega
    have h2 : ¬ (8 * n + 6 - 1 < 4 * n + 3) := by omega
    have h3 : ¬ (8 * n + 6 - 1 < 6 * n + 5) := by omega
    have h4 : 8 * n + 6 - 1 < 8 * n + 6 := by omega
    have hm : (8 * n + 6 - 1 - (6 * n + 5)) % 2 = 0 := by omega
    have hd : (8 * n + 6 - 1 - (6 * n + 5)) / 2 = n := by omega
    simp only [rhombusCycle, h1, h2, h3, h4, hm, hd, ↓reduceIte, hexLeft_hexEdge4,
      hexLeft_hexEdge5]
    exact Prod.ext (by omega) (by omega)
  corner2 := by
    rw [bdryNext_iterate_hexRhombus n (by omega), bdryNext_iterate_hexRhombus n (by omega)]
    have ha1 : 2 * n + 2 - 1 < 2 * n + 2 := by omega
    have ham : ¬ ((2 * n + 2 - 1) % 2 = 0) := by omega
    have had : (2 * n + 2 - 1) / 2 = n := by omega
    have hb1 : ¬ (2 * n + 2 < 2 * n + 2) := by omega
    have hb2 : 2 * n + 2 < 4 * n + 3 := by omega
    have hbm : (2 * n + 2 - (2 * n + 2)) % 2 = 0 := by omega
    have hbd : (2 * n + 2 - (2 * n + 2)) / 2 = 0 := by omega
    simp only [rhombusCycle, ha1, ham, had, hb1, hb2, hbm, hbd, ↓reduceIte, hexLeft_hexEdge0,
      hexLeft_hexEdge1]
    exact Prod.ext (by omega) (by omega)
  corner3 := by
    rw [bdryNext_iterate_hexRhombus n (by omega), bdryNext_iterate_hexRhombus n (by omega)]
    have ha1 : ¬ (4 * n + 3 - 1 < 2 * n + 2) := by omega
    have ha2 : 4 * n + 3 - 1 < 4 * n + 3 := by omega
    have ham : (4 * n + 3 - 1 - (2 * n + 2)) % 2 = 0 := by omega
    have had : (4 * n + 3 - 1 - (2 * n + 2)) / 2 = n := by omega
    have hb1 : ¬ (4 * n + 3 < 2 * n + 2) := by omega
    have hb2 : ¬ (4 * n + 3 < 4 * n + 3) := by omega
    have hb3 : 4 * n + 3 < 6 * n + 5 := by omega
    have hbm : (4 * n + 3 - (4 * n + 3)) % 2 = 0 := by omega
    have hbd : (4 * n + 3 - (4 * n + 3)) / 2 = 0 := by omega
    simp only [rhombusCycle, ha1, ha2, ham, had, hb1, hb2, hb3, hbm, hbd, ↓reduceIte,
      hexLeft_hexEdge1, hexLeft_hexEdge2]
    exact Prod.ext (by omega) (by omega)
  corner4 := by
    rw [bdryNext_iterate_hexRhombus n (by omega), bdryNext_iterate_hexRhombus n (by omega)]
    have ha1 : ¬ (6 * n + 5 - 1 < 2 * n + 2) := by omega
    have ha2 : ¬ (6 * n + 5 - 1 < 4 * n + 3) := by omega
    have ha3 : 6 * n + 5 - 1 < 6 * n + 5 := by omega
    have ham : ¬ ((6 * n + 5 - 1 - (4 * n + 3)) % 2 = 0) := by omega
    have had : (6 * n + 5 - 1 - (4 * n + 3)) / 2 = n := by omega
    have hb1 : ¬ (6 * n + 5 < 2 * n + 2) := by omega
    have hb2 : ¬ (6 * n + 5 < 4 * n + 3) := by omega
    have hb3 : ¬ (6 * n + 5 < 6 * n + 5) := by omega
    have hb4 : 6 * n + 5 < 8 * n + 6 := by omega
    have hbm : (6 * n + 5 - (6 * n + 5)) % 2 = 0 := by omega
    have hbd : (6 * n + 5 - (6 * n + 5)) / 2 = 0 := by omega
    simp only [rhombusCycle, ha1, ha2, ha3, ham, had, hb1, hb2, hb3, hb4, hbm, hbd, ↓reduceIte,
      hexLeft_hexEdge3, hexLeft_hexEdge4]
    exact Prod.ext (by omega) (by omega)

/-- Bottom boundary face set of `hexRhombus n`. -/
def rhombusBottom (n : ℕ) : Finset (ℤ × ℤ) := (hexRhombus n).filter fun p ↦ p.2 = 0

/-- Right boundary face set of `hexRhombus n`. -/
def rhombusRight (n : ℕ) : Finset (ℤ × ℤ) := (hexRhombus n).filter fun p ↦ p.1 = n

/-- Top boundary face set of `hexRhombus n`. -/
def rhombusTop (n : ℕ) : Finset (ℤ × ℤ) := (hexRhombus n).filter fun p ↦ p.2 = n

/-- Left boundary face set of `hexRhombus n`. -/
def rhombusLeft (n : ℕ) : Finset (ℤ × ℤ) := (hexRhombus n).filter fun p ↦ p.1 = 0

@[simp] theorem mem_rhombusBottom_iff {n : ℕ} {p : ℤ × ℤ} :
    p ∈ rhombusBottom n ↔ 0 ≤ p.1 ∧ p.1 ≤ n ∧ p.2 = 0 := by
  simp only [rhombusBottom, Finset.mem_filter, mem_hexRhombus_iff]; omega

@[simp] theorem mem_rhombusRight_iff {n : ℕ} {p : ℤ × ℤ} :
    p ∈ rhombusRight n ↔ p.1 = n ∧ 0 ≤ p.2 ∧ p.2 ≤ n := by
  simp only [rhombusRight, Finset.mem_filter, mem_hexRhombus_iff]; omega

@[simp] theorem mem_rhombusTop_iff {n : ℕ} {p : ℤ × ℤ} :
    p ∈ rhombusTop n ↔ 0 ≤ p.1 ∧ p.1 ≤ n ∧ p.2 = n := by
  simp only [rhombusTop, Finset.mem_filter, mem_hexRhombus_iff]; omega

@[simp] theorem mem_rhombusLeft_iff {n : ℕ} {p : ℤ × ℤ} :
    p ∈ rhombusLeft n ↔ p.1 = 0 ∧ 0 ≤ p.2 ∧ p.2 ≤ n := by
  simp only [rhombusLeft, Finset.mem_filter, mem_hexRhombus_iff]; omega

theorem edgeFaces_rhombusBottom (n : ℕ) :
    edgeFaces (bdryArc (hexRhombus n) (hexEdge5 (0, 0)) 0 (2 * n + 2)) = rhombusBottom n := by
  ext ⟨a, b⟩
  simp only [mem_edgeFaces, mem_bdryArc_iff, mem_rhombusBottom_iff]
  constructor
  · rintro ⟨_, ⟨k, _, hk, rfl⟩, hL⟩
    rw [bdryNext_iterate_hexRhombus n (by omega)] at hL
    dsimp only [rhombusCycle] at hL; simp only [hk, ↓reduceIte] at hL
    split_ifs at hL <;> (simp only [hexLeft_hexEdge5, hexLeft_hexEdge0, Prod.mk.injEq] at hL; omega)
  · rintro ⟨ha0, han, rfl⟩
    refine ⟨_, ⟨2 * a.toNat, by omega, by omega, rfl⟩, ?_⟩
    rw [bdryNext_iterate_hexRhombus n (by omega)]
    have hlt : 2 * a.toNat < 2 * n + 2 := by omega
    simp [rhombusCycle, hlt, Int.toNat_of_nonneg ha0]

theorem edgeFaces_rhombusRight (n : ℕ) :
    edgeFaces (bdryArc (hexRhombus n) (hexEdge5 (0, 0)) (2 * n + 2) (4 * n + 3)) =
      rhombusRight n := by
  ext ⟨a, b⟩
  simp only [mem_edgeFaces, mem_bdryArc_iff, mem_rhombusRight_iff]
  constructor
  · rintro ⟨_, ⟨k, hk1, hk2, rfl⟩, hL⟩
    rw [bdryNext_iterate_hexRhombus n (by omega)] at hL
    have h1 : ¬ (k < 2 * n + 2) := by omega
    dsimp only [rhombusCycle] at hL; simp only [h1, hk2, ↓reduceIte] at hL
    split_ifs at hL <;> (simp only [hexLeft_hexEdge1, hexLeft_hexEdge2, Prod.mk.injEq] at hL; omega)
  · rintro ⟨rfl, hb0, hbn⟩
    refine ⟨_, ⟨2 * n + 2 + 2 * b.toNat, by omega, by omega, rfl⟩, ?_⟩
    rw [bdryNext_iterate_hexRhombus n (by omega)]
    have h1 : ¬ (2 * n + 2 + 2 * b.toNat < 2 * n + 2) := by omega
    have h2 : 2 * n + 2 + 2 * b.toNat < 4 * n + 3 := by omega
    have hsub : 2 * n + 2 + 2 * b.toNat - (2 * n + 2) = 2 * b.toNat := by omega
    simp [rhombusCycle, h1, h2, hsub, Int.toNat_of_nonneg hb0]

theorem edgeFaces_rhombusTop (n : ℕ) :
    edgeFaces (bdryArc (hexRhombus n) (hexEdge5 (0, 0)) (4 * n + 3) (6 * n + 5)) =
      rhombusTop n := by
  ext ⟨a, b⟩
  simp only [mem_edgeFaces, mem_bdryArc_iff, mem_rhombusTop_iff]
  constructor
  · rintro ⟨_, ⟨k, hk1, hk2, rfl⟩, hL⟩
    rw [bdryNext_iterate_hexRhombus n (by omega)] at hL
    have h1 : ¬ (k < 2 * n + 2) := by omega
    have h2 : ¬ (k < 4 * n + 3) := by omega
    dsimp only [rhombusCycle] at hL; simp only [h1, h2, hk2, ↓reduceIte] at hL
    split_ifs at hL <;> (simp only [hexLeft_hexEdge2, hexLeft_hexEdge3, Prod.mk.injEq] at hL; omega)
  · rintro ⟨ha0, han, rfl⟩
    refine ⟨_, ⟨4 * n + 3 + 2 * ((n : ℤ) - a).toNat, by omega, by omega, rfl⟩, ?_⟩
    rw [bdryNext_iterate_hexRhombus n (by omega)]
    have h1 : ¬ (4 * n + 3 + 2 * ((n : ℤ) - a).toNat < 2 * n + 2) := by omega
    have h2 : ¬ (4 * n + 3 + 2 * ((n : ℤ) - a).toNat < 4 * n + 3) := by omega
    have h3 : 4 * n + 3 + 2 * ((n : ℤ) - a).toNat < 6 * n + 5 := by omega
    have hsub : 4 * n + 3 + 2 * ((n : ℤ) - a).toNat - (4 * n + 3) =
        2 * ((n : ℤ) - a).toNat := by omega
    simp [rhombusCycle, h1, h2, h3, hsub]
    omega

theorem edgeFaces_rhombusLeft (n : ℕ) :
    edgeFaces (bdryArc (hexRhombus n) (hexEdge5 (0, 0)) (6 * n + 5)
      (bdryOrbitLen (hexRhombus n) (hexEdge5 (0, 0)))) = rhombusLeft n := by
  rw [bdryOrbitLen_hexRhombus]
  ext ⟨a, b⟩
  simp only [mem_edgeFaces, mem_bdryArc_iff, mem_rhombusLeft_iff]
  constructor
  · rintro ⟨_, ⟨k, hk1, hk2, rfl⟩, hL⟩
    rw [bdryNext_iterate_hexRhombus n (by omega)] at hL
    have h1 : ¬ (k < 2 * n + 2) := by omega
    have h2 : ¬ (k < 4 * n + 3) := by omega
    have h3 : ¬ (k < 6 * n + 5) := by omega
    dsimp only [rhombusCycle] at hL; simp only [h1, h2, h3, hk2, ↓reduceIte] at hL
    split_ifs at hL <;> (simp only [hexLeft_hexEdge4, hexLeft_hexEdge5, Prod.mk.injEq] at hL; omega)
  · rintro ⟨rfl, hb0, hbn⟩
    refine ⟨_, ⟨6 * n + 5 + 2 * ((n : ℤ) - b).toNat, by omega, by omega, rfl⟩, ?_⟩
    rw [bdryNext_iterate_hexRhombus n (by omega)]
    have h1 : ¬ (6 * n + 5 + 2 * ((n : ℤ) - b).toNat < 2 * n + 2) := by omega
    have h2 : ¬ (6 * n + 5 + 2 * ((n : ℤ) - b).toNat < 4 * n + 3) := by omega
    have h3 : ¬ (6 * n + 5 + 2 * ((n : ℤ) - b).toNat < 6 * n + 5) := by omega
    have h4 : 6 * n + 5 + 2 * ((n : ℤ) - b).toNat < 8 * n + 6 := by omega
    have hsub : 6 * n + 5 + 2 * ((n : ℤ) - b).toNat - (6 * n + 5) =
        2 * ((n : ℤ) - b).toNat := by omega
    simp [rhombusCycle, h1, h2, h3, h4, hsub]
    omega

/-- Exact four-arc duality specialized to `hexRhombus n`. -/
theorem hexRhombus_duality (n : ℕ) (σ : (ℤ × ℤ) → Bool) :
    HasPrimalWalk (hexRhombus n) σ true (rhombusBottom n) (rhombusTop n) ↔
      ¬ HasPrimalWalk (hexRhombus n) σ false (rhombusRight n) (rhombusLeft n) := by
  have h := hex_four_arc_duality (isHexJordanDomain_hexRhombus n) (rhombusCycle_zero_mem n)
    (isFourArcCorners_hexRhombus n) σ
  rwa [edgeFaces_rhombusBottom, edgeFaces_rhombusTop, edgeFaces_rhombusRight,
    edgeFaces_rhombusLeft] at h

/-- Swapping coordinates turns a Bottom-to-Top walk in `hexRhombus n` into a Left-to-Right walk. -/
theorem hasPrimalWalk_hexRhombus_swap (n : ℕ) (σ : (ℤ × ℤ) → Bool) (c : Bool) :
    HasPrimalWalk (hexRhombus n) σ c (rhombusBottom n) (rhombusTop n) ↔
      HasPrimalWalk (hexRhombus n) (σ ∘ Prod.swap) c (rhombusLeft n) (rhombusRight n) := by
  have hswap : ∀ p, triangularSwapIso.toHom p = Prod.swap p := fun _ ↦ rfl
  constructor
  · rintro ⟨u, hu, v, hv, w, hw⟩
    refine ⟨triangularSwapIso.toHom u, ?_, triangularSwapIso.toHom v, ?_,
      w.map triangularSwapIso.toHom, fun p hp ↦ ?_⟩
    · simp only [mem_rhombusBottom_iff] at hu
      simp only [mem_rhombusLeft_iff, hswap, Prod.fst_swap, Prod.snd_swap]; omega
    · simp only [mem_rhombusTop_iff] at hv
      simp only [mem_rhombusRight_iff, hswap, Prod.fst_swap, Prod.snd_swap]; omega
    · rw [SimpleGraph.Walk.support_map, List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨hqD, hqσ⟩ := hw q hq
      exact ⟨swap_mem_hexRhombus_iff.mpr hqD, by simpa [hswap] using hqσ⟩
  · rintro ⟨u, hu, v, hv, w, hw⟩
    refine ⟨triangularSwapIso.toHom u, ?_, triangularSwapIso.toHom v, ?_,
      w.map triangularSwapIso.toHom, fun p hp ↦ ?_⟩
    · simp only [mem_rhombusLeft_iff] at hu
      simp only [mem_rhombusBottom_iff, hswap, Prod.fst_swap, Prod.snd_swap]; omega
    · simp only [mem_rhombusRight_iff] at hv
      simp only [mem_rhombusTop_iff, hswap, Prod.fst_swap, Prod.snd_swap]; omega
    · rw [SimpleGraph.Walk.support_map, List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨hqD, hqσ⟩ := hw q hq
      exact ⟨swap_mem_hexRhombus_iff.mpr hqD, by simpa [hswap] using hqσ⟩

end HexRhombus

/-! ### Section 3: The Rectangular Hexagonal Domain `hexRect w m` -/

section HexRect

/-- Rectangular hexagonal domain of width `w` and height `2 * m` in triangular coordinates:
sites `(a, b)` with `0 ≤ b ≤ 2 * m` and `0 ≤ 2 * a - b ≤ 2 * w`. -/
def hexRect (w m : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (0 : ℤ) (w + m)) ×ˢ (Finset.Icc (0 : ℤ) (2 * m))).filter fun p ↦
    0 ≤ 2 * p.1 - p.2 ∧ 2 * p.1 - p.2 ≤ 2 * w

@[simp] theorem mem_hexRect_iff {w m : ℕ} {p : ℤ × ℤ} :
    p ∈ hexRect w m ↔ 0 ≤ p.2 ∧ p.2 ≤ 2 * m ∧ 0 ≤ 2 * p.1 - p.2 ∧ 2 * p.1 - p.2 ≤ 2 * w := by
  simp only [hexRect, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  omega

/-- Diagonal-down walk of `k` steps `(-1, -1)` from `(a, b)` to `(a - k, b - k)`. -/
lemma exists_diagDown_walk (a b : ℤ) (k : ℕ) :
    ∃ w : SimpleGraph.triangularLatticeGraph.Walk (a, b) (a - k, b - k),
      ∀ p ∈ w.support, 2 * p.1 - p.2 ≤ 2 * a - b := by
  induction k generalizing a b with
  | zero =>
    refine ⟨SimpleGraph.Walk.nil.copy rfl (by simp), fun p hp ↦ ?_⟩
    simp only [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_nil,
      List.mem_singleton] at hp
    subst hp; exact le_rfl
  | succ k ih =>
    obtain ⟨w, hw⟩ := ih (a - 1) (b - 1)
    refine ⟨(SimpleGraph.Walk.cons (triAdj_diagDown (a, b)) w).copy rfl
      (by ext <;> simp <;> ring), fun p hp ↦ ?_⟩
    rw [SimpleGraph.Walk.support_copy] at hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact le_rfl
    · have := hw p hp'; omega

/-- Zigzag walk down the left spine of `hexRect w m` from `((k + 1) / 2, k)` to `(0, 0)`. -/
lemma exists_leftSpine_walk (w : ℕ) (hw : 1 ≤ w) (k : ℕ) :
    ∃ wk : SimpleGraph.triangularLatticeGraph.Walk ((((k + 1) / 2 : ℕ) : ℤ), (k : ℤ)) (0, 0),
      ∀ p ∈ wk.support, 0 ≤ p.2 ∧ p.2 ≤ k ∧ 0 ≤ 2 * p.1 - p.2 ∧ 2 * p.1 - p.2 ≤ 2 * w := by
  induction k with
  | zero =>
    refine ⟨SimpleGraph.Walk.nil, fun p hp ↦ ?_⟩
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hp
    subst hp; omega
  | succ k ih =>
    obtain ⟨wk, hwk⟩ := ih
    by_cases hpar : (k + 1) % 2 = 1
    · have hadj : SimpleGraph.triangularLatticeGraph.Adj
          ((((k + 1 + 1) / 2 : ℕ) : ℤ), ((k + 1 : ℕ) : ℤ))
          ((((k + 1) / 2 : ℕ) : ℤ), (k : ℤ)) := by
        have h := triAdj_diagDown ((((k + 1 + 1) / 2 : ℕ) : ℤ), ((k + 1 : ℕ) : ℤ))
        have heq : ((((k + 1 + 1) / 2 : ℕ) : ℤ) - 1, ((k + 1 : ℕ) : ℤ) - 1) =
            ((((k + 1) / 2 : ℕ) : ℤ), (k : ℤ)) := by ext <;> omega
        exact heq ▸ h
      refine ⟨.cons hadj wk, fun p hp ↦ ?_⟩
      rcases List.mem_cons.mp hp with rfl | hp'
      · omega
      · obtain ⟨h1, h2, h3, h4⟩ := hwk p hp'; omega
    · have hadj : SimpleGraph.triangularLatticeGraph.Adj
          ((((k + 1 + 1) / 2 : ℕ) : ℤ), ((k + 1 : ℕ) : ℤ))
          ((((k + 1) / 2 : ℕ) : ℤ), (k : ℤ)) := by
        have h := triAdj_down ((((k + 1 + 1) / 2 : ℕ) : ℤ), ((k + 1 : ℕ) : ℤ))
        have heq : ((((k + 1 + 1) / 2 : ℕ) : ℤ), ((k + 1 : ℕ) : ℤ) - 1) =
            ((((k + 1) / 2 : ℕ) : ℤ), (k : ℤ)) := by ext <;> omega
        exact heq ▸ h
      refine ⟨.cons hadj wk, fun p hp ↦ ?_⟩
      rcases List.mem_cons.mp hp with rfl | hp'
      · omega
      · obtain ⟨h1, h2, h3, h4⟩ := hwk p hp'; omega

/-- `hexRect w m` is a hexagonal Jordan domain for all `w ≥ 1` and `m : ℕ`. -/
theorem isHexJordanDomain_hexRect {w : ℕ} (hw : 1 ≤ w) (m : ℕ) :
    IsHexJordanDomain (hexRect w m) := by
  refine ⟨⟨(0, 0), by simp⟩, ?_, ?_⟩
  · have hto0 : ∀ p ∈ (hexRect w m : Set (ℤ × ℤ)),
        ∃ wk : SimpleGraph.triangularLatticeGraph.Walk p (0, 0),
          ∀ q ∈ wk.support, q ∈ (hexRect w m : Set (ℤ × ℤ)) := by
      rintro ⟨a, b⟩ hp
      simp only [Finset.mem_coe, mem_hexRect_iff] at hp
      set k := b.toNat
      have hbk : (k : ℤ) = b := Int.toNat_of_nonneg hp.1
      obtain ⟨w1, hw1⟩ := exists_horiz_walk a (((k + 1) / 2 : ℕ) : ℤ) b
      obtain ⟨w2, hw2⟩ := exists_leftSpine_walk w hw k
      refine ⟨w1.append (w2.copy (Prod.ext rfl hbk) rfl), fun q hq ↦ ?_⟩
      rw [SimpleGraph.Walk.support_append] at hq
      simp only [Finset.mem_coe, mem_hexRect_iff]
      rcases List.mem_append.mp hq with h1 | h2
      · obtain ⟨h2b, h1l, h1u⟩ := hw1 q h1; omega
      · have hmem := List.mem_of_mem_tail h2
        rw [SimpleGraph.Walk.support_copy] at hmem
        obtain ⟨h1, h2, h3, h4⟩ := hw2 q hmem; omega
    intro u hu v hv
    obtain ⟨wu, hwu⟩ := hto0 u hu
    obtain ⟨wv, hwv⟩ := hto0 v hv
    refine ⟨wu.append wv.reverse, fun q hq ↦ ?_⟩
    rw [SimpleGraph.Walk.support_append] at hq
    rcases List.mem_append.mp hq with h1 | h2
    · exact hwu q h1
    · have hmem := List.mem_of_mem_tail h2
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hmem
      exact hwv q hmem
  · have hbelow : ∀ (x y : ℤ), y < 0 →
        ∃ wk : SimpleGraph.triangularLatticeGraph.Walk (x, y) (0, -1),
          ∀ q ∈ wk.support, q ∈ ((hexRect w m : Set (ℤ × ℤ))ᶜ) := by
      intro x y hy
      obtain ⟨w1, hw1⟩ := exists_horiz_walk x 0 y
      obtain ⟨w2, hw2⟩ := exists_vert_walk 0 y (-1)
      refine ⟨w1.append w2, fun q hq ↦ ?_⟩
      rw [SimpleGraph.Walk.support_append] at hq
      simp only [Set.mem_compl_iff, Finset.mem_coe, mem_hexRect_iff]
      rcases List.mem_append.mp hq with h1 | h2
      · obtain ⟨h2y, _, _⟩ := hw1 q h1; omega
      · obtain ⟨_, _, h2u⟩ := hw2 q (List.mem_of_mem_tail h2); omega
    have hto_out : ∀ p ∈ ((hexRect w m : Set (ℤ × ℤ))ᶜ),
        ∃ wk : SimpleGraph.triangularLatticeGraph.Walk p (0, -1),
          ∀ q ∈ wk.support, q ∈ ((hexRect w m : Set (ℤ × ℤ))ᶜ) := by
      rintro ⟨a, b⟩ hp
      simp only [Set.mem_compl_iff, Finset.mem_coe, mem_hexRect_iff] at hp
      by_cases hb0 : b < 0
      · exact hbelow a b hb0
      · by_cases hleft : 2 * a - b < 0
        · set k := (b + 1).toNat
          have hk : (k : ℤ) = b + 1 := Int.toNat_of_nonneg (by omega)
          obtain ⟨w1, hw1⟩ := exists_diagDown_walk a b k
          obtain ⟨w2, hw2⟩ := hbelow (a - k) (b - k) (by omega)
          refine ⟨w1.append w2, fun q hq ↦ ?_⟩
          rw [SimpleGraph.Walk.support_append] at hq
          rcases List.mem_append.mp hq with h1 | h2
          · have := hw1 q h1
            simp only [Set.mem_compl_iff, Finset.mem_coe, mem_hexRect_iff]; omega
          · exact hw2 q (List.mem_of_mem_tail h2)
        · by_cases hright : 2 * (w : ℤ) < 2 * a - b
          · obtain ⟨w1, hw1⟩ := exists_vert_walk a b (-1)
            obtain ⟨w2, hw2⟩ := hbelow a (-1) (by omega)
            refine ⟨w1.append w2, fun q hq ↦ ?_⟩
            rw [SimpleGraph.Walk.support_append] at hq
            rcases List.mem_append.mp hq with h1 | h2
            · obtain ⟨h1a, _, h2u⟩ := hw1 q h1
              simp only [Set.mem_compl_iff, Finset.mem_coe, mem_hexRect_iff]; omega
            · exact hw2 q (List.mem_of_mem_tail h2)
          · have hbm : 2 * (m : ℤ) < b := by omega
            set k := (b + 1).toNat
            have hk : (k : ℤ) = b + 1 := Int.toNat_of_nonneg (by omega)
            obtain ⟨w1, hw1⟩ := exists_horiz_walk a (-1) b
            obtain ⟨w2, hw2⟩ := exists_diagDown_walk (-1) b k
            obtain ⟨w3, hw3⟩ := hbelow (-1 - k) (b - k) (by omega)
            refine ⟨w1.append (w2.append w3), fun q hq ↦ ?_⟩
            rw [SimpleGraph.Walk.support_append] at hq
            rcases List.mem_append.mp hq with h1 | h23
            · obtain ⟨h2b, _, _⟩ := hw1 q h1
              simp only [Set.mem_compl_iff, Finset.mem_coe, mem_hexRect_iff]; omega
            · have h23' := List.mem_of_mem_tail h23
              rw [SimpleGraph.Walk.support_append] at h23'
              rcases List.mem_append.mp h23' with h2 | h3
              · have := hw2 q h2
                simp only [Set.mem_compl_iff, Finset.mem_coe, mem_hexRect_iff]; omega
              · exact hw3 q (List.mem_of_mem_tail h3)
    intro u hu v hv
    obtain ⟨wu, hwu⟩ := hto_out u hu
    obtain ⟨wv, hwv⟩ := hto_out v hv
    refine ⟨wu.append wv.reverse, fun q hq ↦ ?_⟩
    rw [SimpleGraph.Walk.support_append] at hq
    rcases List.mem_append.mp hq with h1 | h2
    · exact hwu q h1
    · have hmem := List.mem_of_mem_tail h2
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hmem
      exact hwv q hmem

/-- Right-side boundary edge helper for `rectCycle w m`. -/
def rectRightEdge (w t : ℕ) : HexDirEdge :=
  if t % 4 = 0 then hexEdge1 ((w : ℤ) + (t / 4 : ℕ), 2 * (t / 4 : ℕ))
  else if t % 4 = 1 then hexEdge2 ((w : ℤ) + (t / 4 : ℕ), 2 * (t / 4 : ℕ))
  else if t % 4 = 2 then hexEdge1 ((w : ℤ) + (t / 4 : ℕ), 2 * (t / 4 : ℕ) + 1)
  else hexEdge0 ((w : ℤ) + (t / 4 : ℕ) + 1, 2 * (t / 4 : ℕ) + 2)

/-- Left-side boundary edge helper for `rectCycle w m`. -/
def rectLeftEdge (m t : ℕ) : HexDirEdge :=
  if t % 4 = 0 then hexEdge4 ((m : ℤ) - (t / 4 : ℕ), 2 * ((m : ℤ) - (t / 4 : ℕ)))
  else if t % 4 = 1 then hexEdge5 ((m : ℤ) - (t / 4 : ℕ), 2 * ((m : ℤ) - (t / 4 : ℕ)))
  else if t % 4 = 2 then hexEdge4 ((m : ℤ) - (t / 4 : ℕ), 2 * ((m : ℤ) - (t / 4 : ℕ)) - 1)
  else hexEdge3 ((m : ℤ) - (t / 4 : ℕ) - 1, 2 * ((m : ℤ) - (t / 4 : ℕ)) - 2)

/-- Explicit CCW boundary cycle of `hexRect w m` of length `4 * w + 8 * m + 6` starting at
`hexEdge5 (0, 0)`. -/
def rectCycle (w m : ℕ) (k : ℕ) : HexDirEdge :=
  if k < 2 * w + 2 then
    if k % 2 = 0 then hexEdge5 ((k / 2 : ℕ), 0) else hexEdge0 ((k / 2 : ℕ), 0)
  else if k < 2 * w + 4 * m + 3 then
    rectRightEdge w (k - (2 * w + 2))
  else if k < 4 * w + 4 * m + 5 then
    if (k - (2 * w + 4 * m + 3)) % 2 = 0 then
      hexEdge2 ((w : ℤ) + m - ((k - (2 * w + 4 * m + 3)) / 2 : ℕ), 2 * m)
    else hexEdge3 ((w : ℤ) + m - ((k - (2 * w + 4 * m + 3)) / 2 : ℕ), 2 * m)
  else if k < 4 * w + 8 * m + 6 then
    rectLeftEdge m (k - (4 * w + 4 * m + 5))
  else hexEdge5 (0, 0)

theorem rectCycle_zero (w m : ℕ) : rectCycle w m 0 = hexEdge5 (0, 0) := by
  simp [rectCycle]

theorem rectCycle_zero_mem (w m : ℕ) : hexEdge5 (0, 0) ∈ bdryEdges (hexRect w m) := by
  rw [mem_bdryEdges_iff]; simp

theorem rectCycle_step {w : ℕ} (hw : 1 ≤ w) (m : ℕ) :
    ∀ k < 4 * w + 8 * m + 6,
      bdryNext (hexRect w m) (rectCycle w m k) = rectCycle w m (k + 1) := by
  intro k hk
  unfold rectCycle
  by_cases h1 : k < 2 * w + 2
  · simp only [h1, ↓reduceIte]
    unfold rectRightEdge
    split_ifs <;> try omega
    all_goals first
      | (rw [bdryNext_hexEdge5]; split_ifs with hmem
         · simp only [mem_hexRect_iff] at hmem; omega
         · congr 1; ext <;> omega)
      | (rw [bdryNext_hexEdge0]; split_ifs with hmem
         · first | (congr 1; ext <;> omega) | (simp only [mem_hexRect_iff] at hmem; omega)
         · first | (congr 1; ext <;> omega) | (simp only [mem_hexRect_iff] at hmem; omega))
  · by_cases h2 : k < 2 * w + 4 * m + 3
    · simp only [h1, h2, ↓reduceIte]
      unfold rectRightEdge
      split_ifs <;> try omega
      all_goals first
        | (rw [bdryNext_hexEdge0]; split_ifs with hmem
           · simp only [mem_hexRect_iff] at hmem; omega
           · congr 1; ext <;> omega)
        | (rw [bdryNext_hexEdge1]; split_ifs with hmem
           · first | (congr 1; ext <;> omega) | (simp only [mem_hexRect_iff] at hmem; omega)
           · first | (congr 1; ext <;> omega) | (simp only [mem_hexRect_iff] at hmem; omega))
        | (rw [bdryNext_hexEdge2]; split_ifs with hmem
           · congr 1; ext <;> omega
           · simp only [mem_hexRect_iff] at hmem; omega)
    · by_cases h3 : k < 4 * w + 4 * m + 5
      · simp only [h1, h2, h3, ↓reduceIte]
        unfold rectLeftEdge
        split_ifs <;> try omega
        all_goals first
          | (rw [bdryNext_hexEdge2]; split_ifs with hmem
             · simp only [mem_hexRect_iff] at hmem; omega
             · congr 1; ext <;> omega)
          | (rw [bdryNext_hexEdge3]; split_ifs with hmem
             · first | (congr 1; ext <;> omega) | (simp only [mem_hexRect_iff] at hmem; omega)
             · first | (congr 1; ext <;> omega) | (simp only [mem_hexRect_iff] at hmem; omega))
      · simp only [h1, h2, h3, hk, ↓reduceIte]
        set t := k - (4 * w + 4 * m + 5)
        have ht_lt : t < 4 * m + 1 := by omega
        by_cases hk1 : k + 1 < 4 * w + 8 * m + 6
        · have h1' : ¬ (k + 1 < 2 * w + 2) := by omega
          have h2' : ¬ (k + 1 < 2 * w + 4 * m + 3) := by omega
          have h3' : ¬ (k + 1 < 4 * w + 4 * m + 5) := by omega
          have ht1 : k + 1 - (4 * w + 4 * m + 5) = t + 1 := by omega
          simp only [h1', h2', h3', hk1, ↓reduceIte, ht1]
          have hmod : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
          rcases hmod with hm | hm | hm | hm
          · have hm1 : (t + 1) % 4 = 1 := by omega
            have hd : (t + 1) / 4 = t / 4 := by omega
            simp only [rectLeftEdge, hm, hm1, hd, ↓reduceIte,
              show (1 : ℕ) ≠ 0 by decide, bdryNext_hexEdge4]
            split_ifs with hmem
            · simp only [mem_hexRect_iff] at hmem; omega
            · rfl
          · have hm1 : (t + 1) % 4 = 2 := by omega
            have hd : (t + 1) / 4 = t / 4 := by omega
            simp only [rectLeftEdge, hm, hm1, hd, ↓reduceIte,
              show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide,
              show (2 : ℕ) ≠ 1 by decide, bdryNext_hexEdge5]
            split_ifs with hmem
            · rfl
            · simp only [mem_hexRect_iff] at hmem; omega
          · have hm1 : (t + 1) % 4 = 3 := by omega
            have hd : (t + 1) / 4 = t / 4 := by omega
            simp only [rectLeftEdge, hm, hm1, hd, ↓reduceIte,
              show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
              show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
              show (3 : ℕ) ≠ 2 by decide, bdryNext_hexEdge4]
            split_ifs with hmem
            · congr 1; ext <;> omega
            · simp only [mem_hexRect_iff] at hmem; omega
          · have hm1 : (t + 1) % 4 = 0 := by omega
            have hd : (t + 1) / 4 = t / 4 + 1 := by omega
            simp only [rectLeftEdge, hm, hm1, hd, ↓reduceIte,
              show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
              show (3 : ℕ) ≠ 2 by decide, bdryNext_hexEdge3]
            split_ifs with hmem
            · simp only [mem_hexRect_iff] at hmem; omega
            · congr 1; ext <;> omega
        · have h1' : ¬ (k + 1 < 2 * w + 2) := by omega
          have h2' : ¬ (k + 1 < 2 * w + 4 * m + 3) := by omega
          have h3' : ¬ (k + 1 < 4 * w + 4 * m + 5) := by omega
          have ht_eq : t = 4 * m := by omega
          have hm : t % 4 = 0 := by omega
          have hd : t / 4 = m := by omega
          simp only [h1', h2', h3', hk1, ↓reduceIte, rectLeftEdge, hm, hd, bdryNext_hexEdge4]
          split_ifs with hmem
          · simp only [mem_hexRect_iff] at hmem; omega
          · congr 1; ext <;> omega

theorem rectCycle_ne_zero (w m : ℕ) {k : ℕ} (hk0 : 0 < k) (hkN : k < 4 * w + 8 * m + 6) :
    rectCycle w m k ≠ hexEdge5 (0, 0) := by
  intro heq
  unfold rectCycle rectRightEdge rectLeftEdge at heq
  split_ifs at heq
  all_goals first
    | (have := congrArg hexLeft heq; simp at this; omega)
    | simp [hexEdge0, hexEdge1, hexEdge2, hexEdge3, hexEdge4, hexEdge5] at heq

theorem bdryOrbitLen_hexRect {w : ℕ} (hw : 1 ≤ w) (m : ℕ) :
    bdryOrbitLen (hexRect w m) (hexEdge5 (0, 0)) = 4 * w + 8 * m + 6 := by
  have h0 : rectCycle w m 0 = hexEdge5 (0, 0) := rectCycle_zero w m
  rw [← h0]
  exact bdryOrbitLen_eq_of_cycle (by omega) (h0.symm ▸ rectCycle_zero_mem w m)
    (rectCycle_step hw m) (by unfold rectCycle; split_ifs <;> first | rfl | omega)
    (fun k hk0 hkN ↦ h0.symm ▸ rectCycle_ne_zero w m hk0 hkN)

theorem bdryNext_iterate_hexRect {w : ℕ} (hw : 1 ≤ w) (m : ℕ) {k : ℕ}
    (hk : k ≤ 4 * w + 8 * m + 6) :
    (bdryNext (hexRect w m))^[k] (hexEdge5 (0, 0)) = rectCycle w m k := by
  rw [← rectCycle_zero w m]
  exact bdryNext_iterate_eq_of_cycle (rectCycle_step hw m) k hk

/-- Explicit formula for boundary edges along the top side of `hexRect w m`. -/
theorem rectCycle_top_eq {w : ℕ} (hw : 1 ≤ w) (m : ℕ) {t : ℕ} (ht : t < 2 * w + 2) :
    (bdryNext (hexRect w m))^[2 * w + 4 * m + 3 + t] (hexEdge5 (0, 0)) =
      if t % 2 = 0 then hexEdge2 ((w : ℤ) + m - (t / 2 : ℕ), 2 * m)
      else hexEdge3 ((w : ℤ) + m - (t / 2 : ℕ), 2 * m) := by
  rw [bdryNext_iterate_hexRect hw m (by omega)]
  have h1 : ¬ (2 * w + 4 * m + 3 + t < 2 * w + 2) := by omega
  have h2 : ¬ (2 * w + 4 * m + 3 + t < 2 * w + 4 * m + 3) := by omega
  have h3 : 2 * w + 4 * m + 3 + t < 4 * w + 4 * m + 5 := by omega
  have hsub : 2 * w + 4 * m + 3 + t - (2 * w + 4 * m + 3) = t := by omega
  simp only [rectCycle, h1, h2, h3, hsub, ↓reduceIte]

theorem isFourArcCorners_hexRect {w : ℕ} (hw : 1 ≤ w) (m : ℕ) :
    IsFourArcCorners (hexRect w m) (hexEdge5 (0, 0))
      (2 * w + 2) (2 * w + 4 * m + 3) (4 * w + 4 * m + 5) where
  k2_pos := by omega
  k2_lt_k3 := by omega
  k3_lt_k4 := by omega
  k4_lt_N := by rw [bdryOrbitLen_hexRect hw m]; omega
  corner0 := by
    rw [bdryOrbitLen_hexRect hw m, bdryNext_iterate_hexRect hw m (by omega)]
    have h1 : ¬ (4 * w + 8 * m + 6 - 1 < 2 * w + 2) := by omega
    have h2 : ¬ (4 * w + 8 * m + 6 - 1 < 2 * w + 4 * m + 3) := by omega
    have h3 : ¬ (4 * w + 8 * m + 6 - 1 < 4 * w + 4 * m + 5) := by omega
    have h4 : 4 * w + 8 * m + 6 - 1 < 4 * w + 8 * m + 6 := by omega
    have hm : (4 * w + 8 * m + 6 - 1 - (4 * w + 4 * m + 5)) % 4 = 0 := by omega
    have hd : (4 * w + 8 * m + 6 - 1 - (4 * w + 4 * m + 5)) / 4 = m := by omega
    simp only [rectCycle, rectLeftEdge, h1, h2, h3, h4, hm, hd, ↓reduceIte, hexLeft_hexEdge4,
      hexLeft_hexEdge5]
    exact Prod.ext (by omega) (by omega)
  corner2 := by
    rw [bdryNext_iterate_hexRect hw m (by omega), bdryNext_iterate_hexRect hw m (by omega)]
    have ha1 : 2 * w + 2 - 1 < 2 * w + 2 := by omega
    have ham : ¬ ((2 * w + 2 - 1) % 2 = 0) := by omega
    have had : (2 * w + 2 - 1) / 2 = w := by omega
    have hb1 : ¬ (2 * w + 2 < 2 * w + 2) := by omega
    have hb2 : 2 * w + 2 < 2 * w + 4 * m + 3 := by omega
    have hbm : (2 * w + 2 - (2 * w + 2)) % 4 = 0 := by omega
    have hbd : (2 * w + 2 - (2 * w + 2)) / 4 = 0 := by omega
    simp only [rectCycle, rectRightEdge, ha1, ham, had, hb1, hb2, hbm, hbd, ↓reduceIte,
      hexLeft_hexEdge0, hexLeft_hexEdge1]
    exact Prod.ext (by omega) (by omega)
  corner3 := by
    rw [bdryNext_iterate_hexRect hw m (by omega), bdryNext_iterate_hexRect hw m (by omega)]
    have ha1 : ¬ (2 * w + 4 * m + 3 - 1 < 2 * w + 2) := by omega
    have ha2 : 2 * w + 4 * m + 3 - 1 < 2 * w + 4 * m + 3 := by omega
    have ham : (2 * w + 4 * m + 3 - 1 - (2 * w + 2)) % 4 = 0 := by omega
    have had : (2 * w + 4 * m + 3 - 1 - (2 * w + 2)) / 4 = m := by omega
    have hb1 : ¬ (2 * w + 4 * m + 3 < 2 * w + 2) := by omega
    have hb2 : ¬ (2 * w + 4 * m + 3 < 2 * w + 4 * m + 3) := by omega
    have hb3 : 2 * w + 4 * m + 3 < 4 * w + 4 * m + 5 := by omega
    have hbm : (2 * w + 4 * m + 3 - (2 * w + 4 * m + 3)) % 2 = 0 := by omega
    have hbd : (2 * w + 4 * m + 3 - (2 * w + 4 * m + 3)) / 2 = 0 := by omega
    simp only [rectCycle, rectRightEdge, ha1, ha2, ham, had, hb1, hb2, hb3, hbm, hbd, ↓reduceIte,
      hexLeft_hexEdge1, hexLeft_hexEdge2]
    exact Prod.ext (by omega) (by omega)
  corner4 := by
    rw [bdryNext_iterate_hexRect hw m (by omega), bdryNext_iterate_hexRect hw m (by omega)]
    have ha1 : ¬ (4 * w + 4 * m + 5 - 1 < 2 * w + 2) := by omega
    have ha2 : ¬ (4 * w + 4 * m + 5 - 1 < 2 * w + 4 * m + 3) := by omega
    have ha3 : 4 * w + 4 * m + 5 - 1 < 4 * w + 4 * m + 5 := by omega
    have ham : ¬ ((4 * w + 4 * m + 5 - 1 - (2 * w + 4 * m + 3)) % 2 = 0) := by omega
    have had : (4 * w + 4 * m + 5 - 1 - (2 * w + 4 * m + 3)) / 2 = w := by omega
    have hb1 : ¬ (4 * w + 4 * m + 5 < 2 * w + 2) := by omega
    have hb2 : ¬ (4 * w + 4 * m + 5 < 2 * w + 4 * m + 3) := by omega
    have hb3 : ¬ (4 * w + 4 * m + 5 < 4 * w + 4 * m + 5) := by omega
    have hb4 : 4 * w + 4 * m + 5 < 4 * w + 8 * m + 6 := by omega
    have hbm : (4 * w + 4 * m + 5 - (4 * w + 4 * m + 5)) % 4 = 0 := by omega
    have hbd : (4 * w + 4 * m + 5 - (4 * w + 4 * m + 5)) / 4 = 0 := by omega
    simp only [rectCycle, rectLeftEdge, ha1, ha2, ha3, ham, had, hb1, hb2, hb3, hb4, hbm, hbd,
      ↓reduceIte, hexLeft_hexEdge3, hexLeft_hexEdge4]
    exact Prod.ext (by omega) (by omega)

/-- Bottom boundary face set of `hexRect w m`. -/
def rectBottom (w m : ℕ) : Finset (ℤ × ℤ) := (hexRect w m).filter fun p ↦ p.2 = 0

/-- Right boundary face set of `hexRect w m`. -/
def rectRight (w m : ℕ) : Finset (ℤ × ℤ) := (hexRect w m).filter fun p ↦ 2 * w - 1 ≤ 2 * p.1 - p.2

/-- Top boundary face set of `hexRect w m`. -/
def rectTop (w m : ℕ) : Finset (ℤ × ℤ) := (hexRect w m).filter fun p ↦ p.2 = 2 * m

/-- Left boundary face set of `hexRect w m`. -/
def rectLeft (w m : ℕ) : Finset (ℤ × ℤ) := (hexRect w m).filter fun p ↦ 2 * p.1 - p.2 ≤ 1

@[simp] theorem mem_rectBottom_iff {w m : ℕ} {p : ℤ × ℤ} :
    p ∈ rectBottom w m ↔ p.2 = 0 ∧ 0 ≤ p.1 ∧ p.1 ≤ w := by
  simp only [rectBottom, Finset.mem_filter, mem_hexRect_iff]; omega

@[simp] theorem mem_rectRight_iff {w m : ℕ} {p : ℤ × ℤ} :
    p ∈ rectRight w m ↔ 0 ≤ p.2 ∧ p.2 ≤ 2 * m ∧ 2 * w - 1 ≤ 2 * p.1 - p.2 ∧
      2 * p.1 - p.2 ≤ 2 * w ∧ 0 ≤ 2 * p.1 - p.2 := by
  simp only [rectRight, Finset.mem_filter, mem_hexRect_iff]; omega

@[simp] theorem mem_rectTop_iff {w m : ℕ} {p : ℤ × ℤ} :
    p ∈ rectTop w m ↔ p.2 = 2 * m ∧ (m : ℤ) ≤ p.1 ∧ p.1 ≤ w + m := by
  simp only [rectTop, Finset.mem_filter, mem_hexRect_iff]; omega

@[simp] theorem mem_rectLeft_iff {w m : ℕ} {p : ℤ × ℤ} :
    p ∈ rectLeft w m ↔ 0 ≤ p.2 ∧ p.2 ≤ 2 * m ∧ 0 ≤ 2 * p.1 - p.2 ∧
      2 * p.1 - p.2 ≤ 1 ∧ 2 * p.1 - p.2 ≤ 2 * w := by
  simp only [rectLeft, Finset.mem_filter, mem_hexRect_iff]; omega

theorem edgeFaces_rectBottom {w : ℕ} (hw : 1 ≤ w) (m : ℕ) :
    edgeFaces (bdryArc (hexRect w m) (hexEdge5 (0, 0)) 0 (2 * w + 2)) = rectBottom w m := by
  ext ⟨a, b⟩
  simp only [mem_edgeFaces, mem_bdryArc_iff, mem_rectBottom_iff]
  constructor
  · rintro ⟨_, ⟨k, _, hk, rfl⟩, hL⟩
    rw [bdryNext_iterate_hexRect hw m (by omega)] at hL
    unfold rectCycle at hL; simp only [hk, ↓reduceIte] at hL
    split_ifs at hL <;> (simp only [hexLeft_hexEdge5, hexLeft_hexEdge0, Prod.mk.injEq] at hL; omega)
  · rintro ⟨rfl, ha0, haw⟩
    refine ⟨_, ⟨2 * a.toNat, by omega, by omega, rfl⟩, ?_⟩
    rw [bdryNext_iterate_hexRect hw m (by omega)]
    unfold rectCycle; split_ifs <;> first | omega | (simp; omega)

theorem edgeFaces_rectRight {w : ℕ} (hw : 1 ≤ w) (m : ℕ) :
    edgeFaces (bdryArc (hexRect w m) (hexEdge5 (0, 0)) (2 * w + 2) (2 * w + 4 * m + 3)) =
      rectRight w m := by
  ext ⟨a, b⟩
  simp only [mem_edgeFaces, mem_bdryArc_iff, mem_rectRight_iff]
  constructor
  · rintro ⟨_, ⟨k, hk1, hk2, rfl⟩, hL⟩
    rw [bdryNext_iterate_hexRect hw m (by omega)] at hL
    have h1 : ¬ (k < 2 * w + 2) := by omega
    unfold rectCycle rectRightEdge at hL; simp only [h1, hk2, ↓reduceIte] at hL
    split_ifs at hL <;>
      (simp only [hexLeft_hexEdge0, hexLeft_hexEdge1, hexLeft_hexEdge2, Prod.mk.injEq] at hL; omega)
  · rintro ⟨hb0, hbm, hlo, hhi, _⟩
    by_cases htop : 2 * a - b = 2 * w
    · set r := (b / 2).toNat
      refine ⟨_, ⟨2 * w + 2 + 4 * r, by omega, by omega, rfl⟩, ?_⟩
      rw [bdryNext_iterate_hexRect hw m (by omega)]
      unfold rectCycle rectRightEdge; split_ifs <;> first | omega | (simp; omega)
    · set r := ((b - 1) / 2).toNat
      refine ⟨_, ⟨2 * w + 2 + (4 * r + 2), by omega, by omega, rfl⟩, ?_⟩
      rw [bdryNext_iterate_hexRect hw m (by omega)]
      unfold rectCycle rectRightEdge; split_ifs <;> first | omega | (simp; omega)

theorem edgeFaces_rectTop {w : ℕ} (hw : 1 ≤ w) (m : ℕ) :
    edgeFaces (bdryArc (hexRect w m) (hexEdge5 (0, 0)) (2 * w + 4 * m + 3) (4 * w + 4 * m + 5)) =
      rectTop w m := by
  ext ⟨a, b⟩
  simp only [mem_edgeFaces, mem_bdryArc_iff, mem_rectTop_iff]
  constructor
  · rintro ⟨_, ⟨k, hk1, hk2, rfl⟩, hL⟩
    rw [bdryNext_iterate_hexRect hw m (by omega)] at hL
    have h1 : ¬ (k < 2 * w + 2) := by omega
    have h2 : ¬ (k < 2 * w + 4 * m + 3) := by omega
    unfold rectCycle at hL; simp only [h1, h2, hk2, ↓reduceIte] at hL
    split_ifs at hL <;> (simp only [hexLeft_hexEdge2, hexLeft_hexEdge3, Prod.mk.injEq] at hL; omega)
  · rintro ⟨rfl, ham, hawm⟩
    set j := ((w : ℤ) + m - a).toNat
    refine ⟨_, ⟨2 * w + 4 * m + 3 + 2 * j, by omega, by omega, rfl⟩, ?_⟩
    rw [bdryNext_iterate_hexRect hw m (by omega)]
    unfold rectCycle; split_ifs <;> first | omega | (simp; omega)

theorem edgeFaces_rectLeft {w : ℕ} (hw : 1 ≤ w) (m : ℕ) :
    edgeFaces (bdryArc (hexRect w m) (hexEdge5 (0, 0)) (4 * w + 4 * m + 5)
      (bdryOrbitLen (hexRect w m) (hexEdge5 (0, 0)))) = rectLeft w m := by
  rw [bdryOrbitLen_hexRect hw m]
  ext ⟨a, b⟩
  simp only [mem_edgeFaces, mem_bdryArc_iff, mem_rectLeft_iff]
  constructor
  · rintro ⟨_, ⟨k, hk1, hk2, rfl⟩, hL⟩
    rw [bdryNext_iterate_hexRect hw m (by omega)] at hL
    have h1 : ¬ (k < 2 * w + 2) := by omega
    have h2 : ¬ (k < 2 * w + 4 * m + 3) := by omega
    have h3 : ¬ (k < 4 * w + 4 * m + 5) := by omega
    unfold rectCycle rectLeftEdge at hL; simp only [h1, h2, h3, hk2, ↓reduceIte] at hL
    split_ifs at hL <;>
      (simp only [hexLeft_hexEdge3, hexLeft_hexEdge4, hexLeft_hexEdge5, Prod.mk.injEq] at hL; omega)
  · rintro ⟨hb0, hbm, hlo, hhi, _⟩
    by_cases hev : 2 * a - b = 0
    · set r := ((m : ℤ) - a).toNat
      refine ⟨_, ⟨4 * w + 4 * m + 5 + 4 * r, by omega, by omega, rfl⟩, ?_⟩
      rw [bdryNext_iterate_hexRect hw m (by omega)]
      unfold rectCycle rectLeftEdge; split_ifs <;> first | omega | (simp; omega)
    · set r := ((m : ℤ) - a).toNat
      refine ⟨_, ⟨4 * w + 4 * m + 5 + (4 * r + 2), by omega, by omega, rfl⟩, ?_⟩
      rw [bdryNext_iterate_hexRect hw m (by omega)]
      unfold rectCycle rectLeftEdge; split_ifs <;> first | omega | (simp; omega)

/-- Exact four-arc duality specialized to `hexRect w m`. -/
theorem hexRect_duality {w : ℕ} (hw : 1 ≤ w) (m : ℕ) (σ : (ℤ × ℤ) → Bool) :
    HasPrimalWalk (hexRect w m) σ true (rectBottom w m) (rectTop w m) ↔
      ¬ HasPrimalWalk (hexRect w m) σ false (rectRight w m) (rectLeft w m) := by
  have h := hex_four_arc_duality (isHexJordanDomain_hexRect hw m) (rectCycle_zero_mem w m)
    (isFourArcCorners_hexRect hw m) σ
  rwa [edgeFaces_rectBottom hw m, edgeFaces_rectTop hw m, edgeFaces_rectRight hw m,
    edgeFaces_rectLeft hw m] at h

/-- Vertical reflection across `x = w / 2` preserves `hexRect w m`. -/
theorem vertReflAt_mem_hexRect_iff (w m : ℕ) (p : ℤ × ℤ) :
    triangularVertReflAt w p ∈ hexRect w m ↔ p ∈ hexRect w m := by
  simp only [triangularVertReflAt_def, mem_hexRect_iff]; omega

theorem vertReflAt_mem_rectLeft_iff (w m : ℕ) (p : ℤ × ℤ) :
    triangularVertReflAt w p ∈ rectLeft w m ↔ p ∈ rectRight w m := by
  simp only [triangularVertReflAt_def, mem_rectLeft_iff, mem_rectRight_iff]; omega

theorem vertReflAt_mem_rectRight_iff (w m : ℕ) (p : ℤ × ℤ) :
    triangularVertReflAt w p ∈ rectRight w m ↔ p ∈ rectLeft w m := by
  simp only [triangularVertReflAt_def, mem_rectRight_iff, mem_rectLeft_iff]; omega

theorem vertReflAt_mem_rectTop_iff (w m : ℕ) (p : ℤ × ℤ) :
    triangularVertReflAt w p ∈ rectTop w m ↔ p ∈ rectTop w m := by
  simp only [triangularVertReflAt_def, mem_rectTop_iff]; omega

theorem vertReflAt_mem_rectBottom_iff (w m : ℕ) (p : ℤ × ℤ) :
    triangularVertReflAt w p ∈ rectBottom w m ↔ p ∈ rectBottom w m := by
  simp only [triangularVertReflAt_def, mem_rectBottom_iff]; omega

/-- Doubling decomposition: `hexRect (2 * w) m` is the union of `hexRect w m` and its vertical
reflection across `x = w`. -/
theorem hexRect_double_eq_union (w m : ℕ) :
    hexRect (2 * w) m = hexRect w m ∪ (hexRect w m).image (triangularVertReflAt (2 * w)) := by
  ext ⟨a, b⟩
  simp only [Finset.mem_union, Finset.mem_image, mem_hexRect_iff, triangularVertReflAt_def]
  constructor
  · intro h
    by_cases hle : 2 * a - b ≤ 2 * (w : ℤ)
    · left; omega
    · right
      refine ⟨(2 * (w : ℤ) + b - a, b), by omega, Prod.ext (by ring) rfl⟩
  · rintro (h | ⟨⟨x, y⟩, hxy, heq⟩)
    · omega
    · simp only [Prod.mk.injEq] at heq; omega

/-- First vertex of a walk's support equals its starting vertex. -/
lemma walk_support_zero {V : Type*} {G : SimpleGraph V} {u v : V} (w : G.Walk u v) :
    w.support[0]'(List.length_pos_iff.mpr (SimpleGraph.Walk.support_ne_nil w)) = u := by
  cases w <;> rfl

/-- Consecutive vertices in a walk's support are adjacent in `G`. -/
lemma walk_support_adj {V : Type*} {G : SimpleGraph V} {u v : V} (w : G.Walk u v) :
    ∀ k (hk : k + 1 < w.support.length),
      G.Adj (w.support[k]'(by omega)) (w.support[k + 1]'hk) := by
  induction w with
  | nil => intro k hk; simp at hk
  | @cons a b c h w₁ ih =>
    intro k hk
    cases k with
    | zero =>
      have h0 : w₁.support[0]'(List.length_pos_iff.mpr (SimpleGraph.Walk.support_ne_nil w₁)) = b :=
        walk_support_zero w₁
      simpa [h0] using h
    | succ k' => exact ih k' (by simpa using hk)

/-- Extracting a subwalk between indices `i ≤ j` of a graph walk's support. -/
lemma exists_subwalk_of_support {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) {i j : ℕ} (hij : i ≤ j) (hj : j < w.support.length) :
    ∃ w' : G.Walk (w.support[i]'(by omega)) (w.support[j]'hj),
      ∀ p ∈ w'.support, ∃ k, i ≤ k ∧ k ≤ j ∧ ∃ hk : k < w.support.length, w.support[k]'hk = p := by
  induction w generalizing i j with
  | nil =>
    have hi0 : i = 0 := by simp at hj; omega
    have hj0 : j = 0 := by simp at hj; omega
    subst hi0; subst hj0
    refine ⟨.nil, fun p hp ↦ ?_⟩
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hp
    exact ⟨0, le_rfl, le_rfl, hj, hp.symm⟩
  | @cons a b c h w₁ ih =>
    cases j with
    | zero =>
      have hi0 : i = 0 := by omega
      subst hi0
      refine ⟨.nil, fun p hp ↦ ?_⟩
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hp
      exact ⟨0, le_rfl, le_rfl, hj, hp.symm⟩
    | succ j' =>
      have hj' : j' < w₁.support.length := by
        simp only [SimpleGraph.Walk.support_cons, List.length_cons] at hj; omega
      cases i with
      | zero =>
        obtain ⟨w', hw'⟩ := ih (Nat.zero_le j') hj'
        have h0 : w₁.support[0]'(by omega) = b := walk_support_zero w₁
        refine ⟨SimpleGraph.Walk.cons (h0.symm ▸ h) w', fun p hp ↦ ?_⟩
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨0, le_rfl, Nat.zero_le _, by simp, rfl⟩
        · obtain ⟨k, _, hkj, hkl, hkeq⟩ := hw' p hp'
          exact ⟨k + 1, Nat.zero_le _, by omega, by simpa using hkl, by simpa using hkeq⟩
      | succ i' =>
        obtain ⟨w', hw'⟩ := ih (by omega : i' ≤ j') hj'
        refine ⟨w', fun p hp ↦ ?_⟩
        obtain ⟨k, hik, hkj, hkl, hkeq⟩ := hw' p hp
        exact ⟨k + 1, by omega, by omega, by simpa using hkl, by simpa using hkeq⟩

/-- Adjacent triangular lattice sites differ by at most `2` in `2 * p.1 - p.2`. -/
lemma abs_two_fst_sub_snd_le_two {p q : ℤ × ℤ}
    (hadj : SimpleGraph.triangularLatticeGraph.Adj p q) :
    |(2 * q.1 - q.2) - (2 * p.1 - p.2)| ≤ 2 := by
  rw [triangularLatticeGraph_adj_iff_dist_triangularEmbed_eq_one, Complex.dist_eq] at hadj
  have hre : |(triangularEmbed q - triangularEmbed p).re| ≤ 1 := by
    calc |(triangularEmbed q - triangularEmbed p).re|
        ≤ ‖triangularEmbed q - triangularEmbed p‖ := Complex.abs_re_le_norm _
      _ = ‖triangularEmbed p - triangularEmbed q‖ := norm_sub_rev _ _
      _ = 1 := hadj
  have hcalc : (triangularEmbed q - triangularEmbed p).re =
      (((2 * q.1 - q.2) - (2 * p.1 - p.2) : ℤ) : ℝ) / 2 := by
    simp only [Complex.sub_re, triangularEmbed_def, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
    ring
  rw [hcalc, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hre
  have hreal : ((|(2 * q.1 - q.2) - (2 * p.1 - p.2)| : ℤ) : ℝ) ≤ ((2 : ℤ) : ℝ) := by
    rw [Int.cast_abs, Int.cast_ofNat]; linarith
  exact_mod_cast hreal

/-- Every Left-to-Right crossing of `hexRhombus (2 * m)` contains a Left-to-Right crossing of
`hexRect m m` for `m ≥ 1`. -/
theorem hasPrimalWalk_hexRect_of_hexRhombus {m : ℕ} (hm : 1 ≤ m) {σ : (ℤ × ℤ) → Bool}
    {c : Bool}
    (h : HasPrimalWalk (hexRhombus (2 * m)) σ c (rhombusLeft (2 * m)) (rhombusRight (2 * m))) :
    HasPrimalWalk (hexRect m m) σ c (rectLeft m m) (rectRight m m) := by
  obtain ⟨u, hu, v, hv, w, hw⟩ := h
  set f : ℤ × ℤ → ℤ := fun p ↦ 2 * p.1 - p.2
  have hlen : 0 < w.support.length :=
    List.length_pos_iff.mpr (SimpleGraph.Walk.support_ne_nil w)
  have hL0 : w.support[0]'hlen = u := walk_support_zero w
  have hLlast : w.support[w.support.length - 1]'(by omega) = v := by
    rw [← List.getLast_eq_getElem (SimpleGraph.Walk.support_ne_nil w)]
    exact SimpleGraph.Walk.getLast_support w
  have hf0 : f (w.support[0]'hlen) ≤ 0 := by
    rw [hL0]; simp only [mem_rhombusLeft_iff] at hu; dsimp only [f]; omega
  have hflast : 2 * (m : ℤ) - 1 ≤ f (w.support[w.support.length - 1]'(by omega)) := by
    rw [hLlast]; simp only [mem_rhombusRight_iff] at hv; dsimp only [f]; omega
  have hexJ : ∃ k : ℕ, ∃ hk : k < w.support.length, 2 * (m : ℤ) - 1 ≤ f (w.support[k]'hk) :=
    ⟨w.support.length - 1, by omega, hflast⟩
  obtain ⟨j, hj_lt, hfj_lo, hj_min⟩ :
      ∃ j : ℕ, ∃ hj : j < w.support.length, 2 * (m : ℤ) - 1 ≤ f (w.support[j]'hj) ∧
        ∀ k < j, ∀ hk : k < w.support.length, f (w.support[k]'hk) < 2 * (m : ℤ) - 1 := by
    refine ⟨Nat.find hexJ, (Nat.find_spec hexJ).1, (Nat.find_spec hexJ).2, fun k hk hkl ↦ ?_⟩
    by_contra hge
    exact Nat.find_min hexJ hk ⟨hkl, not_lt.mp hge⟩
  have hadj_step : ∀ k (hk : k + 1 < w.support.length),
      |f (w.support[k + 1]'hk) - f (w.support[k]'(by omega))| ≤ 2 :=
    fun k hk ↦ abs_two_fst_sub_snd_le_two (walk_support_adj w k hk)
  have hj_pos : 0 < j := by
    by_contra h0
    have hj0 : j = 0 := by omega
    subst hj0; omega
  have hfj_hi : f (w.support[j]'hj_lt) ≤ 2 * (m : ℤ) := by
    have hprev := hj_min (j - 1) (by omega) (by omega)
    have hstep := hadj_step (j - 1) (by omega)
    have hidx : j - 1 + 1 = j := by omega
    simp only [hidx] at hstep
    have := abs_le.mp hstep
    omega
  obtain ⟨i, hij, hi_lt, hfi_hi, hi_max⟩ :
      ∃ i : ℕ, i ≤ j ∧ ∃ hi : i < w.support.length, f (w.support[i]'hi) ≤ 1 ∧
        ∀ k, i < k → k ≤ j → ∀ hk : k < w.support.length, 1 < f (w.support[k]'hk) := by
    set S := (Finset.range (j + 1)).filter fun k ↦
      if hk : k < w.support.length then f (w.support[k]'hk) ≤ 1 else False
    have hS_ne : S.Nonempty := by
      refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
      simp only [hlen, ↓reduceDIte]; omega
    set i := S.max' hS_ne
    have hmem : i ∈ S := Finset.max'_mem S hS_ne
    have hmem' := Finset.mem_filter.mp hmem
    have hle : i ≤ j := by
      have := Finset.mem_range.mp hmem'.1; omega
    have hlt : i < w.support.length := by omega
    refine ⟨i, hle, hlt, ?_, fun k hik hkj hkl ↦ ?_⟩
    · have h2 := hmem'.2
      simp only [hlt, ↓reduceDIte] at h2
      exact h2
    · by_contra hnot
      have hkS : k ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), by simp only [hkl, ↓reduceDIte]; omega⟩
      have := Finset.le_max' S k hkS
      omega
  have hfi_lo : 0 ≤ f (w.support[i]'hi_lt) := by
    by_cases heq : i = j
    · subst heq; omega
    · have hnext := hi_max (i + 1) (by omega) (by omega) (by omega)
      have hstep := hadj_step i (by omega)
      have := abs_le.mp hstep
      omega
  obtain ⟨w', hw'⟩ := exists_subwalk_of_support w hij hj_lt
  have hL_prop : ∀ k (hk : k < w.support.length),
      (w.support[k]'hk) ∈ hexRhombus (2 * m) ∧ σ (w.support[k]'hk) = c :=
    fun k hk ↦ hw _ (List.getElem_mem hk)
  refine ⟨w.support[i]'hi_lt, ?_, w.support[j]'hj_lt, ?_, w', fun p hp ↦ ?_⟩
  · have hmem := (hL_prop i hi_lt).1
    simp only [mem_hexRhombus_iff] at hmem
    simp only [mem_rectLeft_iff]; dsimp only [f] at hfi_lo hfi_hi; omega
  · have hmem := (hL_prop j hj_lt).1
    simp only [mem_hexRhombus_iff] at hmem
    simp only [mem_rectRight_iff]; dsimp only [f] at hfj_lo hfj_hi; omega
  · obtain ⟨k, hik, hkj, hkl, rfl⟩ := hw' p hp
    have hmem := hL_prop k hkl
    refine ⟨?_, hmem.2⟩
    have hfk_lo : 0 ≤ f (w.support[k]'hkl) := by
      by_cases hk_eq : k = i
      · subst hk_eq; exact hfi_lo
      · have := hi_max k (by omega) hkj hkl; omega
    have hfk_hi : f (w.support[k]'hkl) ≤ 2 * (m : ℤ) := by
      by_cases hk_eq : k = j
      · subst hk_eq; exact hfj_hi
      · have := hj_min k (by omega) hkl; omega
    have hrh := hmem.1
    simp only [mem_hexRhombus_iff] at hrh
    simp only [mem_hexRect_iff]; dsimp only [f] at hfk_lo hfk_hi; omega

end HexRect

end ProbabilityTheory
