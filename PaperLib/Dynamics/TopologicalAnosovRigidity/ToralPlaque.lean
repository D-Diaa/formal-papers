/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.TopologicalAnosovRigidity.ToralKunneth
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding

/-!
# Unstable Plaque Local Homology and Uniform Dimensions

For a topological Anosov homeomorphism `f : 𝕋^n ≃ₜ 𝕋^n` lifted to
`fLift : ℝ^n ≃ₜ ℝ^n`, this module constructs the local plaque geometry and rational local
homology foundations needed for the Franks–Manning–Hiraide fixed-point index computation:

1. **Nested bracket data (`ToralLocalBracket`)**: packages a canonical lifted bracket `br` with
   four nested uniform radii `r₀ ≤ rHol ≤ rMax ≤ ηDom`, absorption identities, continuity,
   and uniform plaque contraction.
2. **Product charts, holonomies, and product local Künneth**: open product charts
   `plaqueU x r × plaqueS x r ≃ₜ prodNbhd x r`, open holonomy embeddings `holU`, and natural
   relative Künneth isomorphisms on closed product subsets.
3. **Uniform plaque dimensions and compact connected restriction**: via Künneth concentration
   against `H_*(ℝ^n, ℝ^n \ {x}; ℚ)`, establishes uniform `dimU + dimS = n` with 1-dimensional
   rational local homology `uFiber x` and `sFiber x`, and proves compact connected restriction is an
   isomorphism on unstable plaques.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open Topology Metric Set TauCeti
open scoped Matrix

namespace Dynamics

/-! ### 1. Nested bracket data and absorption laws -/

section BracketData

/-- Canonical lifted bracket data for a toral topological Anosov homeomorphism
`f : 𝕋^n ≃ₜ 𝕋^n` with lift `fLift : ℝ^n ≃ₜ ℝ^n` and matrix `A`, packaged with four nested
uniform radii `r₀ ≤ rHol ≤ rMax ≤ ηDom ≤ δ₀ / 4`. -/
structure ToralLocalBracket {n : ℕ} (f : EuclideanTorus n ≃ₜ EuclideanTorus n)
    (fLift : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin n) (Fin n) ℤ) where
  hA : |A.det| = 1
  hlift : ∀ x, euclideanTorusMk n (fLift x) = f (euclideanTorusMk n x)
  heq : ∀ x k, fLift (x + euclideanIntCastHom n k) = fLift x + euclideanIntCastHom n (A *ᵥ k)
  hTA : IsTopologicalAnosov f
  /-- Expansivity constant for `fLift`. -/
  c₀ : ℝ
  /-- Local stable/unstable radius of the canonical bracket. -/
  ε₀ : ℝ
  /-- Domain radius of the canonical bracket. -/
  δ₀ : ℝ
  /-- Radius on which `fLift` and `fLift.symm` preserve the canonical bracket. -/
  δ₁ : ℝ
  /-- Canonical local product bracket `(a, b) ↦ [a, b]` on `ℝ^n`. -/
  br : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)
  hδ₁_pos : 0 < δ₁
  hδ₁_le : δ₁ ≤ δ₀
  hδ₀_le : δ₀ ≤ ε₀
  hε₀_le : 4 * ε₀ ≤ c₀
  hc₀_le : c₀ ≤ 1 / 4
  hexp : IsTwoSidedExpansiveWith c₀ fLift
  hbr_mem : ∀ a b, dist a b < δ₀ →
    br a b ∈ localStableSet fLift ε₀ a ∧ br a b ∈ localUnstableSet fLift ε₀ b
  hbr_uniq : ∀ a b z, dist a b < δ₀ →
    z ∈ localStableSet fLift (c₀ / 2) a → z ∈ localUnstableSet fLift (c₀ / 2) b →
      z = br a b
  hbr_self : ∀ a, br a a = a
  hbr_lat : ∀ a b k, dist a b < δ₀ →
    br (a + euclideanIntCastHom n k) (b + euclideanIntCastHom n k) =
      br a b + euclideanIntCastHom n k
  hbr_fLift : ∀ a b, dist a b < δ₁ →
    dist (fLift a) (fLift b) < δ₀ ∧ fLift (br a b) = br (fLift a) (fLift b) ∧
    dist (fLift.symm a) (fLift.symm b) < δ₀ ∧
      fLift.symm (br a b) = br (fLift.symm a) (fLift.symm b)
  hbr_unif : ∀ η > 0, ∃ δ' > 0, ∀ a a' b b',
    dist a b < δ₀ → dist a' b' < δ₀ → dist a a' < δ' → dist b b' < δ' →
      dist (br a b) (br a' b') < η
  /-- Product chart ambient radius inside `ℝ^n`. -/
  ηDom : ℝ
  /-- Maximum plaque radius used for local homology fibers. -/
  rMax : ℝ
  /-- Holonomy domain plaque radius (`≤ rMax / 2`). -/
  rHol : ℝ
  /-- Local transport step radius (`≤ rHol / 3`). -/
  r₀ : ℝ
  hηDom_pos : 0 < ηDom
  hηDom_le : ηDom ≤ δ₀ / 4
  hηDom_br : ∀ a b, dist a b < 2 * ηDom →
    dist (br a b) a < δ₀ / 4 ∧ dist (br a b) b < δ₀ / 4
  hrMax_pos : 0 < rMax
  hrMax_le : rMax ≤ ηDom / 2
  hrMax_br : ∀ x u s, dist u x < rMax → dist s x < rMax → dist (br u s) x < ηDom
  hrHol_pos : 0 < rHol
  hrHol_le : rHol ≤ rMax / 2
  hrHol_br : ∀ a b, dist a b < 2 * rHol →
    dist (br a b) a < rMax / 2 ∧ dist (br a b) b < rMax / 2
  hr₀_pos : 0 < r₀
  hr₀_le : r₀ ≤ rHol / 3
  hr₀_br : ∀ a b, dist a b ≤ 2 * r₀ →
    dist (br a b) a < rHol / 2 ∧ dist (br a b) b < rHol / 2

variable {n : ℕ} {f : EuclideanTorus n ≃ₜ EuclideanTorus n}
  {fLift : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)}
  {A : Matrix (Fin n) (Fin n) ℤ}

@[simp]
lemma ToralLocalBracket.br_self (D : ToralLocalBracket f fLift A) (a : EuclideanSpace ℝ (Fin n)) :
    D.br a a = a :=
  D.hbr_self a

lemma ToralLocalBracket.hδ₀_pos (D : ToralLocalBracket f fLift A) : 0 < D.δ₀ :=
  D.hδ₁_pos.trans_le D.hδ₁_le

lemma ToralLocalBracket.hε₀_pos (D : ToralLocalBracket f fLift A) : 0 < D.ε₀ :=
  D.hδ₀_pos.trans_le D.hδ₀_le

lemma ToralLocalBracket.hc₀_pos (D : ToralLocalBracket f fLift A) : 0 < D.c₀ := by
  linarith [D.hε₀_pos, D.hε₀_le]

lemma ToralLocalBracket.hr₀_lt_δ₀ (D : ToralLocalBracket f fLift A) : D.r₀ < D.δ₀ := by
  linarith [D.hηDom_pos, D.hηDom_le, D.hrMax_pos, D.hrMax_le, D.hrHol_pos, D.hrHol_le,
    D.hr₀_pos, D.hr₀_le]

lemma ToralLocalBracket.hrMax_lt_δ₀ (D : ToralLocalBracket f fLift A) : D.rMax < D.δ₀ := by
  linarith [D.hηDom_pos, D.hηDom_le, D.hrMax_pos, D.hrMax_le]

lemma ToralLocalBracket.hηDom_lt_δ₀ (D : ToralLocalBracket f fLift A) : D.ηDom < D.δ₀ := by
  linarith [D.hηDom_pos, D.hηDom_le]

/-- Every toral topological Anosov lift admits a `ToralLocalBracket` structure. -/
theorem exists_toralBracketData {f : EuclideanTorus n ≃ₜ EuclideanTorus n}
    {fLift : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)}
    {A : Matrix (Fin n) (Fin n) ℤ} (hA : |A.det| = 1)
    (hlift : ∀ x, euclideanTorusMk n (fLift x) = f (euclideanTorusMk n x))
    (heq : ∀ x k,
      fLift (x + euclideanIntCastHom n k) = fLift x + euclideanIntCastHom n (A *ᵥ k))
    (hTA : IsTopologicalAnosov f) :
    Nonempty (ToralLocalBracket f fLift A) := by
  obtain ⟨c₀, ε₀, δ₀, δ₁, br, hδ₁_pos, hδ₁_le, hδ₀_le, hε₀_le, hc₀_le,
      hexp, hbr_mem, hbr_uniq, hbr_self, hbr_lat, hbr_fLift, hbr_unif⟩ :=
    exists_toralBracket hA hlift heq hTA
  have hδ₀_pos : 0 < δ₀ := hδ₁_pos.trans_le hδ₁_le
  obtain ⟨d₁, hd₁_pos, hd₁⟩ := hbr_unif (δ₀ / 4) (by linarith)
  let ηDom : ℝ := min (d₁ / 2) (δ₀ / 4)
  have hηDom_pos : 0 < ηDom := lt_min (half_pos hd₁_pos) (by linarith)
  have hηDom_le : ηDom ≤ δ₀ / 4 := min_le_right _ _
  have hηDom_br : ∀ a b, dist a b < 2 * ηDom →
      dist (br a b) a < δ₀ / 4 ∧ dist (br a b) b < δ₀ / 4 := fun a b hab ↦ by
    have hlt1 : dist a b < d₁ :=
      lt_of_lt_of_le hab (by linarith [min_le_left (d₁ / 2) (δ₀ / 4)])
    have hlt0 : dist a b < δ₀ := lt_of_lt_of_le hab (by linarith)
    refine ⟨?_, ?_⟩
    · simpa [hbr_self] using hd₁ a a b a hlt0 (by simpa using hδ₀_pos)
        (by simpa using hd₁_pos) (by rwa [dist_comm])
    · simpa [hbr_self] using hd₁ a b b b hlt0 (by simpa using hδ₀_pos)
        hlt1 (by simpa using hd₁_pos)
  obtain ⟨d₂, hd₂_pos, hd₂⟩ := hbr_unif ηDom hηDom_pos
  let rMax : ℝ := min d₂ (ηDom / 2)
  have hrMax_pos : 0 < rMax := lt_min hd₂_pos (half_pos hηDom_pos)
  have hrMax_le : rMax ≤ ηDom / 2 := min_le_right _ _
  have hrMax_br : ∀ x u s, dist u x < rMax → dist s x < rMax → dist (br u s) x < ηDom :=
    fun x u s hu hs ↦ by
      have hus : dist u s < δ₀ := by
        calc dist u s ≤ dist u x + dist x s := dist_triangle u x s
          _ = dist u x + dist s x := by rw [dist_comm x s]
          _ < rMax + rMax := add_lt_add hu hs
          _ ≤ δ₀ := by linarith
      simpa [hbr_self] using hd₂ u x s x hus (by simpa using hδ₀_pos)
        (hu.trans_le (min_le_left _ _)) (hs.trans_le (min_le_left _ _))
  obtain ⟨d₃, hd₃_pos, hd₃⟩ := hbr_unif (rMax / 2) (half_pos hrMax_pos)
  let rHol : ℝ := min (d₃ / 2) (rMax / 2)
  have hrHol_pos : 0 < rHol := lt_min (half_pos hd₃_pos) (half_pos hrMax_pos)
  have hrHol_le : rHol ≤ rMax / 2 := min_le_right _ _
  have hrHol_br : ∀ a b, dist a b < 2 * rHol →
      dist (br a b) a < rMax / 2 ∧ dist (br a b) b < rMax / 2 := fun a b hab ↦ by
    have hlt3 : dist a b < d₃ :=
      lt_of_lt_of_le hab (by linarith [min_le_left (d₃ / 2) (rMax / 2)])
    have hlt0 : dist a b < δ₀ := lt_of_lt_of_le hab (by linarith)
    refine ⟨?_, ?_⟩
    · simpa [hbr_self] using hd₃ a a b a hlt0 (by simpa using hδ₀_pos)
        (by simpa using hd₃_pos) (by rwa [dist_comm])
    · simpa [hbr_self] using hd₃ a b b b hlt0 (by simpa using hδ₀_pos)
        hlt3 (by simpa using hd₃_pos)
  obtain ⟨d₄, hd₄_pos, hd₄⟩ := hbr_unif (rHol / 2) (half_pos hrHol_pos)
  let r₀ : ℝ := min (d₄ / 3) (rHol / 3)
  have hr₀_pos : 0 < r₀ := lt_min (by linarith) (by linarith)
  have hr₀_le : r₀ ≤ rHol / 3 := min_le_right _ _
  have hr₀_br : ∀ a b, dist a b ≤ 2 * r₀ →
      dist (br a b) a < rHol / 2 ∧ dist (br a b) b < rHol / 2 := fun a b hab ↦ by
    have hlt4 : dist a b < d₄ :=
      lt_of_le_of_lt hab (by linarith [min_le_left (d₄ / 3) (rHol / 3)])
    have hlt0 : dist a b < δ₀ := lt_of_le_of_lt hab (by linarith)
    refine ⟨?_, ?_⟩
    · simpa [hbr_self] using hd₄ a a b a hlt0 (by simpa using hδ₀_pos)
        (by simpa using hd₄_pos) (by rwa [dist_comm])
    · simpa [hbr_self] using hd₄ a b b b hlt0 (by simpa using hδ₀_pos)
        hlt4 (by simpa using hd₄_pos)
  exact ⟨{
    hA := hA, hlift := hlift, heq := heq, hTA := hTA,
    c₀ := c₀, ε₀ := ε₀, δ₀ := δ₀, δ₁ := δ₁, br := br,
    hδ₁_pos := hδ₁_pos, hδ₁_le := hδ₁_le, hδ₀_le := hδ₀_le,
    hε₀_le := hε₀_le, hc₀_le := hc₀_le, hexp := hexp, hbr_mem := hbr_mem,
    hbr_uniq := hbr_uniq, hbr_self := hbr_self, hbr_lat := hbr_lat,
    hbr_fLift := hbr_fLift, hbr_unif := hbr_unif,
    ηDom := ηDom, rMax := rMax, rHol := rHol, r₀ := r₀,
    hηDom_pos := hηDom_pos, hηDom_le := hηDom_le, hηDom_br := hηDom_br,
    hrMax_pos := hrMax_pos, hrMax_le := hrMax_le, hrMax_br := hrMax_br,
    hrHol_pos := hrHol_pos, hrHol_le := hrHol_le, hrHol_br := hrHol_br,
    hr₀_pos := hr₀_pos, hr₀_le := hr₀_le, hr₀_br := hr₀_br }⟩

/-- Left absorption law for the lifted bracket: `[ [a, b], c ] = [a, c]`. -/
theorem ToralLocalBracket.br_left_absorb (D : ToralLocalBracket f fLift A)
    {a b c : EuclideanSpace ℝ (Fin n)} (hab : dist a b < D.δ₀) (hac : dist a c < D.δ₀)
    (hbc : dist (D.br a b) c < D.δ₀) :
    D.br (D.br a b) c = D.br a c := by
  apply D.hbr_uniq a c (D.br (D.br a b) c) hac
  · intro m
    have h1 := (D.hbr_mem (D.br a b) c hbc).1 m
    have h2 := (D.hbr_mem a b hab).1 m
    rw [dist_comm] at h1 h2
    have htri := dist_triangle ((fLift ^ (m : ℤ)) (D.br (D.br a b) c))
      ((fLift ^ (m : ℤ)) (D.br a b)) ((fLift ^ (m : ℤ)) a)
    rw [dist_comm]
    linarith [D.hε₀_le]
  · intro m
    have h1 := (D.hbr_mem (D.br a b) c hbc).2 m
    linarith [D.hε₀_le, D.hε₀_pos]

/-- Right absorption law for the lifted bracket: `[ a, [b, c] ] = [a, c]`. -/
theorem ToralLocalBracket.br_right_absorb (D : ToralLocalBracket f fLift A)
    {a b c : EuclideanSpace ℝ (Fin n)} (hbc : dist b c < D.δ₀) (hac : dist a c < D.δ₀)
    (hab : dist a (D.br b c) < D.δ₀) :
    D.br a (D.br b c) = D.br a c := by
  apply D.hbr_uniq a c (D.br a (D.br b c)) hac
  · intro m
    have h1 := (D.hbr_mem a (D.br b c) hab).1 m
    linarith [D.hε₀_le, D.hε₀_pos]
  · intro m
    have h1 := (D.hbr_mem a (D.br b c) hab).2 m
    have h2 := (D.hbr_mem b c hbc).2 m
    rw [dist_comm] at h1 h2
    have htri := dist_triangle ((fLift ^ (-(m : ℤ))) (D.br a (D.br b c)))
      ((fLift ^ (-(m : ℤ))) (D.br b c)) ((fLift ^ (-(m : ℤ))) c)
    rw [dist_comm]
    linarith [D.hε₀_le]

/-- Reconstruction from stable and unstable projections: `[ [z, x], [x, z] ] = z`. -/
theorem ToralLocalBracket.br_reconstruct (D : ToralLocalBracket f fLift A)
    {x z : EuclideanSpace ℝ (Fin n)} (hzx : dist z x < D.δ₀)
    (hbr : dist (D.br z x) (D.br x z) < D.δ₀) :
    D.br (D.br z x) (D.br x z) = z := by
  symm
  apply D.hbr_uniq (D.br z x) (D.br x z) z hbr
  · intro m
    have h1 := (D.hbr_mem z x hzx).1 m
    rw [dist_comm] at h1
    linarith [D.hε₀_le, D.hε₀_pos]
  · intro m
    have h1 := (D.hbr_mem x z (by rwa [dist_comm])).2 m
    rw [dist_comm] at h1
    linarith [D.hε₀_le, D.hε₀_pos]

/-- The bracket `D.br` is continuous on `{p | dist p.1 p.2 < δ₀}`. -/
theorem ToralLocalBracket.continuousOn_br (D : ToralLocalBracket f fLift A) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ D.br p.1 p.2)
      {p | dist p.1 p.2 < D.δ₀} := by
  rw [Metric.continuousOn_iff]
  intro p hp ε hε
  obtain ⟨δ', hδ'_pos, hδ'⟩ := D.hbr_unif ε hε
  refine ⟨δ', hδ'_pos, fun q hq hqp ↦ ?_⟩
  have h1 : dist q.1 p.1 < δ' := (le_max_left _ _).trans_lt hqp
  have h2 : dist q.2 p.2 < δ' := (le_max_right _ _).trans_lt hqp
  exact hδ' q.1 p.1 q.2 p.2 hq hp h1 h2

/-- Uniform forward and backward plaque contraction for any `ToralLocalBracket`, proved directly on
`ℝ^n` via compactness of a fundamental domain and `D.hexp`. -/
theorem ToralLocalBracket.exists_uniform_plaque_contraction (D : ToralLocalBracket f fLift A)
    {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ x w : EuclideanSpace ℝ (Fin n),
      (w ∈ localStableSet fLift D.ε₀ x →
        dist ((fLift ^ (m : ℤ)) w) ((fLift ^ (m : ℤ)) x) < η) ∧
      (w ∈ localUnstableSet fLift D.ε₀ x →
        dist ((fLift ^ (-(m : ℤ))) w) ((fLift ^ (-(m : ℤ))) x) < η) := by
  have hdir : ∀ sgn : ℤ, sgn = 1 ∨ sgn = -1 →
      ∃ N : ℕ, ∀ m ≥ N, ∀ x w : EuclideanSpace ℝ (Fin n),
        (∀ j : ℕ,
          dist ((fLift ^ (sgn * (j : ℤ))) w) ((fLift ^ (sgn * (j : ℤ))) x) ≤ D.ε₀) →
        dist ((fLift ^ (sgn * (m : ℤ))) w) ((fLift ^ (sgn * (m : ℤ))) x) < η := by
    intro sgn hsgn
    by_contra hnot
    push Not at hnot
    choose m_seq hm_ge x_seq w_seq hloc hdist using hnot
    let k_seq : ℕ → Fin n → ℤ := fun i j ↦
      ⌊((fLift ^ (sgn * (m_seq i : ℤ))) (x_seq i)) j⌋
    let a_seq : ℕ → EuclideanSpace ℝ (Fin n) := fun i ↦
      (fLift ^ (sgn * (m_seq i : ℤ))) (x_seq i) - euclideanIntCastHom n (k_seq i)
    let b_seq : ℕ → EuclideanSpace ℝ (Fin n) := fun i ↦
      (fLift ^ (sgn * (m_seq i : ℤ))) (w_seq i) - euclideanIntCastHom n (k_seq i)
    let R : ℝ := Real.sqrt (n : ℝ) + D.ε₀ + 1
    let K : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
      closedBall 0 R ×ˢ closedBall 0 R
    have hKc : IsCompact K := (isCompact_closedBall 0 R).prod (isCompact_closedBall 0 R)
    have hmem : ∀ i, (a_seq i, b_seq i) ∈ K := fun i ↦ by
      have ha_norm : ‖a_seq i‖ ≤ Real.sqrt (n : ℝ) := by
        rw [EuclideanSpace.norm_eq]
        refine Real.sqrt_le_sqrt ?_
        calc ∑ j : Fin n, ‖(a_seq i) j‖ ^ 2
            ≤ ∑ _j : Fin n, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
              have h0 : 0 ≤ (a_seq i) j := by
                simp only [a_seq, k_seq, PiLp.sub_apply, euclideanIntCastHom_apply]
                linarith [Int.floor_le (((fLift ^ (sgn * (m_seq i : ℤ))) (x_seq i)) j)]
              have h1 : (a_seq i) j < 1 := by
                simp only [a_seq, k_seq, PiLp.sub_apply, euclideanIntCastHom_apply]
                linarith [Int.lt_floor_add_one (((fLift ^ (sgn * (m_seq i : ℤ))) (x_seq i)) j)]
              rw [Real.norm_eq_abs, abs_of_nonneg h0]
              nlinarith
          _ = (n : ℝ) := by simp
      have hba : dist (b_seq i) (a_seq i) ≤ D.ε₀ := by
        simpa [a_seq, b_seq, dist_sub_right] using hloc i (m_seq i)
      refine ⟨?_, ?_⟩
      · rw [mem_closedBall_zero_iff]; linarith [D.hε₀_pos]
      · rw [mem_closedBall_zero_iff]
        have htri : ‖b_seq i‖ ≤ dist (b_seq i) (a_seq i) + ‖a_seq i‖ := by
          have := norm_add_le (b_seq i - a_seq i) (a_seq i)
          rw [sub_add_cancel] at this
          rw [dist_eq_norm]
          exact this
        linarith
    obtain ⟨⟨aLim, bLim⟩, _, φ, hφ_mono, hφ_lim⟩ := hKc.tendsto_subseq hmem
    have ha_lim : Filter.Tendsto (fun i ↦ a_seq (φ i)) Filter.atTop (𝓝 aLim) :=
      (continuous_fst.tendsto _).comp hφ_lim
    have hb_lim : Filter.Tendsto (fun i ↦ b_seq (φ i)) Filter.atTop (𝓝 bLim) :=
      (continuous_snd.tendsto _).comp hφ_lim
    have hdist_ge : η ≤ dist bLim aLim := by
      refine ge_of_tendsto (hb_lim.dist ha_lim) (Filter.Eventually.of_forall fun i ↦ ?_)
      simpa [a_seq, b_seq, dist_sub_right] using hdist (φ i)
    have hne : bLim ≠ aLim := fun h ↦ by
      rw [h, dist_self] at hdist_ge
      linarith
    have hall : ∀ r : ℤ, dist ((fLift ^ r) bLim) ((fLift ^ r) aLim) ≤ D.c₀ := fun r ↦ by
      refine le_of_tendsto
        (((fLift ^ r).continuous.tendsto _ |>.comp hb_lim).dist
          ((fLift ^ r).continuous.tendsto _ |>.comp ha_lim)) ?_
      rw [Filter.eventually_atTop]
      refine ⟨r.natAbs, fun i hi ↦ ?_⟩
      obtain ⟨M, hM⟩ := toralLift_zpow_equivariant D.hA D.heq r
      have hshift : ∀ z, (fLift ^ r) (z - euclideanIntCastHom n (k_seq (φ i))) =
          (fLift ^ r) z - euclideanIntCastHom n (M *ᵥ k_seq (φ i)) := fun z ↦ by
        have h1 := hM (z - euclideanIntCastHom n (k_seq (φ i))) (k_seq (φ i))
        rw [sub_add_cancel] at h1
        exact eq_sub_of_add_eq h1.symm
      have hstep : dist ((fLift ^ r) (b_seq (φ i))) ((fLift ^ r) (a_seq (φ i))) =
          dist ((fLift ^ (r + sgn * (m_seq (φ i) : ℤ))) (w_seq (φ i)))
            ((fLift ^ (r + sgn * (m_seq (φ i) : ℤ))) (x_seq (φ i))) := by
        simp only [a_seq, b_seq, hshift, dist_sub_right]
        rw [homeomorph_zpow_add_apply, homeomorph_zpow_add_apply]
      dsimp only [Function.comp_apply]
      rw [hstep]
      have hmi : (r.natAbs : ℤ) ≤ (m_seq (φ i) : ℤ) := by
        have h1 : r.natAbs ≤ φ i := hi.trans (hφ_mono.id_le i)
        have h2 : φ i ≤ m_seq (φ i) := hm_ge (φ i)
        exact_mod_cast h1.trans h2
      have hex_j : ∃ j : ℕ, sgn * (j : ℤ) = r + sgn * (m_seq (φ i) : ℤ) := by
        rcases hsgn with rfl | rfl
        · refine ⟨(r + (m_seq (φ i) : ℤ)).toNat, ?_⟩
          have hnn : 0 ≤ r + (m_seq (φ i) : ℤ) := by
            have := neg_abs_le r
            have : (r.natAbs : ℤ) = |r| := Int.natCast_natAbs r
            linarith
          simp [Int.toNat_of_nonneg hnn]
        · refine ⟨((m_seq (φ i) : ℤ) - r).toNat, ?_⟩
          have hnn : 0 ≤ (m_seq (φ i) : ℤ) - r := by
            have := le_abs_self r
            have : (r.natAbs : ℤ) = |r| := Int.natCast_natAbs r
            linarith
          have := Int.toNat_of_nonneg hnn
          linarith
      obtain ⟨j, hj⟩ := hex_j
      rw [← hj]
      exact (hloc (φ i) j).trans (by linarith [D.hε₀_le, D.hε₀_pos])
    exact hne (D.hexp.2 hall)
  obtain ⟨N₁, hN₁⟩ := hdir 1 (Or.inl rfl)
  obtain ⟨N₂, hN₂⟩ := hdir (-1) (Or.inr rfl)
  refine ⟨max N₁ N₂, fun m hm x w ↦ ⟨fun hws ↦ ?_, fun hwu ↦ ?_⟩⟩
  · simpa using hN₁ m ((le_max_left _ _).trans hm) x w
      (fun j ↦ by rw [one_mul, dist_comm]; exact hws j)
  · simpa using hN₂ m ((le_max_right _ _).trans hm) x w
      (fun j ↦ by rw [neg_one_mul, dist_comm]; exact hwu j)

end BracketData

/-! ### 2. Plaques, product charts, holonomies, and product local Künneth -/

section PlaquesAndKunneth

variable {n : ℕ} {f : EuclideanTorus n ≃ₜ EuclideanTorus n}
  {fLift : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)}
  {A : Matrix (Fin n) (Fin n) ℤ}

/-- The local unstable plaque of radius `r` centered at `x`: `{u | dist u x < r ∧ [u, x] = u}`. -/
def ToralLocalBracket.plaqueU (D : ToralLocalBracket f fLift A) (x : EuclideanSpace ℝ (Fin n))
    (r : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {u | dist u x < r ∧ D.br u x = u}

/-- The local stable plaque of radius `r` centered at `x`: `{s | dist s x < r ∧ [x, s] = s}`. -/
def ToralLocalBracket.plaqueS (D : ToralLocalBracket f fLift A) (x : EuclideanSpace ℝ (Fin n))
    (r : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {s | dist s x < r ∧ D.br x s = s}

/-- The open product neighborhood of radius `r` around `x`. -/
def ToralLocalBracket.prodNbhd (D : ToralLocalBracket f fLift A) (x : EuclideanSpace ℝ (Fin n))
    (r : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {z | dist z x < D.ηDom ∧ dist (D.br z x) x < r ∧ dist (D.br x z) x < r}

lemma ToralLocalBracket.mem_plaqueU_self (D : ToralLocalBracket f fLift A)
    (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) : x ∈ D.plaqueU x r :=
  ⟨by simpa using hr, D.br_self x⟩

lemma ToralLocalBracket.mem_plaqueS_self (D : ToralLocalBracket f fLift A)
    (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) : x ∈ D.plaqueS x r :=
  ⟨by simpa using hr, D.br_self x⟩

lemma ToralLocalBracket.isOpen_prodNbhd (D : ToralLocalBracket f fLift A)
    (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) : IsOpen (D.prodNbhd x r) := by
  have h1 : ContinuousOn (fun z ↦ dist (D.br z x) x) (ball x D.ηDom) := by
    have hsub : Set.MapsTo (fun z ↦ (z, x)) (ball x D.ηDom) {p | dist p.1 p.2 < D.δ₀} :=
      fun z hz ↦ (mem_ball.mp hz).trans D.hηDom_lt_δ₀
    exact continuous_dist.comp_continuousOn
      ((D.continuousOn_br.comp
        (continuous_id.prodMk continuous_const).continuousOn hsub).prodMk continuousOn_const)
  have h2 : ContinuousOn (fun z ↦ dist (D.br x z) x) (ball x D.ηDom) := by
    have hsub : Set.MapsTo (fun z ↦ (x, z)) (ball x D.ηDom) {p | dist p.1 p.2 < D.δ₀} :=
      fun z hz ↦ by
        change dist x z < D.δ₀
        rw [dist_comm]; exact (mem_ball.mp hz).trans D.hηDom_lt_δ₀
    exact continuous_dist.comp_continuousOn
      ((D.continuousOn_br.comp
        (continuous_const.prodMk continuous_id).continuousOn hsub).prodMk continuousOn_const)
  have heq : D.prodNbhd x r =
      (ball x D.ηDom ∩ (fun z ↦ dist (D.br z x) x) ⁻¹' Iio r) ∩
      (ball x D.ηDom ∩ (fun z ↦ dist (D.br x z) x) ⁻¹' Iio r) := by
    ext z
    simp only [ToralLocalBracket.prodNbhd, mem_ofPred_eq, mem_inter_iff, mem_ball, mem_preimage,
      mem_Iio]
    tauto
  rw [heq]
  exact (h1.isOpen_inter_preimage isOpen_ball isOpen_Iio).inter
    (h2.isOpen_inter_preimage isOpen_ball isOpen_Iio)

/-- The canonical local product homeomorphism `plaqueU x r × plaqueS x r ≃ₜ prodNbhd x r` for
`0 < r ≤ D.rMax`. -/
def ToralLocalBracket.prodChart (D : ToralLocalBracket f fLift A) (x : EuclideanSpace ℝ (Fin n))
    {r : ℝ} (hr : r ≤ D.rMax) :
    D.plaqueU x r × D.plaqueS x r ≃ₜ D.prodNbhd x r where
  toFun p := ⟨D.br p.1.1 p.2.1, by
    have hu : dist p.1.1 x < D.rMax := p.1.2.1.trans_le hr
    have hs : dist p.2.1 x < D.rMax := p.2.2.1.trans_le hr
    have hdom : dist (D.br p.1.1 p.2.1) x < D.ηDom := D.hrMax_br x p.1.1 p.2.1 hu hs
    have hus : dist p.1.1 p.2.1 < D.δ₀ := by
      have := dist_triangle p.1.1 x p.2.1
      rw [dist_comm x p.2.1] at this
      linarith [D.hrMax_le, D.hηDom_le, D.hηDom_pos]
    have hux : dist p.1.1 x < D.δ₀ := hu.trans D.hrMax_lt_δ₀
    have hxs : dist x p.2.1 < D.δ₀ := by rw [dist_comm]; exact hs.trans D.hrMax_lt_δ₀
    have hzx : dist (D.br p.1.1 p.2.1) x < D.δ₀ := hdom.trans D.hηDom_lt_δ₀
    have hxz : dist x (D.br p.1.1 p.2.1) < D.δ₀ := by rwa [dist_comm]
    refine ⟨hdom, ?_, ?_⟩
    · rw [D.br_left_absorb hus hux hzx, p.1.2.2]; exact p.1.2.1
    · rw [D.br_right_absorb hus hxs hxz, p.2.2.2]; exact p.2.2.1⟩
  invFun z := (⟨D.br z.1 x, z.2.2.1, D.br_left_absorb (z.2.1.trans D.hηDom_lt_δ₀)
      (z.2.1.trans D.hηDom_lt_δ₀) ((z.2.2.1.trans_le hr).trans D.hrMax_lt_δ₀)⟩,
    ⟨D.br x z.1, z.2.2.2,
      D.br_right_absorb (by rw [dist_comm]; exact z.2.1.trans D.hηDom_lt_δ₀)
        (by rw [dist_comm]; exact z.2.1.trans D.hηDom_lt_δ₀)
        (by rw [dist_comm]; exact (z.2.2.2.trans_le hr).trans D.hrMax_lt_δ₀)⟩)
  left_inv p := by
    have hu : dist p.1.1 x < D.rMax := p.1.2.1.trans_le hr
    have hs : dist p.2.1 x < D.rMax := p.2.2.1.trans_le hr
    have hdom : dist (D.br p.1.1 p.2.1) x < D.ηDom := D.hrMax_br x p.1.1 p.2.1 hu hs
    have hus : dist p.1.1 p.2.1 < D.δ₀ := by
      have := dist_triangle p.1.1 x p.2.1
      rw [dist_comm x p.2.1] at this
      linarith [D.hrMax_le, D.hηDom_le, D.hηDom_pos]
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · exact (D.br_left_absorb hus (hu.trans D.hrMax_lt_δ₀) (hdom.trans D.hηDom_lt_δ₀)).trans
        p.1.2.2
    · exact (D.br_right_absorb hus (by rw [dist_comm]; exact hs.trans D.hrMax_lt_δ₀)
        (by rw [dist_comm]; exact hdom.trans D.hηDom_lt_δ₀)).trans p.2.2.2
  right_inv z := by
    refine Subtype.ext ?_
    have hbr : dist (D.br z.1 x) (D.br x z.1) < D.δ₀ := by
      have := dist_triangle (D.br z.1 x) x (D.br x z.1)
      rw [dist_comm x (D.br x z.1)] at this
      linarith [z.2.2.1, z.2.2.2, hr, D.hrMax_le, D.hηDom_le, D.hηDom_pos]
    exact D.br_reconstruct (z.2.1.trans D.hηDom_lt_δ₀) hbr
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine D.continuousOn_br.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)) fun p ↦ ?_
    change dist p.1.1 p.2.1 < D.δ₀
    have := dist_triangle p.1.1 x p.2.1
    rw [dist_comm x p.2.1] at this
    linarith [p.1.2.1, p.2.2.1, hr, D.hrMax_le, D.hηDom_le, D.hηDom_pos]
  continuous_invFun := by
    refine Continuous.prodMk ?_ ?_
    · refine Continuous.subtype_mk ?_ _
      exact D.continuousOn_br.comp_continuous
        (continuous_subtype_val.prodMk continuous_const) fun z ↦ z.2.1.trans D.hηDom_lt_δ₀
    · refine Continuous.subtype_mk ?_ _
      exact D.continuousOn_br.comp_continuous
        (continuous_const.prodMk continuous_subtype_val) fun z ↦ by
          change dist x z.1 < D.δ₀
          rw [dist_comm]; exact z.2.1.trans D.hηDom_lt_δ₀

/-- Open embedding `plaqueU x r × plaqueS x r → ℝ^n` given by `(u, s) ↦ D.br u s`. -/
def ToralLocalBracket.prodEmbed (D : ToralLocalBracket f fLift A) (x : EuclideanSpace ℝ (Fin n))
    {r : ℝ} (hr : r ≤ D.rMax) :
    D.plaqueU x r × D.plaqueS x r → EuclideanSpace ℝ (Fin n) :=
  fun p ↦ (D.prodChart x hr p).1

lemma ToralLocalBracket.isOpenEmbedding_prodEmbed (D : ToralLocalBracket f fLift A)
    (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : r ≤ D.rMax) :
    IsOpenEmbedding (D.prodEmbed x hr) :=
  (D.isOpen_prodNbhd x r).isOpenEmbedding_subtypeVal.comp (D.prodChart x hr).isOpenEmbedding

/-- Inclusion `plaqueU x r₁ → plaqueU x r₂` for `r₁ ≤ r₂`. -/
def ToralLocalBracket.plaqueUIncl (D : ToralLocalBracket f fLift A) (x : EuclideanSpace ℝ (Fin n))
    {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) : D.plaqueU x r₁ → D.plaqueU x r₂ :=
  fun u ↦ ⟨u.1, u.2.1.trans_le h, u.2.2⟩

lemma ToralLocalBracket.isOpenEmbedding_plaqueUIncl (D : ToralLocalBracket f fLift A)
    (x : EuclideanSpace ℝ (Fin n)) {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    IsOpenEmbedding (D.plaqueUIncl x h) := by
  have hopen : IsOpen ({v : D.plaqueU x r₂ | dist v.1 x < r₁}) :=
    isOpen_lt (continuous_subtype_val.dist continuous_const) continuous_const
  let e : D.plaqueU x r₁ ≃ₜ {v : D.plaqueU x r₂ | dist v.1 x < r₁} :=
    { toFun := fun u ↦ ⟨D.plaqueUIncl x h u, u.2.1⟩
      invFun := fun v ↦ ⟨v.1.1, v.2, v.1.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun :=
        Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _
      continuous_invFun :=
        Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _ }
  exact hopen.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding

/-- Local unstable holonomy `holU : plaqueU x rHol → plaqueU y rMax`, `u ↦ [u, y]`, for
`dist x y ≤ D.r₀`. -/
def ToralLocalBracket.holU (D : ToralLocalBracket f fLift A) {x y : EuclideanSpace ℝ (Fin n)}
    (hxy : dist x y ≤ D.r₀) : D.plaqueU x D.rHol → D.plaqueU y D.rMax :=
  fun u ↦ ⟨D.br u.1 y, by
    have huy : dist u.1 y < 2 * D.rHol := by
      have := dist_triangle u.1 x y
      linarith [u.2.1, hxy, D.hr₀_le, D.hrHol_pos]
    have h1 : dist (D.br u.1 y) y < D.rMax / 2 := (D.hrHol_br u.1 y huy).2
    have huy0 : dist u.1 y < D.δ₀ := by
      linarith [huy, D.hrHol_le, D.hrMax_le, D.hηDom_le, D.hηDom_pos]
    have hby0 : dist (D.br u.1 y) y < D.δ₀ := by
      linarith [h1, D.hrMax_le, D.hηDom_le, D.hηDom_pos]
    exact ⟨by linarith [D.hrMax_pos], D.br_left_absorb huy0 huy0 hby0⟩⟩

lemma ToralLocalBracket.isOpenEmbedding_holU (D : ToralLocalBracket f fLift A)
    {x y : EuclideanSpace ℝ (Fin n)} (hxy : dist x y ≤ D.r₀) :
    IsOpenEmbedding (D.holU hxy) := by
  let W : Set (D.plaqueU y D.rMax) :=
    {v | dist v.1 x < D.ηDom ∧ dist (D.br v.1 x) x < D.rHol}
  have hW_open : IsOpen W := by
    have hsub : Set.MapsTo (fun v : D.plaqueU y D.rMax ↦ (v.1, x))
        {v | dist v.1 x < D.ηDom} {p | dist p.1 p.2 < D.δ₀} :=
      fun _ hv ↦ hv.trans D.hηDom_lt_δ₀
    have hc : ContinuousOn (fun v : D.plaqueU y D.rMax ↦ dist (D.br v.1 x) x)
        {v | dist v.1 x < D.ηDom} :=
      continuous_dist.comp_continuousOn
        ((D.continuousOn_br.comp
          (continuous_subtype_val.prodMk continuous_const).continuousOn hsub).prodMk
            continuousOn_const)
    exact hc.isOpen_inter_preimage
      (isOpen_lt (continuous_subtype_val.dist continuous_const) continuous_const) isOpen_Iio
  have htoW : ∀ u : D.plaqueU x D.rHol, D.holU hxy u ∈ W := fun u ↦ by
    have huy : dist u.1 y < 2 * D.rHol := by
      have := dist_triangle u.1 x y; linarith [u.2.1, hxy, D.hr₀_le, D.hrHol_pos]
    have hbu := (D.hrHol_br u.1 y huy).1
    have hbx : dist (D.br u.1 y) x < D.ηDom := by
      have := dist_triangle (D.br u.1 y) u.1 x
      linarith [hbu, u.2.1, D.hrHol_le, D.hrMax_le, D.hrMax_pos]
    have hbrx : D.br (D.br u.1 y) x = u.1 := by
      have huy0 : dist u.1 y < D.δ₀ := by
        linarith [huy, D.hrHol_le, D.hrMax_le, D.hηDom_le, D.hηDom_pos]
      have hux0 : dist u.1 x < D.δ₀ := by
        linarith [u.2.1, D.hrHol_le, D.hrMax_le, D.hηDom_le, D.hηDom_pos]
      exact (D.br_left_absorb huy0 hux0 (hbx.trans D.hηDom_lt_δ₀)).trans u.2.2
    refine ⟨hbx, ?_⟩
    change dist (D.br (D.br u.1 y) x) x < D.rHol
    rw [hbrx]; exact u.2.1
  let e : D.plaqueU x D.rHol ≃ₜ W :=
    { toFun := fun u ↦ ⟨D.holU hxy u, htoW u⟩
      invFun := fun v ↦ ⟨D.br v.1.1 x, v.2.2,
        D.br_left_absorb (v.2.1.trans D.hηDom_lt_δ₀) (v.2.1.trans D.hηDom_lt_δ₀)
          (by linarith [v.2.2, D.hrHol_le, D.hrMax_lt_δ₀, D.hrMax_pos])⟩
      left_inv := fun u ↦ by
        refine Subtype.ext ?_
        have huy : dist u.1 y < 2 * D.rHol := by
          have := dist_triangle u.1 x y; linarith [u.2.1, hxy, D.hr₀_le, D.hrHol_pos]
        have huy0 : dist u.1 y < D.δ₀ := by
          linarith [huy, D.hrHol_le, D.hrMax_le, D.hηDom_le, D.hηDom_pos]
        have hux0 : dist u.1 x < D.δ₀ := by
          linarith [u.2.1, D.hrHol_le, D.hrMax_le, D.hηDom_le, D.hηDom_pos]
        exact (D.br_left_absorb huy0 hux0 ((htoW u).1.trans D.hηDom_lt_δ₀)).trans u.2.2
      right_inv := fun v ↦ by
        refine Subtype.ext (Subtype.ext ?_)
        have hvy0 : dist v.1.1 y < D.δ₀ := v.1.2.1.trans D.hrMax_lt_δ₀
        have hbxy : dist (D.br v.1.1 x) y < D.δ₀ := by
          have := dist_triangle (D.br v.1.1 x) x y
          linarith [v.2.2, hxy, D.hr₀_le, D.hrHol_le, D.hrMax_le, D.hηDom_le, D.hηDom_pos]
        exact (D.br_left_absorb (v.2.1.trans D.hηDom_lt_δ₀) hvy0 hbxy).trans v.1.2.2
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        exact D.continuousOn_br.comp_continuous (continuous_subtype_val.prodMk continuous_const)
          fun u ↦ by
            change dist u.1 y < D.δ₀
            have := dist_triangle u.1 x y
            linarith [u.2.1, hxy, D.hr₀_le, D.hrHol_le, D.hrMax_le, D.hηDom_le, D.hηDom_pos]
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        exact D.continuousOn_br.comp_continuous
          ((continuous_subtype_val.comp continuous_subtype_val).prodMk continuous_const)
          fun v ↦ v.2.1.trans D.hηDom_lt_δ₀ }
  exact hW_open.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding

/-- Natural isomorphism identifying `H_k(X × Y, (X \ K_u) × Y ∪ X × (Y \ K_s); ℚ)` with
`H_k(X × Y, (X × Y) \ (K_u × K_s); ℚ)`. -/
def prodOpenPairComplIso {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (K_u : Set X) (K_s : Set Y) (k : ℕ) :
    (prodOpenPair (X := TopCat.of X) (Y := TopCat.of Y) K_uᶜ K_sᶜ).singularHomology
        (ModuleCat.of ℚ ℚ) k ≅
      localHomology (ModuleCat.of ℚ ℚ) (K_u ×ˢ K_s) k :=
  let e := TopPair.ofSubsetIso (X := TopCat.of X ⊗ TopCat.of Y) (Y := TopCat.of (X × Y))
    (B := fst (TopCat.of X) (TopCat.of Y) ⁻¹' K_uᶜ ∪
      snd (TopCat.of X) (TopCat.of Y) ⁻¹' K_sᶜ)
    (B' := (K_u ×ˢ K_s)ᶜ) (Homeomorph.refl (X × Y)) fun ⟨u, s⟩ ↦ by
      simp only [mem_compl_iff, mem_prod]
      change (u ∉ K_u ∨ s ∉ K_s) ↔ ¬(u ∈ K_u ∧ s ∈ K_s)
      tauto
  { hom := TopPair.singularHomologyMap e.hom (ModuleCat.of ℚ ℚ) k
    inv := TopPair.singularHomologyMap e.inv (ModuleCat.of ℚ ℚ) k
    hom_inv_id := by
      rw [← TopPair.singularHomologyMap_comp, e.hom_inv_id, TopPair.singularHomologyMap_id]
    inv_hom_id := by
      rw [← TopPair.singularHomologyMap_comp, e.inv_hom_id, TopPair.singularHomologyMap_id] }

/-- Relative Künneth isomorphism on rational local homology of closed product subsets:
`⨁_{p+q=k} H_p(X | K_u; ℚ) ⊗_ℚ H_q(Y | K_s; ℚ) ≅ H_k(X × Y | K_u × K_s; ℚ)`. -/
def localHomologyKunnethIso {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {K_u : Set X} {K_s : Set Y} (hKu : IsClosed K_u) (hKs : IsClosed K_s) (k : ℕ) :
    GradedObject.Monoidal.tensorObj
        (fun p ↦ localHomology (ModuleCat.of ℚ ℚ) K_u p)
        (fun q ↦ localHomology (ModuleCat.of ℚ ℚ) K_s q) k ≅
      localHomology (ModuleCat.of ℚ ℚ) (K_u ×ˢ K_s) k :=
  singularHomologyKunnethRelPair hKu.isOpen_compl hKs.isOpen_compl k ≪≫
    prodOpenPairComplIso K_u K_s k

/-- Naturality of `localHomologyKunnethIso` under continuous product maps `f × g`. -/
@[reassoc]
theorem localHomologyKunnethIso_hom_naturality {X Y X' Y' : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X'] [TopologicalSpace Y']
    {K_u : Set X} {K_s : Set Y} {K_u' : Set X'} {K_s' : Set Y'}
    (hKu : IsClosed K_u) (hKs : IsClosed K_s) (hKu' : IsClosed K_u') (hKs' : IsClosed K_s')
    (f : C(X, X')) (g : C(Y, Y'))
    (hf : f ⁻¹' K_u' ⊆ K_u) (hg : g ⁻¹' K_s' ⊆ K_s) (k : ℕ) :
    GradedObject.Monoidal.tensorHom
        (fun p ↦ localHomologyMap (ModuleCat.of ℚ ℚ) f hf p)
        (fun q ↦ localHomologyMap (ModuleCat.of ℚ ℚ) g hg q) k ≫
      (localHomologyKunnethIso hKu' hKs' k).hom =
    (localHomologyKunnethIso hKu hKs k).hom ≫
      localHomologyMap (ModuleCat.of ℚ ℚ) (f.prodMap g)
        (show (f.prodMap g) ⁻¹' (K_u' ×ˢ K_s') ⊆ K_u ×ˢ K_s from
          fun _ hp ↦ ⟨hf hp.1, hg hp.2⟩) k := by
  have hf' : Set.MapsTo (TopCat.ofHom f) K_uᶜ K_u'ᶜ := fun _ hx hfx ↦ hx (hf hfx)
  have hg' : Set.MapsTo (TopCat.ofHom g) K_sᶜ K_s'ᶜ := fun _ hx hgx ↦ hx (hg hgx)
  have h1 := singularHomologyKunnethRelPair_hom_naturality
    hKu.isOpen_compl hKs.isOpen_compl hKu'.isOpen_compl hKs'.isOpen_compl
    (TopCat.ofHom f) (TopCat.ofHom g) hf' hg' k
  have h2 :
      (prodOpenPair K_uᶜ K_sᶜ).singularHomologyMap
          (prodOpenPairMap (TopCat.ofHom f) (TopCat.ofHom g) hf' hg') (ModuleCat.of ℚ ℚ) k ≫
        (prodOpenPairComplIso K_u' K_s' k).hom =
      (prodOpenPairComplIso K_u K_s k).hom ≫
        localHomologyMap (ModuleCat.of ℚ ℚ) (f.prodMap g)
          (show (f.prodMap g) ⁻¹' (K_u' ×ˢ K_s') ⊆ K_u ×ˢ K_s from
            fun _ hp ↦ ⟨hf hp.1, hg hp.2⟩) k := by
    dsimp only [prodOpenPairComplIso]
    rw [localHomologyMap_def, ← TopPair.singularHomologyMap_comp,
      ← TopPair.singularHomologyMap_comp]
    refine congrArg (TopPair.singularHomologyMap · (ModuleCat.of ℚ ℚ) k) ?_
    refine TopPair.hom_ext_of_fst _ ?_
    rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp]
    erw [TopPair.ofSubsetIso_hom, TopPair.ofSubsetIso_hom,
      TopPair.ofSubsetMap_fst, TopPair.ofSubsetMap_fst,
      TopPair.ofSubsetMap_fst, TopPair.ofSubsetMap_fst]
    ext p
    let q : ↥(TopCat.of X ⊗ TopCat.of Y) := p
    exact Prod.ext
      (ConcreteCategory.congr_hom (tensorHom_fst (TopCat.ofHom f) (TopCat.ofHom g)) q)
      (ConcreteCategory.congr_hom (tensorHom_snd (TopCat.ofHom f) (TopCat.ofHom g)) q)
  dsimp only [localHomologyKunnethIso, Iso.trans_hom]
  have h1' :
      GradedObject.Monoidal.tensorHom
          (fun p ↦ localHomologyMap (ModuleCat.of ℚ ℚ) f hf p)
          (fun q ↦ localHomologyMap (ModuleCat.of ℚ ℚ) g hg q) k ≫
        (singularHomologyKunnethRelPair hKu'.isOpen_compl hKs'.isOpen_compl k).hom =
      (singularHomologyKunnethRelPair hKu.isOpen_compl hKs.isOpen_compl k).hom ≫
        (prodOpenPair K_uᶜ K_sᶜ).singularHomologyMap
          (prodOpenPairMap (TopCat.ofHom f) (TopCat.ofHom g) hf' hg') (ModuleCat.of ℚ ℚ) k := by
    simpa only [localHomologyMap_def] using h1
  rw [← Category.assoc, h1', Category.assoc, h2, ← Category.assoc]

/-- Restriction naturality of `localHomologyKunnethIso` for inclusions `K_u' ⊆ K_u`,
`K_s' ⊆ K_s`. -/
@[reassoc]
theorem localHomologyKunnethIso_hom_restriction {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y]
    {K_u K_u' : Set X} {K_s K_s' : Set Y}
    (hKu : IsClosed K_u) (hKs : IsClosed K_s) (hKu' : IsClosed K_u') (hKs' : IsClosed K_s')
    (hsub_u : K_u' ⊆ K_u) (hsub_s : K_s' ⊆ K_s) (k : ℕ) :
    GradedObject.Monoidal.tensorHom
        (fun p ↦ localHomologyRestriction (ModuleCat.of ℚ ℚ) hsub_u p)
        (fun q ↦ localHomologyRestriction (ModuleCat.of ℚ ℚ) hsub_s q) k ≫
      (localHomologyKunnethIso hKu' hKs' k).hom =
    (localHomologyKunnethIso hKu hKs k).hom ≫
      localHomologyRestriction (ModuleCat.of ℚ ℚ) (Set.prod_mono hsub_u hsub_s) k := by
  have hnat := localHomologyKunnethIso_hom_naturality hKu hKs hKu' hKs'
    (ContinuousMap.id X) (ContinuousMap.id Y) hsub_u hsub_s k
  have hid : (ContinuousMap.id X).prodMap (ContinuousMap.id Y) = ContinuousMap.id (X × Y) := by
    ext ⟨u, s⟩ <;> rfl
  have hL :
      (fun p ↦ localHomologyMap (ModuleCat.of ℚ ℚ) (ContinuousMap.id X) hsub_u p) =
      (fun p ↦ localHomologyRestriction (ModuleCat.of ℚ ℚ) hsub_u p) :=
    funext fun p ↦ localHomologyMap_id (ModuleCat.of ℚ ℚ) hsub_u p
  have hR :
      (fun q ↦ localHomologyMap (ModuleCat.of ℚ ℚ) (ContinuousMap.id Y) hsub_s q) =
      (fun q ↦ localHomologyRestriction (ModuleCat.of ℚ ℚ) hsub_s q) :=
    funext fun q ↦ localHomologyMap_id (ModuleCat.of ℚ ℚ) hsub_s q
  have hmap_eq :
      localHomologyMap (ModuleCat.of ℚ ℚ) ((ContinuousMap.id X).prodMap (ContinuousMap.id Y))
          (show ((ContinuousMap.id X).prodMap (ContinuousMap.id Y)) ⁻¹' (K_u' ×ˢ K_s') ⊆
            K_u ×ˢ K_s from fun _ hp ↦ ⟨hsub_u hp.1, hsub_s hp.2⟩) k =
        localHomologyRestriction (ModuleCat.of ℚ ℚ) (Set.prod_mono hsub_u hsub_s) k :=
    (localHomologyMap_congr (ModuleCat.of ℚ ℚ) hid _ k).trans
      (localHomologyMap_id (ModuleCat.of ℚ ℚ) _ k)
  rw [hL, hR, hmap_eq] at hnat
  exact hnat

end PlaquesAndKunneth

/-! ### 3. Uniform plaque dimensions and compact connected restriction -/

section UniformDimensions

variable {n : ℕ} {f : EuclideanTorus n ≃ₜ EuclideanTorus n}
  {fLift : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)}
  {A : Matrix (Fin n) (Fin n) ℤ}

/-- Canonical isomorphism `localHomology ℚ S k ≅ localHomology ℚ T k` from set equality
`S = T`, implemented via `localHomologyRestriction` so it simplifies smoothly with restrictions
and maps. -/
def localHomologySetEqIso {M : Type} [TopologicalSpace M] {S T : Set M} (h : S = T) (k : ℕ) :
    localHomology (ModuleCat.of ℚ ℚ) S k ≅ localHomology (ModuleCat.of ℚ ℚ) T k where
  hom := localHomologyRestriction (ModuleCat.of ℚ ℚ) h.symm.subset k
  inv := localHomologyRestriction (ModuleCat.of ℚ ℚ) h.subset k
  hom_inv_id := by simp
  inv_hom_id := by simp

@[simp]
lemma localHomologySetEqIso_hom {M : Type} [TopologicalSpace M] {S T : Set M}
    (h : S = T) (k : ℕ) :
    (localHomologySetEqIso h k).hom =
      localHomologyRestriction (ModuleCat.of ℚ ℚ) h.symm.subset k :=
  rfl

@[simp]
lemma localHomologySetEqIso_inv {M : Type} [TopologicalSpace M] {S T : Set M}
    (h : S = T) (k : ℕ) :
    (localHomologySetEqIso h k).inv =
      localHomologyRestriction (ModuleCat.of ℚ ℚ) h.subset k :=
  rfl

/-- Rational local homology of `ℝ^n` at any point vanishes outside degree `n`. -/
lemma isZero_localHomology_euclidean_of_ne (x : EuclideanSpace ℝ (Fin n))
    {k : ℕ} (hk : k ≠ n) :
    IsZero (localHomology (ModuleCat.of ℚ ℚ) ({x} : Set (EuclideanSpace ℝ (Fin n))) k) :=
  isZero_singularHomology_complSingleton_of_ne (ModuleCat.of ℚ ℚ)
    (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n))) trivial (finrank_euclidean n) hk

/-- Rational local homology of `ℝ^n` at any point has `ℚ`-dimension `1` in degree `n`. -/
lemma finrank_localHomology_euclidean (x : EuclideanSpace ℝ (Fin n)) :
    Module.finrank ℚ
      (localHomology (ModuleCat.of ℚ ℚ) ({x} : Set (EuclideanSpace ℝ (Fin n))) n :
        ModuleCat.{0} ℚ) = 1 := by
  cases n with
  | zero =>
    let e := singularHomologyComplSingletonIsoOfFinrankEqZero (ModuleCat.of ℚ ℚ)
      (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 0))) (x := x) trivial
      (finrank_euclidean 0)
    rw [LinearEquiv.finrank_eq e.toLinearEquiv]
    exact Module.finrank_self ℚ
  | succ m =>
    let e := singularHomologyComplSingletonIsoOfFinrankEq (ModuleCat.of ℚ ℚ)
      (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin (m + 1)))) (x := x) trivial
      (finrank_euclidean (m + 1))
    rw [LinearEquiv.finrank_eq e.toLinearEquiv]
    exact Module.finrank_self ℚ

/-- Local Künneth isomorphism at a product point `(u, s) ∈ plaqueU x r × plaqueS x r`. -/
def ToralLocalBracket.pointKunnethIso (D : ToralLocalBracket f fLift A)
    (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : r ≤ D.rMax)
    (u : D.plaqueU x r) (s : D.plaqueS x r) (k : ℕ) :
    GradedObject.Monoidal.tensorObj
        (fun p ↦ localHomology (ModuleCat.of ℚ ℚ) ({u} : Set (D.plaqueU x r)) p)
        (fun q ↦ localHomology (ModuleCat.of ℚ ℚ) ({s} : Set (D.plaqueS x r)) q) k ≅
      localHomology (ModuleCat.of ℚ ℚ)
        ({D.prodEmbed x hr (u, s)} : Set (EuclideanSpace ℝ (Fin n))) k :=
  localHomologyKunnethIso isClosed_singleton isClosed_singleton k ≪≫
    localHomologySetEqIso (Set.singleton_prod_singleton (a := u) (b := s)) k ≪≫
    localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ)
      (D.isOpenEmbedding_prodEmbed x hr) (u, s) k

/-- At any `(u, s) ∈ plaqueU x r × plaqueS x r`, the unstable and stable local homologies are
concentrated in unique degrees summing to `n` and are 1-dimensional there. -/
theorem ToralLocalBracket.existsUnique_point_dims (D : ToralLocalBracket f fLift A)
    (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : r ≤ D.rMax)
    (u : D.plaqueU x r) (s : D.plaqueS x r) :
    ∃ d_u d_s : ℕ, d_u + d_s = n ∧
      Module.finrank ℚ (localHomology (ModuleCat.of ℚ ℚ) ({u} : Set (D.plaqueU x r)) d_u :
        ModuleCat.{0} ℚ) = 1 ∧
      Module.finrank ℚ (localHomology (ModuleCat.of ℚ ℚ) ({s} : Set (D.plaqueS x r)) d_s :
        ModuleCat.{0} ℚ) = 1 ∧
      (∀ p ≠ d_u,
        IsZero (localHomology (ModuleCat.of ℚ ℚ) ({u} : Set (D.plaqueU x r)) p)) ∧
      (∀ q ≠ d_s,
        IsZero (localHomology (ModuleCat.of ℚ ℚ) ({s} : Set (D.plaqueS x r)) q)) := by
  refine existsUnique_dims_of_kunneth_concentrated _ _ n
    (fun k hk ↦ (isZero_localHomology_euclidean_of_ne _ hk).of_iso
      (D.pointKunnethIso x hr u s k)) ?_
  rw [LinearEquiv.finrank_eq (D.pointKunnethIso x hr u s n).toLinearEquiv]
  exact finrank_localHomology_euclidean _

/-- The uniform unstable plaque homological dimension `dimU` (defined at the origin and proved
constant across `ℝ^n` below). -/
def ToralLocalBracket.dimU (D : ToralLocalBracket f fLift A) : ℕ :=
  (D.existsUnique_point_dims 0 le_rfl ⟨0, D.mem_plaqueU_self 0 D.hrMax_pos⟩
    ⟨0, D.mem_plaqueS_self 0 D.hrMax_pos⟩).choose

/-- The uniform stable plaque homological dimension `dimS = n - dimU`. -/
def ToralLocalBracket.dimS (D : ToralLocalBracket f fLift A) : ℕ :=
  (D.existsUnique_point_dims 0 le_rfl ⟨0, D.mem_plaqueU_self 0 D.hrMax_pos⟩
    ⟨0, D.mem_plaqueS_self 0 D.hrMax_pos⟩).choose_spec.choose

lemma ToralLocalBracket.dimU_add_dimS (D : ToralLocalBracket f fLift A) :
    D.dimU + D.dimS = n :=
  (D.existsUnique_point_dims 0 le_rfl ⟨0, D.mem_plaqueU_self 0 D.hrMax_pos⟩
    ⟨0, D.mem_plaqueS_self 0 D.hrMax_pos⟩).choose_spec.choose_spec.1

/-- The 1-dimensional rational unstable local homology fiber at `x : ℝ^n`. -/
abbrev ToralLocalBracket.uFiber (D : ToralLocalBracket f fLift A) (x : EuclideanSpace ℝ (Fin n)) :
    ModuleCat.{0} ℚ :=
  localHomology (ModuleCat.of ℚ ℚ)
    ({⟨x, D.mem_plaqueU_self x D.hrMax_pos⟩} : Set (D.plaqueU x D.rMax)) D.dimU

/-- The 1-dimensional rational stable local homology fiber at `x : ℝ^n`. -/
abbrev ToralLocalBracket.sFiber (D : ToralLocalBracket f fLift A) (x : EuclideanSpace ℝ (Fin n)) :
    ModuleCat.{0} ℚ :=
  localHomology (ModuleCat.of ℚ ℚ)
    ({⟨x, D.mem_plaqueS_self x D.hrMax_pos⟩} : Set (D.plaqueS x D.rMax)) D.dimS

/-- Across all `x : ℝ^n`, `plaqueU x r` and `plaqueS x r` have local homology concentrated in the
uniform degrees `D.dimU` and `D.dimS` with `ℚ`-dimension `1`. -/
theorem ToralLocalBracket.uniform_plaque_dims (D : ToralLocalBracket f fLift A)
    (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr0 : 0 < r) (hr : r ≤ D.rMax)
    (u : D.plaqueU x r) (s : D.plaqueS x r) :
    Module.finrank ℚ (localHomology (ModuleCat.of ℚ ℚ) ({u} : Set (D.plaqueU x r)) D.dimU :
        ModuleCat.{0} ℚ) = 1 ∧
      Module.finrank ℚ (localHomology (ModuleCat.of ℚ ℚ) ({s} : Set (D.plaqueS x r)) D.dimS :
        ModuleCat.{0} ℚ) = 1 ∧
      (∀ p ≠ D.dimU,
        IsZero (localHomology (ModuleCat.of ℚ ℚ) ({u} : Set (D.plaqueU x r)) p)) ∧
      (∀ q ≠ D.dimS,
        IsZero (localHomology (ModuleCat.of ℚ ℚ) ({s} : Set (D.plaqueS x r)) q)) := by
  have hunique_deg : ∀ {X : Type} [TopologicalSpace X] (S : Set X) {d₁ d₂ : ℕ},
      Module.finrank ℚ (localHomology (ModuleCat.of ℚ ℚ) S d₁ : ModuleCat.{0} ℚ) = 1 →
      (∀ p ≠ d₂, IsZero (localHomology (ModuleCat.of ℚ ℚ) S p)) → d₁ = d₂ := by
    intro X _ S d₁ d₂ h1 h0
    by_contra hne
    have hsub := ModuleCat.subsingleton_of_isZero (h0 d₁ hne)
    have : Module.finrank ℚ
        (localHomology (ModuleCat.of ℚ ℚ) S d₁ : ModuleCat.{0} ℚ) = 0 :=
      Module.finrank_zero_of_subsingleton
    omega
  let S_const : Set (EuclideanSpace ℝ (Fin n)) :=
    {y | Module.finrank ℚ (D.uFiber y : ModuleCat.{0} ℚ) = 1}
  have h0_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ S_const :=
    (D.existsUnique_point_dims 0 le_rfl ⟨0, D.mem_plaqueU_self 0 D.hrMax_pos⟩
      ⟨0, D.mem_plaqueS_self 0 D.hrMax_pos⟩).choose_spec.choose_spec.2.1
  have hloc : ∀ y z : EuclideanSpace ℝ (Fin n), dist y z ≤ D.r₀ →
      (y ∈ S_const ↔ z ∈ S_const) := fun y z hyz ↦ by
    have hz_u : D.br z y ∈ D.plaqueU y D.rHol := by
      have h1 := (D.hr₀_br z y (by rw [dist_comm]; linarith [D.hr₀_pos])).2
      have hzy0 : dist z y < D.δ₀ := by rw [dist_comm]; linarith [hyz, D.hr₀_lt_δ₀]
      have hby0 : dist (D.br z y) y < D.δ₀ := by
        linarith [h1, D.hrHol_le, D.hrMax_lt_δ₀, D.hrMax_pos]
      exact ⟨by linarith [D.hrHol_pos], D.br_left_absorb hzy0 hzy0 hby0⟩
    let uy : D.plaqueU y D.rHol := ⟨D.br z y, hz_u⟩
    have hle_hm : D.rHol ≤ D.rMax := D.hrHol_le.trans (by linarith [D.hrMax_pos])
    let uyMax : D.plaqueU y D.rMax := D.plaqueUIncl y hle_hm uy
    have hhol_eq : D.holU hyz uy = ⟨z, D.mem_plaqueU_self z D.hrMax_pos⟩ := by
      refine Subtype.ext ?_
      have hzy0 : dist z y < D.δ₀ := by rw [dist_comm]; linarith [hyz, D.hr₀_lt_δ₀]
      have hbyz : dist (D.br z y) z < D.δ₀ := by
        have h1 := (D.hr₀_br z y (by rw [dist_comm]; linarith [D.hr₀_pos])).1
        linarith [h1, D.hrHol_le, D.hrMax_lt_δ₀, D.hrMax_pos]
      exact (D.br_left_absorb hzy0 (by simpa using D.hδ₀_pos) hbyz).trans (D.br_self z)
    obtain ⟨dy, dsy, hsumy, h1uy, h1sy, h0uy, h0sy⟩ :=
      D.existsUnique_point_dims y le_rfl ⟨y, D.mem_plaqueU_self y D.hrMax_pos⟩
        ⟨y, D.mem_plaqueS_self y D.hrMax_pos⟩
    obtain ⟨duy, dsuy, hsumuy, h1uuy, h1suy, h0uuy, h0suy⟩ :=
      D.existsUnique_point_dims y le_rfl uyMax ⟨y, D.mem_plaqueS_self y D.hrMax_pos⟩
    have hds_eq : dsy = dsuy := hunique_deg _ h1sy h0suy
    have hdy_eq : dy = duy := by omega
    have hiso_z : ∀ k,
        localHomology (ModuleCat.of ℚ ℚ) ({uyMax} : Set (D.plaqueU y D.rMax)) k ≅
        localHomology (ModuleCat.of ℚ ℚ)
          ({⟨z, D.mem_plaqueU_self z D.hrMax_pos⟩} : Set (D.plaqueU z D.rMax)) k := fun k ↦
      (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ)
        (D.isOpenEmbedding_plaqueUIncl y hle_hm) uy k).symm ≪≫
        localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ)
          (D.isOpenEmbedding_holU hyz) uy k ≪≫
        localHomologySetEqIso (by rw [hhol_eq]) k
    have hdim_eq : ∀ k,
        Module.finrank ℚ (localHomology (ModuleCat.of ℚ ℚ)
          ({⟨y, D.mem_plaqueU_self y D.hrMax_pos⟩} : Set (D.plaqueU y D.rMax)) k :
            ModuleCat.{0} ℚ) =
        Module.finrank ℚ (localHomology (ModuleCat.of ℚ ℚ)
          ({⟨z, D.mem_plaqueU_self z D.hrMax_pos⟩} : Set (D.plaqueU z D.rMax)) k :
            ModuleCat.{0} ℚ) := fun k ↦ by
      rw [← LinearEquiv.finrank_eq (hiso_z k).toLinearEquiv]
      by_cases hk : k = dy
      · subst hk; rw [h1uy, hdy_eq, h1uuy]
      · have hsub1 := ModuleCat.subsingleton_of_isZero (h0uy k hk)
        have hsub2 := ModuleCat.subsingleton_of_isZero (h0uuy k (by omega))
        rw [Module.finrank_zero_of_subsingleton, Module.finrank_zero_of_subsingleton]
    simp only [S_const, mem_ofPred_eq, ToralLocalBracket.uFiber]
    rw [hdim_eq D.dimU]
  have hS_open : IsOpen S_const := by
    rw [Metric.isOpen_iff]
    intro y hy
    exact ⟨D.r₀, D.hr₀_pos, fun z hz ↦
      (hloc y z (by rw [dist_comm]; exact (mem_ball.mp hz).le)).mp hy⟩
  have hS_closed : IsClosed S_const := by
    rw [← isOpen_compl_iff, Metric.isOpen_iff]
    intro y hy
    refine ⟨D.r₀, D.hr₀_pos, fun z hz hzm ↦
      hy ((hloc y z (by rw [dist_comm]; exact (mem_ball.mp hz).le)).mpr hzm)⟩
  have hS_univ : S_const = Set.univ :=
    isClopen_iff.mp ⟨hS_closed, hS_open⟩ |>.resolve_left
      (Set.nonempty_iff_ne_empty.mp ⟨0, h0_mem⟩)
  have hx_mem : x ∈ S_const := hS_univ ▸ Set.mem_univ x
  obtain ⟨dx, dsx, hsumx, h1ux, h1sx, h0ux, h0sx⟩ :=
    D.existsUnique_point_dims x le_rfl ⟨x, D.mem_plaqueU_self x D.hrMax_pos⟩
      ⟨x, D.mem_plaqueS_self x D.hrMax_pos⟩
  have hdx_eq : D.dimU = dx := hunique_deg _ hx_mem h0ux
  have hdsx_eq : D.dimS = dsx := by have := D.dimU_add_dimS; omega
  let ur : D.plaqueU x D.rMax := D.plaqueUIncl x hr u
  obtain ⟨du, dsu, hsumu, h1u, h1su, h0u, h0su⟩ :=
    D.existsUnique_point_dims x hr u s
  obtain ⟨dur, dsur, hsumur, h1ur, h1sur, h0ur, h0sur⟩ :=
    D.existsUnique_point_dims x le_rfl ur ⟨x, D.mem_plaqueS_self x D.hrMax_pos⟩
  have hdsur_eq : dsx = dsur := hunique_deg _ h1sx h0sur
  have hdur_eq : dur = D.dimU := by omega
  have hiso_u : ∀ k, localHomology (ModuleCat.of ℚ ℚ) ({u} : Set (D.plaqueU x r)) k ≅
      localHomology (ModuleCat.of ℚ ℚ) ({ur} : Set (D.plaqueU x D.rMax)) k := fun k ↦
    localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℚ ℚ)
      (D.isOpenEmbedding_plaqueUIncl x hr) u k
  have h1u_dimU : Module.finrank ℚ
      (localHomology (ModuleCat.of ℚ ℚ) ({u} : Set (D.plaqueU x r)) D.dimU :
        ModuleCat.{0} ℚ) = 1 := by
    rw [LinearEquiv.finrank_eq (hiso_u D.dimU).toLinearEquiv, ← hdur_eq]
    exact h1ur
  have hdu_eq : D.dimU = du := hunique_deg _ h1u_dimU h0u
  have hdsu_eq : D.dimS = dsu := by have := D.dimU_add_dimS; omega
  subst hdu_eq; subst hdsu_eq
  exact ⟨h1u, h1su, h0u, h0su⟩

/-- **Compact connected restriction isomorphism on unstable plaques**: for any compact connected
subset `K ⊆ plaqueU x r` (`0 < r ≤ D.rMax`) and any `u₀ ∈ K`, the restriction map
`H_{dimU}(plaqueU x r | K; ℚ) ⟶ H_{dimU}(plaqueU x r | {u₀}; ℚ)` is an isomorphism. -/
theorem ToralLocalBracket.isIso_localHomologyRestriction_plaqueU (D : ToralLocalBracket f fLift A)
    (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr0 : 0 < r) (hr : r ≤ D.rMax)
    {K : Set (D.plaqueU x r)} (hKc : IsCompact K) (hKconn : _root_.IsConnected K)
    {u₀ : D.plaqueU x r} (hu₀ : u₀ ∈ K) :
    IsIso (localHomologyRestriction (ModuleCat.of ℚ ℚ)
      (Set.singleton_subset_iff.2 hu₀) D.dimU) := by
  let s₀ : D.plaqueS x r := ⟨x, D.mem_plaqueS_self x hr0⟩
  have hdim_s₀ := D.uniform_plaque_dims x hr0 hr u₀ s₀
  have hW_fin : Module.finrank ℚ
      (localHomology (ModuleCat.of ℚ ℚ) ({s₀} : Set (D.plaqueS x r)) D.dimS :
        ModuleCat.{0} ℚ) = 1 :=
    hdim_s₀.2.1
  have hW_zero : ∀ q ≠ D.dimS,
      IsZero (localHomology (ModuleCat.of ℚ ℚ) ({s₀} : Set (D.plaqueS x r)) q) :=
    hdim_s₀.2.2.2
  let j : C(D.plaqueU x r × D.plaqueS x r, EuclideanSpace ℝ (Fin n)) :=
    ⟨D.prodEmbed x hr, (D.isOpenEmbedding_prodEmbed x hr).continuous⟩
  let K_E : Set (EuclideanSpace ℝ (Fin n)) := j '' (K ×ˢ ({s₀} : Set (D.plaqueS x r)))
  have hKE_c : IsCompact K_E := (hKc.prod isCompact_singleton).image j.continuous
  have hKE_conn : _root_.IsConnected K_E :=
    (hKconn.prod isConnected_singleton).image j j.continuous.continuousOn
  have hju₀ : j (u₀, s₀) ∈ K_E := ⟨(u₀, s₀), ⟨hu₀, rfl⟩, rfl⟩
  have hpre_K : j ⁻¹' K_E = K ×ˢ ({s₀} : Set (D.plaqueS x r)) :=
    (D.isOpenEmbedding_prodEmbed x hr).injective.preimage_image _
  have hpre_pt :
      j ⁻¹' {j (u₀, s₀)} =
        ({u₀} : Set (D.plaqueU x r)) ×ˢ ({s₀} : Set (D.plaqueS x r)) := by
    rw [Set.singleton_prod_singleton, ← Set.image_singleton]
    exact (D.isOpenEmbedding_prodEmbed x hr).injective.preimage_image _
  have hiso_mapK : IsIso (localHomologyMap (ModuleCat.of ℚ ℚ) j hpre_K.subset n) :=
    isIso_localHomologyMap (ModuleCat.of ℚ ℚ) j (D.isOpenEmbedding_prodEmbed x hr)
      hpre_K hKE_c.isClosed (Set.image_subset_range _ _) n
  have hiso_mapPt : IsIso (localHomologyMap (ModuleCat.of ℚ ℚ) j hpre_pt.subset n) :=
    isIso_localHomologyMap (ModuleCat.of ℚ ℚ) j (D.isOpenEmbedding_prodEmbed x hr)
      hpre_pt isClosed_singleton (Set.singleton_subset_iff.2 (Set.mem_range_self _)) n
  have hiso_resE : IsIso (localHomologyRestriction (ModuleCat.of ℚ ℚ)
      (Set.singleton_subset_iff.2 hju₀) n) :=
    isIso_localHomologyRestriction_of_isCompact_isConnected hKE_c hKE_conn hju₀
  have hsq :
      localHomologyRestriction (ModuleCat.of ℚ ℚ)
          (Set.prod_mono (Set.singleton_subset_iff.2 hu₀) subset_rfl) n ≫
        localHomologyMap (ModuleCat.of ℚ ℚ) j hpre_pt.subset n =
      localHomologyMap (ModuleCat.of ℚ ℚ) j hpre_K.subset n ≫
        localHomologyRestriction (ModuleCat.of ℚ ℚ) (Set.singleton_subset_iff.2 hju₀) n := by
    rw [localHomologyRestriction_comp_localHomologyMap,
      localHomologyMap_comp_localHomologyRestriction]
  have hiso_prod : IsIso (localHomologyRestriction (ModuleCat.of ℚ ℚ)
      (Set.prod_mono (Set.singleton_subset_iff.2 hu₀)
        (subset_refl ({s₀} : Set (D.plaqueS x r)))) n) := by
    have : IsIso (localHomologyRestriction (ModuleCat.of ℚ ℚ)
        (Set.prod_mono (Set.singleton_subset_iff.2 hu₀) subset_rfl) n ≫
        localHomologyMap (ModuleCat.of ℚ ℚ) j hpre_pt.subset n) := by
      rw [hsq]; infer_instance
    exact IsIso.of_isIso_comp_right _ (localHomologyMap (ModuleCat.of ℚ ℚ) j hpre_pt.subset n)
  have hnat := localHomologyKunnethIso_hom_restriction hKc.isClosed isClosed_singleton
    isClosed_singleton isClosed_singleton (Set.singleton_subset_iff.2 hu₀)
    (subset_refl ({s₀} : Set (D.plaqueS x r))) n
  let eL := tensorObjConcentratedIso
    (fun p ↦ localHomology (ModuleCat.of ℚ ℚ) K p)
    (fun q ↦ localHomology (ModuleCat.of ℚ ℚ) ({s₀} : Set (D.plaqueS x r)) q)
    D.dimU_add_dimS hW_zero
  let eR := tensorObjConcentratedIso
    (fun p ↦ localHomology (ModuleCat.of ℚ ℚ) ({u₀} : Set (D.plaqueU x r)) p)
    (fun q ↦ localHomology (ModuleCat.of ℚ ℚ) ({s₀} : Set (D.plaqueS x r)) q)
    D.dimU_add_dimS hW_zero
  let rU := fun p ↦
    localHomologyRestriction (ModuleCat.of ℚ ℚ) (Set.singleton_subset_iff.2 hu₀) p
  let rS := fun q ↦ localHomologyRestriction (ModuleCat.of ℚ ℚ)
    (subset_refl ({s₀} : Set (D.plaqueS x r))) q
  have hwhisk :
      (rU D.dimU ▷ localHomology (ModuleCat.of ℚ ℚ) ({s₀} : Set (D.plaqueS x r)) D.dimS) ≫
        eR.hom =
      eL.hom ≫ GradedObject.Monoidal.tensorHom rU rS n := by
    simp only [eL, eR, rU, rS, tensorObjConcentratedIso_hom]
    have h := GradedObject.Monoidal.ι_tensorHom rU rS D.dimU D.dimS n D.dimU_add_dimS
    simpa only [rU, rS, localHomologyRestriction_refl, tensorHom_id] using h.symm
  have hiso_tHom : IsIso (GradedObject.Monoidal.tensorHom rU rS n) := by
    have : IsIso (GradedObject.Monoidal.tensorHom rU rS n ≫
        (localHomologyKunnethIso isClosed_singleton isClosed_singleton n).hom) := by
      rw [hnat]; infer_instance
    exact IsIso.of_isIso_comp_right _
      (localHomologyKunnethIso isClosed_singleton isClosed_singleton n).hom
  have hiso_whisk :
      IsIso (rU D.dimU ▷
        localHomology (ModuleCat.of ℚ ℚ) ({s₀} : Set (D.plaqueS x r)) D.dimS) := by
    have : IsIso ((rU D.dimU ▷
        localHomology (ModuleCat.of ℚ ℚ) ({s₀} : Set (D.plaqueS x r)) D.dimS) ≫
          eR.hom) := by
      rw [hwhisk]; infer_instance
    exact IsIso.of_isIso_comp_right _ eR.hom
  exact isIso_of_isIso_whiskerRight_finrank_one hW_fin _ hiso_whisk

end UniformDimensions

end Dynamics
