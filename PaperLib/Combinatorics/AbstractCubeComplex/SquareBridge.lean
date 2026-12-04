module

public import PaperLib.Combinatorics.AbstractCubeComplex.Links

/-!
# Square-Complex Bridge for Abstract Cube Complexes

This module constructs the canonical combinatorial square complex `X.toSquareComplex` associated
to an abstract cube complex `X`, and proves that it satisfies Gromov's local combinatorial
`CAT(0)` link axioms whenever `X` is locally `5`-large.

## Main declarations

- `AbstractCubeComplex.toSquareComplex`: the combinatorial square complex on `X.oneSkeleton`
  whose $2$-cells are the $4$-cycles bounding $2$-cubes of `X`.
- `AbstractCubeComplex.isEmbeddedSquares_toSquareComplex`: every square has $4$ distinct corners.
- `AbstractCubeComplex.noSharedConsecutiveEdges_toSquareComplex`: no two distinct squares share
  two consecutive oriented edges.
- `AbstractCubeComplex.threeSquareCyclesSpanCube_toSquareComplex_of_vertexLink_isFlag`: flag
  vertex links imply the `3`-cube link condition (`ThreeSquareCyclesSpanCube`).
- `AbstractCubeComplex.IsLocallyFiveLarge.threeSquareCyclesSpanCube_toSquareComplex`: local
  `5`-largeness implies the `3`-cube link condition (`ThreeSquareCyclesSpanCube`).
-/

public section

noncomputable section

open Finset Set AbstractSimplicialComplex
open PaperLib (SquareComplex)

namespace AbstractCubeComplex

section SquareComplexBridge
variable {V : Type*}

/-- Underlying combinatorial square complex `X.toSquareComplex`, whose oriented edges are
adjacent pairs `(u, v)` in `X.oneSkeleton` and whose squares are $4$-cycles spanning $2$-cubes
of `X`. -/
@[expose] def toSquareComplex (X : AbstractCubeComplex V) :
    SquareComplex V { p : V × V // X.oneSkeleton.Adj p.1 p.2 } where
  src e := e.1.1
  tgt e := e.1.2
  opp e := ⟨(e.1.2, e.1.1), e.2.symm⟩
  opp_opp _ := rfl
  src_opp _ := rfl
  src_ne_tgt e := e.2.ne
  eq_of_src_tgt h₁ h₂ := Subtype.ext (Prod.ext h₁ h₂)
  squares := { q |
    q.1.1.2 = q.2.1.1.1 ∧ q.2.1.1.2 = q.2.2.1.1.1 ∧
    q.2.2.1.1.2 = q.2.2.2.1.1 ∧ q.2.2.2.1.2 = q.1.1.1 ∧
    ∃ σ ∈ X, X.cubeDim σ = 2 ∧
      (σ : Set V) = {q.1.1.1, q.2.1.1.1, q.2.2.1.1.1, q.2.2.2.1.1} }
  tgt_eq_src_of_mem_squares h := h.1
  rot_mem_squares := fun ⟨h1, h2, h3, h4, σ, hσ, hd, hs⟩ ↦
    ⟨h2, h3, h4, h1, σ, hσ, hd, hs.trans (by ext x; simp; tauto)⟩
  rev_mem_squares := fun {e₁ e₂ e₃ e₄} ⟨h1, h2, h3, h4, σ, hσ, hd, hs⟩ ↦
    ⟨h3.symm, h2.symm, h1.symm, h4.symm, σ, hσ, hd, hs.trans (by
      change ({e₁.1.1, e₂.1.1, e₃.1.1, e₄.1.1} : Set V) =
        {e₄.1.2, e₃.1.2, e₂.1.2, e₁.1.2}
      rw [h4, h3, h2, h1]; ext x; simp; tauto)⟩

lemma toSquareComplex_def (X : AbstractCubeComplex V) :
    X.toSquareComplex.squares = { q |
      q.1.1.2 = q.2.1.1.1 ∧ q.2.1.1.2 = q.2.2.1.1.1 ∧
      q.2.2.1.1.2 = q.2.2.2.1.1 ∧ q.2.2.2.1.2 = q.1.1.1 ∧
      ∃ σ ∈ X, X.cubeDim σ = 2 ∧
        (σ : Set V) = {q.1.1.1, q.2.1.1.1, q.2.2.1.1.1, q.2.2.2.1.1} } := rfl

@[simp, grind =] lemma toSquareComplex_src {X : AbstractCubeComplex V}
    (e : { p : V × V // X.oneSkeleton.Adj p.1 p.2 }) : X.toSquareComplex.src e = e.1.1 := rfl

@[simp, grind =] lemma toSquareComplex_tgt {X : AbstractCubeComplex V}
    (e : { p : V × V // X.oneSkeleton.Adj p.1 p.2 }) : X.toSquareComplex.tgt e = e.1.2 := rfl

@[simp, grind =] lemma toSquareComplex_opp {X : AbstractCubeComplex V}
    (e : { p : V × V // X.oneSkeleton.Adj p.1 p.2 }) :
    X.toSquareComplex.opp e = ⟨(e.1.2, e.1.1), e.2.symm⟩ := rfl

lemma toSquareComplex_isSquare_iff {X : AbstractCubeComplex V}
    {e₁ e₂ e₃ e₄ : { p : V × V // X.oneSkeleton.Adj p.1 p.2 }} :
    X.toSquareComplex.isSquare e₁ e₂ e₃ e₄ ↔
      e₁.1.2 = e₂.1.1 ∧ e₂.1.2 = e₃.1.1 ∧ e₃.1.2 = e₄.1.1 ∧ e₄.1.2 = e₁.1.1 ∧
      ∃ σ ∈ X, X.cubeDim σ = 2 ∧ (σ : Set V) = {e₁.1.1, e₂.1.1, e₃.1.1, e₄.1.1} := Iff.rfl

@[simp] lemma toSquareComplex_oneSkeleton (X : AbstractCubeComplex V) :
    X.toSquareComplex.oneSkeleton = X.oneSkeleton := by
  ext u v; simp [SquareComplex.oneSkeleton_adj]

/-- Every square $2$-cell of `X.toSquareComplex` has four pairwise distinct corners. -/
theorem isEmbeddedSquares_toSquareComplex (X : AbstractCubeComplex V) :
    X.toSquareComplex.IsEmbeddedSquares := by
  classical
  intro e₁ e₂ e₃ e₄ ⟨_, _, _, _, σ, hσ, hd, hs⟩
  have hcard : σ.card = 4 := by rw [card_eq_two_pow_cubeDim hσ, hd]; decide
  have hσ_eq : σ = {e₁.1.1, e₂.1.1, e₃.1.1, e₄.1.1} := Finset.coe_injective (by simpa using hs)
  have hle3 : ∀ a b c : V, ({a, b, c} : Finset V).card ≤ 3 := fun a b c ↦
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ (Finset.card_singleton _).le)))
  have hne : ∀ a b c d : V, ({a, b, c, d} : Finset V).card = 4 →
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := fun a b c d h ↦ by
    have sub3 : ∀ x y z : V, ({a, b, c, d} : Finset V) ⊆ {x, y, z} → False := fun x y z hsub ↦ by
      have := (Finset.card_le_card hsub).trans (hle3 x y z); omega
    refine ⟨fun hab ↦ sub3 b c d (by subst hab; simp),
      fun hac ↦ sub3 b c d (by subst hac; simp),
      fun had ↦ sub3 b c d (by subst had; simp),
      fun hbc ↦ sub3 a c d (by subst hbc; simp),
      fun hbd ↦ sub3 a c d (by subst hbd; simp),
      fun hcd ↦ sub3 a b d (by subst hcd; simp)⟩
  obtain ⟨h12, h13, h14, h23, h24, h34⟩ := hne _ _ _ _ (hσ_eq ▸ hcard)
  simp [toSquareComplex_src, List.nodup_cons, h12, h13, h14, h23, h24, h34]

/-- No two distinct squares of `X.toSquareComplex` share two consecutive oriented edges. -/
theorem noSharedConsecutiveEdges_toSquareComplex (X : AbstractCubeComplex V) :
    X.toSquareComplex.NoSharedConsecutiveEdges := by
  classical
  refine (SquareComplex.noSharedConsecutiveEdges_iff_corner_eq _).mpr
    fun e₁ e₂ e₃ e₄ e₃' e₄' h₁ h₂ ↦ ?_
  have hnd₁ := isEmbeddedSquares_toSquareComplex X h₁
  have hnd₂ := isEmbeddedSquares_toSquareComplex X h₂
  simp only [toSquareComplex_src, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or, List.nodup_nil, and_true] at hnd₁ hnd₂
  rcases h₁ with ⟨_, h23, _, _, σ₁, hσ₁, _, hs₁⟩
  rcases h₂ with ⟨_, h23', _, _, σ₂, hσ₂, _, hs₂⟩
  have hmem₁ : e₁.1.1 ∈ σ₁ ∧ e₂.1.1 ∈ σ₁ ∧ e₃.1.1 ∈ σ₁ ∧ e₄.1.1 ∈ σ₁ := by
    rw [← Finset.mem_coe, ← Finset.mem_coe, ← Finset.mem_coe, ← Finset.mem_coe, hs₁]; simp
  have hmem₂ : e₁.1.1 ∈ σ₂ ∧ e₂.1.1 ∈ σ₂ ∧ e₃'.1.1 ∈ σ₂ ∧ e₄'.1.1 ∈ σ₂ := by
    rw [← Finset.mem_coe, ← Finset.mem_coe, ← Finset.mem_coe, ← Finset.mem_coe, hs₂]; simp
  have he3eq : e₃'.1.1 = e₃.1.1 := h23'.symm.trans h23
  have hinter : σ₁ ∩ σ₂ ∈ X := X.inter_mem hσ₁ hσ₂ ⟨e₁.1.1, Finset.mem_inter.mpr ⟨hmem₁.1, hmem₂.1⟩⟩
  have hsub3 : ({e₁.1.1, e₂.1.1, e₃.1.1} : Finset V) ⊆ σ₁ ∩ σ₂ := fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> refine Finset.mem_inter.mpr ?_
    · exact ⟨hmem₁.1, hmem₂.1⟩
    · exact ⟨hmem₁.2.1, hmem₂.2.1⟩
    · exact ⟨hmem₁.2.2.1, he3eq ▸ hmem₂.2.2.1⟩
  have h3card : 3 ≤ (σ₁ ∩ σ₂).card := by
    have hc : ({e₁.1.1, e₂.1.1, e₃.1.1} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hnd₁.1.1, hnd₁.1.2.1]),
        Finset.card_pair hnd₁.2.1.1]
    exact hc ▸ Finset.card_le_card hsub3
  have hdim_inter : 2 ≤ X.cubeDim (σ₁ ∩ σ₂) := by
    have hpow := card_eq_two_pow_cubeDim hinter
    by_contra hlt
    have : X.cubeDim (σ₁ ∩ σ₂) ≤ 1 := by omega
    have : (σ₁ ∩ σ₂).card ≤ 2 ^ 1 := hpow ▸ Nat.pow_le_pow_right (by decide) this
    omega
  have hc1 : (σ₁ ∩ σ₂).card = σ₁.card := by
    have hle := cubeDim_le_of_subset hinter hσ₁ Finset.inter_subset_left
    rw [card_eq_two_pow_cubeDim hinter, card_eq_two_pow_cubeDim hσ₁]
    congr 1; omega
  have hc2 : (σ₁ ∩ σ₂).card = σ₂.card := by
    have hle := cubeDim_le_of_subset hinter hσ₂ Finset.inter_subset_right
    rw [card_eq_two_pow_cubeDim hinter, card_eq_two_pow_cubeDim hσ₂]
    congr 1; omega
  have heq : σ₁ = σ₂ := (Finset.eq_of_subset_of_card_le Finset.inter_subset_left hc1.ge).symm.trans
    (Finset.eq_of_subset_of_card_le Finset.inter_subset_right hc2.ge)
  have hu4' : e₄'.1.1 ∈ (σ₁ : Set V) := heq ▸ hmem₂.2.2.2
  rw [hs₁] at hu4'
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu4'
  rcases hu4' with h | h | h | h
  · exact absurd h (Ne.symm hnd₂.1.2.2)
  · exact absurd h (Ne.symm hnd₂.2.1.2)
  · exact absurd h (Ne.symm (he3eq ▸ hnd₂.2.2.1))
  · exact h.symm

/-- If every vertex link of `X` is a flag simplicial complex, then every cycle of three squares
meeting pairwise around a vertex spans the remaining three faces of a $3$-cube in
`X.toSquareComplex`. -/
theorem threeSquareCyclesSpanCube_toSquareComplex_of_vertexLink_isFlag {X : AbstractCubeComplex V}
    (hflag : ∀ v : V, (X.vertexLink v).IsFlag) : X.toSquareComplex.ThreeSquareCyclesSpanCube := by
  classical
  intro e₁ e₂ e₃ f₁₂ f₂₁ f₂₃ f₃₂ f₁₃ f₃₁ h12 h23 h13
  have hnd12 := isEmbeddedSquares_toSquareComplex X h12
  have hnd23 := isEmbeddedSquares_toSquareComplex X h23
  have hnd13 := isEmbeddedSquares_toSquareComplex X h13
  rcases h12 with ⟨hf12, h21, he2s, hu12, σ₁₂, hσ₁₂, hd₁₂, hs₁₂⟩
  rcases h23 with ⟨hf23, h32, he3s, hu23, σ₂₃, hσ₂₃, hd₂₃, hs₂₃⟩
  rcases h13 with ⟨hf13, h31, he3s', hu13, σ₁₃, hσ₁₃, hd₁₃, hs₁₃⟩
  dsimp only [toSquareComplex_src, toSquareComplex_opp, toSquareComplex_tgt]
    at hf12 h21 he2s hu12 hs₁₂ hnd12 hf23 h32 he3s hu23 hs₂₃ hnd23 hf13 h31 he3s' hu13 hs₁₃ hnd13
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnd12 hnd23 hnd13
  have hue2 : e₂.1.1 = e₁.1.1 := hu12
  have hue3 : e₃.1.1 = e₁.1.1 := hu13
  let u := e₁.1.1
  let v₁ : { w : V // X.oneSkeleton.Adj u w } := ⟨e₁.1.2, e₁.2⟩
  let v₂ : { w : V // X.oneSkeleton.Adj u w } := ⟨e₂.1.2, by simpa [u, hue2] using e₂.2⟩
  let v₃ : { w : V // X.oneSkeleton.Adj u w } := ⟨e₃.1.2, by simpa [u, hue3] using e₃.2⟩
  have hv12 : v₁ ≠ v₂ := fun h ↦ hnd12.2.1.2 (hf12.symm.trans (congrArg Subtype.val h))
  have hv23 : v₂ ≠ v₃ := fun h ↦ hnd23.2.1.2 (hf23.symm.trans (congrArg Subtype.val h))
  have hv13 : v₁ ≠ v₃ := fun h ↦ hnd13.2.1.2 (hf13.symm.trans (congrArg Subtype.val h))
  have mkLk : ∀ {a b : { w : V // X.oneSkeleton.Adj u w }} {σ : Finset V}, a ≠ b → σ ∈ X →
      (∃ c, (σ : Set V) = {u, a.1, c, b.1}) → (X.vertexLink u).oneSkeleton.Adj a b :=
    fun {_ _ σ} hab hσ ⟨c, h⟩ ↦ AbstractSimplicialComplex.oneSkeleton_adj.mpr ⟨hab,
      mem_vertexLink_iff.mpr ⟨Finset.insert_nonempty _ _, σ, hσ, fun x hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_singleton] at hx
        rw [← Finset.mem_coe, h]
        rcases hx with rfl | ⟨_, rfl | rfl, rfl⟩ <;> simp⟩⟩
  have hlk12 : (X.vertexLink u).oneSkeleton.Adj v₁ v₂ := mkLk hv12 hσ₁₂ ⟨f₁₂.1.2, by
    change (σ₁₂ : Set V) = {e₁.1.1, e₁.1.2, f₁₂.1.2, e₂.1.2}
    rw [hs₁₂, hf12, h21]⟩
  have hlk23 : (X.vertexLink u).oneSkeleton.Adj v₂ v₃ := mkLk hv23 hσ₂₃ ⟨f₂₃.1.2, by
    change (σ₂₃ : Set V) = {e₁.1.1, e₂.1.2, f₂₃.1.2, e₃.1.2}
    rw [hs₂₃, hue2, hf23, h32]⟩
  have hlk13 : (X.vertexLink u).oneSkeleton.Adj v₁ v₃ := mkLk hv13 hσ₁₃ ⟨f₁₃.1.2, by
    change (σ₁₃ : Set V) = {e₁.1.1, e₁.1.2, f₁₃.1.2, e₃.1.2}
    rw [hs₁₃, hf13, h31]⟩
  have hcl : (X.vertexLink u).oneSkeleton.IsClique ({v₁, v₂, v₃} : Finset _) := by
    intro a ha b hb hab
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact absurd rfl hab
    · exact hlk12
    · exact hlk13
    · exact hlk12.symm
    · exact absurd rfl hab
    · exact hlk23
    · exact hlk13.symm
    · exact hlk23.symm
    · exact absurd rfl hab
  have htri : ({v₁, v₂, v₃} : Finset _) ∈ X.vertexLink u := by
    rw [← AbstractSimplicialComplex.flagClosure_eq_self_iff.mpr (hflag u)]
    exact AbstractSimplicialComplex.mem_flagClosure_iff.mpr ⟨Finset.insert_nonempty _ _, hcl⟩
  obtain ⟨_, ρ, hρ, hsubρ⟩ := mem_vertexLink_iff.mp htri
  have huρ : u ∈ ρ := hsubρ (Finset.mem_insert_self _ _)
  have hv1ρ : v₁.1 ∈ ρ := hsubρ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (by simp)))
  have hv2ρ : v₂.1 ∈ ρ := hsubρ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (by simp)))
  have hv3ρ : v₃.1 ∈ ρ := hsubρ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (by simp)))
  obtain ⟨e, he⟩ := exists_coordEquiv hρ
  obtain ⟨i₁, hi₁⟩ := (adj_in_cube_iff he huρ hv1ρ).mp v₁.2
  obtain ⟨i₂, hi₂⟩ := (adj_in_cube_iff he huρ hv2ρ).mp v₂.2
  obtain ⟨i₃, hi₃⟩ := (adj_in_cube_iff he huρ hv3ρ).mp v₃.2
  have hi12 : i₁ ≠ i₂ := fun h ↦ hv12 (Subtype.ext (congrArg (Subtype.val : ρ → V)
    (e.injective (hi₁.trans (h ▸ hi₂.symm)))))
  have hi23 : i₂ ≠ i₃ := fun h ↦ hv23 (Subtype.ext (congrArg (Subtype.val : ρ → V)
    (e.injective (hi₂.trans (h ▸ hi₃.symm)))))
  have hi13 : i₁ ≠ i₃ := fun h ↦ hv13 (Subtype.ext (congrArg (Subtype.val : ρ → V)
    (e.injective (hi₁.trans (h ▸ hi₃.symm)))))
  let x₀ := e ⟨u, huρ⟩
  let mkV (y : Fin (X.cubeDim ρ) → Bool) : V := (e.symm y).1
  have mkV_mem (y) : mkV y ∈ ρ := (e.symm y).2
  have corner_eq : ∀ {w₁ w₂ c : V} {σ : Finset V}, σ ∈ X → X.cubeDim σ = 2 →
      (σ : Set V) = {u, w₁, c, w₂} → u ≠ w₁ → u ≠ c → u ≠ w₂ → w₁ ≠ w₂ →
      (hw1ρ : w₁ ∈ ρ) → (hw2ρ : w₂ ∈ ρ) → X.oneSkeleton.Adj w₁ c → X.oneSkeleton.Adj w₂ c →
      ∀ i j, i ≠ j → e ⟨w₁, hw1ρ⟩ = SquareComplex.flipBit x₀ i →
      e ⟨w₂, hw2ρ⟩ = SquareComplex.flipBit x₀ j →
      c = mkV (SquareComplex.flipBit (SquareComplex.flipBit x₀ i) j) := by
    intro w₁ w₂ c σ hσ hd hs hu1 huc hu2 h12' hw1ρ hw2ρ h1ca h2ca i j hij hw1e hw2e
    have hσsub : σ ⊆ ρ := by
      have huσ : u ∈ σ := by rw [← Finset.mem_coe, hs]; simp
      have hinter := X.inter_mem hσ hρ ⟨u, Finset.mem_inter.mpr ⟨huσ, huρ⟩⟩
      have hsub3 : ({u, w₁, w₂} : Finset V) ⊆ σ ∩ ρ := fun x hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact Finset.mem_inter.mpr ⟨huσ, huρ⟩
        · exact Finset.mem_inter.mpr ⟨by rw [← Finset.mem_coe, hs]; simp, hw1ρ⟩
        · exact Finset.mem_inter.mpr ⟨by rw [← Finset.mem_coe, hs]; simp, hw2ρ⟩
      have h3c : 3 ≤ (σ ∩ ρ).card := by
        have hc3 : ({u, w₁, w₂} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hu1, hu2]), Finset.card_pair h12']
        exact hc3 ▸ Finset.card_le_card hsub3
      have hd2 : 2 ≤ X.cubeDim (σ ∩ ρ) := by
        have hp := card_eq_two_pow_cubeDim hinter
        by_contra hlt
        have : (σ ∩ ρ).card ≤ 2 ^ 1 := hp ▸ Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hc : (σ ∩ ρ).card = σ.card := by
        have hle := cubeDim_le_of_subset hinter hσ Finset.inter_subset_left
        rw [card_eq_two_pow_cubeDim hinter, card_eq_two_pow_cubeDim hσ]; congr 1; omega
      exact (Finset.eq_of_subset_of_card_le Finset.inter_subset_left hc.ge) ▸
        Finset.inter_subset_right
    have hcρ : c ∈ ρ := hσsub (by rw [← Finset.mem_coe, hs]; simp)
    obtain ⟨k₁, hk₁⟩ := (adj_in_cube_iff he hw1ρ hcρ).mp h1ca
    obtain ⟨k₂, hk₂⟩ := (adj_in_cube_iff he hw2ρ hcρ).mp h2ca
    have hk2_ne : k₂ ≠ j := fun hkj ↦ huc <| by
      have hcu : e ⟨c, hcρ⟩ = e ⟨u, huρ⟩ := by
        rw [hk₂, hkj, hw2e, SquareComplex.flipBit_flipBit]
      exact congrArg Subtype.val (e.injective hcu).symm
    have h12_eq : SquareComplex.flipBit (SquareComplex.flipBit x₀ i) k₁ =
        SquareComplex.flipBit (SquareComplex.flipBit x₀ j) k₂ := by
      rw [← hw1e, ← hw2e]; exact hk₁.symm.trans hk₂
    have hk1_eq : k₁ = j := by
      by_contra hne
      have hj := congrFun h12_eq j
      rw [SquareComplex.flipBit_apply_ne _ (Ne.symm hne), SquareComplex.flipBit_apply_ne _ hij.symm,
        SquareComplex.flipBit_apply_ne _ (Ne.symm hk2_ne), SquareComplex.flipBit_self] at hj
      cases hx : x₀ j <;> simp [hx] at hj
    subst hk1_eq
    exact congrArg Subtype.val (e.symm_apply_eq.mpr
      (show SquareComplex.flipBit (SquareComplex.flipBit x₀ i) k₁ = e ⟨c, hcρ⟩ by
        rw [hk₁, hw1e])).symm
  have hw12 : f₁₂.1.2 = mkV (SquareComplex.flipBit (SquareComplex.flipBit x₀ i₁) i₂) :=
    corner_eq hσ₁₂ hd₁₂
      (by change (σ₁₂ : Set V) = {e₁.1.1, e₁.1.2, f₁₂.1.2, e₂.1.2}; rw [hs₁₂, hf12, h21])
      (by simpa [u, v₁, hf12] using hnd12.1.1) (by simpa [u, h21] using hnd12.1.2.1)
      (by simpa [u, v₂, he2s] using hnd12.1.2.2)
      (by simpa [v₁, v₂, hf12, he2s] using hnd12.2.1.2)
      hv1ρ hv2ρ (by simpa [v₁, hf12] using f₁₂.2)
      (by simpa [v₂, he2s, h21] using f₂₁.2) i₁ i₂ hi12 hi₁ hi₂
  have hw23 : f₂₃.1.2 = mkV (SquareComplex.flipBit (SquareComplex.flipBit x₀ i₂) i₃) :=
    corner_eq hσ₂₃ hd₂₃
      (by change (σ₂₃ : Set V) = {e₁.1.1, e₂.1.2, f₂₃.1.2, e₃.1.2}; rw [hs₂₃, hue2, hf23, h32])
      (by simpa [u, v₂, hue2, hf23] using hnd23.1.1)
      (by simpa [u, hue2, h32] using hnd23.1.2.1)
      (by simpa [u, v₃, hue2, he3s] using hnd23.1.2.2)
      (by simpa [v₂, v₃, hf23, he3s] using hnd23.2.1.2)
      hv2ρ hv3ρ (by simpa [v₂, hf23] using f₂₃.2)
      (by simpa [v₃, he3s, h32] using f₃₂.2) i₂ i₃ hi23 hi₂ hi₃
  have hw13 : f₁₃.1.2 = mkV (SquareComplex.flipBit (SquareComplex.flipBit x₀ i₁) i₃) :=
    corner_eq hσ₁₃ hd₁₃
      (by change (σ₁₃ : Set V) = {e₁.1.1, e₁.1.2, f₁₃.1.2, e₃.1.2}; rw [hs₁₃, hf13, h31])
      (by simpa [u, v₁, hf13] using hnd13.1.1) (by simpa [u, h31] using hnd13.1.2.1)
      (by simpa [u, v₃, he3s'] using hnd13.1.2.2)
      (by simpa [v₁, v₃, hf13, he3s'] using hnd13.2.1.2)
      hv1ρ hv3ρ (by simpa [v₁, hf13] using f₁₃.2)
      (by simpa [v₃, he3s', h31] using f₃₁.2) i₁ i₃ hi13 hi₁ hi₃
  let z_coord := SquareComplex.flipBit (SquareComplex.flipBit (SquareComplex.flipBit x₀ i₁) i₂) i₃
  let z := mkV z_coord
  have hadj_mkV : ∀ {y₁ y₂ : Fin (X.cubeDim ρ) → Bool} {i},
      y₂ = SquareComplex.flipBit y₁ i → X.oneSkeleton.Adj (mkV y₁) (mkV y₂) := fun {y₁ y₂ i} hy ↦
    (adj_in_cube_iff he (mkV_mem y₁) (mkV_mem y₂)).mpr ⟨i, by simpa [mkV] using hy⟩
  have hadj1 : X.oneSkeleton.Adj f₂₃.1.2 z := hw23 ▸ hadj_mkV (i := i₁)
    (by simp [z_coord, SquareComplex.flipBit_comm _ hi12, SquareComplex.flipBit_comm _ hi13])
  have hadj2 : X.oneSkeleton.Adj f₁₃.1.2 z := hw13 ▸ hadj_mkV (i := i₂)
    (by simp [z_coord, SquareComplex.flipBit_comm _ hi23])
  have hadj3 : X.oneSkeleton.Adj f₁₂.1.2 z := hw12 ▸ hadj_mkV (i := i₃) rfl
  let g₁ : { p : V × V // X.oneSkeleton.Adj p.1 p.2 } := ⟨(f₂₃.1.2, z), hadj1⟩
  let g₂ : { p : V × V // X.oneSkeleton.Adj p.1 p.2 } := ⟨(f₁₃.1.2, z), hadj2⟩
  let g₃ : { p : V × V // X.oneSkeleton.Adj p.1 p.2 } := ⟨(f₁₂.1.2, z), hadj3⟩
  obtain ⟨σ₁, hσ₁, hd₁, hs₁⟩ := subcube_square_mem he (SquareComplex.flipBit x₀ i₁) hi23
  obtain ⟨σ₂, hσ₂, hd₂, hs₂⟩ := subcube_square_mem he (SquareComplex.flipBit x₀ i₂) hi13
  obtain ⟨σ₃, hσ₃, hd₃, hs₃⟩ := subcube_square_mem he (SquareComplex.flipBit x₀ i₃) hi12
  have hf12s : f₁₂.1.1 = mkV (SquareComplex.flipBit x₀ i₁) :=
    hf12.symm.trans (congrArg Subtype.val (e.symm_apply_eq.mpr hi₁.symm).symm)
  have hf21s : f₂₁.1.1 = mkV (SquareComplex.flipBit x₀ i₂) :=
    he2s.trans (congrArg Subtype.val (e.symm_apply_eq.mpr hi₂.symm).symm)
  have hf31s : f₃₁.1.1 = mkV (SquareComplex.flipBit x₀ i₃) :=
    he3s'.trans (congrArg Subtype.val (e.symm_apply_eq.mpr hi₃.symm).symm)
  dsimp only [mkV] at hw12 hw23 hw13 hf12s hf21s hf31s
  refine ⟨g₁, g₂, g₃, ?_, ?_, ?_⟩
  · refine ⟨rfl, rfl, rfl, hf13.symm.trans hf12, σ₁, hσ₁, hd₁, hs₁.trans ?_⟩
    dsimp only [g₂, g₃, z, z_coord, toSquareComplex_opp]
    rw [hf12s, ← hw12, ← hw13]
  · refine ⟨h21.symm, rfl, rfl, hf23.symm.trans he2s.symm, σ₂, hσ₂, hd₂, hs₂.trans ?_⟩
    dsimp only [g₁, g₃, z, z_coord, toSquareComplex_opp]
    rw [SquareComplex.flipBit_comm x₀ hi12.symm, hf21s, ← hw12, ← hw23]
  · refine ⟨h31.symm, rfl, h32, he3s.trans he3s'.symm, σ₃, hσ₃, hd₃, hs₃.trans ?_⟩
    dsimp only [g₁, g₂, z, z_coord, toSquareComplex_opp]
    rw [SquareComplex.flipBit_comm x₀ hi13.symm, hf31s, ← hw13]
    have h32' : f₃₂.1.2 = ↑(e.symm (SquareComplex.flipBit (SquareComplex.flipBit x₀ i₃) i₂)) :=
      h32.symm.trans (hw23.trans
        (congrArg (fun y ↦ (e.symm y).1) (SquareComplex.flipBit_comm x₀ hi23)))
    rw [← h32']
    simp only [mkV, SquareComplex.flipBit_comm _ hi23]

/-- If `X` is locally 5-large, then every cycle of three squares meeting pairwise around a vertex
spans the remaining three faces of a $3$-cube in `X.toSquareComplex`. -/
theorem IsLocallyFiveLarge.threeSquareCyclesSpanCube_toSquareComplex {X : AbstractCubeComplex V}
    (h5 : X.IsLocallyFiveLarge) : X.toSquareComplex.ThreeSquareCyclesSpanCube :=
  threeSquareCyclesSpanCube_toSquareComplex_of_vertexLink_isFlag fun u ↦
    (isLocallyFiveLarge_iff.mp h5 u).isFlag

end SquareComplexBridge

end AbstractCubeComplex
