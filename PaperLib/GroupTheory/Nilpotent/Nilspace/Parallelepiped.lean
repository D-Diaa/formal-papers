module

public import PaperLib.GroupTheory.Nilpotent.Nilspace.Basic

import PaperLib.GroupTheory.Nilpotent.Nilspace.Simplicial
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# Injective Morphism Decomposition and Host–Kra Parallelepiped Structures

Develops the decomposition of injective discrete-cube morphisms into concatenations of at most four
strictly simpler injective morphisms (`PaperLib.DiscreteCube.Hom.exists_concat_decomp`), finite
$n$-parallelepiped structures (`PaperLib.Nilspace.Cubespace.IsNParallelepiped`,
`PaperLib.Nilspace.Cubespace.IsStrongNParallelepiped`), and infinite sequences of parallelepiped
structures (`PaperLib.Nilspace.Cubespace.ParallelepipedSeq`), proving equivalence with the nilspace
axioms (`PaperLib.Nilspace.Cubespace.isNilspace_iff_parallelepipedSeq`).

## Main definitions

* `PaperLib.DiscreteCube.Hom.ConcatDecomp2`, `PaperLib.DiscreteCube.Hom.ConcatDecomp`:
  decomposition predicates for an injective discrete-cube morphism into a concatenation of at most
  four smaller injective morphisms.
* `PaperLib.Nilspace.Cubespace.IsNParallelepiped`,
  `PaperLib.Nilspace.Cubespace.IsStrongNParallelepiped`: finite Host–Kra $n$-parallelepiped
  structures (weak and strong).
* `PaperLib.Nilspace.Cubespace.ParallelepipedSeq`,
  `PaperLib.Nilspace.Cubespace.toParallelepipedSeq`,
  `PaperLib.Nilspace.Cubespace.ParallelepipedSeq.toCubespace`,
  `PaperLib.Nilspace.Cubespace.ParallelepipedSeq.ofForallIsNParallelepiped`: infinite sequences of
  parallelepiped structures and translations to and from cubespaces.

## Main results

* `PaperLib.DiscreteCube.Hom.exists_concat_decomp`: decomposition of an injective discrete-cube
  morphism with `|J_φ| > m` into a concatenation of at most four strictly simpler injective
  morphisms.
* `PaperLib.Nilspace.Cubespace.ParallelepipedSeq.isNilspace_toCubespace`,
  `PaperLib.Nilspace.Cubespace.isNilspace_iff_parallelepipedSeq`: equivalence between nilspaces and
  infinite parallelepiped sequences.
* `PaperLib.Nilspace.Cubespace.IsNilspace.isNParallelepiped`,
  `PaperLib.Nilspace.Cubespace.isNilspace_of_forall_isNParallelepiped`,
  `PaperLib.Nilspace.Cubespace.isNilspace_iff_forall_isNParallelepiped`,
  `PaperLib.Nilspace.Cubespace.isStrongNParallelepiped_of_isStep_one`: finite $N$-parallelepiped
  equivalence and strong $N$-parallelepiped uniqueness for $1$-step nilspaces.

## References

* B. Host and B. Kra, *Parallelepipeds, nilpotent groups and Gowers norms*, Bull. Soc. Math.
  France 136 (2008), no. 3, 405–437. DOI: `10.24033/bsmf.2561`.
* O. Antolín Camarena and B. Szegedy, *Nilspaces, nilmanifolds and their morphisms*, preprint
  (2010), `arXiv:1009.3825`.
* P. Candela, *Notes on nilspaces: algebraic aspects*, Discrete Anal. (2017), Paper No. 15, 59 pp.
  DOI: `10.19086/da.2419`.
* B. Host and B. Kra, *Nilpotent Structures in Ergodic Theory*, Mathematical Surveys and
  Monographs 236, AMS, 2018. DOI: `10.1090/surv/236`.
-/

public section

namespace PaperLib.DiscreteCube

section MorphDecomp

/-- Two-piece injective morphism decomposition predicate: `φ` is the concatenation of two
adjacent injective morphisms with strictly smaller active coordinate sets. -/
@[expose] def Hom.ConcatDecomp2 {m n : ℕ} (φ : Hom (m + 1) n) : Prop :=
  ∃ (φ₁ φ₂ : Hom (m + 1) n),
    Function.Injective φ₁ ∧ Function.Injective φ₂ ∧
    φ₁.activeCoords.card < φ.activeCoords.card ∧
    φ₂.activeCoords.card < φ.activeCoords.card ∧
    Adjacent φ₁ φ₂ ∧ ⇑φ = concat φ₁ φ₂

/-- Four-piece or fewer morphism decomposition predicate: `φ` is a concatenation of at most four
injective morphisms `φ_i` with strictly smaller `activeCoords.card` and intermediate `Hom` steps. -/
@[expose] def Hom.ConcatDecomp {m n : ℕ} (φ : Hom (m + 1) n) : Prop :=
  Hom.ConcatDecomp2 φ ∨
  ∃ (φ₁ φ₂ φ₃ φ₄ : Hom (m + 1) n) (φ₁₂ φ₃₄ : Hom (m + 1) n),
    Function.Injective φ₁ ∧ Function.Injective φ₂ ∧
    Function.Injective φ₃ ∧ Function.Injective φ₄ ∧
    φ₁.activeCoords.card < φ.activeCoords.card ∧
    φ₂.activeCoords.card < φ.activeCoords.card ∧
    φ₃.activeCoords.card < φ.activeCoords.card ∧
    φ₄.activeCoords.card < φ.activeCoords.card ∧
    Adjacent φ₁ φ₂ ∧ Adjacent φ₂ φ₃ ∧ Adjacent φ₃ φ₄ ∧
    ⇑φ₁₂ = concat φ₁ φ₂ ∧ ⇑φ₃₄ = concat φ₃ φ₄ ∧
    Adjacent φ₁₂ φ₃₄ ∧ ⇑φ = concat φ₁₂ φ₃₄

/-- Helper: building a morphism on `{0, 1}^{m + 1}` by modifying output coordinates in `coordSet`
of the last input coordinate `Fin.last m`. -/
private def tweakLastCoord {m n : ℕ} (φ : Hom (m + 1) n)
    (f : Fin n → Bool → Bool) (hf : ∀ j ∉ φ.coordSet (Fin.last m), ∀ b, f j b = b)
    (hfMorph : ∀ j ∈ φ.coordSet (Fin.last m),
      (∃ b : Bool, ∀ v : Fin (m + 1) → Bool, f j (φ v j) = b) ∨
      ∃ k : Bool, ∀ v : Fin (m + 1) → Bool, f j (φ v j) = (v (Fin.last m) ^^ k)) :
    Hom (m + 1) n where
  toFun v j := f j (φ v j)
  isMorph' := isMorph_iff.mpr fun j ↦ by
    by_cases hj : j ∈ φ.coordSet (Fin.last m)
    · rcases hfMorph j hj with ⟨b, hb⟩ | ⟨k, hk⟩
      · exact Or.inl ⟨b, hb⟩
      · exact Or.inr ⟨Fin.last m, k, hk⟩
    · have hfn : ∀ v, f j (φ v j) = φ v j := fun v ↦ hf j hj (φ v j)
      simpa only [hfn] using φ.coord_char j

private lemma tweakLastCoord_apply {m n : ℕ} (φ : Hom (m + 1) n)
    (f : Fin n → Bool → Bool) (hf : ∀ j ∉ φ.coordSet (Fin.last m), ∀ b, f j b = b)
    (hfMorph : ∀ j ∈ φ.coordSet (Fin.last m),
      (∃ b : Bool, ∀ v : Fin (m + 1) → Bool, f j (φ v j) = b) ∨
      ∃ k : Bool, ∀ v : Fin (m + 1) → Bool, f j (φ v j) = (v (Fin.last m) ^^ k))
    (v : Fin (m + 1) → Bool) (j : Fin n) :
    tweakLastCoord φ f hf hfMorph v j = f j (φ v j) := rfl

/-- Decomposition of an injective discrete-cube morphism with `|J_φ| > m` into a concatenation of
at most four injective morphisms of strictly smaller `|J|`. -/
theorem Hom.exists_concat_decomp {m n : ℕ} (φ : Hom m n)
    (hinj : Function.Injective φ) (hgt : m < φ.activeCoords.card) :
    ∃ (m' : ℕ) (hm : m = m' + 1) (θ : CubeEquiv (m' + 1)),
      ((hm ▸ φ).comp θ.toHom).ConcatDecomp := by
  classical
  have hne := φ.injective_iff.mp hinj
  have hcard_ge : ∃ i₀ : Fin m, 2 ≤ (φ.coordSet i₀).card := by
    by_contra hall
    push Not at hall
    have hle : φ.activeCoords.card ≤ m := by
      rw [← φ.sum_card_coordSet_eq]
      calc ∑ i : Fin m, (φ.coordSet i).card
          ≤ ∑ _ : Fin m, 1 := Finset.sum_le_sum fun i _ ↦ Nat.lt_succ_iff.mp (hall i)
        _ = m := by simp
    omega
  obtain ⟨i₀, hi₀⟩ := hcard_ge
  obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos i₀).ne'
  subst hm'
  let θ : CubeEquiv (m' + 1) := CubeEquiv.perm (Equiv.swap i₀ (Fin.last m'))
  let ψ : Hom (m' + 1) n := φ.comp θ.toHom
  have hψinj : Function.Injective ψ := hinj.comp θ.toEquiv.injective
  have hψ_last : 2 ≤ (ψ.coordSet (Fin.last m')).card := by
    have hθθ : ∀ v : Fin (m' + 1) → Bool, θ (θ v) = v := fun v ↦ funext fun r ↦ by
      simp [θ, CubeEquiv.perm_apply]
    have hθ_last : ∀ v : Fin (m' + 1) → Bool, θ v (Fin.last m') = v i₀ := fun v ↦ by
      simp [θ, CubeEquiv.perm_apply]
    have hθ_i₀ : ∀ v : Fin (m' + 1) → Bool, θ v i₀ = v (Fin.last m') := fun v ↦ by
      simp [θ, CubeEquiv.perm_apply]
    have hcard_eq : ψ.coordSet (Fin.last m') = φ.coordSet i₀ := by
      ext j
      simp only [Hom.mem_coordSet_iff_exists_xor]
      constructor
      · rintro ⟨k, hk⟩
        refine ⟨k, fun v ↦ ?_⟩
        have hv := hk (θ v)
        change φ (θ (θ v)) j = (θ v (Fin.last m') ^^ k) at hv
        rwa [hθθ, hθ_last] at hv
      · rintro ⟨k, hk⟩
        refine ⟨k, fun v ↦ ?_⟩
        change φ (θ v) j = (v (Fin.last m') ^^ k)
        rw [hk (θ v), hθ_i₀]
    rwa [hcard_eq]
  have hxor : ∀ j ∈ ψ.coordSet (Fin.last m'), ∃ k : Bool, ∀ v, ψ v j = (v (Fin.last m') ^^ k) :=
    fun j hj ↦ (ψ.mem_coordSet_iff_exists_xor).mp hj
  let pol (j : Fin n) : Bool := ψ (zero (m' + 1)) j
  have hpol_spec : ∀ j ∈ ψ.coordSet (Fin.last m'), ∀ v, ψ v j = (v (Fin.last m') ^^ pol j) := by
    intro j hj v
    obtain ⟨k, hk⟩ := hxor j hj
    have h0 : pol j = k := by
      have h := hk (zero (m' + 1))
      simp only [zero_apply, Bool.false_xor] at h
      exact h
    rw [hk v, ← h0]
  have hcoord_other : ∀ {j : Fin n}, j ∉ ψ.coordSet (Fin.last m') →
      ∀ v : Fin (m' + 1) → Bool,
        ψ (Fin.snoc (Fin.init v) true) j = ψ (Fin.snoc (Fin.init v) false) j := by
    intro j hj v
    rcases ψ.coord_char j with ⟨b, hb⟩ | ⟨i, k, hk⟩
    · rw [hb, hb]
    · have hine : i ≠ Fin.last m' := fun h ↦ by
        subst h
        exact hj ((ψ.mem_coordSet_iff_exists_xor).mpr ⟨k, hk⟩)
      obtain ⟨r, rfl⟩ := Fin.exists_castSucc_eq.mpr hine
      rw [hk, hk, Fin.snoc_castSucc, Fin.snoc_castSucc]
  refine ⟨m', rfl, θ, ?_⟩
  change ψ.ConcatDecomp
  by_cases hboth : (∃ j₁ ∈ ψ.coordSet (Fin.last m'), pol j₁ = false) ∧
      (∃ j₂ ∈ ψ.coordSet (Fin.last m'), pol j₂ = true)
  · obtain ⟨⟨j₁, hj₁, hp₁⟩, ⟨j₂, hj₂, hp₂⟩⟩ := hboth
    let ψ₁ : Hom (m' + 1) n := tweakLastCoord ψ
      (fun j b ↦ if j ∈ ψ.coordSet (Fin.last m') ∧ pol j = false then false else b)
      (fun j hj b ↦ ite_eq_right fun h ↦ absurd h.1 hj)
      (fun j hj ↦ by
        by_cases h : j ∈ ψ.coordSet (Fin.last m') ∧ pol j = false
        · exact Or.inl ⟨false, fun _ ↦ ite_eq_left h⟩
        · exact Or.inr ⟨pol j, fun v ↦ (ite_eq_right fun hc ↦ absurd hc h).trans
            (hpol_spec j hj v)⟩)
    let ψ₂ : Hom (m' + 1) n := tweakLastCoord ψ
      (fun j b ↦ if j ∈ ψ.coordSet (Fin.last m') ∧ pol j = true then false else b)
      (fun j hj b ↦ ite_eq_right fun h ↦ absurd h.1 hj)
      (fun j hj ↦ by
        by_cases h : j ∈ ψ.coordSet (Fin.last m') ∧ pol j = true
        · exact Or.inl ⟨false, fun _ ↦ ite_eq_left h⟩
        · exact Or.inr ⟨pol j, fun v ↦ (ite_eq_right fun hc ↦ absurd hc h).trans
            (hpol_spec j hj v)⟩)
    have hψ₁_inj : Function.Injective ψ₁ := (ψ₁.injective_iff).mpr fun i ↦ by
      by_cases hi : i = Fin.last m'
      · subst hi
        refine ⟨j₂, (ψ₁.mem_coordSet_iff).mpr ?_⟩
        dsimp only [ψ₁]; rw [tweakLastCoord_apply, tweakLastCoord_apply]
        have hno : ¬(j₂ ∈ ψ.coordSet (Fin.last m') ∧ pol j₂ = false) :=
          fun h ↦ by rw [hp₂] at h; cases h.2
        rw [ite_eq_right fun h ↦ absurd h hno, ite_eq_right fun h ↦ absurd h hno]
        exact (ψ.mem_coordSet_iff).mp hj₂
      · obtain ⟨j, hj⟩ := (ψ.injective_iff.mp hψinj) i
        have hnot : j ∉ ψ.coordSet (Fin.last m') :=
          Finset.disjoint_left.mp (ψ.disjoint_coordSet hi) hj
        refine ⟨j, (ψ₁.mem_coordSet_iff).mpr ?_⟩
        dsimp only [ψ₁]; rw [tweakLastCoord_apply, tweakLastCoord_apply]
        have hno : ¬(j ∈ ψ.coordSet (Fin.last m') ∧ pol j = false) := fun h ↦ hnot h.1
        rw [ite_eq_right fun h ↦ absurd h hno, ite_eq_right fun h ↦ absurd h hno]
        exact (ψ.mem_coordSet_iff).mp hj
    have hψ₂_inj : Function.Injective ψ₂ := (ψ₂.injective_iff).mpr fun i ↦ by
      by_cases hi : i = Fin.last m'
      · subst hi
        refine ⟨j₁, (ψ₂.mem_coordSet_iff).mpr ?_⟩
        dsimp only [ψ₂]; rw [tweakLastCoord_apply, tweakLastCoord_apply]
        have hno : ¬(j₁ ∈ ψ.coordSet (Fin.last m') ∧ pol j₁ = true) :=
          fun h ↦ by rw [hp₁] at h; cases h.2
        rw [ite_eq_right fun h ↦ absurd h hno, ite_eq_right fun h ↦ absurd h hno]
        exact (ψ.mem_coordSet_iff).mp hj₁
      · obtain ⟨j, hj⟩ := (ψ.injective_iff.mp hψinj) i
        have hnot : j ∉ ψ.coordSet (Fin.last m') :=
          Finset.disjoint_left.mp (ψ.disjoint_coordSet hi) hj
        refine ⟨j, (ψ₂.mem_coordSet_iff).mpr ?_⟩
        dsimp only [ψ₂]; rw [tweakLastCoord_apply, tweakLastCoord_apply]
        have hno : ¬(j ∈ ψ.coordSet (Fin.last m') ∧ pol j = true) := fun h ↦ hnot h.1
        rw [ite_eq_right fun h ↦ absurd h hno, ite_eq_right fun h ↦ absurd h hno]
        exact (ψ.mem_coordSet_iff).mp hj
    have hψ₁_lt : ψ₁.activeCoords.card < ψ.activeCoords.card := by
      refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr
        ⟨j₁, (ψ.mem_activeCoords_iff).mpr ⟨Fin.last m', hj₁⟩, fun hm ↦ by
          obtain ⟨i, hi⟩ := (ψ₁.mem_activeCoords_iff).mp hm
          rw [ψ₁.mem_coordSet_iff] at hi
          dsimp only [ψ₁] at hi; rw [tweakLastCoord_apply, tweakLastCoord_apply] at hi
          have hyes : j₁ ∈ ψ.coordSet (Fin.last m') ∧ pol j₁ = false := ⟨hj₁, hp₁⟩
          rw [ite_eq_left hyes, ite_eq_left hyes] at hi
          exact hi rfl⟩)
      intro j hj
      obtain ⟨i, hi⟩ := (ψ₁.mem_activeCoords_iff).mp hj
      rw [ψ₁.mem_coordSet_iff] at hi
      dsimp only [ψ₁] at hi; rw [tweakLastCoord_apply, tweakLastCoord_apply] at hi
      by_cases hmem : j ∈ ψ.coordSet (Fin.last m') ∧ pol j = false
      · rw [ite_eq_left hmem, ite_eq_left hmem] at hi
        exact absurd rfl hi
      · rw [ite_eq_right fun h ↦ absurd h hmem, ite_eq_right fun h ↦ absurd h hmem] at hi
        exact (ψ.mem_activeCoords_iff).mpr ⟨i, (ψ.mem_coordSet_iff).mpr hi⟩
    have hψ₂_lt : ψ₂.activeCoords.card < ψ.activeCoords.card := by
      refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr
        ⟨j₂, (ψ.mem_activeCoords_iff).mpr ⟨Fin.last m', hj₂⟩, fun hm ↦ by
          obtain ⟨i, hi⟩ := (ψ₂.mem_activeCoords_iff).mp hm
          rw [ψ₂.mem_coordSet_iff] at hi
          dsimp only [ψ₂] at hi; rw [tweakLastCoord_apply, tweakLastCoord_apply] at hi
          have hyes : j₂ ∈ ψ.coordSet (Fin.last m') ∧ pol j₂ = true := ⟨hj₂, hp₂⟩
          rw [ite_eq_left hyes, ite_eq_left hyes] at hi
          exact hi rfl⟩)
      intro j hj
      obtain ⟨i, hi⟩ := (ψ₂.mem_activeCoords_iff).mp hj
      rw [ψ₂.mem_coordSet_iff] at hi
      dsimp only [ψ₂] at hi; rw [tweakLastCoord_apply, tweakLastCoord_apply] at hi
      by_cases hmem : j ∈ ψ.coordSet (Fin.last m') ∧ pol j = true
      · rw [ite_eq_left hmem, ite_eq_left hmem] at hi
        exact absurd rfl hi
      · rw [ite_eq_right fun h ↦ absurd h hmem, ite_eq_right fun h ↦ absurd h hmem] at hi
        exact (ψ.mem_activeCoords_iff).mpr ⟨i, (ψ.mem_coordSet_iff).mpr hi⟩
    have hadj : Adjacent ψ₁ ψ₂ := by
      rw [adjacent_iff]
      ext v j
      dsimp only [slice_apply, ψ₁, ψ₂]
      rw [tweakLastCoord_apply, tweakLastCoord_apply]
      by_cases hj : j ∈ ψ.coordSet (Fin.last m')
      · cases hp : pol j
        · simp only [hj, Bool.false_eq_true, and_self, and_false, ↓reduceIte,
            hpol_spec j hj, Fin.snoc_last, hp, Bool.false_xor]
        · simp only [hj, Bool.true_eq_false, and_self, and_false, ↓reduceIte,
            hpol_spec j hj, Fin.snoc_last, hp, Bool.true_xor, Bool.not_true]
      · have hn1 : ¬(j ∈ ψ.coordSet (Fin.last m') ∧ pol j = false) := fun h ↦ hj h.1
        have hn2 : ¬(j ∈ ψ.coordSet (Fin.last m') ∧ pol j = true) := fun h ↦ hj h.1
        rw [ite_eq_right fun h ↦ absurd h hn1, ite_eq_right fun h ↦ absurd h hn2]
        simpa only [Fin.init_snoc] using hcoord_other hj (Fin.snoc v false)
    have hcat : ⇑ψ = concat ψ₁ ψ₂ := by
      ext v j
      rw [concat_def]
      dsimp only [slice_apply, ψ₁, ψ₂]
      cases hv : v (Fin.last m') with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, tweakLastCoord_apply]
        have hv' : Fin.snoc (Fin.init v) false = v := by
          rw [← hv]; exact Fin.snoc_init_self v
        rw [hv']
        by_cases hj : j ∈ ψ.coordSet (Fin.last m')
        · cases hp : pol j
          · simp [hj, hpol_spec j hj v, hv, hp]
          · simp [hj]
        · have hn : ¬(j ∈ ψ.coordSet (Fin.last m') ∧ pol j = false) := fun h ↦ hj h.1
          rw [ite_eq_right fun h ↦ absurd h hn]
      | true =>
        simp only [↓reduceIte, tweakLastCoord_apply]
        have hv' : Fin.snoc (Fin.init v) true = v := by
          rw [← hv]; exact Fin.snoc_init_self v
        rw [hv']
        by_cases hj : j ∈ ψ.coordSet (Fin.last m')
        · cases hp : pol j
          · simp [hj]
          · simp [hj, hpol_spec j hj v, hv, hp]
        · have hn : ¬(j ∈ ψ.coordSet (Fin.last m') ∧ pol j = true) := fun h ↦ hj h.1
          rw [ite_eq_right fun h ↦ absurd h hn]
    exact Or.inl ⟨ψ₁, ψ₂, hψ₁_inj, hψ₂_inj, hψ₁_lt, hψ₂_lt, hadj, hcat⟩
  · obtain ⟨j₀, hj₀⟩ := (ψ.injective_iff.mp hψinj) (Fin.last m')
    let c : Bool := pol j₀
    have hpol_const : ∀ j ∈ ψ.coordSet (Fin.last m'), pol j = c := by
      intro j hj
      by_contra hne
      apply hboth
      cases hc : c <;> cases hp : pol j
      · exact absurd (hp.trans hc.symm) hne
      · exact ⟨⟨j₀, hj₀, hc⟩, ⟨j, hj, hp⟩⟩
      · exact ⟨⟨j, hj, hp⟩, ⟨j₀, hj₀, hc⟩⟩
      · exact absurd (hp.trans hc.symm) hne
    have hex_other : ∃ j₁ ∈ ψ.coordSet (Fin.last m'), j₁ ≠ j₀ := by
      have hcard1 : 1 < (ψ.coordSet (Fin.last m')).card := by omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard1
      by_cases ha0 : a = j₀
      · exact ⟨b, hb, fun h ↦ hab (ha0.trans h.symm)⟩
      · exact ⟨a, ha, ha0⟩
    obtain ⟨j₁, hj₁, hj₁_ne⟩ := hex_other
    let φ₁ : Hom (m' + 1) n := tweakLastCoord ψ
      (fun j b ↦ if j = j₀ then c else b)
      (fun j hj b ↦ ite_eq_right fun (h : j = j₀) ↦ absurd (h ▸ hj₀) hj)
      (fun j hj ↦ by
        by_cases h : j = j₀
        · exact Or.inl ⟨c, fun _ ↦ ite_eq_left h⟩
        · exact Or.inr ⟨pol j, fun v ↦ (ite_eq_right fun hc ↦ h hc).trans (hpol_spec j hj v)⟩)
    let φ₂ : Hom (m' + 1) n := tweakLastCoord ψ
      (fun j b ↦ if j ∈ ψ.coordSet (Fin.last m') ∧ j ≠ j₀ then c else b)
      (fun j hj b ↦ ite_eq_right fun h ↦ absurd h.1 hj)
      (fun j hj ↦ by
        by_cases h : j ∈ ψ.coordSet (Fin.last m') ∧ j ≠ j₀
        · exact Or.inl ⟨c, fun _ ↦ ite_eq_left h⟩
        · exact Or.inr ⟨pol j, fun v ↦ (ite_eq_right fun hc ↦ absurd hc h).trans
            (hpol_spec j hj v)⟩)
    let φ₃a : Hom (m' + 1) n := tweakLastCoord ψ
      (fun j b ↦ if j = j₀ then c else if j ∈ ψ.coordSet (Fin.last m') then !b else b)
      (fun j hj b ↦ by
        rw [ite_eq_right fun (h : j = j₀) ↦ absurd (h ▸ hj₀) hj,
          ite_eq_right fun h ↦ absurd h hj])
      (fun j hj ↦ by
        by_cases h1 : j = j₀
        · exact Or.inl ⟨c, fun _ ↦ ite_eq_left h1⟩
        · refine Or.inr ⟨!pol j, fun v ↦ ?_⟩
          rw [ite_eq_right fun hc ↦ h1 hc, ite_eq_left hj, hpol_spec j hj v]
          cases v (Fin.last m') <;> cases pol j <;> rfl)
    let φ₄ : Hom (m' + 1) n := tweakLastCoord ψ
      (fun j b ↦ if j = j₀ then !c else b)
      (fun j hj b ↦ ite_eq_right fun (h : j = j₀) ↦ absurd (h ▸ hj₀) hj)
      (fun j hj ↦ by
        by_cases h : j = j₀
        · exact Or.inl ⟨!c, fun _ ↦ ite_eq_left h⟩
        · exact Or.inr ⟨pol j, fun v ↦ (ite_eq_right fun hc ↦ h hc).trans (hpol_spec j hj v)⟩)
    have hφ₁_inj : Function.Injective φ₁ := (φ₁.injective_iff).mpr fun i ↦ by
      by_cases hi : i = Fin.last m'
      · subst hi
        refine ⟨j₁, (φ₁.mem_coordSet_iff).mpr ?_⟩
        dsimp only [φ₁]; rw [tweakLastCoord_apply, tweakLastCoord_apply,
          ite_eq_right fun h ↦ hj₁_ne h, ite_eq_right fun h ↦ hj₁_ne h]
        exact (ψ.mem_coordSet_iff).mp hj₁
      · obtain ⟨j, hj⟩ := (ψ.injective_iff.mp hψinj) i
        have hnot0 : j ≠ j₀ := fun h ↦ Finset.disjoint_left.mp (ψ.disjoint_coordSet hi) hj (h ▸ hj₀)
        refine ⟨j, (φ₁.mem_coordSet_iff).mpr ?_⟩
        dsimp only [φ₁]; rw [tweakLastCoord_apply, tweakLastCoord_apply,
          ite_eq_right fun h ↦ hnot0 h, ite_eq_right fun h ↦ hnot0 h]
        exact (ψ.mem_coordSet_iff).mp hj
    have hφ₃a_inj : Function.Injective φ₃a := (φ₃a.injective_iff).mpr fun i ↦ by
      by_cases hi : i = Fin.last m'
      · subst hi
        refine ⟨j₁, (φ₃a.mem_coordSet_iff).mpr ?_⟩
        dsimp only [φ₃a]; rw [tweakLastCoord_apply, tweakLastCoord_apply,
          ite_eq_right fun h ↦ hj₁_ne h, ite_eq_right fun h ↦ hj₁_ne h,
          ite_eq_left hj₁, ite_eq_left hj₁]
        exact fun h ↦ (ψ.mem_coordSet_iff).mp hj₁ (Bool.not_inj h)
      · obtain ⟨j, hj⟩ := (ψ.injective_iff.mp hψinj) i
        have hnot0 : j ≠ j₀ := fun h ↦ Finset.disjoint_left.mp (ψ.disjoint_coordSet hi) hj (h ▸ hj₀)
        have hnot : j ∉ ψ.coordSet (Fin.last m') :=
          Finset.disjoint_left.mp (ψ.disjoint_coordSet hi) hj
        refine ⟨j, (φ₃a.mem_coordSet_iff).mpr ?_⟩
        dsimp only [φ₃a]; rw [tweakLastCoord_apply, tweakLastCoord_apply,
          ite_eq_right fun h ↦ hnot0 h, ite_eq_right fun h ↦ hnot0 h,
          ite_eq_right fun h ↦ hnot h, ite_eq_right fun h ↦ hnot h]
        exact (ψ.mem_coordSet_iff).mp hj
    have hφ₂_inj : Function.Injective φ₂ := (φ₂.injective_iff).mpr fun i ↦ by
      by_cases hi : i = Fin.last m'
      · subst hi
        refine ⟨j₀, (φ₂.mem_coordSet_iff).mpr ?_⟩
        dsimp only [φ₂]; rw [tweakLastCoord_apply, tweakLastCoord_apply]
        have hno : ¬(j₀ ∈ ψ.coordSet (Fin.last m') ∧ j₀ ≠ j₀) := fun h ↦ h.2 rfl
        rw [ite_eq_right fun h ↦ absurd h hno, ite_eq_right fun h ↦ absurd h hno]
        exact (ψ.mem_coordSet_iff).mp hj₀
      · obtain ⟨j, hj⟩ := (ψ.injective_iff.mp hψinj) i
        have hnot : j ∉ ψ.coordSet (Fin.last m') :=
          Finset.disjoint_left.mp (ψ.disjoint_coordSet hi) hj
        refine ⟨j, (φ₂.mem_coordSet_iff).mpr ?_⟩
        dsimp only [φ₂]; rw [tweakLastCoord_apply, tweakLastCoord_apply]
        have hno : ¬(j ∈ ψ.coordSet (Fin.last m') ∧ j ≠ j₀) := fun h ↦ hnot h.1
        rw [ite_eq_right fun h ↦ absurd h hno, ite_eq_right fun h ↦ absurd h hno]
        exact (ψ.mem_coordSet_iff).mp hj
    have hφ₄_inj : Function.Injective φ₄ := (φ₄.injective_iff).mpr fun i ↦ by
      by_cases hi : i = Fin.last m'
      · subst hi
        refine ⟨j₁, (φ₄.mem_coordSet_iff).mpr ?_⟩
        dsimp only [φ₄]; rw [tweakLastCoord_apply, tweakLastCoord_apply,
          ite_eq_right fun h ↦ hj₁_ne h, ite_eq_right fun h ↦ hj₁_ne h]
        exact (ψ.mem_coordSet_iff).mp hj₁
      · obtain ⟨j, hj⟩ := (ψ.injective_iff.mp hψinj) i
        have hnot0 : j ≠ j₀ := fun h ↦ Finset.disjoint_left.mp (ψ.disjoint_coordSet hi) hj (h ▸ hj₀)
        refine ⟨j, (φ₄.mem_coordSet_iff).mpr ?_⟩
        dsimp only [φ₄]; rw [tweakLastCoord_apply, tweakLastCoord_apply,
          ite_eq_right fun h ↦ hnot0 h, ite_eq_right fun h ↦ hnot0 h]
        exact (ψ.mem_coordSet_iff).mp hj
    have hφ₁_lt : φ₁.activeCoords.card < ψ.activeCoords.card := by
      refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr
        ⟨j₀, (ψ.mem_activeCoords_iff).mpr ⟨Fin.last m', hj₀⟩, fun hm ↦ by
          obtain ⟨i, hi⟩ := (φ₁.mem_activeCoords_iff).mp hm
          rw [φ₁.mem_coordSet_iff] at hi
          dsimp only [φ₁] at hi; rw [tweakLastCoord_apply, tweakLastCoord_apply,
            ite_eq_left rfl, ite_eq_left rfl] at hi
          exact hi rfl⟩)
      intro j hj
      obtain ⟨i, hi⟩ := (φ₁.mem_activeCoords_iff).mp hj
      rw [φ₁.mem_coordSet_iff] at hi
      dsimp only [φ₁] at hi; rw [tweakLastCoord_apply, tweakLastCoord_apply] at hi
      by_cases hj0 : j = j₀
      · rw [ite_eq_left hj0, ite_eq_left hj0] at hi; exact absurd rfl hi
      · rw [ite_eq_right fun h ↦ hj0 h, ite_eq_right fun h ↦ hj0 h] at hi
        exact (ψ.mem_activeCoords_iff).mpr ⟨i, (ψ.mem_coordSet_iff).mpr hi⟩
    have hφ₃a_lt : φ₃a.activeCoords.card < ψ.activeCoords.card := by
      refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr
        ⟨j₀, (ψ.mem_activeCoords_iff).mpr ⟨Fin.last m', hj₀⟩, fun hm ↦ by
          obtain ⟨i, hi⟩ := (φ₃a.mem_activeCoords_iff).mp hm
          rw [φ₃a.mem_coordSet_iff] at hi
          dsimp only [φ₃a] at hi; rw [tweakLastCoord_apply, tweakLastCoord_apply,
            ite_eq_left rfl, ite_eq_left rfl] at hi
          exact hi rfl⟩)
      intro j hj
      obtain ⟨i, hi⟩ := (φ₃a.mem_activeCoords_iff).mp hj
      rw [φ₃a.mem_coordSet_iff] at hi
      dsimp only [φ₃a] at hi; rw [tweakLastCoord_apply, tweakLastCoord_apply] at hi
      by_cases hj0 : j = j₀
      · rw [ite_eq_left hj0, ite_eq_left hj0] at hi; exact absurd rfl hi
      · by_cases hjm : j ∈ ψ.coordSet (Fin.last m')
        · exact (ψ.mem_activeCoords_iff).mpr ⟨Fin.last m', hjm⟩
        · rw [ite_eq_right fun h ↦ hj0 h, ite_eq_right fun h ↦ hj0 h,
            ite_eq_right fun h ↦ hjm h, ite_eq_right fun h ↦ hjm h] at hi
          exact (ψ.mem_activeCoords_iff).mpr ⟨i, (ψ.mem_coordSet_iff).mpr hi⟩
    have hφ₂_lt : φ₂.activeCoords.card < ψ.activeCoords.card := by
      refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr
        ⟨j₁, (ψ.mem_activeCoords_iff).mpr ⟨Fin.last m', hj₁⟩, fun hm ↦ by
          obtain ⟨i, hi⟩ := (φ₂.mem_activeCoords_iff).mp hm
          rw [φ₂.mem_coordSet_iff] at hi
          dsimp only [φ₂] at hi; rw [tweakLastCoord_apply, tweakLastCoord_apply] at hi
          have hy : j₁ ∈ ψ.coordSet (Fin.last m') ∧ j₁ ≠ j₀ := ⟨hj₁, hj₁_ne⟩
          rw [ite_eq_left hy, ite_eq_left hy] at hi
          exact hi rfl⟩)
      intro j hj
      obtain ⟨i, hi⟩ := (φ₂.mem_activeCoords_iff).mp hj
      rw [φ₂.mem_coordSet_iff] at hi
      dsimp only [φ₂] at hi; rw [tweakLastCoord_apply, tweakLastCoord_apply] at hi
      by_cases hcond : j ∈ ψ.coordSet (Fin.last m') ∧ j ≠ j₀
      · rw [ite_eq_left hcond, ite_eq_left hcond] at hi; exact absurd rfl hi
      · rw [ite_eq_right fun h ↦ absurd h hcond, ite_eq_right fun h ↦ absurd h hcond] at hi
        exact (ψ.mem_activeCoords_iff).mpr ⟨i, (ψ.mem_coordSet_iff).mpr hi⟩
    have hφ₄_lt : φ₄.activeCoords.card < ψ.activeCoords.card := by
      refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr
        ⟨j₀, (ψ.mem_activeCoords_iff).mpr ⟨Fin.last m', hj₀⟩, fun hm ↦ by
          obtain ⟨i, hi⟩ := (φ₄.mem_activeCoords_iff).mp hm
          rw [φ₄.mem_coordSet_iff] at hi
          dsimp only [φ₄] at hi; rw [tweakLastCoord_apply, tweakLastCoord_apply,
            ite_eq_left rfl, ite_eq_left rfl] at hi
          exact hi rfl⟩)
      intro j hj
      obtain ⟨i, hi⟩ := (φ₄.mem_activeCoords_iff).mp hj
      rw [φ₄.mem_coordSet_iff] at hi
      dsimp only [φ₄] at hi; rw [tweakLastCoord_apply, tweakLastCoord_apply] at hi
      by_cases hj0 : j = j₀
      · rw [ite_eq_left hj0, ite_eq_left hj0] at hi; exact absurd rfl hi
      · rw [ite_eq_right fun h ↦ hj0 h, ite_eq_right fun h ↦ hj0 h] at hi
        exact (ψ.mem_activeCoords_iff).mpr ⟨i, (ψ.mem_coordSet_iff).mpr hi⟩
    let φ₁₂ : Hom (m' + 1) n := tweakLastCoord ψ
      (fun j b ↦ if j ∈ ψ.coordSet (Fin.last m') then c else b)
      (fun j hj b ↦ ite_eq_right fun h ↦ hj h)
      (fun j hj ↦ Or.inl ⟨c, fun _ ↦ ite_eq_left hj⟩)
    have hadj₁ : Adjacent φ₁ φ₃a := by
      rw [adjacent_iff]; ext v j
      dsimp only [slice_apply, φ₁, φ₃a]
      rw [tweakLastCoord_apply, tweakLastCoord_apply]
      by_cases hj0 : j = j₀
      · rw [ite_eq_left hj0, ite_eq_left hj0]
      · by_cases hjm : j ∈ ψ.coordSet (Fin.last m')
        · rw [ite_eq_right fun h ↦ hj0 h, ite_eq_right fun h ↦ hj0 h,
            ite_eq_left hjm, hpol_spec j hjm (Fin.snoc v true), hpol_spec j hjm (Fin.snoc v false),
            Fin.snoc_last, Fin.snoc_last, hpol_const j hjm]
          cases c <;> rfl
        · rw [ite_eq_right fun h ↦ hj0 h, ite_eq_right fun h ↦ hj0 h,
            ite_eq_right fun h ↦ hjm h]
          simpa only [Fin.init_snoc] using hcoord_other hjm (Fin.snoc v false)
    have hadj₂ : Adjacent φ₃a φ₂ := by
      rw [adjacent_iff]; ext v j
      dsimp only [slice_apply, φ₃a, φ₂]
      rw [tweakLastCoord_apply, tweakLastCoord_apply]
      by_cases hj0 : j = j₀
      · have hno : ¬(j ∈ ψ.coordSet (Fin.last m') ∧ j ≠ j₀) := fun h ↦ h.2 hj0
        rw [ite_eq_left hj0, ite_eq_right fun h ↦ absurd h hno,
          hj0, hpol_spec j₀ hj₀, Fin.snoc_last]
        simp [c]
      · by_cases hjm : j ∈ ψ.coordSet (Fin.last m')
        · have hy : j ∈ ψ.coordSet (Fin.last m') ∧ j ≠ j₀ := ⟨hjm, hj0⟩
          rw [ite_eq_right fun h ↦ hj0 h, ite_eq_left hjm,
            ite_eq_left hy, hpol_spec j hjm, Fin.snoc_last, hpol_const j hjm]
          cases c <;> rfl
        · have hno : ¬(j ∈ ψ.coordSet (Fin.last m') ∧ j ≠ j₀) := fun h ↦ hjm h.1
          rw [ite_eq_right fun h ↦ hj0 h, ite_eq_right fun h ↦ hjm h,
            ite_eq_right fun h ↦ absurd h hno]
          simpa only [Fin.init_snoc] using hcoord_other hjm (Fin.snoc v false)
    have hadj₃ : Adjacent φ₂ φ₄ := by
      rw [adjacent_iff]; ext v j
      dsimp only [slice_apply, φ₂, φ₄]
      rw [tweakLastCoord_apply, tweakLastCoord_apply]
      by_cases hj0 : j = j₀
      · have hno : ¬(j ∈ ψ.coordSet (Fin.last m') ∧ j ≠ j₀) := fun h ↦ h.2 hj0
        rw [ite_eq_right fun h ↦ absurd h hno, ite_eq_left hj0,
          hj0, hpol_spec j₀ hj₀, Fin.snoc_last]
        change (true ^^ c) = !c
        cases c <;> rfl
      · by_cases hjm : j ∈ ψ.coordSet (Fin.last m')
        · have hy : j ∈ ψ.coordSet (Fin.last m') ∧ j ≠ j₀ := ⟨hjm, hj0⟩
          rw [ite_eq_left hy, ite_eq_right fun h ↦ hj0 h,
            hpol_spec j hjm, Fin.snoc_last, hpol_const j hjm]
          cases c <;> rfl
        · have hno : ¬(j ∈ ψ.coordSet (Fin.last m') ∧ j ≠ j₀) := fun h ↦ hjm h.1
          rw [ite_eq_right fun h ↦ absurd h hno, ite_eq_right fun h ↦ hj0 h]
          simpa only [Fin.init_snoc] using hcoord_other hjm (Fin.snoc v false)
    have hcat₁₂ : ⇑φ₁₂ = concat φ₁ φ₃a := by
      ext v j
      rw [concat_def]
      dsimp only [slice_apply, φ₁₂, φ₁, φ₃a]
      cases hv : v (Fin.last m') with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, tweakLastCoord_apply]
        have hv' : Fin.snoc (Fin.init v) false = v := by
          rw [← hv]; exact Fin.snoc_init_self v
        rw [hv']
        by_cases hj0 : j = j₀
        · rw [ite_eq_left (hj0 ▸ hj₀), ite_eq_left hj0]
        · by_cases hjm : j ∈ ψ.coordSet (Fin.last m')
          · rw [ite_eq_left hjm, ite_eq_right fun h ↦ hj0 h,
              hpol_spec j hjm v, hv, hpol_const j hjm]
            simp
          · rw [ite_eq_right fun h ↦ hjm h, ite_eq_right fun h ↦ hj0 h]
      | true =>
        simp only [↓reduceIte, tweakLastCoord_apply]
        have hv' : Fin.snoc (Fin.init v) true = v := by
          rw [← hv]; exact Fin.snoc_init_self v
        rw [hv']
        by_cases hj0 : j = j₀
        · rw [ite_eq_left (hj0 ▸ hj₀), ite_eq_left hj0]
        · by_cases hjm : j ∈ ψ.coordSet (Fin.last m')
          · rw [ite_eq_left hjm, ite_eq_right fun h ↦ hj0 h,
              ite_eq_left hjm, hpol_spec j hjm v, hv, hpol_const j hjm]
            cases c <;> rfl
          · rw [ite_eq_right fun h ↦ hjm h, ite_eq_right fun h ↦ hj0 h,
              ite_eq_right fun h ↦ hjm h]
    have hcat₃₄ : ⇑ψ = concat φ₂ φ₄ := by
      ext v j
      rw [concat_def]
      dsimp only [slice_apply, φ₂, φ₄]
      cases hv : v (Fin.last m') with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, tweakLastCoord_apply]
        have hv' : Fin.snoc (Fin.init v) false = v := by
          rw [← hv]; exact Fin.snoc_init_self v
        rw [hv']
        by_cases hj0 : j = j₀
        · have hno : ¬(j ∈ ψ.coordSet (Fin.last m') ∧ j ≠ j₀) := fun h ↦ h.2 hj0
          rw [ite_eq_right fun h ↦ absurd h hno]
        · by_cases hjm : j ∈ ψ.coordSet (Fin.last m')
          · have hy : j ∈ ψ.coordSet (Fin.last m') ∧ j ≠ j₀ := ⟨hjm, hj0⟩
            rw [ite_eq_left hy, hpol_spec j hjm v, hv, hpol_const j hjm]
            simp
          · have hno : ¬(j ∈ ψ.coordSet (Fin.last m') ∧ j ≠ j₀) := fun h ↦ hjm h.1
            rw [ite_eq_right fun h ↦ absurd h hno]
      | true =>
        simp only [↓reduceIte, tweakLastCoord_apply]
        have hv' : Fin.snoc (Fin.init v) true = v := by
          rw [← hv]; exact Fin.snoc_init_self v
        rw [hv']
        by_cases hj0 : j = j₀
        · rw [ite_eq_left hj0, hj0, hpol_spec j₀ hj₀ v, hv]
          change (true ^^ c) = !c
          cases c <;> rfl
        · rw [ite_eq_right fun h ↦ hj0 h]
    have hadj₁₂₃₄ : Adjacent φ₁₂ ψ := by
      rw [adjacent_iff]; ext v j
      dsimp only [slice_apply, φ₁₂]
      rw [tweakLastCoord_apply]
      by_cases hjm : j ∈ ψ.coordSet (Fin.last m')
      · rw [ite_eq_left hjm, hpol_spec j hjm, Fin.snoc_last, hpol_const j hjm]
        simp
      · rw [ite_eq_right fun h ↦ hjm h]
        simpa only [Fin.init_snoc] using hcoord_other hjm (Fin.snoc v false)
    have hcatAll : ⇑ψ = concat φ₁₂ ψ := by
      ext v j
      rw [concat_def]
      dsimp only [slice_apply, φ₁₂]
      cases hv : v (Fin.last m') with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, tweakLastCoord_apply]
        have hv' : Fin.snoc (Fin.init v) false = v := by
          rw [← hv]; exact Fin.snoc_init_self v
        rw [hv']
        by_cases hjm : j ∈ ψ.coordSet (Fin.last m')
        · rw [ite_eq_left hjm, hpol_spec j hjm v, hv, hpol_const j hjm]
          simp
        · rw [ite_eq_right fun h ↦ hjm h]
      | true =>
        simp only [↓reduceIte]
        have hv' : Fin.snoc (Fin.init v) true = v := by
          rw [← hv]; exact Fin.snoc_init_self v
        rw [hv']
    exact Or.inr ⟨φ₁, φ₃a, φ₂, φ₄, φ₁₂, ψ, hφ₁_inj, hφ₃a_inj, hφ₂_inj, hφ₄_inj,
      hφ₁_lt, hφ₃a_lt, hφ₂_lt, hφ₄_lt, hadj₁, hadj₂, hadj₃, hcat₁₂, hcat₃₄, hadj₁₂₃₄, hcatAll⟩

end MorphDecomp

end PaperLib.DiscreteCube

open PaperLib.DiscreteCube

namespace PaperLib.Nilspace.Cubespace

section ParallelepipedStructures

/-- An `N`-parallelepiped structure on `X`: `P 1 = univ`, and for every `2 ≤ m ≤ N`, `P m` is
invariant under `(m - 1)`-face restrictions, cube automorphisms, `1`-arrow equivalence on
`P (m - 1)`, and lower-facet corner completion. -/
structure IsNParallelepiped {X : Type*} (N : ℕ) (P : ∀ n : ℕ, Set ((Fin n → Bool) → X)) :
    Prop where
  /-- Dimension `1` contains all maps (`P 1 = Set.univ`). -/
  one_eq_univ' : 1 ≤ N → P 1 = Set.univ
  /-- Face restrictions along `(m - 1)`-faces map `P m` into `P (m - 1)` for `2 ≤ m ≤ N`. -/
  face_res' : ∀ {m : ℕ}, m + 2 ≤ N → ∀ {p : (Fin (m + 2) → Bool) → X}, p ∈ P (m + 2) →
    ∀ c : Subcube (Fin (m + 2)), ∀ hc : c.dim = m + 1,
      (fun w : Fin (m + 1) → Bool ↦ p (faceMap c (w ∘ Fin.cast hc))) ∈ P (m + 1)
  /-- Cube automorphisms preserve `P m` for `2 ≤ m ≤ N`. -/
  symm' : ∀ {m : ℕ}, m + 2 ≤ N → ∀ {p : (Fin (m + 2) → Bool) → X} (θ : CubeEquiv (m + 2)),
    p ∈ P (m + 2) → (p ∘ θ) ∈ P (m + 2)
  /-- The `1`-arrow relation `⟨p₁, p₂⟩₁ ∈ P (m + 2)` on `P (m + 1)` is an equivalence relation. -/
  arrow_equiv' : ∀ {m : ℕ}, m + 2 ≤ N →
    Equivalence fun p₁ p₂ : P (m + 1) ↦ arrow 1 p₁.1 p₂.1 ∈ P (m + 2)
  /-- Closing property (corner completion) for `2 ≤ m ≤ N`. -/
  closing' : ∀ {m : ℕ}, m + 2 ≤ N →
    ∀ (p' : {v : Fin (m + 2) → Bool // v ≠ one (m + 2)} → X),
      (∀ i : Fin (m + 2),
        (fun w : Fin (m + 1) → Bool ↦ p' ⟨Fin.insertNth i false w, fun h ↦ by
          have hi := congr_fun h i; simp at hi⟩) ∈ P (m + 1)) →
      ∃ p ∈ P (m + 2), ∀ (v : Fin (m + 2) → Bool) (hv : v ≠ one (m + 2)), p v = p' ⟨v, hv⟩

/-- A strong `N`-parallelepiped structure (Host–Kra) adds uniqueness of corner completions for
`2 ≤ m ≤ N`. -/
structure IsStrongNParallelepiped {X : Type*} (N : ℕ) (P : ∀ n : ℕ, Set ((Fin n → Bool) → X)) :
    Prop extends IsNParallelepiped N P where
  /-- Uniqueness in the closing property for `2 ≤ m ≤ N`. -/
  closing_unique' : ∀ {m : ℕ}, m + 2 ≤ N →
    ∀ {p₁ p₂ : (Fin (m + 2) → Bool) → X},
      p₁ ∈ P (m + 2) → p₂ ∈ P (m + 2) → (∀ v ≠ one (m + 2), p₁ v = p₂ v) → p₁ = p₂

/-- An infinite sequence of Host–Kra parallelepiped sets `(P m)_{m : ℕ}` on `X`. -/
structure ParallelepipedSeq (X : Type*) where
  /-- Sets `sets n ⊆ ((Fin n → Bool) → X)` for each dimension `n : ℕ`. -/
  sets : ∀ n : ℕ, Set ((Fin n → Bool) → X)
  /-- Dimension `0` contains all maps. -/
  zero_eq_univ' : sets 0 = Set.univ
  /-- Dimension `1` (ergodicity) contains all maps. -/
  one_eq_univ' : sets 1 = Set.univ
  /-- Lower-facet restrictions of `(m + 1)`-parallelepipeds are `m`-parallelepipeds. -/
  face_res' : ∀ {m : ℕ} {p : (Fin (m + 1) → Bool) → X},
    p ∈ sets (m + 1) → ∀ i : Fin (m + 1),
      (fun w : Fin m → Bool ↦ p (Fin.insertNth i false w)) ∈ sets m
  /-- Cube automorphisms preserve `sets m`. -/
  symm' : ∀ {m : ℕ} {p : (Fin m → Bool) → X} (θ : CubeEquiv m),
    p ∈ sets m → (p ∘ θ) ∈ sets m
  /-- The `1`-arrow relation `⟨p, p'⟩₁ ∈ sets (m + 1)` on `sets m` is an equivalence relation. -/
  arrow_equiv' : ∀ (m : ℕ),
    Equivalence fun p₁ p₂ : sets m ↦ arrow 1 p₁.1 p₂.1 ∈ sets (m + 1)
  /-- Closing property (corner completion) for `m ≥ 2` (`m = n + 2`). -/
  closing' : ∀ {n : ℕ} (p' : {v : Fin (n + 2) → Bool // v ≠ one (n + 2)} → X),
    (∀ i : Fin (n + 2),
      (fun w : Fin (n + 1) → Bool ↦ p' ⟨Fin.insertNth i false w, fun h ↦ by
        have hi := congr_fun h i; simp at hi⟩) ∈ sets (n + 1)) →
    ∃ p ∈ sets (n + 2), ∀ (v : Fin (n + 2) → Bool) (hv : v ≠ one (n + 2)), p v = p' ⟨v, hv⟩

/-- Canonical `ParallelepipedSeq` underlying a nilspace `(X, C)`. -/
@[expose] def toParallelepipedSeq {X : Type*} (C : Cubespace X) [IsNilspace C] :
    ParallelepipedSeq X where
  sets := C.cubes
  zero_eq_univ' := Set.eq_univ_of_forall C.mem_cubes_zero
  one_eq_univ' := IsNilspace.ergodic
  face_res' {m p} hp i := by
    let φ : DiscreteCube.Hom m (m + 1) :=
      ⟨fun w : Fin m → Bool ↦ Fin.insertNth i false w, isMorph_iff.mpr fun r ↦ by
        rcases Fin.eq_self_or_eq_succAbove i r with rfl | ⟨j, rfl⟩
        · exact Or.inl ⟨false, fun _ ↦ by simp⟩
        · exact Or.inr ⟨j, false, fun _ ↦ by simp⟩⟩
    exact C.cubes_comp φ hp
  symm' θ hp := C.cubes_comp θ.toHom hp
  arrow_equiv' m :=
    { refl := fun p ↦ by
        let φ : DiscreteCube.Hom (m + 1) m :=
          ⟨fun u j ↦ u (Fin.castSucc j),
            isMorph_iff.mpr fun j ↦ Or.inr ⟨Fin.castSucc j, false, by simp⟩⟩
        have heq : arrow 1 p.1 p.1 = p.1 ∘ φ := by
          ext u
          rw [arrow_def]
          have h1 : (fun i : Fin m ↦ u (Fin.castAdd 1 i)) = fun j : Fin m ↦ u (Fin.castSucc j) :=
            funext fun _ ↦ rfl
          by_cases h : (fun j : Fin 1 ↦ u (Fin.natAdd m j)) = one 1 <;> simp [φ, h, h1]
        rw [heq]
        exact C.cubes_comp φ p.2
      symm := fun {p₁ p₂} h ↦ by
        let θ : CubeEquiv (m + 1) := CubeEquiv.flipCoord (Fin.last m)
        have heq : arrow 1 p₂.1 p₁.1 = arrow 1 p₁.1 p₂.1 ∘ θ := by
          ext u
          rw [arrow_def, Function.comp_apply, arrow_def]
          have hc : ∀ j : Fin m, θ u (Fin.castAdd 1 j) = u (Fin.castAdd 1 j) := fun j ↦ by
            have hne : Fin.castAdd 1 j ≠ Fin.last m := by
              intro h
              have hv := congrArg Fin.val h
              simp only [Fin.val_castAdd, Fin.val_last] at hv
              omega
            rw [CubeEquiv.flipCoord_apply, ite_eq_right (fun h ↦ absurd h hne)]
          have hl : θ u (Fin.natAdd m 0) = !u (Fin.natAdd m 0) := by
            have h0 : Fin.natAdd m (0 : Fin 1) = Fin.last m := Fin.ext (by simp)
            simp [θ, h0]
          by_cases hu : u (Fin.natAdd m 0) = true
          · have h1 : (fun j : Fin 1 ↦ u (Fin.natAdd m j)) = one 1 := by
              ext j; rw [Fin.eq_zero j]; exact hu
            have h2 : (fun j : Fin 1 ↦ θ u (Fin.natAdd m j)) ≠ one 1 := by
              intro h
              have := congr_fun h 0
              rw [hl, hu] at this
              simp at this
            simp [h1, h2, hc]
          · have huf : u (Fin.natAdd m 0) = false := Bool.eq_false_iff.mpr hu
            have h1 : (fun j : Fin 1 ↦ u (Fin.natAdd m j)) ≠ one 1 := by
              intro h; have := congr_fun h 0; rw [huf] at this; simp at this
            have h2 : (fun j : Fin 1 ↦ θ u (Fin.natAdd m j)) = one 1 := by
              ext j; rw [Fin.eq_zero j]; rw [hl, huf]; rfl
            simp [h1, h2, hc]
        rw [heq]
        exact C.cubes_comp θ.toHom h
      trans := fun {p₁ p₂ p₃} h₁₂ h₂₃ ↦ by
        have hadj : Adjacent (arrow 1 p₁.1 p₂.1) (arrow 1 p₂.1 p₃.1) := by
          rw [adjacent_iff, slice_arrow_one_true, slice_arrow_one_false]
        have hc := IsPreNilspace.concat_mem h₁₂ h₂₃ hadj
        have heq : arrow 1 p₁.1 p₃.1 = concat (arrow 1 p₁.1 p₂.1) (arrow 1 p₂.1 p₃.1) := by
          ext u
          rw [← Fin.snoc_init_self u]
          cases hu : u (Fin.last m) with
          | false =>
            have h1 := congr_fun (slice_arrow_one_false p₁.1 p₃.1) (Fin.init u)
            have h2 := congr_fun (slice_concat_false (arrow 1 p₁.1 p₂.1) (arrow 1 p₂.1 p₃.1))
              (Fin.init u)
            have h3 := congr_fun (slice_arrow_one_false p₁.1 p₂.1) (Fin.init u)
            simpa [slice_apply] using h1.trans (h3.symm.trans h2.symm)
          | true =>
            have h1 := congr_fun (slice_arrow_one_true p₁.1 p₃.1) (Fin.init u)
            have h2 := congr_fun (slice_concat_true (arrow 1 p₁.1 p₂.1) (arrow 1 p₂.1 p₃.1))
              (Fin.init u)
            have h3 := congr_fun (slice_arrow_one_true p₂.1 p₃.1) (Fin.init u)
            simpa [slice_apply] using h1.trans (h3.symm.trans h2.symm)
        rwa [heq] }
  closing' := IsPreNilspace.complete

@[simp, grind =]
theorem toParallelepipedSeq_sets {X : Type*} (C : Cubespace X) [IsNilspace C] :
    (toParallelepipedSeq C).sets = C.cubes := rfl

/-- Every `ParallelepipedSeq X` defines a nilspace structure on `X`,
recovering closure under arbitrary discrete-cube morphisms via injective morphism decomposition. -/
@[expose]
def ParallelepipedSeq.toCubespace {X : Type*} (P : ParallelepipedSeq X) : Cubespace X where
  cubes := P.sets
  cubes_zero' q := by rw [P.zero_eq_univ']; trivial
  comp' {m n} {p} φ hp := by
    classical
    have hface_const : ∀ {k : ℕ} (q : (Fin (k + 1) → Bool) → X), q ∈ P.sets (k + 1) →
        ∀ (i : Fin (k + 1)) (b : Bool),
        (fun w : Fin k → Bool ↦ q (Fin.insertNth i b w)) ∈ P.sets k := by
      intro k q hq i b
      cases b with
      | false => exact P.face_res' hq i
      | true =>
        let θ : CubeEquiv (k + 1) := CubeEquiv.flipCoord i
        have hqθ := P.symm' θ hq
        have hres := P.face_res' hqθ i
        convert hres using 1
        ext w
        congr 1
        ext j
        rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨r, rfl⟩
        · simp [θ]
        · simp [θ, Fin.succAbove_ne]
    have hfaceMap : ∀ {m n : ℕ} (φ : DiscreteCube.Hom m n), φ.IsFaceMap →
        ∀ {p : (Fin n → Bool) → X}, p ∈ P.sets n → (p ∘ φ) ∈ P.sets m := by
      intro m n φ hfm p hp
      have hle : m ≤ n := φ.le_of_injective hfm.1
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' hle
      clear hle
      induction d generalizing m n with
      | zero =>
        have hmn : m = n := by omega
        subst hmn
        have hinj : Function.Injective φ := hfm.1
        have hbij : Function.Bijective φ :=
          (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, rfl⟩
        let θ : CubeEquiv m := ⟨Equiv.ofBijective φ hbij, φ.isMorph⟩
        exact P.symm' θ hp
      | succ d ih =>
        have hcard : ∀ i : Fin m, (φ.coordSet i).card = 1 :=
          (φ.isFaceMap_iff_card_coordSet_eq_one).mp hfm
        have hact_lt : φ.activeCoords.card < n := by
          rw [← φ.sum_card_coordSet_eq]
          calc ∑ i : Fin m, (φ.coordSet i).card
              = ∑ _ : Fin m, 1 := Finset.sum_congr rfl fun i _ ↦ hcard i
            _ = m := by simp
            _ < n := by omega
        have hex : ∃ j₀ : Fin n, j₀ ∉ φ.activeCoords := by
          by_contra hall
          push Not at hall
          have hu : φ.activeCoords = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
          have := congrArg Finset.card hu
          simp only [Finset.card_univ, Fintype.card_fin] at this
          omega
        obtain ⟨j₀, hj₀⟩ := hex
        obtain ⟨n', hn'⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
        have hn'_eq : n = n' + 1 := by omega
        subst hn'_eq
        let b : Bool := φ (zero m) j₀
        let ψFun : (Fin m → Bool) → (Fin n' → Bool) := fun v r ↦ φ v (j₀.succAbove r)
        have hψ : IsMorph ψFun := isMorph_iff.mpr fun r ↦ φ.coord_char (j₀.succAbove r)
        let ψ : DiscreteCube.Hom m n' := ⟨ψFun, hψ⟩
        have hφ_eq : ⇑φ = fun v ↦ Fin.insertNth j₀ b (ψ v) := by
          ext v r
          rcases Fin.eq_self_or_eq_succAbove j₀ r with rfl | ⟨k, rfl⟩
          · simp [φ.const_of_notMem_activeCoords hj₀ v, b]
          · simp [ψ, ψFun]
        have hψ_fm : ψ.IsFaceMap := (ψ.isFaceMap_iff_card_coordSet_eq_one).mpr fun i ↦ by
          have himg : (ψ.coordSet i).image j₀.succAbove = φ.coordSet i := by
            ext r
            simp only [Finset.mem_image, Hom.mem_coordSet_iff, ψ, ψFun, DiscreteCube.coe_mk]
            constructor
            · rintro ⟨k, hk, rfl⟩; exact hk
            · intro hr
              rcases Fin.eq_self_or_eq_succAbove j₀ r with rfl | ⟨k, rfl⟩
              · exact absurd ((φ.mem_activeCoords_iff).mpr ⟨i, (φ.mem_coordSet_iff).mpr hr⟩) hj₀
              · exact ⟨k, hr, rfl⟩
          have hcard_i := hcard i
          rw [← himg, Finset.card_image_of_injective _ Fin.succAbove_right_injective] at hcard_i
          exact hcard_i
        have hres : (fun w : Fin n' → Bool ↦ p (Fin.insertNth j₀ b w)) ∈ P.sets n' :=
          hface_const p hp j₀ b
        have hcomp_eq : (p ∘ φ) = (fun w : Fin n' → Bool ↦ p (Fin.insertNth j₀ b w)) ∘ ψ := by
          ext v
          simp [hφ_eq]
        rw [hcomp_eq]
        exact ih ψ hψ_fm hres (by omega)
    have hinjMorph : ∀ {m n : ℕ} (φ : DiscreteCube.Hom m n), Function.Injective φ →
        ∀ {p : (Fin n → Bool) → X}, p ∈ P.sets n → (p ∘ φ) ∈ P.sets m := by
      intro m n φ hinj p hp
      have hstrong : ∀ (s : ℕ) (φ : DiscreteCube.Hom m n), φ.activeCoords.card = s →
          Function.Injective φ → (p ∘ φ) ∈ P.sets m := by
        intro s
        induction s using Nat.strong_induction_on with
        | ind s ih =>
          intro φ hcard hinj_φ
          by_cases hgt : m < φ.activeCoords.card
          · obtain ⟨m', hm, θ, hdec⟩ := φ.exists_concat_decomp hinj_φ hgt
            subst hm
            let ψ : DiscreteCube.Hom (m' + 1) n := φ.comp θ.toHom
            have hcard_ψ : ψ.activeCoords.card = φ.activeCoords.card := by
              congr 1
              ext j
              simp only [Hom.mem_activeCoords_iff, Hom.mem_coordSet_iff_exists_xor, ψ]
              constructor
              · rintro ⟨i, k, hk⟩
                obtain ⟨σs, hσs⟩ := (θ⁻¹).exists_perm_xor
                refine ⟨σs⁻¹ i, k ^^ (θ⁻¹) (zero (m' + 1)) i, fun v ↦ ?_⟩
                have htv := hk (θ⁻¹ v)
                have hθinv : θ (θ⁻¹ v) = v := by
                  change θ.toEquiv (θ.toEquiv.symm v) = v
                  exact θ.toEquiv.apply_symm_apply v
                have htv' : φ v j = (θ⁻¹ v i ^^ k) := by
                  have hcomp : (φ.comp θ.toHom) (θ⁻¹ v) j = φ (θ (θ⁻¹ v)) j := rfl
                  rw [hcomp, hθinv] at htv
                  exact htv
                have hsi := hσs v i
                rw [htv', hsi]
                cases v (σs⁻¹ i) <;> cases (θ⁻¹) (zero (m' + 1)) i <;> cases k <;> simp
              · rintro ⟨i, k, hk⟩
                obtain ⟨σ, hσ⟩ := θ.exists_perm_xor
                refine ⟨σ⁻¹ i, k ^^ θ (zero (m' + 1)) i, fun v ↦ ?_⟩
                have hcomp : (φ.comp θ.toHom) v j = φ (θ v) j := rfl
                rw [hcomp, hk (θ v), hσ v i]
                cases v (σ⁻¹ i) <;> cases θ (zero (m' + 1)) i <;> cases k <;> simp
            have hconcat_two : ∀ {a b : DiscreteCube.Hom (m' + 1) n}, Adjacent a b →
                (p ∘ a) ∈ P.sets (m' + 1) → (p ∘ b) ∈ P.sets (m' + 1) →
                ∀ c : DiscreteCube.Hom (m' + 1) n, ⇑c = concat a b →
                  (p ∘ c) ∈ P.sets (m' + 1) := by
              intro a b hadj ha hb c hc
              have heq_pa : arrow 1 (slice (p ∘ a) false) (slice (p ∘ a) true) = p ∘ a := by
                ext v; rw [← Fin.snoc_init_self v]; cases hv : v (Fin.last m') with
                | false =>
                  have := congr_fun (slice_arrow_one_false (slice (p ∘ a) false)
                    (slice (p ∘ a) true)) (Fin.init v)
                  simpa [slice_apply, hv] using this
                | true =>
                  have := congr_fun (slice_arrow_one_true (slice (p ∘ a) false)
                    (slice (p ∘ a) true)) (Fin.init v)
                  simpa [slice_apply, hv] using this
              have heq_pb : arrow 1 (slice (p ∘ b) false) (slice (p ∘ b) true) = p ∘ b := by
                ext v; rw [← Fin.snoc_init_self v]; cases hv : v (Fin.last m') with
                | false =>
                  have := congr_fun (slice_arrow_one_false (slice (p ∘ b) false)
                    (slice (p ∘ b) true)) (Fin.init v)
                  simpa [slice_apply, hv] using this
                | true =>
                  have := congr_fun (slice_arrow_one_true (slice (p ∘ b) false)
                    (slice (p ∘ b) true)) (Fin.init v)
                  simpa [slice_apply, hv] using this
              have heq_pc : arrow 1 (slice (p ∘ a) false) (slice (p ∘ b) true) = p ∘ c := by
                ext v; rw [← Fin.snoc_init_self v]; cases hv : v (Fin.last m') with
                | false =>
                  have h1 := congr_fun (slice_arrow_one_false (slice (p ∘ a) false)
                    (slice (p ∘ b) true)) (Fin.init v)
                  simpa [slice_apply, hc, concat_def, hv] using h1
                | true =>
                  have h1 := congr_fun (slice_arrow_one_true (slice (p ∘ a) false)
                    (slice (p ∘ b) true)) (Fin.init v)
                  simpa [slice_apply, hc, concat_def, hv] using h1
              have hslice : ∀ (q : (Fin (m' + 1) → Bool) → X) (b : Bool),
                  q ∈ P.sets (m' + 1) → slice q b ∈ P.sets m' := fun q b hq ↦ by
                convert hface_const q hq (Fin.last m') b using 1
                ext w
                rw [slice_apply]
                congr 1
                ext j
                rcases Fin.eq_castSucc_or_eq_last j with ⟨r, rfl⟩ | rfl <;> simp
              have hs0a : slice (p ∘ a) false ∈ P.sets m' := hslice _ false ha
              have hs1a : slice (p ∘ a) true ∈ P.sets m' := hslice _ true ha
              have hs0b : slice (p ∘ b) false ∈ P.sets m' := hslice _ false hb
              have hs1b : slice (p ∘ b) true ∈ P.sets m' := hslice _ true hb
              have hmid : slice (p ∘ a) true = slice (p ∘ b) false := by
                ext w
                exact congrArg p (congr_fun (adjacent_iff.mp hadj) w)
              have heq_sub : (⟨slice (p ∘ a) true, hs1a⟩ : P.sets m') =
                  ⟨slice (p ∘ b) false, hs0b⟩ := Subtype.ext hmid
              have hrel1 : arrow 1 (⟨slice (p ∘ a) false, hs0a⟩ : P.sets m').1
                  (⟨slice (p ∘ a) true, hs1a⟩ : P.sets m').1 ∈ P.sets (m' + 1) := by
                rw [heq_pa]; exact ha
              have hrel2 : arrow 1 (⟨slice (p ∘ a) true, hs1a⟩ : P.sets m').1
                  (⟨slice (p ∘ b) true, hs1b⟩ : P.sets m').1 ∈ P.sets (m' + 1) := by
                rw [heq_sub, heq_pb]; exact hb
              have htr := (P.arrow_equiv' m').trans hrel1 hrel2
              rwa [heq_pc] at htr
            have hψ_mem : (p ∘ ψ) ∈ P.sets (m' + 1) := by
              rcases hdec with ⟨φ₁, φ₂, hi₁, hi₂, hl₁, hl₂, hadj, hcat⟩ |
                  ⟨φ₁, φ₂, φ₃, φ₄, φ₁₂, φ₃₄, hi₁, hi₂, hi₃, hi₄,
                    hl₁, hl₂, hl₃, hl₄, h12, h23, h34, hc12, hc34, h1234, hcat⟩
              · rw [hcard_ψ] at hl₁ hl₂
                exact hconcat_two hadj (ih _ (hcard ▸ hl₁) φ₁ rfl hi₁)
                  (ih _ (hcard ▸ hl₂) φ₂ rfl hi₂) ψ hcat
              · rw [hcard_ψ] at hl₁ hl₂ hl₃ hl₄
                have hp12 := hconcat_two h12 (ih _ (hcard ▸ hl₁) φ₁ rfl hi₁)
                  (ih _ (hcard ▸ hl₂) φ₂ rfl hi₂) φ₁₂ hc12
                have hp34 := hconcat_two h34 (ih _ (hcard ▸ hl₃) φ₃ rfl hi₃)
                  (ih _ (hcard ▸ hl₄) φ₄ rfl hi₄) φ₃₄ hc34
                exact hconcat_two h1234 hp12 hp34 ψ hcat
            have hφ_eq : p ∘ φ = (p ∘ ψ) ∘ ⇑(θ⁻¹ : CubeEquiv (m' + 1)) := by
              ext v
              have hθinv : θ ((θ⁻¹ : CubeEquiv (m' + 1)) v) = v := by
                change θ.toEquiv (θ.toEquiv.symm v) = v
                exact θ.toEquiv.apply_symm_apply v
              change p (φ v) = p (φ (θ ((θ⁻¹ : CubeEquiv (m' + 1)) v)))
              rw [hθinv]
            rw [hφ_eq]
            exact P.symm' θ⁻¹ hψ_mem
          · have heq_m : ∀ i : Fin m, (φ.coordSet i).card = 1 := by
              have hne_c := φ.injective_iff.mp hinj_φ
              have hge : ∀ r : Fin m, 1 ≤ (φ.coordSet r).card :=
                fun r ↦ Finset.card_pos.mpr (hne_c r)
              have hsum_le : ∑ r : Fin m, (φ.coordSet r).card ≤ m := by
                rw [φ.sum_card_coordSet_eq]; omega
              intro i
              have hsub : ∑ r : Fin m, ((φ.coordSet r).card - 1) = 0 := by
                have hs1 : ∑ r : Fin m, (φ.coordSet r).card =
                    ∑ r : Fin m, (((φ.coordSet r).card - 1) + 1) :=
                  Finset.sum_congr rfl fun r _ ↦ have := hge r; by omega
                rw [hs1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                  Fintype.card_fin, smul_eq_mul, mul_one] at hsum_le
                omega
              have hsingle := Finset.single_le_sum (f := fun r ↦ (φ.coordSet r).card - 1)
                (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
              have hgei := hge i
              omega
            exact hfaceMap φ ((φ.isFaceMap_iff_card_coordSet_eq_one).mpr heq_m) hp
      exact hstrong φ.activeCoords.card φ rfl hinj
    let inactiveCount {k : ℕ} (ψ : DiscreteCube.Hom k n) : ℕ :=
      (Finset.univ.filter fun i : Fin k ↦ ψ.coordSet i = ∅).card
    have harb : ∀ (c m : ℕ) (φ : DiscreteCube.Hom m n),
        inactiveCount φ = c → (p ∘ φ) ∈ P.sets m := by
      intro c
      induction c with
      | zero =>
        intro m φ hc
        have hinj_φ : Function.Injective φ := (φ.injective_iff).mpr fun i ↦ by
          by_contra hne
          rw [Finset.not_nonempty_iff_eq_empty] at hne
          have hmem : i ∈ Finset.univ.filter fun i : Fin m ↦ φ.coordSet i = ∅ :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
          have hpos : 0 < inactiveCount φ := Finset.card_pos.mpr ⟨i, hmem⟩
          omega
        exact hinjMorph φ hinj_φ hp
      | succ c ih =>
        intro m φ hc
        have hpos : 0 < inactiveCount φ := by omega
        obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hpos
        have hi₀_empty : φ.coordSet i₀ = ∅ := (Finset.mem_filter.mp hi₀).2
        obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos i₀).ne'
        subst hm'
        let res : DiscreteCube.Hom m' (m' + 1) :=
          ⟨fun w : Fin m' → Bool ↦ Fin.insertNth i₀ false w, isMorph_iff.mpr fun r ↦ by
            rcases Fin.eq_self_or_eq_succAbove i₀ r with rfl | ⟨j, rfl⟩
            · exact Or.inl ⟨false, fun _ ↦ by simp⟩
            · exact Or.inr ⟨j, false, fun _ ↦ by simp⟩⟩
        let φ' : DiscreteCube.Hom m' n := φ.comp res
        have hconst_i₀ : ∀ v w : Fin (m' + 1) → Bool,
            (∀ r ≠ i₀, v r = w r) → φ v = φ w := by
          intro v w hvw
          ext j
          rcases φ.coord_char j with ⟨b, hb⟩ | ⟨i, k, hk⟩
          · rw [hb, hb]
          · have hine : i ≠ i₀ := fun h ↦ by
              subst h
              have hm : j ∈ φ.coordSet i := (φ.mem_coordSet_iff_exists_xor).mpr ⟨k, hk⟩
              rw [hi₀_empty] at hm
              simp at hm
            rw [hk, hk, hvw i hine]
        have hc' : inactiveCount φ' = c := by
          let f : Fin m' ↪ Fin (m' + 1) := ⟨i₀.succAbove, Fin.succAbove_right_injective⟩
          have himg : (Finset.univ.filter fun j : Fin m' ↦ φ'.coordSet j = ∅).map f =
              (Finset.univ.filter fun i : Fin (m' + 1) ↦ φ.coordSet i = ∅).erase i₀ := by
            ext i
            simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, f,
              Function.Embedding.coeFn_mk, Finset.mem_erase]
            constructor
            · rintro ⟨j, hj, rfl⟩
              refine ⟨Fin.succAbove_ne i₀ j, ?_⟩
              rw [Finset.eq_empty_iff_forall_notMem]
              intro r hr
              rw [φ.mem_coordSet_iff] at hr
              have h0 := hconst_i₀ (zero (m' + 1)) (res (zero m')) fun t ht ↦ by
                rcases Fin.eq_self_or_eq_succAbove i₀ t with rfl | ⟨q, rfl⟩
                · exact absurd rfl ht
                · simp [res]
              have h1 := hconst_i₀ (basis (i₀.succAbove j)) (res (basis j)) fun t ht ↦ by
                rcases Fin.eq_self_or_eq_succAbove i₀ t with rfl | ⟨q, rfl⟩
                · exact absurd rfl ht
                · simp [res, basis_apply, Fin.succAbove_right_injective.eq_iff]
              have hnot : r ∉ φ'.coordSet j := by rw [hj]; simp
              rw [φ'.mem_coordSet_iff, not_ne_iff] at hnot
              exact hr ((congr_fun h0 r).trans (hnot.trans (congr_fun h1 r).symm))
            · rintro ⟨hne, hi⟩
              obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
              refine ⟨j, ?_, rfl⟩
              rw [Finset.eq_empty_iff_forall_notMem]
              intro r hr
              rw [φ'.mem_coordSet_iff] at hr
              have h0 := hconst_i₀ (zero (m' + 1)) (res (zero m')) fun t ht ↦ by
                rcases Fin.eq_self_or_eq_succAbove i₀ t with rfl | ⟨q, rfl⟩
                · exact absurd rfl ht
                · simp [res]
              have h1 := hconst_i₀ (basis (i₀.succAbove j)) (res (basis j)) fun t ht ↦ by
                rcases Fin.eq_self_or_eq_succAbove i₀ t with rfl | ⟨q, rfl⟩
                · exact absurd rfl ht
                · simp [res, basis_apply, Fin.succAbove_right_injective.eq_iff]
              have hnot : r ∉ φ.coordSet (i₀.succAbove j) := by rw [hi]; simp
              rw [φ.mem_coordSet_iff, not_ne_iff] at hnot
              exact hr ((congr_fun h0 r).symm.trans (hnot.trans (congr_fun h1 r)))
          have hcard_eq := congrArg Finset.card himg
          rw [Finset.card_map, Finset.card_erase_of_mem hi₀] at hcard_eq
          change inactiveCount φ' = inactiveCount φ - 1 at hcard_eq
          omega
        have hres_mem : (p ∘ φ') ∈ P.sets m' := ih m' φ' hc'
        let proj : DiscreteCube.Hom (m' + 1) m' :=
          ⟨fun v j ↦ v (i₀.succAbove j),
            isMorph_iff.mpr fun j ↦ Or.inr ⟨i₀.succAbove j, false, by simp⟩⟩
        have hproj_eq : p ∘ φ = (p ∘ φ') ∘ proj := by
          ext v
          change p (φ v) = p (φ (res (proj v)))
          congr 1
          exact hconst_i₀ v (res (proj v)) fun t ht ↦ by
            rcases Fin.eq_self_or_eq_succAbove i₀ t with rfl | ⟨j, rfl⟩
            · exact absurd rfl ht
            · simp [res, proj]
        rw [hproj_eq]
        have harr : arrow 1 (p ∘ φ') (p ∘ φ') ∈ P.sets (m' + 1) :=
          (P.arrow_equiv' m').refl ⟨p ∘ φ', hres_mem⟩
        let σ : Equiv.Perm (Fin (m' + 1)) :=
          { toFun := Fin.snoc i₀.succAbove i₀
            invFun := Fin.insertNth i₀ (Fin.last m') Fin.castSucc
            left_inv := fun s ↦ by
              rcases Fin.eq_castSucc_or_eq_last s with ⟨j, rfl⟩ | rfl
              · simp
              · simp
            right_inv := fun t ↦ by
              rcases Fin.eq_self_or_eq_succAbove i₀ t with rfl | ⟨j, rfl⟩
              · simp
              · simp }
        let θ : CubeEquiv (m' + 1) := CubeEquiv.perm σ⁻¹
        have hcomp_eq : (p ∘ φ') ∘ proj = (arrow 1 (p ∘ φ') (p ∘ φ')) ∘ θ := by
          ext v
          dsimp only [Function.comp_apply]
          rw [arrow_def]
          have hcast : ∀ j : Fin m', θ v (Fin.castAdd 1 j) = proj v j := fun j ↦ by
            simp only [θ, CubeEquiv.perm_apply, inv_inv, proj, DiscreteCube.coe_mk]
            change v (σ (Fin.castSucc j)) = v (i₀.succAbove j)
            simp [σ]
          dsimp only
          split_ifs <;> congr 1 <;> congr 1 <;> ext j <;> exact (hcast j).symm
        rw [hcomp_eq]
        exact P.symm' θ harr
    exact harb (inactiveCount φ) m φ rfl

@[simp, grind =]
theorem ParallelepipedSeq.mem_cubes_toCubespace_iff {X : Type*} (P : ParallelepipedSeq X)
    {n : ℕ} {q : (Fin n → Bool) → X} :
    q ∈ P.toCubespace.cubes n ↔ q ∈ P.sets n := Iff.rfl

/-- Every `ParallelepipedSeq X` induces a nilspace structure on `P.toCubespace`. -/
theorem ParallelepipedSeq.isNilspace_toCubespace {X : Type*} (P : ParallelepipedSeq X) :
    IsNilspace P.toCubespace where
  ergodic := P.one_eq_univ'
  complete {m} q' hq' := by
    cases m with
    | zero =>
      refine ⟨fun v ↦ if hv : v = one 1 then q' ⟨zero 1, zero_ne_one (by omega)⟩ else
        q' ⟨v, hv⟩, ?_, fun v hv ↦ by simp [hv]⟩
      rw [mem_cubes_toCubespace_iff, P.one_eq_univ']
      trivial
    | succ n => exact P.closing' q' (fun i ↦ hq' i)

/-- Equivalence between nilspace structures and infinite parallelepiped sequences: `(X, C)` is a
nilspace if and only if `(C.cubes n)_{n : ℕ}` forms a `ParallelepipedSeq`. -/
theorem isNilspace_iff_parallelepipedSeq {X : Type*} (C : Cubespace X) :
    IsNilspace C ↔ ∃ P : ParallelepipedSeq X, P.sets = C.cubes := by
  constructor
  · intro _
    exact ⟨toParallelepipedSeq C, rfl⟩
  · rintro ⟨P, hP⟩
    have hceq : C = P.toCubespace := Cubespace.ext (funext fun n ↦ (congrFun hP n).symm)
    rw [hceq]
    exact P.isNilspace_toCubespace

private lemma strictMono_fin_eq_of_range_eq {n m : ℕ} {f g : Fin n → Fin m}
    (hf : StrictMono f) (hg : StrictMono g) (hr : Set.range f = Set.range g) : f = g := by
  classical
  have hcard : ∀ {h : Fin n → Fin m}, StrictMono h → ∀ k : Fin n,
      (Finset.univ.filter fun y : Fin m ↦ y ∈ Set.range h ∧ y < h k).card = k.1 := by
    intro h hh k
    have himg : Finset.univ.filter (fun y : Fin m ↦ y ∈ Set.range h ∧ y < h k) =
        (Finset.univ.filter fun j : Fin n ↦ j < k).image h := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨⟨j, rfl⟩, hlt⟩
        exact ⟨j, hh.lt_iff_lt.mp hlt, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨⟨j, rfl⟩, hh hj⟩
    rw [himg, Finset.card_image_of_injective _ hh.injective]
    have heq : (Finset.univ.filter fun j : Fin n ↦ j < k) = Finset.Iio k := by
      ext j; simp
    rw [heq, Fin.card_Iio]
  ext k
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsub : (Finset.univ.filter fun y : Fin m ↦ y ∈ Set.range f ∧ y < f k) ⊂
        Finset.univ.filter fun y : Fin m ↦ y ∈ Set.range g ∧ y < g k := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨f k, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hr]
          exact ⟨⟨k, rfl⟩, hlt⟩
        · simp
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hr] at hy ⊢
        exact ⟨hy.1, hy.2.trans hlt⟩
    have hc := Finset.card_lt_card hsub
    rw [hcard hf k, hcard hg k] at hc
    exact (lt_irrefl _) hc
  · have hsub : (Finset.univ.filter fun y : Fin m ↦ y ∈ Set.range g ∧ y < g k) ⊂
        Finset.univ.filter fun y : Fin m ↦ y ∈ Set.range f ∧ y < f k := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨g k, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hr]
          exact ⟨⟨k, rfl⟩, hgt⟩
        · simp
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hr] at hy ⊢
        exact ⟨hy.1, hy.2.trans hgt⟩
    have hc := Finset.card_lt_card hsub
    rw [hcard hf k, hcard hg k] at hc
    exact (lt_irrefl _) hc

private lemma faceMap_lowerFacet_eq_insertNth {m : ℕ} (i : Fin (m + 1)) :
    let c : Subcube (Fin (m + 1)) := lowerFacet i
    ∀ hc : c.dim = m, ∀ w : Fin m → Bool,
      faceMap c (w ∘ Fin.cast hc) = Fin.insertNth i false w := by
  intro c hc w
  have hc_same : c i = some false := by
    change (⊤ : Subcube (Fin (m + 1))).facet i false i = some false
    exact Subcube.facet_apply_self _ i false
  have hc_other : ∀ k : Fin m, c (i.succAbove k) = none := fun k ↦ by
    change (⊤ : Subcube (Fin (m + 1))).facet i false (i.succAbove k) = none
    rw [Subcube.facet_apply_of_ne (Fin.succAbove_ne i k)]
    rfl
  let f : Fin m → Fin (m + 1) := fun k ↦ (faceOrderIso c (Fin.cast hc.symm k)).1
  have hf_mono : StrictMono f := fun a b hab ↦
    (faceOrderIso c).strictMono (Fin.cast_strictMono _ hab)
  have hf_range : Set.range f = Set.range i.succAbove := by
    ext r
    simp only [Set.mem_range, f]
    constructor
    · rintro ⟨k, rfl⟩
      have hfree : c (faceOrderIso c (Fin.cast hc.symm k)).1 = none :=
        (Subcube.mem_freeFinset_iff _).mp (faceOrderIso c (Fin.cast hc.symm k)).2
      have hne : (faceOrderIso c (Fin.cast hc.symm k)).1 ≠ i := fun h ↦ by
        rw [h, hc_same] at hfree; cases hfree
      exact Fin.exists_succAbove_eq hne
    · rintro ⟨k, rfl⟩
      have hmem : i.succAbove k ∈ (Subcube.isFiniteDim_of_finite c).freeFinset :=
        (Subcube.mem_freeFinset_iff _).mpr (hc_other k)
      refine ⟨Fin.cast hc ((faceOrderIso c).symm ⟨i.succAbove k, hmem⟩), ?_⟩
      simp [OrderIso.apply_symm_apply]
  have hfeq : f = i.succAbove :=
    strictMono_fin_eq_of_range_eq hf_mono (Fin.strictMono_succAbove i) hf_range
  ext j
  rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩
  · rw [faceMap_apply_of_some c hc_same, Fin.insertNth_apply_same]
  · rw [faceMap_apply_of_none c (hc_other k), Fin.insertNth_apply_succAbove]
    change w (Fin.cast hc ((faceOrderIso c).symm ⟨i.succAbove k, _⟩)) = w k
    have hsub : (faceOrderIso c).symm ⟨i.succAbove k, (Subcube.mem_freeFinset_iff _).mpr
        (hc_other k)⟩ = Fin.cast hc.symm k := by
      apply (faceOrderIso c).injective
      apply Subtype.ext
      rw [OrderIso.apply_symm_apply]
      exact (congrFun hfeq k).symm
    exact congrArg w (by rw [hsub]; simp)

/-- Every sequence `(P n)_{n : ℕ}` with `P 0 = univ` whose initial segments satisfy
`IsNParallelepiped N P` forms a `ParallelepipedSeq`. -/
@[expose] noncomputable def ParallelepipedSeq.ofForallIsNParallelepiped {X : Type*}
    (P : ∀ n : ℕ, Set ((Fin n → Bool) → X))
    (h0 : P 0 = Set.univ) (hN : ∀ N : ℕ, IsNParallelepiped N P) :
    ParallelepipedSeq X where
  sets := P
  zero_eq_univ' := h0
  one_eq_univ' := (hN 1).one_eq_univ' le_rfl
  face_res' {m p} hp i := by
    cases m with
    | zero => rw [h0]; trivial
    | succ m' =>
      let c : Subcube (Fin (m' + 2)) := lowerFacet i
      have hc : c.dim = m' + 1 := by simp [c]
      have hres := (hN (m' + 2)).face_res' le_rfl hp c hc
      convert hres using 1
      ext w
      exact congrArg p (faceMap_lowerFacet_eq_insertNth i hc w).symm
  symm' {m p} θ hp := by
    rcases m with _ | _ | m'
    · rw [h0]; trivial
    · rw [(hN 1).one_eq_univ' le_rfl]; trivial
    · exact (hN (m' + 2)).symm' le_rfl θ hp
  arrow_equiv' m := by
    cases m with
    | zero =>
      refine ⟨fun _ ↦ ?_, fun _ ↦ ?_, fun _ _ ↦ ?_⟩ <;>
        · rw [(hN 1).one_eq_univ' le_rfl]; trivial
    | succ m' => exact (hN (m' + 2)).arrow_equiv' le_rfl
  closing' {n} p' hp' := (hN (n + 2)).closing' le_rfl p' hp'

@[simp, grind =]
theorem ParallelepipedSeq.ofForallIsNParallelepiped_sets {X : Type*}
    (P : ∀ n : ℕ, Set ((Fin n → Bool) → X))
    (h0 : P 0 = Set.univ) (hN : ∀ N : ℕ, IsNParallelepiped N P) :
    (ParallelepipedSeq.ofForallIsNParallelepiped P h0 hN).sets = P := rfl

/-- A nilspace `(X, C)` satisfies `IsNParallelepiped N C.cubes` for every `N : ℕ`. -/
theorem IsNilspace.isNParallelepiped {X : Type*} (C : Cubespace X) [IsNilspace C] (N : ℕ) :
    IsNParallelepiped N C.cubes where
  one_eq_univ' _ := IsNilspace.ergodic
  face_res' {m} _ p hp c hc := by
    let φ : DiscreteCube.Hom (m + 1) (m + 2) :=
      ⟨fun w ↦ faceMap c (w ∘ Fin.cast hc), isMorph_iff.mpr fun j ↦ by
        rcases (faceMap c).coord_char j with ⟨b, hb⟩ | ⟨i, k, hik⟩
        · exact Or.inl ⟨b, fun w ↦ hb _⟩
        · exact Or.inr ⟨Fin.cast hc i, k, fun w ↦ by
            simpa only [Function.comp_apply] using hik (w ∘ Fin.cast hc)⟩⟩
    exact C.cubes_comp φ hp
  symm' {_} _ {_} θ hp := C.cubes_comp θ.toHom hp
  arrow_equiv' {m} _ := (toParallelepipedSeq C).arrow_equiv' (m + 1)
  closing' _ := IsPreNilspace.complete

/-- If `IsNParallelepiped N C.cubes` holds for all `N : ℕ`, then `C` is a nilspace
via finite initial segments. -/
theorem isNilspace_of_forall_isNParallelepiped {X : Type*} (C : Cubespace X)
    (hN : ∀ N : ℕ, IsNParallelepiped N C.cubes) : IsNilspace C where
  ergodic := (hN 1).one_eq_univ' le_rfl
  complete {m} q' hq' := by
    cases m with
    | zero =>
      refine ⟨fun v ↦ if hv : v = one 1 then q' ⟨zero 1, zero_ne_one (by omega)⟩ else
        q' ⟨v, hv⟩, ?_, fun v hv ↦ by simp [hv]⟩
      rw [(hN 1).one_eq_univ' le_rfl]
      trivial
    | succ n => exact (hN (n + 2)).closing' le_rfl q' (fun i ↦ hq' i)

/-- A nilspace `(X, C)` satisfies `IsNParallelepiped N C.cubes` for all `N : ℕ`. -/
theorem isNilspace_iff_forall_isNParallelepiped {X : Type*} (C : Cubespace X) :
    IsNilspace C ↔ ∀ N : ℕ, IsNParallelepiped N C.cubes :=
  ⟨fun _ N ↦ IsNilspace.isNParallelepiped C N, isNilspace_of_forall_isNParallelepiped C⟩

/-- A `1`-step nilspace has `IsStrongNParallelepiped N C.cubes` for every `N : ℕ`. -/
theorem isStrongNParallelepiped_of_isStep_one {X : Type*} (C : Cubespace X) [IsNilspace C]
    [IsStep 1 C] (N : ℕ) : IsStrongNParallelepiped N C.cubes where
  toIsNParallelepiped := IsNilspace.isNParallelepiped C N
  closing_unique' {m} _ p₁ p₂ hp₁ hp₂ hagree := by
    by_contra hne
    have hval : p₁ (one (m + 2)) ≠ p₂ (one (m + 2)) := by
      intro h1
      apply hne
      ext v
      by_cases hv : v = one (m + 2)
      · subst hv; exact h1
      · exact hagree v hv
    let φ : DiscreteCube.Hom 2 (m + 2) :=
      ⟨fun w j ↦ if j = 0 then w 0 else if j = Fin.last (m + 1) then w 1 else true,
        isMorph_iff.mpr fun j ↦ by
          by_cases h0 : j = 0
          · exact Or.inr ⟨0, false, fun w ↦ by simp [h0]⟩
          · by_cases h1 : j = Fin.last (m + 1)
            · exact Or.inr ⟨1, false, fun w ↦ by simp [h1]⟩
            · exact Or.inl ⟨true, fun w ↦ by simp [h0, h1]⟩⟩
    have h1 : (p₁ ∘ φ) ∈ C.cubes 2 := C.cubes_comp φ hp₁
    have h2 : (p₂ ∘ φ) ∈ C.cubes 2 := C.cubes_comp φ hp₂
    have hagree2 : ∀ w ≠ one 2, (p₁ ∘ φ) w = (p₂ ∘ φ) w := by
      intro w hw
      apply hagree
      intro hφ
      apply hw
      ext r
      fin_cases r
      · have := congr_fun hφ 0
        simpa [φ] using this
      · have hne0 : (Fin.last (m + 1) : Fin (m + 2)) ≠ 0 := Fin.ne_of_gt (Fin.last_pos)
        have := congr_fun hφ (Fin.last (m + 1))
        simpa [φ, hne0] using this
    have heq2 := IsStep.unique_completion (k := 1) (C := C) h1 h2 hagree2
    have h11 := congr_fun heq2 (one 2)
    have hφ1 : φ (one 2) = one (m + 2) := by
      ext j
      change (if j = 0 then one 2 0 else if j = Fin.last (m + 1) then one 2 1 else true) = true
      split_ifs <;> rfl
    rw [Function.comp_apply, Function.comp_apply, hφ1] at h11
    exact hval h11

end ParallelepipedStructures

end PaperLib.Nilspace.Cubespace

