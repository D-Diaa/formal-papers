module

public import PaperLib.Combinatorics.SymmetricFunction.SchurQ.WeaklyAmenable
public import PaperLib.Combinatorics.SymmetricFunction.SkewSchur

/-!
# Strip Commutation and the Exact Skew Schur $Q$ Convolution Bridge

Vertical-horizontal strip characterizations, the 1-variable strip-factorization bijection
`boundedWATOneEquivStrip`, the `vhSum = hvSum` strip commutation theorem, one-variable
strip-peeling recurrences for `TauCeti.skewSchurPoly` and `SchurQ.skewSchurQPoly`, and the exact
interval convolution identity `Q_{outer/inner} = ∑ s_{νᵀ/innerᵀ} * s_{outer/ν}` (with its dual,
transpose invariance, and symmetry over every commutative semiring `R`).

## Main declarations

* `SchurQ.interlacedBy_iff_forall_col_eq`, `isVerticalStrip_iff_forall_row_eq`,
  `boundedWATOneEquivStrip`.
* `vhSum`, `hvSum`, `hvSum_eq_vhSum_transpose`, `vhSum_eq_of_not_containsTwoByTwo`,
  `vhSum_eq_zero_of_containsTwoByTwo`, `vhSum_eq_hvSum`.
* `skewSchurPoly_zero`, `skewSchurPoly_succ`, `skewSchurPoly_transpose_succ`, `skewSchurQPoly_succ`.
* `skewSchurQPoly_eq_sum_skewSchurPoly`, `skewSchurQPoly_eq_sum_skewSchurPoly_dual`,
  `skewSchurQPoly_transpose`, `isSymmetric_skewSchurQPoly`.
* Witnesses: `vhSum_bot_hookThree`, `vhSum_bot_twoByTwo`, `card_stripFactorizations_hookThree`,
  `skewSchurQPoly_transpose_hookThree`.
-/

public section

namespace SchurQ
open Finset MvPolynomial
open SignedLetter (primed unprimed)
open YoungDiagram (cells_subset_iff mem_subdiagrams transpose_transpose card_transpose
  mem_transpose transpose_le_iff transpose_mono isVerticalStrip_iff_interlacedBy_transpose)
open TauCeti (skewSchurPoly BoundedSkewSSYT)

/-! ### 1. Strip characterizations and 1-variable strip factorization -/

private lemma mem_sc {a b : YoungDiagram} {c : ℕ × ℕ} :
    c ∈ a.cells \ b.cells ↔ c ∈ a ∧ c ∉ b := by simp [YoungDiagram.mem_cells]

private lemma nmem_sc {a b : YoungDiagram} {c : ℕ × ℕ} (h : c ∉ a) : c ∉ a.cells \ b.cells :=
  fun x ↦ h (mem_sc.mp x).1

private lemma eq_of_not_lt (P : ℕ → Prop) {a b : ℕ} (ha : P a) (hb : P b)
    (h : ∀ x y, P x → P y → x < y → False) : a = b :=
  (lt_trichotomy a b).elim (fun h' ↦ (h a b ha hb h').elim) fun h' ↦
    h'.elim id fun h' ↦ (h b a hb ha h').elim

private lemma up_left_sdiff {μ ν : YoungDiagram} {i₁ i₂ j₁ j₂ : ℕ}
    (hi : i₁ ≤ i₂) (hj : j₁ ≤ j₂) (h₁ : (i₁, j₁) ∉ μ) (h₂ : (i₂, j₂) ∈ ν) :
    (i₁, j₁) ∈ ν.cells \ μ.cells ∧ (i₂, j₂) ∈ ν.cells \ μ.cells :=
  ⟨mem_sc.mpr ⟨ν.up_left_mem hi hj h₂, h₁⟩,
   mem_sc.mpr ⟨h₂, fun hm ↦ h₁ (μ.up_left_mem hi hj hm)⟩⟩

/-- Decidable equality on `YoungDiagram` via underlying cell finsets. -/
scoped instance instDecidableEqYoungDiagram : DecidableEq YoungDiagram := fun μ ν ↦
  decidable_of_iff (μ.cells = ν.cells)
    ⟨fun h ↦ by cases μ; cases ν; congr, fun h ↦ congrArg YoungDiagram.cells h⟩

/-- Decidable containment on `YoungDiagram` via `cells_subset_iff`. -/
scoped instance instDecidableLEYoungDiagram : DecidableLE YoungDiagram := fun μ ν ↦
  decidable_of_iff (μ.cells ⊆ ν.cells) cells_subset_iff.symm

private lemma subdiag_empty {μ lam : YoungDiagram} (h : ¬ μ ≤ lam) :
    lam.subdiagrams.filter (μ ≤ ·) = ∅ :=
  filter_eq_empty_iff.mpr fun _ hν hμν ↦ h (hμν.trans (mem_subdiagrams.mp hν))

/-- Cell-level characterization of horizontal strips (`YoungDiagram.InterlacedBy`). -/
theorem interlacedBy_iff_forall_col_eq {μ lam : YoungDiagram} : lam.InterlacedBy μ ↔
    μ ≤ lam ∧ ∀ i₁ i₂ j : ℕ, (i₁, j) ∈ lam.cells \ μ.cells → (i₂, j) ∈ lam.cells \ μ.cells →
      i₁ = i₂ := by
  refine ⟨fun h ↦ ⟨h.le, fun _ _ j h₁ h₂ ↦
      eq_of_not_lt (fun x ↦ (x, j) ∈ lam.cells \ μ.cells) h₁ h₂ fun a b ha hb hlt ↦
        (mem_sc.mp ha).2 (h.mem_of_lt hlt (mem_sc.mp hb).1)⟩, fun ⟨hle, hcol⟩ ↦ ?_⟩
  rw [YoungDiagram.interlacedBy_iff]; intro i
  refine ⟨?_, YoungDiagram.rowLen_le_of_le hle i⟩; by_contra hlt; push Not at hlt
  have hi_not : (i, μ.rowLen i) ∉ μ := fun hm ↦ lt_irrefl _ (YoungDiagram.mem_iff_lt_rowLen.mp hm)
  obtain ⟨h1, h2⟩ := up_left_sdiff (Nat.le_succ i) le_rfl hi_not
    (YoungDiagram.mem_iff_lt_rowLen.mpr hlt)
  have := hcol i (i + 1) (μ.rowLen i) h1 h2; omega

/-- Decidability of horizontal strips `lam.InterlacedBy μ`. -/
scoped instance instDecidableInterlacedBy (lam μ : YoungDiagram) :
    Decidable (lam.InterlacedBy μ) :=
  decidable_of_iff (μ ≤ lam ∧ ∀ c₁ ∈ lam.cells \ μ.cells, ∀ c₂ ∈ lam.cells \ μ.cells,
      c₁.2 = c₂.2 → c₁.1 = c₂.1)
    ⟨fun ⟨hle, hc⟩ ↦ interlacedBy_iff_forall_col_eq.mpr ⟨hle, fun _ _ _ h₁ h₂ ↦ hc _ h₁ _ h₂ rfl⟩,
     fun h ↦ let ⟨hle, hc⟩ := interlacedBy_iff_forall_col_eq.mp h
       ⟨hle, fun ⟨_, _⟩ h₁ ⟨_, _⟩ h₂ hj ↦ by subst hj; exact hc _ _ _ h₁ h₂⟩⟩

/-- Cell-level characterization of vertical strips (`YoungDiagram.IsVerticalStrip`). -/
theorem isVerticalStrip_iff_forall_row_eq {μ lam : YoungDiagram} : lam.IsVerticalStrip μ ↔
    μ ≤ lam ∧ ∀ i j₁ j₂ : ℕ, (i, j₁) ∈ lam.cells \ μ.cells → (i, j₂) ∈ lam.cells \ μ.cells →
      j₁ = j₂ := by
  rw [isVerticalStrip_iff_interlacedBy_transpose, interlacedBy_iff_forall_col_eq, transpose_le_iff]
  exact and_congr_right fun _ ↦
    ⟨fun h i j₁ j₂ h₁ h₂ ↦ h j₁ j₂ i (by simpa [mem_sc, mem_transpose] using h₁)
      (by simpa [mem_sc, mem_transpose] using h₂),
     fun h i₁ i₂ j h₁ h₂ ↦ h j i₁ i₂ (by simpa [mem_sc, mem_transpose] using h₁)
      (by simpa [mem_sc, mem_transpose] using h₂)⟩

/-- Decidability of vertical strips `lam.IsVerticalStrip μ`. -/
scoped instance instDecidableIsVerticalStrip (lam μ : YoungDiagram) :
    Decidable (lam.IsVerticalStrip μ) :=
  decidable_of_iff (lam.transpose.InterlacedBy μ.transpose)
    isVerticalStrip_iff_interlacedBy_transpose.symm

private def fd (μ lam : YoungDiagram) (P : ℕ × ℕ → Prop) [DecidablePred P]
    (hdown : ∀ c₁ c₂, c₁ ∈ lam.cells \ μ.cells → c₂ ∈ lam.cells \ μ.cells →
      c₁ ≤ c₂ → P c₂ → P c₁) : YoungDiagram where
  cells := μ.cells ∪ (lam.cells \ μ.cells).filter P
  isLowerSet c₂ c₁ hc h2 := by
    simp only [mem_coe, mem_union, mem_filter, mem_sc, YoungDiagram.mem_cells] at h2 ⊢
    rcases h2 with hμ | ⟨⟨hl, hm⟩, hp⟩
    · exact .inl (μ.isLowerSet hc hμ)
    · exact if hμ₁ : c₁ ∈ μ then .inl hμ₁ else .inr ⟨⟨lam.isLowerSet hc hl, hμ₁⟩,
        hdown c₁ c₂ (mem_sc.mpr ⟨lam.isLowerSet hc hl, hμ₁⟩) (mem_sc.mpr ⟨hl, hm⟩) hc hp⟩
section Fd
variable {μ ν lam : YoungDiagram} {P : ℕ × ℕ → Prop} [DecidablePred P]
variable {hdown : ∀ c₁ c₂, c₁ ∈ lam.cells \ μ.cells → c₂ ∈ lam.cells \ μ.cells →
  c₁ ≤ c₂ → P c₂ → P c₁}
private lemma fd_l : μ ≤ fd μ lam P hdown := cells_subset_iff.mp subset_union_left

private lemma fd_r (hle : μ ≤ lam) : fd μ lam P hdown ≤ lam :=
  cells_subset_iff.mp (union_subset (cells_subset_iff.mpr hle)
    ((filter_subset _ _).trans sdiff_subset))

private lemma mem_fd {c} :
    c ∈ (fd μ lam P hdown).cells \ μ.cells ↔ c ∈ lam.cells \ μ.cells ∧ P c := by
  simp only [fd, mem_sdiff, mem_union, mem_filter]; tauto

private lemma mem_sfd {c} :
    c ∈ lam.cells \ (fd μ lam P hdown).cells ↔ c ∈ lam.cells \ μ.cells ∧ ¬ P c := by
  simp only [fd, mem_sdiff, mem_union, mem_filter]; tauto

private lemma fd_eq (hμν : μ ≤ ν) (hνlam : ν ≤ lam)
    (hP : ∀ c ∈ lam.cells \ μ.cells, P c ↔ c ∈ ν) : fd μ lam P hdown = ν := by
  ext c; simp only [fd, YoungDiagram.mem_cells, mem_union, mem_filter]
  refine ⟨fun h ↦ h.elim (fun hm ↦ hμν hm) fun ⟨hc, hp⟩ ↦ (hP c hc).mp hp, fun hcν ↦ ?_⟩
  by_cases hm : c ∈ μ; · exact .inl hm
  exact .inr ⟨mem_sc.mpr ⟨hνlam hcν, hm⟩, (hP c (mem_sc.mpr ⟨hνlam hcν, hm⟩)).mpr hcν⟩
end Fd
private def peelOneShape {μ lam : YoungDiagram} (T : BoundedWAT 1 (lam.cells \ μ.cells)) :
    YoungDiagram :=
  fd μ lam (fun c ↦ (T.entry c).isUnprimed = false) fun _ c₂ h₁ h₂ hc h2 ↦ by
    have hle := T.isWeaklyAmenable.entry_le_of_le (isSkewDiagram_sdiff μ lam) h₁ h₂ hc
    have h2eq : T.entry c₂ = primed 0 := by ext <;> simp [Nat.lt_one_iff.mp (T.rank_lt h₂), h2]
    rw [h2eq] at hle; rw [SignedLetter.eq_primed_zero_of_le hle]; simp

private def stripToWAT {μ ν lam : YoungDiagram} (hvert : ν.IsVerticalStrip μ)
    (hhor : lam.InterlacedBy ν) : BoundedWAT 1 (lam.cells \ μ.cells) where
  entry c := if c ∈ lam.cells \ ν.cells then unprimed 0 else primed 0
  isWeaklyAmenable := (isWeaklyAmenable_def _ _).mpr ⟨fun i j₁ j₂ h₁ h₂ hj ↦ by
      by_cases h2 : (i, j₂) ∈ ν
      · obtain ⟨a, b⟩ := up_left_sdiff le_rfl hj.le (mem_sc.mp h₁).2 h2
        have := (isVerticalStrip_iff_forall_row_eq.mp hvert).2 i j₁ j₂ a b; omega
      · rw [ite_eq_left (mem_sc.mpr ⟨(mem_sc.mp h₂).1, h2⟩)]; split_ifs
        · exact ⟨le_rfl, fun _ ↦ by simp⟩
        · exact ⟨(SignedLetter.primed_lt_unprimed 0).le,
            fun h ↦ absurd h (SignedLetter.primed_ne_unprimed 0 0)⟩,
    fun i₁ i₂ j _ h₂ hi ↦ by
      rw [ite_eq_right fun h ↦ (mem_sc.mp h).2 (hhor.mem_of_lt hi (mem_sc.mp h₂).1)]; split_ifs
      · exact ⟨(SignedLetter.primed_lt_unprimed 0).le,
          fun h ↦ absurd h (SignedLetter.primed_ne_unprimed 0 0)⟩
      · exact ⟨le_rfl, fun _ ↦ by simp⟩⟩
  out_of_bounds hc := ite_eq_right fun h ↦
    hc (mem_sc.mpr ⟨(mem_sc.mp h).1, fun hm ↦ (mem_sc.mp h).2 (hvert.le hm)⟩)
  rank_lt _ := by split_ifs <;> simp

private lemma stripToWAT_e {μ ν lam : YoungDiagram} (hvert : ν.IsVerticalStrip μ)
    (hhor : lam.InterlacedBy ν) (c : ℕ × ℕ) : (stripToWAT hvert hhor).entry c =
      if c ∈ lam.cells \ ν.cells then unprimed 0 else primed 0 := rfl

/-- Bijection identifying `BoundedWAT 1 (lam.cells \ μ.cells)` with intermediate diagrams `ν`
such that `ν / μ` is a vertical strip and `lam / ν` is a horizontal strip. -/
def boundedWATOneEquivStrip {μ lam : YoungDiagram} (hle : μ ≤ lam) :
    BoundedWAT 1 (lam.cells \ μ.cells) ≃
      {ν : YoungDiagram // ν.IsVerticalStrip μ ∧ lam.InterlacedBy ν} where
  toFun T := ⟨peelOneShape T,
    isVerticalStrip_iff_forall_row_eq.mpr ⟨fd_l, fun i _ _ h₁ h₂ ↦
      eq_of_not_lt (fun x ↦ (i, x) ∈ (peelOneShape T).cells \ μ.cells) h₁ h₂
        fun a b ha hb hlt ↦ by
          rw [peelOneShape] at ha hb
          obtain ⟨haS, haF⟩ := mem_fd.mp ha; obtain ⟨hbS, hbF⟩ := mem_fd.mp hb
          have e1 : T.entry (i, a) = primed 0 := by
            ext <;> simp [Nat.lt_one_iff.mp (T.rank_lt haS), haF]
          have e2 : T.entry (i, b) = primed 0 := by
            ext <;> simp [Nat.lt_one_iff.mp (T.rank_lt hbS), hbF]
          have ht := (T.isWeaklyAmenable.row haS hbS hlt).2 (e1.trans e2.symm)
          rw [e1] at ht; simp at ht⟩,
    interlacedBy_iff_forall_col_eq.mpr ⟨fd_r hle, fun _ _ j h₁ h₂ ↦
      eq_of_not_lt (fun x ↦ (x, j) ∈ lam.cells \ (peelOneShape T).cells) h₁ h₂
        fun a b ha hb hlt ↦ by
          rw [peelOneShape] at ha hb
          obtain ⟨haS, haN⟩ := mem_sfd.mp ha; obtain ⟨hbS, hbN⟩ := mem_sfd.mp hb
          have e1 : T.entry (a, j) = unprimed 0 := by
            ext <;> simp [Nat.lt_one_iff.mp (T.rank_lt haS), Bool.eq_true_of_not_eq_false haN]
          have e2 : T.entry (b, j) = unprimed 0 := by
            ext <;> simp [Nat.lt_one_iff.mp (T.rank_lt hbS), Bool.eq_true_of_not_eq_false hbN]
          have hf := (T.isWeaklyAmenable.col haS hbS hlt).2 (e1.trans e2.symm)
          rw [e1] at hf; simp at hf⟩⟩
  invFun x := stripToWAT x.2.1 x.2.2
  left_inv T := BoundedWAT.ext fun c hc ↦ by
    rw [stripToWAT_e]
    rcases SignedLetter.eq_primed_or_unprimed_of_rank_eq _ 0 (Nat.lt_one_iff.mp (T.rank_lt hc))
      with hp | hu
    · have hnm : c ∉ lam.cells \ (peelOneShape T).cells := fun h ↦ by
        rw [peelOneShape] at h; exact (mem_sfd.mp h).2 (by simp [hp])
      rw [ite_eq_right hnm, hp]
    · have hm : c ∈ lam.cells \ (peelOneShape T).cells := mem_sfd.mpr ⟨hc, by simp [hu]⟩
      rw [ite_eq_left hm, hu]
  right_inv := fun ⟨ν, hvert, hhor⟩ ↦ Subtype.ext <| by
    change peelOneShape (stripToWAT hvert hhor) = ν; rw [peelOneShape]
    exact fd_eq hvert.le hhor.le fun c hc ↦ by
      rw [stripToWAT_e]; by_cases hν : c ∈ ν <;> simp [(mem_sc.mp hc).1, hν]

@[simp] theorem boundedWATOneEquivStrip_symm_entry {μ lam : YoungDiagram} (hle : μ ≤ lam)
    (x : {ν : YoungDiagram // ν.IsVerticalStrip μ ∧ lam.InterlacedBy ν}) (c : ℕ × ℕ) :
    ((boundedWATOneEquivStrip hle).symm x).entry c =
      if c ∈ lam.cells \ x.1.cells then unprimed 0 else primed 0 := (rfl)

/-! ### 2. Vertical-horizontal strip commutation (`vhSum = hvSum`) -/

private lemma sum_transpose_subdiagrams {A : Type*} [AddCommMonoid A] (μ lam : YoungDiagram)
    (g : YoungDiagram → A) : ∑ ν ∈ lam.transpose.subdiagrams.filter (μ.transpose ≤ ·), g ν =
      ∑ ν ∈ lam.subdiagrams.filter (μ ≤ ·), g ν.transpose :=
  sum_bij (fun ν _ ↦ ν.transpose) (fun _ hν ↦ let ⟨h1, h2⟩ := mem_filter.mp hν
    mem_filter.mpr
      ⟨mem_subdiagrams.mpr (transpose_le_iff.mp (by simpa using mem_subdiagrams.mp h1)),
       transpose_le_iff.mp (by simpa using h2)⟩)
    (fun _ _ _ _ h ↦ by simpa using congrArg YoungDiagram.transpose h)
    (fun ν hν ↦ let ⟨h1, h2⟩ := mem_filter.mp hν
      ⟨ν.transpose, mem_filter.mpr ⟨mem_subdiagrams.mpr (transpose_mono (mem_subdiagrams.mp h1)),
        transpose_mono h2⟩, transpose_transpose ν⟩)
    fun _ _ ↦ by simp only [transpose_transpose]

section Vh
variable {A : Type*} [CommSemiring A]
/-- Single-step weighted sum over `ν` with `ν / μ` vertical strip and `lam / ν` horizontal strip. -/
noncomputable def vhSum (μ lam : YoungDiagram) (t u : A) : A :=
  ∑ ν ∈ lam.subdiagrams.filter (μ ≤ ·),
    if ν.IsVerticalStrip μ ∧ lam.InterlacedBy ν then
      t ^ (ν.card - μ.card) * u ^ (lam.card - ν.card) else 0

/-- Single-step weighted sum over `ν` with `ν / μ` horizontal strip and `lam / ν` vertical strip. -/
noncomputable def hvSum (μ lam : YoungDiagram) (t u : A) : A :=
  ∑ ν ∈ lam.subdiagrams.filter (μ ≤ ·),
    if ν.InterlacedBy μ ∧ lam.IsVerticalStrip ν then
      u ^ (ν.card - μ.card) * t ^ (lam.card - ν.card) else 0

theorem vhSum_def (μ lam : YoungDiagram) (t u : A) : vhSum μ lam t u =
    ∑ ν ∈ lam.subdiagrams.filter (μ ≤ ·), if ν.IsVerticalStrip μ ∧ lam.InterlacedBy ν then
      t ^ (ν.card - μ.card) * u ^ (lam.card - ν.card) else 0 := (rfl)

theorem hvSum_def (μ lam : YoungDiagram) (t u : A) : hvSum μ lam t u =
    ∑ ν ∈ lam.subdiagrams.filter (μ ≤ ·), if ν.InterlacedBy μ ∧ lam.IsVerticalStrip ν then
      u ^ (ν.card - μ.card) * t ^ (lam.card - ν.card) else 0 := (rfl)

/-- `hvSum` is the transpose of `vhSum` with the two weights swapped. -/
theorem hvSum_eq_vhSum_transpose (μ lam : YoungDiagram) (t u : A) :
    hvSum μ lam t u = vhSum μ.transpose lam.transpose u t := by
  rw [hvSum_def, vhSum_def, sum_transpose_subdiagrams]
  refine sum_congr rfl fun ν _ ↦ ?_
  have h1 : ν.InterlacedBy μ ↔ ν.transpose.IsVerticalStrip μ.transpose := by
    rw [isVerticalStrip_iff_interlacedBy_transpose, transpose_transpose, transpose_transpose]
  simp only [h1, isVerticalStrip_iff_interlacedBy_transpose, card_transpose]

private lemma vhSum_eq_sum_wat {μ lam : YoungDiagram} (h : μ ≤ lam) (t u : A) : vhSum μ lam t u =
    ∑ T : BoundedWAT 1 (lam.cells \ μ.cells),
      t ^ ((peelOneShape T).card - μ.card) * u ^ (lam.card - (peelOneShape T).card) := by
  classical
  let s := (lam.subdiagrams.filter (μ ≤ ·)).filter fun ν ↦ ν.IsVerticalStrip μ ∧ lam.InterlacedBy ν
  have hms : ∀ ν, ν ∈ s ↔ ν.IsVerticalStrip μ ∧ lam.InterlacedBy ν := fun ν ↦ by
    simp only [s, mem_filter, mem_subdiagrams]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨⟨h.2.le, h.1.le⟩, h⟩⟩
  let _ : Fintype {ν : YoungDiagram // ν.IsVerticalStrip μ ∧ lam.InterlacedBy ν} :=
    Fintype.ofEquiv _ (boundedWATOneEquivStrip h)
  rw [vhSum_def, ← sum_filter, sum_subtype s hms, ← Equiv.sum_comp (boundedWATOneEquivStrip h)]
  exact Fintype.sum_congr _ _ fun _ ↦ rfl

/-- Closed-form evaluation of `vhSum` when `μ ≤ lam` and `lam \ μ` is `2×2`-free. -/
theorem vhSum_eq_of_not_containsTwoByTwo {μ lam : YoungDiagram} (hle : μ ≤ lam)
    (hfree : ¬ ContainsTwoByTwo (lam.cells \ μ.cells)) (t u : A) : vhSum μ lam t u =
      t ^ (vertEdges (lam.cells \ μ.cells)).card * u ^ (horizEdges (lam.cells \ μ.cells)).card *
        (t + u) ^ ((lam.cells \ μ.cells).card - (vertEdges (lam.cells \ μ.cells)).card -
          (horizEdges (lam.cells \ μ.cells)).card) := by
  classical
  set S := lam.cells \ μ.cells; set F := S \ (vertEdges S ∪ horizEdges S)
  have hconv : IsSkewDiagram S := isSkewDiagram_sdiff μ lam
  have hdisj := disjoint_vertEdges_horizEdges hconv hfree
  have hsub : vertEdges S ∪ horizEdges S ⊆ S :=
    union_subset (vertEdges_subset S) (horizEdges_subset S)
  have hcardF : F.card = S.card - (vertEdges S).card - (horizEdges S).card := by
    rw [card_sdiff_of_subset hsub, card_union_of_disjoint hdisj, Nat.sub_add_eq]
  have hprod (T : BoundedWAT 1 S) :
      t ^ ((peelOneShape T).card - μ.card) * u ^ (lam.card - (peelOneShape T).card) =
        ∏ c ∈ S, if (T.entry c).isUnprimed then u else t := by
    rw [prod_ite, prod_const, prod_const, mul_comm (t ^ _)]; congr 1
    · congr 1; change lam.cells.card - (peelOneShape T).cells.card = _
      rw [← card_sdiff_of_subset (cells_subset_iff.mpr (show peelOneShape T ≤ lam from fd_r hle))]
      congr 1; ext c; simp only [peelOneShape, fd, S, mem_sdiff, mem_union, mem_filter]
      cases (T.entry c).isUnprimed <;> simp; tauto
    · congr 1; change (peelOneShape T).cells.card - μ.cells.card = _
      rw [← card_sdiff_of_subset (cells_subset_iff.mpr (show μ ≤ peelOneShape T from fd_l))]
      congr 1; ext c; simp only [peelOneShape, fd, S, mem_sdiff, mem_union, mem_filter]
      cases (T.entry c).isUnprimed <;> simp; tauto
  have hsplit (T : BoundedWAT 1 S) : (∏ c ∈ S, if (T.entry c).isUnprimed then u else t) =
      t ^ (vertEdges S).card * u ^ (horizEdges S).card *
        ∏ c : ↥F, if (T.entry c.1).isUnprimed then u else t := by
    rw [← prod_sdiff hsub, prod_union hdisj, ← prod_coe_sort F, mul_comm]
    have hv : ∏ c ∈ vertEdges S, (if (T.entry c).isUnprimed then u else t) =
        t ^ (vertEdges S).card := by
      rw [← prod_const]; exact prod_congr rfl fun c hc ↦ by
        simp [entry_eq_primed_zero_of_mem_vertEdges T hc]
    have hh : ∏ c ∈ horizEdges S, (if (T.entry c).isUnprimed then u else t) =
        u ^ (horizEdges S).card := by
      rw [← prod_const]; exact prod_congr rfl fun c hc ↦ by
        simp [entry_eq_unprimed_zero_of_mem_horizEdges T hc]
    rw [hv, hh]
  rw [vhSum_eq_sum_wat hle]; simp_rw [hprod, hsplit, ← mul_sum]
  have hsum : (∑ T : BoundedWAT 1 S, ∏ c : ↥F, if (T.entry c.1).isUnprimed then u else t) =
      ∑ f : ↥F → Bool, ∏ c : ↥F, if f c then u else t :=
    Fintype.sum_equiv (boundedWATOneEquiv hconv hfree) _ _ fun _ ↦ by simp
  have hps : (∏ _c : ↥F, ∑ b : Bool, if b then u else t) =
      ∑ f : ↥F → Bool, ∏ c : ↥F, if f c then u else t := by
    simpa only [Fintype.piFinset_univ] using
      (Fintype.prod_sum (fun (_ : ↥F) (b : Bool) ↦ if b then u else t))
  rw [hsum, ← hps, prod_const, card_univ, Fintype.card_coe, hcardF]; simp [add_comm]

/-- If `lam \ μ` contains a `2×2` block, `vhSum μ lam t u = 0`. -/
theorem vhSum_eq_zero_of_containsTwoByTwo {μ lam : YoungDiagram}
    (h : ContainsTwoByTwo (lam.cells \ μ.cells)) (t u : A) : vhSum μ lam t u = 0 := by
  rw [vhSum_def]; exact sum_eq_zero fun ν _ ↦ ite_eq_right fun ⟨hvert, hhor⟩ ↦
    (isEmpty_boundedWAT_one_of_containsTwoByTwo h).false
      ((boundedWATOneEquivStrip (hvert.le.trans hhor.le)).symm ⟨ν, hvert, hhor⟩)

private lemma containsTwoByTwo_transpose_iff (μ lam : YoungDiagram) :
    ContainsTwoByTwo (lam.transpose.cells \ μ.transpose.cells) ↔
      ContainsTwoByTwo (lam.cells \ μ.cells) := by
  simp only [containsTwoByTwo_def]
  constructor <;> rintro ⟨i, j, h00, h01, h10, h11⟩ <;>
    exact ⟨j, i, by simpa [mem_sc, mem_transpose] using h00,
      by simpa [mem_sc, mem_transpose] using h10, by simpa [mem_sc, mem_transpose] using h01,
      by simpa [mem_sc, mem_transpose] using h11⟩

private lemma card_vertEdges_transpose (μ lam : YoungDiagram) :
    (vertEdges (lam.transpose.cells \ μ.transpose.cells)).card =
      (horizEdges (lam.cells \ μ.cells)).card := by
  refine card_bij (fun c _ ↦ (c.2, c.1 + 1)) (fun ⟨a, b⟩ hc ↦ ?_) (fun _ _ _ _ h ↦ ?_) fun c hc ↦ ?_
  · obtain ⟨h1, h2⟩ := mem_vertEdges.mp hc; simp only [mem_sc, mem_transpose, Prod.swap] at h1 h2
    exact mem_horizEdges.mpr ⟨mem_sc.mpr h2, Nat.succ_pos a,
      by simpa only [Nat.add_sub_cancel] using mem_sc.mpr h1⟩
  · have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h; dsimp at h1 h2; ext <;> omega
  · obtain ⟨hcS, hp, hleft⟩ := mem_horizEdges.mp hc
    refine ⟨(c.2 - 1, c.1), mem_vertEdges.mpr ⟨by simpa [mem_sc, mem_transpose] using hleft, ?_⟩,
      Prod.ext rfl (Nat.sub_add_cancel hp)⟩
    rw [show (c.2 - 1 + 1, c.1) = c.swap from Prod.ext (Nat.sub_add_cancel hp) rfl]
    simpa [mem_sc, mem_transpose] using hcS

/-- **Vertical-horizontal strip commutation**: over every commutative semiring `A` and for all
Young diagrams `μ, lam`, `vhSum μ lam t u = hvSum μ lam t u`. -/
theorem vhSum_eq_hvSum (μ lam : YoungDiagram) (t u : A) : vhSum μ lam t u = hvSum μ lam t u := by
  rw [hvSum_eq_vhSum_transpose]
  by_cases hle : μ ≤ lam
  · by_cases htwo : ContainsTwoByTwo (lam.cells \ μ.cells)
    · rw [vhSum_eq_zero_of_containsTwoByTwo htwo,
        vhSum_eq_zero_of_containsTwoByTwo ((containsTwoByTwo_transpose_iff μ lam).mpr htwo)]
    · have htwo' := mt (containsTwoByTwo_transpose_iff μ lam).mp htwo
      have hcardH : (horizEdges (lam.transpose.cells \ μ.transpose.cells)).card =
          (vertEdges (lam.cells \ μ.cells)).card := by
        simpa only [transpose_transpose] using
          (card_vertEdges_transpose μ.transpose lam.transpose).symm
      rw [vhSum_eq_of_not_containsTwoByTwo hle htwo,
        vhSum_eq_of_not_containsTwoByTwo (transpose_mono hle) htwo',
        card_vertEdges_transpose, hcardH, card_sdiff_of_subset (cells_subset_iff.mpr hle),
        card_sdiff_of_subset (cells_subset_iff.mpr (transpose_mono hle))]
      change _ = u ^ _ * t ^ _ * (u + t) ^ (lam.transpose.card - μ.transpose.card - _ - _)
      rw [card_transpose, card_transpose, add_comm u t, show lam.card - μ.card -
        (horizEdges (lam.cells \ μ.cells)).card - (vertEdges (lam.cells \ μ.cells)).card =
        lam.card - μ.card - (vertEdges (lam.cells \ μ.cells)).card -
        (horizEdges (lam.cells \ μ.cells)).card from by omega]; ring
  · rw [vhSum_def, vhSum_def, subdiag_empty hle, subdiag_empty (mt transpose_le_iff.mp hle),
      sum_empty, sum_empty]

@[simp] theorem vhSum_self (μ : YoungDiagram) (t u : A) : vhSum μ μ t u = 1 := by
  have hs : μ.subdiagrams.filter (μ ≤ ·) = {μ} := by ext ν; simp [le_antisymm_iff]
  rw [vhSum_def, hs, sum_singleton, ite_eq_left ⟨isVerticalStrip_iff_forall_row_eq.mpr
    ⟨le_rfl, by simp⟩, interlacedBy_iff_forall_col_eq.mpr ⟨le_rfl, by simp⟩⟩]; simp

@[simp] theorem hvSum_self (μ : YoungDiagram) (t u : A) : hvSum μ μ t u = 1 := by
  rw [← vhSum_eq_hvSum, vhSum_self]
end Vh

/-! ### 3. Strip-peeling recurrences -/

private lemma monomial_glue_eq {N : ℕ} {R : Type*} [CommSemiring R] {μ ν lam : YoungDiagram}
    (hμν : μ ≤ ν) (hνlam : ν ≤ lam) (f g : ℕ × ℕ → ℕ)
    (hf_lt : ∀ c ∈ ν.cells \ μ.cells, f c < N) (hg_in : ∀ c ∈ ν.cells \ μ.cells, g c = f c)
    (hg_out : ∀ c ∈ lam.cells \ ν.cells, g c = N) (wf : Fin N →₀ ℕ) (wg : Fin (N + 1) →₀ ℕ)
    (hwf : ∀ i : Fin N, wf i = ((ν.cells \ μ.cells).filter fun c ↦ f c = i).card)
    (hwg : ∀ k : Fin (N + 1), wg k = ((lam.cells \ μ.cells).filter fun c ↦ g c = k).card) :
    monomial wg (1 : R) = rename Fin.castSucc (monomial wf 1) *
      X (Fin.last N) ^ (lam.card - ν.card) := by
  rw [rename_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
  refine congrArg (fun d ↦ monomial d (1 : R)) (Finsupp.ext fun k ↦ ?_)
  rw [Finsupp.add_apply, hwg]; refine Fin.lastCases ?_ (fun i ↦ ?_) k
  · rw [Finsupp.mapDomain_of_notMem_range _ _ (by simp), zero_add, Finsupp.single_eq_same,
      ← card_sdiff_of_subset (cells_subset_iff.mpr hνlam)]
    refine congrArg Finset.card (ext fun c ↦ ?_); simp only [mem_filter, mem_sc, Fin.val_last]
    refine ⟨fun ⟨⟨hl, hm⟩, hv⟩ ↦ ⟨hl, fun hν ↦ ?_⟩,
      fun ⟨hl, hn⟩ ↦ ⟨⟨hl, fun hm ↦ hn (hμν hm)⟩, hg_out c (mem_sc.mpr ⟨hl, hn⟩)⟩⟩
    have hc := mem_sc.mpr ⟨hν, hm⟩; rw [hg_in c hc] at hv; exact absurd hv (hf_lt c hc).ne
  · rw [Finsupp.mapDomain_apply' Set.univ wf (Set.subset_univ _) (Fin.castSucc_injective N).injOn
        (Set.mem_univ i), Finsupp.single_eq_of_ne (Fin.castSucc_ne_last i), add_zero, hwf]
    refine congrArg Finset.card (ext fun c ↦ ?_); simp only [mem_filter, mem_sc, Fin.val_castSucc]
    refine ⟨fun ⟨⟨hl, hm⟩, hv⟩ ↦ ?_,
      fun ⟨⟨hν, hm⟩, hv⟩ ↦ ⟨⟨hνlam hν, hm⟩, (hg_in c (mem_sc.mpr ⟨hν, hm⟩)).trans hv⟩⟩
    by_cases hν : c ∈ ν
    · exact ⟨⟨hν, hm⟩, (hg_in c (mem_sc.mpr ⟨hν, hm⟩)).symm.trans hv⟩
    · rw [hg_out c (mem_sc.mpr ⟨hl, hν⟩)] at hv; have := i.isLt; omega

/-- `TauCeti.skewSchurPoly 0 R μ lam` equals `1` if `μ = lam` and `0` otherwise. -/
theorem skewSchurPoly_zero (R : Type*) [CommSemiring R] (μ lam : YoungDiagram) :
    skewSchurPoly 0 R μ lam = if μ = lam then 1 else 0 := by
  by_cases h : μ = lam
  · subst h; simp
  · rw [ite_eq_right h]
    have : IsEmpty (BoundedSkewSSYT 0 μ lam) := ⟨fun T ↦ by
      obtain ⟨_, hc⟩ := nonempty_iff_ne_empty.mpr fun he ↦
        h (le_antisymm T.1.le (cells_subset_iff.mp (sdiff_eq_empty_iff_subset.mp he)))
      exact Nat.not_lt_zero _ (T.entry_lt hc)⟩
    simp [TauCeti.skewSchurPoly_eq_sum]

private def peelSSYT {N : ℕ} {μ lam : YoungDiagram} (T : BoundedSkewSSYT (N + 1) μ lam) :
    YoungDiagram :=
  fd μ lam (fun c ↦ T.1 c.1 c.2 < N) fun c₁ c₂ _ h₂ hc hlt ↦ by
    have hl := (mem_sc.mp h₂).1
    have hc' : T.1 c₁.1 c₂.2 ≤ T.1 c₂.1 c₂.2 := hc.1.eq_or_lt.elim (fun he ↦ by rw [he]) fun h' ↦
      if hm : (c₁.1, c₂.2) ∈ μ then by rw [T.1.zeros_of_mem_inner hm]; exact Nat.zero_le _
      else (T.1.col_strict h' hm hl).le
    exact ((T.1.row_weak_of_le hc.2 (lam.up_left_mem hc.1 le_rfl hl)).trans hc').trans_lt hlt

private def glueSSYT {N : ℕ} {μ ν lam : YoungDiagram} (hle : μ ≤ lam) (hμν : μ ≤ ν)
    (hhor : lam.InterlacedBy ν) (U : BoundedSkewSSYT N μ ν) : BoundedSkewSSYT (N + 1) μ lam :=
  ⟨{ entry := fun i j ↦
      if (i, j) ∈ ν.cells \ μ.cells then U.1 i j else if (i, j) ∈ lam.cells \ ν.cells then N else 0
     le := hle
     row_weak' := fun {i j₁ j₂} hj h₁ h₂ ↦ by
      by_cases h2 : (i, j₂) ∈ ν
      · obtain ⟨a, b⟩ := up_left_sdiff le_rfl hj.le h₁ h2
        rw [ite_eq_left a, ite_eq_left b]; exact U.1.row_weak hj h2
      · rw [ite_eq_right (nmem_sc h2), ite_eq_left (mem_sc.mpr ⟨h₂, h2⟩)]
        by_cases h1 : (i, j₁) ∈ ν
        · have hm := mem_sc.mpr ⟨h1, h₁⟩; rw [ite_eq_left hm]; exact (U.entry_lt hm).le
        · rw [ite_eq_right (nmem_sc h1),
            ite_eq_left (mem_sc.mpr ⟨lam.up_left_mem le_rfl hj.le h₂, h1⟩)]
     col_strict' := fun {i₁ i₂ j} hi h₁ h₂ ↦ by
      by_cases h2 : (i₂, j) ∈ ν
      · obtain ⟨a, b⟩ := up_left_sdiff hi.le le_rfl h₁ h2
        rw [ite_eq_left a, ite_eq_left b]; exact U.1.col_strict hi h₁ h2
      · have hm := mem_sc.mpr ⟨hhor.mem_of_lt hi h₂, h₁⟩
        rw [ite_eq_left hm, ite_eq_right (nmem_sc h2), ite_eq_left (mem_sc.mpr ⟨h₂, h2⟩)]
        exact U.entry_lt hm
     zeros_inner' := fun hc ↦ by
      rw [ite_eq_right fun h ↦ (mem_sc.mp h).2 hc, ite_eq_right fun h ↦ (mem_sc.mp h).2 (hμν hc)]
     zeros' := fun hc ↦ by
      rw [ite_eq_right fun h ↦ hc (hhor.le (mem_sc.mp h).1),
        ite_eq_right fun h ↦ hc (mem_sc.mp h).1] },
   fun _ _ _ ↦ by
    change (if _ ∈ ν.cells \ μ.cells then U.1 _ _ else if _ ∈ lam.cells \ ν.cells then N else 0) < _
    split_ifs with h1 _ <;> [exact (U.entry_lt h1).trans (Nat.lt_succ_self N); omega; omega]⟩

private lemma glueSSYT_e {N : ℕ} {μ ν lam : YoungDiagram} (hle : μ ≤ lam) (hμν : μ ≤ ν)
    (hhor : lam.InterlacedBy ν) (U : BoundedSkewSSYT N μ ν) (i j : ℕ) :
    (glueSSYT hle hμν hhor U).1 i j = if (i, j) ∈ ν.cells \ μ.cells then U.1 i j
      else if (i, j) ∈ lam.cells \ ν.cells then N else 0 := rfl

private def restrictSSYT {N : ℕ} {μ lam : YoungDiagram} (hle : μ ≤ lam)
    (T : BoundedSkewSSYT (N + 1) μ lam) : BoundedSkewSSYT N μ (peelSSYT T) :=
  ⟨{ entry := fun i j ↦ if (i, j) ∈ (peelSSYT T).cells \ μ.cells then T.1 i j else 0
     le := fd_l
     row_weak' := fun hj h₁ h₂ ↦ by
      obtain ⟨a, b⟩ := up_left_sdiff le_rfl hj.le h₁ h₂
      rw [ite_eq_left a, ite_eq_left b]; exact T.1.row_weak hj (fd_r hle h₂)
     col_strict' := fun hi h₁ h₂ ↦ by
      obtain ⟨a, b⟩ := up_left_sdiff hi.le le_rfl h₁ h₂
      rw [ite_eq_left a, ite_eq_left b]; exact T.1.col_strict hi h₁ (fd_r hle h₂)
     zeros_inner' := fun hc ↦ ite_eq_right fun h ↦ (mem_sc.mp h).2 hc
     zeros' := fun hc ↦ ite_eq_right fun h ↦ hc (mem_sc.mp h).1 },
   fun _ _ hc ↦ by
    change (if _ ∈ (peelSSYT T).cells \ μ.cells then T.1 _ _ else 0) < N
    rw [ite_eq_left hc]; rw [peelSSYT] at hc; exact (mem_fd.mp hc).2⟩

private lemma restrictSSYT_e {N : ℕ} {μ lam : YoungDiagram} (hle : μ ≤ lam)
    (T : BoundedSkewSSYT (N + 1) μ lam) (i j : ℕ) :
    (restrictSSYT hle T).1 i j = if (i, j) ∈ (peelSSYT T).cells \ μ.cells then T.1 i j else 0 := rfl

/-- One-variable strip-peeling recurrence for `TauCeti.skewSchurPoly`. -/
theorem skewSchurPoly_succ (N : ℕ) (R : Type*) [CommSemiring R] (μ lam : YoungDiagram) :
    skewSchurPoly (N + 1) R μ lam = ∑ ν ∈ lam.subdiagrams.filter (μ ≤ ·),
      if lam.InterlacedBy ν then
        rename Fin.castSucc (skewSchurPoly N R μ ν) * X (Fin.last N) ^ (lam.card - ν.card)
      else 0 := by
  classical
  by_cases hle : μ ≤ lam
  · set idx := (lam.subdiagrams.filter (μ ≤ ·)).filter (lam.InterlacedBy ·)
    rw [← sum_filter]
    let peelEq : BoundedSkewSSYT (N + 1) μ lam ≃
        Σ ν : {ν : YoungDiagram // ν ∈ idx}, BoundedSkewSSYT N μ ν.1 :=
      { toFun := fun T ↦
          have hhor : lam.InterlacedBy (peelSSYT T) := interlacedBy_iff_forall_col_eq.mpr
            ⟨fd_r hle, fun _ _ j h₁ h₂ ↦
              eq_of_not_lt (fun x ↦ (x, j) ∈ lam.cells \ (peelSSYT T).cells) h₁ h₂
                fun a b ha hb hlt ↦ by
                  rw [peelSSYT] at ha hb
                  obtain ⟨haS, haN⟩ := mem_sfd.mp ha; obtain ⟨hbS, _⟩ := mem_sfd.mp hb
                  have h1 : T.1 b j < N + 1 := T.entry_lt hbS
                  have h2 := T.1.col_strict hlt (mem_sc.mp haS).2 (mem_sc.mp hbS).1
                  have h3 : ¬ T.1 a j < N := haN; omega⟩
          ⟨⟨peelSSYT T, mem_filter.mpr ⟨mem_filter.mpr
            ⟨mem_subdiagrams.mpr (fd_r hle), fd_l⟩, hhor⟩⟩, restrictSSYT hle T⟩
        invFun := fun ⟨⟨_, hν⟩, U⟩ ↦
          glueSSYT hle (mem_filter.mp (mem_filter.mp hν).1).2 (mem_filter.mp hν).2 U
        left_inv := fun T ↦ BoundedSkewSSYT.ext fun i j hc ↦ by
          rw [glueSSYT_e, restrictSSYT_e]; have := T.entry_lt hc
          by_cases hN : T.1 i j < N
          · have hm : (i, j) ∈ (peelSSYT T).cells \ μ.cells := mem_fd.mpr ⟨hc, hN⟩
            rw [ite_eq_left hm, ite_eq_left hm]
          · have hnm : (i, j) ∉ (peelSSYT T).cells \ μ.cells := fun h ↦ by
              rw [peelSSYT] at h; exact hN (mem_fd.mp h).2
            have hd : (i, j) ∈ lam.cells \ (peelSSYT T).cells := mem_sfd.mpr ⟨hc, hN⟩
            rw [ite_eq_right hnm, ite_eq_left hd]; omega
        right_inv := fun ⟨⟨ν, hν⟩, U⟩ ↦ by
          have hhor : lam.InterlacedBy ν := (mem_filter.mp hν).2
          have hμν : μ ≤ ν := (mem_filter.mp (mem_filter.mp hν).1).2
          have heq : peelSSYT (glueSSYT hle hμν hhor U) = ν := fd_eq hμν hhor.le fun c hc ↦ by
            obtain ⟨hl, hm⟩ := mem_sc.mp hc; rw [glueSSYT_e]
            by_cases hνc : c ∈ ν
            · rw [ite_eq_left (mem_sc.mpr ⟨hνc, hm⟩)]; simp [hνc, U.entry_lt (mem_sc.mpr ⟨hνc, hm⟩)]
            · rw [ite_eq_right (nmem_sc hνc), ite_eq_left (mem_sc.mpr ⟨hl, hνc⟩)]; simp [hνc]
          refine Sigma.ext (Subtype.ext heq) ?_
          have hsub : ∀ {ρ} (hρ : ρ = ν) {A : BoundedSkewSSYT N μ ρ},
              (∀ i j, (i, j) ∈ ρ.cells \ μ.cells → A.1 i j = U.1 i j) → HEq A U := by
            rintro ρ rfl A hA; exact heq_of_eq (BoundedSkewSSYT.ext hA)
          refine hsub heq fun i j hc ↦ ?_
          have hc' : (i, j) ∈ ν.cells \ μ.cells := by rwa [heq] at hc
          rw [restrictSSYT_e, ite_eq_left hc, glueSSYT_e, ite_eq_left hc'] }
    rw [TauCeti.skewSchurPoly_eq_sum, ← Equiv.sum_comp peelEq.symm, Fintype.sum_sigma]
    conv_rhs => rw [sum_subtype idx (fun _ ↦ Iff.rfl)]
    refine Fintype.sum_congr _ _ fun ⟨ν, hν⟩ ↦ ?_
    have hhor := (mem_filter.mp hν).2; have hμν := (mem_filter.mp (mem_filter.mp hν).1).2
    rw [TauCeti.skewSchurPoly_eq_sum, map_sum, sum_mul]
    refine Fintype.sum_congr _ _ fun U ↦ monomial_glue_eq hμν hhor.le
      (fun c ↦ U.1 c.1 c.2) (fun c ↦ (glueSSYT hle hμν hhor U).1 c.1 c.2)
      (fun _ hc ↦ U.entry_lt hc) (fun _ hc ↦ by rw [glueSSYT_e, ite_eq_left hc])
      (fun _ hc ↦ by rw [glueSSYT_e, ite_eq_right (nmem_sc (mem_sc.mp hc).2), ite_eq_left hc])
      U.weight (glueSSYT hle hμν hhor U).weight
      (fun _ ↦ by rw [BoundedSkewSSYT.weight_apply,
        TauCeti.SkewSemistandardYoungTableau.content_apply])
      (fun _ ↦ by rw [BoundedSkewSSYT.weight_apply,
        TauCeti.SkewSemistandardYoungTableau.content_apply])
  · rw [TauCeti.skewSchurPoly_eq_zero_of_not_le hle, subdiag_empty hle, sum_empty]

/-- Transpose version of `skewSchurPoly_succ`, splitting along vertical strips `lam / ν`. -/
theorem skewSchurPoly_transpose_succ (N : ℕ) (R : Type*) [CommSemiring R] (μ lam : YoungDiagram) :
    skewSchurPoly (N + 1) R μ.transpose lam.transpose = ∑ ν ∈ lam.subdiagrams.filter (μ ≤ ·),
      if lam.IsVerticalStrip ν then
        rename Fin.castSucc (skewSchurPoly N R μ.transpose ν.transpose) *
          X (Fin.last N) ^ (lam.card - ν.card) else 0 := by
  rw [skewSchurPoly_succ, sum_transpose_subdiagrams]
  exact sum_congr rfl fun _ _ ↦ by
    simp only [card_transpose, isVerticalStrip_iff_interlacedBy_transpose]

private lemma rerank_wa {a b : SignedLetter} {r m : ℕ} {flag : Bool}
    (ha : a.rank = r) (hb : b.rank = r) (h : a ≤ b ∧ (a = b → a.isUnprimed = flag)) :
    (⟨m, a.isUnprimed⟩ : SignedLetter) ≤ ⟨m, b.isUnprimed⟩ ∧
      ((⟨m, a.isUnprimed⟩ : SignedLetter) = ⟨m, b.isUnprimed⟩ → a.isUnprimed = flag) := by
  refine ⟨?_, fun heq ↦ ?_⟩
  · rw [SignedLetter.le_iff] at h ⊢; rcases h.1 with _ | ⟨_, hle⟩; · omega
    exact .inr ⟨rfl, hle⟩
  · have hb' := congrArg SignedLetter.isUnprimed heq
    exact h.2 (SignedLetter.ext (ha.trans hb.symm) hb')

private def peelWAT {N : ℕ} {μ lam : YoungDiagram} (T : BoundedWAT (N + 1) (lam.cells \ μ.cells)) :
    YoungDiagram :=
  fd μ lam (fun c ↦ (T.entry c).rank < N) fun _ _ h₁ h₂ hc hlt ↦
    (SignedLetter.rank_le_of_le
      (T.isWeaklyAmenable.entry_le_of_le (isSkewDiagram_sdiff μ lam) h₁ h₂ hc)).trans_lt hlt

private lemma glueWAT_step {N : ℕ} {μ ρ lam : YoungDiagram}
    {U : BoundedWAT N (ρ.cells \ μ.cells)} {W : BoundedWAT 1 (lam.cells \ ρ.cells)}
    {c₁ c₂ : ℕ × ℕ} {flag : Bool} (hle : c₁ ≤ c₂)
    (h₁ : c₁ ∈ lam.cells \ μ.cells) (h₂ : c₂ ∈ lam.cells \ μ.cells)
    (hU : c₁ ∈ ρ.cells \ μ.cells → c₂ ∈ ρ.cells \ μ.cells →
      U.entry c₁ ≤ U.entry c₂ ∧ (U.entry c₁ = U.entry c₂ → (U.entry c₁).isUnprimed = flag))
    (hW : c₁ ∈ lam.cells \ ρ.cells → c₂ ∈ lam.cells \ ρ.cells →
      W.entry c₁ ≤ W.entry c₂ ∧ (W.entry c₁ = W.entry c₂ → (W.entry c₁).isUnprimed = flag)) :
    let e c := if c ∈ ρ.cells \ μ.cells then U.entry c
      else if c ∈ lam.cells \ ρ.cells then ⟨N, (W.entry c).isUnprimed⟩ else primed 0
    e c₁ ≤ e c₂ ∧ (e c₁ = e c₂ → (e c₁).isUnprimed = flag) := by
  intro e; dsimp only [e]; obtain ⟨h1l, h1m⟩ := mem_sc.mp h₁; obtain ⟨h2l, h2m⟩ := mem_sc.mp h₂
  by_cases h2ρ : c₂ ∈ ρ
  · have a := mem_sc.mpr ⟨ρ.isLowerSet hle h2ρ, h1m⟩; have b := mem_sc.mpr ⟨h2ρ, h2m⟩
    rw [ite_eq_left a, ite_eq_left b]; exact hU a b
  · have d2 := mem_sc.mpr ⟨h2l, h2ρ⟩; rw [ite_eq_right (nmem_sc h2ρ), ite_eq_left d2]
    by_cases h1ρ : c₁ ∈ ρ
    · have a := mem_sc.mpr ⟨h1ρ, h1m⟩; rw [ite_eq_left a]
      have hlt : U.entry c₁ < ⟨N, (W.entry c₂).isUnprimed⟩ :=
        SignedLetter.lt_of_rank_lt (U.rank_lt a)
      exact ⟨hlt.le, fun heq ↦ absurd heq hlt.ne⟩
    · have d1 := mem_sc.mpr ⟨h1l, h1ρ⟩; rw [ite_eq_right (nmem_sc h1ρ), ite_eq_left d1]
      exact rerank_wa (Nat.lt_one_iff.mp (W.rank_lt d1)) (Nat.lt_one_iff.mp (W.rank_lt d2))
        (hW d1 d2)

private def glueWAT {N : ℕ} {μ ρ lam : YoungDiagram} (hμρ : μ ≤ ρ) (hρlam : ρ ≤ lam)
    (U : BoundedWAT N (ρ.cells \ μ.cells)) (W : BoundedWAT 1 (lam.cells \ ρ.cells)) :
    BoundedWAT (N + 1) (lam.cells \ μ.cells) where
  entry c := if c ∈ ρ.cells \ μ.cells then U.entry c
    else if c ∈ lam.cells \ ρ.cells then ⟨N, (W.entry c).isUnprimed⟩ else primed 0
  isWeaklyAmenable := (isWeaklyAmenable_def _ _).mpr
    ⟨fun _ _ _ h₁ h₂ hj ↦ glueWAT_step ⟨le_rfl, hj.le⟩ h₁ h₂
        (fun a b ↦ U.isWeaklyAmenable.row a b hj) (fun a b ↦ W.isWeaklyAmenable.row a b hj),
     fun _ _ _ h₁ h₂ hi ↦ glueWAT_step ⟨hi.le, le_rfl⟩ h₁ h₂
        (fun a b ↦ U.isWeaklyAmenable.col a b hi) (fun a b ↦ W.isWeaklyAmenable.col a b hi)⟩
  out_of_bounds {c} hc := by
    rw [ite_eq_right fun h ↦ hc (sdiff_subset_sdiff (cells_subset_iff.mpr hρlam) le_rfl h),
      ite_eq_right fun h ↦ hc (mem_sc.mpr ⟨(mem_sc.mp h).1, fun hm ↦ (mem_sc.mp h).2 (hμρ hm)⟩)]
  rank_lt _ := by
    split_ifs with h1 _ <;> [exact (U.rank_lt h1).trans (Nat.lt_succ_self N); simp; simp]

private lemma glueWAT_e {N : ℕ} {μ ρ lam : YoungDiagram} (hμρ : μ ≤ ρ) (hρlam : ρ ≤ lam)
    (U : BoundedWAT N (ρ.cells \ μ.cells)) (W : BoundedWAT 1 (lam.cells \ ρ.cells)) (c : ℕ × ℕ) :
    (glueWAT hμρ hρlam U W).entry c = if c ∈ ρ.cells \ μ.cells then U.entry c
      else if c ∈ lam.cells \ ρ.cells then ⟨N, (W.entry c).isUnprimed⟩ else primed 0 := rfl

private def splitWAT {N : ℕ} {μ lam : YoungDiagram} (hle : μ ≤ lam)
    (T : BoundedWAT (N + 1) (lam.cells \ μ.cells)) :
    BoundedWAT N ((peelWAT T).cells \ μ.cells) × BoundedWAT 1 (lam.cells \ (peelWAT T).cells) :=
  have hrN : ∀ {c}, c ∈ lam.cells \ (peelWAT T).cells → (T.entry c).rank = N := fun hc ↦ by
    obtain ⟨hS, _⟩ := mem_sfd.mp hc; have := T.rank_lt hS; omega
  ({ entry := fun c ↦ if c ∈ (peelWAT T).cells \ μ.cells then T.entry c else primed 0
     isWeaklyAmenable := (isWeaklyAmenable_congr fun _ hc ↦ (ite_eq_left hc).symm).mp
       (T.isWeaklyAmenable.mono (sdiff_subset_sdiff (cells_subset_iff.mpr (fd_r hle)) le_rfl))
     out_of_bounds := fun hc ↦ ite_eq_right hc
     rank_lt := fun hc ↦ by rw [ite_eq_left hc]; exact (mem_fd.mp hc).2 },
   { entry := fun c ↦ if c ∈ lam.cells \ (peelWAT T).cells then ⟨0, (T.entry c).isUnprimed⟩
       else primed 0
     isWeaklyAmenable := (isWeaklyAmenable_def _ _).mpr ⟨fun _ _ _ h₁ h₂ hj ↦ by
         rw [ite_eq_left h₁, ite_eq_left h₂]
         exact rerank_wa (hrN h₁) (hrN h₂)
           (T.isWeaklyAmenable.row (mem_sfd.mp h₁).1 (mem_sfd.mp h₂).1 hj),
       fun _ _ _ h₁ h₂ hi ↦ by
         rw [ite_eq_left h₁, ite_eq_left h₂]
         exact rerank_wa (hrN h₁) (hrN h₂)
           (T.isWeaklyAmenable.col (mem_sfd.mp h₁).1 (mem_sfd.mp h₂).1 hi)⟩
     out_of_bounds := fun hc ↦ ite_eq_right hc
     rank_lt := fun {c} _ ↦ by by_cases h : c ∈ lam.cells \ (peelWAT T).cells <;> simp [h] })

private lemma heq_wat_prod {N : ℕ} {μ ρ₁ ρ₂ lam : YoungDiagram} (h : ρ₁ = ρ₂)
    {P : BoundedWAT N (ρ₁.cells \ μ.cells) × BoundedWAT 1 (lam.cells \ ρ₁.cells)}
    {Q : BoundedWAT N (ρ₂.cells \ μ.cells) × BoundedWAT 1 (lam.cells \ ρ₂.cells)}
    (h1 : ∀ c ∈ ρ₁.cells \ μ.cells, P.1.entry c = Q.1.entry c)
    (h2 : ∀ c ∈ lam.cells \ ρ₁.cells, P.2.entry c = Q.2.entry c) : HEq P Q := by
  subst h; exact heq_of_eq (Prod.ext (BoundedWAT.ext h1) (BoundedWAT.ext h2))

private lemma vhSum_diag {A : Type*} [CommSemiring A] {ρ lam : YoungDiagram} (h : ρ ≤ lam) (x : A) :
    vhSum ρ lam x x = ∑ _ : BoundedWAT 1 (lam.cells \ ρ.cells), x ^ (lam.card - ρ.card) := by
  rw [vhSum_eq_sum_wat h]; refine Fintype.sum_congr _ _ fun W ↦ ?_
  have h1 := card_le_card (cells_subset_iff.mpr (show ρ ≤ peelOneShape W from fd_l))
  have h2 := card_le_card (cells_subset_iff.mpr (show peelOneShape W ≤ lam from fd_r h))
  rw [← pow_add]; congr 1; simp only [YoungDiagram.card] at *; omega

/-- One-variable strip-peeling recurrence for `skewSchurQPoly`. -/
theorem skewSchurQPoly_succ (N : ℕ) (R : Type*) [CommSemiring R] {μ lam : YoungDiagram}
    (hle : μ ≤ lam) :
    skewSchurQPoly (N + 1) R (lam.cells \ μ.cells) = ∑ ρ ∈ lam.subdiagrams.filter (μ ≤ ·),
      rename Fin.castSucc (skewSchurQPoly N R (ρ.cells \ μ.cells)) *
        vhSum ρ lam (X (Fin.last N)) (X (Fin.last N)) := by
  classical
  set idx := lam.subdiagrams.filter (μ ≤ ·)
  let peelEq : BoundedWAT (N + 1) (lam.cells \ μ.cells) ≃
      Σ ρ : {ρ : YoungDiagram // ρ ∈ idx},
        BoundedWAT N (ρ.1.cells \ μ.cells) × BoundedWAT 1 (lam.cells \ ρ.1.cells) :=
    { toFun := fun T ↦
        ⟨⟨peelWAT T, mem_filter.mpr ⟨mem_subdiagrams.mpr (fd_r hle), fd_l⟩⟩, splitWAT hle T⟩
      invFun := fun ⟨⟨_, hρ⟩, U, W⟩ ↦
        glueWAT (mem_filter.mp hρ).2 (mem_subdiagrams.mp (mem_filter.mp hρ).1) U W
      left_inv := fun T ↦ BoundedWAT.ext fun c hc ↦ by
        rw [glueWAT_e]; dsimp only [splitWAT]
        by_cases hN : (T.entry c).rank < N
        · have hm : c ∈ (peelWAT T).cells \ μ.cells := mem_fd.mpr ⟨hc, hN⟩
          rw [ite_eq_left hm, ite_eq_left hm]
        · have hnm : c ∉ (peelWAT T).cells \ μ.cells := fun h ↦ by
            rw [peelWAT] at h; exact hN (mem_fd.mp h).2
          have hd : c ∈ lam.cells \ (peelWAT T).cells := mem_sfd.mpr ⟨hc, hN⟩
          rw [ite_eq_right hnm, ite_eq_left hd, ite_eq_left hd]
          exact SignedLetter.ext (by have := T.rank_lt hc; dsimp; omega) rfl
      right_inv := fun ⟨⟨ρ, hρ⟩, U, W⟩ ↦ by
        have hρlam := mem_subdiagrams.mp (mem_filter.mp hρ).1; have hμρ := (mem_filter.mp hρ).2
        have heq : peelWAT (glueWAT hμρ hρlam U W) = ρ := fd_eq hμρ hρlam fun c hc ↦ by
          obtain ⟨hl, hm⟩ := mem_sc.mp hc; rw [glueWAT_e]
          by_cases hρc : c ∈ ρ
          · rw [ite_eq_left (mem_sc.mpr ⟨hρc, hm⟩)]; simp [hρc, U.rank_lt (mem_sc.mpr ⟨hρc, hm⟩)]
          · rw [ite_eq_right (nmem_sc hρc), ite_eq_left (mem_sc.mpr ⟨hl, hρc⟩)]; simp [hρc]
        refine Sigma.ext (Subtype.ext heq) (heq_wat_prod heq (fun c hc ↦ ?_) (fun c hc ↦ ?_))
        · have hc' : c ∈ ρ.cells \ μ.cells := by rwa [heq] at hc
          dsimp [splitWAT]; rw [ite_eq_left hc, glueWAT_e, ite_eq_left hc']
        · have hc' : c ∈ lam.cells \ ρ.cells := by rwa [heq] at hc
          dsimp [splitWAT]
          rw [ite_eq_left hc, glueWAT_e, ite_eq_right (nmem_sc (mem_sc.mp hc').2), ite_eq_left hc']
          exact SignedLetter.ext (Nat.lt_one_iff.mp (W.rank_lt hc')).symm rfl }
  rw [skewSchurQPoly_eq_sum, ← Equiv.sum_comp peelEq.symm, Fintype.sum_sigma]
  conv_rhs => rw [sum_subtype idx (fun _ ↦ Iff.rfl)]
  refine Fintype.sum_congr _ _ fun ⟨ρ, hρ⟩ ↦ ?_
  have hρlam := mem_subdiagrams.mp (mem_filter.mp hρ).1; have hμρ := (mem_filter.mp hρ).2
  rw [Fintype.sum_prod_type, vhSum_diag hρlam, skewSchurQPoly_eq_sum, map_sum, sum_mul]
  refine Fintype.sum_congr _ _ fun U ↦ by
    rw [mul_sum]
    exact Fintype.sum_congr _ _ fun W ↦ monomial_glue_eq hμρ hρlam
      (fun c ↦ (U.entry c).rank) (fun c ↦ ((glueWAT hμρ hρlam U W).entry c).rank)
      (fun _ hc ↦ U.rank_lt hc) (fun _ hc ↦ by rw [glueWAT_e, ite_eq_left hc])
      (fun _ hc ↦ by rw [glueWAT_e, ite_eq_right (nmem_sc (mem_sc.mp hc).2), ite_eq_left hc])
      U.weight (glueWAT hμρ hρlam U W).weight U.weight_apply (glueWAT hμρ hρlam U W).weight_apply

/-! ### 4. Interval convolution operator and exact convolution bridge -/

section Conv
variable {A : Type*} [CommSemiring A]
private noncomputable def conv (F G : YoungDiagram → YoungDiagram → A) (μ lam : YoungDiagram) : A :=
  ∑ ν ∈ lam.subdiagrams.filter (μ ≤ ·), F μ ν * G ν lam

private lemma conv_assoc (F G K : YoungDiagram → YoungDiagram → A) :
    conv (conv F G) K = conv F (conv G K) := by
  funext μ lam; simp only [conv, sum_mul, mul_sum]; set s := lam.subdiagrams.filter (μ ≤ ·)
  have hl (ρ : YoungDiagram) (hρ : ρ ∈ s) :
      ∑ α ∈ ρ.subdiagrams.filter (μ ≤ ·), F μ α * G α ρ * K ρ lam =
        ∑ α ∈ s, if α ≤ ρ then F μ α * G α ρ * K ρ lam else 0 := by
    rw [← sum_filter]; refine sum_congr (ext fun α ↦ ?_) fun _ _ ↦ rfl
    have hρle := mem_subdiagrams.mp (mem_filter.mp hρ).1; simp only [s, mem_filter, mem_subdiagrams]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1.trans hρle, h2⟩, h1⟩, fun ⟨⟨_, h2⟩, h1⟩ ↦ ⟨h1, h2⟩⟩
  have hr (α : YoungDiagram) (hα : α ∈ s) :
      ∑ ρ ∈ lam.subdiagrams.filter (α ≤ ·), F μ α * (G α ρ * K ρ lam) =
        ∑ ρ ∈ s, if α ≤ ρ then F μ α * G α ρ * K ρ lam else 0 := by
    rw [← sum_filter]; refine sum_congr (ext fun ρ ↦ ?_) fun _ _ ↦ (mul_assoc _ _ _).symm
    have hμα := (mem_filter.mp hα).2; simp only [s, mem_filter, mem_subdiagrams]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, hμα.trans h2⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
  rw [sum_congr rfl hl, sum_comm, ← sum_congr rfl hr]

private lemma conv_congr {F₁ F₂ G₁ G₂ : YoungDiagram → YoungDiagram → A} {μ lam : YoungDiagram}
    (hF : ∀ ν, μ ≤ ν → ν ≤ lam → F₁ μ ν = F₂ μ ν)
    (hG : ∀ ν, μ ≤ ν → ν ≤ lam → G₁ ν lam = G₂ ν lam) : conv F₁ G₁ μ lam = conv F₂ G₂ μ lam :=
  sum_congr rfl fun ν hν ↦ by
    obtain ⟨h1, h2⟩ := mem_filter.mp hν
    rw [hF ν h2 (mem_subdiagrams.mp h1), hG ν h2 (mem_subdiagrams.mp h1)]

private lemma conv_dl (G : YoungDiagram → YoungDiagram → A) {μ lam : YoungDiagram} (h : μ ≤ lam) :
    conv (fun a b ↦ if a = b then (1 : A) else 0) G μ lam = G μ lam := by simp [conv, h]

private lemma conv_dr (F : YoungDiagram → YoungDiagram → A) {μ lam : YoungDiagram} (h : μ ≤ lam) :
    conv F (fun a b ↦ if a = b then (1 : A) else 0) μ lam = F μ lam := by simp [conv, h]

private def hMat (t : A) (μ lam : YoungDiagram) : A :=
  if lam.InterlacedBy μ then t ^ (lam.card - μ.card) else 0

private def vMat (t : A) (μ lam : YoungDiagram) : A :=
  if lam.IsVerticalStrip μ then t ^ (lam.card - μ.card) else 0

private lemma conv_vh (t u : A) (μ lam : YoungDiagram) :
    conv (vMat t) (hMat u) μ lam = vhSum μ lam t u :=
  sum_congr rfl fun ν _ ↦ by
    by_cases h1 : ν.IsVerticalStrip μ <;> by_cases h2 : lam.InterlacedBy ν <;>
      simp only [vMat, hMat, h1, h2, and_self, and_false, false_and, ↓reduceIte, mul_zero, zero_mul]

private lemma conv_hv (t u : A) (μ lam : YoungDiagram) :
    conv (hMat u) (vMat t) μ lam = hvSum μ lam t u :=
  sum_congr rfl fun ν _ ↦ by
    by_cases h1 : ν.InterlacedBy μ <;> by_cases h2 : lam.IsVerticalStrip ν <;>
      simp only [vMat, hMat, h1, h2, and_self, and_false, false_and, ↓reduceIte, mul_zero, zero_mul]
end Conv
section Alg
variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
private lemma aeval_s_succ (N : ℕ) (f : Fin (N + 1) → A) (μ lam : YoungDiagram) :
    aeval f (skewSchurPoly (N + 1) R μ lam) =
      conv (fun a b ↦ aeval (f ∘ Fin.castSucc) (skewSchurPoly N R a b))
        (hMat (f (Fin.last N))) μ lam := by
  rw [skewSchurPoly_succ, map_sum]
  exact sum_congr rfl fun _ _ ↦ by simp only [hMat]; split_ifs <;> simp [aeval_rename]

private lemma conv_s_vMat : ∀ (N : ℕ) (f : Fin N → A) (t : A) (μ lam : YoungDiagram),
    conv (fun a b ↦ aeval f (skewSchurPoly N R a b)) (vMat t) μ lam =
      conv (vMat t) (fun a b ↦ aeval f (skewSchurPoly N R a b)) μ lam
  | 0, f, _, μ, lam => by
    by_cases hle : μ ≤ lam
    · have h0 (a b : YoungDiagram) : aeval f (skewSchurPoly 0 R a b) = if a = b then 1 else 0 := by
        rw [skewSchurPoly_zero]; split_ifs <;> simp
      simp_rw [h0]; rw [conv_dl _ hle, conv_dr _ hle]
    · simp only [conv, subdiag_empty hle, sum_empty]
  | N + 1, f, t, μ, lam => by
    have hs : (fun a b ↦ aeval f (skewSchurPoly (N + 1) R a b)) =
        conv (fun a b ↦ aeval (f ∘ Fin.castSucc) (skewSchurPoly N R a b)) (hMat (f (Fin.last N))) :=
      funext fun _ ↦ funext fun _ ↦ aeval_s_succ N f _ _
    have h1 : conv (hMat (f (Fin.last N))) (vMat t) = conv (vMat t) (hMat (f (Fin.last N))) :=
      funext fun _ ↦ funext fun _ ↦ by rw [conv_hv, conv_vh, vhSum_eq_hvSum]
    have h2 : conv (fun a b ↦ aeval (f ∘ Fin.castSucc) (skewSchurPoly N R a b)) (vMat t) =
        conv (vMat t) (fun a b ↦ aeval (f ∘ Fin.castSucc) (skewSchurPoly N R a b)) :=
      funext fun _ ↦ funext fun _ ↦ conv_s_vMat N (f ∘ Fin.castSucc) t _ _
    rw [hs, conv_assoc, h1, ← conv_assoc, h2, conv_assoc]

private lemma conv_st_hMat (N : ℕ) (f : Fin N → A) (t : A) (μ lam : YoungDiagram) :
    conv (fun a b ↦ aeval f (skewSchurPoly N R a.transpose b.transpose)) (hMat t) μ lam =
      conv (hMat t) (fun a b ↦ aeval f (skewSchurPoly N R a.transpose b.transpose)) μ lam := by
  have h := conv_s_vMat (R := R) N f t μ.transpose lam.transpose
  simp only [conv] at h ⊢; rw [sum_transpose_subdiagrams, sum_transpose_subdiagrams] at h
  refine (sum_congr rfl fun _ _ ↦ ?_).trans (h.trans (sum_congr rfl fun _ _ ↦ ?_)) <;>
    simp only [hMat, vMat, card_transpose, isVerticalStrip_iff_interlacedBy_transpose,
      transpose_transpose]
end Alg
private lemma rename_eq_aeval {N : ℕ} {R : Type*} [CommSemiring R] (p : MvPolynomial (Fin N) R) :
    rename Fin.castSucc p = aeval (X ∘ Fin.castSucc) p := by
  rw [← aeval_X_left_apply (rename Fin.castSucc p), aeval_rename]

private lemma skewSchurQPoly_eq_conv_of_step {R : Type*} [CommSemiring R]
    (F G : ∀ n, YoungDiagram → YoungDiagram → MvPolynomial (Fin n) R)
    (stepF stepG : ∀ n, YoungDiagram → YoungDiagram → MvPolynomial (Fin (n + 1)) R)
    (h0F : ∀ a b, F 0 a b = if a = b then 1 else 0) (h0G : ∀ a b, G 0 a b = if a = b then 1 else 0)
    (hF : ∀ n a b,
      F (n + 1) a b = conv (fun c d ↦ aeval (X ∘ Fin.castSucc) (F n c d)) (stepF n) a b)
    (hG : ∀ n a b,
      G (n + 1) a b = conv (fun c d ↦ aeval (X ∘ Fin.castSucc) (G n c d)) (stepG n) a b)
    (hvh : ∀ n a b, vhSum a b (X (Fin.last n)) (X (Fin.last n)) = conv (stepF n) (stepG n) a b)
    (hcomm : ∀ n a b, conv (fun c d ↦ aeval (X ∘ Fin.castSucc) (G n c d)) (stepF n) a b =
        conv (stepF n) (fun c d ↦ aeval (X ∘ Fin.castSucc) (G n c d)) a b) :
    ∀ (N : ℕ) {inner outer : YoungDiagram}, inner ≤ outer →
      skewSchurQPoly N R (outer.cells \ inner.cells) = conv (F N) (G N) inner outer
  | 0, inner, outer, h => by
    rw [conv_congr (F₂ := fun a b ↦ if a = b then 1 else 0) (G₂ := fun a b ↦ if a = b then 1 else 0)
        (fun _ _ _ ↦ h0F _ _) (fun _ _ _ ↦ h0G _ _), conv_dl _ h, skewSchurQPoly_zero]
    have hs : outer.cells \ inner.cells = ∅ ↔ inner = outer := by
      rw [sdiff_eq_empty_iff_subset, cells_subset_iff]
      exact ⟨fun h' ↦ le_antisymm h h', fun he ↦ he ▸ le_rfl⟩
    by_cases h' : inner = outer <;> simp [h', hs]
  | N + 1, inner, outer, h => by
    rw [skewSchurQPoly_succ N R h]
    change conv (fun a b ↦ rename Fin.castSucc (skewSchurQPoly N R (b.cells \ a.cells)))
      (fun a b ↦ vhSum a b _ _) inner outer = _
    have hih : ∀ ν, inner ≤ ν → ν ≤ outer →
        rename Fin.castSucc (skewSchurQPoly N R (ν.cells \ inner.cells)) =
          conv (fun a b ↦ aeval (X ∘ Fin.castSucc) (F N a b))
            (fun a b ↦ aeval (X ∘ Fin.castSucc) (G N a b)) inner ν := fun ν h1 _ ↦ by
      rw [skewSchurQPoly_eq_conv_of_step F G stepF stepG h0F h0G hF hG hvh hcomm N h1,
        conv, map_sum]
      exact sum_congr rfl fun _ _ ↦ by rw [map_mul, rename_eq_aeval, rename_eq_aeval]
    have hc : conv (fun c d ↦ aeval (X ∘ Fin.castSucc) (G N c d)) (stepF N) =
        conv (stepF N) (fun c d ↦ aeval (X ∘ Fin.castSucc) (G N c d)) :=
      funext fun _ ↦ funext fun _ ↦ hcomm N _ _
    rw [conv_congr hih (fun _ _ _ ↦ hvh N _ outer), conv_assoc, ← conv_assoc _ (stepF N) (stepG N),
      hc, conv_assoc (stepF N), ← conv_assoc]
    exact conv_congr (fun _ _ _ ↦ (hF N _ _).symm) (fun _ _ _ ↦ (hG N _ _).symm)

private lemma skewSchurPoly_zero_transpose (R : Type*) [CommSemiring R] (a b : YoungDiagram) :
    skewSchurPoly 0 R a.transpose b.transpose = if a = b then 1 else 0 := by
  have : a.transpose = b.transpose ↔ a = b :=
    ⟨fun he ↦ by simpa using congrArg YoungDiagram.transpose he, fun he ↦ by rw [he]⟩
  rw [skewSchurPoly_zero]; simp [this]

private lemma s_step (R : Type*) [CommSemiring R] (n : ℕ) (a b : YoungDiagram) :
    skewSchurPoly (n + 1) R a b = conv (fun c d ↦ aeval (X ∘ Fin.castSucc) (skewSchurPoly n R c d))
      (hMat (X (Fin.last n))) a b := by
  rw [skewSchurPoly_succ (R := R)]
  exact sum_congr rfl fun _ _ ↦ by simp only [hMat]; split_ifs <;> simp [rename_eq_aeval]

private lemma st_step (R : Type*) [CommSemiring R] (n : ℕ) (a b : YoungDiagram) :
    skewSchurPoly (n + 1) R a.transpose b.transpose =
      conv (fun c d ↦ aeval (X ∘ Fin.castSucc) (skewSchurPoly n R c.transpose d.transpose))
        (vMat (X (Fin.last n))) a b := by
  rw [skewSchurPoly_transpose_succ (R := R)]
  exact sum_congr rfl fun _ _ ↦ by simp only [vMat]; split_ifs <;> simp [rename_eq_aeval]

/-- **Exact convolution theorem**: `Q_{outer/inner} = ∑ s_{νᵀ/innerᵀ} * s_{outer/ν}`. -/
theorem skewSchurQPoly_eq_sum_skewSchurPoly (N : ℕ) (R : Type*) [CommSemiring R]
    {inner outer : YoungDiagram} (h : inner ≤ outer) :
    skewSchurQPoly N R (outer.cells \ inner.cells) =
      ∑ ν ∈ outer.subdiagrams.filter (inner ≤ ·),
        skewSchurPoly N R inner.transpose ν.transpose * skewSchurPoly N R ν outer :=
  skewSchurQPoly_eq_conv_of_step
    (fun n a b ↦ skewSchurPoly n R a.transpose b.transpose) (fun n a b ↦ skewSchurPoly n R a b)
    (fun n ↦ vMat (X (Fin.last n))) (fun n ↦ hMat (X (Fin.last n)))
    (skewSchurPoly_zero_transpose R) (skewSchurPoly_zero R) (st_step R) (s_step R)
    (fun _ a b ↦ (conv_vh _ _ a b).symm)
    (fun n a b ↦ conv_s_vMat n (X ∘ Fin.castSucc) _ a b) N h

/-- **Dual exact convolution theorem**: `Q_{outer/inner} = ∑ s_{ν/inner} * s_{outerᵀ/νᵀ}`. -/
theorem skewSchurQPoly_eq_sum_skewSchurPoly_dual (N : ℕ) (R : Type*) [CommSemiring R]
    {inner outer : YoungDiagram} (h : inner ≤ outer) :
    skewSchurQPoly N R (outer.cells \ inner.cells) =
      ∑ ν ∈ outer.subdiagrams.filter (inner ≤ ·),
        skewSchurPoly N R inner ν * skewSchurPoly N R ν.transpose outer.transpose :=
  skewSchurQPoly_eq_conv_of_step
    (fun n a b ↦ skewSchurPoly n R a b) (fun n a b ↦ skewSchurPoly n R a.transpose b.transpose)
    (fun n ↦ hMat (X (Fin.last n))) (fun n ↦ vMat (X (Fin.last n)))
    (skewSchurPoly_zero R) (skewSchurPoly_zero_transpose R) (s_step R) (st_step R)
    (fun _ a b ↦ by rw [vhSum_eq_hvSum, ← conv_hv])
    (fun n a b ↦ conv_st_hMat n (X ∘ Fin.castSucc) _ a b) N h

/-- **Transpose invariance**: `Q_{outerᵀ / innerᵀ} = Q_{outer / inner}` over every `R`. -/
theorem skewSchurQPoly_transpose (N : ℕ) (R : Type*) [CommSemiring R]
    {inner outer : YoungDiagram} (h : inner ≤ outer) :
    skewSchurQPoly N R (outer.transpose.cells \ inner.transpose.cells) =
      skewSchurQPoly N R (outer.cells \ inner.cells) := by
  rw [skewSchurQPoly_eq_sum_skewSchurPoly N R (transpose_mono h),
    skewSchurQPoly_eq_sum_skewSchurPoly_dual N R h, sum_transpose_subdiagrams]
  simp only [transpose_transpose]

/-- **Symmetry**: `skewSchurQPoly N R (outer.cells \ inner.cells)` is symmetric in `Fin N`. -/
theorem isSymmetric_skewSchurQPoly (N : ℕ) (R : Type*) [CommSemiring R]
    {inner outer : YoungDiagram} (h : inner ≤ outer) :
    (skewSchurQPoly N R (outer.cells \ inner.cells)).IsSymmetric := fun π ↦ by
  rw [skewSchurQPoly_eq_sum_skewSchurPoly N R h, map_sum]
  exact sum_congr rfl fun ν _ ↦ by
    rw [map_mul, TauCeti.isSymmetric_skewSchurPoly N R inner.transpose ν.transpose π,
      TauCeti.isSymmetric_skewSchurPoly N R ν outer π]

/-! ### 5. Concrete witnesses and non-vacuity checks -/

/-- Closed-form `vhSum` on the 3-cell hook `(2, 1)`: `vhSum ⊥ hookThree t u = t * u * (t + u)`. -/
theorem vhSum_bot_hookThree {A : Type*} [CommSemiring A] (t u : A) :
    vhSum ⊥ hookThree t u = t * u * (t + u) := by
  have hfree : ¬ ContainsTwoByTwo (hookThree.cells \ (⊥ : YoungDiagram).cells) := by
    simpa [YoungDiagram.cells_bot] using not_containsTwoByTwo_hookThree
  rw [vhSum_eq_of_not_containsTwoByTwo bot_le hfree]
  simp only [YoungDiagram.cells_bot, sdiff_empty]
  have hc : ({(0, 0), (0, 1), (1, 0)} : Finset (ℕ × ℕ)).card = 3 := by decide
  rw [vertEdges_hookThree, horizEdges_hookThree, hookThree_cells, hc]; simp

/-- Vanishing of `vhSum` on the `2×2` square Young diagram over every commutative semiring. -/
theorem vhSum_bot_twoByTwo {A : Type*} [CommSemiring A] (t u : A) :
    vhSum ⊥ twoByTwo t u = 0 :=
  vhSum_eq_zero_of_containsTwoByTwo
    (by simpa [YoungDiagram.cells_bot] using containsTwoByTwo_twoByTwo) t u

/-- The 3-cell hook admits `2` vertical-then-horizontal strip factorizations `⊥ ≤ ν ≤ (2, 1)`. -/
theorem card_stripFactorizations_hookThree :
    Nat.card {ν : YoungDiagram // ν.IsVerticalStrip ⊥ ∧ hookThree.InterlacedBy ν} = 2 := by
  have h := Nat.card_congr (boundedWATOneEquivStrip (μ := ⊥) (lam := hookThree) bot_le).symm
  simpa [YoungDiagram.cells_bot, Nat.card_eq_fintype_card, card_boundedWAT_one_hookThree] using h

/-- Non-vacuous transpose invariance witness on the 3-cell hook over `ℤ`. -/
theorem skewSchurQPoly_transpose_hookThree :
    skewSchurQPoly 3 ℤ hookThree.transpose.cells = skewSchurQPoly 3 ℤ hookThree.cells ∧
      skewSchurQPoly 3 ℤ hookThree.cells ≠ 0 := by
  have hbt : (⊥ : YoungDiagram).transpose = ⊥ := by ext c; simp [mem_transpose]
  exact ⟨by simpa [hbt, YoungDiagram.cells_bot] using
      skewSchurQPoly_transpose 3 ℤ (inner := ⊥) (outer := hookThree) bot_le,
    skewSchurQPoly_ne_zero (by rw [hookThree_cells]; decide)⟩
end SchurQ
