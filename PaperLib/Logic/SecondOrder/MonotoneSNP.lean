module

public import PaperLib.Logic.SecondOrder.SNP
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Quotient
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Topology.Compactness.Compact

/-!
# Feder–Vardi Characterization of Inverse-Homomorphism-Closed SNP

This module proves the Feder–Vardi theorem (LICS 2003) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`): for any SNP sentence `Φ` over a relational language `L`, the
class of finite models of `Φ` is closed under inverse homomorphisms if and only if `Φ` is
logically equivalent on finite structures to a monotone SNP sentence without inequality.

The non-trivial direction eliminates negated input atoms by introducing existential super-relations
`R̃ ⊇ R`, enriches the resulting existential clauses with full inequality partitions, lifts the
satisfaction problem to the infinite blow-up `M × ℕ` by Tychonoff compactness, extracts a
homogeneous sequence via infinite Ramsey theory, and encodes the resulting order-type-invariant
predicates into a monotone inequality-free SNP sentence.

## Main results

* `PaperLib.Logic.SNP.Sentence.invHomClosed_iff_exists_monotone_withoutIneq`: an SNP sentence `Φ`
  has `SAT(Φ)` closed under inverse homomorphisms on finite structures iff `Φ` is logically
  equivalent on finite structures to a monotone SNP sentence without inequality.

## References

* T. Feder and M. Y. Vardi, *Homomorphism Closed vs. Existential Positive*, Proc. 18th IEEE LICS,
  311–320, 2003, doi:10.1109/LICS.2003.1210071.
-/

public section

universe u v

namespace PaperLib.Logic.SNP

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

/-! #### Infinite Ramsey theorem and order-type helpers -/

private theorem exists_strictMono_ramsey {β : Type*} [Finite β] :
    ∀ (s : ℕ) (c : (u : Fin s → ℕ) → StrictMono u → β),
      ∃ (g : ℕ → ℕ) (_ : StrictMono g) (b : β),
        ∀ (u : Fin s → ℕ) (hu : StrictMono u), c (g ∘ u) (by
          intro i j hij; exact ‹StrictMono g› (hu hij)) = b
  | 0, c => by
    refine ⟨id, strictMono_id, c Fin.elim0 (fun i => i.elim0), fun u hu => ?_⟩
    congr 1; ext i; exact i.elim0
  | s + 1, c => by
    classical
    have hstep : ∀ (H : Set ℕ) (_ : H.Infinite),
        ∃ (n : ℕ) (H' : Set ℕ) (_ : H'.Infinite) (b : β),
          n ∈ H ∧ ∃ (hsub : ∀ m ∈ H', m ∈ H ∧ n < m),
          ∀ (u : Fin s → ℕ) (hu : StrictMono u) (hu_mem : ∀ i, u i ∈ H'),
            c (Fin.cons n u) (by
              intro i j
              refine Fin.cases ?_ (fun i' => ?_) i
              · refine Fin.cases (fun hij => absurd hij (lt_irrefl _)) (fun j' _ => ?_) j
                simp only [Fin.cons_zero, Fin.cons_succ]
                exact (hsub (u j') (hu_mem j')).2
              · refine Fin.cases (fun hij => absurd hij (not_lt_of_gt (Fin.succ_pos _)))
                  (fun j' hij => ?_) j
                simp only [Fin.cons_succ]
                exact hu (Fin.succ_lt_succ_iff.mp hij)) = b := by
      intro H hH
      obtain ⟨n, hn⟩ := hH.nonempty
      let T : Set ℕ := {m ∈ H | n < m}
      have hT : T.Infinite := by
        refine (hH.sdiff (Set.finite_le_nat n)).mono ?_
        intro m hm
        exact ⟨hm.1, Nat.lt_of_not_le hm.2⟩
      let e : ℕ → ℕ := Nat.nth (· ∈ T)
      have he_mem : ∀ k, e k ∈ T := fun k => Nat.nth_mem_of_infinite hT k
      have he_strict : StrictMono e := Nat.nth_strictMono hT
      let c' : (u : Fin s → ℕ) → StrictMono u → β := fun u hu =>
        c (Fin.cons n (e ∘ u)) (by
          intro i j
          refine Fin.cases ?_ (fun i' => ?_) i
          · refine Fin.cases (fun hij => absurd hij (lt_irrefl _)) (fun j' _ => ?_) j
            simp only [Fin.cons_zero, Fin.cons_succ, Function.comp_apply]
            exact (he_mem (u j')).2
          · refine Fin.cases (fun hij => absurd hij (not_lt_of_gt (Fin.succ_pos _)))
              (fun j' hij => ?_) j
            simp only [Fin.cons_succ, Function.comp_apply]
            exact he_strict (hu (Fin.succ_lt_succ_iff.mp hij)))
      obtain ⟨g', hg', b, hb⟩ := exists_strictMono_ramsey s c'
      refine ⟨n, Set.range (e ∘ g'), Set.infinite_range_of_injective (he_strict.comp hg').injective,
        b, hn, ?_, ?_⟩
      · rintro m ⟨k, rfl⟩
        exact he_mem (g' k)
      · intro u hu hu_mem
        have hf_ex := hu_mem
        choose f hf using hf_ex
        have hf_strict : StrictMono f := by
          intro i j hij
          by_contra hnot
          have hle : f j ≤ f i := le_of_not_gt hnot
          have := (he_strict.comp hg').monotone hle
          rw [hf i, hf j] at this
          exact not_lt_of_ge this (hu hij)
        have hcomp : u = e ∘ (g' ∘ f) := funext fun i => (hf i).symm
        have hspec := hb f hf_strict
        dsimp only [c'] at hspec
        have hfun : (Fin.cons n (e ∘ (g' ∘ f)) : Fin (s + 1) → ℕ) = Fin.cons n u :=
          congrArg (Fin.cons (α := fun _ => ℕ) n) hcomp.symm
        simpa [hfun] using hspec
    let stepFn : (Σ (H : Set ℕ), { _h : H.Infinite // True }) →
        (Σ (H : Set ℕ), { _h : H.Infinite // True }) × ℕ × β := fun p =>
      let h := Classical.choose (hstep p.1 p.2.1)
      let H' := Classical.choose (Classical.choose_spec (hstep p.1 p.2.1))
      let hH' := Classical.choose (Classical.choose_spec (Classical.choose_spec (hstep p.1 p.2.1)))
      let b := Classical.choose (Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (hstep p.1 p.2.1))))
      (⟨H', ⟨hH', trivial⟩⟩, h, b)
    let seq : ℕ → (Σ (H : Set ℕ), { _h : H.Infinite // True }) :=
      Nat.rec ⟨Set.univ, ⟨Set.infinite_univ, trivial⟩⟩ (fun _ cur => (stepFn cur).1)
    let nSeq : ℕ → ℕ := fun k => (stepFn (seq k)).2.1
    let bSeq : ℕ → β := fun k => (stepFn (seq k)).2.2
    have hseq_prop : ∀ k,
        nSeq k ∈ (seq k).1 ∧
        ∃ (hsub : ∀ m ∈ (seq (k + 1)).1, m ∈ (seq k).1 ∧ nSeq k < m),
        ∀ (u : Fin s → ℕ) (hu : StrictMono u) (hu_mem : ∀ i, u i ∈ (seq (k + 1)).1),
          c (Fin.cons (nSeq k) u) (by
            intro i j
            refine Fin.cases ?_ (fun i' => ?_) i
            · refine Fin.cases (fun hij => absurd hij (lt_irrefl _)) (fun j' _ => ?_) j
              simp only [Fin.cons_zero, Fin.cons_succ]
              exact (hsub (u j') (hu_mem j')).2
            · refine Fin.cases (fun hij => absurd hij (not_lt_of_gt (Fin.succ_pos _)))
                (fun j' hij => ?_) j
              simp only [Fin.cons_succ]
              exact hu (Fin.succ_lt_succ_iff.mp hij)) = bSeq k := fun k =>
      Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (hstep (seq k).1 (seq k).2.1))))
    have hmem_of_lt : ∀ {a b : ℕ}, a < b → ∀ m ∈ (seq b).1, m ∈ (seq a).1 := by
      intro a b hab
      induction b, Nat.succ_le_of_lt hab using Nat.le_induction with
      | base => exact fun m hm => ((hseq_prop a).2.choose m hm).1
      | succ k hk ih =>
        intro m hm
        exact ih (Nat.lt_of_succ_le hk) m ((hseq_prop k).2.choose m hm).1
    have hn_mem_succ : ∀ {a b : ℕ}, a < b → nSeq b ∈ (seq (a + 1)).1 := by
      intro a b hab
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hab) with h | h
      · exact h ▸ (hseq_prop b).1
      · exact hmem_of_lt h (nSeq b) (hseq_prop b).1
    have hn_strict : StrictMono nSeq := fun a b hab =>
      ((hseq_prop a).2.choose (nSeq b) (hn_mem_succ hab)).2
    obtain ⟨b0, hb0⟩ := Finite.exists_infinite_fiber bSeq
    have hInf : (bSeq ⁻¹' {b0}).Infinite := Set.infinite_coe_iff.mp hb0
    let idx : ℕ → ℕ := Nat.nth (· ∈ bSeq ⁻¹' {b0})
    have hidx_strict : StrictMono idx := Nat.nth_strictMono hInf
    have hidx_color : ∀ k, bSeq (idx k) = b0 := fun k => Nat.nth_mem_of_infinite hInf k
    refine ⟨nSeq ∘ idx, hn_strict.comp hidx_strict, b0, fun u hu => ?_⟩
    have htail_strict : StrictMono (fun i : Fin s => nSeq (idx (u i.succ))) := fun i j hij =>
      (hn_strict.comp hidx_strict) (hu (Fin.succ_lt_succ_iff.mpr hij))
    have htail_mem : ∀ i : Fin s, nSeq (idx (u i.succ)) ∈ (seq (idx (u 0) + 1)).1 := fun i =>
      hn_mem_succ (hidx_strict (hu (Fin.succ_pos i)))
    have hcons : (nSeq ∘ idx) ∘ u = Fin.cons (nSeq (idx (u 0)))
        (fun i : Fin s => nSeq (idx (u i.succ))) := by
      ext i
      refine Fin.cases ?_ (fun i' => ?_) i <;> simp
    have hres := ((hseq_prop (idx (u 0))).2.choose_spec (fun i : Fin s => nSeq (idx (u i.succ)))
      htail_strict htail_mem).trans (hidx_color (u 0))
    simpa [hcons] using hres

private theorem exists_strictMono_ramsey_all {ι : Type*} [Finite ι] (Rmax : ℕ)
    (c : ∀ s ≤ Rmax, (u : Fin s → ℕ) → StrictMono u → ι) :
    ∃ (g : ℕ → ℕ) (_ : StrictMono g) (b : ∀ s ≤ Rmax, ι),
      ∀ (s : ℕ) (hs : s ≤ Rmax) (u : Fin s → ℕ) (hu : StrictMono u),
        c s hs (g ∘ u) (fun _ _ h => ‹StrictMono g› (hu h)) = b s hs := by
  induction Rmax with
  | zero =>
    refine ⟨id, strictMono_id, fun s hs =>
      c s hs (fun i => (Nat.le_zero.mp hs ▸ i).elim0) (fun i => (Nat.le_zero.mp hs ▸ i).elim0),
      fun s hs u hu => ?_⟩
    have hs0 : s = 0 := Nat.le_zero.mp hs
    subst hs0
    congr 1; ext i; exact i.elim0
  | succ k ih =>
    obtain ⟨g₁, hg₁, b₁, hb₁⟩ := ih (fun s hs => c s (Nat.le_succ_of_le hs))
    let c' : (u : Fin (k + 1) → ℕ) → StrictMono u → ι := fun u hu =>
      c (k + 1) le_rfl (g₁ ∘ u) (hg₁.comp hu)
    obtain ⟨g₂, hg₂, b₂, hb₂⟩ := exists_strictMono_ramsey (k + 1) c'
    refine ⟨g₁ ∘ g₂, hg₁.comp hg₂,
      fun s hs => if h : s ≤ k then b₁ s h else b₂,
      fun s hs u hu => ?_⟩
    by_cases h : s ≤ k
    · simp only [h, ↓reduceDIte]
      have hcomp : (g₁ ∘ g₂) ∘ u = g₁ ∘ (g₂ ∘ u) := rfl
      simpa only [hcomp] using hb₁ s h (g₂ ∘ u) (hg₂.comp hu)
    · have hse : s = k + 1 := by omega
      subst hse
      simp only [Nat.not_succ_le_self, ↓reduceDIte]
      exact hb₂ u hu

/-- Total preorders on `Fin d`, represented by their decidable relation `p ⪯ q`. -/
@[ext]
private structure TotalPreorder (d : ℕ) where
  rel : Fin d → Fin d → Bool
  refl : ∀ i, rel i i = true
  trans : ∀ i j k, rel i j = true → rel j k = true → rel i k = true
  total : ∀ i j, rel i j = true ∨ rel j i = true

private instance (d : ℕ) : Finite (TotalPreorder d) := by
  refine Finite.of_injective (fun ω : TotalPreorder d => ω.rel) ?_
  intro a b h
  exact TotalPreorder.ext h

/-- The canonical total preorder induced by a function into a linear order. -/
private def totalPreorderOf {α : Type*} [LinearOrder α] {d : ℕ} (f : Fin d → α) :
    TotalPreorder d where
  rel i j := decide (f i ≤ f j)
  refl i := by simp
  trans i j k hij hjk := by
    simp only [decide_eq_true_eq] at hij hjk ⊢
    exact hij.trans hjk
  total i j := by
    simp only [decide_eq_true_eq]
    exact le_total (f i) (f j)

/-- The canonical rank of `i` under a total preorder `ω`: the number of strictly smaller
equivalence classes. -/
private noncomputable def TotalPreorder.rank {d : ℕ} (ω : TotalPreorder d) (i : Fin d) : ℕ :=
  let _ : DecidableRel (fun a b : Fin d => ω.rel a b = true ∧ ω.rel b a = true) :=
    fun _ _ => inferInstance
  let instS : Setoid (Fin d) :=
    { r := fun a b => ω.rel a b = true ∧ ω.rel b a = true
      iseqv := ⟨fun a => ⟨ω.refl a, ω.refl a⟩, fun h => ⟨h.2, h.1⟩,
        fun h₁ h₂ => ⟨ω.trans _ _ _ h₁.1 h₂.1, ω.trans _ _ _ h₂.2 h₁.2⟩⟩ }
  (Finset.univ.filter fun c : Quotient instS =>
    Quotient.liftOn c (fun a => ω.rel a i = true ∧ ω.rel i a = false) (by
      intro a b hab
      simp only [eq_iff_iff]
      constructor
      · rintro ⟨hai, hia⟩
        refine ⟨ω.trans _ _ _ hab.2 hai, ?_⟩
        cases h : ω.rel i b
        · rfl
        · exfalso; have := ω.trans _ _ _ h hab.2; rw [this] at hia; simp at hia
      · rintro ⟨hbi, hib⟩
        refine ⟨ω.trans _ _ _ hab.1 hbi, ?_⟩
        cases h : ω.rel i a
        · rfl
        · exfalso; have := ω.trans _ _ _ h hab.1; rw [this] at hib; simp at hib)).card

private theorem TotalPreorder.rank_eq_of_strictMono {d : ℕ} (ω : TotalPreorder d)
    {α : Type*} [LinearOrder α] (f : Fin d → α) (hf : totalPreorderOf f = ω) :
    ∃ (s : ℕ) (_ : s ≤ d) (u : Fin s → α) (_ : StrictMono u) (ρ : Fin d → Fin s),
      (∀ i, f i = u (ρ i)) ∧ (∀ i, (ρ i : ℕ) = ω.rank i) := by
  classical
  let vals : Finset α := Finset.univ.image f
  let s : ℕ := vals.card
  have hs : s ≤ d := by
    simpa [s, Fintype.card_fin] using Finset.card_image_le (f := f) (s := Finset.univ)
  let e : Fin s ≃o vals := vals.orderIsoOfFin rfl
  let u : Fin s → α := fun k => (e k).1
  have hu : StrictMono u := fun i j hij => e.strictMono hij
  let ρ : Fin d → Fin s := fun i => e.symm ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩
  have hfu : ∀ i, f i = u (ρ i) := fun i => by simp [u, ρ]
  have hρ_le : ∀ i j, ρ i ≤ ρ j ↔ ω.rel i j = true := fun i j => by
    have h1 : ρ i ≤ ρ j ↔ u (ρ i) ≤ u (ρ j) := hu.le_iff_le.symm
    rw [h1, ← hfu i, ← hfu j, ← hf]
    simp [totalPreorderOf]
  have hrank : ∀ i, (ρ i : ℕ) = ω.rank i := by
    intro i
    let S : Setoid (Fin d) :=
      { r := fun a b => ω.rel a b = true ∧ ω.rel b a = true
        iseqv := ⟨fun a => ⟨ω.refl a, ω.refl a⟩, fun h => ⟨h.2, h.1⟩,
          fun h₁ h₂ => ⟨ω.trans _ _ _ h₁.1 h₂.1, ω.trans _ _ _ h₂.2 h₁.2⟩⟩ }
    let filt : Finset (Quotient S) := Finset.univ.filter fun c =>
      Quotient.liftOn c (fun a => ω.rel a i = true ∧ ω.rel i a = false) (by
        intro a b hab; simp only [eq_iff_iff]
        constructor
        · rintro ⟨hai, hia⟩
          refine ⟨ω.trans _ _ _ hab.2 hai, ?_⟩
          cases h : ω.rel i b
          · rfl
          · exfalso; have := ω.trans _ _ _ h hab.2; rw [this] at hia; simp at hia
        · rintro ⟨hbi, hib⟩
          refine ⟨ω.trans _ _ _ hab.1 hbi, ?_⟩
          cases h : ω.rel i a
          · rfl
          · exfalso; have := ω.trans _ _ _ h hab.1; rw [this] at hib; simp at hib)
    have hrank_eq : ω.rank i = filt.card := by
      dsimp only [TotalPreorder.rank, filt]
      congr 1
      ext c
      simp
    rw [hrank_eq]
    let below : Finset (Fin s) := Finset.univ.filter (· < ρ i)
    have hbelow : below.card = (ρ i : ℕ) := by
      have : below = Finset.Iio (ρ i) := by ext k; simp [below]
      rw [this, Fin.card_Iio]
    rw [← hbelow]
    let pick (k : Fin s) : Fin d := Classical.choose (Finset.mem_image.mp (e k).2)
    refine Finset.card_bij (fun k _ => Quotient.mk S (pick k)) ?_ ?_ ?_
    · intro k hk
      simp only [below, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      simp only [filt, Finset.mem_filter, Finset.mem_univ, true_and, Quotient.liftOn_mk]
      have hspec : f (pick k) = u k := (Finset.mem_image.mp (e k).2).choose_spec.2
      have hρc : ρ (pick k) = k := hu.injective (by rw [← hfu]; exact hspec)
      have hlt : ρ (pick k) < ρ i := by rwa [hρc]
      refine ⟨(hρ_le (pick k) i).mp hlt.le, ?_⟩
      by_contra hnot
      have htrue : ω.rel i (pick k) = true := by cases h : ω.rel i (pick k) <;> simp_all
      exact not_lt_of_ge ((hρ_le i (pick k)).mpr htrue) hlt
    · intro k₁ _ k₂ _ heq
      have hq := Quotient.exact heq
      have h1 : f (pick k₁) = u k₁ := (Finset.mem_image.mp (e k₁).2).choose_spec.2
      have h2 : f (pick k₂) = u k₂ := (Finset.mem_image.mp (e k₂).2).choose_spec.2
      have hρ1 : ρ (pick k₁) = k₁ := hu.injective (by rw [← hfu]; exact h1)
      have hρ2 : ρ (pick k₂) = k₂ := hu.injective (by rw [← hfu]; exact h2)
      exact le_antisymm (hρ1 ▸ hρ2 ▸ (hρ_le (pick k₁) (pick k₂)).mpr hq.1)
        (hρ1 ▸ hρ2 ▸ (hρ_le (pick k₂) (pick k₁)).mpr hq.2)
    · intro c hc
      simp only [filt, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      induction c using Quotient.inductionOn with
      | h a =>
        simp only [Quotient.liftOn_mk] at hc
        refine ⟨ρ a, ?_, ?_⟩
        · simp only [below, Finset.mem_filter, Finset.mem_univ, true_and]
          refine lt_of_le_of_ne ((hρ_le a i).mpr hc.1) fun heq => ?_
          have hia := (hρ_le i a).mp heq.symm.le
          rw [hia] at hc; simp at hc
        · apply Quotient.sound
          have hspec : f (pick (ρ a)) = u (ρ a) := (Finset.mem_image.mp (e (ρ a)).2).choose_spec.2
          have hρc : ρ (pick (ρ a)) = ρ a := hu.injective ((hfu (pick (ρ a))).symm.trans hspec)
          exact ⟨(hρ_le (pick (ρ a)) a).mp hρc.le, (hρ_le a (pick (ρ a))).mp hρc.symm.le⟩
  exact ⟨s, hs, u, hu, ρ, hfu, hrank⟩

private theorem sigmaMk_holds_neg {V : Type} {arity : V → ℕ} {width : ℕ} {M : Type*}
    {a : SigmaAtom arity width} {p : Bool} {R : ∀ i, Set (Fin (arity i) → M)} {v : Fin width → M}
    (hp : p = false) (h : (SigmaLiteral.mk a p).Holds R v) :
    (v ∘ a.args) ∉ R a.rel := by
  subst hp; exact (SigmaLiteral.holds_neg a R v).mp h

private theorem sigmaMk_holds_pos {V : Type} {arity : V → ℕ} {width : ℕ} {M : Type*}
    {a : SigmaAtom arity width} {p : Bool} {R : ∀ i, Set (Fin (arity i) → M)} {v : Fin width → M}
    (hp : p = true) (h : (SigmaLiteral.mk a p).Holds R v) :
    (v ∘ a.args) ∈ R a.rel := by
  subst hp; exact (SigmaLiteral.holds_pos a R v).mp h

namespace Sentence

variable {L : Language.{u, v}}

/-- **Feder–Vardi Theorem (LICS 2003, Theorem 2/4)**: For an SNP sentence `Φ`, `SAT(Φ)` is closed
under inverse homomorphisms if and only if `Φ` is logically equivalent on finite structures to a
monotone SNP sentence without inequality. -/
theorem invHomClosed_iff_exists_monotone_withoutIneq [L.IsRelational] (Φ : Sentence L) :
    Φ.ClosedUnderInvHom ↔
      ∃ Ψ : Sentence L, Ψ.IsMonotone ∧ Ψ.IsWithoutIneq ∧ Φ.Equiv Ψ := by
  constructor
  · intro hinv
    classical
    let tauRelList : List (Σ n, L.Relations n) :=
      (Φ.conjuncts.flatMap fun C => C.tauLits.map fun ℓ => ⟨ℓ.atom.arity, ℓ.atom.rel⟩).dedup
    have htau_nodup : tauRelList.Nodup := List.nodup_dedup _
    let UsedRel : Type := Fin tauRelList.length
    let VarTilde : Type := Φ.Var ⊕ UsedRel
    let arityTilde : VarTilde → ℕ := Sum.elim Φ.arity (fun k => (tauRelList.get k).1)
    let lookupRel : ∀ (C : NegatedConjunct L Φ.arity),
        C ∈ Φ.conjuncts → ∀ (ℓ : TauLiteral L C.width), ℓ ∈ C.tauLits →
          { k : UsedRel // (tauRelList.get k).1 = ℓ.atom.arity ∧
            HEq (tauRelList.get k).2 ℓ.atom.rel } := fun C hC ℓ hℓ => by
      have hmem : (⟨ℓ.atom.arity, ℓ.atom.rel⟩ : Σ n, L.Relations n) ∈ tauRelList := by
        rw [List.mem_dedup]
        simp only [List.mem_flatMap, List.mem_map]
        exact ⟨C, hC, ℓ, hℓ, rfl⟩
      have hex : ∃ k, tauRelList.get k = ⟨ℓ.atom.arity, ℓ.atom.rel⟩ :=
        List.mem_iff_get.mp hmem
      exact ⟨hex.choose, congrArg Sigma.fst hex.choose_spec, by rw [hex.choose_spec]⟩
    let rawClauses : List (NegatedConjunct L arityTilde) :=
      Φ.conjuncts.attach.map fun ⟨C, hC⟩ =>
        { width := C.width
          tauLits := []
          sigmaLits :=
            (C.sigmaLits.map fun ℓ => ⟨⟨.inl ℓ.atom.rel, ℓ.atom.args⟩, ℓ.positive⟩) ++
            (C.tauLits.attach.map fun ⟨ℓ, hℓ⟩ =>
              let idx := lookupRel C hC ℓ hℓ
              ⟨⟨.inr idx.1, ℓ.atom.args ∘ Fin.cast idx.2.1⟩, ℓ.positive⟩)
          ineqs := C.ineqs }
    let _ : ∀ n : ℕ, Finite (Setoid (Fin n)) := fun n =>
      Finite.of_injective (fun e : Setoid (Fin n) => e.r) fun a b h =>
        Setoid.ext fun x y => Eq.to_iff (congrFun (congrFun h x) y)
    let _ : ∀ n : ℕ, Fintype (Setoid (Fin n)) := fun n => Fintype.ofFinite _
    let enrClauses : List (NegatedConjunct L arityTilde) :=
      rawClauses.flatMap fun (C : NegatedConjunct L arityTilde) =>
        (Finset.univ.toList : List (Setoid (Fin C.width))).filterMap fun e =>
          if ∀ p ∈ C.ineqs, ¬ e.r p.1 p.2 then
            let m := Fintype.card (Quotient e)
            let qEquiv : Quotient e ≃ Fin m := Fintype.equivFin (Quotient e)
            let proj : Fin C.width → Fin m := fun i => qEquiv (Quotient.mk e i)
            some
              { width := m
                tauLits := []
                sigmaLits := C.sigmaLits.map fun ℓ =>
                  ⟨⟨ℓ.atom.rel, proj ∘ ℓ.atom.args⟩, ℓ.positive⟩
                ineqs := (List.finRange m).flatMap fun i =>
                  ((List.finRange m).filter fun j => i != j).map fun j => (i, j) }
          else none
    let _ : ∀ d : ℕ, Fintype (TotalPreorder d) := fun d => Fintype.ofFinite _
    let VarOrd : Type := Σ i : VarTilde, TotalPreorder (arityTilde i)
    let arityOrd : VarOrd → ℕ := fun p => arityTilde p.1
    let liftClauses : List (NegatedConjunct L arityOrd) :=
      (List.finRange tauRelList.length).flatMap fun k =>
        (Finset.univ.toList : List (TotalPreorder (tauRelList.get k).1)).map fun ω =>
          { width := (tauRelList.get k).1
            tauLits := [⟨⟨(tauRelList.get k).1, (tauRelList.get k).2, id⟩, true⟩]
            sigmaLits := [⟨⟨⟨.inr k, ω⟩, id⟩, false⟩]
            ineqs := [] }
    have hmem_lift : ∀ (k : UsedRel) (ω : TotalPreorder (tauRelList.get k).1),
        { width := (tauRelList.get k).1
          tauLits := [⟨⟨(tauRelList.get k).1, (tauRelList.get k).2, id⟩, true⟩]
          sigmaLits := [⟨⟨⟨.inr k, ω⟩, id⟩, false⟩]
          ineqs := [] } ∈ liftClauses := fun k ω =>
      List.mem_flatMap.mpr ⟨k, List.mem_finRange k,
        List.mem_map.mpr ⟨ω, Finset.mem_toList.mpr (Finset.mem_univ ω), rfl⟩⟩
    let permClauses : List (NegatedConjunct L arityOrd) :=
      enrClauses.flatMap fun C =>
        (Finset.univ.toList : List (Equiv.Perm (Fin C.width))).map fun π =>
          { width := C.width
            tauLits := []
            sigmaLits := C.sigmaLits.map fun ℓ =>
              ⟨⟨⟨ℓ.atom.rel, totalPreorderOf (π ∘ ℓ.atom.args)⟩, ℓ.atom.args⟩, ℓ.positive⟩
            ineqs := [] }
    let Ψ : Sentence L :=
      { Var := VarOrd
        arity := arityOrd
        conjuncts := liftClauses ++ permClauses }
    have hΨ_mono : Ψ.IsMonotone := by
      intro C hC ℓ hℓ
      simp only [Ψ, List.mem_append] at hC
      rcases hC with hC | hC
      · dsimp only [liftClauses] at hC
        rw [List.mem_flatMap] at hC; obtain ⟨k, _, hC⟩ := hC
        obtain ⟨ω, _, rfl⟩ := List.mem_map.mp hC
        simp only [List.mem_singleton] at hℓ
        rw [hℓ]
      · simp only [permClauses, List.mem_flatMap, List.mem_map] at hC
        obtain ⟨C₀, _, π, _, rfl⟩ := hC
        simp at hℓ
    have hΨ_noineq : Ψ.IsWithoutIneq := by
      intro C hC
      simp only [Ψ, List.mem_append] at hC
      rcases hC with hC | hC
      · dsimp only [liftClauses] at hC
        rw [List.mem_flatMap] at hC; obtain ⟨k, _, hC⟩ := hC
        obtain ⟨ω, _, rfl⟩ := List.mem_map.mp hC; rfl
      · simp only [permClauses, List.mem_flatMap, List.mem_map] at hC
        obtain ⟨C₀, _, π, _, rfl⟩ := hC; rfl
    refine ⟨Ψ, hΨ_mono, hΨ_noineq, fun M sM _ => ⟨?_, ?_⟩⟩
    · -- Forward direction: `Φ.Realize M → Ψ.Realize M` via compactness + infinite Ramsey.
      intro hΦM
      let prodStruct : L.Structure (M × ℕ) :=
        { funMap := fun f => isEmptyElim f
          RelMap := fun r x => RelMap r (Prod.fst ∘ x) }
      let _ : L.Structure (M × ℕ) := prodStruct
      let X : Type := ∀ i : VarTilde, (Fin (arityTilde i) → M × ℕ) → Bool
      let enrSat (R : X) (C : NegatedConjunct L arityTilde) (v : Fin C.width → M × ℕ) : Prop :=
        ¬ C.BodyHolds (fun i => {x | R i x = true}) v
      let liftSat (R : X) (k : UsedRel) (x : Fin (tauRelList.get k).1 → M × ℕ) : Prop :=
        RelMap (tauRelList.get k).2 (Prod.fst ∘ x) → R (.inr k) x = true
      let K (S : Finset (M × ℕ)) : Set X :=
        {R | (∀ k : UsedRel, ∀ x : Fin (tauRelList.get k).1 → M × ℕ,
                (∀ j, x j ∈ S) → liftSat R k x) ∧
             (∀ C ∈ enrClauses, ∀ v : Fin C.width → M × ℕ,
                (∀ j, v j ∈ S) → enrSat R C v)}
      have hK_nonempty : ∀ S : Finset (M × ℕ), (K S).Nonempty := by
        intro S
        let subStruct : L.Structure S :=
          { funMap := fun f => isEmptyElim f
            RelMap := fun r x => RelMap r (fun j => (x j).1.1) }
        let hHom : S →[L] M :=
          { toFun := fun x => x.1.1
            map_fun' := fun f => isEmptyElim f
            map_rel' := fun _ _ h => h }
        have hΦS : @Sentence.Realize L Φ S subStruct := hinv S M ⟨hHom⟩ hΦM
        obtain ⟨RS, hRS⟩ := hΦS
        let R : X := fun i x =>
          if h : ∀ j, x j ∈ S then
            match i with
            | .inl i₀ => decide ((fun j => (⟨x j, h j⟩ : S)) ∈ RS i₀)
            | .inr k => decide (RelMap (tauRelList.get k).2 (Prod.fst ∘ x))
          else false
        refine ⟨R, fun k x hx => ?_, fun C hC v hv => ?_⟩
        · intro hrel
          dsimp only [liftSat, R]
          have hx' : ∀ j : Fin (arityTilde (.inr k)), x j ∈ S := hx
          rw [dite_eq_left_of_eq_true (eq_true hx')]
          exact decide_eq_true hrel
        · simp only [enrClauses, List.mem_flatMap, List.mem_filterMap] at hC
          obtain ⟨C_raw, hC_raw, e, _, hsome⟩ := hC
          split at hsome
          · rename_i he_ok
            injection hsome with hC_eq
            subst hC_eq
            intro ⟨_, hsig, hineq⟩
            simp only [rawClauses, List.mem_map, List.mem_attach, true_and] at hC_raw
            obtain ⟨⟨C₀, hC₀⟩, rfl⟩ := hC_raw
            let m := Fintype.card (Quotient e)
            let qEquiv : Quotient e ≃ Fin m := Fintype.equivFin (Quotient e)
            let proj : Fin C₀.width → Fin m := fun i => qEquiv (Quotient.mk e i)
            let vS : Fin C₀.width → S := fun i => ⟨v (proj i), hv (proj i)⟩
            refine hRS C₀ hC₀ vS ⟨fun ℓ hℓ => ?_, fun ℓ hℓ => ?_, fun p hp => ?_⟩
            · let idx := lookupRel C₀ hC₀ ℓ hℓ
              have hmem :
                  ⟨⟨.inr idx.1, proj ∘ (ℓ.atom.args ∘ Fin.cast idx.2.1)⟩, ℓ.positive⟩ ∈
                    List.map (fun ℓ' : SigmaLiteral arityTilde C₀.width =>
                      SigmaLiteral.mk ⟨ℓ'.atom.rel, proj ∘ ℓ'.atom.args⟩ ℓ'.positive)
                      ((C₀.sigmaLits.map fun ℓ' =>
                        ⟨⟨.inl ℓ'.atom.rel, ℓ'.atom.args⟩, ℓ'.positive⟩) ++
                       (C₀.tauLits.attach.map fun ⟨ℓ', hℓ'⟩ =>
                        let idx' := lookupRel C₀ hC₀ ℓ' hℓ'
                        ⟨⟨.inr idx'.1, ℓ'.atom.args ∘ Fin.cast idx'.2.1⟩, ℓ'.positive⟩)) := by
                exact List.mem_map.mpr
                  ⟨⟨⟨.inr idx.1, ℓ.atom.args ∘ Fin.cast idx.2.1⟩, ℓ.positive⟩,
                    List.mem_append_right _ (List.mem_map.mpr ⟨⟨ℓ, hℓ⟩, List.mem_attach _ _, rfl⟩),
                    rfl⟩
              have hℓ' := hsig _ hmem
              have hcast : ∀ j : Fin (arityTilde (.inr idx.1)),
                  (v ∘ proj ∘ ℓ.atom.args ∘ Fin.cast idx.2.1) j ∈ S := fun j => hv _
              have hrel_eq : RelMap (tauRelList.get idx.1).2 (Prod.fst ∘
                  (v ∘ proj ∘ ℓ.atom.args ∘ Fin.cast idx.2.1)) ↔
                  RelMap ℓ.atom.rel (fun j => (vS (ℓ.atom.args j)).1.1) := by
                have hgen : ∀ (s : Σ k, L.Relations k) (h1 : s.1 = ℓ.atom.arity)
                    (h2 : HEq s.2 ℓ.atom.rel),
                    RelMap s.2 (Prod.fst ∘ (v ∘ proj ∘ ℓ.atom.args ∘ Fin.cast h1)) ↔
                    RelMap ℓ.atom.rel (fun j => (vS (ℓ.atom.args j)).1.1) := by
                  rintro ⟨a, b⟩ h1 h2; dsimp only at h1 h2; subst h1; cases eq_of_heq h2; rfl
                exact hgen (tauRelList.get idx.1) idx.2.1 idx.2.2
              cases hpos : ℓ.positive
              · replace hℓ' := sigmaMk_holds_neg hpos hℓ'
                dsimp only [R, Set.mem_ofPred_eq] at hℓ'
                split at hℓ'
                · simp only [decide_eq_true_eq] at hℓ'
                  rw [TauLiteral.holds_iff_of_neg hpos]
                  exact fun h => hℓ' (hrel_eq.mpr h)
                · exact absurd hcast ‹_›
              · replace hℓ' := sigmaMk_holds_pos hpos hℓ'
                dsimp only [R, Set.mem_ofPred_eq] at hℓ'
                split at hℓ'
                · simp only [decide_eq_true_eq] at hℓ'
                  rw [TauLiteral.holds_iff_of_pos hpos]
                  exact hrel_eq.mp hℓ'
                · exact absurd hcast ‹_›
            · have hmem :
                  ⟨⟨.inl ℓ.atom.rel, proj ∘ ℓ.atom.args⟩, ℓ.positive⟩ ∈
                    List.map (fun ℓ' : SigmaLiteral arityTilde C₀.width =>
                      SigmaLiteral.mk ⟨ℓ'.atom.rel, proj ∘ ℓ'.atom.args⟩ ℓ'.positive)
                      ((C₀.sigmaLits.map fun ℓ' =>
                        ⟨⟨.inl ℓ'.atom.rel, ℓ'.atom.args⟩, ℓ'.positive⟩) ++
                       (C₀.tauLits.attach.map fun ⟨ℓ', hℓ'⟩ =>
                        let idx' := lookupRel C₀ hC₀ ℓ' hℓ'
                        ⟨⟨.inr idx'.1, ℓ'.atom.args ∘ Fin.cast idx'.2.1⟩, ℓ'.positive⟩)) :=
                List.mem_map_of_mem (List.mem_append_left _ (List.mem_map_of_mem hℓ))
              have hℓ' := hsig _ hmem
              have hcast : ∀ j : Fin (arityTilde (.inl ℓ.atom.rel)),
                  (v ∘ proj ∘ ℓ.atom.args) j ∈ S := fun j => hv _
              cases hpos : ℓ.positive
              · replace hℓ' := sigmaMk_holds_neg hpos hℓ'
                rw [SigmaLiteral.holds_iff_of_neg hpos]
                dsimp only [R, Set.mem_ofPred_eq] at hℓ'
                split at hℓ'
                · simp only [decide_eq_true_eq] at hℓ'
                  exact hℓ'
                · exact absurd hcast ‹_›
              · replace hℓ' := sigmaMk_holds_pos hpos hℓ'
                rw [SigmaLiteral.holds_iff_of_pos hpos]
                dsimp only [R, Set.mem_ofPred_eq] at hℓ'
                split at hℓ'
                · simp only [decide_eq_true_eq] at hℓ'
                  exact hℓ'
                · exact absurd hcast ‹_›
            · have hne : proj p.1 ≠ proj p.2 := fun heq =>
                he_ok p hp (Quotient.exact (qEquiv.injective heq))
              have hpair : (proj p.1, proj p.2) ∈
                  (List.finRange m).flatMap fun i =>
                    ((List.finRange m).filter fun j => i != j).map fun j => (i, j) := by
                simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
                  List.mem_filter, bne_iff_ne]
                exact ⟨proj p.1, proj p.2, hne, rfl⟩
              have hvp := hineq (proj p.1, proj p.2) hpair
              intro heq
              exact hvp (congrArg (fun z : S => z.1) heq)
          · simp at hsome
      have hK_closed : ∀ S : Finset (M × ℕ), IsClosed (K S) := by
        intro S
        let _ : Fintype S := Finset.fintypeCoeSort S
        have h1 : IsClosed {R : X | ∀ k : UsedRel, ∀ x : Fin (tauRelList.get k).1 → S,
            liftSat R k (fun j => (x j).1)} := by
          have h1eq : {R : X | ∀ k : UsedRel, ∀ x : Fin (tauRelList.get k).1 → S,
              liftSat R k (fun j => (x j).1)} =
              ⋂ k : UsedRel, ⋂ x : Fin (tauRelList.get k).1 → S,
                {R : X | liftSat R k (fun j => (x j).1)} := by ext R; simp
          rw [h1eq]
          refine isClosed_iInter fun k => isClosed_iInter fun x => ?_
          by_cases hrel : RelMap (tauRelList.get k).2 (Prod.fst ∘ (fun j => (x j).1))
          · have heq : {R : X | liftSat R k (fun j => (x j).1)} =
                {R : X | R (.inr k) (fun j => (x j).1) = true} := by
              ext R
              change (RelMap (tauRelList.get k).2 (Prod.fst ∘ fun j => (x j).1) →
                R (.inr k) (fun j => (x j).1) = true) ↔ R (.inr k) (fun j => (x j).1) = true
              simp only [hrel, true_imp_iff]
            rw [heq]
            exact isClosed_eq ((continuous_apply _).comp (continuous_apply _)) continuous_const
          · have heq : {R : X | liftSat R k (fun j => (x j).1)} = Set.univ := by
              ext R
              change (RelMap (tauRelList.get k).2 (Prod.fst ∘ fun j => (x j).1) →
                R (.inr k) (fun j => (x j).1) = true) ↔ True
              simp only [hrel, false_imp_iff]
            rw [heq]; exact isClosed_univ
        have h2 : IsClosed {R : X | ∀ C ∈ enrClauses, ∀ v : Fin C.width → S,
            enrSat R C (fun j => (v j).1)} := by
          have h2eq : {R : X | ∀ C ∈ enrClauses, ∀ v : Fin C.width → S,
              enrSat R C (fun j => (v j).1)} =
              ⋂ C, ⋂ (_ : C ∈ enrClauses), ⋂ v : Fin C.width → S,
                {R : X | enrSat R C (fun j => (v j).1)} := by ext R; simp
          rw [h2eq]
          refine isClosed_iInter fun C => isClosed_iInter fun _ => isClosed_iInter fun v => ?_
          have hopen : IsOpen {R : X | C.BodyHolds (fun i => {x | R i x = true})
              (fun j => (v j).1)} := by
            rw [NegatedConjunct.setOf_bodyHolds_eq]
            refine IsOpen.inter isOpen_const (IsOpen.inter ?_ isOpen_const)
            have hlist : ∀ (ls : List (SigmaLiteral arityTilde C.width)),
                IsOpen {R : X | ∀ ℓ ∈ ls, ℓ.Holds (fun i => {x | R i x = true})
                  (fun j => (v j).1)} := by
              intro ls
              induction ls with
              | nil => simp
              | cons ℓ rest ih =>
                have heq : {R : X | ∀ ℓ' ∈ ℓ :: rest, ℓ'.Holds (fun i => {x | R i x = true})
                    (fun j => (v j).1)} =
                    {R : X | ℓ.Holds (fun i => {x | R i x = true}) (fun j => (v j).1)} ∩
                    {R : X | ∀ ℓ' ∈ rest, ℓ'.Holds (fun i => {x | R i x = true})
                      (fun j => (v j).1)} := by
                  ext R; simp
                rw [heq]
                refine IsOpen.inter ?_ ih
                have hcont : Continuous (fun R : X => R ℓ.atom.rel ((fun j => (v j).1) ∘
                    ℓ.atom.args)) := (continuous_apply _).comp (continuous_apply ℓ.atom.rel)
                cases hp : ℓ.positive
                · simp only [SigmaLiteral.holds_iff_of_neg hp, Set.mem_ofPred_eq, Bool.not_eq_true]
                  exact (isOpen_discrete ({false} : Set Bool)).preimage hcont
                · simp only [SigmaLiteral.holds_iff_of_pos hp, Set.mem_ofPred_eq]
                  exact (isOpen_discrete ({true} : Set Bool)).preimage hcont
            exact hlist C.sigmaLits
          exact hopen.isClosed_compl
        have hK_eq : K S =
            {R : X | ∀ k : UsedRel, ∀ x : Fin (tauRelList.get k).1 → S,
              liftSat R k (fun j => (x j).1)} ∩
            {R : X | ∀ C ∈ enrClauses, ∀ v : Fin C.width → S,
              enrSat R C (fun j => (v j).1)} := by
          ext R
          simp only [K, Set.mem_inter_iff, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨hl, he⟩
            exact ⟨fun k x => hl k (fun j => (x j).1) (fun j => (x j).2),
                   fun C hC v => he C hC (fun j => (v j).1) (fun j => (v j).2)⟩
          · rintro ⟨hl, he⟩
            exact ⟨fun k x hx => hl k (fun j => ⟨x j, hx j⟩),
                   fun C hC v hv => he C hC (fun j => ⟨v j, hv j⟩)⟩
        rw [hK_eq]
        exact h1.inter h2
      have hX_compact : IsCompact (Set.univ : Set X) := by
        have : (Set.univ : Set X) = {x : X | ∀ i, x i ∈ Set.univ} := by ext; simp
        rw [this]
        refine isCompact_pi_infinite fun i => ?_
        have : (Set.univ : Set ((Fin (arityTilde i) → M × ℕ) → Bool)) =
            {f | ∀ x, f x ∈ Set.univ} := by ext; simp
        rw [this]
        exact isCompact_pi_infinite fun _ => isCompact_univ
      have hK_compact : ∀ S : Finset (M × ℕ), IsCompact (K S) := fun S =>
        hX_compact.of_isClosed_subset (hK_closed S) (Set.subset_univ _)
      have hK_dir : Directed (· ⊇ ·) K := fun S₁ S₂ =>
        ⟨S₁ ∪ S₂,
          fun R ⟨hl, he⟩ => ⟨fun k x hx => hl k x fun j => Finset.mem_union_left _ (hx j),
            fun C hC v hv => he C hC v fun j => Finset.mem_union_left _ (hv j)⟩,
          fun R ⟨hl, he⟩ => ⟨fun k x hx => hl k x fun j => Finset.mem_union_right _ (hx j),
            fun C hC v hv => he C hC v fun j => Finset.mem_union_right _ (hv j)⟩⟩
      obtain ⟨RB, hRB⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
        K hK_dir hK_nonempty hK_compact hK_closed
      have hRB_lift : ∀ (k : UsedRel) (x : Fin (tauRelList.get k).1 → M × ℕ), liftSat RB k x :=
        fun k x => (Set.mem_iInter.mp hRB (Finset.univ.image x)).1 k x
          fun j => Finset.mem_image_of_mem x (Finset.mem_univ j)
      have hRB_enr : ∀ C ∈ enrClauses, ∀ v : Fin C.width → M × ℕ, enrSat RB C v :=
        fun C hC v => (Set.mem_iInter.mp hRB (Finset.univ.image v)).2 C hC v
          fun j => Finset.mem_image_of_mem v (Finset.mem_univ j)
      let _ : Fintype VarTilde := Fintype.ofFinite _
      let Rmax : ℕ := Finset.univ.sup arityTilde
      have har_le : ∀ i : VarTilde, arityTilde i ≤ Rmax := fun i =>
        Finset.le_sup (Finset.mem_univ i)
      let Color : Type :=
        ∀ i : VarTilde, (Fin (arityTilde i) → M) → (Fin (arityTilde i) → Fin (Rmax + 1)) → Bool
      let col : ∀ s ≤ Rmax, (u : Fin s → ℕ) → StrictMono u → Color :=
        fun s _ u _ i a ρ =>
          RB i (fun j => (a j, if h : (ρ j : ℕ) < s then u ⟨(ρ j : ℕ), h⟩ else 0))
      obtain ⟨g, hg, b, hb⟩ := exists_strictMono_ramsey_all Rmax col
      let Rord : ∀ p : VarOrd, Set (Fin (arityOrd p) → M) := fun ⟨i, ω⟩ =>
        {a | RB i (fun j => (a j, g (ω.rank j))) = true}
      refine ⟨Rord, fun C hC => ?_⟩
      simp only [Ψ, List.mem_append] at hC
      rcases hC with hC | hC
      · dsimp only [liftClauses] at hC
        rw [List.mem_flatMap] at hC; obtain ⟨k, _, hC⟩ := hC
        obtain ⟨ω, _, rfl⟩ := List.mem_map.mp hC
        intro v ⟨ht, hs, _⟩
        have hrel : RelMap (tauRelList.get k).2 v := by
          have h := ht ⟨⟨(tauRelList.get k).1, (tauRelList.get k).2, id⟩, true⟩ (by simp)
          simpa using h
        have hnot : v ∉ Rord ⟨.inr k, ω⟩ := by
          have h := hs ⟨⟨⟨.inr k, ω⟩, id⟩, false⟩ (by simp)
          exact h
        exact hnot (hRB_lift k (fun j => (v j, g (ω.rank j))) hrel)
      · simp only [permClauses, List.mem_flatMap, List.mem_map] at hC
        obtain ⟨C₀, hC₀, π, _, rfl⟩ := hC
        have hC₀_tau : C₀.tauLits = [] := by
          simp only [enrClauses, List.mem_flatMap, List.mem_filterMap] at hC₀
          obtain ⟨_, _, _, _, hsome⟩ := hC₀
          split at hsome
          · injection hsome with hC_eq; rw [← hC_eq]
          · simp at hsome
        intro v ⟨_, hs, _⟩
        let v' : Fin C₀.width → M × ℕ := fun j => (v j, g (π j))
        refine hRB_enr C₀ hC₀ v' ⟨fun t ht => by simp [hC₀_tau] at ht, fun ℓ hℓ => ?_,
          fun p hp => ?_⟩
        · have hmem :
              (⟨⟨⟨ℓ.atom.rel, totalPreorderOf (π ∘ ℓ.atom.args)⟩, ℓ.atom.args⟩, ℓ.positive⟩ :
                  SigmaLiteral arityOrd C₀.width) ∈
                C₀.sigmaLits.map (fun ℓ' : SigmaLiteral arityTilde C₀.width =>
                  SigmaLiteral.mk ⟨⟨ℓ'.atom.rel, totalPreorderOf (π ∘ ℓ'.atom.args)⟩,
                    ℓ'.atom.args⟩ ℓ'.positive) := List.mem_map_of_mem hℓ
          have hℓ' := hs _ hmem
          let ω := totalPreorderOf (π ∘ ℓ.atom.args)
          obtain ⟨s, hs_le, u, hu, ρ, hfu, hρ⟩ :=
            ω.rank_eq_of_strictMono (fun j => (π (ℓ.atom.args j) : ℕ)) (by
              ext a b; simp [ω, totalPreorderOf, Function.comp_apply])
          have hs_le_Rmax : s ≤ Rmax := hs_le.trans (har_le ℓ.atom.rel)
          let ρ' : Fin (arityTilde ℓ.atom.rel) → Fin (Rmax + 1) :=
            fun j => ⟨(ρ j : ℕ), by omega⟩
          have hram1 := congrFun (congrFun (congrFun
            (hb s hs_le_Rmax u hu) ℓ.atom.rel) (v ∘ ℓ.atom.args)) ρ'
          have hram2 := congrFun (congrFun (congrFun
            (hb s hs_le_Rmax (fun k : Fin s => (k : ℕ)) (fun _ _ h => h))
            ℓ.atom.rel) (v ∘ ℓ.atom.args)) ρ'
          have hcol_eq : RB ℓ.atom.rel (v' ∘ ℓ.atom.args) =
              RB ℓ.atom.rel (fun j => (v (ℓ.atom.args j), g (ω.rank j))) := by
            have h1 : col s hs_le_Rmax (g ∘ u) (hg.comp hu) ℓ.atom.rel (v ∘ ℓ.atom.args) ρ' =
                RB ℓ.atom.rel (v' ∘ ℓ.atom.args) := by
              dsimp only [col, ρ']
              congr 1; ext j
              · rfl
              · simp only [(ρ j).2, ↓reduceDIte, Fin.eta, v', Function.comp_apply]
                rw [← hfu j]
            have h2 : col s hs_le_Rmax (g ∘ fun k : Fin s => (k : ℕ))
                  (hg.comp fun _ _ h => h) ℓ.atom.rel (v ∘ ℓ.atom.args) ρ' =
                RB ℓ.atom.rel (fun j => (v (ℓ.atom.args j), g (ω.rank j))) := by
              dsimp only [col, ρ']
              congr 1; ext j
              · rfl
              · dsimp only
                split
                · simp only [Function.comp_apply, hρ j]
                · exact absurd (ρ j).2 ‹_›
            rw [← h1, ← h2]
            exact hram1.trans hram2.symm
          cases hpos : ℓ.positive
          · replace hℓ' := sigmaMk_holds_neg hpos hℓ'
            rw [SigmaLiteral.holds_iff_of_neg hpos]
            dsimp only [Rord, Set.mem_ofPred_eq] at hℓ' ⊢
            rwa [hcol_eq]
          · replace hℓ' := sigmaMk_holds_pos hpos hℓ'
            rw [SigmaLiteral.holds_iff_of_pos hpos]
            dsimp only [Rord, Set.mem_ofPred_eq] at hℓ' ⊢
            rwa [hcol_eq]
        · have hp_ne : p.1 ≠ p.2 := by
            simp only [enrClauses, List.mem_flatMap, List.mem_filterMap] at hC₀
            obtain ⟨C_raw, _, e, _, hsome⟩ := hC₀
            split at hsome
            · injection hsome with hC_eq
              subst hC_eq
              simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
                List.mem_filter, bne_iff_ne] at hp
              obtain ⟨i, j, hij, hpair⟩ := hp
              exact (congrArg Prod.fst hpair) ▸ (congrArg Prod.snd hpair) ▸ hij
            · simp at hsome
          intro heq
          exact hp_ne (π.injective (Fin.ext (hg.injective (congrArg Prod.snd heq))))
    · -- Backward direction: `Ψ.Realize M → Φ.Realize M`.
      rintro ⟨Rord, hRord⟩
      let _ : Fintype M := Fintype.ofFinite M
      let eM : M ≃ Fin (Fintype.card M) := Fintype.equivFin M
      let Rtilde : ∀ i : VarTilde, Set (Fin (arityTilde i) → M) := fun i =>
        {x | x ∈ Rord ⟨i, totalPreorderOf (eM ∘ x)⟩}
      let Mtilde : L.Structure M :=
        { funMap := fun f => isEmptyElim f
          RelMap := fun {n} r x =>
            if h : ∃ k : UsedRel, (tauRelList.get k).1 = n ∧ HEq (tauRelList.get k).2 r then
              x ∘ Fin.cast h.choose_spec.1 ∈ Rtilde (.inr h.choose)
            else @RelMap L M sM n r x }
      have hHom : @FirstOrder.Language.Hom L M M sM Mtilde :=
        @FirstOrder.Language.Hom.mk L M M sM Mtilde id (fun f => isEmptyElim f)
          fun {n} r x hrel => by
          change (if h : ∃ k : UsedRel, (tauRelList.get k).1 = n ∧ HEq (tauRelList.get k).2 r then
            x ∘ Fin.cast h.choose_spec.1 ∈ Rtilde (.inr h.choose)
          else @RelMap L M sM n r x)
          split
          · rename_i hex
            let k := hex.choose
            obtain ⟨hk1, hk2⟩ := hex.choose_spec
            let ω := totalPreorderOf (eM ∘ (x ∘ Fin.cast hk1))
            have hcl : { width := (tauRelList.get k).1
                         tauLits := [⟨⟨(tauRelList.get k).1, (tauRelList.get k).2, id⟩, true⟩]
                         sigmaLits := [⟨⟨⟨.inr k, ω⟩, id⟩, false⟩]
                         ineqs := [] } ∈ Ψ.conjuncts :=
              List.mem_append_left _ (hmem_lift k ω)
            have hnot := hRord _ hcl (x ∘ Fin.cast hk1)
            by_contra hnotmem
            refine hnot ⟨?_, ?_, by simp⟩
            · intro ℓ hℓ
              simp only [List.mem_singleton] at hℓ
              rw [hℓ]
              rw [@TauLiteral.holds_pos L _ M sM]
              have hgen : ∀ (s : Σ j, L.Relations j) (h1 : s.1 = n) (h2 : HEq s.2 r),
                  @RelMap L M sM s.1 s.2 (x ∘ Fin.cast h1) := by
                intro s h1 h2
                have hsr : s = ⟨n, r⟩ := Sigma.ext h1 h2
                subst hsr
                exact hrel
              exact hgen (tauRelList.get k) hk1 hk2
            · intro ℓ hℓ
              simp only [List.mem_singleton] at hℓ
              rw [hℓ]; exact hnotmem
          · exact hrel
      have hΦtilde : @Sentence.Realize L Φ M Mtilde := by
        refine ⟨fun i => Rtilde (.inl i), fun C hC v hv => ?_⟩
        let e : Setoid (Fin C.width) := Setoid.ker v
        let m := Fintype.card (Quotient e)
        let qEquiv : Quotient e ≃ Fin m := Fintype.equivFin (Quotient e)
        let proj : Fin C.width → Fin m := fun i => qEquiv (Quotient.mk e i)
        let vbar : Fin m → M := fun j => Quotient.liftOn (qEquiv.symm j) v (fun _ _ h => h)
        have hv_eq : ∀ i, vbar (proj i) = v i := fun i => by simp [vbar, proj]
        have hvbar_inj : Function.Injective vbar := by
          intro j₁ j₂ heq
          have hq : Quotient.mk e (Quotient.out (qEquiv.symm j₁)) =
              Quotient.mk e (Quotient.out (qEquiv.symm j₂)) := by
            apply Quotient.sound
            change v _ = v _
            have h1 : vbar j₁ = v (Quotient.out (qEquiv.symm j₁)) := by
              conv_lhs =>
                rw [show j₁ = qEquiv (qEquiv.symm j₁) from (qEquiv.apply_symm_apply j₁).symm]
              conv_lhs => rw [← Quotient.out_eq (qEquiv.symm j₁)]
              simp only [vbar, Equiv.symm_apply_apply, Quotient.liftOn_mk]
            have h2 : vbar j₂ = v (Quotient.out (qEquiv.symm j₂)) := by
              conv_lhs =>
                rw [show j₂ = qEquiv (qEquiv.symm j₂) from (qEquiv.apply_symm_apply j₂).symm]
              conv_lhs => rw [← Quotient.out_eq (qEquiv.symm j₂)]
              simp only [vbar, Equiv.symm_apply_apply, Quotient.liftOn_mk]
            exact h1.symm.trans (heq.trans h2)
          rw [Quotient.out_eq, Quotient.out_eq] at hq
          exact qEquiv.symm.injective hq
        let img : Finset (Fin (Fintype.card M)) := Finset.univ.image (eM ∘ vbar)
        have himg_card : img.card = m := by
          rw [Finset.card_image_of_injective _ (eM.injective.comp hvbar_inj), Finset.card_univ,
            Fintype.card_fin]
        let eImg : Fin m ≃o img := img.orderIsoOfFin himg_card
        let π : Equiv.Perm (Fin m) :=
          Equiv.ofBijective (fun j => eImg.symm ⟨eM (vbar j),
            Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)
            ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun j₁ j₂ heq => by
              have hval := congrArg (fun z => (eImg z).1) heq
              simp only [OrderIso.apply_symm_apply] at hval
              exact hvbar_inj (eM.injective hval), rfl⟩)
        have hπ_le : ∀ j₁ j₂ : Fin m, π j₁ ≤ π j₂ ↔ eM (vbar j₁) ≤ eM (vbar j₂) := by
          intro j₁ j₂
          have := eImg.le_iff_le (x := π j₁) (y := π j₂)
          simp only [π, Equiv.ofBijective_apply, OrderIso.apply_symm_apply] at this
          exact this.symm
        have he_ok : ∀ p ∈ C.ineqs, ¬ e.r p.1 p.2 := fun p hp heq => hv.2.2 p hp heq
        let C_raw : NegatedConjunct L arityTilde :=
          { width := C.width
            tauLits := []
            sigmaLits :=
              (C.sigmaLits.map fun ℓ => ⟨⟨.inl ℓ.atom.rel, ℓ.atom.args⟩, ℓ.positive⟩) ++
              (C.tauLits.attach.map fun ⟨ℓ, hℓ⟩ =>
                let idx := lookupRel C hC ℓ hℓ
                ⟨⟨.inr idx.1, ℓ.atom.args ∘ Fin.cast idx.2.1⟩, ℓ.positive⟩)
            ineqs := C.ineqs }
        have hC_raw_mem : C_raw ∈ rawClauses := by
          simp only [rawClauses, List.mem_map, List.mem_attach, true_and]
          exact ⟨⟨C, hC⟩, rfl⟩
        let C_enr : NegatedConjunct L arityTilde :=
          { width := m
            tauLits := []
            sigmaLits := C_raw.sigmaLits.map fun ℓ =>
              ⟨⟨ℓ.atom.rel, proj ∘ ℓ.atom.args⟩, ℓ.positive⟩
            ineqs := (List.finRange m).flatMap fun i =>
              ((List.finRange m).filter fun j => i != j).map fun j => (i, j) }
        have hC_enr_mem : C_enr ∈ enrClauses := by
          simp only [enrClauses, List.mem_flatMap, List.mem_filterMap]
          refine ⟨C_raw, hC_raw_mem, e, Finset.mem_toList.mpr (Finset.mem_univ _), ?_⟩
          split
          · rfl
          · exact absurd he_ok ‹_›
        let C_perm : NegatedConjunct L arityOrd :=
          { width := m
            tauLits := []
            sigmaLits := C_enr.sigmaLits.map fun ℓ =>
              ⟨⟨⟨ℓ.atom.rel, totalPreorderOf (π ∘ ℓ.atom.args)⟩, ℓ.atom.args⟩, ℓ.positive⟩
            ineqs := [] }
        have hC_perm_mem : C_perm ∈ Ψ.conjuncts := by
          refine List.mem_append_right _ ?_
          simp only [permClauses, List.mem_flatMap, List.mem_map, Finset.mem_toList,
            Finset.mem_univ, true_and]
          exact ⟨C_enr, hC_enr_mem, π, rfl⟩
        refine hRord C_perm hC_perm_mem vbar
          ⟨fun t ht => by simp [C_perm] at ht, fun ℓ hℓ => ?_, fun p hp => by simp [C_perm] at hp⟩
        simp only [C_perm, C_enr, C_raw, List.mem_map, List.mem_append] at hℓ
        obtain ⟨ℓ₁, ⟨ℓ₀, hℓ₀, rfl⟩, rfl⟩ := hℓ
        rcases hℓ₀ with ⟨ℓs, hℓs, rfl⟩ | hℓt
        · have hmem := hv.2.1 ℓs hℓs
          have hv_comp : vbar ∘ (proj ∘ ℓs.atom.args) = v ∘ ℓs.atom.args :=
            funext fun j => hv_eq _
          have hpre_s : totalPreorderOf (π ∘ (proj ∘ ℓs.atom.args)) =
              totalPreorderOf (eM ∘ (v ∘ ℓs.atom.args)) := by
            ext a b
            simp only [totalPreorderOf, Function.comp_apply, decide_eq_decide]
            rw [← hv_eq, ← hv_eq]
            exact hπ_le _ _
          cases hpos : ℓs.positive
          · replace hmem := (SigmaLiteral.holds_iff_of_neg hpos _ _).mp hmem
            rw [SigmaLiteral.holds_neg]
            change vbar ∘ (proj ∘ ℓs.atom.args) ∉
              Rord ⟨.inl ℓs.atom.rel, totalPreorderOf (π ∘ (proj ∘ ℓs.atom.args))⟩
            rw [hv_comp]
            intro h
            exact hmem ((congrArg (fun ω : TotalPreorder (arityTilde (.inl ℓs.atom.rel)) =>
              (v ∘ ℓs.atom.args) ∈ Rord ⟨.inl ℓs.atom.rel, ω⟩) hpre_s).mp h)
          · replace hmem := (SigmaLiteral.holds_iff_of_pos hpos _ _).mp hmem
            rw [SigmaLiteral.holds_pos]
            change vbar ∘ (proj ∘ ℓs.atom.args) ∈
              Rord ⟨.inl ℓs.atom.rel, totalPreorderOf (π ∘ (proj ∘ ℓs.atom.args))⟩
            rw [hv_comp]
            exact (congrArg (fun ω : TotalPreorder (arityTilde (.inl ℓs.atom.rel)) =>
              (v ∘ ℓs.atom.args) ∈ Rord ⟨.inl ℓs.atom.rel, ω⟩) hpre_s).mpr hmem
        · obtain ⟨⟨ℓt, hℓt_mem⟩, _, rfl⟩ := hℓt
          let idx := lookupRel C hC ℓt hℓt_mem
          have hmem := hv.1 ℓt hℓt_mem
          have hv_comp : vbar ∘ (proj ∘ (ℓt.atom.args ∘ Fin.cast idx.2.1)) =
              (v ∘ ℓt.atom.args) ∘ Fin.cast idx.2.1 := funext fun j => hv_eq _
          have hpre_t : totalPreorderOf (π ∘ (proj ∘ (ℓt.atom.args ∘ Fin.cast idx.2.1))) =
              totalPreorderOf (eM ∘ ((v ∘ ℓt.atom.args) ∘ Fin.cast idx.2.1)) := by
            ext a b
            simp only [totalPreorderOf, Function.comp_apply, decide_eq_decide]
            rw [← hv_eq, ← hv_eq]
            exact hπ_le _ _
          have hex : ∃ k : UsedRel, (tauRelList.get k).1 = ℓt.atom.arity ∧
              HEq (tauRelList.get k).2 ℓt.atom.rel := ⟨idx.1, idx.2.1, idx.2.2⟩
          have hchoose_eq : hex.choose = idx.1 := by
            have hget : tauRelList.get hex.choose = tauRelList.get idx.1 := by
              cases h1 : tauRelList.get hex.choose
              cases h2 : tauRelList.get idx.1
              have hfst1 : (tauRelList.get hex.choose).1 = ℓt.atom.arity := hex.choose_spec.1
              have hfst2 : (tauRelList.get idx.1).1 = ℓt.atom.arity := idx.2.1
              have hsnd1 : HEq (tauRelList.get hex.choose).2 ℓt.atom.rel := hex.choose_spec.2
              have hsnd2 : HEq (tauRelList.get idx.1).2 ℓt.atom.rel := idx.2.2
              rw [h1] at hfst1 hsnd1; rw [h2] at hfst2 hsnd2
              dsimp only at hfst1 hfst2 hsnd1 hsnd2
              subst hfst1; subst hfst2
              exact Sigma.ext rfl (heq_of_eq (eq_of_heq (hsnd1.trans hsnd2.symm)))
            exact (List.Nodup.get_inj_iff htau_nodup).mp hget
          have hrel_iff : @RelMap L M Mtilde ℓt.atom.arity ℓt.atom.rel (v ∘ ℓt.atom.args) ↔
              (v ∘ ℓt.atom.args) ∘ Fin.cast idx.2.1 ∈ Rtilde (.inr idx.1) := by
            change (if h : _ then _ else _) ↔ _
            rw [dite_eq_left_of_eq_true (eq_true hex)]
            have hcast_eq : ∀ (k : UsedRel) (hk : (tauRelList.get k).1 = ℓt.atom.arity),
                k = idx.1 →
                ((v ∘ ℓt.atom.args) ∘ Fin.cast hk ∈ Rtilde (.inr k) ↔
                 (v ∘ ℓt.atom.args) ∘ Fin.cast idx.2.1 ∈ Rtilde (.inr idx.1)) := by
              rintro _ _ rfl; rfl
            exact hcast_eq hex.choose hex.choose_spec.1 hchoose_eq
          cases hpos : ℓt.positive
          · rw [TauLiteral.holds_iff_of_neg hpos] at hmem
            rw [SigmaLiteral.holds_neg]
            intro hR_in
            refine hmem (hrel_iff.mpr ?_)
            change vbar ∘ (proj ∘ (ℓt.atom.args ∘ Fin.cast idx.2.1)) ∈
              Rord ⟨.inr idx.1, totalPreorderOf (π ∘ (proj ∘ (ℓt.atom.args ∘ Fin.cast idx.2.1)))⟩
              at hR_in
            rw [hv_comp] at hR_in
            exact (congrArg (fun ω : TotalPreorder (arityTilde (.inr idx.1)) =>
              ((v ∘ ℓt.atom.args) ∘ Fin.cast idx.2.1) ∈ Rord ⟨.inr idx.1, ω⟩) hpre_t).mp hR_in
          · rw [TauLiteral.holds_iff_of_pos hpos] at hmem
            rw [SigmaLiteral.holds_pos]
            have hR_in := hrel_iff.mp hmem
            change vbar ∘ (proj ∘ (ℓt.atom.args ∘ Fin.cast idx.2.1)) ∈
              Rord ⟨.inr idx.1, totalPreorderOf (π ∘ (proj ∘ (ℓt.atom.args ∘ Fin.cast idx.2.1)))⟩
            rw [hv_comp]
            exact (congrArg (fun ω : TotalPreorder (arityTilde (.inr idx.1)) =>
              ((v ∘ ℓt.atom.args) ∘ Fin.cast idx.2.1) ∈ Rord ⟨.inr idx.1, ω⟩) hpre_t).mpr hR_in
      exact @hinv M M sM Mtilde _ _ ⟨hHom⟩ hΦtilde
  · rintro ⟨Ψ, hmono, hnoineq, heqv⟩ A B _ _ _ _ ⟨h⟩ hB
    exact (heqv A).mpr (realize_of_hom hmono hnoineq h ((heqv B).mp hB))

end Sentence
end PaperLib.Logic.SNP
