module

public import PaperLib.Computability.Simple.Hypersimple
public import PaperLib.Computability.TuringDegree.CEDegree

import PaperLib.Computability.Simple.DenseSimple
import TauCeti.Computability.RecursiveIn

/-!
# Computably Dominated Functions, Hyperimmune-Free Degrees, and Minimal Degrees

This module introduces computably dominated total functions (`Computability.ComputablyDominated`),
hyperimmune-free Turing degrees (`TuringDegree.IsHyperimmuneFree`), and minimal total Turing
degrees (`TuringDegree.IsMinimal`), developing their basic closure properties, degree-theoretic
characterizations, and separating witnesses relative to `⊥` and `TuringDegree.halting`:

- **Computably dominated functions**: a total function `g : ℕ → ℕ` is computably dominated if some
  total computable function `m : ℕ → ℕ` bounds `g` pointwise (`∀ x, g x ≤ m x`). This class
  contains all computable functions and is closed under downward domination, pointwise addition,
  and pointwise maximum; via `Set.hyperimmune_iff_not_computablyDominated`, an infinite set
  `X : Set ℕ` is hyperimmune if and only if its principal function `Nat.nth (· ∈ X)` is not
  computably dominated.
- **Hyperimmune-free Turing degrees**: a degree `d : TuringDegree` is hyperimmune-free if `d` is
  total and every total function `g : ℕ → ℕ` with `ofFun g ≤ d` is computably dominated.
  Hyperimmune-freedom is downward closed among total degrees, holds at `⊥`, fails at
  `TuringDegree.halting` and at every degree above a hypersimple set, and satisfies the exact
  characterization `TuringDegree.isHyperimmuneFree_iff_not_exists_hyperimmune`: a total degree `d`
  is hyperimmune-free if and only if it bounds no hyperimmune set (`¬ ∃ A : Set ℕ, A.Hyperimmune ∧
  ofSet A ≤ d`).
- **Minimal total Turing degrees**: a degree `d : TuringDegree` is minimal if `d` is total,
  `⊥ < d`, and every total degree `e ≤ d` equals `⊥` or `d`. We characterize minimality for
  total-function degrees `ofFun f` and set degrees `ofSet A`, prove that no computably enumerable
  degree (in particular `⊥` and `TuringDegree.halting`) is minimal via Sacks's density theorem
  (`TuringDegree.exists_isCE_Ioo`), and record non-minimality witnesses.

## Main declarations

- `Computability.ComputablyDominated`, `Computability.computablyDominated_def`,
  `Computability.computablyDominated_iff`, `Computable.computablyDominated`,
  `Computability.ComputablyDominated.of_le`, `Computability.ComputablyDominated.add`,
  `Computability.ComputablyDominated.max`,
  `Computability.not_computablyDominated_of_forall_lt`,
  `Set.hyperimmune_iff_not_computablyDominated`: computably dominated functions, closure
  properties, and principal-function link to hyperimmunity.
- `TuringDegree.IsHyperimmuneFree`, `TuringDegree.isHyperimmuneFree_def`,
  `TuringDegree.isHyperimmuneFree_iff`, `TuringDegree.IsHyperimmuneFree.isTotal`,
  `TuringDegree.IsHyperimmuneFree.computablyDominated`,
  `TuringDegree.IsHyperimmuneFree.mono`, `TuringDegree.isHyperimmuneFree_ofFun_iff`,
  `TuringDegree.isHyperimmuneFree_ofSet_iff`,
  `TuringDegree.ofFun_nth_le_ofSet`, `TuringDegree.ofFun_nth_eq_ofSet`,
  `TuringDegree.isHyperimmuneFree_iff_not_exists_hyperimmune`,
  `TuringDegree.isHyperimmuneFree_bot`,
  `TuringDegree.not_isHyperimmuneFree_ofSet_of_hypersimple`,
  `TuringDegree.not_isHyperimmuneFree_halting`: hyperimmune-free Turing degrees, equivalence with
  avoiding hyperimmune sets, and separation between `⊥` and `TuringDegree.halting`.
- `TuringDegree.IsMinimal`, `TuringDegree.isMinimal_def`, `TuringDegree.isMinimal_iff`,
  `TuringDegree.IsMinimal.isTotal`, `TuringDegree.IsMinimal.bot_lt`,
  `TuringDegree.IsMinimal.ne_bot`, `TuringDegree.IsMinimal.eq_bot_or_eq`,
  `TuringDegree.IsMinimal.eq_of_bot_lt_of_le`, `TuringDegree.isMinimal_ofFun_iff`,
  `TuringDegree.isMinimal_ofSet_iff`, `TuringDegree.not_isMinimal_bot`,
  `TuringDegree.not_isMinimal_of_isCE`, `TuringDegree.not_isMinimal_halting`,
  `TuringDegree.exists_not_isMinimal`: minimal total Turing degrees, functional and set
  characterizations, and non-minimality of computably enumerable degrees.
-/

@[expose] public section

open scoped Computability

/-! ### Computably dominated functions -/

namespace Computability

/-- A total function `g : ℕ → ℕ` is **computably dominated** if there exists a total computable
function `m : ℕ → ℕ` bounding `g` pointwise (`∀ x : ℕ, g x ≤ m x`). -/
def ComputablyDominated (g : ℕ → ℕ) : Prop :=
  ∃ m : ℕ → ℕ, Computable m ∧ ∀ x : ℕ, g x ≤ m x

/-- Definitional unfolding of `Computability.ComputablyDominated`. -/
theorem computablyDominated_def (g : ℕ → ℕ) :
    ComputablyDominated g = ∃ m : ℕ → ℕ, Computable m ∧ ∀ x : ℕ, g x ≤ m x :=
  (rfl)

/-- A total function `g : ℕ → ℕ` is computably dominated if and only if some computable function
`m : ℕ → ℕ` bounds `g` pointwise. -/
@[simp, grind =]
theorem computablyDominated_iff {g : ℕ → ℕ} :
    ComputablyDominated g ↔ ∃ m : ℕ → ℕ, Computable m ∧ ∀ x : ℕ, g x ≤ m x :=
  Iff.rfl

/-- Any total function bounded pointwise by a computably dominated function is computably
dominated. -/
theorem ComputablyDominated.of_le {f g : ℕ → ℕ} (hg : ComputablyDominated g)
    (hfg : ∀ x, f x ≤ g x) : ComputablyDominated f :=
  let ⟨m, hm, hgm⟩ := hg
  ⟨m, hm, fun x ↦ (hfg x).trans (hgm x)⟩

/-- The pointwise sum of two computably dominated functions is computably dominated. -/
theorem ComputablyDominated.add {f g : ℕ → ℕ} (hf : ComputablyDominated f)
    (hg : ComputablyDominated g) : ComputablyDominated (fun x ↦ f x + g x) := by
  obtain ⟨m₁, hm₁, hfm₁⟩ := hf
  obtain ⟨m₂, hm₂, hgm₂⟩ := hg
  exact ⟨fun x ↦ m₁ x + m₂ x, Primrec.nat_add.to_comp.comp hm₁ hm₂,
    fun x ↦ Nat.add_le_add (hfm₁ x) (hgm₂ x)⟩

/-- The pointwise maximum of two computably dominated functions is computably dominated. -/
theorem ComputablyDominated.max {f g : ℕ → ℕ} (hf : ComputablyDominated f)
    (hg : ComputablyDominated g) : ComputablyDominated (fun x ↦ max (f x) (g x)) := by
  obtain ⟨m₁, hm₁, hfm₁⟩ := hf
  obtain ⟨m₂, hm₂, hgm₂⟩ := hg
  exact ⟨fun x ↦ Max.max (m₁ x) (m₂ x), Primrec.nat_max.to_comp.comp hm₁ hm₂,
    fun x ↦ max_le_max (hfm₁ x) (hgm₂ x)⟩

/-- If every computable total function `m` is strictly exceeded at some input by `g`, then `g` is
not computably dominated. -/
theorem not_computablyDominated_of_forall_lt {g : ℕ → ℕ}
    (h : ∀ m : ℕ → ℕ, Computable m → ∃ x : ℕ, m x < g x) : ¬ ComputablyDominated g := by
  rintro ⟨m, hm, hgm⟩
  obtain ⟨x, hx⟩ := h m hm
  exact hx.not_ge (hgm x)

/-- Positive witness: there exists a computably dominated total function `ℕ → ℕ`. -/
theorem exists_computablyDominated : ∃ g : ℕ → ℕ, ComputablyDominated g :=
  ⟨fun _ ↦ 0, fun _ ↦ 0, Computable.const 0, fun _ ↦ le_rfl⟩

end Computability

namespace Computable

/-- Every computable function `g : ℕ → ℕ` is computably dominated. -/
theorem computablyDominated {g : ℕ → ℕ} (hg : Computable g) :
    Computability.ComputablyDominated g :=
  ⟨g, hg, fun _ ↦ le_rfl⟩

end Computable

/-! ### Principal functions relative to set oracles and hyperimmunity bridge -/

namespace Set

/-- A set `X : Set ℕ` is hyperimmune if and only if it is infinite and its principal function
`Nat.nth (· ∈ X)` is not computably dominated. -/
theorem hyperimmune_iff_not_computablyDominated {X : Set ℕ} :
    X.Hyperimmune ↔ X.Infinite ∧ ¬ Computability.ComputablyDominated (Nat.nth (· ∈ X)) := by
  rw [hyperimmune_iff_not_exists_computable_dominate, Computability.computablyDominated_iff]

end Set

namespace Computability

/-- Negative witness: there exists a total function `ℕ → ℕ` that is not computably dominated. -/
theorem exists_not_computablyDominated :
    ∃ g : ℕ → ℕ, ¬ ComputablyDominated g :=
  let ⟨X, hX⟩ := Set.exists_hyperimmune
  ⟨Nat.nth (· ∈ X), (Set.hyperimmune_iff_not_computablyDominated.mp hX).2⟩

end Computability

/-! ### Hyperimmune-free Turing degrees -/

namespace TuringDegree

/-- The characteristic function of the range of any strictly monotone `O`-computable function
`s : ℕ → ℕ` is computable relative to `O`. -/
private lemma computableIn_indicator_range_of_strictMono {O : Set (ℕ →. ℕ)} {s : ℕ → ℕ}
    (hs : StrictMono s) (hs_comp : ComputableIn O s) :
    ComputableIn O ((Set.range s).indicator (1 : ℕ → ℕ)) := by
  classical
  let hit : ℕ → ℕ → Bool :=
    fun x n ↦ Nat.rec (motive := fun _ ↦ Bool) false (fun k acc ↦ acc || (s k == x)) n
  have hhit_step : ComputableIn₂ O (fun (x : ℕ) (q : ℕ × Bool) ↦ q.2 || (s q.1 == x)) :=
    Primrec.or.computableIn.comp
      ((ComputableIn.snd.comp ComputableIn.snd).pair
        (Primrec.beq.computableIn.comp
          ((hs_comp.comp (ComputableIn.fst.comp ComputableIn.snd)).pair ComputableIn.fst)))
  have hhit : ComputableIn O (fun x : ℕ ↦ hit x (x + 1)) :=
    ComputableIn.nat_rec ComputableIn.succ (ComputableIn.const false) hhit_step
  have hhit_iff : ∀ x n : ℕ, hit x n = true ↔ ∃ k < n, s k = x := by
    intro x n
    induction n with
    | zero => simp [hit]
    | succ n ih =>
      simp only [hit, Bool.or_eq_true, ih, beq_iff_eq, Nat.lt_succ_iff_lt_or_eq]
      exact ⟨by rintro (⟨k, hk, rfl⟩ | rfl); exacts [⟨k, Or.inl hk, rfl⟩, ⟨n, Or.inr rfl, rfl⟩],
        by rintro ⟨k, hk | rfl, rfl⟩; exacts [Or.inl ⟨k, hk, rfl⟩, Or.inr rfl]⟩
  refine ((Primrec.cond Primrec.id (Primrec.const 1) (Primrec.const 0)).computableIn.comp
    hhit).of_eq fun x ↦ congrArg Part.some ?_
  by_cases hx : x ∈ Set.range s
  · obtain ⟨k, rfl⟩ := hx
    have htrue : hit (s k) (s k + 1) = true :=
      (hhit_iff (s k) (s k + 1)).mpr ⟨k, Nat.lt_succ_of_le (hs.id_le k), rfl⟩
    simp [htrue]
  · have hfalse : hit x (x + 1) = false := Bool.eq_false_iff.mpr fun h ↦ by
      obtain ⟨k, -, rfl⟩ := (hhit_iff x (x + 1)).mp h
      exact hx ⟨k, rfl⟩
    simp [hfalse, hx]

/-- For any infinite set `A : Set ℕ`, the degree of its principal function `Nat.nth (· ∈ A)` is at
most `ofSet A`. -/
theorem ofFun_nth_le_ofSet {A : Set ℕ} (hA : A.Infinite) :
    ofFun (Nat.nth (· ∈ A)) ≤ ofSet A :=
  ofFun_le_ofSet_iff.mpr (hA.computableIn_nth .rfl)

/-- For any infinite set `A : Set ℕ`, its principal function `Nat.nth (· ∈ A)` has the same Turing
degree as `A`. -/
theorem ofFun_nth_eq_ofSet {A : Set ℕ} (hA : A.Infinite) :
    ofFun (Nat.nth (· ∈ A)) = ofSet A := by
  refine le_antisymm (ofFun_nth_le_ofSet hA) ?_
  rw [ofSet_eq_ofPFun_oracle, ofFun_eq_ofPFun_coe, ofPFun_le_ofPFun_iff,
    Set.turingReducible_iff_computableIn_indicator]
  have hA' : (Set.ofPred (· ∈ A)).Infinite := hA
  have hrange : (Set.range (Nat.nth (· ∈ A))).indicator (1 : ℕ → ℕ) = A.indicator 1 := by
    have hset : Set.range (Nat.nth (· ∈ A)) = A := by
      ext x
      simp [Nat.range_nth_of_infinite hA']
    rw [hset]
  rw [← hrange]
  exact computableIn_indicator_range_of_strictMono (Nat.nth_strictMono hA')
    (RecursiveIn.oracle _ rfl)

/-- A Turing degree `d` is **hyperimmune-free** if `d` is total and every total function `g : ℕ → ℕ`
with `ofFun g ≤ d` is computably dominated. -/
def IsHyperimmuneFree (d : TuringDegree) : Prop :=
  d.IsTotal ∧ ∀ g : ℕ → ℕ, ofFun g ≤ d → Computability.ComputablyDominated g

/-- Definitional unfolding of `TuringDegree.IsHyperimmuneFree`. -/
theorem isHyperimmuneFree_def (d : TuringDegree) :
    d.IsHyperimmuneFree =
      (d.IsTotal ∧ ∀ g : ℕ → ℕ, ofFun g ≤ d → Computability.ComputablyDominated g) :=
  (rfl)

/-- A Turing degree `d` is hyperimmune-free iff `d` is total and every total function Turing
reducible to `d` is computably dominated. -/
@[simp, grind =]
theorem isHyperimmuneFree_iff {d : TuringDegree} :
    d.IsHyperimmuneFree ↔
      d.IsTotal ∧ ∀ g : ℕ → ℕ, ofFun g ≤ d → Computability.ComputablyDominated g :=
  Iff.rfl

/-- Every hyperimmune-free Turing degree is total. -/
theorem IsHyperimmuneFree.isTotal {d : TuringDegree} (hd : d.IsHyperimmuneFree) : d.IsTotal :=
  hd.1

/-- Every total function Turing reducible to a hyperimmune-free degree is computably dominated. -/
theorem IsHyperimmuneFree.computablyDominated {d : TuringDegree} (hd : d.IsHyperimmuneFree)
    {g : ℕ → ℕ} (hg : ofFun g ≤ d) : Computability.ComputablyDominated g :=
  hd.2 g hg

/-- Downward closure of hyperimmune-freedom among total degrees. -/
theorem IsHyperimmuneFree.mono {d₁ d₂ : TuringDegree} (hd₁ : d₁.IsTotal) (hle : d₁ ≤ d₂)
    (hd₂ : d₂.IsHyperimmuneFree) : d₁.IsHyperimmuneFree :=
  ⟨hd₁, fun _ hg ↦ hd₂.computablyDominated (hg.trans hle)⟩

/-- A total-function degree `ofFun f` is hyperimmune-free iff every total function `g` with
`ofFun g ≤ ofFun f` is computably dominated. -/
theorem isHyperimmuneFree_ofFun_iff {f : ℕ → ℕ} :
    (ofFun f).IsHyperimmuneFree ↔
      ∀ g : ℕ → ℕ, ofFun g ≤ ofFun f → Computability.ComputablyDominated g :=
  and_iff_right (isTotal_ofFun f)

/-- A set degree `ofSet A` is hyperimmune-free iff every total function `g` with
`ofFun g ≤ ofSet A` is computably dominated. -/
theorem isHyperimmuneFree_ofSet_iff {A : Set ℕ} :
    (ofSet A).IsHyperimmuneFree ↔
      ∀ g : ℕ → ℕ, ofFun g ≤ ofSet A → Computability.ComputablyDominated g :=
  and_iff_right (isTotal_ofSet A)

/-- **Hyperimmune-set characterization of hyperimmune-free degrees**: a total Turing degree `d` is
hyperimmune-free if and only if no hyperimmune set `A : Set ℕ` satisfies `ofSet A ≤ d`. -/
theorem isHyperimmuneFree_iff_not_exists_hyperimmune {d : TuringDegree} (hd : d.IsTotal) :
    d.IsHyperimmuneFree ↔ ¬ ∃ A : Set ℕ, A.Hyperimmune ∧ ofSet A ≤ d := by
  constructor
  · rintro hd_hif ⟨A, hA, hAd⟩
    have hA_inf := (Set.hyperimmune_iff.mp hA).1
    have hdom : Computability.ComputablyDominated (Nat.nth (· ∈ A)) :=
      hd_hif.computablyDominated ((ofFun_nth_le_ofSet hA_inf).trans hAd)
    exact (Set.hyperimmune_iff_not_computablyDominated.mp hA).2 hdom
  · intro hno
    refine ⟨hd, fun g hgd ↦ ?_⟩
    by_contra hnc
    let s : ℕ → ℕ := fun n ↦ ∑ i ∈ Finset.range (n + 1), (g i + 1)
    let A : Set ℕ := Set.range s
    have hs : StrictMono s := strictMono_nat_of_lt_succ fun n ↦ by
      calc s n < s n + (g (n + 1) + 1) := by omega
        _ = s (n + 1) := (Finset.sum_range_succ (fun i ↦ g i + 1) (n + 1)).symm
    have hA_inf : A.Infinite := Set.infinite_range_of_injective hs.injective
    have hs_eq : ∀ n, s n =
        Nat.rec (motive := fun _ ↦ ℕ) (g 0 + 1) (fun k ih ↦ ih + (g (k + 1) + 1)) n := by
      intro n
      induction n with
      | zero => simp [s]
      | succ n ih =>
        dsimp only [s]
        rw [Finset.sum_range_succ, ← ih]
    have hg_comp : ComputableIn {(g : ℕ →. ℕ)} g := RecursiveIn.oracle _ rfl
    have hs_step : ComputableIn₂ {(g : ℕ →. ℕ)}
        (fun (_ : ℕ) (q : ℕ × ℕ) ↦ q.2 + (g (q.1 + 1) + 1)) :=
      Primrec.nat_add.computableIn.comp
        ((ComputableIn.snd.comp ComputableIn.snd).pair
          (ComputableIn.succ.comp (hg_comp.comp
            (ComputableIn.succ.comp (ComputableIn.fst.comp ComputableIn.snd)))))
    have hs_comp : ComputableIn {(g : ℕ →. ℕ)} s :=
      (ComputableIn.nat_rec ComputableIn.id (ComputableIn.const (g 0 + 1)) hs_step).of_eq
        fun n ↦ congrArg Part.some (hs_eq n).symm
    have hAg : ofSet A ≤ ofFun g := by
      rw [ofSet_eq_ofPFun_oracle, ofFun_eq_ofPFun_coe, ofPFun_le_ofPFun_iff,
        Set.turingReducible_iff_computableIn_indicator]
      exact computableIn_indicator_range_of_strictMono hs hs_comp
    have hle_nth : ∀ n, g n ≤ Nat.nth (· ∈ A) n := fun n ↦ by
      rw [hs.nth_mem_range]
      have hmem : n ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_self n)
      change g n ≤ ∑ i ∈ Finset.range (n + 1), (g i + 1)
      exact (Nat.le_add_right (g n) 1).trans
        (Finset.single_le_sum (f := fun i ↦ g i + 1) (fun _ _ ↦ Nat.zero_le _) hmem)
    have hA_hyp : A.Hyperimmune :=
      Set.hyperimmune_iff_not_computablyDominated.mpr
        ⟨hA_inf, fun hdom ↦ hnc (hdom.of_le hle_nth)⟩
    exact hno ⟨A, hA_hyp, hAg.trans hgd⟩

/-- The computable bottom degree `⊥` is hyperimmune-free. -/
theorem isHyperimmuneFree_bot : (⊥ : TuringDegree).IsHyperimmuneFree :=
  ⟨isTotal_bot, fun _ hg ↦ (ofFun_eq_bot_iff.mp (le_bot_iff.mp hg)).computablyDominated⟩

/-- No hypersimple set has hyperimmune-free Turing degree. -/
theorem not_isHyperimmuneFree_ofSet_of_hypersimple {H : Set ℕ} (hH : H.Hypersimple) :
    ¬ (ofSet H).IsHyperimmuneFree := by
  rw [isHyperimmuneFree_iff_not_exists_hyperimmune (isTotal_ofSet H)]
  push Not
  exact ⟨Hᶜ, (Set.hypersimple_iff.mp hH).2, (ofSet_compl H).le⟩

/-- The halting degree `halting` is not hyperimmune-free. -/
theorem not_isHyperimmuneFree_halting : ¬ halting.IsHyperimmuneFree := fun h ↦ by
  obtain ⟨H, hH⟩ := Set.exists_hypersimple
  exact not_isHyperimmuneFree_ofSet_of_hypersimple hH
    (h.mono (isTotal_ofSet H) (isCE_ofSet_of_rePred (Set.hypersimple_iff.mp hH).1).le_halting)

/-- Positive witness: there exists a hyperimmune-free Turing degree. -/
theorem exists_isHyperimmuneFree : ∃ d : TuringDegree, d.IsHyperimmuneFree :=
  ⟨⊥, isHyperimmuneFree_bot⟩

/-- Negative witness: there exists a Turing degree that is not hyperimmune-free. -/
theorem exists_not_isHyperimmuneFree : ∃ d : TuringDegree, ¬ d.IsHyperimmuneFree :=
  ⟨halting, not_isHyperimmuneFree_halting⟩

/-- Total negative witness: there exists a total Turing degree that is not hyperimmune-free. -/
theorem exists_isTotal_and_not_isHyperimmuneFree :
    ∃ d : TuringDegree, d.IsTotal ∧ ¬ d.IsHyperimmuneFree :=
  ⟨halting, isTotal_halting, not_isHyperimmuneFree_halting⟩

/-! ### Minimal total Turing degrees -/

/-- A Turing degree `d` is **minimal** (among total degrees) if `d` is total, `⊥ < d`, and every
total degree `e ≤ d` satisfies `e = ⊥` or `e = d`. -/
def IsMinimal (d : TuringDegree) : Prop :=
  d.IsTotal ∧ ⊥ < d ∧ ∀ e : TuringDegree, e.IsTotal → e ≤ d → e = ⊥ ∨ e = d

/-- Definitional unfolding of `TuringDegree.IsMinimal`. -/
theorem isMinimal_def (d : TuringDegree) :
    d.IsMinimal = (d.IsTotal ∧ ⊥ < d ∧ ∀ e : TuringDegree, e.IsTotal → e ≤ d → e = ⊥ ∨ e = d) :=
  (rfl)

/-- A Turing degree `d` is minimal iff `d` is total, `⊥ < d`, and every total degree `e ≤ d` is
either `⊥` or `d`. -/
@[simp, grind =]
theorem isMinimal_iff {d : TuringDegree} :
    d.IsMinimal ↔ d.IsTotal ∧ ⊥ < d ∧ ∀ e : TuringDegree, e.IsTotal → e ≤ d → e = ⊥ ∨ e = d :=
  Iff.rfl

/-- Every minimal Turing degree is total. -/
theorem IsMinimal.isTotal {d : TuringDegree} (hd : d.IsMinimal) : d.IsTotal :=
  hd.1

/-- Every minimal Turing degree lies strictly above `⊥`. -/
theorem IsMinimal.bot_lt {d : TuringDegree} (hd : d.IsMinimal) : ⊥ < d :=
  hd.2.1

/-- Every minimal Turing degree is distinct from `⊥`. -/
theorem IsMinimal.ne_bot {d : TuringDegree} (hd : d.IsMinimal) : d ≠ ⊥ :=
  hd.bot_lt.ne'

/-- Any total degree bounded above by a minimal degree `d` equals `⊥` or `d`. -/
theorem IsMinimal.eq_bot_or_eq {d e : TuringDegree} (hd : d.IsMinimal) (he : e.IsTotal)
    (hle : e ≤ d) : e = ⊥ ∨ e = d :=
  hd.2.2 e he hle

/-- Any non-computable total degree bounded above by a minimal degree `d` equals `d`. -/
theorem IsMinimal.eq_of_bot_lt_of_le {d e : TuringDegree} (hd : d.IsMinimal) (he : e.IsTotal)
    (hbot : ⊥ < e) (hle : e ≤ d) : e = d :=
  (hd.eq_bot_or_eq he hle).resolve_left hbot.ne'

/-- Functional characterization of minimality: for `f : ℕ → ℕ`, `ofFun f` is minimal iff `f` is
noncomputable and every total function `g ≤ᵀ f` is either computable or computes `f`. -/
theorem isMinimal_ofFun_iff {f : ℕ → ℕ} :
    (ofFun f).IsMinimal ↔
      ¬ Computable f ∧ ∀ g : ℕ → ℕ, ofFun g ≤ ofFun f → Computable g ∨ ofFun f ≤ ofFun g := by
  constructor
  · intro hf
    refine ⟨mt ofFun_eq_bot_iff.mpr hf.ne_bot, fun g hgf ↦ ?_⟩
    rcases hf.eq_bot_or_eq (isTotal_ofFun g) hgf with hbot | heq
    · exact Or.inl (ofFun_eq_bot_iff.mp hbot)
    · exact Or.inr heq.symm.le
  · rintro ⟨hnc, hall⟩
    refine ⟨isTotal_ofFun f, bot_lt_iff_ne_bot.mpr (mt ofFun_eq_bot_iff.mp hnc),
      fun e he hle ↦ ?_⟩
    obtain ⟨g, rfl⟩ := isTotal_iff_exists_ofFun.mp he
    rcases hall g hle with hcomp | hfg
    · exact Or.inl (ofFun_eq_bot_iff.mpr hcomp)
    · exact Or.inr (le_antisymm hle hfg)

/-- Set characterization of minimality: for `A : Set ℕ`, `ofSet A` is minimal iff `A` is
noncomputable and every set `B : Set ℕ` with `ofSet B ≤ ofSet A` is either computable or satisfies
`ofSet A ≤ ofSet B`. -/
theorem isMinimal_ofSet_iff {A : Set ℕ} :
    (ofSet A).IsMinimal ↔
      ¬ ComputablePred (· ∈ A) ∧
        ∀ B : Set ℕ, ofSet B ≤ ofSet A → ComputablePred (· ∈ B) ∨ ofSet A ≤ ofSet B := by
  constructor
  · intro hA
    refine ⟨mt ofSet_eq_bot_iff.mpr hA.ne_bot, fun B hBA ↦ ?_⟩
    rcases hA.eq_bot_or_eq (isTotal_ofSet B) hBA with hbot | heq
    · exact Or.inl (ofSet_eq_bot_iff.mp hbot)
    · exact Or.inr heq.symm.le
  · rintro ⟨hnc, hall⟩
    refine ⟨isTotal_ofSet A, bot_lt_iff_ne_bot.mpr (mt ofSet_eq_bot_iff.mp hnc),
      fun e he hle ↦ ?_⟩
    obtain ⟨B, rfl⟩ := isTotal_iff.mp he
    rcases hall B hle with hcomp | hAB
    · exact Or.inl (ofSet_eq_bot_iff.mpr hcomp)
    · exact Or.inr (le_antisymm hle hAB)

/-- The computable bottom degree `⊥` is not minimal. -/
theorem not_isMinimal_bot : ¬ (⊥ : TuringDegree).IsMinimal := fun h ↦
  h.bot_lt.false

/-- By Sacks's density theorem (`TuringDegree.exists_isCE_Ioo`), no computably enumerable Turing
degree is minimal. -/
theorem not_isMinimal_of_isCE {d : TuringDegree} (hd : d.IsCE) : ¬ d.IsMinimal := fun hmin ↦ by
  obtain ⟨e, heCE, hbot, hed⟩ := exists_isCE_Ioo hd hmin.bot_lt
  exact (hmin.eq_of_bot_lt_of_le heCE.isTotal hbot hed.le).not_lt hed

/-- The halting degree `halting` is not minimal. -/
theorem not_isMinimal_halting : ¬ halting.IsMinimal :=
  not_isMinimal_of_isCE isCE_halting

/-- Negative witness: there exists a Turing degree that is not minimal. -/
theorem exists_not_isMinimal : ∃ d : TuringDegree, ¬ d.IsMinimal :=
  ⟨⊥, not_isMinimal_bot⟩

/-- Non-bottom total negative witness: there exists a total Turing degree strictly above `⊥` that
is not minimal. -/
theorem exists_isTotal_and_bot_lt_and_not_isMinimal :
    ∃ d : TuringDegree, d.IsTotal ∧ ⊥ < d ∧ ¬ d.IsMinimal :=
  ⟨halting, isTotal_halting, bot_lt_halting, not_isMinimal_halting⟩

end TuringDegree
