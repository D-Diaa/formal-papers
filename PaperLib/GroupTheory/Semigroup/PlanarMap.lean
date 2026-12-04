module

public import PaperLib.GroupTheory.Semigroup.Presentation
public import Mathlib.GroupTheory.Perm.Cycle.Basic

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Quotient
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.GroupTheory.Perm.Fin

/-!
# Combinatorial Planar Maps and Euler's Inequality for Semigroup Presentations

This internal infrastructure module provides the finite-permutation planar map toolkit used to
prove Adian's Embedding Theorem via Remmers' (1980) geometric method.

## Main declarations

- `PresentedSemigroup.PlanarMap.CMap`: finite labeled combinatorial maps `(D, α, σ, dir, lbl)` with
  face permutation `φ = σ * α`.
- `PresentedSemigroup.PlanarMap.euler_ineq`: combinatorial Euler inequality
  `2 * numCycles σ + 2 * numCycles (σ * α) ≤ Fintype.card D + 4 * numComponents α σ`.
- `PresentedSemigroup.PlanarMap.firstReturn`: first-return permutation on a subtype, with cycle
  counting lemmas and component genus-0 inheritance (`CMap.restrict_component_isPlanar`).
- `PresentedSemigroup.PlanarMap.acyclic_cyclic_seq_has_backtrack`: cyclic backtrack extraction in
  an acyclic simple graph, plus uniqueness of edge-witnessing relations for left/right cycle-free
  presentations.
-/

@[expose] public section

universe u

namespace PresentedSemigroup.PlanarMap

variable {X : Type u} {R : Set (FreeSemigroup X × FreeSemigroup X)}

/-- Symmetric closure of `R` on `FreeSemigroup X`. -/
def SymRel (R : Set (FreeSemigroup X × FreeSemigroup X)) (p q : FreeSemigroup X) : Prop :=
  (p, q) ∈ R ∨ (q, p) ∈ R

lemma symRel_symm {p q : FreeSemigroup X} (h : SymRel R p q) : SymRel R q p :=
  h.elim Or.inr Or.inl

lemma symRel_con {p q : FreeSemigroup X} (h : SymRel R p q) :
    SemigroupPresentation.con R p q :=
  h.elim SemigroupPresentation.con_of_mem fun h' ↦
    (SemigroupPresentation.con R).symm (SemigroupPresentation.con_of_mem h')

/-- Uniqueness of the relation witnessing an edge in `leftSimpleGraph R` under `IsLeftCycleFree`. -/
lemma symRel_unique_of_firstLetter (hR : SemigroupPresentation.IsLeftCycleFree R)
    {p₁ q₁ p₂ q₂ : FreeSemigroup X}
    (h₁ : SymRel R p₁ q₁) (h₂ : SymRel R p₂ q₂)
    (hp : p₁.firstLetter = p₂.firstLetter) (hq : q₁.firstLetter = q₂.firstLetter) :
    p₁ = p₂ ∧ q₁ = q₂ := by
  have hnl := hR.1; have hnm := hR.2.1
  have hne : p₁.firstLetter ≠ q₁.firstLetter :=
    h₁.elim (fun h ↦ hnl _ h) (fun h ↦ (hnl _ h).symm)
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · exact Prod.mk.inj (hnm (p₁, q₁) h₁ (p₂, q₂) h₂ (by rw [hp, hq]))
  · rcases Prod.mk.inj (hnm (p₁, q₁) h₁ (q₂, p₂) h₂ (by rw [hp, hq, Sym2.eq_swap])) with ⟨rfl, rfl⟩
    exact False.elim (hne hp)
  · rcases Prod.mk.inj (hnm (q₁, p₁) h₁ (p₂, q₂) h₂ (by rw [hp, hq, Sym2.eq_swap])) with ⟨rfl, rfl⟩
    exact False.elim (hne hp)
  · rcases Prod.mk.inj (hnm (q₁, p₁) h₁ (q₂, p₂) h₂ (by rw [hp, hq])) with ⟨hq', hp'⟩
    exact ⟨hp', hq'⟩

/-- Uniqueness of the relation witnessing an edge in `rightSimpleGraph R` under
`IsRightCycleFree`. -/
lemma symRel_unique_of_lastLetter (hR : SemigroupPresentation.IsRightCycleFree R)
    {p₁ q₁ p₂ q₂ : FreeSemigroup X}
    (h₁ : SymRel R p₁ q₁) (h₂ : SymRel R p₂ q₂)
    (hp : p₁.lastLetter = p₂.lastLetter) (hq : q₁.lastLetter = q₂.lastLetter) :
    p₁ = p₂ ∧ q₁ = q₂ := by
  have hnl := hR.1; have hnm := hR.2.1
  have hne : p₁.lastLetter ≠ q₁.lastLetter :=
    h₁.elim (fun h ↦ hnl _ h) (fun h ↦ (hnl _ h).symm)
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · exact Prod.mk.inj (hnm (p₁, q₁) h₁ (p₂, q₂) h₂ (by rw [hp, hq]))
  · rcases Prod.mk.inj (hnm (p₁, q₁) h₁ (q₂, p₂) h₂ (by rw [hp, hq, Sym2.eq_swap])) with ⟨rfl, rfl⟩
    exact False.elim (hne hp)
  · rcases Prod.mk.inj (hnm (q₁, p₁) h₁ (p₂, q₂) h₂ (by rw [hp, hq, Sym2.eq_swap])) with ⟨rfl, rfl⟩
    exact False.elim (hne hp)
  · rcases Prod.mk.inj (hnm (q₁, p₁) h₁ (q₂, p₂) h₂ (by rw [hp, hq])) with ⟨hq', hp'⟩
    exact ⟨hp', hq'⟩

/-- In an acyclic simple graph `G`, any non-trivial closed sequence of vertices `v 0, ..., v m`
with `v 0 = v m` and consecutive vertices adjacent contains an immediate backtrack
`v i = v (i + 2)`. -/
lemma acyclic_closed_seq_has_backtrack {G : SimpleGraph X} (hG : G.IsAcyclic) :
    ∀ {m : ℕ} (v : Fin (m + 1) → X), 0 < m → v 0 = v (Fin.last m) →
      (∀ i : Fin m, G.Adj (v i.castSucc) (v i.succ)) →
      ∃ i : Fin (m - 1), v ⟨i.1, by omega⟩ = v ⟨i.1 + 2, by omega⟩ := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro v hm hclosed hadj
    by_contra hnoback; push Not at hnoback
    by_cases hnodup : ∀ a b : Fin (m + 1), a.1 < b.1 → ¬(a.1 = 0 ∧ b.1 = m) → v a ≠ v b
    · have hm3 : 3 ≤ m := by
        by_contra hlt
        rcases (show m = 1 ∨ m = 2 by omega) with rfl | rfl
        · exact (hadj 0).ne hclosed
        · exact hnoback ⟨0, by omega⟩ hclosed
      have buildWalk : ∀ (d : ℕ) (hd : d ≤ m),
          ∃ p : G.Walk (v ⟨m - d, by omega⟩) (v (Fin.last m)),
            p.support = List.ofFn (fun j : Fin (d + 1) ↦ v ⟨m - d + j.1, by omega⟩) := by
        intro d
        induction d with
        | zero =>
          intro _
          have hfin : (⟨m - 0, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext (by simp)
          refine ⟨SimpleGraph.Walk.nil.copy (congrArg v hfin.symm) rfl, ?_⟩
          rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_nil]
          apply List.ext_getElem <;> simp [Fin.last]
        | succ d' ihd =>
          intro hd'
          obtain ⟨p, hp⟩ := ihd (by omega)
          have hadjk : G.Adj (v ⟨m - (d' + 1), by omega⟩) (v ⟨m - d', by omega⟩) := by
            convert hadj ⟨m - (d' + 1), by omega⟩ using 2
            · apply Fin.ext; simp only [Fin.val_castSucc]
            · apply Fin.ext; simp only [Fin.val_succ]; omega
          refine ⟨.cons hadjk p, ?_⟩
          rw [SimpleGraph.Walk.support_cons, hp]
          apply List.ext_getElem
          · simp
          · intro j hj1 hj2
            cases j with
            | zero => simp
            | succ j' =>
              simp only [List.getElem_cons_succ, List.getElem_ofFn]; congr 1; ext; dsimp; omega
      obtain ⟨p, hp⟩ := buildWalk m le_rfl
      have h0eq : (⟨m - m, by omega⟩ : Fin (m + 1)) = 0 := Fin.ext (Nat.sub_self m)
      let p' : G.Walk (v 0) (v 0) := p.copy (congrArg v h0eq) hclosed.symm
      have hp'_sup : p'.support = List.ofFn (fun j : Fin (m + 1) ↦ v j) := by
        rw [SimpleGraph.Walk.support_copy, hp]
        apply List.ext_getElem
        · simp
        · intro j hj1 hj2; simp only [List.getElem_ofFn]; congr 1; ext; dsimp; omega
      have hcyc : p'.IsCycle := by
        rw [SimpleGraph.Walk.isCycle_def]
        refine ⟨?_, ?_, ?_⟩
        · rw [SimpleGraph.Walk.isTrail_def]
          have hedges : p'.edges = List.ofFn (fun i : Fin m ↦ s(v i.castSucc, v i.succ)) := by
            have hzip : ∀ {u w : X} (q : G.Walk u w),
                q.edges = q.support.zipWith (fun a b ↦ s(a, b)) q.support.tail := by
              intro u w q
              induction q with
              | nil => simp
              | cons _ q' ihq =>
                cases q' with
                | nil => simp
                | cons _ _ =>
                  simpa only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.support_cons,
                    List.tail_cons, List.zipWith_cons_cons] using congrArg _ ihq
            rw [hzip, hp'_sup]
            apply List.ext_getElem
            · simp
            · intro i hi1 hi2
              simp only [List.getElem_zipWith, List.getElem_ofFn, List.getElem_tail]; rfl
          rw [hedges, List.nodup_iff_injective_getElem]
          have hpair : ∀ (a b : ℕ) (ha : a < m) (hb : b < m), a < b →
              s(v (⟨a, ha⟩ : Fin m).castSucc, v (⟨a, ha⟩ : Fin m).succ) ≠
              s(v (⟨b, hb⟩ : Fin m).castSucc, v (⟨b, hb⟩ : Fin m).succ) := by
            intro a b ha hb hab hij
            rcases Sym2.eq_iff.mp hij with ⟨h1, _⟩ | ⟨h1, h2⟩
            · exact hnodup ⟨a, by omega⟩ ⟨b, by omega⟩ hab (by dsimp; omega) h1
            · by_cases hij1 : a + 1 = b
              · exact hnoback ⟨a, by omega⟩ (by
                  convert h1 using 2
                  · apply Fin.ext; simp only [Fin.val_castSucc]
                  · apply Fin.ext; simp only [Fin.val_succ]; omega)
              · exact hnodup ⟨a + 1, by omega⟩ ⟨b, by omega⟩ (by dsimp; omega) (by dsimp; omega) h2
          intro i j hij
          have hi : i.1 < m := by simpa only [List.length_ofFn] using i.2
          have hj : j.1 < m := by simpa only [List.length_ofFn] using j.2
          simp only [List.getElem_ofFn] at hij
          by_contra hne
          rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
          · exact hpair i.1 j.1 hi hj hlt hij
          · exact hpair j.1 i.1 hj hi hlt hij.symm
        · intro hnil
          have := congrArg (List.length ∘ SimpleGraph.Walk.support) hnil
          simp only [Function.comp_apply, hp'_sup, SimpleGraph.Walk.support_nil,
            List.length_ofFn, List.length_singleton] at this; omega
        · rw [hp'_sup, List.nodup_iff_injective_getElem]
          intro a b hab
          have ha := a.2; have hb := b.2
          simp only [List.length_tail, List.length_ofFn] at ha hb
          simp only [List.getElem_tail, List.getElem_ofFn] at hab
          by_contra hne
          rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
          · exact hnodup ⟨a.1 + 1, by omega⟩ ⟨b.1 + 1, by omega⟩ (by dsimp; omega)
              (by dsimp; omega) hab
          · exact hnodup ⟨b.1 + 1, by omega⟩ ⟨a.1 + 1, by omega⟩ (by dsimp; omega)
              (by dsimp; omega) hab.symm
      exact hG p' hcyc
    · push Not at hnodup
      obtain ⟨a, b, hab, hnotends, hvab⟩ := hnodup
      let w : Fin (b.1 - a.1 + 1) → X := fun j ↦ v ⟨a.1 + j.1, by omega⟩
      have hwclosed : w 0 = w (Fin.last (b.1 - a.1)) := by
        dsimp [w, Fin.last]; convert hvab using 2; ext; dsimp; omega
      have hwadj : ∀ j : Fin (b.1 - a.1), G.Adj (w j.castSucc) (w j.succ) := fun j ↦ by
        dsimp [w]
        convert hadj ⟨a.1 + j.1, by omega⟩ using 2
        · apply Fin.ext; simp only [Fin.val_castSucc]
        · apply Fin.ext; simp only [Fin.val_succ]; omega
      obtain ⟨k, hk⟩ := ih (b.1 - a.1) (by omega) w (by omega) hwclosed hwadj
      exact hnoback ⟨a.1 + k.1, by omega⟩ (by convert hk using 2)

/-- Circular version of `acyclic_closed_seq_has_backtrack`: for a cyclic sequence `v : Fin m → X`
(`0 < m`) where every cyclic successor `v i` and `v ((i + 1) % m)` are adjacent in an acyclic
simple graph `G`, there exists `i : Fin m` with `v i = v ((i + 2) % m)`. -/
lemma acyclic_cyclic_seq_has_backtrack {G : SimpleGraph X} (hG : G.IsAcyclic)
    {m : ℕ} (hm : 0 < m) (v : Fin m → X)
    (hadj : ∀ i : Fin m, G.Adj (v i) (v ⟨(i.1 + 1) % m, Nat.mod_lt _ hm⟩)) :
    ∃ i : Fin m, v i = v ⟨(i.1 + 2) % m, Nat.mod_lt _ hm⟩ := by
  let w : Fin (m + 1) → X := fun j ↦ v ⟨j.1 % m, Nat.mod_lt _ hm⟩
  have hcl : w 0 = w (Fin.last m) := by dsimp [w, Fin.last]; congr 1; ext; simp
  have hwa : ∀ j : Fin m, G.Adj (w j.castSucc) (w j.succ) := fun j ↦ by
    dsimp [w]
    have hj : j.1 % m = j.1 := Nat.mod_eq_of_lt j.2
    convert hadj j using 2
    exact Fin.ext hj
  obtain ⟨k, hk⟩ := acyclic_closed_seq_has_backtrack hG w hm hcl hwa
  refine ⟨⟨k.1, by omega⟩, ?_⟩
  dsimp [w] at hk
  have hk1 : k.1 % m = k.1 := Nat.mod_eq_of_lt (by omega)
  simpa only [hk1] using hk

/-- The number of cycles (orbits) of a permutation `f` on a finite type `D`. -/
noncomputable def numCycles {D : Type} [Fintype D] (f : Equiv.Perm D) : ℕ := by
  classical exact Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid f))

/-- The equivalence relation on `D` generated by two permutations `α` and `σ`. -/
def MapRel {D : Type} (α σ : Equiv.Perm D) : D → D → Prop :=
  Relation.EqvGen fun x y ↦ y = α x ∨ y = σ x

/-- Setoid associated to `MapRel α σ`. -/
def mapSetoid {D : Type} (α σ : Equiv.Perm D) : Setoid D where
  r := MapRel α σ
  iseqv := Relation.EqvGen.is_equivalence _

/-- The number of connected components of `(D, α, σ)`. -/
noncomputable def numComponents {D : Type} [Fintype D] (α σ : Equiv.Perm D) : ℕ := by
  classical exact Fintype.card (Quotient (mapSetoid α σ))

lemma numCycles_conj {D : Type} [Fintype D] (g f : Equiv.Perm D) :
    numCycles (g * f * g⁻¹) = numCycles f := by
  classical
  unfold numCycles
  refine Fintype.card_congr (Quotient.congr g.symm fun x y ↦ ?_)
  exact Equiv.Perm.sameCycle_conj

lemma numCycles_mul_comm {D : Type} [Fintype D] (f g : Equiv.Perm D) :
    numCycles (f * g) = numCycles (g * f) := by
  have h : f * g = f * (g * f) * f⁻¹ := by group
  rw [h, numCycles_conj]

lemma numCycles_congr {D₁ D₂ : Type} [Fintype D₁] [Fintype D₂]
    (e : D₁ ≃ D₂) (f : Equiv.Perm D₁) : numCycles (e.permCongr f) = numCycles f := by
  classical
  unfold numCycles
  refine Fintype.card_congr (Quotient.congr e.symm fun x y ↦ ?_)
  change (e.permCongr f).SameCycle x y ↔ f.SameCycle (e.symm x) (e.symm y)
  let φ : Equiv.Perm D₁ ≃* Equiv.Perm D₂ :=
    { toEquiv := e.permCongr
      map_mul' := fun _ _ ↦ by ext; simp [Equiv.permCongr_apply] }
  have hpow : ∀ (k : ℤ) (a : D₂), ((e.permCongr f) ^ k) a = e ((f ^ k) (e.symm a)) := fun k a ↦ by
    change (φ f ^ k) a = _; rw [← map_zpow φ f k]; rfl
  constructor <;> rintro ⟨k, hk⟩ <;> refine ⟨k, ?_⟩
  · rw [hpow] at hk; exact e.injective (hk.trans (e.apply_symm_apply y).symm)
  · rw [hpow, hk, e.apply_symm_apply]

/-- Auxiliary lemma: if `¬ g.SameCycle x y`, then `swap x y * g` merges the `g`-cycles of `x` and
`y` into one cycle and leaves all other cycles unchanged. -/
lemma sameCycle_swap_mul_of_not_sameCycle {D : Type} [Finite D] [DecidableEq D]
    (g : Equiv.Perm D) {x y : D} (hns : ¬ g.SameCycle x y) :
    ∀ a b : D, (Equiv.swap x y * g).SameCycle a b ↔
      g.SameCycle a b ∨
        ((g.SameCycle a x ∨ g.SameCycle a y) ∧ (g.SameCycle b x ∨ g.SameCycle b y)) := by
  set h := Equiv.swap x y * g
  have h_to_other : ∀ {u v : D}, ¬ g.SameCycle u v → ∀ a,
      g.SameCycle a u → (Equiv.swap u v * g).SameCycle a v := by
    intro u v huv a ha
    obtain ⟨k, hk⟩ := (ha.trans ⟨-1, by simp⟩ : g.SameCycle a (g⁻¹ u)).exists_nat_pow_eq
    classical
    let hex : ∃ m : ℕ, (g ^ m) a = g⁻¹ u := ⟨k, hk⟩
    let k₀ := Nat.find hex
    have hk₀ : (g ^ k₀) a = g⁻¹ u := Nat.find_spec hex
    have hmin : ∀ j < k₀, (g ^ j) a ≠ g⁻¹ u := fun j hj ↦ Nat.find_min hex hj
    have hne_v : ∀ j < k₀, (g ^ j) a ≠ g⁻¹ v := fun j _ heq ↦ by
      have h1 : g.SameCycle a ((g ^ j) a) := ⟨(j : ℤ), by simp⟩
      have h2 : g.SameCycle (g⁻¹ v) v := ⟨1, by simp⟩
      exact huv (ha.symm.trans (h1.trans (heq ▸ h2)))
    have hreach : ((Equiv.swap u v * g) ^ k₀) a = g⁻¹ u := by
      have step_eq : ∀ (m : ℕ), (∀ j < m, (g ^ j) a ≠ g⁻¹ u ∧ (g ^ j) a ≠ g⁻¹ v) →
          ((Equiv.swap u v * g) ^ m) a = (g ^ m) a := by
        intro m
        induction m with
        | zero => intro _; rfl
        | succ m' ihm' =>
          intro hm'
          rw [pow_succ', Equiv.Perm.mul_apply, ihm' (fun j hj ↦ hm' j (Nat.lt_succ_of_lt hj))]
          change Equiv.swap u v (g ((g ^ m') a)) = (g ^ (m' + 1)) a
          rw [pow_succ', Equiv.Perm.mul_apply]
          exact Equiv.swap_apply_of_ne_of_ne
            (fun heq ↦ (hm' m' (Nat.lt_succ_self m')).1 (by simp [← heq]))
            (fun heq ↦ (hm' m' (Nat.lt_succ_self m')).2 (by simp [← heq]))
      rw [step_eq k₀ (fun j hj ↦ ⟨hmin j hj, hne_v j hj⟩), hk₀]
    refine ⟨(k₀ + 1 : ℕ), ?_⟩
    rw [zpow_natCast, pow_succ', Equiv.Perm.mul_apply, hreach]
    change Equiv.swap u v (g (g⁻¹ u)) = v; simp
  have hxy : h.SameCycle x y := h_to_other hns x .rfl
  have h_in_x : ∀ a, g.SameCycle a x ∨ g.SameCycle a y → h.SameCycle a x := by
    rintro a (hax | hay)
    · exact (h_to_other hns a hax).trans hxy.symm
    · rw [show h = Equiv.swap y x * g by rw [Equiv.swap_comm]]
      exact h_to_other (fun hs ↦ hns hs.symm) a hay
  have h_out : ∀ a, ¬ g.SameCycle a x → ¬ g.SameCycle a y → ∀ k : ℤ, (h ^ k) a = (g ^ k) a := by
    intro a hax hay k
    have hstep : ∀ w, ¬ g.SameCycle w x → ¬ g.SameCycle w y → h w = g w := fun w hwx hwy ↦
      Equiv.swap_apply_of_ne_of_ne (fun heq ↦ hwx ⟨1, by simpa using heq⟩)
        (fun heq ↦ hwy ⟨1, by simpa using heq⟩)
    have hstep_inv : ∀ w, ¬ g.SameCycle w x → ¬ g.SameCycle w y → h⁻¹ w = g⁻¹ w :=
      fun w hwx hwy ↦ by
      change g⁻¹ (Equiv.swap x y w) = g⁻¹ w
      have h1 : w ≠ x := fun heq ↦ hwx (heq ▸ .rfl)
      have h2 : w ≠ y := fun heq ↦ hwy (heq ▸ .rfl)
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    induction k using Int.induction_on with
    | zero => rfl
    | succ n ihn =>
      have hz : ∀ (p : Equiv.Perm D), p ^ ((n : ℤ) + 1) = p * p ^ (n : ℤ) := fun p ↦ by
        rw [add_comm, zpow_add, zpow_one]
      have hsc : g.SameCycle a ((g ^ (n : ℤ)) a) := ⟨(n : ℤ), rfl⟩
      rw [hz h, Equiv.Perm.mul_apply, ihn, hz g, Equiv.Perm.mul_apply]
      exact hstep _ (fun hs ↦ hax (hsc.trans hs)) (fun hs ↦ hay (hsc.trans hs))
    | pred n ihn =>
      have hz : ∀ (p : Equiv.Perm D), p ^ (-(n : ℤ) - 1) = p⁻¹ * p ^ (-(n : ℤ)) := fun p ↦ by
        rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one]
      have hsc : g.SameCycle a ((g ^ (-(n : ℤ))) a) := ⟨-(n : ℤ), rfl⟩
      rw [hz h, Equiv.Perm.mul_apply, ihn, hz g, Equiv.Perm.mul_apply]
      exact hstep_inv _ (fun hs ↦ hax (hsc.trans hs)) (fun hs ↦ hay (hsc.trans hs))
  intro a b
  constructor
  · intro hab
    by_cases hax : g.SameCycle a x ∨ g.SameCycle a y
    · right; refine ⟨hax, ?_⟩
      by_contra hbn; push Not at hbn
      obtain ⟨k, hk⟩ := hab.symm
      have hgb : g.SameCycle b a := ⟨k, by rw [← h_out b hbn.1 hbn.2 k]; exact hk⟩
      exact hax.elim (fun h1 ↦ hbn.1 (hgb.trans h1)) (fun h2 ↦ hbn.2 (hgb.trans h2))
    · push Not at hax; left
      obtain ⟨k, hk⟩ := hab
      exact ⟨k, by rw [← h_out a hax.1 hax.2 k]; exact hk⟩
  · rintro (hab | ⟨ha, hb⟩)
    · by_cases hax : g.SameCycle a x ∨ g.SameCycle a y
      · exact (h_in_x a hax).trans
          (h_in_x b (hax.imp (fun h1 ↦ hab.symm.trans h1) (fun h2 ↦ hab.symm.trans h2))).symm
      · push Not at hax
        obtain ⟨k, hk⟩ := hab
        exact ⟨k, by rw [h_out a hax.1 hax.2 k]; exact hk⟩
    · exact (h_in_x a ha).trans (h_in_x b hb).symm

/-- Multiplying a permutation `f` by `swap x y` (`x ≠ y`) increases `numCycles` by `1` if
`f.SameCycle x y`, and decreases `numCycles` by `1` otherwise. -/
lemma numCycles_swap_mul {D : Type} [Fintype D] [DecidableEq D]
    (f : Equiv.Perm D) {x y : D} (hxy : x ≠ y) :
    (f.SameCycle x y → numCycles (Equiv.swap x y * f) = numCycles f + 1) ∧
    (¬ f.SameCycle x y → numCycles (Equiv.swap x y * f) + 1 = numCycles f) := by
  classical
  have merge_card : ∀ (g : Equiv.Perm D), ¬ g.SameCycle x y →
      numCycles (Equiv.swap x y * g) + 1 = numCycles g := by
    intro g hns
    set h := Equiv.swap x y * g
    have hiff := sameCycle_swap_mul_of_not_sameCycle g hns
    unfold numCycles
    let Q_g := Quotient (Equiv.Perm.SameCycle.setoid g)
    let Q_h := Quotient (Equiv.Perm.SameCycle.setoid h)
    let q : Q_g → Q_h := Quotient.map' id fun a b hab ↦ (hiff a b).mpr (Or.inl hab)
    let cx : Q_g := Quotient.mk (Equiv.Perm.SameCycle.setoid g) x
    let cy : Q_g := Quotient.mk (Equiv.Perm.SameCycle.setoid g) y
    have hcxcy : cx ≠ cy := fun heq ↦ hns (Quotient.exact heq)
    have hbij : Function.Bijective (fun c : {c : Q_g // c ≠ cy} ↦ q c.1) := by
      constructor
      · rintro ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ heq
        induction c₁ using Quotient.ind with | _ a =>
        induction c₂ using Quotient.ind with | _ b =>
        apply Subtype.ext
        rcases (hiff a b).mp (Quotient.exact heq) with hab | ⟨ha, hb⟩
        · exact Quotient.sound hab
        · exact Quotient.sound ((ha.resolve_right fun h' ↦ hc₁ (Quotient.sound h')).trans
            (hb.resolve_right fun h' ↦ hc₂ (Quotient.sound h')).symm)
      · intro d
        induction d using Quotient.ind with | _ a =>
        by_cases hay : g.SameCycle a y
        · exact ⟨⟨cx, hcxcy⟩, Quotient.sound ((hiff x a).mpr (Or.inr ⟨Or.inl .rfl, Or.inr hay⟩))⟩
        · exact ⟨⟨Quotient.mk _ a, fun heq ↦ hay (Quotient.exact heq)⟩, rfl⟩
    have hcard_eq : Fintype.card {c : Q_g // c ≠ cy} = Fintype.card Q_h :=
      Fintype.card_of_bijective hbij
    have hcard_sub : Fintype.card {c : Q_g // c ≠ cy} + 1 = Fintype.card Q_g := by
      simpa only [Fintype.card_subtype_compl, Fintype.card_unique] using
        (Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨cy⟩ : 1 ≤ Fintype.card Q_g))
    change Fintype.card Q_h + 1 = Fintype.card Q_g; omega
  constructor
  · intro hsame
    have hnot : ¬ (Equiv.swap x y * f).SameCycle x y := by
      intro hhy
      set h := Equiv.swap x y * f
      obtain ⟨m', hm'⟩ := hsame.symm.exists_nat_pow_eq
      have hex' : ∃ p : ℕ, 0 < p ∧ (f ^ p) y = x := by
        cases m' with
        | zero => exact False.elim (hxy (by simpa using hm' : y = x).symm)
        | succ m'' => exact ⟨m'' + 1, Nat.succ_pos m'', hm'⟩
      let s := Nat.find hex'
      have hs : 0 < s ∧ (f ^ s) y = x := Nat.find_spec hex'
      have hs_ne_x : ∀ j, 0 < j → j < s → (f ^ j) y ≠ x := fun j hjpos hjlt heq ↦
        Nat.find_min hex' hjlt ⟨hjpos, heq⟩
      have hs_ne_y : ∀ j, 0 < j → j < s → (f ^ j) y ≠ y := fun j hjpos hjlt heq ↦ by
        have hpow : (f ^ (s - j)) y = x := by
          have : (f ^ (s - j)) ((f ^ j) y) = (f ^ s) y := by
            rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (le_of_lt hjlt)]
          rw [heq] at this; exact this.trans hs.2
        exact Nat.find_min hex' (by omega) ⟨by omega, hpow⟩
      have hh_pow : ∀ j < s, (h ^ j) y = (f ^ j) y := by
        intro j hj
        induction j with
        | zero => rfl
        | succ j' ihj' =>
          rw [pow_succ', Equiv.Perm.mul_apply, ihj' (Nat.lt_of_succ_lt hj)]
          change Equiv.swap x y (f ((f ^ j') y)) = (f ^ (j' + 1)) y
          rw [show f ((f ^ j') y) = (f ^ (j' + 1)) y by rw [pow_succ', Equiv.Perm.mul_apply]]
          exact Equiv.swap_apply_of_ne_of_ne (hs_ne_x _ (Nat.succ_pos _) hj)
            (hs_ne_y _ (Nat.succ_pos _) hj)
      have hh_s : (h ^ s) y = y := by
        obtain ⟨s', hs'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hs.1)
        rw [hs', pow_succ', Equiv.Perm.mul_apply, hh_pow s' (by omega)]
        change Equiv.swap x y (f ((f ^ s') y)) = y
        rw [show f ((f ^ s') y) = (f ^ s) y by rw [hs', pow_succ', Equiv.Perm.mul_apply],
          hs.2, Equiv.swap_apply_left]
      obtain ⟨k, hk⟩ := hhy.symm.exists_nat_pow_eq
      have hmod : (h ^ (k % s)) y = (h ^ k) y := by
        have hdiv : ∀ q : ℕ, (h ^ (s * q + k % s)) y = (h ^ (k % s)) y := fun q ↦ by
          induction q with
          | zero => simp
          | succ q' ihq =>
            rw [Nat.mul_succ, Nat.add_right_comm, pow_add, Equiv.Perm.mul_apply, hh_s, ihq]
        rw [← hdiv (k / s), Nat.div_add_mod]
      rw [← hmod, hh_pow (k % s) (Nat.mod_lt k hs.1)] at hk
      rcases Nat.eq_zero_or_pos (k % s) with hz | hpos
      · rw [hz] at hk; exact hxy hk.symm
      · exact hs_ne_x (k % s) hpos (Nat.mod_lt k hs.1) hk
    have hback := merge_card (Equiv.swap x y * f) hnot
    rw [← mul_assoc, Equiv.swap_mul_self, one_mul] at hback; omega
  · exact merge_card f

lemma numCycles_mul_swap {D : Type} [Fintype D] [DecidableEq D]
    (f : Equiv.Perm D) {x y : D} (hxy : x ≠ y) :
    (f.SameCycle x y → numCycles (f * Equiv.swap x y) = numCycles f + 1) ∧
    (¬ f.SameCycle x y → numCycles (f * Equiv.swap x y) + 1 = numCycles f) := by
  rw [numCycles_mul_comm]; exact numCycles_swap_mul f hxy

private lemma euler_ineq_invol {D : Type} [Fintype D] [DecidableEq D] (σ : Equiv.Perm D) :
    ∀ (m : ℕ) (α : Equiv.Perm D), α * α = 1 → α.support.card = 2 * m →
      2 * numCycles σ + 2 * numCycles (σ * α) ≤ 2 * m + 4 * numComponents α σ := by
  intro m
  induction m with
  | zero =>
    intro α _ hcard
    have hα : α = 1 := Equiv.Perm.support_eq_empty_iff.mp (Finset.card_eq_zero.mp hcard)
    subst hα
    have hcomp : numComponents (1 : Equiv.Perm D) σ = numCycles σ := by
      classical
      unfold numComponents numCycles
      refine Fintype.card_congr (Quotient.congr (Equiv.refl D) fun a b ↦ ?_)
      change MapRel 1 σ a b ↔ σ.SameCycle a b
      constructor
      · intro h
        induction h with
        | rel x y hxy =>
          rcases hxy with rfl | rfl
          · exact .rfl
          · exact ⟨1, by simp⟩
        | refl => exact .rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
      · rintro ⟨k, rfl⟩
        induction k using Int.induction_on with
        | zero => exact Relation.EqvGen.refl _
        | succ n ihn =>
          have hz : (σ ^ ((n : ℤ) + 1)) a = σ ((σ ^ (n : ℤ)) a) := by
            rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]
          rw [hz]; exact ihn.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inr rfl))
        | pred n ihn =>
          have hz : σ ((σ ^ (-(n : ℤ) - 1)) a) = (σ ^ (-(n : ℤ))) a := by
            rw [← Equiv.Perm.mul_apply, ← zpow_one_add, show 1 + (-(n : ℤ) - 1) = -(n : ℤ) by omega]
          exact ihn.trans _ _ _
            (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr hz.symm)))
    rw [mul_one, hcomp]; omega
  | succ m ih =>
    intro α hα2 hcard
    have hne : α.support.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x, hx⟩ := hne
    set y := α x
    have hxy : x ≠ y := (Equiv.Perm.mem_support.mp hx).symm
    have hαy : α y = x := by
      have := Equiv.Perm.congr_fun hα2 x; simpa [y] using this
    set α₀ := α * Equiv.swap x y
    have hα₀_eq : α = α₀ * Equiv.swap x y := by
      simp [α₀, mul_assoc, Equiv.swap_mul_self]
    have hα₀_x : α₀ x = x := by simp [α₀, y, hαy]
    have hα₀_y : α₀ y = y := by simp [α₀, y]
    have hα₀_other : ∀ z, z ≠ x → z ≠ y → α₀ z = α z := fun z hzx hzy ↦ by
      simp [α₀, Equiv.swap_apply_of_ne_of_ne hzx hzy]
    have hα₀_inv : α₀ * α₀ = 1 := by
      ext z
      by_cases hzx : z = x
      · subst hzx; simp [hα₀_x]
      · by_cases hzy : z = y
        · subst hzy; simp [hα₀_y]
        · have hαz_x : α z ≠ x := fun heq ↦ hzy <| by
            have := Equiv.Perm.congr_fun hα2 z
            simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, heq] at this
            exact this.symm
          have hαz_y : α z ≠ y := fun heq ↦ hzx <| by
            have := Equiv.Perm.congr_fun hα2 z
            simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, heq, hαy] at this
            exact this.symm
          simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, hα₀_other z hzx hzy,
            hα₀_other (α z) hαz_x hαz_y]
          exact Equiv.Perm.congr_fun hα2 z
    have hsup : α.support = insert x (insert y α₀.support) := by
      ext z
      simp only [Equiv.Perm.mem_support, Finset.mem_insert]
      by_cases hzx : z = x
      · subst hzx; simp [show α z ≠ z from hxy.symm]
      · by_cases hzy : z = y
        · subst hzy; simp [hαy, hxy]
        · simp [hzx, hzy, hα₀_other z hzx hzy]
    have hx_not : x ∉ insert y α₀.support := by
      simp [hxy, Equiv.Perm.mem_support, hα₀_x]
    have hy_not : y ∉ α₀.support := by
      simp [Equiv.Perm.mem_support, hα₀_y]
    have hcard₀ : α₀.support.card = 2 * m := by
      rw [hsup, Finset.card_insert_of_notMem hx_not, Finset.card_insert_of_notMem hy_not] at hcard
      omega
    have hih := ih α₀ hα₀_inv hcard₀
    have hrel_le : ∀ a b, MapRel α₀ σ a b → MapRel α σ a b := fun a b h ↦ by
      induction h with
      | rel u v huv =>
        rcases huv with rfl | rfl
        · by_cases hux : u = x
          · subst hux; rw [hα₀_x]; exact .refl _
          · by_cases huy : u = y
            · subst huy; rw [hα₀_y]; exact .refl _
            · rw [hα₀_other u hux huy]; exact .rel _ _ (Or.inl rfl)
        · exact .rel _ _ (Or.inr rfl)
      | refl => exact .refl _
      | symm _ _ _ ih' => exact ih'.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans _ _ _ ih₂
    have hcomp_bound : (MapRel α₀ σ x y → numComponents α σ = numComponents α₀ σ) ∧
        (¬ MapRel α₀ σ x y → numComponents α₀ σ ≤ numComponents α σ + 1) := by
      classical
      have hiff : ∀ a b, MapRel α σ a b ↔
          MapRel α₀ σ a b ∨
            ((MapRel α₀ σ a x ∨ MapRel α₀ σ a y) ∧ (MapRel α₀ σ b x ∨ MapRel α₀ σ b y)) := by
        intro a b
        constructor
        · intro h
          induction h with
          | rel u v huv =>
            rcases huv with rfl | rfl
            · by_cases hux : u = x
              · subst hux; exact Or.inr ⟨Or.inl (.refl _), Or.inr (.refl _)⟩
              · by_cases huy : u = y
                · subst huy; rw [hαy]; exact Or.inr ⟨Or.inr (.refl _), Or.inl (.refl _)⟩
                · left; rw [← hα₀_other u hux huy]; exact .rel _ _ (Or.inl rfl)
            · exact Or.inl (.rel _ _ (Or.inr rfl))
          | refl => exact Or.inl (.refl _)
          | symm _ _ _ ih' => exact ih'.imp (fun h ↦ h.symm) (fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩)
          | trans _ _ _ _ _ ih₁ ih₂ =>
            rcases ih₁ with h1 | ⟨h1a, h1b⟩ <;> rcases ih₂ with h2 | ⟨h2a, h2b⟩
            · exact Or.inl (h1.trans _ _ _ h2)
            · exact Or.inr ⟨h2a.imp (fun h' ↦ h1.trans _ _ _ h') (fun h' ↦ h1.trans _ _ _ h'), h2b⟩
            · exact Or.inr ⟨h1a, h1b.imp (fun h' ↦ h2.symm.trans _ _ _ h')
                (fun h' ↦ h2.symm.trans _ _ _ h')⟩
            · exact Or.inr ⟨h1a, h2b⟩
        · rintro (hab | ⟨ha, hb⟩)
          · exact hrel_le a b hab
          · have hxy_rel : MapRel α σ x y := .rel x y (Or.inl rfl)
            have ha' : MapRel α σ a x :=
              ha.elim (hrel_le a x) fun h' ↦ (hrel_le a y h').trans _ _ _ hxy_rel.symm
            have hb' : MapRel α σ b x :=
              hb.elim (hrel_le b x) fun h' ↦ (hrel_le b y h').trans _ _ _ hxy_rel.symm
            exact ha'.trans _ _ _ hb'.symm
      constructor
      · intro hxy0
        unfold numComponents
        refine Fintype.card_congr (Quotient.congr (Equiv.refl D) fun a b ↦ ?_)
        change MapRel α σ a b ↔ MapRel α₀ σ a b
        rw [hiff]
        refine ⟨fun h ↦ h.elim id fun ⟨ha, hb⟩ ↦ ?_, Or.inl⟩
        have hax : MapRel α₀ σ a x := ha.elim id fun h' ↦ h'.trans _ _ _ hxy0.symm
        have hbx : MapRel α₀ σ b x := hb.elim id fun h' ↦ h'.trans _ _ _ hxy0.symm
        exact hax.trans _ _ _ hbx.symm
      · intro hnot
        unfold numComponents
        let Q₀ := Quotient (mapSetoid α₀ σ)
        let Q := Quotient (mapSetoid α σ)
        let q : Q₀ → Q := Quotient.map' id fun a b hab ↦ hrel_le a b hab
        let cy : Q₀ := Quotient.mk (mapSetoid α₀ σ) y
        have hinj : Function.Injective (fun c : {c : Q₀ // c ≠ cy} ↦ q c.1) := by
          rintro ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ heq
          induction c₁ using Quotient.ind with | _ a =>
          induction c₂ using Quotient.ind with | _ b =>
          apply Subtype.ext
          rcases (hiff a b).mp (Quotient.exact heq) with hab | ⟨ha, hb⟩
          · exact Quotient.sound hab
          · exact Quotient.sound ((ha.resolve_right fun h' ↦ hc₁ (Quotient.sound h')).trans _ _ _
              (hb.resolve_right fun h' ↦ hc₂ (Quotient.sound h')).symm)
        have hle := Fintype.card_le_of_injective _ hinj
        have hsub : Fintype.card {c : Q₀ // c ≠ cy} + 1 = Fintype.card Q₀ := by
          simpa only [Fintype.card_subtype_compl, Fintype.card_unique] using
            (Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨cy⟩ : 1 ≤ Fintype.card Q₀))
        change Fintype.card Q₀ ≤ Fintype.card Q + 1; omega
    have hfac : σ * α = (σ * α₀) * Equiv.swap x y := by
      simp [α₀, mul_assoc, Equiv.swap_mul_self]
    rw [hfac]
    by_cases hsc : (σ * α₀).SameCycle x y
    · have hcyc := (numCycles_mul_swap (σ * α₀) hxy).1 hsc
      have hmap : MapRel α₀ σ x y := by
        obtain ⟨k, hk⟩ := hsc.exists_nat_pow_eq
        have hpow : ∀ n : ℕ, MapRel α₀ σ x (((σ * α₀) ^ n) x) := fun n ↦ by
          induction n with
          | zero => exact .refl _
          | succ n' ihn =>
            rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
            exact (ihn.trans _ _ _ (.rel _ _ (Or.inl rfl))).trans _ _ _ (.rel _ _ (Or.inr rfl))
        rw [← hk]; exact hpow k
      rw [hcyc, hcomp_bound.1 hmap]; omega
    · have hcyc := (numCycles_mul_swap (σ * α₀) hxy).2 hsc
      by_cases hmap : MapRel α₀ σ x y
      · rw [hcomp_bound.1 hmap]; omega
      · have := hcomp_bound.2 hmap; omega

/-- **Combinatorial Euler Inequality** for fixed-point-free involutions `α`:
`2 * numCycles σ + 2 * numCycles (σ * α) ≤ Fintype.card D + 4 * numComponents α σ`. -/
lemma euler_ineq {D : Type} [Fintype D]
    (α σ : Equiv.Perm D) (hα2 : α * α = 1) (hαf : ∀ d, α d ≠ d) :
    2 * numCycles σ + 2 * numCycles (σ * α) ≤ Fintype.card D + 4 * numComponents α σ := by
  classical
  have hsup : α.support = Finset.univ := by
    ext d; simp [Equiv.Perm.mem_support, hαf d]
  have heven : Even (Fintype.card D) := by
    have hsum := Finset.card_eq_sum_card_fiberwise
      (f := Quotient.mk (Equiv.Perm.SameCycle.setoid α))
      (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
    have h2 : ∀ q : Quotient (Equiv.Perm.SameCycle.setoid α),
        (Finset.univ.filter fun d ↦
          Quotient.mk (Equiv.Perm.SameCycle.setoid α) d = q).card = 2 := by
      intro q
      induction q using Quotient.ind with | _ a =>
      have hset : (Finset.univ.filter fun d ↦
          Quotient.mk (Equiv.Perm.SameCycle.setoid α) d =
            Quotient.mk (Equiv.Perm.SameCycle.setoid α) a) = {a, α a} := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro heq
          obtain ⟨k, hk⟩ := (Quotient.exact heq : α.SameCycle d a).symm
          have hpow : ∀ n : ℤ, (α ^ n) a = a ∨ (α ^ n) a = α a := fun n ↦ by
            induction n using Int.induction_on with
            | zero => left; rfl
            | succ r ihr =>
              rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]
              rcases ihr with h | h
              · right; rw [h]
              · left; rw [h]; exact Equiv.Perm.congr_fun hα2 a
            | pred r ihr =>
              have hinv : α⁻¹ = α := inv_eq_of_mul_eq_one_right hα2
              rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, hinv, Equiv.Perm.mul_apply]
              rcases ihr with h | h
              · right; rw [h]
              · left; rw [h]; exact Equiv.Perm.congr_fun hα2 a
          rcases hpow k with h | h
          · left; rw [← hk, h]
          · right; rw [← hk, h]
        · rintro (rfl | rfl)
          · rfl
          · exact Quotient.sound ⟨-1, by simp⟩
      rw [hset, Finset.card_pair (hαf a).symm]
    rw [Finset.card_univ] at hsum
    rw [hsum, Finset.sum_const_nat (fun q _ ↦ h2 q)]
    exact ⟨Finset.univ.card, by omega⟩
  obtain ⟨m, hm⟩ := heven
  have hcard : α.support.card = 2 * m := by rw [hsup, Finset.card_univ, hm, two_mul]
  have h := euler_ineq_invol σ m α hα2 hcard
  omega

/-- First-return (induced) permutation of `τ : Equiv.Perm D` on a subtype `{x : D // P x}`. -/
noncomputable def firstReturn {D : Type} [Finite D] (τ : Equiv.Perm D)
    (P : D → Prop) : Equiv.Perm {x : D // P x} := by
  classical
  have hex : ∀ (f : Equiv.Perm D) (x : {x : D // P x}), ∃ k : ℕ, 0 < k ∧ P ((f ^ k) x.1) := by
    intro f x
    obtain ⟨k, hkpos, hkp⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite f)
    exact ⟨k, hkpos, by simp [hkp, x.2]⟩
  let next (f : Equiv.Perm D) (x : {x : D // P x}) : {x : D // P x} :=
    ⟨(f ^ Nat.find (hex f x)) x.1, (Nat.find_spec (hex f x)).2⟩
  have hcancel : ∀ (f : Equiv.Perm D) (x : {x : D // P x}), next f⁻¹ (next f x) = x := by
    intro f x
    set k := Nat.find (hex f x)
    have hk : 0 < k ∧ P ((f ^ k) x.1) := Nat.find_spec (hex f x)
    have hmin : ∀ j, 0 < j → j < k → ¬ P ((f ^ j) x.1) := fun j hj1 hj2 hp ↦
      Nat.find_min (hex f x) hj2 ⟨hj1, hp⟩
    set y : {x : D // P x} := next f x
    have hy : y.1 = (f ^ k) x.1 := rfl
    have hfinv : ∀ j ≤ k, ((f⁻¹) ^ j) y.1 = (f ^ (k - j)) x.1 := fun j hj ↦ by
      rw [hy, inv_pow, ← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_natCast, ← zpow_neg,
        ← zpow_add, show -(j : ℤ) + (k : ℤ) = ((k - j : ℕ) : ℤ) by omega, zpow_natCast]
    have hfind : Nat.find (hex f⁻¹ y) = k := by
      apply le_antisymm
      · exact Nat.find_min' (hex f⁻¹ y) ⟨hk.1, by rw [hfinv k le_rfl, Nat.sub_self]; exact x.2⟩
      · by_contra hlt
        push Not at hlt
        set r := Nat.find (hex f⁻¹ y)
        have hr : 0 < r ∧ P (((f⁻¹) ^ r) y.1) := Nat.find_spec (hex f⁻¹ y)
        rw [hfinv r (le_of_lt hlt)] at hr
        exact hmin (k - r) (by omega) (by omega) hr.2
    apply Subtype.ext
    change ((f⁻¹) ^ Nat.find (hex f⁻¹ y)) y.1 = x.1
    rw [hfind, hfinv k le_rfl, Nat.sub_self]; rfl
  exact
    { toFun := next τ
      invFun := next τ⁻¹
      left_inv := hcancel τ
      right_inv := fun x ↦ by simpa only [inv_inv] using hcancel τ⁻¹ x }

lemma firstReturn_apply_of_mem {D : Type} [Finite D] (τ : Equiv.Perm D)
    {P : D → Prop} {x : {x : D // P x}} (h : P (τ x.1)) :
    (firstReturn τ P x).1 = τ x.1 := by
  classical
  change (τ ^ Nat.find _) x.1 = τ x.1
  have h1 : Nat.find (show ∃ k : ℕ, 0 < k ∧ P ((τ ^ k) x.1) from ⟨1, Nat.one_pos, by simpa using h⟩)
      = 1 := by
    apply le_antisymm
    · exact Nat.find_min' _ ⟨Nat.one_pos, by simpa using h⟩
    · exact (Nat.find_spec (show ∃ k : ℕ, 0 < k ∧ P ((τ ^ k) x.1) from
        ⟨1, Nat.one_pos, by simpa using h⟩)).1
  rw [h1, pow_one]

lemma firstReturn_apply_of_not_mem {D : Type} [Finite D] (τ : Equiv.Perm D)
    {P : D → Prop} {x : {x : D // P x}} (h1 : ¬ P (τ x.1)) (h2 : P (τ (τ x.1))) :
    (firstReturn τ P x).1 = τ (τ x.1) := by
  classical
  change (τ ^ Nat.find _) x.1 = τ (τ x.1)
  have hex : ∃ k : ℕ, 0 < k ∧ P ((τ ^ k) x.1) := ⟨2, by omega, by simpa [pow_two] using h2⟩
  have h2eq : Nat.find hex = 2 := by
    apply le_antisymm
    · exact Nat.find_min' hex ⟨by omega, by simpa [pow_two] using h2⟩
    · have hspec := Nat.find_spec hex
      by_contra hlt
      have h1' : Nat.find hex = 1 := by omega
      rw [h1', pow_one] at hspec; exact h1 hspec.2
  rw [h2eq, pow_two, Equiv.Perm.mul_apply]

lemma sameCycle_firstReturn_iff {D : Type} [Finite D] (τ : Equiv.Perm D)
    (P : D → Prop) (x y : {x : D // P x}) :
    (firstReturn τ P).SameCycle x y ↔ τ.SameCycle x.1 y.1 := by
  classical
  constructor
  · rintro ⟨k, hk⟩
    have hstep : ∀ z : {x : D // P x}, τ.SameCycle z.1 (firstReturn τ P z).1 := fun z ↦ by
      have hex : ∃ r : ℕ, 0 < r ∧ P ((τ ^ r) z.1) := by
        obtain ⟨r, hrpos, hrp⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite τ)
        exact ⟨r, hrpos, by simp [hrp, z.2]⟩
      refine ⟨(Nat.find hex : ℕ), ?_⟩
      rw [zpow_natCast]; rfl
    have hpow : ∀ (n : ℤ) (z : {x : D // P x}), τ.SameCycle z.1 (((firstReturn τ P) ^ n) z).1 := by
      intro n z
      induction n using Int.induction_on with
      | zero => exact .rfl
      | succ m ihm =>
        rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]
        exact ihm.trans (hstep _)
      | pred m ihm =>
        have hstep_inv : ∀ w : {x : D // P x}, τ.SameCycle ((firstReturn τ P)⁻¹ w).1 w.1 :=
          fun w ↦ by
            have h := hstep ((firstReturn τ P)⁻¹ w)
            have heq : firstReturn τ P ((firstReturn τ P)⁻¹ w) = w := by
              rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
            rwa [heq] at h
        rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
        exact ihm.trans (hstep_inv _).symm
    rw [← hk]; exact hpow k x
  · intro hxy
    obtain ⟨m, hm⟩ := hxy.exists_nat_pow_eq
    induction m using Nat.strong_induction_on generalizing x with
    | ind m ihm =>
      rcases Nat.eq_zero_or_pos m with rfl | hmpos
      · have : x = y := Subtype.ext (by simpa using hm)
        rw [this]
      · have hex : ∃ r : ℕ, 0 < r ∧ P ((τ ^ r) x.1) := ⟨m, hmpos, hm ▸ y.2⟩
        set k := Nat.find hex
        have hkle : k ≤ m := Nat.find_min' hex ⟨hmpos, hm ▸ y.2⟩
        have hkpos : 0 < k := (Nat.find_spec hex).1
        have hnext : (firstReturn τ P x).1 = (τ ^ k) x.1 := rfl
        have hrem : (τ ^ (m - k)) (firstReturn τ P x).1 = y.1 := by
          rw [hnext, ← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hkle]; exact hm
        have hrec := ihm (m - k) (by omega) (firstReturn τ P x)
          ⟨(m - k : ℕ), by simpa using hrem⟩ hrem
        have h1 : (firstReturn τ P).SameCycle x (firstReturn τ P x) := ⟨1, by simp⟩
        exact h1.trans hrec

/-- Cycle count of `firstReturn τ P` when every `τ`-cycle meets `P` (no lost cycles). -/
lemma numCycles_firstReturn_of_hits {D : Type} [Fintype D] (τ : Equiv.Perm D)
    (P : D → Prop) [DecidablePred P] (hhits : ∀ d : D, ∃ x : {x : D // P x}, τ.SameCycle d x.1) :
    numCycles (firstReturn τ P) = numCycles τ := by
  classical
  unfold numCycles
  let f : Quotient (Equiv.Perm.SameCycle.setoid (firstReturn τ P)) →
      Quotient (Equiv.Perm.SameCycle.setoid τ) :=
    Quotient.map' Subtype.val fun a b hab ↦ (sameCycle_firstReturn_iff τ P a b).mp hab
  refine Fintype.card_of_bijective (f := f) ⟨?_, ?_⟩
  · intro c₁ c₂ heq
    induction c₁ using Quotient.ind with | _ a =>
    induction c₂ using Quotient.ind with | _ b =>
    exact Quotient.sound ((sameCycle_firstReturn_iff τ P a b).mpr (Quotient.exact heq))
  · intro c
    induction c using Quotient.ind with | _ d =>
    obtain ⟨x, hx⟩ := hhits d
    exact ⟨Quotient.mk _ x, Quotient.sound hx.symm⟩

/-- Cycle count of `firstReturn τ P` when `Pᶜ` contains exactly ONE full `τ`-cycle (represented by
`c₀`). -/
lemma numCycles_firstReturn_of_one_missed {D : Type} [Fintype D] (τ : Equiv.Perm D)
    (P : D → Prop) [DecidablePred P] (c₀ : D)
    (hmiss : ∀ d : D, τ.SameCycle d c₀ → ¬ P d)
    (hhits : ∀ d : D, ¬ τ.SameCycle d c₀ → ∃ x : {x : D // P x}, τ.SameCycle d x.1) :
    numCycles (firstReturn τ P) + 1 = numCycles τ := by
  classical
  unfold numCycles
  let Q := Quotient (Equiv.Perm.SameCycle.setoid τ)
  let q₀ : Q := Quotient.mk _ c₀
  let f : Quotient (Equiv.Perm.SameCycle.setoid (firstReturn τ P)) → {q : Q // q ≠ q₀} :=
    Quotient.lift
      (fun x ↦ ⟨Quotient.mk _ x.1, fun heq ↦ hmiss x.1 (Quotient.exact heq) x.2⟩)
      (fun a b hab ↦ Subtype.ext (Quotient.sound ((sameCycle_firstReturn_iff τ P a b).mp hab)))
  have hbij : Function.Bijective f := by
    constructor
    · intro c₁ c₂ heq
      induction c₁ using Quotient.ind with | _ a =>
      induction c₂ using Quotient.ind with | _ b =>
      exact Quotient.sound ((sameCycle_firstReturn_iff τ P a b).mpr
        (Quotient.exact (congrArg Subtype.val heq)))
    · rintro ⟨c, hc⟩
      induction c using Quotient.ind with | _ d =>
      obtain ⟨x, hx⟩ := hhits d (fun hs ↦ hc (Quotient.sound hs))
      exact ⟨Quotient.mk _ x, Subtype.ext (Quotient.sound hx.symm)⟩
  have hcard := Fintype.card_of_bijective hbij
  have hsub : Fintype.card {q : Q // q ≠ q₀} + 1 = Fintype.card Q := by
    simpa only [Fintype.card_subtype_compl, Fintype.card_unique] using
      (Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨q₀⟩ : 1 ≤ Fintype.card Q))
  change Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid (firstReturn τ P))) + 1 =
    Fintype.card Q
  omega

/-- A finite labeled combinatorial map `(D, α, σ, dir, lbl)` on `D : Type`. -/
structure CMap (X : Type u) where
  /-- Finite type of half-edges (darts). -/
  D : Type
  [fin : Fintype D]
  /-- Fixed-point-free edge-pairing involution on darts. -/
  α : Equiv.Perm D
  /-- Vertex rotation permutation on darts. -/
  σ : Equiv.Perm D
  /-- Orientation bit of each dart (`true` for positive, `false` for inverse). -/
  dir : D → Bool
  /-- Alphabet letter labeling each dart (invariant under `α`). -/
  lbl : D → X
  hα2 : α * α = 1
  hαf : ∀ d : D, α d ≠ d
  hdir : ∀ d : D, dir (α d) = !dir d
  hlbl : ∀ d : D, lbl (α d) = lbl d

attribute [instance] CMap.fin

/-- The face permutation `φ = σ * α` of a combinatorial map `M`. -/
def CMap.φ {X : Type u} (M : CMap X) : Equiv.Perm M.D := M.σ * M.α

lemma CMap.α_apply_α {X : Type u} (M : CMap X) (d : M.D) : M.α (M.α d) = d := by
  simpa only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply] using Equiv.Perm.congr_fun M.hα2 d

lemma CMap.α_inv {X : Type u} (M : CMap X) : M.α⁻¹ = M.α :=
  inv_eq_of_mul_eq_one_right M.hα2

/-- A map is connected and genus-0 (`2V + 2F = |D| + 4`, `numComponents = 1`). -/
def CMap.IsPlanar {X : Type u} (M : CMap X) : Prop :=
  numComponents M.α M.σ = 1 ∧
  2 * numCycles M.σ + 2 * numCycles M.φ = Fintype.card M.D + 4

/-- Cycle length of an element `d` under a permutation `τ` on a finite type `D`. -/
noncomputable def cycleLen {D : Type} [Finite D] (τ : Equiv.Perm D) (d : D) : ℕ := by
  classical
  have hex : ∃ k : ℕ, 0 < k ∧ (τ ^ k) d = d := by
    obtain ⟨k, hk, hp⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite τ)
    exact ⟨k, hk, by simp [hp]⟩
  exact Nat.find hex

lemma cycleLen_pos {D : Type} [Finite D] (τ : Equiv.Perm D) (d : D) :
    0 < cycleLen τ d := by
  classical
  unfold cycleLen
  exact (Nat.find_spec (show ∃ k : ℕ, 0 < k ∧ (τ ^ k) d = d from by
    obtain ⟨k, hk, hp⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite τ)
    exact ⟨k, hk, by simp [hp]⟩)).1

lemma pow_cycleLen {D : Type} [Finite D] (τ : Equiv.Perm D) (d : D) :
    (τ ^ cycleLen τ d) d = d := by
  classical
  unfold cycleLen
  exact (Nat.find_spec (show ∃ k : ℕ, 0 < k ∧ (τ ^ k) d = d from by
    obtain ⟨k, hk, hp⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite τ)
    exact ⟨k, hk, by simp [hp]⟩)).2

lemma pow_ne_of_lt_cycleLen {D : Type} [Finite D] (τ : Equiv.Perm D) (d : D)
    {k : ℕ} (hk0 : 0 < k) (hkl : k < cycleLen τ d) : (τ ^ k) d ≠ d := by
  classical
  unfold cycleLen at hkl
  exact fun h ↦ Nat.find_min _ hkl ⟨hk0, h⟩

lemma pow_inj_on_fin_cycleLen {D : Type} [Finite D] (τ : Equiv.Perm D) (d : D) :
    Function.Injective (fun i : Fin (cycleLen τ d) ↦ (τ ^ i.1) d) := by
  intro i j hij
  by_contra hne
  have hlt_case : ∀ a b : Fin (cycleLen τ d), a.1 < b.1 → (τ ^ a.1) d = (τ ^ b.1) d → False := by
    intro a b hab heq
    have hdiff : (τ ^ (b.1 - a.1)) d = d := by
      apply (τ ^ a.1).injective
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt hab)]
      exact heq.symm
    exact pow_ne_of_lt_cycleLen τ d (by omega) (by omega) hdiff
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
  · exact hlt_case i j hlt hij
  · exact hlt_case j i hlt hij.symm

lemma pow_mod_cycleLen {D : Type} [Finite D] (τ : Equiv.Perm D) (d : D) (k : ℕ) :
    (τ ^ (k % cycleLen τ d)) d = (τ ^ k) d := by
  have hdiv : ∀ q : ℕ, (τ ^ (cycleLen τ d * q + k % cycleLen τ d)) d =
      (τ ^ (k % cycleLen τ d)) d := fun q ↦ by
    induction q with
    | zero => simp
    | succ q' ihq =>
      rw [Nat.mul_succ, Nat.add_right_comm, pow_add, Equiv.Perm.mul_apply, pow_cycleLen, ihq]
  rw [← hdiv (k / cycleLen τ d), Nat.div_add_mod]

lemma sameCycle_iff_exists_fin_cycleLen {D : Type} [Finite D] (τ : Equiv.Perm D)
    (d x : D) : τ.SameCycle d x ↔ ∃ i : Fin (cycleLen τ d), (τ ^ i.1) d = x := by
  constructor
  · intro h
    obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
    exact ⟨⟨k % cycleLen τ d, Nat.mod_lt _ (cycleLen_pos τ d)⟩, pow_mod_cycleLen τ d k⟩
  · rintro ⟨i, rfl⟩; exact ⟨(i.1 : ℕ), by simp⟩

/-- The cyclic list of elements in the `τ`-orbit of `d`, starting at `d`. -/
noncomputable def cycleList {D : Type} [Finite D] (τ : Equiv.Perm D) (d : D) : List D :=
  List.ofFn fun i : Fin (cycleLen τ d) ↦ (τ ^ i.1) d

/-- Signed letter word read around the `φ`-cycle of `d` in `M`. -/
noncomputable def faceWord {X : Type u} (M : CMap X) (d : M.D) : List (X × Bool) :=
  (cycleList M.φ d).map fun e ↦ (M.lbl e, M.dir e)

/-- Convert a `FreeSemigroup X` word to a positive `FreeGroup` letter list `(x, true)`. -/
def posWord {X : Type u} (w : FreeSemigroup X) : List (X × Bool) :=
  w.toList.map fun x ↦ (x, true)

/-- Convert a `FreeSemigroup X` word to an inverse `FreeGroup` letter list `(x, false)` in
reverse order, corresponding to `(toFreeGroup w)⁻¹`. -/
def negWord {X : Type u} (w : FreeSemigroup X) : List (X × Bool) :=
  (w.toList.map fun x ↦ (x, false)).reverse

lemma posWord_ne_nil {X : Type u} (w : FreeSemigroup X) : posWord w ≠ [] := by
  intro h
  have := congrArg List.length h
  simp only [posWord, List.length_map, List.length_nil] at this
  have hne := FreeSemigroup.toList_ne_nil w
  exact hne (List.eq_nil_of_length_eq_zero this)

lemma negWord_ne_nil {X : Type u} (w : FreeSemigroup X) : negWord w ≠ [] := by
  intro h
  have := congrArg List.length h
  simp only [negWord, List.length_reverse, List.length_map, List.length_nil] at this
  have hne := FreeSemigroup.toList_ne_nil w
  exact hne (List.eq_nil_of_length_eq_zero this)

@[simp]
lemma freeGroup_mk_posWord {X : Type u} (w : FreeSemigroup X) :
    FreeGroup.mk (posWord w) = w.toFreeGroup := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 x => simp [posWord, FreeSemigroup.toList_of, FreeSemigroup.toFreeGroup_of]; rfl
  | ih2 x w' _ ih =>
    rw [map_mul, ← ih, FreeSemigroup.toFreeGroup_of]
    change FreeGroup.mk ((x, true) :: posWord w') =
      FreeGroup.mk [(x, true)] * FreeGroup.mk (posWord w')
    rfl

@[simp]
lemma freeGroup_mk_negWord {X : Type u} (w : FreeSemigroup X) :
    FreeGroup.mk (negWord w) = (w.toFreeGroup)⁻¹ := by
  rw [← freeGroup_mk_posWord w, FreeGroup.inv_mk]
  congr 1
  simp [negWord, posWord, FreeGroup.invRev]

/-- An inner face `f` (represented by a dart `d`) is a valid `R`-relator face if some dart `s` in
the same `φ`-cycle spells `posWord p ++ negWord q` for some `SymRel R p q`. -/
def IsRelFace {X : Type u} (R : Set (FreeSemigroup X × FreeSemigroup X))
    (M : CMap X) (d : M.D) : Prop :=
  ∃ s : M.D, M.φ.SameCycle d s ∧ ∃ p q : FreeSemigroup X, SymRel R p q ∧
    faceWord M s = posWord p ++ negWord q

/-- For any cyclic list of booleans `b : Fin m → Bool` (`0 < m`), the number of transitions
`b i ≠ b ((i + 1) % m)` is even. -/
lemma even_card_bool_transitions {m : ℕ} (hm : 0 < m) (b : Fin m → Bool) :
    Even (Finset.univ.filter fun i : Fin m ↦
      b i ≠ b ⟨(i.1 + 1) % m, Nat.mod_lt _ hm⟩).card := by
  classical
  let tf (k : ℕ) (hk : k ≤ m) := (Finset.univ.filter fun i : Fin k ↦
    b ⟨i.1, by omega⟩ = true ∧ b ⟨(i.1 + 1) % m, Nat.mod_lt _ hm⟩ = false).card
  let ft (k : ℕ) (hk : k ≤ m) := (Finset.univ.filter fun i : Fin k ↦
    b ⟨i.1, by omega⟩ = false ∧ b ⟨(i.1 + 1) % m, Nat.mod_lt _ hm⟩ = true).card
  have hbal : ∀ (k : ℕ) (hk : k ≤ m),
      (tf k hk : ℤ) - (ft k hk : ℤ) =
        (if b ⟨0, hm⟩ then 1 else 0) - (if b ⟨k % m, Nat.mod_lt _ hm⟩ then 1 else 0) := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : (⟨0 % m, Nat.mod_lt _ hm⟩ : Fin m) = ⟨0, hm⟩ := Fin.ext (Nat.zero_mod m)
      rw [h0]; simp [tf, ft]
    | succ k' ih =>
      intro hk
      have ih' := ih (by omega)
      have hsplit : ∀ (P : Fin (k' + 1) → Prop) [DecidablePred P],
          (Finset.univ.filter P).card =
            (Finset.univ.filter fun i : Fin k' ↦ P i.castSucc).card +
            if P (Fin.last k') then 1 else 0 := by
        intro P _
        have heq := Fin.sum_univ_castSucc (fun i : Fin (k' + 1) ↦ if P i then 1 else 0)
        simpa only [Finset.sum_boole, Nat.cast_id] using heq
      have htf : tf (k' + 1) hk = tf k' (by omega) +
          if b ⟨k', by omega⟩ = true ∧ b ⟨(k' + 1) % m, Nat.mod_lt _ hm⟩ = false then 1 else 0 :=
        hsplit _
      have hft : ft (k' + 1) hk = ft k' (by omega) +
          if b ⟨k', by omega⟩ = false ∧ b ⟨(k' + 1) % m, Nat.mod_lt _ hm⟩ = true then 1 else 0 :=
        hsplit _
      have hmod : (⟨k' % m, Nat.mod_lt _ hm⟩ : Fin m) = ⟨k', by omega⟩ :=
        Fin.ext (Nat.mod_eq_of_lt (by omega))
      rw [hmod] at ih'
      cases hb1 : b ⟨k', by omega⟩ <;> cases hb2 : b ⟨(k' + 1) % m, Nat.mod_lt _ hm⟩ <;>
        simp [htf, hft, hb1, hb2] at ih' ⊢ <;> omega
  have hfull := hbal m le_rfl
  rw [show (⟨m % m, Nat.mod_lt _ hm⟩ : Fin m) = ⟨0, hm⟩ from Fin.ext (Nat.mod_self m)] at hfull
  have htf_eq_ft : tf m le_rfl = ft m le_rfl := by omega
  have hunion : (Finset.univ.filter fun i : Fin m ↦
        b i ≠ b ⟨(i.1 + 1) % m, Nat.mod_lt _ hm⟩).card = tf m le_rfl + ft m le_rfl := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
      cases b i <;> cases b ⟨(i.1 + 1) % m, Nat.mod_lt _ hm⟩ <;> decide
    · rw [Finset.disjoint_left]; intro i h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rw [h1.1] at h2; exact Bool.noConfusion h2.1
  rw [hunion, htf_eq_ft]; exact ⟨ft m le_rfl, rfl⟩

/-- Restricting a combinatorial map `M` to an `α`-invariant subset `P : M.D → Prop` via
`firstReturn M.σ P`. -/
noncomputable def CMap.restrict {X : Type u} (M : CMap X) (P : M.D → Prop) [DecidablePred P]
    (hαP : ∀ d, P d → P (M.α d)) : CMap X where
  D := {d : M.D // P d}
  α :=
    { toFun := fun d ↦ ⟨M.α d.1, hαP d.1 d.2⟩
      invFun := fun d ↦ ⟨M.α d.1, hαP d.1 d.2⟩
      left_inv := fun d ↦ Subtype.ext (M.α_apply_α d.1)
      right_inv := fun d ↦ Subtype.ext (M.α_apply_α d.1) }
  σ := firstReturn M.σ P
  dir := fun d ↦ M.dir d.1
  lbl := fun d ↦ M.lbl d.1
  hα2 := by ext d; exact M.α_apply_α d.1
  hαf := fun d h ↦ M.hαf d.1 (congrArg Subtype.val h)
  hdir := fun d ↦ M.hdir d.1
  hlbl := fun d ↦ M.hlbl d.1

@[simp]
lemma CMap.restrict_dir {X : Type u} (M : CMap X) (P : M.D → Prop) [DecidablePred P]
    (hαP : ∀ d, P d → P (M.α d)) (d : {d : M.D // P d}) :
    (M.restrict P hαP).dir d = M.dir d.1 := rfl

@[simp]
lemma CMap.restrict_lbl {X : Type u} (M : CMap X) (P : M.D → Prop) [DecidablePred P]
    (hαP : ∀ d, P d → P (M.α d)) (d : {d : M.D // P d}) :
    (M.restrict P hαP).lbl d = M.lbl d.1 := rfl

lemma CMap.restrict_σ_apply {X : Type u} (M : CMap X) (P : M.D → Prop) [DecidablePred P]
    (hαP : ∀ d, P d → P (M.α d)) (hσP : ∀ d, P d → P (M.σ d)) (d : {d : M.D // P d}) :
    ((M.restrict P hαP).σ d).1 = M.σ d.1 :=
  firstReturn_apply_of_mem M.σ (hσP d.1 d.2)

lemma CMap.restrict_φ_apply {X : Type u} (M : CMap X) (P : M.D → Prop) [DecidablePred P]
    (hαP : ∀ d, P d → P (M.α d)) (hσP : ∀ d, P d → P (M.σ d)) (d : {d : M.D // P d}) :
    ((M.restrict P hαP).φ d).1 = M.φ d.1 :=
  firstReturn_apply_of_mem M.σ (hσP (M.α d.1) (hαP d.1 d.2))

/-- **Component Genus-0 Inheritance**: if a map `M` satisfies the global genus-0 Euler equality
`2 * numCycles M.σ + 2 * numCycles M.φ = Fintype.card M.D + 4 * numComponents M.α M.σ`, then
restricting `M` to the connected component of any dart `d₀` produces a **connected genus-0** map
(`IsPlanar`). -/
lemma CMap.restrict_component_isPlanar {X : Type u} (M : CMap X) (d₀ : M.D)
    [DecidablePred (MapRel M.α M.σ d₀)]
    (hgen : 2 * numCycles M.σ + 2 * numCycles M.φ =
      Fintype.card M.D + 4 * numComponents M.α M.σ) :
    (M.restrict (MapRel M.α M.σ d₀)
      (fun _ h ↦ h.trans _ _ _ (.rel _ _ (Or.inl rfl)))).IsPlanar := by
  let P : M.D → Prop := MapRel M.α M.σ d₀
  have hαP : ∀ d, P d → P (M.α d) := fun _ h ↦ h.trans _ _ _ (.rel _ _ (Or.inl rfl))
  have hσP : ∀ d, P d → P (M.σ d) := fun _ h ↦ h.trans _ _ _ (.rel _ _ (Or.inr rfl))
  have hαNP : ∀ d, ¬ P d → ¬ P (M.α d) := fun d h h' ↦
    h (by simpa only [M.α_apply_α] using hαP (M.α d) h')
  have hσNP : ∀ d, ¬ P d → ¬ P (M.σ d) := fun d h h' ↦
    h (h'.trans _ _ _ (Relation.EqvGen.symm _ _ (.rel _ _ (Or.inr rfl))))
  let M₁ := M.restrict P hαP
  let M₂ := M.restrict (fun d ↦ ¬ P d) hαNP
  classical
  have hcyc_split : ∀ (τ : Equiv.Perm M.D) (hτP : ∀ d, P d → P (τ d)),
      numCycles (firstReturn τ P) + numCycles (firstReturn τ (fun d ↦ ¬ P d)) = numCycles τ := by
    intro τ hτP
    have hpow_any : ∀ (n : ℕ) (x : M.D), P x → P ((τ ^ n) x) := fun n ↦ by
      induction n with
      | zero => intro x hx; exact hx
      | succ n' ihn =>
        intro x hx; rw [pow_succ', Equiv.Perm.mul_apply]; exact hτP _ (ihn x hx)
    have hτ_same : ∀ a b, τ.SameCycle a b → (P a ↔ P b) := fun a b h ↦ by
      obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
      have hinv : ∀ d, P (τ d) → P d := fun d hd ↦ by
        obtain ⟨r, hrpos, hrp⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite τ)
        have h1 : (τ ^ (r - 1)) (τ d) = d := by
          rw [← Equiv.Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel hrpos, hrp]; rfl
        rw [← h1]; exact hpow_any (r - 1) (τ d) hd
      have hpow' : ∀ n : ℕ, P ((τ ^ n) a) → P a := fun n ↦ by
        induction n with
        | zero => exact id
        | succ n' ihn =>
          intro h; rw [pow_succ', Equiv.Perm.mul_apply] at h; exact ihn (hinv _ h)
      exact ⟨hpow_any k a, hpow' k⟩
    unfold numCycles
    rw [← Fintype.card_sum]
    refine Fintype.card_congr ?_
    refine Equiv.ofBijective
      (Sum.elim
        (Quotient.map' Subtype.val fun a b h ↦ (sameCycle_firstReturn_iff τ P a b).mp h)
        (Quotient.map' Subtype.val fun a b h ↦
          (sameCycle_firstReturn_iff τ (fun d ↦ ¬ P d) a b).mp h)) ⟨?_, ?_⟩
    · rintro (c₁ | c₁) (c₂ | c₂) heq
      · induction c₁ using Quotient.ind with | _ a =>
        induction c₂ using Quotient.ind with | _ b =>
        exact congrArg Sum.inl (Quotient.sound ((sameCycle_firstReturn_iff τ P a b).mpr
          (Quotient.exact heq)))
      · induction c₁ using Quotient.ind with | _ a =>
        induction c₂ using Quotient.ind with | _ b =>
        exact False.elim (b.2 ((hτ_same a.1 b.1 (Quotient.exact heq)).mp a.2))
      · induction c₁ using Quotient.ind with | _ a =>
        induction c₂ using Quotient.ind with | _ b =>
        exact False.elim (a.2 ((hτ_same a.1 b.1 (Quotient.exact heq)).mpr b.2))
      · induction c₁ using Quotient.ind with | _ a =>
        induction c₂ using Quotient.ind with | _ b =>
        exact congrArg Sum.inr (Quotient.sound
          ((sameCycle_firstReturn_iff τ (fun d ↦ ¬ P d) a b).mpr (Quotient.exact heq)))
    · intro c
      induction c using Quotient.ind with | _ d =>
      by_cases hd : P d
      · exact ⟨Sum.inl (Quotient.mk _ ⟨d, hd⟩), rfl⟩
      · exact ⟨Sum.inr (Quotient.mk _ ⟨d, hd⟩), rfl⟩
  have hφP : ∀ d, P d → P (M.φ d) := fun d h ↦ hσP _ (hαP _ h)
  have hM₁φ : M₁.φ = firstReturn M.φ P := by
    ext d; exact Subtype.ext ((M.restrict_φ_apply P hαP hσP d).trans
      (firstReturn_apply_of_mem M.φ (hφP d.1 d.2)).symm)
  have hM₂φ : M₂.φ = firstReturn M.φ (fun d ↦ ¬ P d) := by
    ext d; exact Subtype.ext ((M.restrict_φ_apply (fun d ↦ ¬ P d) hαNP hσNP d).trans
      (firstReturn_apply_of_mem M.φ (hσNP _ (hαNP d.1 d.2))).symm)
  have hV : numCycles M₁.σ + numCycles M₂.σ = numCycles M.σ := hcyc_split M.σ hσP
  have hF : numCycles M₁.φ + numCycles M₂.φ = numCycles M.φ := by
    rw [hM₁φ, hM₂φ]; exact hcyc_split M.φ hφP
  have hD : Fintype.card M₁.D + Fintype.card M₂.D = Fintype.card M.D := by
    change Fintype.card {d : M.D // P d} + Fintype.card {d : M.D // ¬ P d} = Fintype.card M.D
    rw [Fintype.card_subtype_compl, add_comm, Nat.sub_add_cancel (Fintype.card_subtype_le P)]
  have hrel_restrict : ∀ (Q : M.D → Prop) [DecidablePred Q]
      (hαQ : ∀ d, Q d → Q (M.α d)) (hσQ : ∀ d, Q d → Q (M.σ d))
      (a b : {d : M.D // Q d}),
      MapRel (M.restrict Q hαQ).α (M.restrict Q hαQ).σ a b ↔ MapRel M.α M.σ a.1 b.1 := by
    intro Q _ hαQ hσQ a b
    have hα_closed : ∀ u v, MapRel M.α M.σ u v → (Q u ↔ Q v) := fun u v h ↦ by
      induction h with
      | rel x y hxy =>
        rcases hxy with rfl | rfl
        · exact ⟨hαQ x, fun h' ↦ by simpa only [M.α_apply_α] using hαQ _ h'⟩
        · exact ⟨hσQ x, fun h' ↦ by
            obtain ⟨k, hkpos, hkp⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite M.σ)
            have hpow : ∀ n : ℕ, Q (M.σ x) → Q ((M.σ ^ n) (M.σ x)) := fun n ↦ by
              induction n with
              | zero => exact id
              | succ n' ihn =>
                intro hq; rw [pow_succ', Equiv.Perm.mul_apply]; exact hσQ _ (ihn hq)
            have h1 : (M.σ ^ (k - 1)) (M.σ x) = x := by
              rw [← Equiv.Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel hkpos, hkp]; rfl
            rw [← h1]; exact hpow (k - 1) h'⟩
      | refl => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    constructor
    · intro h
      induction h with
      | rel x y hxy =>
        rcases hxy with rfl | rfl
        · exact .rel _ _ (Or.inl rfl)
        · rw [M.restrict_σ_apply Q hαQ hσQ]; exact .rel _ _ (Or.inr rfl)
      | refl => exact .refl _
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans _ _ _ ih2
    · intro h
      have hgen : ∀ u v, MapRel M.α M.σ u v → ∀ (hu : Q u) (hv : Q v),
          MapRel (M.restrict Q hαQ).α (M.restrict Q hαQ).σ ⟨u, hu⟩ ⟨v, hv⟩ := by
        intro u v huv
        induction huv with
        | rel x y hxy =>
          intro hx hy
          rcases hxy with rfl | rfl
          · exact Relation.EqvGen.rel (⟨x, hx⟩ : {d : M.D // Q d}) ⟨M.α x, hy⟩ (Or.inl rfl)
          · refine Relation.EqvGen.rel (⟨x, hx⟩ : {d : M.D // Q d}) ⟨M.σ x, hy⟩
              (Or.inr (Subtype.ext ?_))
            exact (M.restrict_σ_apply Q hαQ hσQ ⟨x, hx⟩).symm
        | refl => intro hu _; exact .refl _
        | symm _ _ _ ih => intro hu hv; exact (ih hv hu).symm
        | trans x y z hxy _ ih1 ih2 =>
          intro hx hz
          have hy : Q y := (hα_closed x y hxy).mp hx
          exact (ih1 hx hy).trans _ _ _ (ih2 hy hz)
      exact hgen a.1 b.1 h a.2 b.2
  have hcomp₁ : numComponents M₁.α M₁.σ = 1 := by
    unfold numComponents
    have : Unique (Quotient (mapSetoid M₁.α M₁.σ)) :=
      { default := Quotient.mk _ ⟨d₀, .refl _⟩
        uniq := fun c ↦ by
          induction c using Quotient.ind with | _ a =>
          exact Quotient.sound ((hrel_restrict P hαP hσP a ⟨d₀, .refl _⟩).mpr a.2.symm) }
    exact Fintype.card_unique
  have hcomp_sum : numComponents M₁.α M₁.σ + numComponents M₂.α M₂.σ = numComponents M.α M.σ := by
    unfold numComponents
    rw [← Fintype.card_sum]
    refine Fintype.card_congr (Equiv.ofBijective
      (Sum.elim
        (Quotient.map' Subtype.val fun a b h ↦ (hrel_restrict P hαP hσP a b).mp h)
        (Quotient.map' Subtype.val fun a b h ↦
          (hrel_restrict (fun d ↦ ¬ P d) hαNP hσNP a b).mp h)) ⟨?_, ?_⟩)
    · rintro (c₁ | c₁) (c₂ | c₂) heq
      · induction c₁ using Quotient.ind with | _ a =>
        induction c₂ using Quotient.ind with | _ b =>
        exact congrArg Sum.inl (Quotient.sound ((hrel_restrict P hαP hσP a b).mpr
          (Quotient.exact heq)))
      · induction c₁ using Quotient.ind with | _ a =>
        induction c₂ using Quotient.ind with | _ b =>
        exact False.elim (b.2 (a.2.trans _ _ _ (Quotient.exact heq)))
      · induction c₁ using Quotient.ind with | _ a =>
        induction c₂ using Quotient.ind with | _ b =>
        exact False.elim (a.2 (b.2.trans _ _ _ (Quotient.exact heq).symm))
      · induction c₁ using Quotient.ind with | _ a =>
        induction c₂ using Quotient.ind with | _ b =>
        exact congrArg Sum.inr (Quotient.sound
          ((hrel_restrict (fun d ↦ ¬ P d) hαNP hσNP a b).mpr (Quotient.exact heq)))
    · intro c
      induction c using Quotient.ind with | _ d =>
      by_cases hd : P d
      · exact ⟨Sum.inl (Quotient.mk _ ⟨d, hd⟩), rfl⟩
      · exact ⟨Sum.inr (Quotient.mk _ ⟨d, hd⟩), rfl⟩
  have hineq₁ : 2 * numCycles M₁.σ + 2 * numCycles M₁.φ ≤
      Fintype.card M₁.D + 4 * numComponents M₁.α M₁.σ := euler_ineq M₁.α M₁.σ M₁.hα2 M₁.hαf
  have hineq₂ : 2 * numCycles M₂.σ + 2 * numCycles M₂.φ ≤
      Fintype.card M₂.D + 4 * numComponents M₂.α M₂.σ := euler_ineq M₂.α M₂.σ M₂.hα2 M₂.hαf
  exact ⟨hcomp₁, show 2 * numCycles M₁.σ + 2 * numCycles M₁.φ = Fintype.card M₁.D + 4 by omega⟩

end PresentedSemigroup.PlanarMap
