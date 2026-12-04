module

public import PaperLib.Computability.FormalLanguage.UnambiguousMonomials
public import PaperLib.GroupTheory.Monoid.PseudovarietiesDA
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice

/-!
# Schützenberger Decomposition for Varieties $\mathbf{DA}$ and $\mathbf{DO}$

This module proves the forward direction of the Schützenberger (1976) and Tesson--Thérien
(2002, 2005) characterizations: over a finite alphabet, every fiber of a morphism into a finite
monoid in $\mathbf{DA}$ is a finite union of unambiguous monomials, and every fiber of a morphism
into a finite monoid in $\mathbf{DO}$ is a finite union of unambiguous district group monomials,
under standard Lean axioms.

## Main results

* `PaperLib.Language.fiber_unambiguous_dgm_of_isInDO`: for any finite monoid $M \in \mathbf{DO}$,
  morphism $\varphi : \alpha^* \to M$, and element $m \in M$, the fiber $\varphi^{-1}(m)$ is a
  finite union of unambiguous district group monomial languages.
* `PaperLib.Language.fiber_unambiguous_monomial_of_isInDA`: for any finite monoid
  $M \in \mathbf{DA}$, morphism $\varphi : \alpha^* \to M$, and element $m \in M$, the fiber
  $\varphi^{-1}(m)$ is a finite union of unambiguous monomial languages.

## References

* M. P. Schützenberger, "Sur le produit de concaténation non ambigu", *Semigroup Forum* 13 (1976),
  47--75, doi:10.1007/BF02194922.
* P. Tesson and D. Thérien, "Diamonds are forever: the variety DA", in *Semigroups, Algorithms,
  Automata and Languages*, World Scientific, 2002, 475--499, doi:10.1142/9789812776884_0020.
* P. Tesson and D. Thérien, "Complete classifications for the communication complexity of regular
  languages", *Theory of Computing Systems* 38(2) (2005), 135--159,
  doi:10.1007/s00224-004-1190-z.

## Tags

Schützenberger decomposition, variety DA, variety DO, unambiguous monomial, district group monomial
-/

public section

namespace PaperLib

namespace Language

section SchutzenbergerInduction

open PaperLib.Monoid

variable {α : Type*}

/-- Right stability in a finite monoid: if `m = p * s` and `m ∈ jAbove p`, then `∃ r, p = m * r`. -/
private theorem exists_mul_right_of_jAbove {M : Type*} [Monoid M] [Finite M] {m p s : M}
    (hm : p * s = m) (hjp : m ∈ jAbove p) : ∃ r : M, m * r = p := by
  obtain ⟨ω, hω⟩ := exists_isIdempotentPower M
  obtain ⟨x, y, hxy⟩ := hjp
  have hiter : ∀ k : ℕ, x ^ k * p * (s * y) ^ k = p := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        x ^ (k + 1) * p * (s * y) ^ (k + 1)
            = x ^ k * (x * (p * s) * y) * (s * y) ^ k := by
              rw [pow_succ x k, pow_succ' (s * y) k]; simp only [mul_assoc]
        _ = x ^ k * p * (s * y) ^ k := by rw [hm, hxy]
        _ = p := ih
  refine ⟨y * (s * y) ^ (ω - 1), ?_⟩
  have hω1 : (ω - 1) + 1 = ω := by have := hω.pos; omega
  calc
    m * (y * (s * y) ^ (ω - 1)) = p * (s * y) ^ ω := by
      rw [← hm, mul_assoc p s, ← mul_assoc s y, ← pow_succ', hω1]
    _ = (x ^ ω * p * (s * y) ^ ω) * (s * y) ^ ω := by rw [hiter ω]
    _ = x ^ ω * p * (s * y) ^ (2 * ω) := by rw [mul_assoc, ← pow_add, two_mul]
    _ = x ^ ω * p * (s * y) ^ ω := by rw [hω.pow_two_mul]
    _ = p := hiter ω

/-- Left stability in a finite monoid: if `m = t * q` and `m ∈ jAbove q`, then `∃ l, l * m = q`. -/
private theorem exists_mul_left_of_jAbove {M : Type*} [Monoid M] [Finite M] {m q t : M}
    (hm : t * q = m) (hjq : m ∈ jAbove q) : ∃ l : M, l * m = q := by
  obtain ⟨ω, hω⟩ := exists_isIdempotentPower M
  obtain ⟨x, y, hxy⟩ := hjq
  have hiter : ∀ k : ℕ, (x * t) ^ k * q * y ^ k = q := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        (x * t) ^ (k + 1) * q * y ^ (k + 1)
            = (x * t) ^ k * (x * (t * q) * y) * y ^ k := by
              rw [pow_succ (x * t) k, pow_succ' y k]; simp only [mul_assoc]
        _ = (x * t) ^ k * q * y ^ k := by rw [hm, hxy]
        _ = q := ih
  refine ⟨(x * t) ^ (ω - 1) * x, ?_⟩
  have hω1 : (ω - 1) + 1 = ω := by have := hω.pos; omega
  calc
    (x * t) ^ (ω - 1) * x * m = (x * t) ^ ω * q := by
      rw [← hm, ← mul_assoc _ t q, mul_assoc _ x t, ← pow_succ, hω1]
    _ = (x * t) ^ ω * ((x * t) ^ ω * q * y ^ ω) := by rw [hiter ω]
    _ = (x * t) ^ (2 * ω) * q * y ^ ω := by simp only [← mul_assoc, ← pow_add, two_mul]
    _ = (x * t) ^ ω * q * y ^ ω := by rw [hω.pow_two_mul]
    _ = q := hiter ω

/-- Transitivity of `jAbove`: `s ∈ jAbove t → t ∈ jAbove e → s ∈ jAbove e`. -/
private theorem jAbove_trans {M : Type*} [Monoid M] {s t e : M}
    (hst : s ∈ jAbove t) (hte : t ∈ jAbove e) : s ∈ jAbove e := by
  obtain ⟨u₁, v₁, h₁⟩ := hst
  obtain ⟨u₂, v₂, h₂⟩ := hte
  exact ⟨u₂ * u₁, v₁ * v₂, by rw [← h₂, ← h₁]; simp only [mul_assoc]⟩

/-- Strict cardinality decrease on `jAbove` when `r ∈ jAbove m` and `m ∉ jAbove r`. -/
private theorem ncard_jAbove_lt {M : Type*} [Monoid M] [Finite M] {r m : M}
    (hrm : r ∈ jAbove m) (hmr : m ∉ jAbove r) :
    (jAbove r).ncard < (jAbove m).ncard :=
  Set.ncard_lt_ncard ⟨fun _ hs ↦ jAbove_trans hs hrm, fun hsub ↦ hmr (hsub (self_mem_jAbove m))⟩
    (Set.toFinite _)

/-- Unique shortest prefix entering `{p | m ∈ jAbove (φ p)}` for a word `w` with `φ w = m` and
`m ∉ jAbove 1`. -/
private theorem exists_shortest_prefix {M : Type*} [Monoid M] (φ : FreeMonoid α →* M) {m : M}
    (hm1 : m ∉ jAbove (1 : M)) :
    ∀ {w : List α}, m ∈ jAbove (φ (FreeMonoid.ofList w)) →
      ∃ u a v, w = u ++ [a] ++ v ∧ m ∉ jAbove (φ (FreeMonoid.ofList u)) ∧
        m ∈ jAbove (φ (FreeMonoid.ofList (u ++ [a])))
  | [], hw => absurd (by simpa using hw) hm1
  | a :: ws, hw => by
    by_cases ha : m ∈ jAbove (φ (FreeMonoid.ofList [a]))
    · exact ⟨[], a, ws, rfl, by simpa using hm1, by simpa using ha⟩
    · have ih : ∀ (pre suf : List α),
          m ∉ jAbove (φ (FreeMonoid.ofList pre)) →
          m ∈ jAbove (φ (FreeMonoid.ofList (pre ++ suf))) →
          ∃ u b v, pre ++ suf = u ++ [b] ++ v ∧
            m ∉ jAbove (φ (FreeMonoid.ofList u)) ∧
            m ∈ jAbove (φ (FreeMonoid.ofList (u ++ [b]))) := by
        intro pre suf hpre hsuf
        induction suf generalizing pre with
        | nil => exact absurd (by simpa using hsuf) hpre
        | cons b suf ihs =>
          by_cases hb : m ∈ jAbove (φ (FreeMonoid.ofList (pre ++ [b])))
          · exact ⟨pre, b, suf, by simp [List.append_assoc], hpre, hb⟩
          · simpa [List.append_assoc] using
              ihs (pre ++ [b]) hb (by simpa [List.append_assoc] using hsuf)
      exact ih [a] ws ha hw

private theorem shortest_prefix_unique {M : Type*} [Monoid M] (φ : FreeMonoid α →* M) {m : M}
    {u₁ u₂ v₁ v₂ : List α} {a₁ a₂ : α}
    (heq : u₁ ++ [a₁] ++ v₁ = u₂ ++ [a₂] ++ v₂)
    (hn₁ : m ∉ jAbove (φ (FreeMonoid.ofList u₁)))
    (hy₁ : m ∈ jAbove (φ (FreeMonoid.ofList (u₁ ++ [a₁]))))
    (hn₂ : m ∉ jAbove (φ (FreeMonoid.ofList u₂)))
    (hy₂ : m ∈ jAbove (φ (FreeMonoid.ofList (u₂ ++ [a₂])))) :
    u₁ = u₂ ∧ a₁ = a₂ ∧ v₁ = v₂ := by
  have mono : ∀ {p q : List α}, p <+: q → m ∈ jAbove (φ (FreeMonoid.ofList p)) →
      m ∈ jAbove (φ (FreeMonoid.ofList q)) := by
    rintro p q ⟨r, rfl⟩ hp
    refine jAbove_trans hp ⟨1, φ (FreeMonoid.ofList r), ?_⟩
    simp [FreeMonoid.ofList_append]
  rcases lt_trichotomy u₁.length u₂.length with hlt | hlen | hlt
  · have hpre : u₁ ++ [a₁] <+: u₂ := by
      have h1 : u₁ ++ [a₁] <+: u₂ ++ ([a₂] ++ v₂) := ⟨v₁, by simpa [List.append_assoc] using heq⟩
      exact List.prefix_of_prefix_length_le h1 (List.prefix_append u₂ ([a₂] ++ v₂))
        (by rw [List.length_append, List.length_singleton]; omega)
    exact absurd (mono hpre hy₁) hn₂
  · have hu : u₁ = u₂ := by
      have heq' : u₁ ++ ([a₁] ++ v₁) = u₂ ++ ([a₂] ++ v₂) := by simpa [List.append_assoc] using heq
      exact List.append_inj_left heq' hlen
    subst hu
    simp only [List.append_assoc, List.append_cancel_left_eq, List.singleton_append,
      List.cons.injEq] at heq
    exact ⟨rfl, heq.1, heq.2⟩
  · have hpre : u₂ ++ [a₂] <+: u₁ := by
      have h1 : u₂ ++ [a₂] <+: u₁ ++ ([a₁] ++ v₁) :=
        ⟨v₂, by simpa [List.append_assoc] using heq.symm⟩
      exact List.prefix_of_prefix_length_le h1 (List.prefix_append u₁ ([a₁] ++ v₁))
        (by rw [List.length_append, List.length_singleton]; omega)
    exact absurd (mono hpre hy₂) hn₁

/-- Unique shortest suffix entering `{s | m ∈ jAbove (φ s)}`. -/
private theorem exists_shortest_suffix {M : Type*} [Monoid M] (φ : FreeMonoid α →* M) {m : M}
    (hm1 : m ∉ jAbove (1 : M)) {v : List α} (hv : m ∈ jAbove (φ (FreeMonoid.ofList v))) :
    ∃ z b y, v = z ++ [b] ++ y ∧ m ∉ jAbove (φ (FreeMonoid.ofList y)) ∧
      m ∈ jAbove (φ (FreeMonoid.ofList ([b] ++ y))) := by
  let ψ : FreeMonoid α →* MulOpposite M :=
    FreeMonoid.lift fun a ↦ MulOpposite.op (φ (FreeMonoid.of a))
  have hψ : ∀ w : List α, MulOpposite.unop (ψ (FreeMonoid.ofList w)) =
      φ (FreeMonoid.ofList w.reverse) := by
    intro w
    induction w with
    | nil => simp
    | cons a w ih =>
      simp only [FreeMonoid.ofList_cons, map_mul, MulOpposite.unop_mul, ih, List.reverse_cons,
        FreeMonoid.ofList_append, FreeMonoid.ofList_nil, mul_one, ψ, FreeMonoid.lift_eval_of,
        MulOpposite.unop_op]
  have hj : ∀ w : List α,
      MulOpposite.op m ∈ jAbove (ψ (FreeMonoid.ofList w)) ↔
        m ∈ jAbove (φ (FreeMonoid.ofList w.reverse)) := by
    intro w
    constructor
    · rintro ⟨x, y, hxy⟩
      refine ⟨MulOpposite.unop y, MulOpposite.unop x, ?_⟩
      have := congrArg MulOpposite.unop hxy
      simpa [MulOpposite.unop_mul, hψ, mul_assoc] using this
    · rintro ⟨x, y, hxy⟩
      refine ⟨MulOpposite.op y, MulOpposite.op x, MulOpposite.unop_injective ?_⟩
      simpa [MulOpposite.unop_mul, hψ, mul_assoc] using hxy
  have hm1' : MulOpposite.op m ∉ jAbove (1 : MulOpposite M) := fun h0 ↦ by
    have h0' : MulOpposite.op m ∈ jAbove (ψ (FreeMonoid.ofList [])) := by simpa using h0
    exact hm1 (by simpa using (hj []).mp h0')
  have hv' : MulOpposite.op m ∈ jAbove (ψ (FreeMonoid.ofList v.reverse)) := by
    rw [hj, List.reverse_reverse]; exact hv
  obtain ⟨u, b, r, hrev, hnu, hyu⟩ := exists_shortest_prefix ψ hm1' hv'
  refine ⟨r.reverse, b, u.reverse, ?_, (hj u).not.mp hnu, ?_⟩
  · have := congrArg List.reverse hrev
    simpa [List.append_assoc] using this
  · have := (hj (u ++ [b])).mp hyu
    simpa using this

private theorem shortest_suffix_unique {M : Type*} [Monoid M] (φ : FreeMonoid α →* M) {m : M}
    {z₁ z₂ y₁ y₂ : List α} {b₁ b₂ : α}
    (heq : z₁ ++ [b₁] ++ y₁ = z₂ ++ [b₂] ++ y₂)
    (hn₁ : m ∉ jAbove (φ (FreeMonoid.ofList y₁)))
    (hy₁ : m ∈ jAbove (φ (FreeMonoid.ofList ([b₁] ++ y₁))))
    (hn₂ : m ∉ jAbove (φ (FreeMonoid.ofList y₂)))
    (hy₂ : m ∈ jAbove (φ (FreeMonoid.ofList ([b₂] ++ y₂)))) :
    z₁ = z₂ ∧ b₁ = b₂ ∧ y₁ = y₂ := by
  have mono : ∀ {p q : List α}, p <:+ q → m ∈ jAbove (φ (FreeMonoid.ofList p)) →
      m ∈ jAbove (φ (FreeMonoid.ofList q)) := by
    rintro p q ⟨l, rfl⟩ hp
    refine jAbove_trans hp ⟨φ (FreeMonoid.ofList l), 1, ?_⟩
    simp [FreeMonoid.ofList_append]
  have hrev := congrArg List.reverse heq
  simp only [List.reverse_append, List.reverse_singleton, List.append_assoc] at hrev
  rcases lt_trichotomy y₁.length y₂.length with hlt | hlen | hlt
  · have hsuf : [b₁] ++ y₁ <:+ y₂ := by
      have hp : y₁.reverse ++ [b₁] <+: y₂.reverse := by
        have hlen' : (y₁.reverse ++ [b₁]).length ≤ y₂.reverse.length := by simp; omega
        have ht := congrArg (List.take (y₁.reverse ++ [b₁]).length) hrev
        have htl : List.take (y₁.reverse ++ [b₁]).length
            (y₁.reverse ++ ([b₁] ++ z₁.reverse)) = y₁.reverse ++ [b₁] := by
          have ha : y₁.reverse ++ ([b₁] ++ z₁.reverse) = (y₁.reverse ++ [b₁]) ++ z₁.reverse := by
            simp [List.append_assoc]
          rw [ha, List.take_left' rfl]
        rw [htl, List.take_append_of_le_length hlen'] at ht
        exact ⟨y₂.reverse.drop (y₁.reverse ++ [b₁]).length,
          by simpa only [← ht] using List.take_append_drop (y₁.reverse ++ [b₁]).length y₂.reverse⟩
      obtain ⟨r, hr⟩ := hp
      exact ⟨r.reverse, by simpa [List.append_assoc] using congrArg List.reverse hr⟩
    exact absurd (mono hsuf hy₁) hn₂
  · have hy : y₁ = y₂ := List.append_inj_right' heq hlen
    subst hy
    have h1 : z₁ ++ [b₁] = z₂ ++ [b₂] := List.append_cancel_right heq
    have h2 : z₁ = z₂ ∧ [b₁] = [b₂] := ⟨List.append_inj_left h1
      (by simpa using congrArg List.length h1), List.append_inj_right' h1 rfl⟩
    exact ⟨h2.1, List.singleton_injective h2.2, rfl⟩
  · have hsuf : [b₂] ++ y₂ <:+ y₁ := by
      have hp : y₂.reverse ++ [b₂] <+: y₁.reverse := by
        have hlen' : (y₂.reverse ++ [b₂]).length ≤ y₁.reverse.length := by simp; omega
        have ht := congrArg (List.take (y₂.reverse ++ [b₂]).length) hrev.symm
        have htl : List.take (y₂.reverse ++ [b₂]).length
            (y₂.reverse ++ ([b₂] ++ z₂.reverse)) = y₂.reverse ++ [b₂] := by
          have ha : y₂.reverse ++ ([b₂] ++ z₂.reverse) = (y₂.reverse ++ [b₂]) ++ z₂.reverse := by
            simp [List.append_assoc]
          rw [ha, List.take_left' rfl]
        rw [htl, List.take_append_of_le_length hlen'] at ht
        exact ⟨y₁.reverse.drop (y₂.reverse ++ [b₂]).length,
          by simpa only [← ht] using List.take_append_drop (y₂.reverse ++ [b₂]).length y₁.reverse⟩
      obtain ⟨r, hr⟩ := hp
      exact ⟨r.reverse, by simpa [List.append_assoc] using congrArg List.reverse hr⟩
    exact absurd (mono hsuf hy₂) hn₁

/-- Maximal subgroup $H_e = \{g \in e M e \mid g^\omega = e\}$ around an idempotent `e` in a finite
monoid `M`. -/
private def LocalSubgroup {M : Type*} [Monoid M] (e : M) (ω : ℕ) : Type _ :=
  {g : M // e * g = g ∧ g * e = g ∧ g ^ ω = e}

@[implicit_reducible]
private noncomputable def mkGroupLocalSubgroup {M : Type*} [Monoid M] [Finite M] {e : M}
    {ω : ℕ} (hω : IsIdempotentPower M ω) (he : e * e = e) : Group (LocalSubgroup e ω) where
  one := ⟨e, he, he, hω.pow_of_idem he⟩
  mul a b := ⟨a.1 * b.1, by rw [← mul_assoc, a.2.1], by rw [mul_assoc, b.2.2.1],
    localGroup_mul hω he a.2.1 a.2.2.1 a.2.2.2 b.2.1 b.2.2.1 b.2.2.2⟩
  inv a :=
    have hl : e * a.1 ^ (2 * ω - 1) = a.1 ^ (2 * ω - 1) := by
      have : 2 * ω - 1 = 1 + (2 * ω - 2) := by have := hω.pos; omega
      rw [this, pow_add, pow_one, ← mul_assoc, a.2.1]
    have hr : a.1 ^ (2 * ω - 1) * e = a.1 ^ (2 * ω - 1) := by
      have : 2 * ω - 1 = (2 * ω - 2) + 1 := by have := hω.pos; omega
      rw [this, pow_add, pow_one, mul_assoc, a.2.2.1]
    ⟨a.1 ^ (2 * ω - 1), hl, hr,
      pow_idem_eq_of_mem_jAbove hω he hl hr
        ⟨a.1, 1, by rw [mul_one, (localGroup_mul_inv hω a.2.2.2).1]⟩⟩
  mul_assoc a b c := Subtype.ext (mul_assoc a.1 b.1 c.1)
  one_mul a := Subtype.ext a.2.1
  mul_one a := Subtype.ext a.2.2.1
  inv_mul_cancel a := Subtype.ext (localGroup_mul_inv hω a.2.2.2).2

/-- Shrink a finite group to `Type` so it satisfies `IsGroupLanguageOn`. -/
private theorem isGroupLanguageOn_of_group {B : Set α} {L : _root_.Language α}
    {H : Type*} [Group H] [Finite H] (μ : FreeMonoid B →* H) (P : Set H)
    (hL : L = {w : List α | ∃ u : List B, u.map Subtype.val = w ∧ μ (FreeMonoid.ofList u) ∈ P}) :
    IsGroupLanguageOn B L := by
  cases nonempty_fintype H
  let n := Fintype.card H
  let e : H ≃ Fin n := Fintype.equivFin H
  let eHom : H →* Equiv.Perm (Fin n) :=
    { toFun g := e.symm.trans ((Equiv.mulLeft g).trans e)
      map_one' := by ext x; simp
      map_mul' g₁ g₂ := by ext x; simp [Equiv.Perm.mul_apply] }
  have hinj : Function.Injective eHom := fun g₁ g₂ h ↦ by
    have := Equiv.congr_fun h (e 1)
    simpa [eHom] using this
  refine ⟨Equiv.Perm (Fin n), inferInstance, inferInstance, eHom.comp μ, eHom '' P, ?_⟩
  rw [hL]
  ext w
  simp only [MonoidHom.comp_apply, hinj.mem_set_image]

/-- In a finite monoid `M ∈ DO`, for fixed `m, p, q : M` with `m ∈ jAbove p`, `m ∈ jAbove q`,
and `B_m = {c : α | φ c ∈ jAbove m}`, the middle language
`K = {z ∈ B_m^* | p * φ z * q = m}` is a group language on `B_m`. -/
private theorem middle_isGroupLanguageOn_of_isInDO {M : Type*} [Monoid M] [Finite M]
    (hDO : IsInDO M) (φ : FreeMonoid α →* M) (m p q : M)
    (hjp : m ∈ jAbove p) (hjq : m ∈ jAbove q) :
    IsGroupLanguageOn {c : α | φ (FreeMonoid.of c) ∈ jAbove m}
      {z : List α | p * φ (FreeMonoid.ofList z) * q = m} := by
  let B : Set α := {c : α | φ (FreeMonoid.of c) ∈ jAbove m}
  let K : _root_.Language α := {z : List α | p * φ (FreeMonoid.ofList z) * q = m}
  by_cases hne : K.Nonempty
  · obtain ⟨z₀, hz₀⟩ := hne
    change p * φ (FreeMonoid.ofList z₀) * q = m at hz₀
    obtain ⟨α_r, hα⟩ := exists_mul_right_of_jAbove (s := φ (FreeMonoid.ofList z₀) * q)
      (by simpa [mul_assoc] using hz₀) hjp
    obtain ⟨β_l, hβ⟩ := exists_mul_left_of_jAbove (t := p * φ (FreeMonoid.ofList z₀)) hz₀ hjq
    let s₀ := φ (FreeMonoid.ofList z₀)
    let k : M := α_r * s₀ * β_l
    have hmkm : m * k * m = m := by
      calc
        m * (α_r * s₀ * β_l) * m = (m * α_r) * s₀ * (β_l * m) := by simp only [mul_assoc]
        _ = p * s₀ * q := by rw [hα, hβ]
        _ = m := hz₀
    let k_p : M := s₀ * q * k
    have hpkp : p * k_p * p = p := by
      calc
        p * (s₀ * q * k) * p = ((p * s₀ * q) * k * m) * α_r := by
          rw [← hα]; simp only [mul_assoc]
        _ = m * α_r := by rw [hz₀, hmkm]
        _ = p := hα
    let e_p : M := k_p * p
    have hep : e_p * e_p = e_p := by
      calc
        k_p * p * (k_p * p) = k_p * (p * k_p * p) := by simp only [mul_assoc]
        _ = e_p := by rw [hpkp]
    have hpep : p * e_p = p := by simpa only [e_p, mul_assoc] using hpkp
    have hj_ep : jAbove e_p = jAbove m := by
      ext s
      constructor
      · intro hs
        exact jAbove_trans hs ⟨p, s₀ * q, by
          calc
            p * e_p * (s₀ * q) = p * s₀ * q := by rw [hpep, mul_assoc]
            _ = m := hz₀⟩
      · intro hs
        exact jAbove_trans hs ⟨k_p, α_r, by rw [mul_assoc, hα]⟩
    let k_q : M := k * (p * s₀)
    have hqkq : q * k_q * q = q := by
      calc
        q * (k * (p * s₀)) * q = β_l * (m * k * (p * s₀ * q)) := by
          rw [← hβ]; simp only [mul_assoc]
        _ = β_l * m := by rw [hz₀, hmkm]
        _ = q := hβ
    let f_q : M := q * k_q
    have hfq : f_q * f_q = f_q := by
      calc
        q * k_q * (q * k_q) = (q * k_q * q) * k_q := by simp only [mul_assoc]
        _ = f_q := by rw [hqkq]
    have hfqq : f_q * q = q := hqkq
    have hj_fq : jAbove f_q = jAbove m := by
      ext s
      constructor
      · intro hs
        exact jAbove_trans hs ⟨p * s₀, q, by rw [mul_assoc, hfqq, hz₀]⟩
      · intro hs
        exact jAbove_trans hs ⟨β_l, k_q, by rw [hβ]⟩
    have hfq_in_ep : f_q ∈ jAbove e_p := by rw [hj_ep, ← hj_fq]; exact self_mem_jAbove f_q
    have hep_in_fq : e_p ∈ jAbove f_q := by rw [hj_fq, ← hj_ep]; exact self_mem_jAbove e_p
    have hefe : e_p * f_q * e_p = e_p := hDO.idem_sandwich_idem hep hfq hfq_in_ep
    have hfef : f_q * e_p * f_q = f_q := hDO.idem_sandwich_idem hfq hep hep_in_fq
    obtain ⟨ω, hω⟩ := exists_isIdempotentPower M
    let _ : Group (LocalSubgroup e_p ω) := mkGroupLocalSubgroup hω hep
    have : Finite (LocalSubgroup e_p ω) := Subtype.finite
    let toH : B → LocalSubgroup e_p ω := fun c ↦
      have hc : φ (FreeMonoid.of c.1) ∈ jAbove e_p := hj_ep.symm ▸ c.2
      have hl : e_p * (e_p * φ (FreeMonoid.of c.1) * e_p) = e_p * φ (FreeMonoid.of c.1) * e_p := by
        rw [← mul_assoc e_p (e_p * _), ← mul_assoc e_p e_p, hep]
      have hr : (e_p * φ (FreeMonoid.of c.1) * e_p) * e_p = e_p * φ (FreeMonoid.of c.1) * e_p := by
        rw [mul_assoc, hep]
      ⟨e_p * φ (FreeMonoid.of c.1) * e_p, hl, hr,
        pow_idem_eq_of_mem_jAbove hω hep hl hr (hDO.isInDS.sandwich_mem_jAbove hep hc)⟩
    let μ : FreeMonoid B →* LocalSubgroup e_p ω := FreeMonoid.lift toH
    have hμ_val : ∀ u : List B,
        φ (FreeMonoid.ofList (u.map Subtype.val)) ∈ jAbove e_p ∧
          (μ (FreeMonoid.ofList u)).1 = e_p * φ (FreeMonoid.ofList (u.map Subtype.val)) * e_p := by
      intro u
      induction u with
      | nil =>
        simp only [List.map_nil, FreeMonoid.ofList_nil, map_one, mul_one]
        exact ⟨one_mem_jAbove hep, hep.symm⟩
      | cons c u ih =>
        have hc : φ (FreeMonoid.of c.1) ∈ jAbove e_p := hj_ep.symm ▸ c.2
        refine ⟨by
          simp only [List.map_cons, FreeMonoid.ofList_cons, map_mul]
          exact hDO.isInDS.jAbove_mul hep hc ih.1, ?_⟩
        simp only [List.map_cons, FreeMonoid.ofList_cons, map_mul]
        change (toH c).1 * (μ (FreeMonoid.ofList u)).1 = _
        rw [ih.2]
        exact (hDO.sandwich_mul hep hc ih.1).symm
    have hpsq : ∀ s ∈ jAbove e_p, p * s * q = p * (e_p * s * e_p) * q := by
      intro s hs
      have hsf : e_p * (s * f_q) * e_p = e_p * s * e_p := by
        rw [hDO.sandwich_mul hep hs hfq_in_ep, hefe, mul_assoc, hep]
      calc
        p * s * q = (p * e_p) * s * ((f_q * e_p * f_q) * q) := by rw [hpep, hfef, hfqq]
        _ = p * (e_p * (s * f_q) * e_p) * (f_q * q) := by simp only [mul_assoc]
        _ = p * (e_p * s * e_p) * q := by rw [hsf, hfqq]
    refine isGroupLanguageOn_of_group μ {g | p * g.1 * q = m} ?_
    ext z
    change p * φ (FreeMonoid.ofList z) * q = m ↔
      ∃ u : List B, u.map Subtype.val = z ∧ p * (μ (FreeMonoid.ofList u)).1 * q = m
    constructor
    · intro hz
      have hzB : z ∈ subalphabetStar B := by
        intro c hc
        obtain ⟨l, r, rfl⟩ := List.append_of_mem hc
        exact ⟨p * φ (FreeMonoid.ofList l), φ (FreeMonoid.ofList r) * q,
          by simpa [FreeMonoid.ofList_append, FreeMonoid.ofList_cons, mul_assoc] using hz⟩
      refine ⟨liftSubalphabet z hzB, map_val_liftSubalphabet z hzB, ?_⟩
      obtain ⟨hjz, hval⟩ := hμ_val (liftSubalphabet z hzB)
      rw [map_val_liftSubalphabet] at hjz hval
      rw [hval, ← hpsq _ hjz, hz]
    · rintro ⟨u, rfl, hu⟩
      obtain ⟨hjz, hval⟩ := hμ_val u
      rw [hpsq _ hjz, ← hval, hu]
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨PUnit.{1}, inferInstance, inferInstance, 1, ∅, ?_⟩
    rw [hne]
    ext z
    simp

/-- In a finite monoid `M ∈ DA`, the nonempty middle language `{z | p * φ z * q = m}` equals
`subalphabetStar B_m` identically. -/
private theorem middle_eq_subalphabetStar_of_isInDA {M : Type*} [Monoid M] [Finite M]
    (hDA : IsInDA M) (φ : FreeMonoid α →* M) (m p q : M)
    (hjp : m ∈ jAbove p) (hjq : m ∈ jAbove q) {z₀ : List α}
    (hz₀ : p * φ (FreeMonoid.ofList z₀) * q = m) :
    {z : List α | p * φ (FreeMonoid.ofList z) * q = m} =
      subalphabetStar {c : α | φ (FreeMonoid.of c) ∈ jAbove m} := by
  let B : Set α := {c : α | φ (FreeMonoid.of c) ∈ jAbove m}
  obtain ⟨α_r, hα⟩ := exists_mul_right_of_jAbove (s := φ (FreeMonoid.ofList z₀) * q)
    (by simpa [mul_assoc] using hz₀) hjp
  obtain ⟨β_l, hβ⟩ := exists_mul_left_of_jAbove (t := p * φ (FreeMonoid.ofList z₀)) hz₀ hjq
  let s₀ := φ (FreeMonoid.ofList z₀)
  let k : M := α_r * s₀ * β_l
  have hmkm : m * k * m = m := by
    calc
      m * (α_r * s₀ * β_l) * m = (m * α_r) * s₀ * (β_l * m) := by simp only [mul_assoc]
      _ = m := by rw [hα, hβ, hz₀]
  let k_p : M := s₀ * q * k
  have hpkp : p * k_p * p = p := by
    calc
      p * (s₀ * q * k) * p = ((p * s₀ * q) * k * m) * α_r := by
        rw [← hα]; simp only [mul_assoc]
      _ = p := by rw [hz₀, hmkm, hα]
  let e_p : M := k_p * p
  have hep : e_p * e_p = e_p := by
    calc
      k_p * p * (k_p * p) = k_p * (p * k_p * p) := by simp only [mul_assoc]
      _ = e_p := by rw [hpkp]
  have hpep : p * e_p = p := by simpa only [e_p, mul_assoc] using hpkp
  have hj_ep : jAbove e_p = jAbove m := by
    ext s
    exact ⟨fun hs ↦ jAbove_trans hs ⟨p, s₀ * q,
        by rw [← mul_assoc, hpep]; simpa [s₀, mul_assoc] using hz₀⟩,
      fun hs ↦ jAbove_trans hs ⟨k_p, α_r, by rw [mul_assoc, hα]⟩⟩
  let k_q : M := k * (p * s₀)
  have hqkq : q * k_q * q = q := by
    calc
      q * (k * (p * s₀)) * q = β_l * (m * k * (p * s₀ * q)) := by
        rw [← hβ]; simp only [mul_assoc]
      _ = q := by rw [hz₀, hmkm, hβ]
  let f_q : M := q * k_q
  have hfq : f_q * f_q = f_q := by
    calc
      q * k_q * (q * k_q) = (q * k_q * q) * k_q := by simp only [mul_assoc]
      _ = f_q := by rw [hqkq]
  have hfqq : f_q * q = q := hqkq
  have hfq_in_ep : f_q ∈ jAbove e_p := by
    rw [hj_ep]; exact ⟨p * s₀, q, by rw [mul_assoc, hfqq, hz₀]⟩
  have hep_in_fq : e_p ∈ jAbove f_q :=
    jAbove_trans (t := m) ⟨p, s₀ * q, by rw [← mul_assoc, hpep]; simpa [s₀, mul_assoc] using hz₀⟩
      ⟨β_l, k_q, by rw [hβ]⟩
  have hefe : e_p * f_q * e_p = e_p := hDA.idem_sandwich hep hfq_in_ep
  have hfef : f_q * e_p * f_q = f_q := hDA.idem_sandwich hfq hep_in_fq
  have hconst : ∀ z ∈ subalphabetStar B, p * φ (FreeMonoid.ofList z) * q = p * q := by
    intro z hz
    have hsan : e_p * φ (FreeMonoid.ofList z) * e_p = e_p := by
      induction z with
      | nil => simp [hep]
      | cons c z ih =>
        have hc : e_p * φ (FreeMonoid.of c) * e_p = e_p :=
          hDA.idem_sandwich hep (hj_ep.symm ▸ (cons_mem_subalphabetStar_iff.mp hz).1)
        simp only [FreeMonoid.ofList_cons, map_mul]
        exact hDA.idem_sandwich_mul hep hc (ih (cons_mem_subalphabetStar_iff.mp hz).2)
    have hsf : e_p * (φ (FreeMonoid.ofList z) * f_q) * e_p = e_p :=
      hDA.idem_sandwich_mul hep hsan hefe
    calc
      p * φ (FreeMonoid.ofList z) * q
          = (p * e_p) * φ (FreeMonoid.ofList z) * ((f_q * e_p * f_q) * q) := by
            rw [hpep, hfef, hfqq]
      _ = p * (e_p * (φ (FreeMonoid.ofList z) * f_q) * e_p) * (f_q * q) := by
            simp only [mul_assoc]
      _ = p * q := by rw [hsf, hpep, hfqq]
  have hz₀B : z₀ ∈ subalphabetStar B := by
    intro c hc
    obtain ⟨l, r, rfl⟩ := List.append_of_mem hc
    exact ⟨p * φ (FreeMonoid.ofList l), φ (FreeMonoid.ofList r) * q,
      by simpa [FreeMonoid.ofList_append, FreeMonoid.ofList_cons, mul_assoc] using hz₀⟩
  have hpq : p * q = m := (hconst z₀ hz₀B).symm.trans hz₀
  ext z
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun hz c hc ↦ ?_, fun hz ↦ (hconst z hz).trans hpq⟩
  obtain ⟨l, r, rfl⟩ := List.append_of_mem hc
  exact ⟨p * φ (FreeMonoid.ofList l), φ (FreeMonoid.ofList r) * q,
    by simpa [FreeMonoid.ofList_append, FreeMonoid.ofList_cons, mul_assoc] using hz⟩

/-- Schützenberger decomposition for `DO`: over a finite alphabet `α`, every fiber
`{w | φ (ofList w) = m}` of a morphism into a finite monoid `M ∈ DO` is a finite union of
unambiguous district group monomials. -/
theorem fiber_unambiguous_dgm_of_isInDO [Finite α] {M : Type*} [Monoid M] [Finite M]
    (hDO : IsInDO M) (φ : FreeMonoid α →* M) :
    ∀ m : M, ∃ S : Set (DistrictGroupMonomial α), S.Finite ∧
      (∀ D ∈ S, D.IsUnambiguous) ∧
      {w : List α | φ (FreeMonoid.ofList w) = m} = ⋃ D ∈ S, D.language := by
  intro m
  generalize hk : (jAbove m).ncard = k
  induction k using Nat.strong_induction_on generalizing m with
  | ind k ih =>
    let L_of (x : M) : _root_.Language α := {w : List α | φ (FreeMonoid.ofList w) = x}
    by_cases hm1 : m ∈ jAbove (1 : M)
    · obtain ⟨ω, hω⟩ := exists_isIdempotentPower M
      let _ : Group (LocalSubgroup (1 : M) ω) := mkGroupLocalSubgroup hω (one_mul 1)
      have : Finite (LocalSubgroup (1 : M) ω) := Subtype.finite
      let B₁ : Set α := {c : α | φ (FreeMonoid.of c) ∈ jAbove (1 : M)}
      let μ₁ : FreeMonoid B₁ →* LocalSubgroup (1 : M) ω :=
        FreeMonoid.lift fun c ↦ ⟨φ (FreeMonoid.of c.1), one_mul _, mul_one _,
          pow_idem_eq_of_mem_jAbove hω (one_mul 1) (one_mul _) (mul_one _) c.2⟩
      have hμ₁ : ∀ u : List B₁, (μ₁ (FreeMonoid.ofList u)).1 =
          φ (FreeMonoid.ofList (u.map Subtype.val)) := by
        intro u
        induction u with
        | nil => simp only [List.map_nil, FreeMonoid.ofList_nil, map_one]; rfl
        | cons c u ihu =>
          simp only [List.map_cons, FreeMonoid.ofList_cons, map_mul]
          exact congrArg (φ (FreeMonoid.of c.1) * ·) ihu
      have hm_grp : IsGroupLanguageOn B₁ (L_of m) := by
        refine isGroupLanguageOn_of_group μ₁ {g | g.1 = m} ?_
        ext w
        simp only [L_of, Set.mem_ofPred_eq]
        constructor
        · intro hw
          have hwB : w ∈ subalphabetStar B₁ := by
            intro c hc
            obtain ⟨l, r, rfl⟩ := List.append_of_mem hc
            refine jAbove_trans ?_ hm1
            exact ⟨φ (FreeMonoid.ofList l), φ (FreeMonoid.ofList r),
              by change φ (FreeMonoid.ofList (l ++ c :: r)) = m at hw
                 simpa [FreeMonoid.ofList_append, FreeMonoid.ofList_cons, mul_assoc] using hw⟩
          exact ⟨liftSubalphabet w hwB, map_val_liftSubalphabet w hwB,
            (hμ₁ _).trans (by rw [map_val_liftSubalphabet]; exact hw)⟩
        · rintro ⟨u, rfl, hu⟩
          exact (hμ₁ u).symm.trans hu
      let D₀ := DistrictGroupMonomial.single B₁ (L_of m) hm_grp
      exact ⟨{D₀}, Set.finite_singleton D₀,
        fun _ hD ↦ (Set.mem_singleton_iff.mp hD) ▸ DistrictGroupMonomial.single_isUnambiguous _ _ _,
        Set.Subset.antisymm
          (fun w hw ↦ Set.mem_biUnion rfl (by simp only [D₀,
            DistrictGroupMonomial.single_language]; exact hw))
          (fun w hw ↦ by
            obtain ⟨_, rfl, hw'⟩ := Set.mem_iUnion₂.mp hw
            simpa only [D₀, DistrictGroupMonomial.single_language] using hw')⟩
    · let Sub : Set M := {x : M | x ∈ jAbove m ∧ m ∉ jAbove x}
      have ih_sub : ∀ x ∈ Sub, ∃ S : Set (DistrictGroupMonomial α), S.Finite ∧
          (∀ D ∈ S, D.IsUnambiguous) ∧ L_of x = ⋃ D ∈ S, D.language := fun x hx ↦
        ih (jAbove x).ncard (hk ▸ ncard_jAbove_lt hx.1 hx.2) x rfl
      choose Sx hSx_fin hSx_unamb hSx_eq using fun x : Sub ↦ ih_sub x.1 x.2
      let T₁ := {t : Sub × α × Sub //
        m ∈ jAbove (t.1.1 * φ (FreeMonoid.of t.2.1)) ∧
          t.1.1 * φ (FreeMonoid.of t.2.1) * t.2.2.1 = m}
      have : Finite Sub := Subtype.finite
      have : Finite T₁ := Subtype.finite
      let S₁ : Set (DistrictGroupMonomial α) :=
        ⋃ t : T₁, (fun p : DistrictGroupMonomial α × DistrictGroupMonomial α ↦
          p.1.concatPivot t.1.2.1 p.2) '' (Sx t.1.1 ×ˢ Sx t.1.2.2)
      have hS₁_fin : S₁.Finite :=
        Set.finite_iUnion fun t ↦ ((hSx_fin t.1.1).prod (hSx_fin t.1.2.2)).image _
      have hS₁_unamb : ∀ D ∈ S₁, D.IsUnambiguous := by
        intro D hD
        obtain ⟨t, ⟨D₁, D₂⟩, ⟨hD₁, hD₂⟩, rfl⟩ := Set.mem_iUnion.mp hD
        refine DistrictGroupMonomial.concatPivot_isUnambiguous
          (hSx_unamb t.1.1 D₁ hD₁) (hSx_unamb t.1.2.2 D₂ hD₂) ?_
        intro u v u' v' hu hv hu' hv' heq
        have huL : φ (FreeMonoid.ofList u) = t.1.1.1 := by
          have : u ∈ L_of t.1.1.1 := by rw [hSx_eq t.1.1]; exact Set.mem_biUnion hD₁ hu
          exact this
        have hu'L : φ (FreeMonoid.ofList u') = t.1.1.1 := by
          have : u' ∈ L_of t.1.1.1 := by rw [hSx_eq t.1.1]; exact Set.mem_biUnion hD₁ hu'
          exact this
        have hja : ∀ x : List α, φ (FreeMonoid.ofList x) = t.1.1.1 →
            m ∈ jAbove (φ (FreeMonoid.ofList (x ++ [t.1.2.1]))) := fun x hx ↦ by
          simpa [FreeMonoid.ofList_append, hx] using t.2.1
        obtain ⟨rfl, -, rfl⟩ := shortest_prefix_unique φ heq
          (huL ▸ t.1.1.2.2) (hja u huL) (hu'L ▸ t.1.1.2.2) (hja u' hu'L)
        exact ⟨rfl, rfl⟩
      let B_m : Set α := {c : α | φ (FreeMonoid.of c) ∈ jAbove m}
      let T₂ := {t : Sub × α × α × Sub //
        m ∈ jAbove (t.1.1 * φ (FreeMonoid.of t.2.1)) ∧
          m ∈ jAbove (φ (FreeMonoid.of t.2.2.1) * t.2.2.2.1)}
      have : Finite T₂ := Subtype.finite
      let midLang (t : T₂) : _root_.Language α :=
        {z : List α | (t.1.1.1 * φ (FreeMonoid.of t.1.2.1)) * φ (FreeMonoid.ofList z) *
          (φ (FreeMonoid.of t.1.2.2.1) * t.1.2.2.2.1) = m}
      let midD (t : T₂) : DistrictGroupMonomial α :=
        DistrictGroupMonomial.single B_m (midLang t)
          (middle_isGroupLanguageOn_of_isInDO hDO φ m
            (t.1.1.1 * φ (FreeMonoid.of t.1.2.1)) (φ (FreeMonoid.of t.1.2.2.1) * t.1.2.2.2.1)
            t.2.1 t.2.2)
      let build₂ (t : T₂) (D₁ D₂ : DistrictGroupMonomial α) : DistrictGroupMonomial α :=
        D₁.concatPivot t.1.2.1 ((midD t).concatPivot t.1.2.2.1 D₂)
      let S₂ : Set (DistrictGroupMonomial α) :=
        ⋃ t : T₂, (fun p : DistrictGroupMonomial α × DistrictGroupMonomial α ↦
          build₂ t p.1 p.2) '' (Sx t.1.1 ×ˢ Sx t.1.2.2.2)
      have hS₂_fin : S₂.Finite :=
        Set.finite_iUnion fun t ↦ ((hSx_fin t.1.1).prod (hSx_fin t.1.2.2.2)).image _
      have hS₂_unamb : ∀ D ∈ S₂, D.IsUnambiguous := by
        intro D hD
        obtain ⟨t, ⟨D₁, D₂⟩, ⟨hD₁, hD₂⟩, rfl⟩ := Set.mem_iUnion.mp hD
        have hright : ((midD t).concatPivot t.1.2.2.1 D₂).IsUnambiguous := by
          refine DistrictGroupMonomial.concatPivot_isUnambiguous
            (DistrictGroupMonomial.single_isUnambiguous _ _ _)
            (hSx_unamb t.1.2.2.2 D₂ hD₂) ?_
          intro z y z' y' _ hy _ hy' heq
          have hyL : φ (FreeMonoid.ofList y) = t.1.2.2.2.1 := by
            have : y ∈ L_of t.1.2.2.2.1 := by rw [hSx_eq t.1.2.2.2]; exact Set.mem_biUnion hD₂ hy
            exact this
          have hy'L : φ (FreeMonoid.ofList y') = t.1.2.2.2.1 := by
            have : y' ∈ L_of t.1.2.2.2.1 := by rw [hSx_eq t.1.2.2.2]; exact Set.mem_biUnion hD₂ hy'
            exact this
          have hjb : ∀ x : List α, φ (FreeMonoid.ofList x) = t.1.2.2.2.1 →
              m ∈ jAbove (φ (FreeMonoid.ofList ([t.1.2.2.1] ++ x))) := fun x hx ↦ by
            simpa [FreeMonoid.ofList_cons, hx] using t.2.2
          obtain ⟨rfl, -, rfl⟩ := shortest_suffix_unique φ heq
            (hyL ▸ t.1.2.2.2.2.2) (hjb y hyL) (hy'L ▸ t.1.2.2.2.2.2) (hjb y' hy'L)
          exact ⟨rfl, rfl⟩
        refine DistrictGroupMonomial.concatPivot_isUnambiguous
          (hSx_unamb t.1.1 D₁ hD₁) hright ?_
        intro u v u' v' hu _ hu' _ heq
        have huL : φ (FreeMonoid.ofList u) = t.1.1.1 := by
          have : u ∈ L_of t.1.1.1 := by rw [hSx_eq t.1.1]; exact Set.mem_biUnion hD₁ hu
          exact this
        have hu'L : φ (FreeMonoid.ofList u') = t.1.1.1 := by
          have : u' ∈ L_of t.1.1.1 := by rw [hSx_eq t.1.1]; exact Set.mem_biUnion hD₁ hu'
          exact this
        have hja : ∀ x : List α, φ (FreeMonoid.ofList x) = t.1.1.1 →
            m ∈ jAbove (φ (FreeMonoid.ofList (x ++ [t.1.2.1]))) := fun x hx ↦ by
          simpa [FreeMonoid.ofList_append, hx] using t.2.1
        obtain ⟨rfl, -, rfl⟩ := shortest_prefix_unique φ heq
          (huL ▸ t.1.1.2.2) (hja u huL) (hu'L ▸ t.1.1.2.2) (hja u' hu'L)
        exact ⟨rfl, rfl⟩
      refine ⟨S₁ ∪ S₂, hS₁_fin.union hS₂_fin,
        fun D hD ↦ hD.elim (hS₁_unamb D) (hS₂_unamb D), ?_⟩
      ext w
      constructor
      · intro hw
        change φ (FreeMonoid.ofList w) = m at hw
        obtain ⟨u, a, v, rfl, hnu, hyu⟩ :=
          exists_shortest_prefix φ hm1 (by rw [hw]; exact self_mem_jAbove m)
        have hu_in : φ (FreeMonoid.ofList u) ∈ jAbove m :=
          ⟨1, φ (FreeMonoid.ofList ([a] ++ v)), by simpa [FreeMonoid.ofList_append,
            mul_assoc] using hw⟩
        let rSub : Sub := ⟨φ (FreeMonoid.ofList u), hu_in, hnu⟩
        have hD₁_ex : ∃ D₁ ∈ Sx rSub, u ∈ D₁.language := by
          have : u ∈ L_of rSub.1 := rfl
          rw [hSx_eq rSub] at this
          exact let ⟨i, hi, h⟩ := Set.mem_iUnion₂.mp this; ⟨i, hi, h⟩
        obtain ⟨D₁, hD₁, huD₁⟩ := hD₁_ex
        by_cases hjv : m ∈ jAbove (φ (FreeMonoid.ofList v))
        · obtain ⟨z, b, y, rfl, hny, hyy⟩ := exists_shortest_suffix φ hm1 hjv
          have hy_in : φ (FreeMonoid.ofList y) ∈ jAbove m :=
            ⟨φ (FreeMonoid.ofList (u ++ [a] ++ z ++ [b])), 1,
              by simpa [FreeMonoid.ofList_append, mul_assoc] using hw⟩
          let lSub : Sub := ⟨φ (FreeMonoid.ofList y), hy_in, hny⟩
          have hD₂_ex : ∃ D₂ ∈ Sx lSub, y ∈ D₂.language := by
            have : y ∈ L_of lSub.1 := rfl
            rw [hSx_eq lSub] at this
            exact let ⟨i, hi, h⟩ := Set.mem_iUnion₂.mp this; ⟨i, hi, h⟩
          obtain ⟨D₂, hD₂, hyD₂⟩ := hD₂_ex
          let t : T₂ := ⟨(rSub, a, b, lSub),
            by simpa [rSub, FreeMonoid.ofList_append] using hyu,
            by simpa [lSub, FreeMonoid.ofList_cons] using hyy⟩
          refine Set.mem_biUnion (Or.inr (Set.mem_iUnion.mpr ⟨t, (D₁, D₂), ⟨hD₁, hD₂⟩, rfl⟩)) ?_
          simp only [build₂, DistrictGroupMonomial.concatPivot_language]
          have hz_mid : z ∈ (midD t).language := by
            simp only [midD, DistrictGroupMonomial.single_language]
            change (rSub.1 * φ (FreeMonoid.of a)) * φ (FreeMonoid.ofList z) *
              (φ (FreeMonoid.of b) * lSub.1) = m
            simpa [rSub, lSub, FreeMonoid.ofList_append, mul_assoc] using hw
          refine ⟨u ++ [a], ⟨u, huD₁, [a], rfl, rfl⟩, z ++ [b] ++ y,
            ⟨z ++ [b], ⟨z, hz_mid, [b], rfl, rfl⟩, y, hyD₂, rfl⟩, ?_⟩
          simp [List.append_assoc]
        · have hv_in : φ (FreeMonoid.ofList v) ∈ jAbove m :=
            ⟨φ (FreeMonoid.ofList (u ++ [a])), 1,
              by simpa [FreeMonoid.ofList_append, mul_assoc] using hw⟩
          let lSub : Sub := ⟨φ (FreeMonoid.ofList v), hv_in, hjv⟩
          have hD₂_ex : ∃ D₂ ∈ Sx lSub, v ∈ D₂.language := by
            have : v ∈ L_of lSub.1 := rfl
            rw [hSx_eq lSub] at this
            exact let ⟨i, hi, h⟩ := Set.mem_iUnion₂.mp this; ⟨i, hi, h⟩
          obtain ⟨D₂, hD₂, hvD₂⟩ := hD₂_ex
          let t : T₁ := ⟨(rSub, a, lSub),
            by simpa [rSub, FreeMonoid.ofList_append] using hyu,
            by simpa [rSub, lSub, FreeMonoid.ofList_append, mul_assoc] using hw⟩
          refine Set.mem_biUnion (Or.inl (Set.mem_iUnion.mpr ⟨t, (D₁, D₂), ⟨hD₁, hD₂⟩, rfl⟩)) ?_
          rw [DistrictGroupMonomial.concatPivot_language]
          exact ⟨u ++ [a], ⟨u, huD₁, [a], rfl, rfl⟩, v, hvD₂, rfl⟩
      · intro hw
        obtain ⟨D, hD | hD, hwD⟩ := Set.mem_iUnion₂.mp hw
        · obtain ⟨t, ⟨D₁, D₂⟩, ⟨hD₁, hD₂⟩, rfl⟩ := Set.mem_iUnion.mp hD
          rw [DistrictGroupMonomial.concatPivot_language] at hwD
          obtain ⟨_, ⟨u, hu, a', ha', rfl⟩, v, hv, rfl⟩ := hwD
          have : a' = [t.1.2.1] := ha'; subst this
          have huL : φ (FreeMonoid.ofList u) = t.1.1.1 := by
            have : u ∈ L_of t.1.1.1 := by rw [hSx_eq t.1.1]; exact Set.mem_biUnion hD₁ hu
            exact this
          have hvL : φ (FreeMonoid.ofList v) = t.1.2.2.1 := by
            have : v ∈ L_of t.1.2.2.1 := by rw [hSx_eq t.1.2.2]; exact Set.mem_biUnion hD₂ hv
            exact this
          change φ (FreeMonoid.ofList (u ++ [t.1.2.1] ++ v)) = m
          simpa [FreeMonoid.ofList_append, huL, hvL, mul_assoc] using t.2.2
        · obtain ⟨t, ⟨D₁, D₂⟩, ⟨hD₁, hD₂⟩, rfl⟩ := Set.mem_iUnion.mp hD
          simp only [build₂, DistrictGroupMonomial.concatPivot_language] at hwD
          obtain ⟨_, ⟨u, hu, a', ha', rfl⟩, _, ⟨_, ⟨z, hz, b', hb', rfl⟩, y, hy, rfl⟩, rfl⟩ := hwD
          have : a' = [t.1.2.1] := ha'; subst this
          have : b' = [t.1.2.2.1] := hb'; subst this
          have hz' : (t.1.1.1 * φ (FreeMonoid.of t.1.2.1)) * φ (FreeMonoid.ofList z) *
              (φ (FreeMonoid.of t.1.2.2.1) * t.1.2.2.2.1) = m := by
            simp only [midD, DistrictGroupMonomial.single_language] at hz
            exact hz
          have huL : φ (FreeMonoid.ofList u) = t.1.1.1 := by
            have : u ∈ L_of t.1.1.1 := by rw [hSx_eq t.1.1]; exact Set.mem_biUnion hD₁ hu
            exact this
          have hyL : φ (FreeMonoid.ofList y) = t.1.2.2.2.1 := by
            have : y ∈ L_of t.1.2.2.2.1 := by rw [hSx_eq t.1.2.2.2]; exact Set.mem_biUnion hD₂ hy
            exact this
          change φ (FreeMonoid.ofList (u ++ [t.1.2.1] ++ (z ++ [t.1.2.2.1] ++ y))) = m
          simpa [FreeMonoid.ofList_append, huL, hyL, mul_assoc] using hz'

/-- Schützenberger decomposition for `DA`: over a finite alphabet `α`, every fiber
`{w | φ (ofList w) = m}` of a finite monoid `M ∈ DA` is a finite union of unambiguous monomials. -/
theorem fiber_unambiguous_monomial_of_isInDA [Finite α] {M : Type*} [Monoid M] [Finite M]
    (hDA : IsInDA M) (φ : FreeMonoid α →* M) :
    ∀ m : M, ∃ S : Set (Monomial α), S.Finite ∧
      (∀ K ∈ S, K.IsUnambiguous) ∧
      {w : List α | φ (FreeMonoid.ofList w) = m} = ⋃ K ∈ S, K.language := by
  intro m
  generalize hk : (jAbove m).ncard = k
  induction k using Nat.strong_induction_on generalizing m with
  | ind k ih =>
    let L_of (x : M) : _root_.Language α := {w : List α | φ (FreeMonoid.ofList w) = x}
    by_cases hm1 : m ∈ jAbove (1 : M)
    · obtain ⟨ω, hω, hap⟩ := hDA.isAperiodicMonoid
      have hunit_eq_one : ∀ x : M, x ∈ jAbove (1 : M) → x = 1 := fun x hx ↦ by
        have hxω : x ^ ω = 1 :=
          pow_idem_eq_of_mem_jAbove hω (one_mul 1) (one_mul x) (mul_one x) hx
        calc
          x = 1 * x := (one_mul x).symm
          _ = x ^ (ω + 1) := by rw [pow_succ, hxω]
          _ = x ^ ω := hap x
          _ = 1 := hxω
      have hm_eq : m = 1 := hunit_eq_one m hm1
      subst hm_eq
      let B₁ : Set α := {c : α | φ (FreeMonoid.of c) = 1}
      have hL1 : L_of 1 = subalphabetStar B₁ := by
        ext w
        constructor
        · intro hw c hc
          obtain ⟨l, r, rfl⟩ := List.append_of_mem hc
          exact hunit_eq_one _ ⟨φ (FreeMonoid.ofList l), φ (FreeMonoid.ofList r),
            by change φ (FreeMonoid.ofList (l ++ c :: r)) = 1 at hw
               simpa [FreeMonoid.ofList_append, FreeMonoid.ofList_cons, mul_assoc] using hw⟩
        · intro hw
          change φ (FreeMonoid.ofList w) = 1
          induction w with
          | nil => exact map_one φ
          | cons c w ihw =>
            obtain ⟨hc, hws⟩ := cons_mem_subalphabetStar_iff.mp hw
            change φ (FreeMonoid.of c) = 1 at hc
            simp [FreeMonoid.ofList_cons, hc, ihw hws]
      refine ⟨{Monomial.single B₁}, Set.finite_singleton _,
        fun _ hK ↦ (Set.mem_singleton_iff.mp hK) ▸ Monomial.single_isUnambiguous B₁,
        Set.Subset.antisymm (fun w hw ↦ Set.mem_biUnion rfl ?_) (fun w hw ↦ ?_)⟩
      · rw [Monomial.single_language, ← hL1]; exact hw
      · obtain ⟨_, rfl, hw'⟩ := Set.mem_iUnion₂.mp hw
        rw [Monomial.single_language, ← hL1] at hw'; exact hw'
    · let Sub : Set M := {x : M | x ∈ jAbove m ∧ m ∉ jAbove x}
      have ih_sub : ∀ x ∈ Sub, ∃ S : Set (Monomial α), S.Finite ∧
          (∀ K ∈ S, K.IsUnambiguous) ∧ L_of x = ⋃ K ∈ S, K.language := fun x hx ↦
        ih (jAbove x).ncard (hk ▸ ncard_jAbove_lt hx.1 hx.2) x rfl
      choose Sx hSx_fin hSx_unamb hSx_eq using fun x : Sub ↦ ih_sub x.1 x.2
      have : Finite Sub := Subtype.finite
      let T₁ := {t : Sub × α × Sub //
        m ∈ jAbove (t.1.1 * φ (FreeMonoid.of t.2.1)) ∧
          t.1.1 * φ (FreeMonoid.of t.2.1) * t.2.2.1 = m}
      have : Finite T₁ := Subtype.finite
      let S₁ : Set (Monomial α) :=
        ⋃ t : T₁, (fun p : Monomial α × Monomial α ↦
          p.1.concatPivot t.1.2.1 p.2) '' (Sx t.1.1 ×ˢ Sx t.1.2.2)
      have hS₁_fin : S₁.Finite :=
        Set.finite_iUnion fun t ↦ ((hSx_fin t.1.1).prod (hSx_fin t.1.2.2)).image _
      have hS₁_unamb : ∀ K ∈ S₁, K.IsUnambiguous := by
        intro K hK
        obtain ⟨t, ⟨K₁, K₂⟩, ⟨hK₁, hK₂⟩, rfl⟩ := Set.mem_iUnion.mp hK
        refine Monomial.concatPivot_isUnambiguous
          (hSx_unamb t.1.1 K₁ hK₁) (hSx_unamb t.1.2.2 K₂ hK₂) ?_
        intro u v u' v' hu _ hu' _ heq
        have huL : φ (FreeMonoid.ofList u) = t.1.1.1 := by
          have : u ∈ L_of t.1.1.1 := by rw [hSx_eq t.1.1]; exact Set.mem_biUnion hK₁ hu
          exact this
        have hu'L : φ (FreeMonoid.ofList u') = t.1.1.1 := by
          have : u' ∈ L_of t.1.1.1 := by rw [hSx_eq t.1.1]; exact Set.mem_biUnion hK₁ hu'
          exact this
        have hja : ∀ x : List α, φ (FreeMonoid.ofList x) = t.1.1.1 →
            m ∈ jAbove (φ (FreeMonoid.ofList (x ++ [t.1.2.1]))) := fun x hx ↦ by
          simpa [FreeMonoid.ofList_append, hx] using t.2.1
        obtain ⟨rfl, -, rfl⟩ := shortest_prefix_unique φ heq
          (huL ▸ t.1.1.2.2) (hja u huL) (hu'L ▸ t.1.1.2.2) (hja u' hu'L)
        exact ⟨rfl, rfl⟩
      let B_m : Set α := {c : α | φ (FreeMonoid.of c) ∈ jAbove m}
      let T₂ := {t : Sub × α × α × Sub //
        m ∈ jAbove (t.1.1 * φ (FreeMonoid.of t.2.1)) ∧
          m ∈ jAbove (φ (FreeMonoid.of t.2.2.1) * t.2.2.2.1) ∧
          ∃ z₀ : List α, (t.1.1 * φ (FreeMonoid.of t.2.1)) * φ (FreeMonoid.ofList z₀) *
            (φ (FreeMonoid.of t.2.2.1) * t.2.2.2.1) = m}
      have : Finite T₂ := Subtype.finite
      let build₂ (t : T₂) (K₁ K₂ : Monomial α) : Monomial α :=
        K₁.concatPivot t.1.2.1 ((Monomial.single B_m).concatPivot t.1.2.2.1 K₂)
      let S₂ : Set (Monomial α) :=
        ⋃ t : T₂, (fun p : Monomial α × Monomial α ↦
          build₂ t p.1 p.2) '' (Sx t.1.1 ×ˢ Sx t.1.2.2.2)
      have hS₂_fin : S₂.Finite :=
        Set.finite_iUnion fun t ↦ ((hSx_fin t.1.1).prod (hSx_fin t.1.2.2.2)).image _
      have hS₂_unamb : ∀ K ∈ S₂, K.IsUnambiguous := by
        intro K hK
        obtain ⟨t, ⟨K₁, K₂⟩, ⟨hK₁, hK₂⟩, rfl⟩ := Set.mem_iUnion.mp hK
        have hright : ((Monomial.single B_m).concatPivot t.1.2.2.1 K₂).IsUnambiguous := by
          refine Monomial.concatPivot_isUnambiguous
            (Monomial.single_isUnambiguous B_m) (hSx_unamb t.1.2.2.2 K₂ hK₂) ?_
          intro z y z' y' _ hy _ hy' heq
          have hyL : φ (FreeMonoid.ofList y) = t.1.2.2.2.1 := by
            have : y ∈ L_of t.1.2.2.2.1 := by rw [hSx_eq t.1.2.2.2]; exact Set.mem_biUnion hK₂ hy
            exact this
          have hy'L : φ (FreeMonoid.ofList y') = t.1.2.2.2.1 := by
            have : y' ∈ L_of t.1.2.2.2.1 := by rw [hSx_eq t.1.2.2.2]; exact Set.mem_biUnion hK₂ hy'
            exact this
          have hjb : ∀ x : List α, φ (FreeMonoid.ofList x) = t.1.2.2.2.1 →
              m ∈ jAbove (φ (FreeMonoid.ofList ([t.1.2.2.1] ++ x))) := fun x hx ↦ by
            simpa [FreeMonoid.ofList_cons, hx] using t.2.2.1
          obtain ⟨rfl, -, rfl⟩ := shortest_suffix_unique φ heq
            (hyL ▸ t.1.2.2.2.2.2) (hjb y hyL) (hy'L ▸ t.1.2.2.2.2.2) (hjb y' hy'L)
          exact ⟨rfl, rfl⟩
        refine Monomial.concatPivot_isUnambiguous (hSx_unamb t.1.1 K₁ hK₁) hright ?_
        intro u v u' v' hu _ hu' _ heq
        have huL : φ (FreeMonoid.ofList u) = t.1.1.1 := by
          have : u ∈ L_of t.1.1.1 := by rw [hSx_eq t.1.1]; exact Set.mem_biUnion hK₁ hu
          exact this
        have hu'L : φ (FreeMonoid.ofList u') = t.1.1.1 := by
          have : u' ∈ L_of t.1.1.1 := by rw [hSx_eq t.1.1]; exact Set.mem_biUnion hK₁ hu'
          exact this
        have hja : ∀ x : List α, φ (FreeMonoid.ofList x) = t.1.1.1 →
            m ∈ jAbove (φ (FreeMonoid.ofList (x ++ [t.1.2.1]))) := fun x hx ↦ by
          simpa [FreeMonoid.ofList_append, hx] using t.2.1
        obtain ⟨rfl, -, rfl⟩ := shortest_prefix_unique φ heq
          (huL ▸ t.1.1.2.2) (hja u huL) (hu'L ▸ t.1.1.2.2) (hja u' hu'L)
        exact ⟨rfl, rfl⟩
      refine ⟨S₁ ∪ S₂, hS₁_fin.union hS₂_fin,
        fun K hK ↦ hK.elim (hS₁_unamb K) (hS₂_unamb K), ?_⟩
      ext w
      constructor
      · intro hw
        change φ (FreeMonoid.ofList w) = m at hw
        obtain ⟨u, a, v, rfl, hnu, hyu⟩ :=
          exists_shortest_prefix φ hm1 (by rw [hw]; exact self_mem_jAbove m)
        have hu_in : φ (FreeMonoid.ofList u) ∈ jAbove m :=
          ⟨1, φ (FreeMonoid.ofList ([a] ++ v)),
            by simpa [FreeMonoid.ofList_append, mul_assoc] using hw⟩
        let rSub : Sub := ⟨φ (FreeMonoid.ofList u), hu_in, hnu⟩
        obtain ⟨K₁, hK₁, huK₁⟩ : ∃ K₁ ∈ Sx rSub, u ∈ K₁.language := by
          have : u ∈ L_of rSub.1 := rfl; rw [hSx_eq rSub] at this
          exact let ⟨i, hi, h⟩ := Set.mem_iUnion₂.mp this; ⟨i, hi, h⟩
        by_cases hjv : m ∈ jAbove (φ (FreeMonoid.ofList v))
        · obtain ⟨z, b, y, rfl, hny, hyy⟩ := exists_shortest_suffix φ hm1 hjv
          have hy_in : φ (FreeMonoid.ofList y) ∈ jAbove m :=
            ⟨φ (FreeMonoid.ofList (u ++ [a] ++ z ++ [b])), 1,
              by simpa [FreeMonoid.ofList_append, mul_assoc] using hw⟩
          let lSub : Sub := ⟨φ (FreeMonoid.ofList y), hy_in, hny⟩
          obtain ⟨K₂, hK₂, hyK₂⟩ : ∃ K₂ ∈ Sx lSub, y ∈ K₂.language := by
            have : y ∈ L_of lSub.1 := rfl; rw [hSx_eq lSub] at this
            exact let ⟨i, hi, h⟩ := Set.mem_iUnion₂.mp this; ⟨i, hi, h⟩
          have hz_eq : (rSub.1 * φ (FreeMonoid.of a)) * φ (FreeMonoid.ofList z) *
              (φ (FreeMonoid.of b) * lSub.1) = m := by
            simpa [rSub, lSub, FreeMonoid.ofList_append, mul_assoc] using hw
          let t : T₂ := ⟨(rSub, a, b, lSub),
            by simpa [rSub, FreeMonoid.ofList_append] using hyu,
            by simpa [lSub, FreeMonoid.ofList_cons] using hyy,
            ⟨z, hz_eq⟩⟩
          have hzB : z ∈ subalphabetStar B_m := by
            have hmid := middle_eq_subalphabetStar_of_isInDA hDA φ m
              (rSub.1 * φ (FreeMonoid.of a)) (φ (FreeMonoid.of b) * lSub.1)
              t.2.1 t.2.2.1 hz_eq
            exact hmid ▸ hz_eq
          refine Set.mem_biUnion (Or.inr (Set.mem_iUnion.mpr ⟨t, (K₁, K₂), ⟨hK₁, hK₂⟩, rfl⟩)) ?_
          simp only [build₂, Monomial.concatPivot_language, Monomial.single_language]
          refine ⟨u ++ [a], ⟨u, huK₁, [a], rfl, rfl⟩, z ++ [b] ++ y,
            ⟨z ++ [b], ⟨z, hzB, [b], rfl, rfl⟩, y, hyK₂, rfl⟩, ?_⟩
          simp [List.append_assoc]
        · have hv_in : φ (FreeMonoid.ofList v) ∈ jAbove m :=
            ⟨φ (FreeMonoid.ofList (u ++ [a])), 1,
              by simpa [FreeMonoid.ofList_append, mul_assoc] using hw⟩
          let lSub : Sub := ⟨φ (FreeMonoid.ofList v), hv_in, hjv⟩
          obtain ⟨K₂, hK₂, hvK₂⟩ : ∃ K₂ ∈ Sx lSub, v ∈ K₂.language := by
            have : v ∈ L_of lSub.1 := rfl; rw [hSx_eq lSub] at this
            exact let ⟨i, hi, h⟩ := Set.mem_iUnion₂.mp this; ⟨i, hi, h⟩
          let t : T₁ := ⟨(rSub, a, lSub),
            by simpa [rSub, FreeMonoid.ofList_append] using hyu,
            by simpa [rSub, lSub, FreeMonoid.ofList_append, mul_assoc] using hw⟩
          refine Set.mem_biUnion (Or.inl (Set.mem_iUnion.mpr ⟨t, (K₁, K₂), ⟨hK₁, hK₂⟩, rfl⟩)) ?_
          rw [Monomial.concatPivot_language]
          exact ⟨u ++ [a], ⟨u, huK₁, [a], rfl, rfl⟩, v, hvK₂, rfl⟩
      · intro hw
        obtain ⟨K, hK | hK, hwK⟩ := Set.mem_iUnion₂.mp hw
        · obtain ⟨t, ⟨K₁, K₂⟩, ⟨hK₁, hK₂⟩, rfl⟩ := Set.mem_iUnion.mp hK
          rw [Monomial.concatPivot_language] at hwK
          obtain ⟨_, ⟨u, hu, a', ha', rfl⟩, v, hv, rfl⟩ := hwK
          have : a' = [t.1.2.1] := ha'; subst this
          have huL : φ (FreeMonoid.ofList u) = t.1.1.1 := by
            have : u ∈ L_of t.1.1.1 := by rw [hSx_eq t.1.1]; exact Set.mem_biUnion hK₁ hu
            exact this
          have hvL : φ (FreeMonoid.ofList v) = t.1.2.2.1 := by
            have : v ∈ L_of t.1.2.2.1 := by rw [hSx_eq t.1.2.2]; exact Set.mem_biUnion hK₂ hv
            exact this
          change φ (FreeMonoid.ofList (u ++ [t.1.2.1] ++ v)) = m
          simpa [FreeMonoid.ofList_append, huL, hvL, mul_assoc] using t.2.2
        · obtain ⟨t, ⟨K₁, K₂⟩, ⟨hK₁, hK₂⟩, rfl⟩ := Set.mem_iUnion.mp hK
          simp only [build₂, Monomial.concatPivot_language, Monomial.single_language] at hwK
          obtain ⟨_, ⟨u, hu, a', ha', rfl⟩, _, ⟨_, ⟨z, hz, b', hb', rfl⟩, y, hy, rfl⟩, rfl⟩ := hwK
          have : a' = [t.1.2.1] := ha'; subst this
          have : b' = [t.1.2.2.1] := hb'; subst this
          obtain ⟨z₀, hz₀⟩ := t.2.2.2
          have hmid := middle_eq_subalphabetStar_of_isInDA hDA φ m
            (t.1.1.1 * φ (FreeMonoid.of t.1.2.1))
            (φ (FreeMonoid.of t.1.2.2.1) * t.1.2.2.2.1)
            t.2.1 t.2.2.1 hz₀
          have hz_eq : (t.1.1.1 * φ (FreeMonoid.of t.1.2.1)) * φ (FreeMonoid.ofList z) *
              (φ (FreeMonoid.of t.1.2.2.1) * t.1.2.2.2.1) = m :=
            (Set.ext_iff.mp hmid z).mpr hz
          have huL : φ (FreeMonoid.ofList u) = t.1.1.1 := by
            have : u ∈ L_of t.1.1.1 := by rw [hSx_eq t.1.1]; exact Set.mem_biUnion hK₁ hu
            exact this
          have hyL : φ (FreeMonoid.ofList y) = t.1.2.2.2.1 := by
            have : y ∈ L_of t.1.2.2.2.1 := by rw [hSx_eq t.1.2.2.2]; exact Set.mem_biUnion hK₂ hy
            exact this
          change φ (FreeMonoid.ofList (u ++ [t.1.2.1] ++ (z ++ [t.1.2.2.1] ++ y))) = m
          simpa [FreeMonoid.ofList_append, huL, hyL, mul_assoc] using hz_eq

end SchutzenbergerInduction

end Language

end PaperLib
