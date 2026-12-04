module

public import PaperLib.Combinatorics.NoncommSymmetricFunction.QSymHopf

import Mathlib.RingTheory.HopfAlgebra.Convolution

/-!
# Ribbon Conjugation and Explicit Antipode Formulas on `QSymAlgebra`

This module defines the complement composition (`NSym.complementComp`) and ribbon-conjugate
involution (`NSym.conjugateComp`) on strong compositions, computes their boundary descent sets,
establishes exponent-cons and coarsening-cons lemmas (`NSym.compOfExponent_single_add`,
`NSym.compOfExponent_eq_cons_erase`, `NSym.coarsens_add_head`, `NSym.coarsens_sub_head`), and
proves Takeuchi's explicit antipode formulas on the monomial basis
(`NSym.antipode_monomialQSymAlg`) and Gessel's fundamental basis
(`NSym.antipode_fundamentalQSymAlg`), together with involutivity of the antipode
(`NSym.antipode_antipode`).

## Main declarations

- **Complement & ribbon-conjugate compositions**: `NSym.complementComp`, `NSym.conjugateComp`,
  `NSym.conjugateComp_def`, `NSym.complementComp_nil`, `NSym.conjugateComp_nil`,
  `NSym.compWeight_complementComp`, `NSym.compWeight_conjugateComp`,
  `NSym.desPositions_complementComp`, `NSym.desPositions_conjugateComp`,
  `NSym.conjugateComp_conjugateComp`.
- **Exponent & coarsening splitting helpers**: `NSym.compOfExponent_single_add`,
  `NSym.compOfExponent_eq_cons_erase`, `NSym.coarsens_add_head`, `NSym.coarsens_sub_head`.
- **Explicit antipode formulas**: `NSym.antipode_monomialQSymAlg`,
  `NSym.antipode_fundamentalQSymAlg`, `NSym.antipode_antipode`.
-/

public section

namespace NSym

open Finset

/-! ### 1. Complement and ribbon-conjugate compositions -/

section ConjugateComp

/-- Complement strong composition $\beta^{\mathrm{comp}}$, having the same weight as $\beta$ and
boundary set $\{1, \dots, |\beta| - 1\} \setminus B(\beta)$. -/
def complementComp : List ℕ+ → List ℕ+
  | [] => []
  | [a] => List.replicate (a : ℕ) 1
  | a :: b :: rest =>
    List.replicate ((a : ℕ) - 1) 1 ++ nearConcat [1] (complementComp (b :: rest))

/-- Ribbon-conjugate strong composition $\alpha^{\mathrm{c}} =
(\alpha^{\mathrm{rev}})^{\mathrm{comp}}$. -/
def conjugateComp (α : List ℕ+) : List ℕ+ := complementComp α.reverse

theorem conjugateComp_def (α : List ℕ+) : conjugateComp α = complementComp α.reverse := by rfl

@[simp] theorem complementComp_nil : complementComp [] = [] := by rfl

@[simp] theorem conjugateComp_nil : conjugateComp [] = [] := by rfl

private lemma compWeight_replicate_one : ∀ k : ℕ, compWeight (List.replicate k 1) = k
  | 0 => by rfl
  | k + 1 => by simp [List.replicate_succ, compWeight_cons, compWeight_replicate_one k]; omega

@[simp] theorem compWeight_complementComp :
    ∀ β : List ℕ+, compWeight (complementComp β) = compWeight β
  | [] => by rfl
  | [a] => by simp [complementComp, compWeight_replicate_one]
  | a :: b :: rest => by
    rw [complementComp, compWeight_append, compWeight_replicate_one, compWeight_nearConcat,
      compWeight_singleton, compWeight_complementComp (b :: rest), compWeight_cons a (b :: rest)]
    change (a : ℕ) - 1 + (1 + compWeight (b :: rest)) = (a : ℕ) + compWeight (b :: rest)
    have := a.pos; omega

@[simp] theorem compWeight_conjugateComp (α : List ℕ+) :
    compWeight (conjugateComp α) = compWeight α := by
  rw [conjugateComp, compWeight_complementComp, compWeight_reverse]

private lemma desPositions_replicate_one_append :
    ∀ (k : ℕ) {γ : List ℕ+}, γ ≠ [] →
      desPositions (List.replicate k 1 ++ γ) = Finset.Ioc 0 k ∪ (desPositions γ).image (· + k)
  | 0, _, _ => by simp
  | k + 1, γ, hγ => by
    cases happ : List.replicate k 1 ++ γ with
    | nil => exact absurd happ (by simp [hγ])
    | cons c cs =>
      have hcons : List.replicate (k + 1) 1 ++ γ = 1 :: c :: cs := by
        rw [List.replicate_succ, List.cons_append, happ]
      rw [hcons, desPositions_cons_cons, ← happ, desPositions_replicate_one_append k hγ]; ext m
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_union, Finset.mem_Ioc,
        PNat.val_ofNat]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · rcases h with rfl | ⟨x, (⟨_, _⟩ | ⟨y, hy, rfl⟩), rfl⟩
        · exact Or.inl ⟨by omega, by omega⟩
        · exact Or.inl ⟨by omega, by omega⟩
        · exact Or.inr ⟨y, hy, by omega⟩
      · rcases h with ⟨hm0, hmk⟩ | ⟨y, hy, rfl⟩
        · exact if hm1 : m = 1 then Or.inl hm1
            else Or.inr ⟨m - 1, Or.inl ⟨by omega, by omega⟩, by omega⟩
        · exact Or.inr ⟨y + k, Or.inr ⟨y, hy, rfl⟩, by omega⟩

private lemma desPositions_nearConcat_one :
    ∀ {γ : List ℕ+}, γ ≠ [] → desPositions (nearConcat [1] γ) = (desPositions γ).image (· + 1)
  | [], h => absurd rfl h
  | [c], _ => by simp [nearConcat_singleton_cons]
  | c :: d :: ds, _ => by
    rw [nearConcat_singleton_cons, desPositions_cons_cons, desPositions_cons_cons]; ext m
    simp only [Finset.mem_insert, Finset.mem_image, PNat.add_coe, PNat.val_ofNat]
    exact ⟨fun h ↦ h.elim (fun _ ↦ ⟨c, Or.inl rfl, by omega⟩)
        (fun ⟨x, hx, _⟩ ↦ ⟨x + c, Or.inr ⟨x, hx, rfl⟩, by omega⟩),
      fun ⟨y, hy, _⟩ ↦ hy.elim (fun _ ↦ Or.inl (by omega))
        (fun ⟨x, hx, _⟩ ↦ Or.inr ⟨x, hx, by omega⟩)⟩

/-- Boundary set of the complement composition $\beta^{\mathrm{comp}}$. -/
theorem desPositions_complementComp :
    ∀ β : List ℕ+,
      desPositions (complementComp β) = Finset.Ioo 0 (compWeight β) \ desPositions β
  | [] => by simp
  | [a] => by
    have hrep : List.replicate (a : ℕ) (1 : ℕ+) = List.replicate ((a : ℕ) - 1) 1 ++ [1] := by
      conv_lhs => rw [show (a : ℕ) = ((a : ℕ) - 1) + 1 by have := a.pos; omega]
      rw [List.replicate_add]; rfl
    rw [complementComp, hrep, desPositions_replicate_one_append _ (List.cons_ne_nil _ _)]
    ext m; simp; have := a.pos; omega
  | a :: b :: rest => by
    have hne_cb : complementComp (b :: rest) ≠ [] := fun hnil ↦ by
      have hw := compWeight_complementComp (b :: rest)
      rw [hnil, compWeight_nil, compWeight_cons] at hw; have := b.pos; omega
    have hne_nc : nearConcat [1] (complementComp (b :: rest)) ≠ [] := by
      cases hcb : complementComp (b :: rest) with
      | nil => exact absurd hcb hne_cb
      | cons _ _ => simp [nearConcat_singleton_cons]
    have ha : 0 < (a : ℕ) := a.pos
    have himg : ((desPositions (complementComp (b :: rest))).image (· + 1)).image
        (· + ((a : ℕ) - 1)) = (desPositions (complementComp (b :: rest))).image (· + (a : ℕ)) := by
      rw [Finset.image_image]; congr 1; ext x; dsimp; omega
    rw [complementComp, desPositions_replicate_one_append _ hne_nc,
      desPositions_nearConcat_one hne_cb, himg, desPositions_complementComp (b :: rest),
      desPositions_cons_cons, compWeight_cons a (b :: rest)]
    ext m; simp only [Finset.mem_union, Finset.mem_Ioc, Finset.mem_image, Finset.mem_sdiff,
      Finset.mem_Ioo, Finset.mem_insert]
    refine ⟨?_, fun ⟨⟨hm0, hmw⟩, hmnot⟩ ↦ ?_⟩
    · rintro (⟨hm0, hma⟩ | ⟨y, ⟨⟨hy0, hyw⟩, hynot⟩, rfl⟩)
      · exact ⟨⟨hm0, by omega⟩, fun h ↦ by rcases h with rfl | ⟨z, _, rfl⟩ <;> omega⟩
      · refine ⟨⟨by omega, by omega⟩, fun h ↦ ?_⟩
        rcases h with _ | ⟨z, hz, _⟩ <;> [omega; exact hynot (by rwa [show y = z by omega])]
    · by_cases hlt : m < (a : ℕ)
      · exact Or.inl ⟨hm0, by omega⟩
      · have : m ≠ (a : ℕ) := fun h ↦ hmnot (Or.inl h)
        exact Or.inr ⟨m - (a : ℕ),
          ⟨⟨by omega, by omega⟩, fun hy ↦ hmnot (Or.inr ⟨m - (a : ℕ), hy, by omega⟩)⟩, by omega⟩

private lemma desPositions_reverse :
    ∀ α : List ℕ+, desPositions α.reverse = (desPositions α).image (compWeight α - ·)
  | [] | [_] => by simp
  | a :: b :: rest => by
    rw [show (a :: b :: rest).reverse = (b :: rest).reverse ++ [a] by simp,
      desPositions_append_nonempty (by simp) (List.cons_ne_nil _ _),
      desPositions_reverse (b :: rest), desPositions_singleton, Finset.image_empty,
      Finset.union_empty, compWeight_reverse, desPositions_cons_cons, compWeight_cons a (b :: rest)]
    ext m; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton, Finset.mem_insert]
    refine ⟨?_, ?_⟩
    · rintro (⟨x, hx, rfl⟩ | rfl)
      · have := (pos_lt_of_mem_desPositions hx).2
        exact ⟨x + (a : ℕ), Or.inr ⟨x, hx, rfl⟩, by omega⟩
      · exact ⟨(a : ℕ), Or.inl rfl, by omega⟩
    · rintro ⟨y, rfl | ⟨x, hx, rfl⟩, rfl⟩
      · exact Or.inr (by omega)
      · have := (pos_lt_of_mem_desPositions hx).2; exact Or.inl ⟨x, hx, by omega⟩

/-- Boundary positions of the ribbon-conjugate composition $\alpha^{\mathrm{c}}$. -/
theorem desPositions_conjugateComp (α : List ℕ+) :
    desPositions (conjugateComp α) =
      Finset.Ioo 0 (compWeight α) \ (desPositions α).image (compWeight α - ·) := by
  rw [conjugateComp, desPositions_complementComp, compWeight_reverse, desPositions_reverse]

/-- Ribbon conjugation on strong compositions is an involution:
$(\alpha^{\mathrm{c}})^{\mathrm{c}} = \alpha$. -/
@[simp] theorem conjugateComp_conjugateComp (α : List ℕ+) :
    conjugateComp (conjugateComp α) = α := by
  apply eq_of_compWeight_eq_of_desPositions_eq (by simp)
  rw [desPositions_conjugateComp, desPositions_conjugateComp, compWeight_conjugateComp]
  ext m; simp only [Finset.mem_sdiff, Finset.mem_Ioo, Finset.mem_image]
  refine ⟨fun ⟨⟨hm0, hmw⟩, hnot⟩ ↦ ?_, fun hm ↦ ⟨pos_lt_of_mem_desPositions hm, ?_⟩⟩
  · by_contra hm_not
    refine hnot ⟨compWeight α - m, ⟨⟨by omega, by omega⟩, fun ⟨x, hx, _⟩ ↦ ?_⟩, by omega⟩
    have := pos_lt_of_mem_desPositions hx; exact hm_not (by rwa [show m = x by omega])
  · rintro ⟨y, ⟨_, hynot⟩, _⟩
    have := pos_lt_of_mem_desPositions hm; exact hynot ⟨m, hm, by omega⟩

end ConjugateComp

/-! ### 2. Exponent splitting and coarsening head lemmas -/

section ExponentCoarsen

/-- Adding a single positive exponent at a strictly minimal index `v` prepends `c` to
`compOfExponent x`. -/
theorem compOfExponent_single_add {v c : ℕ+} {x : ℕ+ →₀ ℕ}
    (hx : ∀ u ∈ x.support, v < u) :
    compOfExponent (Finsupp.single v (c : ℕ) + x) = c :: compOfExponent x := by
  let β := compOfExponent x
  let g₀ : Fin β.length ↪o ℕ+ := x.support.orderEmbOfFin (length_compOfExponent x).symm
  let f : Fin (c :: β).length → ℕ+ := fun t ↦
    if ht : t.1 = 0 then v else g₀ ⟨t.1 - 1, by have := t.2; simp at this; omega⟩
  have hf : StrictMono f := fun i j hij ↦ by
    dsimp [f]; split_ifs with hi hj hj <;>
      [omega; exact hx _ (Finset.orderEmbOfFin_mem _ _ _); omega;
       exact g₀.strictMono (Fin.mk_lt_mk.mpr (by omega))]
  let g : Fin (c :: β).length ↪o ℕ+ := ⟨⟨f, hf.injective⟩, fun {_ _} ↦ hf.le_iff_le⟩
  have hsum : (∑ t : Fin (c :: β).length, Finsupp.single (g t) ((c :: β)[t] : ℕ)) =
      Finsupp.single v (c : ℕ) + x := by
    change (∑ t : Fin (β.length + 1), Finsupp.single (g t) ((c :: β)[t] : ℕ)) = _
    rw [Fin.sum_univ_succ]; congr 1; exact (eq_sum_orderEmbOfFin x).symm
  rw [← hsum]; exact compOfExponent_orderEmb_sum (c :: β) g

/-- Peeling the minimal supported variable `v` from an exponent vector `x` splits off the head
part of `compOfExponent x`. -/
theorem compOfExponent_eq_cons_erase {v : ℕ+} {x : ℕ+ →₀ ℕ}
    (hx : ∀ u ∈ x.support, v ≤ u) (hpos : 0 < x v) :
    compOfExponent x = Nat.toPNat (x v) hpos :: compOfExponent (x.erase v) := by
  have her : ∀ u ∈ (x.erase v).support, v < u := fun u hu ↦ by
    rw [Finsupp.support_erase, Finset.mem_erase] at hu
    exact lt_of_le_of_ne (hx u hu.2) (Ne.symm hu.1)
  conv_lhs => rw [← Finsupp.single_add_erase v x]
  exact compOfExponent_single_add (c := Nat.toPNat (x v) hpos) her

private lemma mem_desPositions_cons_iff {c : ℕ+} {μ : List ℕ+} (hμ : μ ≠ []) (x : ℕ) :
    x ∈ desPositions (c :: μ) ↔
      x = (c : ℕ) ∨ ((c : ℕ) < x ∧ x - (c : ℕ) ∈ desPositions μ) := by
  cases μ with
  | nil => exact absurd rfl hμ
  | cons m ms =>
    rw [desPositions_cons_cons, Finset.mem_insert, Finset.mem_image]; refine ⟨?_, ?_⟩
    · rintro (rfl | ⟨y, hy, rfl⟩)
      · exact Or.inl rfl
      · have := (pos_lt_of_mem_desPositions hy).1
        exact Or.inr ⟨by omega, by rwa [Nat.add_sub_cancel]⟩
    · rintro (rfl | ⟨hlt, hmem⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨x - (c : ℕ), hmem, by omega⟩

private lemma coarsens_cons_same_iff {c : ℕ+} {μ ν : List ℕ+} :
    Coarsens (c :: μ) (c :: ν) ↔ Coarsens μ ν := by
  rw [coarsens_iff_desPositions, coarsens_iff_desPositions, compWeight_cons, compWeight_cons]
  refine ⟨fun ⟨hw, hsub⟩ ↦ ⟨by omega, fun x hx ↦ ?_⟩,
    fun ⟨hw, hsub⟩ ↦ ⟨by omega, fun x hx ↦ ?_⟩⟩
  · have hν : ν ≠ [] := fun h ↦ by subst h; simp at hx
    have hμ : μ ≠ [] := fun h ↦ by
      subst h; cases ν with | nil => exact absurd rfl hν | cons d _ =>
        have := d.pos; simp only [compWeight_cons, compWeight_nil] at hw; omega
    have hx_c := (mem_desPositions_cons_iff hμ (x + (c : ℕ))).mp
      (hsub ((mem_desPositions_cons_iff hν (x + (c : ℕ))).mpr (Or.inr ⟨by
        have := (pos_lt_of_mem_desPositions hx).1; omega, by rwa [Nat.add_sub_cancel]⟩)))
    have := (pos_lt_of_mem_desPositions hx).1
    rcases hx_c with _ | ⟨_, hm⟩ <;> [omega; rwa [Nat.add_sub_cancel] at hm]
  · have hν : ν ≠ [] := fun h ↦ by subst h; simp at hx
    have hμ : μ ≠ [] := fun h ↦ by
      subst h; cases ν with | nil => exact absurd rfl hν | cons d _ =>
        have := d.pos; simp only [compWeight_cons, compWeight_nil] at hw; omega
    rw [mem_desPositions_cons_iff hν x] at hx; rw [mem_desPositions_cons_iff hμ x]
    exact hx.elim Or.inl fun ⟨hlt, hm⟩ ↦ Or.inr ⟨hlt, hsub hm⟩

private lemma coarsens_cons_lt_iff {c p q : ℕ+} (hcq : (c : ℕ) + (q : ℕ) = (p : ℕ))
    {μ ν : List ℕ+} :
    Coarsens (c :: μ) (p :: ν) ↔ Coarsens μ (q :: ν) := by
  have hcp : (c : ℕ) < (p : ℕ) := by have := q.pos; omega
  rw [coarsens_iff_desPositions, coarsens_iff_desPositions, compWeight_cons, compWeight_cons,
    compWeight_cons]
  refine ⟨fun ⟨hw, hsub⟩ ↦ ⟨by omega, fun x hx ↦ ?_⟩,
    fun ⟨hw, hsub⟩ ↦ ⟨by omega, fun x hx ↦ ?_⟩⟩
  · have hν : ν ≠ [] := fun h ↦ by subst h; simp at hx
    have hμ : μ ≠ [] := fun h ↦ by subst h; simp at hw; omega
    rw [mem_desPositions_cons_iff hν x] at hx
    have hx_pos : 0 < x := by rcases hx with rfl | ⟨_, _⟩ <;> [exact q.pos; omega]
    have hx_c : x + (c : ℕ) ∈ desPositions (c :: μ) := by
      apply hsub; rw [mem_desPositions_cons_iff hν (x + (c : ℕ))]
      rcases hx with rfl | ⟨hlt, hm⟩
      · exact Or.inl (by omega)
      · exact Or.inr ⟨by omega, by rwa [show x + (c : ℕ) - (p : ℕ) = x - (q : ℕ) by omega]⟩
    rcases (mem_desPositions_cons_iff hμ (x + (c : ℕ))).mp hx_c with _ | ⟨_, hm⟩
    · omega
    · rwa [Nat.add_sub_cancel] at hm
  · have hν : ν ≠ [] := fun h ↦ by subst h; simp at hx
    have hμ : μ ≠ [] := fun h ↦ by subst h; simp at hw; omega
    rw [mem_desPositions_cons_iff hν x] at hx; rw [mem_desPositions_cons_iff hμ x]
    rcases hx with rfl | ⟨hlt, hm⟩
    · exact Or.inr ⟨hcp, by
        rw [show (p : ℕ) - (c : ℕ) = (q : ℕ) by omega]
        exact hsub ((mem_desPositions_cons_iff hν (q : ℕ)).mpr (Or.inl rfl))⟩
    · refine Or.inr ⟨by omega, hsub ((mem_desPositions_cons_iff hν (x - (c : ℕ))).mpr
        (Or.inr ⟨by omega, ?_⟩))⟩
      rwa [show x - (c : ℕ) - (q : ℕ) = x - (p : ℕ) by omega]

/-- If `compOfExponent a` coarsens `μ` (i.e. `Coarsens μ (compOfExponent a)`), then adding
`(c : ℕ)` at a minimal coordinate `v` gives a composition coarsening `c :: μ`. -/
theorem coarsens_add_head (c : ℕ+) {μ : List ℕ+} {v : ℕ+} {a : ℕ+ →₀ ℕ}
    (ha : ∀ u ∈ a.support, v ≤ u) (hc : Coarsens μ (compOfExponent a)) :
    Coarsens (c :: μ) (compOfExponent (a + Finsupp.single v (c : ℕ))) := by
  have her : ∀ u ∈ (a.erase v).support, v < u := fun u hu ↦ by
    rw [Finsupp.support_erase, Finset.mem_erase] at hu
    exact lt_of_le_of_ne (ha u hu.2) (Ne.symm hu.1)
  by_cases hav : a v = 0
  · have ha_eq : a + Finsupp.single v (c : ℕ) = Finsupp.single v (c : ℕ) + a.erase v := by
      conv_lhs =>
        rw [← Finsupp.single_add_erase v a, hav, Finsupp.single_zero, zero_add, add_comm]
    rw [ha_eq, compOfExponent_single_add her,
      Finsupp.erase_of_notMem_support (Finsupp.notMem_support_iff.mpr hav)]
    exact coarsens_cons_same_iff.mpr hc
  · have hpos : 0 < a v := Nat.pos_of_ne_zero hav
    let p : ℕ+ := Nat.toPNat (a v) hpos
    have ha_eq : a + Finsupp.single v (c : ℕ) =
        Finsupp.single v ((c + p : ℕ+) : ℕ) + a.erase v := by
      conv_lhs => rw [← Finsupp.single_add_erase v a]
      change Finsupp.single v (p : ℕ) + a.erase v + Finsupp.single v (c : ℕ) =
        Finsupp.single v ((c : ℕ) + (p : ℕ)) + a.erase v
      rw [add_right_comm, ← Finsupp.single_add, add_comm (p : ℕ)]
    rw [compOfExponent_eq_cons_erase ha hpos] at hc
    rw [ha_eq, compOfExponent_single_add her]; exact (coarsens_cons_lt_iff (q := p) rfl).mpr hc

/-- If `compOfExponent a` coarsens `c :: μ` at a minimal positive coordinate `v`, then
`(c : ℕ) ≤ a v` and reducing coordinate `v` by `c` yields a composition coarsening `μ`. -/
theorem coarsens_sub_head {c : ℕ+} {μ : List ℕ+} {v : ℕ+} {a : ℕ+ →₀ ℕ}
    (ha : ∀ u ∈ a.support, v ≤ u) (hpos : 0 < a v)
    (hc : Coarsens (c :: μ) (compOfExponent a)) :
    (c : ℕ) ≤ a v ∧ Coarsens μ (compOfExponent (Finsupp.single v (a v - (c : ℕ)) + a.erase v)) := by
  have her : ∀ u ∈ (a.erase v).support, v < u := fun u hu ↦ by
    rw [Finsupp.support_erase, Finset.mem_erase] at hu
    exact lt_of_le_of_ne (ha u hu.2) (Ne.symm hu.1)
  let p : ℕ+ := Nat.toPNat (a v) hpos
  have hp : (p : ℕ) = a v := rfl
  rw [show compOfExponent a = p :: compOfExponent (a.erase v) from
    compOfExponent_eq_cons_erase ha hpos] at hc
  rcases lt_trichotomy (c : ℕ) (p : ℕ) with hlt | hEq | hgt
  · have hlt' : (c : ℕ) < a v := hp ▸ hlt
    let q : ℕ+ := Nat.toPNat (a v - (c : ℕ)) (by omega)
    have hcq : (c : ℕ) + (q : ℕ) = (p : ℕ) := by change (c : ℕ) + (a v - (c : ℕ)) = a v; omega
    have hc' := (coarsens_cons_lt_iff hcq).mp hc
    rw [← compOfExponent_single_add her] at hc'; exact ⟨hlt'.le, hc'⟩
  · obtain rfl : c = p := PNat.coe_injective hEq
    exact ⟨hp.le, by simpa [← hp] using coarsens_cons_same_iff.mp hc⟩
  · exfalso; obtain ⟨hw, hsub⟩ := coarsens_iff_desPositions.mp hc
    simp only [compWeight_cons] at hw
    cases hν : compOfExponent (a.erase v) with
    | nil => rw [hν, compWeight_nil] at hw; omega
    | cons d ds =>
      rw [hν] at hsub
      have hp_mem := hsub (by rw [desPositions_cons_cons]; exact Finset.mem_insert_self _ _)
      have hμ : μ ≠ [] := fun h ↦ by subst h; simp at hp_mem
      rcases (mem_desPositions_cons_iff hμ (p : ℕ)).mp hp_mem with _ | ⟨_, _⟩ <;> omega

end ExponentCoarsen

/-! ### 3. Explicit antipode formulas and involutivity -/

section AntipodeFormulas

private noncomputable def candAntipode (R : Type*) [CommRing R] :
    QSymAlgebra R →ₗ[R] QSymAlgebra R :=
  (basisMAlg R).constr R fun α ↦
    (-1 : R) ^ α.length • ∑ β ∈ coarsenings α.reverse, monomialQSymAlg β

/-- **Antipode on the monomial basis**: $S(M_\alpha) = (-1)^{\ell(\alpha)}
\sum_{\beta \text{ coarsens } \alpha^{\mathrm{rev}}} M_\beta$. -/
theorem antipode_monomialQSymAlg {R : Type*} [CommRing R] (α : List ℕ+) :
    HopfAlgebra.antipode R (monomialQSymAlg α : QSymAlgebra R) =
      (-1 : R) ^ α.length • ∑ β ∈ coarsenings α.reverse, monomialQSymAlg β := by
  classical
  suffices hEq : candAntipode R = HopfAlgebra.antipode R by
    rw [← hEq, ← basisMAlg_apply (R := R) α, candAntipode, Module.Basis.constr_basis]
  apply HopfAlgebra.eq_antipode_of_convMul_id_eq_one
  suffices hconv : (WithConv.toConv (candAntipode R) * WithConv.toConv LinearMap.id).ofConv =
      (1 : WithConv (QSymAlgebra R →ₗ[R] QSymAlgebra R)).ofConv from
    by simpa using congrArg WithConv.toConv hconv
  apply (basisMAlg R).ext; intro γ
  rw [basisMAlg_apply, LinearMap.convMul_apply, LinearMap.convOne_apply, comul_apply, counit_apply,
    qsymComul_monomialQSymAlg, coeffMAlg_monomialQSymAlg]
  simp only [map_sum, TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.mul'_apply]
  have hcand : ∀ δ : List ℕ+, candAntipode R (monomialQSymAlg δ) =
      (-1 : R) ^ δ.length • ∑ β ∈ coarsenings δ.reverse, monomialQSymAlg β := fun δ ↦ by
    rw [← basisMAlg_apply (R := R) δ, candAntipode, Module.Basis.constr_basis]
  simp_rw [hcand]
  by_cases hγ : γ = []
  · subst hγ
    have hc0 : coarsenings ([] : List ℕ+) = {[]} := by
      ext β; simp only [mem_coarsenings_iff, coarsens_iff_desPositions, compWeight_nil,
        desPositions_nil, Finset.subset_empty, Finset.mem_singleton]
      exact ⟨fun h ↦ compWeight_eq_zero_iff.mp h.1.symm, fun h ↦ by subst h; simp⟩
    simp [hc0, ← one_eq_monomialQSymAlg_nil]
  · rw [ite_eq_right hγ, map_zero]; apply qsymToMvPowerSeries_injective; ext d
    rw [map_zero, MvPowerSeries.coeff_zero, map_sum, map_sum]
    have hterm : ∀ i ∈ Finset.range (γ.length + 1),
        MvPowerSeries.coeff d (qsymToMvPowerSeries R
          (((-1 : R) ^ (γ.take i).length •
            ∑ β ∈ coarsenings (γ.take i).reverse, monomialQSymAlg β) *
            monomialQSymAlg (γ.drop i))) =
        ∑ p ∈ (Finset.antidiagonal d).filter (fun p ↦
          Coarsens (γ.take i).reverse (compOfExponent p.1) ∧ compOfExponent p.2 = γ.drop i),
          (-1 : R) ^ i := fun i hi ↦ by
      have hi_le : i ≤ γ.length := by rw [Finset.mem_range] at hi; omega
      rw [smul_mul_assoc, map_smul, MvPowerSeries.coeff_smul, List.length_take_of_le hi_le,
        qsymToMvPowerSeries_mul, MvPowerSeries.coeff_mul, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [map_sum, map_sum]; simp only [coeff_qsymToMvPowerSeries, coeffMAlg_monomialQSymAlg]
      by_cases hc : Coarsens (γ.take i).reverse (compOfExponent p.1)
      · rw [Finset.sum_eq_single (compOfExponent p.1) (fun _ _ hne ↦ ite_eq_right hne)
          (fun h ↦ absurd (mem_coarsenings_iff.mpr hc) h), ite_eq_left rfl]
        by_cases hd2 : compOfExponent p.2 = γ.drop i <;> simp [hc, hd2, Ne.symm]
      · have h0 : (∑ x ∈ coarsenings (γ.take i).reverse,
            if x = compOfExponent p.1 then (1 : R) else 0) = 0 :=
          Finset.sum_eq_zero fun x hx ↦ ite_eq_right fun hEq ↦ by
            subst hEq; exact hc (mem_coarsenings_iff.mp hx)
        simp [hc, h0]
    rw [Finset.sum_congr rfl hterm]
    let S := (Finset.range (γ.length + 1) ×ˢ Finset.antidiagonal d).filter fun x ↦
      Coarsens (γ.take x.1).reverse (compOfExponent x.2.1) ∧ compOfExponent x.2.2 = γ.drop x.1
    have hflat : (∑ i ∈ Finset.range (γ.length + 1),
        ∑ p ∈ (Finset.antidiagonal d).filter (fun p ↦
          Coarsens (γ.take i).reverse (compOfExponent p.1) ∧ compOfExponent p.2 = γ.drop i),
          (-1 : R) ^ i) = ∑ x ∈ S, (-1 : R) ^ x.1 := by
      simp_rw [Finset.sum_filter]; rw [← Finset.sum_product']; simp only [S, Finset.sum_filter]
    rw [hflat]
    by_cases hd0 : d = 0
    · subst hd0; refine Finset.sum_eq_zero fun x hx ↦ ?_
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.mem_antidiagonal, add_eq_zero] at hx
      obtain ⟨⟨hi, h10, h20⟩, hc, hdrop⟩ := hx
      rw [h10, compOfExponent_zero] at hc; rw [h20, compOfExponent_zero] at hdrop
      have hi_eq : x.1 = γ.length := by have := List.drop_eq_nil_iff.mp hdrop.symm; omega
      rw [hi_eq, List.take_length] at hc
      exact absurd (compWeight_eq_zero_iff.mp
        ((compWeight_reverse γ).symm.trans (compWeight_eq_of_coarsens hc).symm)) hγ
    · let v : ℕ+ := d.support.min' (Finsupp.support_nonempty_iff.mpr hd0)
      have hv_le : ∀ u ∈ d.support, v ≤ u := fun u hu ↦ Finset.min'_le _ u hu
      have hsupp_anti : ∀ {a b : ℕ+ →₀ ℕ}, a + b = d →
          (∀ u ∈ a.support, v ≤ u) ∧ (∀ u ∈ b.support, v ≤ u) := fun {a b} hab ↦
        ⟨fun u hu ↦ hv_le u (Finsupp.mem_support_iff.mpr <| by
          rw [← hab, Finsupp.add_apply]
          exact Nat.ne_of_gt (Nat.add_pos_left (Nat.pos_of_ne_zero
            (Finsupp.mem_support_iff.mp hu)) _)),
         fun u hu ↦ hv_le u (Finsupp.mem_support_iff.mpr <| by
          rw [← hab, Finsupp.add_apply]
          exact Nat.ne_of_gt (Nat.add_pos_right _ (Nat.pos_of_ne_zero
            (Finsupp.mem_support_iff.mp hu))))⟩
      have hbv_of : ∀ {z : ℕ × (ℕ+ →₀ ℕ) × (ℕ+ →₀ ℕ)},
          z.2.1 + z.2.2 = d → compOfExponent z.2.2 = γ.drop z.1 → z.2.2 v ≠ 0 →
          ∃ hz : z.1 < γ.length, z.2.2 v = (γ[z.1] : ℕ) ∧
            compOfExponent (z.2.2.erase v) = γ.drop (z.1 + 1) := fun {z} hab hdrop hnz ↦ by
        rw [compOfExponent_eq_cons_erase (hsupp_anti hab).2 (Nat.pos_of_ne_zero hnz)] at hdrop
        have hlt : z.1 < γ.length := by
          by_contra hge; rw [List.drop_eq_nil_of_le (by omega)] at hdrop; simp at hdrop
        rw [List.drop_eq_getElem_cons hlt] at hdrop
        exact ⟨hlt, congrArg PNat.val (List.cons.inj hdrop).1, (List.cons.inj hdrop).2⟩
      rw [← Finset.sum_filter_add_sum_filter_not S (fun x ↦ x.2.2 v = 0)]
      have hbij : (∑ x ∈ S.filter (fun x ↦ ¬ x.2.2 v = 0), (-1 : R) ^ x.1) =
          ∑ y ∈ S.filter (fun y ↦ y.2.2 v = 0), -((-1 : R) ^ y.1) := by
        refine Finset.sum_bij
          (fun x _ ↦ (x.1 + 1, (x.2.1 + Finsupp.single v (x.2.2 v), x.2.2.erase v)))
          (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ hEq ↦ ?_) (fun y hy ↦ ?_) (fun _ _ ↦ by ring)
        · simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
            Finset.mem_antidiagonal] at hx ⊢
          obtain ⟨⟨⟨hi, hab⟩, hc, hdrop⟩, hbv⟩ := hx
          obtain ⟨hlt, hbv_eq, htail⟩ := hbv_of hab hdrop hbv
          have htake : (γ.take (x.1 + 1)).reverse = γ[x.1] :: (γ.take x.1).reverse := by
            rw [List.take_succ_eq_append_getElem hlt, List.reverse_append, List.reverse_singleton,
              List.singleton_append]
          refine ⟨⟨⟨by omega, by rw [add_assoc, Finsupp.single_add_erase, hab]⟩, ?_, htail⟩,
            Finsupp.erase_same⟩
          rw [htake, hbv_eq]; exact coarsens_add_head γ[x.1] (hsupp_anti hab).1 hc
        · simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_antidiagonal] at hx₁ hx₂
          have hi : x₁.1 = x₂.1 := Nat.succ.inj (congrArg Prod.fst hEq)
          have her_eq : x₁.2.2.erase v = x₂.2.2.erase v :=
            congrArg Prod.snd (congrArg Prod.snd hEq)
          obtain ⟨_, hv₁, _⟩ := hbv_of hx₁.1.1.2 hx₁.1.2.2 hx₁.2
          obtain ⟨_, hv₂, _⟩ := hbv_of hx₂.1.1.2 hx₂.1.2.2 hx₂.2
          have hb_eq : x₁.2.2 = x₂.2.2 := by
            rw [← Finsupp.single_add_erase v x₁.2.2, ← Finsupp.single_add_erase v x₂.2.2,
              her_eq, hv₁, hv₂]; simp [hi]
          exact Prod.ext hi (Prod.ext
            (add_right_cancel (hx₁.1.1.2.trans (hb_eq ▸ hx₂.1.1.2.symm))) hb_eq)
        · simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
            Finset.mem_antidiagonal] at hy ⊢
          obtain ⟨⟨⟨hi_lt, hab⟩, hc, hdrop⟩, hbv0⟩ := hy
          have hd_pos : 0 < d v :=
            Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Finset.min'_mem _ _))
          have hav_pos : 0 < y.2.1 v := by
            have := congrArg (fun f : ℕ+ →₀ ℕ ↦ f v) hab
            simp only [Finsupp.add_apply, hbv0, add_zero] at this; omega
          obtain ⟨ha_le, hb_le⟩ := hsupp_anti hab
          have hi_pos : 0 < y.1 := by
            by_contra h0; rw [show y.1 = 0 by omega] at hc
            have hw := compWeight_eq_of_coarsens hc
            rw [compOfExponent_eq_cons_erase ha_le hav_pos, compWeight_cons] at hw
            simp only [List.take_zero, List.reverse_nil, compWeight_nil] at hw
            have : 0 < (Nat.toPNat (y.2.1 v) hav_pos : ℕ) := hav_pos; omega
          let j := y.1 - 1; have hj_lt : j < γ.length := by omega
          have hy1 : y.1 = j + 1 := by omega
          rw [show (γ.take y.1).reverse = γ[j] :: (γ.take j).reverse by
            rw [hy1, List.take_succ_eq_append_getElem hj_lt, List.reverse_append,
              List.reverse_singleton, List.singleton_append]] at hc
          obtain ⟨hle_c, hc'⟩ := coarsens_sub_head ha_le hav_pos hc
          let a' := Finsupp.single v (y.2.1 v - (γ[j] : ℕ)) + y.2.1.erase v
          let b' := Finsupp.single v (γ[j] : ℕ) + y.2.2
          have hb_er : ∀ u ∈ y.2.2.support, v < u := fun u hu ↦
            lt_of_le_of_ne (hb_le u hu) fun hEq ↦ Finsupp.mem_support_iff.mp hu (hEq ▸ hbv0)
          have hb'v : b' v = (γ[j] : ℕ) := by simp [b', hbv0]
          have hb'_er : b'.erase v = y.2.2 := by
            ext u; by_cases huv : u = v
            · subst huv; simp [hbv0]
            · rw [Finsupp.erase_ne huv, Finsupp.add_apply, Finsupp.single_eq_of_ne huv, zero_add]
          have ha'_add : a' + Finsupp.single v (b' v) = y.2.1 := by
            rw [hb'v]
            change Finsupp.single v (y.2.1 v - (γ[j] : ℕ)) + y.2.1.erase v +
              Finsupp.single v (γ[j] : ℕ) = y.2.1
            rw [add_right_comm, ← Finsupp.single_add, Nat.sub_add_cancel hle_c,
              Finsupp.single_add_erase]
          refine ⟨(j, (a', b')), ⟨⟨⟨by omega, ?_⟩, hc', ?_⟩, ?_⟩,
            Prod.ext hy1.symm (Prod.ext ha'_add hb'_er)⟩
          · calc a' + b' = a' + Finsupp.single v (b' v) + y.2.2 := by rw [hb'v]; dsimp [b']; abel
              _ = d := by rw [ha'_add, hab]
          · rw [compOfExponent_single_add hb_er, hdrop, hy1, ← List.drop_eq_getElem_cons hj_lt]
          · rw [hb'v]; exact (γ[j]).ne_zero
      rw [hbij, Finset.sum_neg_distrib, add_neg_cancel]

private lemma length_eq_card_desPositions_add_one :
    ∀ {γ : List ℕ+}, γ ≠ [] → γ.length = (desPositions γ).card + 1
  | [], h => absurd rfl h
  | [_], _ => by rfl
  | a :: b :: rest, _ => by
    have hnot : (a : ℕ) ∉ (desPositions (b :: rest)).image (· + (a : ℕ)) := fun hm ↦ by
      rcases Finset.mem_image.mp hm with ⟨x, hx, _⟩
      have := (pos_lt_of_mem_desPositions hx).1; omega
    rw [desPositions_cons_cons, Finset.card_insert_of_notMem hnot,
      Finset.card_image_of_injective _ (add_left_injective (a : ℕ)),
      List.length_cons, length_eq_card_desPositions_add_one (List.cons_ne_nil _ _)]

private def desWord (T : Finset ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => if i + 1 ∈ T then desWord T i else desWord T i + 1

private lemma desPositions_descentComp_desWord (n : ℕ) {T : Finset ℕ}
    (hT : T ⊆ Finset.Ioo 0 n) :
    desPositions (descentComp (fun i : Fin n ↦ desWord T i.1)) = T := by
  ext m; rw [mem_desPositions_descentComp_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨i, _, rfl, hnot⟩
    change ¬ (desWord T i.1 < desWord T (i.1 + 1)) at hnot
    rw [desWord] at hnot; split_ifs at hnot with hm <;> [exact hm; omega]
  · intro hm; rcases Finset.mem_Ioo.mp (hT hm) with ⟨hm0, hmn⟩
    refine ⟨⟨m - 1, by omega⟩, by dsimp; omega, by dsimp; omega, ?_⟩
    change ¬ (desWord T (m - 1) < desWord T (m - 1 + 1)); rw [show m - 1 + 1 = m by omega]
    conv in desWord T m => rw [show m = (m - 1) + 1 by omega, desWord]
    rw [ite_eq_left (by simpa [show m - 1 + 1 = m by omega] using hm)]; omega

private lemma sum_powerset_neg_one_pow {R : Type*} [CommRing R] (D : Finset ℕ) :
    (∑ U ∈ D.powerset, (-1 : R) ^ U.card) = if D = ∅ then 1 else 0 := by
  induction D using Finset.induction_on with
  | empty => simp
  | insert x s hx _ =>
    rw [Finset.powerset_insert, Finset.sum_union (Finset.disjoint_left.mpr fun U h1 h2 ↦ by
      rcases Finset.mem_image.mp h2 with ⟨V, _, rfl⟩
      exact hx (Finset.mem_powerset.mp h1 (Finset.mem_insert_self x V))),
      Finset.sum_image (fun U hU V hV hEq ↦ by
        have hxU : x ∉ U := fun h ↦ hx (Finset.mem_powerset.mp hU h)
        have hxV : x ∉ V := fun h ↦ hx (Finset.mem_powerset.mp hV h)
        simpa [Finset.erase_insert hxU, Finset.erase_insert hxV] using
          congrArg (fun W ↦ W.erase x) hEq)]
    have hsum2 : (∑ U ∈ s.powerset, (-1 : R) ^ (insert x U).card) =
        -(∑ U ∈ s.powerset, (-1 : R) ^ U.card) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun U hU ↦ ?_
      rw [Finset.card_insert_of_notMem (fun h ↦ hx (Finset.mem_powerset.mp hU h)), pow_succ]; ring
    rw [hsum2, add_neg_cancel, ite_eq_right (Finset.insert_ne_empty x s)]

/-- **Antipode on the fundamental basis**: $S(F_\alpha) = (-1)^{|\alpha|} F_{\alpha^{\mathrm{c}}}$.
-/
theorem antipode_fundamentalQSymAlg {R : Type*} [CommRing R] (α : List ℕ+) :
    HopfAlgebra.antipode R (fundamentalQSymAlg α : QSymAlgebra R) =
      (-1 : R) ^ compWeight α • fundamentalQSymAlg (conjugateComp α) := by
  classical
  by_cases hα : α = []
  · subst hα; rw [fundamentalQSymAlg_nil, ← one_eq_monomialQSymAlg_nil, antipode_one]
    simp [← one_eq_monomialQSymAlg_nil]
  · let n := compWeight α
    have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ hα (compWeight_eq_zero_iff.mp h0)
    apply ext_coeffMAlg; intro β
    rw [fundamentalQSymAlg_def α, map_sum, map_sum, map_smul, coeffMAlg_fundamentalQSymAlg,
      smul_eq_mul]
    simp only [antipode_monomialQSymAlg, map_smul, map_sum, coeffMAlg_monomialQSymAlg, smul_eq_mul]
    by_cases hwβ : compWeight β = n
    · let L : Finset ℕ := desPositions α ∪ (desPositions β).image (n - ·)
      have hL_sub : L ⊆ Finset.Ioo 0 n := fun m hm ↦ by
        rcases Finset.mem_union.mp hm with hm1 | hm2
        · exact Finset.mem_Ioo.mpr (pos_lt_of_mem_desPositions hm1)
        · rcases Finset.mem_image.mp hm2 with ⟨x, hx, rfl⟩
          have := pos_lt_of_mem_desPositions hx; rw [hwβ] at this
          exact Finset.mem_Ioo.mpr ⟨by omega, by omega⟩
      have hterm : ∀ γ ∈ (compsOfWeight n).filter (fun γ ↦ Coarsens γ α),
          (-1 : R) ^ γ.length * (∑ x ∈ coarsenings γ.reverse, if x = β then (1 : R) else 0) =
            if Coarsens γ.reverse β then (-1 : R) ^ γ.length else 0 := fun γ _ ↦ by
        by_cases hcr : Coarsens γ.reverse β
        · rw [Finset.sum_eq_single β (fun _ _ hne ↦ ite_eq_right hne)
            (fun h ↦ absurd (mem_coarsenings_iff.mpr hcr) h), ite_eq_left rfl, mul_one,
            ite_eq_left hcr]
        · rw [Finset.sum_eq_zero fun x hx ↦ ite_eq_right fun hEq ↦ by
            subst hEq; exact hcr (mem_coarsenings_iff.mp hx), mul_zero, ite_eq_right hcr]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      let D : Finset ℕ := Finset.Ioo 0 n \ L
      have hU_props : ∀ {U : Finset ℕ}, U ∈ D.powerset →
          L ∪ U ⊆ Finset.Ioo 0 n ∧ Disjoint L U := fun {U} hU ↦
        ⟨Finset.union_subset hL_sub ((Finset.mem_powerset.mp hU).trans Finset.sdiff_subset),
         Finset.disjoint_left.mpr fun _ hxL hxU ↦
          (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hU hxU)).2 hxL⟩
      have hbij : (∑ γ ∈ ((compsOfWeight n).filter (fun γ ↦ Coarsens γ α)).filter
            (fun γ ↦ Coarsens γ.reverse β), (-1 : R) ^ γ.length) =
          ∑ U ∈ D.powerset, (-1 : R) ^ (L.card + 1) * (-1 : R) ^ U.card := by
        symm; refine Finset.sum_bij
          (fun U _ ↦ descentComp (fun i : Fin n ↦ desWord (L ∪ U) i.1))
          (fun U hU ↦ ?_) (fun U₁ hU₁ U₂ hU₂ hEq ↦ ?_) (fun γ hγ ↦ ?_) (fun U hU ↦ ?_)
        · rw [Finset.mem_filter, Finset.mem_filter, mem_compsOfWeight_iff,
            coarsens_iff_desPositions, coarsens_iff_desPositions, compWeight_reverse,
            desPositions_reverse, compWeight_descentComp,
            desPositions_descentComp_desWord n (hU_props hU).1, hwβ]
          refine ⟨⟨rfl, rfl, Finset.subset_union_left.trans Finset.subset_union_left⟩, rfl,
            fun m hm ↦ ?_⟩
          have hm_b := pos_lt_of_mem_desPositions hm; rw [hwβ] at hm_b
          exact Finset.mem_image.mpr ⟨n - m, Finset.subset_union_left
            (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨m, hm, rfl⟩)), by omega⟩
        · have hd_eq : L ∪ U₁ = L ∪ U₂ := by
            rw [← desPositions_descentComp_desWord n (hU_props hU₁).1,
              ← desPositions_descentComp_desWord n (hU_props hU₂).1, hEq]
          calc U₁ = (L ∪ U₁) \ L := (Finset.union_sdiff_cancel_left (hU_props hU₁).2).symm
            _ = (L ∪ U₂) \ L := by rw [hd_eq]
            _ = U₂ := Finset.union_sdiff_cancel_left (hU_props hU₂).2
        · simp only [Finset.mem_filter, mem_compsOfWeight_iff, coarsens_iff_desPositions,
            compWeight_reverse, desPositions_reverse] at hγ
          obtain ⟨⟨hwt, _, hsubα⟩, _, hsubβ⟩ := hγ
          have hγ_sub : desPositions γ ⊆ Finset.Ioo 0 n := fun m hm ↦ by
            have := pos_lt_of_mem_desPositions hm; rw [hwt] at this; exact Finset.mem_Ioo.mpr this
          have hL_γ : L ⊆ desPositions γ := Finset.union_subset hsubα fun m hm ↦ by
            rcases Finset.mem_image.mp hm with ⟨x, hx, rfl⟩
            have hx_b := pos_lt_of_mem_desPositions hx; rw [hwβ] at hx_b
            rcases Finset.mem_image.mp (hsubβ hx) with ⟨y, hy, _⟩
            have hy_b := pos_lt_of_mem_desPositions hy; rw [hwt] at hy_b
            rwa [show n - x = y by omega]
          refine ⟨desPositions γ \ L, Finset.mem_powerset.mpr
            (Finset.sdiff_subset_sdiff hγ_sub (Subset.refl _)),
            eq_of_compWeight_eq_of_desPositions_eq (by rw [compWeight_descentComp, hwt]) ?_⟩
          rw [Finset.union_sdiff_of_subset hL_γ, desPositions_descentComp_desWord n hγ_sub]
        · have hne : descentComp (fun i : Fin n ↦ desWord (L ∪ U) i.1) ≠ [] := by
            rw [ne_eq, descentComp_eq_nil_iff]; omega
          rw [length_eq_card_desPositions_add_one hne,
            desPositions_descentComp_desWord n (hU_props hU).1,
            Finset.card_union_of_disjoint (hU_props hU).2]; ring
      rw [hbij, ← Finset.mul_sum, sum_powerset_neg_one_pow]
      have hD_iff : D = ∅ ↔ Coarsens β (conjugateComp α) := by
        change Finset.Ioo 0 n \ L = ∅ ↔ Coarsens β (conjugateComp α)
        rw [Finset.sdiff_eq_empty_iff_subset, coarsens_iff_desPositions, compWeight_conjugateComp,
          desPositions_conjugateComp]
        refine ⟨fun hsub ↦ ⟨hwβ, fun m hm ↦ ?_⟩, fun ⟨_, hsub⟩ m hm ↦ ?_⟩
        · rw [Finset.mem_sdiff] at hm
          rcases Finset.mem_Ioo.mp hm.1 with ⟨hm0, hmn⟩
          have hm_mem : n - m ∈ Finset.Ioo 0 n := Finset.mem_Ioo.mpr ⟨by omega, by omega⟩
          rcases Finset.mem_union.mp (hsub hm_mem) with h1 | h2
          · exact absurd (Finset.mem_image.mpr ⟨n - m, h1, by omega⟩) hm.2
          · rcases Finset.mem_image.mp h2 with ⟨x, hx, _⟩
            have hx_b := pos_lt_of_mem_desPositions hx; rw [hwβ] at hx_b
            rwa [show m = x by omega]
        · by_cases hmα : m ∈ desPositions α
          · exact Finset.mem_union_left _ hmα
          · rcases Finset.mem_Ioo.mp hm with ⟨hm0, hmn⟩
            have hm_diff : n - m ∈ Finset.Ioo 0 n \ (desPositions α).image (n - ·) := by
              refine Finset.mem_sdiff.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, fun himg ↦ ?_⟩
              rcases Finset.mem_image.mp himg with ⟨x, hx, _⟩
              have := pos_lt_of_mem_desPositions hx; exact hmα (by rwa [show m = x by omega])
            exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨n - m, hsub hm_diff, by omega⟩)
      by_cases hc : Coarsens β (conjugateComp α)
      · have hD : D = ∅ := hD_iff.mpr hc
        have hL_eq : L = Finset.Ioo 0 n :=
          Finset.Subset.antisymm hL_sub (Finset.sdiff_eq_empty_iff_subset.mp hD)
        rw [ite_eq_left hD, ite_eq_left hc, mul_one, mul_one,
          show L.card + 1 = n by rw [hL_eq, Nat.card_Ioo]; omega]
      · rw [ite_eq_right (mt hD_iff.mp hc), ite_eq_right hc, mul_zero, mul_zero]
    · have hnc : ¬ Coarsens β (conjugateComp α) := fun hc ↦
        hwβ ((compWeight_eq_of_coarsens hc).symm.trans (compWeight_conjugateComp α))
      rw [ite_eq_right hnc, mul_zero]; refine Finset.sum_eq_zero fun γ hγ ↦ ?_
      have hγ_wt : compWeight γ = n := mem_compsOfWeight_iff.mp (Finset.mem_filter.mp hγ).1
      rw [Finset.sum_eq_zero fun x hx ↦ ite_eq_right fun hEq ↦ hwβ <| by
        rw [← hEq, compWeight_eq_of_coarsens (mem_coarsenings_iff.mp hx), compWeight_reverse,
          hγ_wt], mul_zero]

/-- **Involutivity of the antipode on `QSymAlgebra R`**: $S(S(x)) = x$. -/
theorem antipode_antipode {R : Type*} [CommRing R] (x : QSymAlgebra R) :
    HopfAlgebra.antipode R (HopfAlgebra.antipode R x) = x := by
  suffices h : (HopfAlgebra.antipode R).comp (HopfAlgebra.antipode R) =
      (LinearMap.id : QSymAlgebra R →ₗ[R] QSymAlgebra R) from LinearMap.congr_fun h x
  apply (basisFundamentalAlg R).ext; intro α
  simp only [basisFundamentalAlg_apply, LinearMap.comp_apply, LinearMap.id_apply,
    antipode_fundamentalQSymAlg, map_smul, compWeight_conjugateComp, conjugateComp_conjugateComp,
    smul_smul, ← pow_add, ← two_mul, even_two_mul, Even.neg_one_pow, one_smul]

end AntipodeFormulas

end NSym
