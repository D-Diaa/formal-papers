/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.SetTheory.Ordinal.PosetRank
public import Mathlib.Algebra.Module.Submodule.Lattice

import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Tactic.Positivity

/-!
# Ordinal Rank of Dual Subgroup and Submodule Lattices

This module formalizes the first-coordinate slice `PaperLib.AddSubgroup.kerSnd` and
second-coordinate projection `PaperLib.AddSubgroup.rangeSnd` for additive subgroups of a direct
product $G \times H$, proves coordinate reconstruction and preservation of dual subgroup lattice
well-foundedness under direct products, establishes by Euclidean descent that the dual subgroup and
$\mathbb{Z}$-submodule lattices of $\mathbb{Z}$ and $\mathbb{Z} \times \mathbb{Z}$ (the lattice
of marked quotients of $\mathbb{Z}^2$) are well-founded, and proves via dyadic test subgroups that
the element rank of $\bot$ is $\omega \cdot 2$ and the ordinal rank of the dual subgroup and
submodule lattices of $\mathbb{Z} \times \mathbb{Z}$ is $\omega \cdot 2 + 1$. All results are
proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.AddSubgroup.kerSnd`, `PaperLib.AddSubgroup.rangeSnd`: first-coordinate slice and
  second-coordinate projection on `AddSubgroup (G × H)`.
- `PaperLib.AddSubgroup.rectSubgroup`, `PaperLib.AddSubgroup.lineSubgroup`: dyadic rectangular and
  line test subgroups of $\mathbb{Z} \times \mathbb{Z}$.

## Main results

- `PaperLib.AddSubgroup.eq_of_kerSnd_eq_of_rangeSnd_eq`,
  `PaperLib.AddSubgroup.instWellFoundedLTOrderDualAddSubgroupProd`: coordinate reconstruction and
  preservation of `WellFoundedLT` on dual subgroup lattices under binary products.
- `PaperLib.AddSubgroup.instWellFoundedLTOrderDualAddSubgroupInt`,
  `PaperLib.AddSubgroup.wellFoundedLT_orderDual_addSubgroup_int_prod`,
  `PaperLib.Submodule.instWellFoundedLTOrderDualSubmoduleIntProd`: well-foundedness of the dual
  lattices of additive subgroups of $\mathbb{Z}$ and of additive subgroups and
  $\mathbb{Z}$-submodules of $\mathbb{Z} \times \mathbb{Z}$.
- `PaperLib.AddSubgroup.rank_bot_addSubgroup_int_prod`,
  `PaperLib.Order.posetRank_orderDual_addSubgroup_int_prod`,
  `PaperLib.Submodule.rank_bot_submodule_int_prod`,
  `PaperLib.Order.posetRank_orderDual_submodule_int_prod`: the element rank of $\bot$ is
  $\omega \cdot 2$ and the ordinal rank of the dual subgroup and submodule lattices of
  $\mathbb{Z} \times \mathbb{Z}$ is $\omega \cdot 2 + 1$.

## References

* [A. S. Kechris, *Classical Descriptive Set Theory*][kechris1995] (1995), Graduate Texts in
  Mathematics 156, Springer-Verlag, New York, Appendix B & Section 34, ISBN 0-387-94374-9,
  doi:10.1007/978-1-4612-4190-4, MR1321597.
* [B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*][davey_priestley] (2002),
  2nd ed., Cambridge University Press, New York, Chapters 1--2 & 7, ISBN 0-521-78451-4,
  doi:10.1017/CBO9780511809088, MR1902334.

## Tags

ordinal rank, subgroup lattice, submodule lattice, well-founded order, marked quotients
-/

public section

namespace PaperLib

section CoordinateSliceAndProjection

namespace AddSubgroup

variable {G H : Type*} [AddGroup G] [AddGroup H]

/-- Let $G$ and $H$ be additive groups. For an additive subgroup $N \le G \times H$, its
first-coordinate slice is the pullback of $N$ along $x \mapsto (x, 0)$. -/
def kerSnd (N : _root_.AddSubgroup (G × H)) : _root_.AddSubgroup G :=
  N.comap (AddMonoidHom.inl G H)

/-- Identification of `PaperLib.AddSubgroup.kerSnd` with the subgroup pullback along
`AddMonoidHom.inl G H`. -/
theorem kerSnd_eq_comap (N : _root_.AddSubgroup (G × H)) :
    kerSnd N = N.comap (AddMonoidHom.inl G H) := by
  rw [kerSnd]

/-- An element $x \in G$ belongs to `PaperLib.AddSubgroup.kerSnd N` if and only if
$(x, 0) \in N$. -/
@[simp, grind =]
theorem mem_kerSnd {N : _root_.AddSubgroup (G × H)} {x : G} :
    x ∈ kerSnd N ↔ (x, (0 : H)) ∈ N :=
  Iff.rfl

/-- The first-coordinate slice of the bottom subgroup $\bot \le G \times H$ is $\bot$. -/
@[simp, grind =]
theorem kerSnd_bot : kerSnd (⊥ : _root_.AddSubgroup (G × H)) = ⊥ := by
  ext x
  simp

/-- The first-coordinate slice of the top subgroup $\top \le G \times H$ is $\top$. -/
@[simp, grind =]
theorem kerSnd_top : kerSnd (⊤ : _root_.AddSubgroup (G × H)) = ⊤ := by
  ext x
  simp

/-- The first-coordinate slice of the infimum of two subgroups is the infimum of their slices. -/
@[simp]
theorem kerSnd_inf (N M : _root_.AddSubgroup (G × H)) :
    kerSnd (N ⊓ M) = kerSnd N ⊓ kerSnd M :=
  _root_.AddSubgroup.comap_inf _ _ _

/-- Let $G$ and $H$ be additive groups. For an additive subgroup $N \le G \times H$, its
second-coordinate projection is the image of $N$ under $(x, y) \mapsto y$. -/
def rangeSnd (N : _root_.AddSubgroup (G × H)) : _root_.AddSubgroup H :=
  N.map (AddMonoidHom.snd G H)

/-- Identification of `PaperLib.AddSubgroup.rangeSnd` with the subgroup image along
`AddMonoidHom.snd G H`. -/
theorem rangeSnd_eq_map (N : _root_.AddSubgroup (G × H)) :
    rangeSnd N = N.map (AddMonoidHom.snd G H) := by
  rw [rangeSnd]

/-- An element $y \in H$ belongs to `PaperLib.AddSubgroup.rangeSnd N` if and only if there exists
$p \in N$ with second coordinate $p.2 = y$. -/
theorem mem_rangeSnd {N : _root_.AddSubgroup (G × H)} {y : H} :
    y ∈ rangeSnd N ↔ ∃ p ∈ N, p.2 = y :=
  _root_.AddSubgroup.mem_map

/-- The second-coordinate projection of the bottom subgroup $\bot \le G \times H$ is $\bot$. -/
@[simp, grind =]
theorem rangeSnd_bot : rangeSnd (⊥ : _root_.AddSubgroup (G × H)) = ⊥ := by
  ext y
  simp [mem_rangeSnd, eq_comm]

/-- The second-coordinate projection of the top subgroup $\top \le G \times H$ is $\top$. -/
@[simp, grind =]
theorem rangeSnd_top : rangeSnd (⊤ : _root_.AddSubgroup (G × H)) = ⊤ := by
  ext y
  simp only [mem_rangeSnd, _root_.AddSubgroup.mem_top, true_and, iff_true]
  exact ⟨(0, y), rfl⟩

/-- The second-coordinate projection of the supremum of two subgroups is the supremum of their
projections. -/
@[simp]
theorem rangeSnd_sup (N M : _root_.AddSubgroup (G × H)) :
    rangeSnd (N ⊔ M) = rangeSnd N ⊔ rangeSnd M :=
  _root_.AddSubgroup.map_sup _ _ _

/-- The first-coordinate slice map `PaperLib.AddSubgroup.kerSnd` is monotone with respect to
subgroup inclusion. -/
theorem kerSnd_mono : Monotone (kerSnd (G := G) (H := H)) :=
  fun _ _ h ↦ _root_.AddSubgroup.comap_mono h

/-- Monotonicity of `PaperLib.AddSubgroup.kerSnd` under subgroup inclusion, for `gcongr`. -/
@[gcongr]
theorem kerSnd_le_kerSnd {N M : _root_.AddSubgroup (G × H)} (h : N ≤ M) :
    kerSnd N ≤ kerSnd M :=
  kerSnd_mono h

/-- The second-coordinate projection map `PaperLib.AddSubgroup.rangeSnd` is monotone with respect
to subgroup inclusion. -/
theorem rangeSnd_mono : Monotone (rangeSnd (G := G) (H := H)) :=
  fun _ _ h ↦ _root_.AddSubgroup.map_mono h

/-- Monotonicity of `PaperLib.AddSubgroup.rangeSnd` under subgroup inclusion, for `gcongr`. -/
@[gcongr]
theorem rangeSnd_le_rangeSnd {N M : _root_.AddSubgroup (G × H)} (h : N ≤ M) :
    rangeSnd N ≤ rangeSnd M :=
  rangeSnd_mono h

/-- Let $G$ and $H$ be additive groups. If $N \le M$ are additive subgroups of $G \times H$ with
the same first-coordinate slice `PaperLib.AddSubgroup.kerSnd` and the same second-coordinate
projection `PaperLib.AddSubgroup.rangeSnd`, then $N = M$. -/
theorem eq_of_kerSnd_eq_of_rangeSnd_eq {N M : _root_.AddSubgroup (G × H)} (hNM : N ≤ M)
    (h1 : kerSnd N = kerSnd M) (h2 : rangeSnd N = rangeSnd M) : N = M := by
  refine le_antisymm hNM fun p hp ↦ ?_
  have hp2 : p.2 ∈ rangeSnd M := mem_rangeSnd.mpr ⟨p, hp, rfl⟩
  rw [← h2] at hp2
  rcases mem_rangeSnd.mp hp2 with ⟨q, hqN, hqp⟩
  have hdiff : (p.1 - q.1, (0 : H)) ∈ M := by
    have hsub : (p.1 - q.1, (0 : H)) = p - q :=
      Prod.ext rfl (sub_eq_zero.mpr hqp.symm).symm
    rw [hsub]
    exact M.sub_mem hp (hNM hqN)
  have h1' : (p.1 - q.1, (0 : H)) ∈ N := by
    rw [← mem_kerSnd, h1, mem_kerSnd]
    exact hdiff
  have hsum : p = (p.1 - q.1, (0 : H)) + q :=
    Prod.ext (sub_add_cancel p.1 q.1).symm ((zero_add q.2).trans hqp).symm
  rw [hsum]
  exact N.add_mem h1' hqN

/-- An additive subgroup $N \le G \times H$ is trivial if and only if both `kerSnd N = ⊥` and
`rangeSnd N = ⊥`. -/
theorem eq_bot_iff_kerSnd_eq_bot_and_rangeSnd_eq_bot {N : _root_.AddSubgroup (G × H)} :
    N = ⊥ ↔ kerSnd N = ⊥ ∧ rangeSnd N = ⊥ :=
  ⟨fun h ↦ h ▸ ⟨kerSnd_bot, rangeSnd_bot⟩, fun ⟨h1, h2⟩ ↦
    (eq_of_kerSnd_eq_of_rangeSnd_eq bot_le (kerSnd_bot.trans h1.symm)
      (rangeSnd_bot.trans h2.symm)).symm⟩

/-- Let $G$ and $H$ be additive groups. If $N < M$ is a strict inclusion of additive subgroups of
$G \times H$, then either `PaperLib.AddSubgroup.kerSnd N < PaperLib.AddSubgroup.kerSnd M` or
`PaperLib.AddSubgroup.rangeSnd N < PaperLib.AddSubgroup.rangeSnd M`. -/
theorem kerSnd_lt_or_rangeSnd_lt_of_lt {N M : _root_.AddSubgroup (G × H)} (hNM : N < M) :
    kerSnd N < kerSnd M ∨ rangeSnd N < rangeSnd M := by
  obtain h1 | h1 := (kerSnd_mono hNM.le).eq_or_lt
  · obtain h2 | h2 := (rangeSnd_mono hNM.le).eq_or_lt
    · exact False.elim (hNM.ne (eq_of_kerSnd_eq_of_rangeSnd_eq hNM.le h1 h2))
    · exact Or.inr h2
  · exact Or.inl h1

/-- If the dual subgroup lattices of $G$ and $H$ are well-founded under reverse inclusion, then so
is the dual subgroup lattice of $G \times H$. -/
scoped instance instWellFoundedLTOrderDualAddSubgroupProd
    [WellFoundedLT (_root_.AddSubgroup G)ᵒᵈ] [WellFoundedLT (_root_.AddSubgroup H)ᵒᵈ] :
    WellFoundedLT (_root_.AddSubgroup (G × H))ᵒᵈ := by
  have hwf : WellFounded (Prod.Lex (· < · : (_root_.AddSubgroup G)ᵒᵈ → _ → Prop)
      (· < · : (_root_.AddSubgroup H)ᵒᵈ → _ → Prop)) :=
    WellFounded.prod_lex wellFounded_lt wellFounded_lt
  refine ⟨(Subrelation.wf (r := InvImage _ (fun N : (_root_.AddSubgroup (G × H))ᵒᵈ ↦
    (OrderDual.toDual (kerSnd (OrderDual.ofDual N)),
      OrderDual.toDual (rangeSnd (OrderDual.ofDual N))))) ?_ (InvImage.wf _ hwf)).apply⟩
  intro M N hMN
  dsimp only [InvImage]
  have hNM : OrderDual.ofDual N < OrderDual.ofDual M := hMN
  rcases kerSnd_lt_or_rangeSnd_lt_of_lt hNM with h1 | h2
  · exact Prod.Lex.left _ _ h1
  · obtain h1' | h1' := (kerSnd_mono hNM.le).eq_or_lt
    · rw [h1']
      exact Prod.Lex.right _ h2
    · exact Prod.Lex.left _ _ h1'

-- Sanity check: the diagonal subgroup of `ℤ × ℤ` has trivial `kerSnd` and full `rangeSnd`.
example :
    let D : _root_.AddSubgroup (ℤ × ℤ) :=
      { carrier := {p : ℤ × ℤ | p.1 = p.2}
        add_mem' := fun ha hb ↦ congrArg₂ (· + ·) ha hb
        zero_mem' := rfl
        neg_mem' := fun ha ↦ congrArg Neg.neg ha }
    kerSnd D = ⊥ ∧ rangeSnd D = ⊤ := by
  intro D
  refine ⟨?_, ?_⟩
  · ext x
    simp [D]
  · ext y
    simp only [_root_.AddSubgroup.mem_top, iff_true, mem_rangeSnd]
    exact ⟨(y, y), rfl, rfl⟩

end AddSubgroup

end CoordinateSliceAndProjection

section MarkedQuotientLatticeZ2Rank

private lemma pow_two_not_dvd_of_lt {m n : ℕ} (h : m < n) : ¬ ((2 ^ n : ℤ) ∣ (2 ^ m : ℤ)) := by
  intro hdvd
  have hlt : (2 ^ m : ℤ) < (2 ^ n : ℤ) := by
    exact_mod_cast Nat.pow_lt_pow_right (by omega : 1 < 2) h
  have hpos : (0 : ℤ) < (2 ^ m : ℤ) := by positivity
  have hle : (2 ^ n : ℤ) ≤ (2 ^ m : ℤ) := Int.le_of_dvd hpos hdvd
  omega

namespace AddSubgroup

/-- The dyadic rectangular additive subgroup of $\mathbb{Z} \times \mathbb{Z}$ consisting of pairs
$(x, y)$ with $2^a \mid x$ and $2^b \mid y$. -/
def rectSubgroup (a b : ℕ) : _root_.AddSubgroup (ℤ × ℤ) where
  carrier := {p : ℤ × ℤ | (2 ^ a : ℤ) ∣ p.1 ∧ (2 ^ b : ℤ) ∣ p.2}
  add_mem' ha hb := ⟨dvd_add ha.1 hb.1, dvd_add ha.2 hb.2⟩
  zero_mem' := ⟨dvd_zero _, dvd_zero _⟩
  neg_mem' ha := ⟨dvd_neg.mpr ha.1, dvd_neg.mpr ha.2⟩

/-- A pair $p \in \mathbb{Z} \times \mathbb{Z}$ belongs to `PaperLib.AddSubgroup.rectSubgroup a b`
if and only if $2^a \mid p.1$ and $2^b \mid p.2$. -/
theorem mem_rectSubgroup {a b : ℕ} {p : ℤ × ℤ} :
    p ∈ rectSubgroup a b ↔ (2 ^ a : ℤ) ∣ p.1 ∧ (2 ^ b : ℤ) ∣ p.2 := by
  rw [rectSubgroup]
  rfl

/-- Carrier set characterization of `PaperLib.AddSubgroup.rectSubgroup`. -/
@[norm_cast]
theorem coe_rectSubgroup (a b : ℕ) :
    ((rectSubgroup a b : _root_.AddSubgroup (ℤ × ℤ)) : Set (ℤ × ℤ)) =
      {p : ℤ × ℤ | (2 ^ a : ℤ) ∣ p.1 ∧ (2 ^ b : ℤ) ∣ p.2} := by
  ext p
  exact mem_rectSubgroup

/-- Monotonicity (antitonicity in exponents) of `PaperLib.AddSubgroup.rectSubgroup`, for
`gcongr`. -/
@[gcongr]
theorem rectSubgroup_le_rectSubgroup {a₁ a₂ b₁ b₂ : ℕ} (ha : a₂ ≤ a₁) (hb : b₂ ≤ b₁) :
    rectSubgroup a₁ b₁ ≤ rectSubgroup a₂ b₂ := by
  intro p hp
  rw [mem_rectSubgroup] at hp ⊢
  exact ⟨dvd_trans (pow_dvd_pow 2 ha) hp.1, dvd_trans (pow_dvd_pow 2 hb) hp.2⟩

/-- The dyadic line additive subgroup of $\mathbb{Z} \times \mathbb{Z}$ consisting of pairs
$(x, 0)$ with $2^a \mid x$. -/
def lineSubgroup (a : ℕ) : _root_.AddSubgroup (ℤ × ℤ) where
  carrier := {p : ℤ × ℤ | (2 ^ a : ℤ) ∣ p.1 ∧ p.2 = 0}
  add_mem' ha hb := ⟨dvd_add ha.1 hb.1, (add_zero (0 : ℤ)) ▸ congrArg₂ (· + ·) ha.2 hb.2⟩
  zero_mem' := ⟨dvd_zero _, rfl⟩
  neg_mem' ha := ⟨dvd_neg.mpr ha.1, neg_eq_zero.mpr ha.2⟩

/-- A pair $p \in \mathbb{Z} \times \mathbb{Z}$ belongs to `PaperLib.AddSubgroup.lineSubgroup a`
if and only if $2^a \mid p.1$ and $p.2 = 0$. -/
theorem mem_lineSubgroup {a : ℕ} {p : ℤ × ℤ} :
    p ∈ lineSubgroup a ↔ (2 ^ a : ℤ) ∣ p.1 ∧ p.2 = 0 := by
  rw [lineSubgroup]
  rfl

/-- Carrier set characterization of `PaperLib.AddSubgroup.lineSubgroup`. -/
@[norm_cast]
theorem coe_lineSubgroup (a : ℕ) :
    ((lineSubgroup a : _root_.AddSubgroup (ℤ × ℤ)) : Set (ℤ × ℤ)) =
      {p : ℤ × ℤ | (2 ^ a : ℤ) ∣ p.1 ∧ p.2 = 0} := by
  ext p
  exact mem_lineSubgroup

/-- The second-coordinate projection of every dyadic line subgroup
`PaperLib.AddSubgroup.lineSubgroup a` is $\bot$. -/
@[simp]
theorem rangeSnd_lineSubgroup (a : ℕ) : rangeSnd (lineSubgroup a) = ⊥ := by
  ext y
  simp only [mem_rangeSnd, mem_lineSubgroup, _root_.AddSubgroup.mem_bot]
  exact ⟨fun ⟨_, ⟨_, hp2⟩, hy⟩ ↦ hy.symm.trans hp2,
    fun hy ↦ ⟨(0, 0), ⟨dvd_zero _, rfl⟩, hy.symm⟩⟩

/-- An integer $x$ lies in `kerSnd (rectSubgroup a b)` if and only if $2^a \mid x$. -/
theorem mem_kerSnd_rectSubgroup (a b : ℕ) (x : ℤ) :
    x ∈ kerSnd (rectSubgroup a b) ↔ (2 ^ a : ℤ) ∣ x := by
  rw [mem_kerSnd, mem_rectSubgroup]
  exact and_iff_left (dvd_zero _)

/-- An integer $y$ lies in `rangeSnd (rectSubgroup a b)` if and only if $2^b \mid y$. -/
theorem mem_rangeSnd_rectSubgroup (a b : ℕ) (y : ℤ) :
    y ∈ rangeSnd (rectSubgroup a b) ↔ (2 ^ b : ℤ) ∣ y :=
  ⟨fun h ↦ by
    obtain ⟨p, hp, rfl⟩ := mem_rangeSnd.mp h
    exact (mem_rectSubgroup.mp hp).2,
   fun hy ↦ mem_rangeSnd.mpr ⟨(0, y), mem_rectSubgroup.mpr ⟨dvd_zero _, hy⟩, rfl⟩⟩

/-- An integer $x$ lies in `kerSnd (lineSubgroup a)` if and only if $2^a \mid x$. -/
theorem mem_kerSnd_lineSubgroup (a : ℕ) (x : ℤ) :
    x ∈ kerSnd (lineSubgroup a) ↔ (2 ^ a : ℤ) ∣ x := by
  rw [mem_kerSnd, mem_lineSubgroup]
  exact and_iff_left rfl

/-- For each fixed $a \in \mathbb{N}$, the map $b \mapsto \mathrm{rectSubgroup}\;a\;b$ is strictly
antitone with respect to subgroup inclusion. -/
theorem rectSubgroup_strictAnti_right (a : ℕ) : StrictAnti (rectSubgroup a) := by
  intro b₁ b₂ hb
  rw [lt_iff_le_not_ge]
  refine ⟨rectSubgroup_le_rectSubgroup le_rfl hb.le, fun hle ↦ ?_⟩
  have hmem : ((0 : ℤ), (2 ^ b₁ : ℤ)) ∈ rectSubgroup a b₁ :=
    mem_rectSubgroup.mpr ⟨dvd_zero _, dvd_rfl⟩
  exact pow_two_not_dvd_of_lt hb (mem_rectSubgroup.mp (hle hmem)).2

/-- For all $a, b \in \mathbb{N}$, `PaperLib.AddSubgroup.lineSubgroup a` is a strict subgroup of
`PaperLib.AddSubgroup.rectSubgroup a b`. -/
theorem lineSubgroup_lt_rectSubgroup (a b : ℕ) : lineSubgroup a < rectSubgroup a b := by
  rw [lt_iff_le_not_ge]
  refine ⟨fun p hp ↦ ?_, fun hle ↦ ?_⟩
  · rw [mem_lineSubgroup] at hp
    rw [mem_rectSubgroup]
    exact ⟨hp.1, hp.2 ▸ dvd_zero _⟩
  · have hmem : ((0 : ℤ), (2 ^ b : ℤ)) ∈ rectSubgroup a b :=
      mem_rectSubgroup.mpr ⟨dvd_zero _, dvd_rfl⟩
    have h0 : (2 ^ b : ℤ) = 0 := (mem_lineSubgroup.mp (hle hmem)).2
    exact (by positivity : (2 ^ b : ℤ) ≠ 0) h0

/-- The family $a \mapsto \mathrm{lineSubgroup}\;a$ is strictly antitone with respect to subgroup
inclusion. -/
theorem lineSubgroup_strictAnti : StrictAnti lineSubgroup := by
  intro a₁ a₂ ha
  rw [lt_iff_le_not_ge]
  refine ⟨fun p hp ↦ ?_, fun hle ↦ ?_⟩
  · rw [mem_lineSubgroup] at hp ⊢
    exact ⟨dvd_trans (pow_dvd_pow 2 ha.le) hp.1, hp.2⟩
  · have hmem : ((2 ^ a₁ : ℤ), (0 : ℤ)) ∈ lineSubgroup a₁ :=
      mem_lineSubgroup.mpr ⟨dvd_rfl, rfl⟩
    exact pow_two_not_dvd_of_lt ha (mem_lineSubgroup.mp (hle hmem)).1

/-- For every $a \in \mathbb{N}$, the trivial subgroup $\bot$ is strictly contained in
`PaperLib.AddSubgroup.lineSubgroup a`. -/
theorem bot_lt_lineSubgroup (a : ℕ) : (⊥ : _root_.AddSubgroup (ℤ × ℤ)) < lineSubgroup a := by
  rw [bot_lt_iff_ne_bot]
  intro hbot
  have hmem : ((2 ^ a : ℤ), (0 : ℤ)) ∈ lineSubgroup a :=
    mem_lineSubgroup.mpr ⟨dvd_rfl, rfl⟩
  rw [hbot, _root_.AddSubgroup.mem_bot, Prod.ext_iff] at hmem
  exact (by positivity : (2 ^ a : ℤ) ≠ 0) hmem.1

-- Non-degeneracy witnesses for dyadic subgroups in `ℤ × ℤ`.
example : ((2 : ℤ), (4 : ℤ)) ∈ rectSubgroup 1 2 ∧ ((2 : ℤ), (2 : ℤ)) ∉ rectSubgroup 1 2 := by
  simp only [mem_rectSubgroup]
  decide

example : ((2 : ℤ), (0 : ℤ)) ∈ lineSubgroup 1 ∧ ((2 : ℤ), (1 : ℤ)) ∉ lineSubgroup 1 := by
  simp only [mem_lineSubgroup]
  decide

/-- If $I < J$ are additive subgroups of $\mathbb{Z}$ and $n > 0$ belongs to $I$, then $J$
contains a strictly smaller positive integer $0 < k < n$. -/
theorem exists_pos_lt_mem_of_lt {I J : _root_.AddSubgroup ℤ} {n : ℕ} (hn : 0 < n)
    (hnI : (n : ℤ) ∈ I) (hIJ : I < J) : ∃ k : ℕ, 0 < k ∧ k < n ∧ (k : ℤ) ∈ J := by
  obtain ⟨x, hxJ, hxI⟩ := IsConcreteLE.exists_of_lt hIJ
  have hmod_mem : x % (n : ℤ) ∈ J := by
    rw [Int.emod_def]
    exact J.sub_mem hxJ (by simpa [mul_comm] using J.zsmul_mem (hIJ.le hnI) (x / (n : ℤ)))
  have hmod_not_mem : x % (n : ℤ) ∉ I := by
    intro hmem
    apply hxI
    have hdiv : x = x % (n : ℤ) + (n : ℤ) * (x / (n : ℤ)) := by
      have := Int.emod_def x (n : ℤ)
      omega
    rw [hdiv]
    exact I.add_mem hmem (by simpa [mul_comm] using I.zsmul_mem hnI (x / (n : ℤ)))
  have hmod_nonneg : 0 ≤ x % (n : ℤ) := Int.emod_nonneg x (by omega)
  have hmod_lt : x % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos x (by omega)
  have hmod_ne : x % (n : ℤ) ≠ 0 := by
    rintro h0
    exact hmod_not_mem (h0 ▸ I.zero_mem)
  refine ⟨(x % (n : ℤ)).toNat, by omega, by omega, ?_⟩
  simpa [Int.toNat_of_nonneg hmod_nonneg] using hmod_mem

/-- Every non-trivial additive subgroup $I \ne \bot$ of $\mathbb{Z}$ contains a positive integer
$n > 0$. -/
theorem exists_pos_mem_of_ne_bot {I : _root_.AddSubgroup ℤ} (hI : I ≠ ⊥) :
    ∃ n : ℕ, 0 < n ∧ (n : ℤ) ∈ I := by
  have hlt : (⊥ : _root_.AddSubgroup ℤ) < I := bot_lt_iff_ne_bot.mpr hI
  obtain ⟨x, hxI, hx0⟩ := IsConcreteLE.exists_of_lt hlt
  have hx0' : x ≠ 0 := by simpa using hx0
  refine ⟨x.natAbs, Int.natAbs_pos.mpr hx0', ?_⟩
  rcases Int.natAbs_eq x with h | h
  · exact h ▸ hxI
  · have : (x.natAbs : ℤ) = -x := by omega
    exact this ▸ I.neg_mem hxI

/-- Any additive subgroup $I \le \mathbb{Z}$ containing a positive integer $n > 0$ is accessible
under reverse strict inclusion in `(AddSubgroup ℤ)ᵒᵈ`. -/
theorem acc_toDual_addSubgroup_int_of_pos_mem (n : ℕ) {I : _root_.AddSubgroup ℤ}
    (hn : 0 < n) (hnI : (n : ℤ) ∈ I) :
    Acc (· < · : (_root_.AddSubgroup ℤ)ᵒᵈ → (_root_.AddSubgroup ℤ)ᵒᵈ → Prop)
      (OrderDual.toDual I) := by
  induction n using Nat.strong_induction_on generalizing I with
  | ind n ih =>
    refine Acc.intro (OrderDual.toDual I) fun J hJI ↦ ?_
    have hIJ : I < OrderDual.ofDual J := hJI
    obtain ⟨k, hk0, hkn, hkJ⟩ := exists_pos_lt_mem_of_lt hn hnI hIJ
    exact ih k hkn hk0 hkJ

/-- The dual lattice of additive subgroups of $\mathbb{Z}$ under reverse inclusion is
well-founded. -/
scoped instance instWellFoundedLTOrderDualAddSubgroupInt :
    WellFoundedLT (_root_.AddSubgroup ℤ)ᵒᵈ :=
  ⟨fun I ↦ Acc.intro I fun J hJI ↦ by
    have hIJ : OrderDual.ofDual I < OrderDual.ofDual J := hJI
    have hne : OrderDual.ofDual J ≠ ⊥ := (bot_le.trans_lt hIJ).ne'
    obtain ⟨n, hn0, hnJ⟩ := exists_pos_mem_of_ne_bot hne
    exact acc_toDual_addSubgroup_int_of_pos_mem n hn0 hnJ⟩

/-- The dual lattice of additive subgroups of $\mathbb{Z} \times \mathbb{Z}$ under reverse inclusion
is well-founded. -/
theorem wellFoundedLT_orderDual_addSubgroup_int_prod :
    WellFoundedLT (_root_.AddSubgroup (ℤ × ℤ))ᵒᵈ :=
  inferInstance

/-- If an additive subgroup $N \le \mathbb{Z} \times \mathbb{Z}$ satisfies
$a \in \mathrm{kerSnd}\;N$ and $b \in \mathrm{rangeSnd}\;N$ for positive integers $a, b > 0$ with
$a + b = s$, then the dual element rank of $N$ in `(AddSubgroup (ℤ × ℤ))ᵒᵈ` is strictly less than
$s$. -/
theorem rank_toDual_lt_of_pos_mem (s : ℕ) {N : _root_.AddSubgroup (ℤ × ℤ)} {a b : ℕ}
    (hs : a + b = s) (ha : 0 < a) (haN : (a : ℤ) ∈ kerSnd N)
    (hb : 0 < b) (hbN : (b : ℤ) ∈ rangeSnd N) :
    WellFounded.rank (· < ·) (OrderDual.toDual N) < (s : Ordinal.{0}) := by
  induction s using Nat.strong_induction_on generalizing N a b with
  | ind s ih =>
    rw [WellFounded.rank_eq]
    refine (Ordinal.iSup_le_iff.mpr ?_).trans_lt
      (Nat.cast_lt.mpr (by omega : s - 1 < s))
    rintro ⟨M, hMN⟩
    have hNM : N < OrderDual.ofDual M := hMN
    rw [Order.succ_le_iff]
    rcases kerSnd_lt_or_rangeSnd_lt_of_lt hNM with h1 | h2
    · obtain ⟨a', ha'0, ha'a, ha'M⟩ := exists_pos_lt_mem_of_lt ha haN h1
      have hlt := ih (a' + b) (by omega) rfl ha'0 ha'M hb (rangeSnd_mono hNM.le hbN)
      exact hlt.trans_le (Nat.cast_le.mpr (by omega))
    · obtain ⟨b', hb'0, hb'b, hb'M⟩ := exists_pos_lt_mem_of_lt hb hbN h2
      have hlt := ih (a + b') (by omega) rfl ha (kerSnd_mono hNM.le haN) hb'0 hb'M
      exact hlt.trans_le (Nat.cast_le.mpr (by omega))

/-- If $N \le \mathbb{Z} \times \mathbb{Z}$ has both `PaperLib.AddSubgroup.kerSnd N ≠ ⊥` and
`PaperLib.AddSubgroup.rangeSnd N ≠ ⊥`, then its element rank in `(AddSubgroup (ℤ × ℤ))ᵒᵈ` is
strictly less than $\omega$. -/
theorem rank_toDual_lt_omega0_of_ne_bot {N : _root_.AddSubgroup (ℤ × ℤ)}
    (h1 : kerSnd N ≠ ⊥) (h2 : rangeSnd N ≠ ⊥) :
    WellFounded.rank (· < ·) (OrderDual.toDual N) < Ordinal.omega0 := by
  obtain ⟨a, ha0, haN⟩ := exists_pos_mem_of_ne_bot h1
  obtain ⟨b, hb0, hbN⟩ := exists_pos_mem_of_ne_bot h2
  exact (rank_toDual_lt_of_pos_mem (a + b) rfl ha0 haN hb0 hbN).trans
    (Ordinal.natCast_lt_omega0 (a + b))

private lemma rank_toDual_le_omega0_add_of_proj_pair
    {f g : _root_.AddSubgroup (ℤ × ℤ) → _root_.AddSubgroup ℤ} (hf : Monotone f) (hg : Monotone g)
    (hfg : ∀ {N M : _root_.AddSubgroup (ℤ × ℤ)}, N < M → f N < f M ∨ g N < g M)
    (hfin : ∀ {M : _root_.AddSubgroup (ℤ × ℤ)}, f M ≠ ⊥ → g M ≠ ⊥ →
      WellFounded.rank (· < ·) (OrderDual.toDual M) < Ordinal.omega0)
    (c : ℕ) {N : _root_.AddSubgroup (ℤ × ℤ)} (hc : 0 < c) (hcN : (c : ℤ) ∈ f N) :
    WellFounded.rank (· < ·) (OrderDual.toDual N) ≤ Ordinal.omega0 + (c : Ordinal.{0}) := by
  induction c using Nat.strong_induction_on generalizing N with
  | ind c ih =>
    rw [WellFounded.rank_eq, Ordinal.iSup_le_iff]
    rintro ⟨M, hMN⟩
    have hNM : N < OrderDual.ofDual M := hMN
    rw [Order.succ_le_iff]
    by_cases hgM : g (OrderDual.ofDual M) = ⊥
    · have hgN : g N = ⊥ := le_bot_iff.mp (hgM ▸ hg hNM.le)
      have hfLT : f N < f (OrderDual.ofDual M) :=
        (hfg hNM).resolve_right (by rw [hgN, hgM]; exact lt_irrefl _)
      obtain ⟨c', hc'0, hc'c, hc'M⟩ := exists_pos_lt_mem_of_lt hc hcN hfLT
      exact (ih c' hc'c hc'0 hc'M).trans_lt
        (add_lt_add_right (Nat.cast_lt.mpr hc'c) Ordinal.omega0)
    · have hfM : f (OrderDual.ofDual M) ≠ ⊥ := by
        intro hbot
        have hc0 : (c : ℤ) = 0 := _root_.AddSubgroup.mem_bot.mp (hbot ▸ hf hNM.le hcN)
        omega
      exact (hfin hfM hgM).trans_le le_self_add

/-- If $N \le \mathbb{Z} \times \mathbb{Z}$ satisfies $a \in \mathrm{kerSnd}\;N$ for $a > 0$, then
the element rank of $N$ in `(AddSubgroup (ℤ × ℤ))ᵒᵈ` is at most $\omega + a$. -/
theorem rank_toDual_le_omega0_add_of_kerSnd (a : ℕ) {N : _root_.AddSubgroup (ℤ × ℤ)}
    (ha : 0 < a) (haN : (a : ℤ) ∈ kerSnd N) :
    WellFounded.rank (· < ·) (OrderDual.toDual N) ≤ Ordinal.omega0 + (a : Ordinal.{0}) :=
  rank_toDual_le_omega0_add_of_proj_pair kerSnd_mono rangeSnd_mono
    (fun h ↦ kerSnd_lt_or_rangeSnd_lt_of_lt h) (fun h1 h2 ↦ rank_toDual_lt_omega0_of_ne_bot h1 h2)
    a ha haN

/-- If $N \le \mathbb{Z} \times \mathbb{Z}$ satisfies $b \in \mathrm{rangeSnd}\;N$ for $b > 0$,
then the element rank of $N$ in `(AddSubgroup (ℤ × ℤ))ᵒᵈ` is at most $\omega + b$. -/
theorem rank_toDual_le_omega0_add_of_rangeSnd (b : ℕ) {N : _root_.AddSubgroup (ℤ × ℤ)}
    (hb : 0 < b) (hbN : (b : ℤ) ∈ rangeSnd N) :
    WellFounded.rank (· < ·) (OrderDual.toDual N) ≤ Ordinal.omega0 + (b : Ordinal.{0}) :=
  rank_toDual_le_omega0_add_of_proj_pair rangeSnd_mono kerSnd_mono
    (fun h ↦ (kerSnd_lt_or_rangeSnd_lt_of_lt h).symm)
    (fun h2 h1 ↦ rank_toDual_lt_omega0_of_ne_bot h1 h2) b hb hbN

/-- Every non-trivial additive subgroup $N \ne \bot$ of $\mathbb{Z} \times \mathbb{Z}$ has element
rank strictly less than $\omega \cdot 2$ in `(AddSubgroup (ℤ × ℤ))ᵒᵈ`. -/
theorem rank_toDual_lt_omega0_mul_two_of_ne_bot {N : _root_.AddSubgroup (ℤ × ℤ)} (hN : N ≠ ⊥) :
    WellFounded.rank (· < ·) (OrderDual.toDual N) < Ordinal.omega0 * 2 := by
  have h12 : kerSnd N ≠ ⊥ ∨ rangeSnd N ≠ ⊥ := by
    by_contra! h
    exact hN (eq_bot_iff_kerSnd_eq_bot_and_rangeSnd_eq_bot.mpr h)
  rw [Ordinal.mul_two]
  rcases h12 with h1 | h2
  · obtain ⟨a, ha0, haN⟩ := exists_pos_mem_of_ne_bot h1
    exact (rank_toDual_le_omega0_add_of_kerSnd a ha0 haN).trans_lt
      (add_lt_add_right (Ordinal.natCast_lt_omega0 a) Ordinal.omega0)
  · obtain ⟨b, hb0, hbN⟩ := exists_pos_mem_of_ne_bot h2
    exact (rank_toDual_le_omega0_add_of_rangeSnd b hb0 hbN).trans_lt
      (add_lt_add_right (Ordinal.natCast_lt_omega0 b) Ordinal.omega0)

/-- For all $a, b \in \mathbb{N}$, the element rank of `PaperLib.AddSubgroup.rectSubgroup a b` in
`(AddSubgroup (ℤ × ℤ))ᵒᵈ` is at least $b$. -/
theorem le_rank_rectSubgroup (a b : ℕ) :
    (b : Ordinal.{0}) ≤ WellFounded.rank (· < ·) (OrderDual.toDual (rectSubgroup a b)) := by
  have hsm : StrictMono (fun k : ℕ ↦ OrderDual.toDual (rectSubgroup a k)) :=
    fun _ _ hxy ↦ rectSubgroup_strictAnti_right a hxy
  simpa using Order.rank_le_of_strictMono hsm b

/-- For every $a \in \mathbb{N}$, the element rank of `PaperLib.AddSubgroup.lineSubgroup a` in
`(AddSubgroup (ℤ × ℤ))ᵒᵈ` is at least $\omega$. -/
theorem omega0_le_rank_lineSubgroup (a : ℕ) :
    Ordinal.omega0 ≤ WellFounded.rank (· < ·) (OrderDual.toDual (lineSubgroup a)) := by
  rw [Order.le_rank_iff]
  intro c hc
  obtain ⟨b, rfl⟩ := Ordinal.lt_omega0.mp hc
  exact ⟨OrderDual.toDual (rectSubgroup a b), lineSubgroup_lt_rectSubgroup a b,
    le_rank_rectSubgroup a b⟩

/-- For every $a \in \mathbb{N}$, the element rank of `PaperLib.AddSubgroup.lineSubgroup a` in
`(AddSubgroup (ℤ × ℤ))ᵒᵈ` is at least $\omega + a$. -/
theorem omega0_add_le_rank_lineSubgroup (a : ℕ) :
    Ordinal.omega0 + (a : Ordinal.{0}) ≤
      WellFounded.rank (· < ·) (OrderDual.toDual (lineSubgroup a)) := by
  induction a with
  | zero =>
    simpa using omega0_le_rank_lineSubgroup 0
  | succ a ih =>
    have hlt : WellFounded.rank (· < ·) (OrderDual.toDual (lineSubgroup a)) <
        WellFounded.rank (· < ·) (OrderDual.toDual (lineSubgroup (a + 1))) :=
      WellFounded.rank_lt_of_rel (lineSubgroup_strictAnti (Nat.lt_succ_self a))
    have hle : Order.succ (Ordinal.omega0 + (a : Ordinal.{0})) ≤
        WellFounded.rank (· < ·) (OrderDual.toDual (lineSubgroup (a + 1))) :=
      Order.succ_le_iff.mpr (ih.trans_lt hlt)
    rwa [Order.succ_eq_add_one, add_assoc, ← Nat.cast_one, ← Nat.cast_add] at hle

/-- In the dual lattice of additive subgroups of $\mathbb{Z} \times \mathbb{Z}$, the element rank of
the trivial subgroup $\bot$ (corresponding to the full group $\mathbb{Z}^2$) is $\omega \cdot 2$. -/
theorem rank_bot_addSubgroup_int_prod :
    WellFounded.rank (· < ·) (OrderDual.toDual (⊥ : _root_.AddSubgroup (ℤ × ℤ))) =
      Ordinal.omega0 * 2 := by
  refine le_antisymm ?_ ?_
  · rw [WellFounded.rank_eq, Ordinal.iSup_le_iff]
    rintro ⟨N, hN⟩
    have hbot : (⊥ : _root_.AddSubgroup (ℤ × ℤ)) < OrderDual.ofDual N := hN
    rw [Order.succ_le_iff]
    exact rank_toDual_lt_omega0_mul_two_of_ne_bot hbot.ne'
  · rw [Ordinal.mul_two, Order.le_rank_iff]
    intro c hc
    by_cases hcω : c < Ordinal.omega0
    · exact ⟨OrderDual.toDual (lineSubgroup 0), bot_lt_lineSubgroup 0,
        hcω.le.trans (omega0_le_rank_lineSubgroup 0)⟩
    · obtain ⟨d, rfl⟩ := exists_add_of_le (not_lt.mp hcω)
      have hd : d < Ordinal.omega0 := (add_lt_add_iff_left Ordinal.omega0).mp hc
      obtain ⟨a, rfl⟩ := Ordinal.lt_omega0.mp hd
      exact ⟨OrderDual.toDual (lineSubgroup a), bot_lt_lineSubgroup a,
        omega0_add_le_rank_lineSubgroup a⟩

end AddSubgroup

namespace Submodule

open scoped _root_.PaperLib.AddSubgroup

/-- The dual lattice of $\mathbb{Z}$-submodules of $\mathbb{Z} \times \mathbb{Z}$ under reverse
inclusion is well-founded. -/
scoped instance instWellFoundedLTOrderDualSubmoduleIntProd :
    WellFoundedLT (_root_.Submodule ℤ (ℤ × ℤ))ᵒᵈ :=
  OrderEmbedding.wellFoundedLT
    (_root_.AddSubgroup.toIntSubmodule (M := ℤ × ℤ)).symm.dual.toOrderEmbedding

/-- In the dual lattice of $\mathbb{Z}$-submodules of $\mathbb{Z} \times \mathbb{Z}$, the element
rank of $\bot$ is $\omega \cdot 2$. -/
theorem rank_bot_submodule_int_prod :
    WellFounded.rank (· < ·) (OrderDual.toDual (⊥ : _root_.Submodule ℤ (ℤ × ℤ))) =
      Ordinal.omega0 * 2 := by
  let e : (_root_.AddSubgroup (ℤ × ℤ))ᵒᵈ ≃o (_root_.Submodule ℤ (ℤ × ℤ))ᵒᵈ :=
    (_root_.AddSubgroup.toIntSubmodule (M := ℤ × ℤ)).dual
  have hbot : e (OrderDual.toDual (⊥ : _root_.AddSubgroup (ℤ × ℤ))) =
      OrderDual.toDual (⊥ : _root_.Submodule ℤ (ℤ × ℤ)) :=
    congrArg OrderDual.toDual (_root_.AddSubgroup.toIntSubmodule (M := ℤ × ℤ)).map_bot
  rw [← hbot, e.rank_apply, AddSubgroup.rank_bot_addSubgroup_int_prod]

end Submodule

namespace Order

open scoped _root_.PaperLib.AddSubgroup _root_.PaperLib.Submodule
open _root_.Order (posetRank posetRank_eq_rank_top_add_one posetRank_eq_of_orderIso)

/-- The ordinal rank of the dual lattice of additive subgroups of $\mathbb{Z} \times \mathbb{Z}$
(the lattice of marked quotients of $\mathbb{Z}^2$) is $\omega \cdot 2 + 1$. -/
@[simp, grind =]
theorem posetRank_orderDual_addSubgroup_int_prod :
    posetRank (_root_.AddSubgroup (ℤ × ℤ))ᵒᵈ = Ordinal.omega0 * 2 + 1 := by
  rw [posetRank_eq_rank_top_add_one]
  exact congrArg (· + 1) AddSubgroup.rank_bot_addSubgroup_int_prod

/-- The ordinal rank of the dual lattice of $\mathbb{Z}$-submodules of
$\mathbb{Z} \times \mathbb{Z}$ (the lattice of marked quotients of
$(\mathbb{Z}^2, ((1, 0), (0, 1)))$) is $\omega \cdot 2 + 1$. -/
@[simp, grind =]
theorem posetRank_orderDual_submodule_int_prod :
    posetRank (_root_.Submodule ℤ (ℤ × ℤ))ᵒᵈ = Ordinal.omega0 * 2 + 1 := by
  rw [← posetRank_eq_of_orderIso ((_root_.AddSubgroup.toIntSubmodule (M := ℤ × ℤ)).dual),
    posetRank_orderDual_addSubgroup_int_prod]

end Order

end MarkedQuotientLatticeZ2Rank

end PaperLib
