/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.ZMod.Basic
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivEtaleSite
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Projective Line Charts and All-Rank $\Delta^{N-1}$ Čech–Exterior Projective Bundle Collapse

Following A. Grothendieck (*Bull. Soc. Math. France* **86** (1958), 137–154; SGA 5, Exposé VII)
and R. Hartshorne (*Algebraic Geometry*, III.5), this module establishes unconditionally over ANY
commutative ring `A` (with ZERO division by `N!` and ZERO `N < r` restriction):

1. **Star Cochain Complexes on the Standard Simplex $\Delta^{N-1}$**:
   for every `T : Finset (Fin N)`, constructs the ordered Čech star cochain complex
   `StarCochain A N T p` with differential `starDiff` (`starDiff_comp_starDiff = 0`), proves exact
   contraction via the explicit cone homotopy `starConeHomotopy` whenever `T.card < N`
   (`starDiff_homotopy_add`), yielding `H^0(Star(∅)) ≃ₗ[A] A`, `H^{p+1}(Star(∅)) = 0`, and full
   acyclicity `H^p(Star(T)) = 0` for all `1 ≤ T.card < N` and all `p : ℕ`.
2. **All-Rank $\Delta^{N-1}$ Čech–Exterior Projective Bundle Collapse** (representing the $E_1$
   page of the standard $N$-chart cover $\{D_+(X_0), \dots, D_+(X_{N-1})\}$ of $\mathbb{P}^{N-1}_R$
   with overlaps $D_+(X_{i_0}) \cap \dots \cap D_+(X_{i_p}) \cong \mathbb{G}_{m,R}^p \times
   \mathbb{A}^{N-1-p}_R$):
   constructs the exterior-ambient cochain complex `ExtAmbCochain A N k p` and interior contraction
   `extContract` commuting strictly with `extAmbDiff`, defines the torus-exterior kernel subcomplex
   `TorusExtCochain A N k p` (as `ExtAmbCochain A N 0 p` for `k = 0` and
   `LinearMap.ker (extContract A N k p)` for `k + 1`), proves surjectivity of
   `extContractToTorus` (`surjective_extContractToTorus`), and proves by induction on `k` via the
   exact connecting isomorphism `torusExtConnectingEquiv` that `TorusExtCohom A N k p` satisfies
   - `TorusExtCohom A N k k ≃ₗ[A] A` for every `0 ≤ k < N` (`torusExtCohomDiagEquiv`),
   - `Subsingleton (TorusExtCohom A N k p)` whenever `p ≠ k` or `N ≤ k`
     (`subsingleton_torusExtCohom_of_ne`, `subsingleton_torusExtCohom_of_ge`).
3. **Projective Line $\mathbb{P}^1_R$ Standard Cover and Two-Chart Basis Bijection**:
   identifies `projSpaceScheme R 2 = projectiveLine R` (`projSpaceScheme_two_eq_projectiveLine`),
   proves that the two standard charts `projBasicOpen R 2 0` and `projBasicOpen R 2 1` cover
   $\mathbb{P}^1_R$ (`projBasicOpen_two_sup_eq_top`), and proves the algebraic splitting bijection
   `projLine_twoChart_basis` showing that `p ↦ π p.1 + π p.2 * ξ` is bijective from `A × A` to `B`
   for any exact sequence `0 → A →[π] B →[res] A` with `res (π a * ξ) = a`.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivEtaleSite
open scoped BigOperators

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.ProjLineEtale

universe u

/-! ### 1. Combinatorial Sign Calculus and Star Cochain Complexes on $\Delta^{N-1}$ -/

section StarComplex

variable {N : ℕ}

/-- Number of elements of `S : Finset (Fin N)` strictly less than `v : Fin N`
(`\label{def:sct-ple-star}`). -/
@[expose] def rankBelow (S : Finset (Fin N)) (v : Fin N) : ℕ :=
  (S.filter fun x ↦ x < v).card

@[simp] lemma rankBelow_empty (v : Fin N) : rankBelow (∅ : Finset (Fin N)) v = 0 := by
  simp [rankBelow]

/-- Orientation sign `(-1) ^ (rankBelow S v) : ℤ` (`\label{def:sct-ple-star}`). -/
@[expose] def faceSign (S : Finset (Fin N)) (v : Fin N) : ℤ :=
  (-1 : ℤ) ^ rankBelow S v

@[simp] lemma faceSign_empty (v : Fin N) : faceSign (∅ : Finset (Fin N)) v = 1 := by
  simp [faceSign]

private lemma filter_lt_pair_of_lt {u v : Fin N} (hlt : u < v) :
    (({u, v} : Finset (Fin N)).filter fun x ↦ x < u) = ∅ ∧
      (({u, v} : Finset (Fin N)).filter fun x ↦ x < v) = {u} :=
  ⟨Finset.ext fun x ↦ by
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty, iff_false, not_and]
      rintro (rfl | rfl)
      · exact lt_irrefl _
      · exact not_lt.mpr (le_of_lt hlt),
   Finset.ext fun x ↦ by
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hx, hxv⟩ ↦ hx.resolve_right (ne_of_lt hxv),
        fun hx ↦ ⟨Or.inl hx, hx.symm ▸ hlt⟩⟩⟩

private theorem sum_skew_eq_zero {M : Type*} [AddCommGroup M] (s : Finset (Fin N))
    (g : Fin N → Fin N → M) (hdiag : ∀ u ∈ s, g u u = 0)
    (hskew : ∀ u ∈ s, ∀ v ∈ s, g u v + g v u = 0) :
    ∑ u ∈ s, ∑ v ∈ s, g u v = 0 := by
  let P := s ×ˢ s
  rw [← Finset.sum_product']
  have hU : P = (P.filter (fun p ↦ p.1 < p.2) ∪ P.filter (fun p ↦ p.2 < p.1)) ∪
      P.filter (fun p ↦ p.1 = p.2) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_union, Finset.mem_filter]
    refine ⟨fun hp ↦ ?_, fun h ↦ by rcases h with (⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩ <;> exact hp⟩
    rcases lt_trichotomy a b with h1 | h2 | h3
    · exact Or.inl (Or.inl ⟨hp, h1⟩)
    · exact Or.inr ⟨hp, h2⟩
    · exact Or.inl (Or.inr ⟨hp, h3⟩)
  have hd1 : Disjoint (P.filter (fun p ↦ p.1 < p.2)) (P.filter (fun p ↦ p.2 < p.1)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
  have hd2 : Disjoint (P.filter (fun p ↦ p.1 < p.2) ∪ P.filter (fun p ↦ p.2 < p.1))
      (P.filter (fun p ↦ p.1 = p.2)) :=
    Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
      have heq := (Finset.mem_filter.mp hx2).2
      rcases Finset.mem_union.mp hx1 with hlt | hgt
      · exact ne_of_lt (Finset.mem_filter.mp hlt).2 heq
      · exact ne_of_gt (Finset.mem_filter.mp hgt).2 heq
  change ∑ x ∈ P, g x.1 x.2 = 0
  conv_lhs => rw [hU]
  rw [Finset.sum_union hd2, Finset.sum_union hd1]
  have h0 : ∑ x ∈ P.filter (fun p ↦ p.1 = p.2), g x.1 x.2 = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by
      rw [(Finset.mem_filter.mp hx).2]
      exact hdiag x.2 ((Finset.mem_filter.mp hx).2 ▸
        (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).1)
  have hgt_eq : ∑ x ∈ P.filter (fun p ↦ p.2 < p.1), g x.1 x.2 =
      ∑ x ∈ P.filter (fun p ↦ p.1 < p.2), g x.2 x.1 :=
    Finset.sum_bij (fun x _ ↦ (x.2, x.1))
      (fun ⟨a, b⟩ hx ↦ by
        simp only [Finset.mem_filter, P, Finset.mem_product] at hx ⊢
        exact ⟨⟨hx.1.2, hx.1.1⟩, hx.2⟩)
      (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      (fun ⟨a, b⟩ hx ↦ by
        simp only [Finset.mem_filter, P, Finset.mem_product] at hx
        exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx.1.2, hx.1.1⟩, hx.2⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [h0, add_zero, hgt_eq, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun x hx ↦
    hskew x.1 (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).1
      x.2 (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).2

private lemma exists_notMem_of_card_lt {T : Finset (Fin N)} (hTN : T.card < N) :
    ∃ w : Fin N, w ∉ T := by
  by_contra h
  push Not at h
  have := Finset.card_le_card (show (Finset.univ : Finset (Fin N)) ⊆ T from fun x _ ↦ h x)
  rw [Finset.card_univ, Fintype.card_fin] at this
  omega

private theorem sum_attach_erase_eq {M : Type*} [AddCommMonoid M]
    (s : Finset (Fin N)) (g : Fin N → Fin N → M) (hdiag : ∀ u ∈ s, g u u = 0) :
    ∑ u ∈ s.attach, ∑ v ∈ (s.erase u.1).attach, g u.1 v.1 = ∑ u ∈ s, ∑ v ∈ s, g u v := by
  rw [← Finset.sum_attach s (fun u ↦ ∑ v ∈ s, g u v)]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.sum_attach (s.erase u.1) (fun v ↦ g u.1 v), ← Finset.add_sum_erase s (g u.1) u.2,
    hdiag u.1 u.2, zero_add]

lemma rankBelow_erase_of_lt {S : Finset (Fin N)} {u v : Fin N} (hu : u ∈ S) (huv : u < v) :
    rankBelow (S.erase u) v + 1 = rankBelow S v := by
  unfold rankBelow
  have hmem : u ∈ S.filter (fun x ↦ x < v) := Finset.mem_filter.mpr ⟨hu, huv⟩
  have hfilt : (S.erase u).filter (fun x ↦ x < v) = (S.filter (fun x ↦ x < v)).erase u := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase, and_assoc]
  rw [hfilt, Finset.card_erase_add_one hmem]

lemma rankBelow_erase_of_le {S : Finset (Fin N)} {u v : Fin N} (hvu : v ≤ u) :
    rankBelow (S.erase u) v = rankBelow S v := by
  unfold rankBelow
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_erase]
  exact ⟨fun ⟨⟨_, hxS⟩, hxv⟩ ↦ ⟨hxS, hxv⟩,
    fun ⟨hxS, hxv⟩ ↦ ⟨⟨ne_of_lt (lt_of_lt_of_le hxv hvu), hxS⟩, hxv⟩⟩

lemma rankBelow_insert_self {S : Finset (Fin N)} {w : Fin N} :
    rankBelow (insert w S) w = rankBelow S w := by
  unfold rankBelow
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_insert]
  exact ⟨fun ⟨hx, hxw⟩ ↦ ⟨hx.resolve_left (ne_of_lt hxw), hxw⟩, fun ⟨hxS, hxw⟩ ↦ ⟨Or.inr hxS, hxw⟩⟩

lemma rankBelow_insert_of_lt {S : Finset (Fin N)} {u w : Fin N} (hw : w ∉ S) (hwu : w < u) :
    rankBelow (insert w S) u = rankBelow S u + 1 := by
  have h := rankBelow_erase_of_lt (S := insert w S) (Finset.mem_insert_self w S) hwu
  rw [Finset.erase_insert hw] at h
  exact h.symm

lemma rankBelow_insert_of_le {S : Finset (Fin N)} {u w : Fin N} (huw : u ≤ w) :
    rankBelow (insert w S) u = rankBelow S u := by
  unfold rankBelow
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_insert]
  exact ⟨fun ⟨hx, hxu⟩ ↦ ⟨hx.resolve_left (ne_of_lt (lt_of_lt_of_le hxu huw)), hxu⟩,
    fun ⟨hxS, hxu⟩ ↦ ⟨Or.inr hxS, hxu⟩⟩

lemma faceSign_mul_self (S : Finset (Fin N)) (v : Fin N) :
    faceSign S v * faceSign S v = 1 := by
  unfold faceSign
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

lemma faceSign_erase_swap {S : Finset (Fin N)} {u v : Fin N} (hu : u ∈ S) (hv : v ∈ S)
    (huv : u ≠ v) :
    faceSign S u * faceSign (S.erase u) v + faceSign S v * faceSign (S.erase v) u = 0 := by
  unfold faceSign
  rcases lt_or_gt_of_ne huv with hlt | hgt
  · have h1 := rankBelow_erase_of_lt hu hlt
    have h2 := rankBelow_erase_of_le (S := S) (u := v) (v := u) (le_of_lt hlt)
    rw [h2, ← h1, pow_succ]
    ring
  · have h1 := rankBelow_erase_of_lt hv hgt
    have h2 := rankBelow_erase_of_le (S := S) (u := u) (v := v) (le_of_lt hgt)
    rw [h2, ← h1, pow_succ]
    ring

variable (A : Type u) [CommRing A] (N : ℕ)

/-- Ordered `p`-simplices of $\Delta^{N-1}$ containing a fixed subset `T : Finset (Fin N)`
(`\label{def:sct-ple-star}`). -/
abbrev StarSimplex (T : Finset (Fin N)) (p : ℕ) : Type :=
  { S : Finset (Fin N) // S.card = p + 1 ∧ T ⊆ S }

/-- Star `p`-cochain module on $\Delta^{N-1}$ supported on simplices containing `T`
(`\label{def:sct-ple-star}`). -/
abbrev StarCochain (T : Finset (Fin N)) (p : ℕ) : Type u :=
  StarSimplex N T p → A

/-- Ordered Čech coboundary `d : StarCochain A N T p →ₗ[A] StarCochain A N T (p + 1)`
(`\label{def:sct-ple-star}`). -/
def starDiff (T : Finset (Fin N)) (p : ℕ) :
    StarCochain A N T p →ₗ[A] StarCochain A N T (p + 1) where
  toFun f S := ∑ v ∈ (S.1 \ T).attach,
    faceSign S.1 v.1 •
      f ⟨S.1.erase v.1,
        by
          have hvS : v.1 ∈ S.1 := (Finset.mem_sdiff.mp v.2).1
          have hcard := Finset.card_erase_of_mem hvS
          have hS := S.2.1
          omega,
        by
          intro x hx
          have hvT : v.1 ∉ T := (Finset.mem_sdiff.mp v.2).2
          exact Finset.mem_erase.mpr ⟨fun hxv ↦ hvT (hxv ▸ hx), S.2.2 hx⟩⟩
  map_add' f g := funext fun S ↦ by
    simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' a f := funext fun S ↦ by
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum, smul_comm a]

/-- Coboundary square-zero identity `starDiff ∘ starDiff = 0` (`\label{thm:sct-ple-star-exact}`). -/
theorem starDiff_comp_starDiff (T : Finset (Fin N)) (p : ℕ) :
    (starDiff A N T (p + 1)).comp (starDiff A N T p) = 0 := by
  apply LinearMap.ext
  intro f
  funext S
  dsimp only [LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply, starDiff,
    LinearMap.coe_mk, AddHom.coe_mk]
  have hcard_erase2 : ∀ {u v : Fin N}, u ∈ S.1 → v ∈ S.1 → u ≠ v →
      ((S.1.erase u).erase v).card = p + 1 := fun huS hvS huv ↦ by
    have h1 := Finset.card_erase_of_mem huS
    have h2 := Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm huv, hvS⟩)
    have hS := S.2.1
    omega
  have hsub_erase2 : ∀ {u v : Fin N}, u ∉ T → v ∉ T → T ⊆ (S.1.erase u).erase v :=
    fun huT hvT x hx ↦ Finset.mem_erase.mpr
      ⟨fun h' ↦ hvT (h' ▸ hx), Finset.mem_erase.mpr ⟨fun h' ↦ huT (h' ▸ hx), S.2.2 hx⟩⟩
  let g : Fin N → Fin N → A := fun u v ↦
    if h : u ∈ S.1 \ T ∧ v ∈ S.1 \ T ∧ u ≠ v then
      (faceSign S.1 u * faceSign (S.1.erase u) v) •
        f ⟨(S.1.erase u).erase v,
          hcard_erase2 (Finset.mem_sdiff.mp h.1).1 (Finset.mem_sdiff.mp h.2.1).1 h.2.2,
          hsub_erase2 (Finset.mem_sdiff.mp h.1).2 (Finset.mem_sdiff.mp h.2.1).2⟩
    else 0
  have hLHS : (∑ u ∈ (S.1 \ T).attach, faceSign S.1 u.1 •
      ∑ v ∈ ((S.1.erase u.1) \ T).attach, faceSign (S.1.erase u.1) v.1 •
        f ⟨(S.1.erase u.1).erase v.1,
          hcard_erase2 (Finset.mem_sdiff.mp u.2).1
            (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp v.2).1)
            (Finset.ne_of_mem_erase (Finset.mem_sdiff.mp v.2).1).symm,
          hsub_erase2 (Finset.mem_sdiff.mp u.2).2 (Finset.mem_sdiff.mp v.2).2⟩) =
      ∑ u ∈ S.1 \ T, ∑ v ∈ S.1 \ T, g u v := by
    rw [← sum_attach_erase_eq (S.1 \ T) g (fun u _ ↦ dite_eq_right fun h ↦ h.2.2 rfl)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.smul_sum]
    have hsdiff : (S.1.erase u.1) \ T = (S.1 \ T).erase u.1 := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_erase, and_assoc]
    refine Finset.sum_equiv (Equiv.subtypeEquivRight fun x ↦ by rw [hsdiff])
      (fun _ ↦ by simp) fun v _ ↦ ?_
    have hvmem : v.1 ∈ (S.1 \ T).erase u.1 := by
      rw [← hsdiff]
      exact v.2
    have hv1 : v.1 ∈ S.1 \ T := (Finset.mem_erase.mp hvmem).2
    have hne : u.1 ≠ v.1 := (Finset.mem_erase.mp hvmem).1.symm
    dsimp only [g]
    rw [dite_eq_left ⟨u.2, hv1, hne⟩, ← mul_smul]
    rfl
  rw [hLHS]
  have hskew : ∀ u ∈ S.1 \ T, ∀ v ∈ S.1 \ T, g u v + g v u = 0 := by
    intro u hu v hv
    by_cases huv : u = v
    · subst huv
      have h0 : g u u = 0 := dite_eq_right fun h ↦ h.2.2 rfl
      rw [h0, add_zero]
    · dsimp only [g]
      rw [dite_eq_left ⟨hu, hv, huv⟩, dite_eq_left ⟨hv, hu, Ne.symm huv⟩]
      have hfeq : f ⟨(S.1.erase u).erase v,
            hcard_erase2 (Finset.mem_sdiff.mp hu).1 (Finset.mem_sdiff.mp hv).1 huv,
            hsub_erase2 (Finset.mem_sdiff.mp hu).2 (Finset.mem_sdiff.mp hv).2⟩ =
          f ⟨(S.1.erase v).erase u,
            hcard_erase2 (Finset.mem_sdiff.mp hv).1 (Finset.mem_sdiff.mp hu).1 (Ne.symm huv),
            hsub_erase2 (Finset.mem_sdiff.mp hv).2 (Finset.mem_sdiff.mp hu).2⟩ :=
        congrArg f (Subtype.ext Finset.erase_right_comm)
      rw [hfeq, ← add_smul,
        faceSign_erase_swap (Finset.mem_sdiff.mp hu).1 (Finset.mem_sdiff.mp hv).1 huv, zero_smul]
  exact sum_skew_eq_zero (S.1 \ T) g (fun u _ ↦ dite_eq_right fun h ↦ h.2.2 rfl) hskew

/-- Cone contracting homotopy `h_w : StarCochain A N T (p + 1) →ₗ[A] StarCochain A N T p`
associated to a vertex `w ∉ T` (`\label{def:sct-ple-star}`). -/
def starConeHomotopy (T : Finset (Fin N)) (w : Fin N) (p : ℕ) :
    StarCochain A N T (p + 1) →ₗ[A] StarCochain A N T p where
  toFun f S :=
    if hw : w ∈ S.1 then 0
    else faceSign (insert w S.1) w •
      f ⟨insert w S.1, by rw [Finset.card_insert_of_notMem hw, S.2.1],
        S.2.2.trans (Finset.subset_insert w S.1)⟩
  map_add' f g := funext fun S ↦ by
    by_cases hw : w ∈ S.1 <;> simp [hw, smul_add]
  map_smul' a f := funext fun S ↦ by
    by_cases hw : w ∈ S.1
    · simp [hw]
    · simp only [hw, ↓reduceDIte, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, zsmul_eq_mul]
      ring

/-- **Star Cone Contraction Identity** (`\label{thm:sct-ple-star-exact}`):
for every `w ∉ T` and `p : ℕ`, `d ∘ h_w + h_w ∘ d = id` on `StarCochain A N T (p + 1)`. -/
theorem starDiff_homotopy_add (T : Finset (Fin N)) {w : Fin N} (hwT : w ∉ T) (p : ℕ)
    (f : StarCochain A N T (p + 1)) :
    starDiff A N T p (starConeHomotopy A N T w p f) +
      starConeHomotopy A N T w (p + 1) (starDiff A N T (p + 1) f) = f := by
  funext S
  change starDiff A N T p (starConeHomotopy A N T w p f) S +
    starConeHomotopy A N T w (p + 1) (starDiff A N T (p + 1) f) S = f S
  by_cases hwS : w ∈ S.1
  · have h2 : starConeHomotopy A N T w (p + 1) (starDiff A N T (p + 1) f) S = 0 := by
      simp [starConeHomotopy, hwS]
    rw [h2, add_zero]
    dsimp only [starDiff, LinearMap.coe_mk, AddHom.coe_mk]
    have hwST : w ∈ S.1 \ T := Finset.mem_sdiff.mpr ⟨hwS, hwT⟩
    rw [Finset.sum_eq_single ⟨w, hwST⟩]
    · have hnot : w ∉ S.1.erase w := Finset.notMem_erase w S.1
      simp only [starConeHomotopy, LinearMap.coe_mk, AddHom.coe_mk, hnot, ↓reduceDIte]
      have hins : insert w (S.1.erase w) = S.1 := Finset.insert_erase hwS
      have hSimp : (⟨insert w (S.1.erase w), by
          rw [Finset.card_insert_of_notMem hnot, Finset.card_erase_of_mem hwS, S.2.1]
          omega,
          (fun x hx ↦ Finset.mem_insert_of_mem (Finset.mem_erase.mpr
            ⟨fun h ↦ hwT (h ▸ hx), S.2.2 hx⟩))⟩ : StarSimplex N T (p + 1)) = S :=
        Subtype.ext hins
      rw [← mul_smul, congrArg (fun X ↦ faceSign X w) hins, faceSign_mul_self, one_smul]
      exact congrArg f hSimp
    · intro v _ hvw
      have hne : v.1 ≠ w := fun h ↦ hvw (Subtype.ext h)
      have hmem : w ∈ S.1.erase v.1 := Finset.mem_erase.mpr ⟨hne.symm, hwS⟩
      simp [starConeHomotopy, hmem]
    · intro h
      exact absurd (Finset.mem_attach _ ⟨w, hwST⟩) h
  · have h2 : starConeHomotopy A N T w (p + 1) (starDiff A N T (p + 1) f) S =
        faceSign (insert w S.1) w • starDiff A N T (p + 1) f
          ⟨insert w S.1, by rw [Finset.card_insert_of_notMem hwS, S.2.1],
            S.2.2.trans (Finset.subset_insert w S.1)⟩ := by
      simp [starConeHomotopy, hwS]
    rw [h2]
    dsimp only [starDiff, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.smul_sum]
    have hST_eq : (insert w S.1) \ T = insert w (S.1 \ T) := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hxS, hxT⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hxS, hxT⟩
      · rintro (rfl | ⟨hxS, hxT⟩)
        · exact ⟨Or.inl rfl, hwT⟩
        · exact ⟨Or.inr hxS, hxT⟩
    have hw_not_ST : w ∉ S.1 \ T := fun h ↦ hwS (Finset.mem_sdiff.mp h).1
    have hw_in : w ∈ (insert w S.1) \ T := hST_eq ▸ Finset.mem_insert_self w (S.1 \ T)
    have hsplit : (∑ v ∈ ((insert w S.1) \ T).attach,
        faceSign (insert w S.1) w • faceSign (insert w S.1) v.1 •
          f ⟨(insert w S.1).erase v.1, by
              have hv := (Finset.mem_sdiff.mp v.2).1
              have h1 := Finset.card_erase_of_mem hv
              have h2' := Finset.card_insert_of_notMem hwS
              have hS := S.2.1
              omega,
            fun x hx ↦ Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_sdiff.mp v.2).2 (h ▸ hx),
              (S.2.2.trans (Finset.subset_insert w S.1)) hx⟩⟩) =
        f S + ∑ v ∈ (S.1 \ T).attach,
          (faceSign (insert w S.1) w * faceSign (insert w S.1) v.1) •
            f ⟨insert w (S.1.erase v.1), by
                have hv := (Finset.mem_sdiff.mp v.2).1
                have hw' : w ∉ S.1.erase v.1 := fun h ↦ hwS (Finset.mem_of_mem_erase h)
                rw [Finset.card_insert_of_notMem hw', Finset.card_erase_of_mem hv, S.2.1]
                omega,
              fun x hx ↦ Finset.subset_insert w _ (Finset.mem_erase.mpr
                ⟨fun h ↦ (Finset.mem_sdiff.mp v.2).2 (h ▸ hx), S.2.2 hx⟩)⟩ := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_attach _ ⟨w, hw_in⟩)]
      congr 1
      · rw [← mul_smul, faceSign_mul_self, one_smul]
        exact congrArg f (Subtype.ext (Finset.erase_insert hwS))
      · refine Finset.sum_bij (fun v hv ↦ ⟨v.1, by
            have hne : v.1 ≠ w := fun h ↦ (Finset.mem_erase.mp hv).1 (Subtype.ext h)
            have hv' : v.1 ∈ insert w (S.1 \ T) := by
              rw [← hST_eq]
              exact v.2
            rcases Finset.mem_insert.mp hv' with h | hmem
            · exact absurd h hne
            · exact hmem⟩)
          (fun _ _ ↦ Finset.mem_attach _ _)
          (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
          (fun v _ ↦ by
            have hne : v.1 ≠ w := fun h ↦ hw_not_ST (h ▸ v.2)
            refine ⟨⟨v.1, hST_eq ▸ Finset.mem_insert_of_mem v.2⟩,
              Finset.mem_erase.mpr ⟨fun h ↦ hne (congrArg Subtype.val h), Finset.mem_attach _ _⟩,
              rfl⟩)
          (fun v hv ↦ by
            have hne : v.1 ≠ w := fun h ↦ (Finset.mem_erase.mp hv).1 (Subtype.ext h)
            rw [← mul_smul]
            congr 1
            exact congrArg f (Subtype.ext (Finset.erase_insert_of_ne hne.symm)))
    rw [hsplit, ← add_assoc, add_comm _ (f S), add_assoc]
    have hcancel : (∑ v ∈ (S.1 \ T).attach, faceSign S.1 v.1 •
          starConeHomotopy A N T w p f ⟨S.1.erase v.1, by
              have hv := (Finset.mem_sdiff.mp v.2).1
              have h1 := Finset.card_erase_of_mem hv
              have hS := S.2.1
              omega,
            fun x hx ↦ Finset.mem_erase.mpr
              ⟨fun h ↦ (Finset.mem_sdiff.mp v.2).2 (h ▸ hx), S.2.2 hx⟩⟩) +
        (∑ v ∈ (S.1 \ T).attach,
          (faceSign (insert w S.1) w * faceSign (insert w S.1) v.1) •
            f ⟨insert w (S.1.erase v.1), by
                have hv := (Finset.mem_sdiff.mp v.2).1
                have hw' : w ∉ S.1.erase v.1 := fun h ↦ hwS (Finset.mem_of_mem_erase h)
                rw [Finset.card_insert_of_notMem hw', Finset.card_erase_of_mem hv, S.2.1]
                omega,
              fun x hx ↦ Finset.subset_insert w _ (Finset.mem_erase.mpr
                ⟨fun h ↦ (Finset.mem_sdiff.mp v.2).2 (h ▸ hx), S.2.2 hx⟩)⟩) = 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      have hvS : v.1 ∈ S.1 := (Finset.mem_sdiff.mp v.2).1
      have hw' : w ∉ S.1.erase v.1 := fun h ↦ hwS (Finset.mem_of_mem_erase h)
      have hne : w ≠ v.1 := fun h ↦ hwS (h ▸ hvS)
      simp only [starConeHomotopy, LinearMap.coe_mk, AddHom.coe_mk, hw', ↓reduceDIte, ← mul_smul,
        ← add_smul]
      have hsign : faceSign S.1 v.1 * faceSign (insert w (S.1.erase v.1)) w +
          faceSign (insert w S.1) w * faceSign (insert w S.1) v.1 = 0 := by
        unfold faceSign
        rw [rankBelow_insert_self, rankBelow_insert_self]
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [rankBelow_erase_of_le (le_of_lt hlt), rankBelow_insert_of_lt hwS hlt, pow_succ]
          ring
        · have h1 := rankBelow_erase_of_lt hvS hgt
          rw [rankBelow_insert_of_le (le_of_lt hgt), ← h1, pow_succ]
          ring
      rw [hsign, zero_smul]
    rw [hcancel, add_zero]

/-- In degree `0`, when `T = ∅` and `0 < N`, the kernel of `starDiff A N ∅ 0` consists precisely of
constant functions (`\label{thm:sct-ple-star-exact}`). -/
def starKerZeroEmptyEquiv (hN : 0 < N) :
    LinearMap.ker (starDiff A N ∅ 0) ≃ₗ[A] A where
  toFun f := f.1 ⟨{⟨0, hN⟩}, by simp, Finset.empty_subset _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun a := ⟨fun _ ↦ a, by
    ext S
    obtain ⟨u, v, huv, hS⟩ := Finset.card_eq_two.mp S.2.1
    change ∑ x ∈ (S.1 \ ∅).attach, faceSign S.1 x.1 • a = 0
    have hU : S.1 \ ∅ = {u, v} := by rw [Finset.sdiff_empty, hS]
    have hsum : (∑ x ∈ (S.1 \ ∅).attach, faceSign S.1 x.1 • a) =
        (faceSign {u, v} u + faceSign {u, v} v) • a := by
      rw [Finset.sum_attach (S.1 \ ∅) (fun x ↦ faceSign S.1 x • a), hU, hS,
        Finset.sum_pair huv, ← add_smul]
    rw [hsum]
    have h0 : faceSign {u, v} u + faceSign {u, v} v = 0 := by
      unfold faceSign rankBelow
      rcases lt_or_gt_of_ne huv with hlt | hgt
      · obtain ⟨h1, h2⟩ := filter_lt_pair_of_lt hlt
        rw [h1, h2]
        simp
      · obtain ⟨h1, h2⟩ := filter_lt_pair_of_lt hgt
        rw [Finset.pair_comm u v, h1, h2]
        simp
    rw [h0, zero_smul]⟩
  left_inv f := by
    apply Subtype.ext
    funext S
    obtain ⟨u, hSu⟩ := Finset.card_eq_one.mp S.2.1
    let z : Fin N := ⟨0, hN⟩
    by_cases huz : u = z
    · subst huz
      exact congrArg f.1 (Subtype.ext hSu.symm)
    · have hf0 : starDiff A N ∅ 0 f.1 ⟨{u, z}, Finset.card_pair huz, Finset.empty_subset _⟩ = 0 :=
        congrFun f.2 _
      have hU : ({u, z} : Finset (Fin N)) \ ∅ = {u, z} := Finset.sdiff_empty
      have hzlt : z < u := lt_of_le_of_ne (Fin.mk_le_mk.mpr (Nat.zero_le u.val)) (Ne.symm huz)
      obtain ⟨h1, h2⟩ := filter_lt_pair_of_lt hzlt
      rw [Finset.pair_comm z u] at h1 h2
      have hSu_eq : (⟨({u, z} : Finset (Fin N)).erase u, by
            rw [Finset.card_erase_of_mem (Finset.mem_insert_self u _), Finset.card_pair huz],
          Finset.empty_subset _⟩ : StarSimplex N ∅ 0) =
          ⟨{z}, by simp, Finset.empty_subset _⟩ :=
        Subtype.ext (Finset.erase_insert (by simp [huz]))
      have hSz_eq : (⟨({u, z} : Finset (Fin N)).erase z, by
            rw [Finset.card_erase_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self z)),
              Finset.card_pair huz],
          Finset.empty_subset _⟩ : StarSimplex N ∅ 0) = S :=
        Subtype.ext ((by
          rw [Finset.pair_comm u z, Finset.erase_insert (by simp [Ne.symm huz])] :
            ({u, z} : Finset (Fin N)).erase z = {u}).trans hSu.symm)
      have hcalc : starDiff A N ∅ 0 f.1 ⟨{u, z}, Finset.card_pair huz, Finset.empty_subset _⟩ =
          f.1 S - f.1 ⟨{z}, by simp, Finset.empty_subset _⟩ := by
        dsimp only [starDiff, LinearMap.coe_mk, AddHom.coe_mk]
        let g0 : Fin N → A := fun x ↦
          if hx : x ∈ ({u, z} : Finset (Fin N)) \ ∅ then
            faceSign {u, z} x • f.1 ⟨({u, z} : Finset (Fin N)).erase x,
              by rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mp hx).1, Finset.card_pair huz],
              Finset.empty_subset _⟩
          else 0
        have hcongr : (∑ x ∈ (({u, z} : Finset (Fin N)) \ ∅).attach,
            faceSign {u, z} x.1 • f.1 ⟨({u, z} : Finset (Fin N)).erase x.1,
              by rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mp x.2).1, Finset.card_pair huz],
              Finset.empty_subset _⟩) = ∑ x ∈ (({u, z} : Finset (Fin N)) \ ∅).attach, g0 x.1 :=
          Finset.sum_congr rfl fun x _ ↦ by
            dsimp only [g0]
            rw [dite_eq_left x.2]
        rw [hcongr, Finset.sum_attach (({u, z} : Finset (Fin N)) \ ∅) g0, hU, Finset.sum_pair huz]
        have hu_in : u ∈ ({u, z} : Finset (Fin N)) \ ∅ := hU ▸ Finset.mem_insert_self u {z}
        have hz_in : z ∈ ({u, z} : Finset (Fin N)) \ ∅ :=
          hU ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z)
        dsimp only [g0]
        rw [dite_eq_left hu_in, dite_eq_left hz_in, hSu_eq, hSz_eq]
        have hfu : faceSign {u, z} u = -1 := by simp [faceSign, rankBelow, h2]
        have hfz : faceSign {u, z} z = 1 := by simp [faceSign, rankBelow, h1]
        rw [hfu, hfz, neg_one_zsmul, one_zsmul]
        abel
      rw [hcalc, sub_eq_zero] at hf0
      exact hf0.symm
  right_inv _ := rfl

/-- In degree `0`, when `1 ≤ T.card < N`, `starDiff A N T 0` is injective (zero `H^0`)
(`\label{thm:sct-ple-star-exact}`). -/
theorem ker_starDiff_zero_eq_bot {T : Finset (Fin N)} (hT1 : 1 ≤ T.card) (hTN : T.card < N) :
    LinearMap.ker (starDiff A N T 0) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  funext S
  have hTS : T = S.1 := Finset.eq_of_subset_of_card_le S.2.2 (by omega)
  obtain ⟨w, hwT⟩ := exists_notMem_of_card_lt hTN
  have hwS : w ∉ S.1 := hTS ▸ hwT
  let S' : StarSimplex N T 1 := ⟨insert w S.1, by rw [Finset.card_insert_of_notMem hwS, S.2.1],
    S.2.2.trans (Finset.subset_insert w S.1)⟩
  have hf0 : starDiff A N T 0 f S' = 0 := congrFun hf S'
  have hsdiff : S'.1 \ T = {w} := by
    ext x
    simp only [S', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, hTS]
    constructor
    · rintro ⟨rfl | hx, hxT⟩
      · rfl
      · exact absurd hx hxT
    · rintro rfl
      exact ⟨Or.inl rfl, hwS⟩
  have hval : starDiff A N T 0 f S' = faceSign S'.1 w • f S := by
    change ∑ v ∈ (S'.1 \ T).attach, _ = _
    have hwin : w ∈ S'.1 \ T := hsdiff ▸ Finset.mem_singleton_self w
    rw [Finset.sum_eq_single ⟨w, hwin⟩]
    · congr 1
      exact congrArg f (Subtype.ext (Finset.erase_insert hwS))
    · intro v _ hvw
      have hv : v.1 = w := Finset.mem_singleton.mp (hsdiff ▸ v.2)
      exact absurd (Subtype.ext hv) hvw
    · intro h
      exact absurd (Finset.mem_attach _ ⟨w, hwin⟩) h
  rw [hval] at hf0
  have hmul := congrArg (fun a : A ↦ faceSign S'.1 w • a) hf0
  rw [smul_zero, ← mul_smul, faceSign_mul_self, one_smul] at hmul
  exact hmul

/-- **Exactness of `StarCochain A N T` in every positive degree whenever `T.card < N`**
(`\label{thm:sct-ple-star-exact}`). -/
theorem exact_starDiff_succ {T : Finset (Fin N)} (hTN : T.card < N) (p : ℕ) :
    LinearMap.ker (starDiff A N T (p + 1)) = LinearMap.range (starDiff A N T p) := by
  obtain ⟨w, hwT⟩ := exists_notMem_of_card_lt hTN
  apply le_antisymm
  · intro f hf
    refine ⟨starConeHomotopy A N T w p f, ?_⟩
    have h := starDiff_homotopy_add A N T hwT p f
    rw [LinearMap.mem_ker.mp hf, map_zero, add_zero] at h
    exact h
  · rintro _ ⟨g, rfl⟩
    rw [LinearMap.mem_ker]
    exact LinearMap.congr_fun (starDiff_comp_starDiff A N T p) g

end StarComplex

/-! ### 2. All-Rank $\Delta^{N-1}$ Čech–Exterior Projective Bundle Collapse -/

section ExteriorCollapse

variable (A : Type u) [CommRing A] (N : ℕ)

/-- Ambient exterior Čech `p`-cochain module on $\Delta^{N-1}$ in exterior degree `k`:
product over all `k`-element subsets `T : Finset (Fin N)` of `StarCochain A N T p`
(`\label{def:sct-ple-ext}`). -/
abbrev ExtAmbCochain (k p : ℕ) : Type u :=
  (T : { T : Finset (Fin N) // T.card = k }) → StarCochain A N T.1 p

/-- Product Čech coboundary on `ExtAmbCochain A N k` (`\label{def:sct-ple-ext}`). -/
def extAmbDiff (k p : ℕ) : ExtAmbCochain A N k p →ₗ[A] ExtAmbCochain A N k (p + 1) where
  toFun ω T := starDiff A N T.1 p (ω T)
  map_add' ω₁ ω₂ := funext fun T ↦ map_add _ (ω₁ T) (ω₂ T)
  map_smul' a ω := funext fun T ↦ map_smul _ a (ω T)

@[simp]
theorem extAmbDiff_apply (k p : ℕ) (ω : ExtAmbCochain A N k p)
    (T : { T : Finset (Fin N) // T.card = k }) :
    extAmbDiff A N k p ω T = starDiff A N T.1 p (ω T) := by
  unfold extAmbDiff
  rfl

theorem extAmbDiff_comp_extAmbDiff (k p : ℕ) :
    (extAmbDiff A N k (p + 1)).comp (extAmbDiff A N k p) = 0 := by
  apply LinearMap.ext
  intro ω
  funext T S
  exact congrFun (LinearMap.congr_fun (starDiff_comp_starDiff A N T.1 p) (ω T)) S

/-- Interior contraction `ι_Σ : ExtAmbCochain A N (k + 1) p →ₗ[A] ExtAmbCochain A N k p`
corresponding to contracting by the sum of coordinate generators on each chart overlap
(`\label{def:sct-ple-ext}`). -/
def extContract (k p : ℕ) : ExtAmbCochain A N (k + 1) p →ₗ[A] ExtAmbCochain A N k p where
  toFun ω T S := ∑ u ∈ (S.1 \ T.1).attach,
    faceSign (insert u.1 T.1) u.1 •
      ω ⟨insert u.1 T.1, by rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp u.2).2, T.2]⟩
        ⟨S.1, S.2.1, Finset.insert_subset (Finset.mem_sdiff.mp u.2).1 S.2.2⟩
  map_add' ω₁ ω₂ := funext fun T ↦ funext fun S ↦ by
    simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' a ω := funext fun T ↦ funext fun S ↦ by
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum, smul_comm a]

private theorem extAmb_congr {B : Type u} {N k p : ℕ}
    (η : ExtAmbCochain B N k p) {U₁ U₂ : { T : Finset (Fin N) // T.card = k }}
    (hU : U₁.1 = U₂.1) {S₁ : StarSimplex N U₁.1 p} {S₂ : StarSimplex N U₂.1 p}
    (hS : S₁.1 = S₂.1) : η U₁ S₁ = η U₂ S₂ := by
  cases U₁ with
  | mk u₁ hu₁ =>
    cases U₂ with
    | mk u₂ hu₂ =>
      cases hU
      cases S₁ with
      | mk s₁ hs₁ =>
        cases S₂ with
        | mk s₂ hs₂ =>
          cases hS
          rfl

/-- **Strict Commutativity of Interior Contraction and Čech Coboundary**:
`extContract ∘ extAmbDiff = extAmbDiff ∘ extContract` (no sign shift!)
(`\label{thm:sct-ple-ext-exact}`). -/
theorem extContract_comp_extAmbDiff (k p : ℕ) :
    (extContract A N k (p + 1)).comp (extAmbDiff A N (k + 1) p) =
      (extAmbDiff A N k p).comp (extContract A N k p) := by
  apply LinearMap.ext
  intro ω
  funext T S
  change extContract A N k (p + 1) (extAmbDiff A N (k + 1) p ω) T S =
    extAmbDiff A N k p (extContract A N k p ω) T S
  rw [extAmbDiff_apply]
  dsimp only [extContract, LinearMap.coe_mk, AddHom.coe_mk]
  simp_rw [extAmbDiff_apply]
  dsimp only [starDiff, LinearMap.coe_mk, AddHom.coe_mk]
  let g : Fin N → Fin N → A := fun u v ↦
    if h : u ∈ S.1 \ T.1 ∧ v ∈ S.1 \ T.1 ∧ u ≠ v then
      (faceSign (insert u T.1) u * faceSign S.1 v) •
        ω ⟨insert u T.1, by rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp h.1).2, T.2]⟩
          ⟨S.1.erase v, by
              have hv := (Finset.mem_sdiff.mp h.2.1).1
              have hc := Finset.card_erase_of_mem hv
              have hS := S.2.1
              omega,
            Finset.insert_subset (Finset.mem_erase.mpr ⟨h.2.2, (Finset.mem_sdiff.mp h.1).1⟩)
              (fun x hx ↦ Finset.mem_erase.mpr
                ⟨fun hxv ↦ (Finset.mem_sdiff.mp h.2.1).2 (hxv ▸ hx), S.2.2 hx⟩)⟩
    else 0
  have hL : (∑ u ∈ (S.1 \ T.1).attach, faceSign (insert u.1 T.1) u.1 •
      ∑ v ∈ (S.1 \ insert u.1 T.1).attach, faceSign S.1 v.1 •
        ω ⟨insert u.1 T.1, by rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp u.2).2, T.2]⟩
          ⟨S.1.erase v.1, by
              have hv := (Finset.mem_sdiff.mp v.2).1
              have hc := Finset.card_erase_of_mem hv
              have hS := S.2.1
              omega,
            fun x hx ↦ Finset.mem_erase.mpr
              ⟨fun hxv ↦ (Finset.mem_sdiff.mp v.2).2 (hxv ▸ hx),
                Finset.insert_subset (Finset.mem_sdiff.mp u.2).1 S.2.2 hx⟩⟩) =
      ∑ u ∈ S.1 \ T.1, ∑ v ∈ S.1 \ T.1, g u v := by
    rw [← sum_attach_erase_eq (S.1 \ T.1) g (fun u _ ↦ dite_eq_right fun h ↦ h.2.2 rfl)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.smul_sum]
    have hs : S.1 \ insert u.1 T.1 = (S.1 \ T.1).erase u.1 := by
      ext x
      simp [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      tauto
    refine Finset.sum_equiv (Equiv.subtypeEquivRight fun x ↦ by rw [hs])
      (fun _ ↦ by simp) fun v _ ↦ ?_
    have hvmem : v.1 ∈ (S.1 \ T.1).erase u.1 := by
      rw [← hs]
      exact v.2
    have hv1 := (Finset.mem_erase.mp hvmem).2
    have hne := (Finset.mem_erase.mp hvmem).1.symm
    dsimp only [g]
    rw [dite_eq_left ⟨u.2, hv1, hne⟩, ← mul_smul]
    rfl
  have hR : (∑ v ∈ (S.1 \ T.1).attach, faceSign S.1 v.1 •
      ∑ u ∈ ((S.1.erase v.1) \ T.1).attach, faceSign (insert u.1 T.1) u.1 •
        ω ⟨insert u.1 T.1, by rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp u.2).2, T.2]⟩
          ⟨S.1.erase v.1, by
              have hv := (Finset.mem_sdiff.mp v.2).1
              have hc := Finset.card_erase_of_mem hv
              have hS := S.2.1
              omega,
            Finset.insert_subset (Finset.mem_sdiff.mp u.2).1
              (fun x hx ↦ Finset.mem_erase.mpr
                ⟨fun hxv ↦ (Finset.mem_sdiff.mp v.2).2 (hxv ▸ hx), S.2.2 hx⟩)⟩) =
      ∑ v ∈ S.1 \ T.1, ∑ u ∈ S.1 \ T.1, g u v := by
    rw [← sum_attach_erase_eq (S.1 \ T.1) (fun v u ↦ g u v)
      (fun v _ ↦ dite_eq_right fun h ↦ h.2.2 rfl)]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.smul_sum]
    have hs : (S.1.erase v.1) \ T.1 = (S.1 \ T.1).erase v.1 := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_erase, and_assoc]
    refine Finset.sum_equiv (Equiv.subtypeEquivRight fun x ↦ by rw [hs])
      (fun _ ↦ by simp) fun u _ ↦ ?_
    have humem : u.1 ∈ (S.1 \ T.1).erase v.1 := by
      rw [← hs]
      exact u.2
    have hu1 := (Finset.mem_erase.mp humem).2
    have hne := (Finset.mem_erase.mp humem).1
    dsimp only [g]
    rw [dite_eq_left ⟨hu1, v.2, hne⟩, ← mul_smul, mul_comm (faceSign S.1 v.1)]
    rfl
  rw [hL, hR, Finset.sum_comm]

/-- Contraction square-zero identity `extContract ∘ extContract = 0`
(`\label{thm:sct-ple-ext-exact}`). -/
theorem extContract_comp_extContract (k p : ℕ) :
    (extContract A N k p).comp (extContract A N (k + 1) p) = 0 := by
  apply LinearMap.ext
  intro ω
  funext T S
  dsimp only [LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply, extContract,
    LinearMap.coe_mk, AddHom.coe_mk]
  let g : Fin N → Fin N → A := fun u v ↦
    if h : u ∈ S.1 \ T.1 ∧ v ∈ S.1 \ T.1 ∧ u ≠ v then
      (faceSign (insert u T.1) u * faceSign (insert v (insert u T.1)) v) •
        ω ⟨insert v (insert u T.1), by
            have hu := (Finset.mem_sdiff.mp h.1).2
            have hv : v ∉ insert u T.1 := fun hm ↦ by
              rcases Finset.mem_insert.mp hm with rfl | hT
              · exact h.2.2 rfl
              · exact (Finset.mem_sdiff.mp h.2.1).2 hT
            rw [Finset.card_insert_of_notMem hv, Finset.card_insert_of_notMem hu, T.2]⟩
          ⟨S.1, S.2.1, Finset.insert_subset (Finset.mem_sdiff.mp h.2.1).1
            (Finset.insert_subset (Finset.mem_sdiff.mp h.1).1 S.2.2)⟩
    else 0
  have hL : (∑ u ∈ (S.1 \ T.1).attach, faceSign (insert u.1 T.1) u.1 •
      ∑ v ∈ (S.1 \ insert u.1 T.1).attach, faceSign (insert v.1 (insert u.1 T.1)) v.1 •
        ω ⟨insert v.1 (insert u.1 T.1), by
            rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp v.2).2,
              Finset.card_insert_of_notMem (Finset.mem_sdiff.mp u.2).2, T.2]⟩
          ⟨S.1, S.2.1, Finset.insert_subset (Finset.mem_sdiff.mp v.2).1
            (Finset.insert_subset (Finset.mem_sdiff.mp u.2).1 S.2.2)⟩) =
      ∑ u ∈ S.1 \ T.1, ∑ v ∈ S.1 \ T.1, g u v := by
    rw [← sum_attach_erase_eq (S.1 \ T.1) g (fun u _ ↦ dite_eq_right fun h ↦ h.2.2 rfl)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.smul_sum]
    have hs : S.1 \ insert u.1 T.1 = (S.1 \ T.1).erase u.1 := by
      ext x
      simp [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      tauto
    refine Finset.sum_equiv (Equiv.subtypeEquivRight fun x ↦ by rw [hs])
      (fun _ ↦ by simp) fun v _ ↦ ?_
    have hvmem : v.1 ∈ (S.1 \ T.1).erase u.1 := by
      rw [← hs]
      exact v.2
    have hv1 := (Finset.mem_erase.mp hvmem).2
    have hne := (Finset.mem_erase.mp hvmem).1.symm
    dsimp only [g]
    rw [dite_eq_left ⟨u.2, hv1, hne⟩, ← mul_smul]
    rfl
  rw [hL]
  have hskew : ∀ u ∈ S.1 \ T.1, ∀ v ∈ S.1 \ T.1, g u v + g v u = 0 := by
    intro u hu v hv
    by_cases huv : u = v
    · subst huv
      have h0 : g u u = 0 := dite_eq_right fun h ↦ h.2.2 rfl
      rw [h0, add_zero]
    · dsimp only [g]
      rw [dite_eq_left ⟨hu, hv, huv⟩, dite_eq_left ⟨hv, hu, Ne.symm huv⟩]
      have hval := extAmb_congr ω (U₁ := ⟨insert v (insert u T.1), by
          rw [Finset.card_insert_of_notMem (by simp [Ne.symm huv, (Finset.mem_sdiff.mp hv).2]),
            Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hu).2, T.2]⟩)
        (U₂ := ⟨insert u (insert v T.1), by
          rw [Finset.card_insert_of_notMem (by simp [huv, (Finset.mem_sdiff.mp hu).2]),
            Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hv).2, T.2]⟩)
        (S₁ := ⟨S.1, S.2.1, Finset.insert_subset (Finset.mem_sdiff.mp hv).1
          (Finset.insert_subset (Finset.mem_sdiff.mp hu).1 S.2.2)⟩)
        (S₂ := ⟨S.1, S.2.1, Finset.insert_subset (Finset.mem_sdiff.mp hu).1
          (Finset.insert_subset (Finset.mem_sdiff.mp hv).1 S.2.2)⟩)
        (Finset.insert_comm v u T.1) rfl
      rw [hval, ← add_smul]
      have hsign : faceSign (insert u T.1) u * faceSign (insert v (insert u T.1)) v +
          faceSign (insert v T.1) v * faceSign (insert u (insert v T.1)) u = 0 := by
        unfold faceSign
        rw [rankBelow_insert_self, rankBelow_insert_self, rankBelow_insert_self,
          rankBelow_insert_self]
        rcases lt_or_gt_of_ne huv with hlt | hgt
        · rw [rankBelow_insert_of_lt (Finset.mem_sdiff.mp hu).2 hlt,
            rankBelow_insert_of_le (le_of_lt hlt), pow_succ]
          ring
        · rw [rankBelow_insert_of_lt (Finset.mem_sdiff.mp hv).2 hgt,
            rankBelow_insert_of_le (le_of_lt hgt), pow_succ]
          ring
      rw [hsign, zero_smul]
  exact sum_skew_eq_zero (S.1 \ T.1) g (fun u _ ↦ dite_eq_right fun h ↦ h.2.2 rfl) hskew

/-- Pointwise contracting homotopy `s_min : ExtAmbCochain A N k p →ₗ[A] ExtAmbCochain A N (k + 1) p`
wedging with the minimum vertex `S.min'` of each nonempty simplex `S`
(`\label{def:sct-ple-ext}`). -/
def extMinWedge (k p : ℕ) : ExtAmbCochain A N k p →ₗ[A] ExtAmbCochain A N (k + 1) p where
  toFun η U S :=
    have hne : S.1.Nonempty := Finset.card_pos.mp (by omega)
    let m := S.1.min' hne
    if hm : m ∈ U.1 then
      faceSign U.1 m •
        η ⟨U.1.erase m, by
            rw [Finset.card_erase_of_mem hm, U.2]
            omega⟩
          ⟨S.1, S.2.1, (Finset.erase_subset m U.1).trans S.2.2⟩
    else 0
  map_add' η₁ η₂ := funext fun U ↦ funext fun S ↦ by
    have hne : S.1.Nonempty := Finset.card_pos.mp (by omega)
    by_cases hm : S.1.min' hne ∈ U.1
    · simp only [hm, ↓reduceDIte, Pi.add_apply, smul_add]
    · simp only [hm, ↓reduceDIte, Pi.add_apply, add_zero]
  map_smul' a η := funext fun U ↦ funext fun S ↦ by
    have hne : S.1.Nonempty := Finset.card_pos.mp (by omega)
    by_cases hm : S.1.min' hne ∈ U.1
    · simp only [hm, ↓reduceDIte, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, zsmul_eq_mul]
      ring
    · simp only [hm, ↓reduceDIte, Pi.smul_apply, RingHom.id_apply, smul_zero]

/-- **Pointwise Contracting Identity on `ExtAmbCochain`**:
`extContract (extMinWedge η) = η` on `ker (extContract)` (and in degree `k = 0`, identically!)
(`\label{thm:sct-ple-ext-exact}`). -/
theorem extContract_extMinWedge_zero (p : ℕ) (η : ExtAmbCochain A N 0 p) :
    extContract A N 0 p (extMinWedge A N 0 p η) = η := by
  funext T S
  have hT0 : T.1 = ∅ := Finset.card_eq_zero.mp T.2
  have hne : S.1.Nonempty := Finset.card_pos.mp (by omega)
  let m := S.1.min' hne
  have hmS : m ∈ S.1 := Finset.min'_mem S.1 hne
  have hmT : m ∉ T.1 := by simp [hT0]
  have hmST : m ∈ S.1 \ T.1 := Finset.mem_sdiff.mpr ⟨hmS, hmT⟩
  dsimp only [extContract, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single ⟨m, hmST⟩]
  · have hmin : m ∈ insert m T.1 := Finset.mem_insert_self m T.1
    simp only [extMinWedge, LinearMap.coe_mk, AddHom.coe_mk, m, hmin, ↓reduceDIte, ← mul_smul,
      faceSign_mul_self, one_smul]
    exact extAmb_congr η (Finset.erase_insert hmT) rfl
  · intro u _ hum
    have hne' : m ≠ u.1 := fun h ↦ hum (Subtype.ext h.symm)
    have hnot : m ∉ insert u.1 T.1 := by simp [hT0, hne']
    simp [extMinWedge, m, hnot]
  · intro h
    exact absurd (Finset.mem_attach _ ⟨m, hmST⟩) h

/-- For `k ≥ 1`, `extContract ∘ extMinWedge + extMinWedge ∘ extContract = id` on
`ExtAmbCochain A N (k + 1) p` (`\label{thm:sct-ple-ext-exact}`). -/
theorem extContract_extMinWedge_add (k p : ℕ) (η : ExtAmbCochain A N (k + 1) p) :
    extContract A N (k + 1) p (extMinWedge A N (k + 1) p η) +
      extMinWedge A N k p (extContract A N k p η) = η := by
  funext T S
  have hne : S.1.Nonempty := Finset.card_pos.mp (by omega)
  let m := S.1.min' hne
  have hmS : m ∈ S.1 := Finset.min'_mem S.1 hne
  change extContract A N (k + 1) p (extMinWedge A N (k + 1) p η) T S +
    extMinWedge A N k p (extContract A N k p η) T S = η T S
  by_cases hmT : m ∈ T.1
  · have hcard₁ : ∀ u : { x // x ∈ S.1 \ T.1 },
        ((insert u.1 T.1).erase m).card = k + 1 := fun u ↦ by
      rw [Finset.card_erase_of_mem (Finset.mem_insert_of_mem hmT),
        Finset.card_insert_of_notMem (Finset.mem_sdiff.mp u.2).2, T.2]
      omega
    have hcard₂ : ∀ u : Fin N, u ∈ S.1 \ (T.1.erase m) →
        (insert u (T.1.erase m)).card = k + 1 := fun u hu ↦ by
      rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hu).2,
        Finset.card_erase_of_mem hmT, T.2]
      omega
    have h2 : extMinWedge A N k p (extContract A N k p η) T S =
        faceSign T.1 m • extContract A N k p η
          ⟨T.1.erase m, by
            rw [Finset.card_erase_of_mem hmT, T.2]
            omega⟩
          ⟨S.1, S.2.1, (Finset.erase_subset m T.1).trans S.2.2⟩ := by
      simp [extMinWedge, m, hmT]
    rw [h2]
    dsimp only [extContract, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.smul_sum]
    have hsdiff : S.1 \ (T.1.erase m) = insert m (S.1 \ T.1) := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
      constructor
      · rintro ⟨hxS, hne'⟩
        by_cases hxm : x = m
        · exact Or.inl hxm
        · exact Or.inr ⟨hxS, fun hxT ↦ hne' ⟨hxm, hxT⟩⟩
      · rintro (rfl | ⟨hxS, hxT⟩)
        · exact ⟨hmS, fun h ↦ h.1 rfl⟩
        · exact ⟨hxS, fun h ↦ hxT h.2⟩
    have hm_in : m ∈ S.1 \ (T.1.erase m) := hsdiff ▸ Finset.mem_insert_self m _
    have hm_not_ST : m ∉ S.1 \ T.1 := fun h ↦ (Finset.mem_sdiff.mp h).2 hmT
    have hsplit : (∑ u ∈ (S.1 \ (T.1.erase m)).attach,
        faceSign T.1 m • faceSign (insert u.1 (T.1.erase m)) u.1 •
          η ⟨insert u.1 (T.1.erase m), hcard₂ u.1 u.2⟩
            ⟨S.1, S.2.1, Finset.insert_subset (Finset.mem_sdiff.mp u.2).1
              ((Finset.erase_subset m T.1).trans S.2.2)⟩) =
        η T S + ∑ u ∈ (S.1 \ T.1).attach,
          (faceSign T.1 m * faceSign (insert u.1 (T.1.erase m)) u.1) •
            η ⟨(insert u.1 T.1).erase m, hcard₁ u⟩
              ⟨S.1, S.2.1, (Finset.erase_subset m _).trans
                (Finset.insert_subset (Finset.mem_sdiff.mp u.2).1 S.2.2)⟩ := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_attach _ ⟨m, hm_in⟩)]
      congr 1
      · have hins : insert m (T.1.erase m) = T.1 := Finset.insert_erase hmT
        rw [← mul_smul, show faceSign (insert m (T.1.erase m)) m = faceSign T.1 m from
          congrArg (fun X ↦ faceSign X m) hins, faceSign_mul_self, one_smul]
        exact extAmb_congr η hins rfl
      · refine Finset.sum_bij (fun u hu ↦ ⟨u.1, by
            have hne' : u.1 ≠ m := fun h ↦ (Finset.mem_erase.mp hu).1 (Subtype.ext h)
            have hu' : u.1 ∈ insert m (S.1 \ T.1) := by
              rw [← hsdiff]
              exact u.2
            rcases Finset.mem_insert.mp hu' with h | hmem
            · exact absurd h hne'
            · exact hmem⟩)
          (fun _ _ ↦ Finset.mem_attach _ _)
          (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
          (fun u _ ↦ by
            have hne' : u.1 ≠ m := fun h ↦ hm_not_ST (h ▸ u.2)
            refine ⟨⟨u.1, hsdiff ▸ Finset.mem_insert_of_mem u.2⟩,
              Finset.mem_erase.mpr ⟨fun h ↦ hne' (congrArg Subtype.val h), Finset.mem_attach _ _⟩,
              rfl⟩)
          (fun u hu ↦ by
            have hne' : u.1 ≠ m := fun h ↦ (Finset.mem_erase.mp hu).1 (Subtype.ext h)
            rw [← mul_smul]
            congr 1
            exact extAmb_congr η (Finset.erase_insert_of_ne hne').symm rfl)
    rw [hsplit, ← add_assoc, add_comm _ (η T S), add_assoc]
    have hcancel : (∑ u ∈ (S.1 \ T.1).attach, faceSign (insert u.1 T.1) u.1 •
          extMinWedge A N (k + 1) p η ⟨insert u.1 T.1, by
              rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp u.2).2, T.2]⟩
            ⟨S.1, S.2.1, Finset.insert_subset (Finset.mem_sdiff.mp u.2).1 S.2.2⟩) +
        (∑ u ∈ (S.1 \ T.1).attach,
          (faceSign T.1 m * faceSign (insert u.1 (T.1.erase m)) u.1) •
            η ⟨(insert u.1 T.1).erase m, hcard₁ u⟩
              ⟨S.1, S.2.1, (Finset.erase_subset m _).trans
                (Finset.insert_subset (Finset.mem_sdiff.mp u.2).1 S.2.2)⟩) = 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      simp only [extMinWedge, LinearMap.coe_mk, AddHom.coe_mk, m,
        Finset.mem_insert_of_mem hmT, ↓reduceDIte, ← mul_smul, ← add_smul]
      have hmlt : m < u.1 := lt_of_le_of_ne (Finset.min'_le S.1 u.1 (Finset.mem_sdiff.mp u.2).1)
        (fun h ↦ (Finset.mem_sdiff.mp u.2).2 (h ▸ hmT))
      have hsign : faceSign (insert u.1 T.1) u.1 * faceSign (insert u.1 T.1) m +
          faceSign T.1 m * faceSign (insert u.1 (T.1.erase m)) u.1 = 0 := by
        unfold faceSign
        rw [rankBelow_insert_self, rankBelow_insert_self,
          rankBelow_insert_of_le (le_of_lt hmlt),
          ← rankBelow_erase_of_lt hmT hmlt, pow_succ]
        ring
      rw [hsign, zero_smul]
    rw [hcancel, add_zero]
  · have h2 : extMinWedge A N k p (extContract A N k p η) T S = 0 := by
      simp [extMinWedge, m, hmT]
    rw [h2, add_zero]
    dsimp only [extContract, LinearMap.coe_mk, AddHom.coe_mk]
    have hmST : m ∈ S.1 \ T.1 := Finset.mem_sdiff.mpr ⟨hmS, hmT⟩
    rw [Finset.sum_eq_single ⟨m, hmST⟩]
    · have hmin : m ∈ insert m T.1 := Finset.mem_insert_self m T.1
      simp only [extMinWedge, LinearMap.coe_mk, AddHom.coe_mk, m, hmin, ↓reduceDIte, ← mul_smul,
        faceSign_mul_self, one_smul]
      exact extAmb_congr η (Finset.erase_insert hmT) rfl
    · intro u _ hum
      have hne' : m ≠ u.1 := fun h ↦ hum (Subtype.ext h.symm)
      have hnot : m ∉ insert u.1 T.1 := by simp [hmT, hne']
      simp [extMinWedge, m, hnot]
    · intro h
      exact absurd (Finset.mem_attach _ ⟨m, hmST⟩) h

/-- **Torus-Exterior Kernel Subcomplex** `TorusExtCochain A N k p`:
in exterior degree `k = 0`, equals `ExtAmbCochain A N 0 p`; in exterior degree `k + 1`, equals
`ker (extContract A N k p)` (`\label{def:sct-ple-torus-ext}`). -/
@[expose] def TorusExtCochain (k p : ℕ) : Type u :=
  match k with
  | 0 => ExtAmbCochain A N 0 p
  | k' + 1 => LinearMap.ker (extContract A N k' p)

instance instAddCommGroupTorusExtCochain (k p : ℕ) :
    AddCommGroup (TorusExtCochain A N k p) :=
  match k with
  | 0 => inferInstanceAs (AddCommGroup (ExtAmbCochain A N 0 p))
  | k' + 1 => inferInstanceAs (AddCommGroup (LinearMap.ker (extContract A N k' p)))

instance instModuleTorusExtCochain (k p : ℕ) :
    Module A (TorusExtCochain A N k p) :=
  match k with
  | 0 => inferInstanceAs (Module A (ExtAmbCochain A N 0 p))
  | k' + 1 => inferInstanceAs (Module A (LinearMap.ker (extContract A N k' p)))

/-- Ordered Čech coboundary restricted to `TorusExtCochain A N k`
(`\label{def:sct-ple-torus-ext}`). -/
def torusExtDiff (k p : ℕ) :
    TorusExtCochain A N k p →ₗ[A] TorusExtCochain A N k (p + 1) :=
  match k with
  | 0 => extAmbDiff A N 0 p
  | k' + 1 =>
    { toFun := fun x ↦ ⟨extAmbDiff A N (k' + 1) p x.1, by
        rw [LinearMap.mem_ker]
        have h := LinearMap.congr_fun (extContract_comp_extAmbDiff A N k' p) x.1
        change extContract A N k' (p + 1) (extAmbDiff A N (k' + 1) p x.1) =
          extAmbDiff A N k' p (extContract A N k' p x.1) at h
        rw [h, LinearMap.mem_ker.mp x.2, map_zero]⟩
      map_add' := fun x y ↦ Subtype.ext (map_add _ x.1 y.1)
      map_smul' := fun a x ↦ Subtype.ext (map_smul _ a x.1) }

theorem torusExtDiff_comp_torusExtDiff (k p : ℕ) :
    (torusExtDiff A N k (p + 1)).comp (torusExtDiff A N k p) = 0 := by
  cases k with
  | zero => exact extAmbDiff_comp_extAmbDiff A N 0 p
  | succ k' =>
    apply LinearMap.ext
    intro x
    exact Subtype.ext (LinearMap.congr_fun (extAmbDiff_comp_extAmbDiff A N (k' + 1) p) x.1)

/-- Cohomology `H^p(TorusExtCochain A N k)` (`\label{def:sct-ple-torus-ext}`). -/
@[expose] def TorusExtCohom (k p : ℕ) : Type u :=
  match p with
  | 0 => LinearMap.ker (torusExtDiff A N k 0)
  | p' + 1 =>
    LinearMap.ker (torusExtDiff A N k (p' + 1)) ⧸
      (LinearMap.range (torusExtDiff A N k p')).comap
        (LinearMap.ker (torusExtDiff A N k (p' + 1))).subtype

instance instAddCommGroupTorusExtCohom (k p : ℕ) :
    AddCommGroup (TorusExtCohom A N k p) :=
  match p with
  | 0 => inferInstanceAs (AddCommGroup (LinearMap.ker (torusExtDiff A N k 0)))
  | p' + 1 => inferInstanceAs (AddCommGroup
      (LinearMap.ker (torusExtDiff A N k (p' + 1)) ⧸
        (LinearMap.range (torusExtDiff A N k p')).comap
          (LinearMap.ker (torusExtDiff A N k (p' + 1))).subtype))

instance instModuleTorusExtCohom (k p : ℕ) :
    Module A (TorusExtCohom A N k p) :=
  match p with
  | 0 => inferInstanceAs (Module A (LinearMap.ker (torusExtDiff A N k 0)))
  | p' + 1 => inferInstanceAs (Module A
      (LinearMap.ker (torusExtDiff A N k (p' + 1)) ⧸
        (LinearMap.range (torusExtDiff A N k p')).comap
          (LinearMap.ker (torusExtDiff A N k (p' + 1))).subtype))

/-- Split surjectivity `extContract : ExtAmbCochain A N (k + 1) p →ₗ[A] TorusExtCochain A N k p`
(`\label{def:sct-ple-torus-ext}`). -/
def extContractToTorus (k p : ℕ) :
    ExtAmbCochain A N (k + 1) p →ₗ[A] TorusExtCochain A N k p :=
  match k with
  | 0 => extContract A N 0 p
  | k' + 1 =>
    { toFun := fun ω ↦ ⟨extContract A N (k' + 1) p ω, by
        rw [LinearMap.mem_ker]
        exact LinearMap.congr_fun (extContract_comp_extContract A N k' p) ω⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }

theorem surjective_extContractToTorus (k p : ℕ) :
    Function.Surjective (extContractToTorus A N k p) := by
  cases k with
  | zero =>
    intro η
    exact ⟨extMinWedge A N 0 p η, extContract_extMinWedge_zero A N p η⟩
  | succ k' =>
    intro η
    refine ⟨extMinWedge A N (k' + 1) p η.1, Subtype.ext ?_⟩
    have h := extContract_extMinWedge_add A N k' p η.1
    rw [LinearMap.mem_ker.mp η.2, map_zero, add_zero] at h
    exact h

theorem ker_extAmbDiff_zero_eq_bot {k : ℕ} (hk1 : 1 ≤ k) (hkN : k < N) :
    LinearMap.ker (extAmbDiff A N k 0) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro ω hω
  funext T
  have hT : starDiff A N T.1 0 (ω T) = 0 := congrFun hω T
  have hbot := ker_starDiff_zero_eq_bot A N (T := T.1) (by omega) (by omega)
  exact (Submodule.eq_bot_iff _).mp hbot (ω T) hT

theorem exact_extAmbDiff_succ {k : ℕ} (hkN : k < N) (p : ℕ) :
    LinearMap.ker (extAmbDiff A N k (p + 1)) = LinearMap.range (extAmbDiff A N k p) := by
  apply le_antisymm
  · intro ω hω
    have hT : ∀ T : { T : Finset (Fin N) // T.card = k },
        ∃ α : StarCochain A N T.1 p, starDiff A N T.1 p α = ω T := fun T ↦ by
      have hmem : ω T ∈ LinearMap.range (starDiff A N T.1 p) := by
        rw [← exact_starDiff_succ A N (T := T.1) (by omega) p]
        exact congrFun hω T
      exact hmem
    choose α hα using hT
    exact ⟨α, funext hα⟩
  · rintro _ ⟨α, rfl⟩
    rw [LinearMap.mem_ker]
    exact LinearMap.congr_fun (extAmbDiff_comp_extAmbDiff A N k p) α

private theorem extContractToTorus_comm (k p : ℕ) (ω : ExtAmbCochain A N (k + 1) p) :
    extContractToTorus A N k (p + 1) (extAmbDiff A N (k + 1) p ω) =
      torusExtDiff A N k p (extContractToTorus A N k p ω) := by
  cases k with
  | zero =>
    exact LinearMap.congr_fun (extContract_comp_extAmbDiff A N 0 p) ω
  | succ k' =>
    exact Subtype.ext (LinearMap.congr_fun (extContract_comp_extAmbDiff A N (k' + 1) p) ω)

private abbrev TorusExtQ (k p' : ℕ) :=
  (LinearMap.range (torusExtDiff A N k p')).comap
    (LinearMap.ker (torusExtDiff A N k (p' + 1))).subtype

private def torusExtLiftCocycle (k p : ℕ) (z : LinearMap.ker (torusExtDiff A N k p)) :
    LinearMap.ker (torusExtDiff A N (k + 1) (p + 1)) :=
  let ω := Classical.choose (surjective_extContractToTorus A N k p z.1)
  ⟨⟨extAmbDiff A N (k + 1) p ω, by
      rw [LinearMap.mem_ker]
      have hc := extContractToTorus_comm A N k p ω
      rw [Classical.choose_spec (surjective_extContractToTorus A N k p z.1),
        LinearMap.mem_ker.mp z.2] at hc
      cases k with
      | zero => exact hc
      | succ k' => exact congrArg Subtype.val hc⟩,
    Subtype.ext (LinearMap.congr_fun (extAmbDiff_comp_extAmbDiff A N (k + 1) p) ω)⟩

private theorem torusExtLift_welldef (k p : ℕ) (z : LinearMap.ker (torusExtDiff A N k p))
    (ω : ExtAmbCochain A N (k + 1) p) (hω : extContractToTorus A N k p ω = z.1) :
    Submodule.mkQ (TorusExtQ A N (k + 1) p) (torusExtLiftCocycle A N k p z) =
      Submodule.mkQ (TorusExtQ A N (k + 1) p) ⟨⟨extAmbDiff A N (k + 1) p ω, by
        rw [LinearMap.mem_ker]
        have hc := extContractToTorus_comm A N k p ω
        rw [hω, LinearMap.mem_ker.mp z.2] at hc
        cases k with
        | zero => exact hc
        | succ k' => exact congrArg Subtype.val hc⟩,
        Subtype.ext (LinearMap.congr_fun (extAmbDiff_comp_extAmbDiff A N (k + 1) p) ω)⟩ := by
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  let ω₀ := Classical.choose (surjective_extContractToTorus A N k p z.1)
  have hω₀ : extContractToTorus A N k p ω₀ = z.1 :=
    Classical.choose_spec (surjective_extContractToTorus A N k p z.1)
  have hker : ω₀ - ω ∈ LinearMap.ker (extContract A N k p) := by
    rw [LinearMap.mem_ker]
    have hsub : extContractToTorus A N k p (ω₀ - ω) = 0 := by rw [map_sub, hω₀, hω, sub_self]
    cases k with
    | zero => exact hsub
    | succ k' => exact congrArg Subtype.val hsub
  exact ⟨⟨ω₀ - ω, hker⟩, Subtype.ext (map_sub (extAmbDiff A N (k + 1) p) ω₀ ω)⟩

private def torusExtDeltaRaw (k p : ℕ) :
    LinearMap.ker (torusExtDiff A N k p) →ₗ[A]
      (LinearMap.ker (torusExtDiff A N (k + 1) (p + 1)) ⧸ TorusExtQ A N (k + 1) p) where
  toFun z := Submodule.mkQ (TorusExtQ A N (k + 1) p) (torusExtLiftCocycle A N k p z)
  map_add' z₁ z₂ := by
    let ω₁ := Classical.choose (surjective_extContractToTorus A N k p z₁.1)
    let ω₂ := Classical.choose (surjective_extContractToTorus A N k p z₂.1)
    have h12 : extContractToTorus A N k p (ω₁ + ω₂) = (z₁ + z₂).1 := by
      rw [map_add, Classical.choose_spec (surjective_extContractToTorus A N k p z₁.1),
        Classical.choose_spec (surjective_extContractToTorus A N k p z₂.1)]
      rfl
    rw [torusExtLift_welldef A N k p (z₁ + z₂) (ω₁ + ω₂) h12, ← map_add]
    exact congrArg _ (Subtype.ext (Subtype.ext (map_add (extAmbDiff A N (k + 1) p) ω₁ ω₂)))
  map_smul' a z := by
    let ω := Classical.choose (surjective_extContractToTorus A N k p z.1)
    have ha : extContractToTorus A N k p (a • ω) = (a • z).1 := by
      rw [map_smul, Classical.choose_spec (surjective_extContractToTorus A N k p z.1)]
      rfl
    rw [torusExtLift_welldef A N k p (a • z) (a • ω) ha, RingHom.id_apply, ← map_smul]
    exact congrArg _ (Subtype.ext (Subtype.ext (map_smul (extAmbDiff A N (k + 1) p) a ω)))

private theorem surjective_torusExtDeltaRaw {k : ℕ} (hkN : k + 1 < N) (p : ℕ) :
    Function.Surjective (torusExtDeltaRaw A N k p) := by
  intro q
  obtain ⟨c, rfl⟩ := Submodule.mkQ_surjective (TorusExtQ A N (k + 1) p) q
  have hc_amb : c.1.1 ∈ LinearMap.ker (extAmbDiff A N (k + 1) (p + 1)) :=
    congrArg Subtype.val c.2
  rw [exact_extAmbDiff_succ A N hkN p] at hc_amb
  obtain ⟨ω, hω⟩ := hc_amb
  let z : LinearMap.ker (torusExtDiff A N k p) := ⟨extContractToTorus A N k p ω, by
    rw [LinearMap.mem_ker, ← extContractToTorus_comm A N k p ω, hω]
    cases k with
    | zero => exact LinearMap.mem_ker.mp c.1.2
    | succ k' => exact Subtype.ext (LinearMap.mem_ker.mp c.1.2)⟩
  refine ⟨z, ?_⟩
  change Submodule.mkQ (TorusExtQ A N (k + 1) p) (torusExtLiftCocycle A N k p z) = _
  rw [torusExtLift_welldef A N k p z ω rfl]
  exact congrArg _ (Subtype.ext (Subtype.ext hω))

private theorem ker_torusExtDeltaRaw_zero {k : ℕ} (hkN : k + 1 < N) :
    LinearMap.ker (torusExtDeltaRaw A N k 0) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro z hz
  let ω := Classical.choose (surjective_extContractToTorus A N k 0 z.1)
  have hω : extContractToTorus A N k 0 ω = z.1 :=
    Classical.choose_spec (surjective_extContractToTorus A N k 0 z.1)
  obtain ⟨α, hα⟩ := (Submodule.Quotient.mk_eq_zero (TorusExtQ A N (k + 1) 0)).mp hz
  have hdiff0 : extAmbDiff A N (k + 1) 0 (ω - α.1) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact (congrArg Subtype.val hα).symm
  have hω_eq : ω = α.1 := sub_eq_zero.mp
    ((Submodule.eq_bot_iff _).mp (ker_extAmbDiff_zero_eq_bot A N (Nat.succ_pos k) hkN) _ hdiff0)
  apply Subtype.ext
  rw [← hω, hω_eq]
  cases k with
  | zero => exact LinearMap.mem_ker.mp α.2
  | succ k' => exact Subtype.ext (LinearMap.mem_ker.mp α.2)

private theorem ker_torusExtDeltaRaw_succ {k : ℕ} (hkN : k + 1 < N) (p' : ℕ) :
    LinearMap.ker (torusExtDeltaRaw A N k (p' + 1)) = TorusExtQ A N k p' := by
  apply le_antisymm
  · intro z hz
    let ω := Classical.choose (surjective_extContractToTorus A N k (p' + 1) z.1)
    have hω : extContractToTorus A N k (p' + 1) ω = z.1 :=
      Classical.choose_spec (surjective_extContractToTorus A N k (p' + 1) z.1)
    obtain ⟨α, hα⟩ := (Submodule.Quotient.mk_eq_zero (TorusExtQ A N (k + 1) (p' + 1))).mp hz
    have hdiff0 : ω - α.1 ∈ LinearMap.ker (extAmbDiff A N (k + 1) (p' + 1)) := by
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
      exact (congrArg Subtype.val hα).symm
    rw [exact_extAmbDiff_succ A N hkN p'] at hdiff0
    obtain ⟨β, hβ⟩ := hdiff0
    refine ⟨extContractToTorus A N k p' β, ?_⟩
    rw [← extContractToTorus_comm A N k p' β, hβ, map_sub, hω]
    have hα0 : extContractToTorus A N k (p' + 1) α.1 = 0 := by
      cases k with
      | zero => exact LinearMap.mem_ker.mp α.2
      | succ k' => exact Subtype.ext (LinearMap.mem_ker.mp α.2)
    rw [hα0, sub_zero]
    rfl
  · rintro z ⟨y, hy⟩
    obtain ⟨β, hβ⟩ := surjective_extContractToTorus A N k p' y
    have hω : extContractToTorus A N k (p' + 1) (extAmbDiff A N (k + 1) p' β) = z.1 := by
      rw [extContractToTorus_comm A N k p' β, hβ]
      exact hy
    change Submodule.mkQ (TorusExtQ A N (k + 1) (p' + 1)) (torusExtLiftCocycle A N k (p' + 1) z) = 0
    rw [torusExtLift_welldef A N k (p' + 1) z (extAmbDiff A N (k + 1) p' β) hω]
    have h0 : extAmbDiff A N (k + 1) (p' + 1) (extAmbDiff A N (k + 1) p' β) = 0 :=
      LinearMap.congr_fun (extAmbDiff_comp_extAmbDiff A N (k + 1) p') β
    have hce : (⟨⟨extAmbDiff A N (k + 1) (p' + 1) (extAmbDiff A N (k + 1) p' β), by
          rw [LinearMap.mem_ker, h0, map_zero]⟩,
        Subtype.ext (LinearMap.congr_fun (extAmbDiff_comp_extAmbDiff A N (k + 1) (p' + 1))
          (extAmbDiff A N (k + 1) p' β))⟩ :
        LinearMap.ker (torusExtDiff A N (k + 1) (p' + 2))) = 0 := Subtype.ext (Subtype.ext h0)
    rw [hce, map_zero]

/-- **Exact Connecting Isomorphism** `H^p(K(N, k)) ≃ₗ[A] H^{p+1}(K(N, k + 1))` for all `k + 1 < N`
and all `p : ℕ` (`\label{thm:sct-ple-delta-collapse}`). -/
def torusExtConnectingEquiv {k : ℕ} (hkN : k + 1 < N) :
    ∀ p : ℕ, TorusExtCohom A N k p ≃ₗ[A] TorusExtCohom A N (k + 1) (p + 1)
  | 0 => LinearEquiv.ofBijective (torusExtDeltaRaw A N k 0)
      ⟨LinearMap.ker_eq_bot.mp (ker_torusExtDeltaRaw_zero A N hkN),
        surjective_torusExtDeltaRaw A N hkN 0⟩
  | p' + 1 => LinearEquiv.ofBijective
      (Submodule.liftQ (TorusExtQ A N k p') (torusExtDeltaRaw A N k (p' + 1))
        (le_of_eq (ker_torusExtDeltaRaw_succ A N hkN p').symm))
      ⟨LinearMap.ker_eq_bot.mp (by
          rw [Submodule.ker_liftQ, ker_torusExtDeltaRaw_succ A N hkN p', Submodule.mkQ_map_self]),
        fun q ↦ by
          obtain ⟨z, hz⟩ := surjective_torusExtDeltaRaw A N hkN (p' + 1) q
          exact ⟨Submodule.mkQ (TorusExtQ A N k p') z, hz⟩⟩

/-- Degree-`0` vanishing of `TorusExtCohom A N (k + 1) 0` for `k + 1 < N`
(`\label{thm:sct-ple-delta-collapse}`). -/
theorem subsingleton_torusExtCohom_succ_zero {k : ℕ} (hkN : k + 1 < N) :
    Subsingleton (TorusExtCohom A N (k + 1) 0) := by
  refine ⟨fun x y ↦ ?_⟩
  have h0 : ∀ z : LinearMap.ker (torusExtDiff A N (k + 1) 0), z = 0 := fun z ↦ by
    have hbot := ker_extAmbDiff_zero_eq_bot A N (Nat.succ_pos k) hkN
    have hz : z.1.1 = 0 := (Submodule.eq_bot_iff _).mp hbot _ (congrArg Subtype.val z.2)
    exact Subtype.ext (Subtype.ext hz)
  exact (h0 x).trans (h0 y).symm

/-- **Exact $\Delta^{N-1}$ Čech–Exterior Projective Bundle Collapse Theorem**
(`\label{thm:sct-ple-delta-collapse}`): over ANY commutative ring `A` and for ALL `N ≥ 1` (ZERO
division by `N!`, ZERO `N < r` restriction):
1. `TorusExtCohom A N k k ≃ₗ[A] A` for every `0 ≤ k < N`;
2. `TorusExtCohom A N k p` vanishes (`Subsingleton`) whenever `p ≠ k` or `N ≤ k`. -/
def torusExtCohomDiagEquiv {k : ℕ} (hkN : k < N) :
    TorusExtCohom A N k k ≃ₗ[A] A := by
  induction k with
  | zero =>
    let e0 : LinearMap.ker (torusExtDiff A N 0 0) ≃ₗ[A] LinearMap.ker (starDiff A N ∅ 0) :=
      { toFun := fun f ↦ ⟨f.1 ⟨∅, rfl⟩, congrFun f.2 ⟨∅, rfl⟩⟩
        invFun := fun g ↦ ⟨fun T ↦ by
          have hT : T.1 = ∅ := Finset.card_eq_zero.mp T.2
          exact hT ▸ g.1, funext fun T ↦ by
          have hT : T.1 = ∅ := Finset.card_eq_zero.mp T.2
          cases T with | mk T' hT' =>
            subst hT
            exact g.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun f ↦ by
          apply Subtype.ext
          funext ⟨T', hT'⟩
          have hT : T' = ∅ := Finset.card_eq_zero.mp hT'
          subst hT
          rfl
        right_inv := fun _ ↦ rfl }
    exact e0.trans (starKerZeroEmptyEquiv A N hkN)
  | succ k ih =>
    exact (torusExtConnectingEquiv A N hkN k).symm.trans (ih (Nat.lt_of_succ_lt hkN))

/-- Off-diagonal vanishing `H^p(K(N, k)) = 0` for all `k < N` and `p ≠ k`
(`\label{thm:sct-ple-delta-collapse}`). -/
theorem subsingleton_torusExtCohom_of_ne {k p : ℕ} (hkN : k < N) (hpk : p ≠ k) :
    Subsingleton (TorusExtCohom A N k p) := by
  induction k generalizing p with
  | zero =>
    cases p with
    | zero => exact absurd rfl hpk
    | succ p' =>
      refine ⟨fun x y ↦ ?_⟩
      have h0 : ∀ q : TorusExtCohom A N 0 (p' + 1), q = 0 := fun q ↦ by
        let Q0 := (LinearMap.range (torusExtDiff A N 0 p')).comap
          (LinearMap.ker (torusExtDiff A N 0 (p' + 1))).subtype
        obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective Q0 q
        change Submodule.Quotient.mk (p := Q0) z = 0
        rw [Submodule.Quotient.mk_eq_zero]
        have hmem : z.1 ∈ LinearMap.ker (extAmbDiff A N 0 (p' + 1)) := z.2
        rw [exact_extAmbDiff_succ A N hkN p'] at hmem
        exact hmem
      exact (h0 x).trans (h0 y).symm
  | succ k ih =>
    cases p with
    | zero => exact subsingleton_torusExtCohom_succ_zero A N hkN
    | succ p' =>
      have hsub := ih (Nat.lt_of_succ_lt hkN) (fun h ↦ hpk (congrArg Nat.succ h))
      exact (torusExtConnectingEquiv A N hkN p').toEquiv.symm.subsingleton

/-- Above-rank vanishing `H^p(K(N, k)) = 0` for all `N ≤ k` and all `p : ℕ`
(`\label{thm:sct-ple-delta-collapse}`). -/
theorem subsingleton_torusExtCohom_of_ge {k p : ℕ} (hNk : N ≤ k) :
    Subsingleton (TorusExtCohom A N k p) := by
  have hcoch : Subsingleton (TorusExtCochain A N k p) := by
    cases k with
    | zero =>
      obtain rfl : N = 0 := Nat.eq_zero_of_le_zero hNk
      refine ⟨fun f g ↦ funext fun T ↦ funext fun S ↦ ?_⟩
      have hle : S.1.card ≤ 0 := by
        simpa using Finset.card_le_univ S.1
      have hS := S.2.1
      omega
    | succ k' =>
      refine ⟨fun x y ↦ Subtype.ext (funext fun T ↦ funext fun S ↦ ?_)⟩
      have hle : S.1.card ≤ N := by
        simpa using Finset.card_le_univ S.1
      have hTle : T.1.card ≤ S.1.card := Finset.card_le_card S.2.2
      have hcard : T.1.card = k' + 1 := T.2
      by_cases hgt : N < k' + 1
      · omega
      · have hEq : k' + 1 = N := by omega
        have hSU : S.1 = Finset.univ := Finset.eq_univ_of_card S.1 (by
          rw [Fintype.card_fin]
          omega)
        have hTU : T.1 = Finset.univ := Finset.eq_univ_of_card T.1 (by
          rw [Fintype.card_fin]
          omega)
        have hne : S.1.Nonempty := Finset.card_pos.mp (by omega)
        let m := S.1.min' hne
        have hmT : m ∈ T.1 := hTU ▸ Finset.mem_univ m
        have hsub0 : ∀ z : LinearMap.ker (extContract A N k' p), z.1 T S = 0 := fun z ↦ by
          have hct := congrFun (congrFun (LinearMap.mem_ker.mp z.2)
            ⟨T.1.erase m, by
              rw [Finset.card_erase_of_mem hmT, T.2]
              omega⟩)
            ⟨S.1, S.2.1, (Finset.erase_subset m T.1).trans S.2.2⟩
          have hsdiff : S.1 \ (T.1.erase m) = {m} := by
            ext u
            simp only [hSU, hTU, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_erase, true_and,
              not_and, Finset.mem_singleton]
            tauto
          change ∑ u ∈ (S.1 \ (T.1.erase m)).attach, _ = 0 at hct
          have hmin : m ∈ S.1 \ (T.1.erase m) := hsdiff ▸ Finset.mem_singleton_self m
          rw [Finset.sum_eq_single ⟨m, hmin⟩] at hct
          · dsimp only at hct
            have hzeq : z.1 ⟨insert m (T.1.erase m), by
                rw [Finset.card_insert_of_notMem (Finset.notMem_erase m T.1),
                  Finset.card_erase_of_mem hmT, T.2]
                omega⟩
                ⟨S.1, S.2.1, Finset.insert_subset (Finset.mem_sdiff.mp hmin).1
                  ((Finset.erase_subset m T.1).trans S.2.2)⟩ = z.1 T S :=
              extAmb_congr z.1 (Finset.insert_erase hmT) rfl
            rw [hzeq] at hct
            have hmul := congrArg (fun a : A ↦ faceSign (insert m (T.1.erase m)) m • a) hct
            rw [smul_zero, ← mul_smul, faceSign_mul_self, one_smul] at hmul
            exact hmul
          · intro u _ hum
            exact absurd (Subtype.ext (Finset.mem_singleton.mp (hsdiff ▸ u.2))) hum
          · intro h
            exact absurd (Finset.mem_attach _ ⟨m, hmin⟩) h
        exact (hsub0 x).trans (hsub0 y).symm
  cases p with
  | zero => exact ⟨fun x y ↦ Subtype.ext (Subsingleton.elim x.1 y.1)⟩
  | succ p' =>
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨x', rfl⟩ := Submodule.mkQ_surjective _ x
    obtain ⟨y', rfl⟩ := Submodule.mkQ_surjective _ y
    exact congrArg _ (Subtype.ext (Subsingleton.elim x'.1 y'.1))

end ExteriorCollapse

/-! ### 3. Projective Line $\mathbb{P}^1_R$ Standard Cover and Two-Chart Basis Bijection -/

section ProjectiveLineBridge

variable (R : Type u) [CommRing R]

/-- `projSpaceScheme R 2` is definitionally `TauCeti.AlgebraicGeometry.projectiveLine R`
(`\label{thm:sct-ple-p1}`). -/
theorem projSpaceScheme_two_eq_projectiveLine :
    projSpaceScheme R 2 = projectiveLine R := rfl

/-- The two standard charts `D₊(X₀)` and `D₊(X₁)` cover `ℙ¹_R` (`\label{thm:sct-ple-p1}`). -/
theorem projBasicOpen_two_sup_eq_top :
    projBasicOpen R 2 0 ⊔ projBasicOpen R 2 1 = ⊤ := by
  refine le_antisymm le_top ?_
  rw [← iSup_projBasicOpen_eq_top R 2]
  exact iSup_le fun i ↦ by
    fin_cases i
    · exact le_sup_left
    · exact le_sup_right

/-- **Two-Chart Basis Bijection** (`\label{thm:sct-ple-p1-split}`): if a ring homomorphism
`π : A →+* B`, an additive map `res : B →+ A`, and an element `ξ : B` satisfy exactness
`0 → A →[π] B →[res] A` with `res (π a * ξ) = a` for all `a : A`, then the map
`p ↦ π p.1 + π p.2 * ξ` from `A × A` to `B` is bijective. -/
theorem projLine_twoChart_basis {A B : Type*} [CommRing A] [CommRing B]
    (π : A →+* B) (res : B →+ A) (ξ : B)
    (hπ_inj : Function.Injective π)
    (hres_π : ∀ a : A, res (π a) = 0)
    (hexact : ∀ b : B, res b = 0 → ∃ a : A, π a = b)
    (hres_ξ : ∀ a : A, res (π a * ξ) = a) :
    Function.Bijective (fun p : A × A ↦ π p.1 + π p.2 * ξ) := by
  refine ⟨fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ ?_, fun y ↦ ?_⟩
  · have hb : b₁ = b₂ := by
      have hr := congrArg res h
      rw [map_add, map_add, hres_π, hres_π, zero_add, zero_add, hres_ξ, hres_ξ] at hr
      exact hr
    subst hb
    have ha : π a₁ = π a₂ := add_right_cancel h
    exact Prod.ext (hπ_inj ha) rfl
  · have hker : res (y - π (res y) * ξ) = 0 := by
      rw [map_sub, hres_ξ, sub_self]
    obtain ⟨a, ha⟩ := hexact _ hker
    refine ⟨(a, res y), ?_⟩
    dsimp only
    rw [ha, sub_add_cancel]

end ProjectiveLineBridge

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.ProjLineEtale
