module

public import PaperLib.RingTheory.QuasiFrobenius.Nakayama
public import PaperLib.RingTheory.Noncommutative.VRing
public import Mathlib.SetTheory.Cardinal.Continuum

import PaperLib.RingTheory.Semisimple.Homological
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.Tactic.NoncommRing

/-!
# Rings Without Indecomposable Left Summands and Herbera's Continuum Theorem

Let `R` be a nontrivial associative unital ring. Following D. Herbera, *Simple modules over small
rings* (Contemp. Math. **480**, 2009, Theorem 2.5), this module studies rings without
indecomposable nonzero left direct summands
(`PaperLib.RingTheory.Noncommutative.HasNoIndecomposableLeftSummands`) and proves that whenever
such a ring is generated as an algebra (or spanned as a module) over its center `Subring.center R`
by strictly fewer than `2 ^ ℵ₀` elements, `R` admits a continuum-sized family of maximal left
ideals with pairwise non-isomorphic simple quotients, hence at least `2 ^ ℵ₀` isomorphism classes
of simple left `R`-modules (`Ring.SimpleModuleIsoClass R`).

## Main declarations

All declarations live in `PaperLib.RingTheory.Noncommutative`:

- `PaperLib.RingTheory.Noncommutative.HasNoIndecomposableLeftSummands`,
  `PaperLib.RingTheory.Noncommutative.RingEquiv.hasNoIndecomposableLeftSummands_iff`,
  `PaperLib.RingTheory.Noncommutative.hasNoIndecomposableLeftSummands_iff_forall_isIdempotentElem`,
  `IsVonNeumannRegular.hasNoIndecomposableLeftSummands_of_socle_eq_bot`,
  `IsVonNeumannRegular.hasNoIndecomposableLeftSummands_of_isSimpleRing`.
- `PaperLib.RingTheory.Noncommutative.exists_isCoatom_pairwise_isEmpty_of_span_center`,
  `PaperLib.RingTheory.Noncommutative.lift_continuum_le_simpleModuleIsoClass_of_span_center`,
  `PaperLib.RingTheory.Noncommutative.exists_isCoatom_pairwise_isEmpty_of_adjoin_center`,
  `PaperLib.RingTheory.Noncommutative.lift_continuum_le_simpleModuleIsoClass_of_adjoin_center`.
- `PaperLib.RingTheory.Noncommutative.exists_isCoatom_card_continuum_of_span_center`,
  `PaperLib.RingTheory.Noncommutative.continuum_le_simpleModuleIsoClass_of_span_center`,
  `PaperLib.RingTheory.Noncommutative.exists_isCoatom_card_continuum`,
  `PaperLib.RingTheory.Noncommutative.continuum_le_simpleModuleIsoClass`.
- `IsVonNeumannRegular.exists_isCoatom_pairwise_isEmpty_of_socle_eq_bot`,
  `IsVonNeumannRegular.lift_continuum_le_simpleModuleIsoClass_of_socle_eq_bot`,
  `IsVonNeumannRegular.lift_continuum_le_simpleModuleIsoClass_of_isSimpleRing`.

## References

* D. Herbera, "Simple modules over small rings", *Contemp. Math.* **480** (2009),
  `doi:10.1090/conm/480/09375`.
* K. R. Goodearl, *Von Neumann Regular Rings*, 2nd ed., Krieger Publishing Co., 1991.
* C. Faith, *Lectures on Injective Modules and Quotient Rings*, Springer-Verlag, Berlin, 1967,
  `doi:10.1007/bfb0074319`.
* T. Y. Lam, *Lectures on Modules and Rings*, Graduate Texts in Mathematics **189**, Springer,
  New York, 1999, `doi:10.1007/978-1-4612-0525-8`.
-/

public section

open scoped Cardinal

universe u v

/-! ### 1. Absence of Indecomposable Left Summands and Idempotent Splitting -/

namespace PaperLib.RingTheory.Noncommutative

/-- A ring `R` *has no indecomposable left direct summands* if for every pair of complementary left
ideals `L` and `K` of `R` with `L ≠ ⊥`, the left `R`-module `L` is not indecomposable. -/
@[expose] def HasNoIndecomposableLeftSummands (R : Type u) [Ring R] : Prop :=
  ∀ L K : Ideal R, IsCompl L K → L ≠ ⊥ → ¬ TauCeti.IsIndecomposableModule R L

/-- Explicit definition of
`PaperLib.RingTheory.Noncommutative.HasNoIndecomposableLeftSummands`. -/
theorem hasNoIndecomposableLeftSummands_def {R : Type u} [Ring R] :
    HasNoIndecomposableLeftSummands R =
      ∀ L K : Ideal R, IsCompl L K → L ≠ ⊥ → ¬ TauCeti.IsIndecomposableModule R L :=
  rfl

/-- Unfolding characterization of
`PaperLib.RingTheory.Noncommutative.HasNoIndecomposableLeftSummands`. -/
@[grind =]
theorem hasNoIndecomposableLeftSummands_iff {R : Type u} [Ring R] :
    HasNoIndecomposableLeftSummands R ↔
      ∀ L K : Ideal R, IsCompl L K → L ≠ ⊥ → ¬ TauCeti.IsIndecomposableModule R L :=
  Iff.rfl

attribute [local instance] RingHomInvPair.of_ringEquiv in
/-- A ring equivalence `e : R ≃+* S` transports `HasNoIndecomposableLeftSummands` across arbitrary
universes. -/
theorem RingEquiv.hasNoIndecomposableLeftSummands {R : Type u} {S : Type v}
    [Ring R] [Ring S] (e : R ≃+* S) (hR : HasNoIndecomposableLeftSummands R) :
    HasNoIndecomposableLeftSummands S := by
  intro L K hLK hL hind
  let o : Ideal R ≃o Ideal S := Submodule.orderIsoMapComap e.toSemilinearEquiv
  have hcompl : IsCompl (o.symm L) (o.symm K) := o.symm.isCompl hLK
  have hne : o.symm L ≠ ⊥ := fun h0 ↦ hL (by simpa using congrArg o h0)
  let φ : (o.symm L : Ideal R) ≃ₛₗ[RingHomClass.toRingHom e] L :=
    { toFun x := ⟨e x.1, x.2⟩
      invFun y := ⟨e.symm y.1, by change e (e.symm y.1) ∈ L; simp [y.2]⟩
      left_inv x := Subtype.ext (e.symm_apply_apply x.1)
      right_inv y := Subtype.ext (e.apply_symm_apply y.1)
      map_add' x₁ x₂ := Subtype.ext (map_add e x₁.1 x₂.1)
      map_smul' r x := Subtype.ext (map_mul e r x.1) }
  exact hR (o.symm L) (o.symm K) hcompl hne (hind.of_linearEquiv φ.symm)

/-- Ring-equivalence invariance of `HasNoIndecomposableLeftSummands` across arbitrary
universes. -/
theorem RingEquiv.hasNoIndecomposableLeftSummands_iff {R : Type u} {S : Type v}
    [Ring R] [Ring S] (e : R ≃+* S) :
    HasNoIndecomposableLeftSummands R ↔ HasNoIndecomposableLeftSummands S :=
  ⟨RingEquiv.hasNoIndecomposableLeftSummands e,
    RingEquiv.hasNoIndecomposableLeftSummands e.symm⟩

private lemma isCompl_span_singleton_one_sub {R : Type*} [Ring R] {e : R}
    (he : IsIdempotentElem e) :
    IsCompl (Ideal.span ({e} : Set R)) (Ideal.span ({1 - e} : Set R)) := by
  refine ⟨disjoint_iff_inf_le.mpr fun x ⟨hxe, hx1⟩ ↦ ?_, codisjoint_iff_le_sup.mpr fun x _ ↦ ?_⟩
  · have h1 : x * e = x := (TauCeti.mem_span_singleton_iff_mul_eq_self he).mp hxe
    have h2 : x * (1 - e) = x := (TauCeti.mem_span_singleton_iff_mul_eq_self he.one_sub).mp hx1
    have h0 : x = 0 := by
      calc
        x = x * (1 - e) := h2.symm
        _ = x * e * (1 - e) := by rw [h1]
        _ = x * (e * (1 - e)) := mul_assoc x e (1 - e)
        _ = 0 := by rw [he.mul_one_sub_self, mul_zero]
    exact (Submodule.mem_bot R).mpr h0
  · refine Submodule.mem_sup.mpr ⟨x * e, Ideal.mem_span_singleton'.mpr ⟨x, rfl⟩,
      x * (1 - e), Ideal.mem_span_singleton'.mpr ⟨x, rfl⟩, ?_⟩
    noncomm_ring

/-- Algebraic characterization of `HasNoIndecomposableLeftSummands`: `R` has no indecomposable
nonzero left direct summands if and only if every nonzero idempotent `e : R` decomposes as
`e = e₁ + e₂` for nonzero orthogonal idempotents `e₁, e₂ : R`. -/
theorem hasNoIndecomposableLeftSummands_iff_forall_isIdempotentElem {R : Type u} [Ring R] :
    HasNoIndecomposableLeftSummands R ↔
      ∀ e : R, IsIdempotentElem e → e ≠ 0 →
        ∃ e₁ e₂ : R, IsIdempotentElem e₁ ∧ IsIdempotentElem e₂ ∧
          e₁ ≠ 0 ∧ e₂ ≠ 0 ∧ e₁ * e₂ = 0 ∧ e₂ * e₁ = 0 ∧ e = e₁ + e₂ := by
  refine ⟨fun hR e he he0 ↦ ?_, fun hsplit L K hLK hL hind ↦ ?_⟩
  · have hne_bot : (Ideal.span ({e} : Set R)) ≠ ⊥ := by
      rwa [Ne, Ideal.span_singleton_eq_bot]
    have hnot_prim : ¬ TauCeti.IsPrimitiveIdempotent e :=
      mt (TauCeti.isPrimitiveIdempotent_iff_isIndecomposableModule he).mp
        (hR _ _ (isCompl_span_singleton_one_sub he) hne_bot)
    by_contra! hall
    refine hnot_prim ⟨he, he0, fun {e₁ e₂} h₁ h₂ h₁₂ h₂₁ hsum ↦ ?_⟩
    by_cases h10 : e₁ = 0
    · exact Or.inl h10
    · exact Or.inr (Classical.byContradiction fun h20 ↦
        hall e₁ e₂ h₁ h₂ h10 h20 h₁₂ h₂₁ hsum.symm)
  · obtain ⟨e, heL, f, hfK, hef⟩ := Submodule.mem_sup.mp (hLK.sup_eq_top ▸ Submodule.mem_top)
    have hmul_e : ∀ x ∈ L, x * e = x := fun x hx ↦ by
      have hsub : x - x * e = x * f := by
        calc x - x * e = x * 1 - x * e := by rw [mul_one]
          _ = x * (e + f) - x * e := by rw [hef]
          _ = x * f := by noncomm_ring
      have hmemL : x - x * e ∈ L := L.sub_mem hx (L.mul_mem_left x heL)
      have hmemK : x - x * e ∈ K := hsub.symm ▸ K.mul_mem_left x hfK
      exact (sub_eq_zero.mp ((Submodule.mem_bot R).mp (hLK.inf_eq_bot ▸ ⟨hmemL, hmemK⟩))).symm
    have he_idem : IsIdempotentElem e := hmul_e e heL
    have hL_eq : L = Ideal.span ({e} : Set R) :=
      le_antisymm (fun x hx ↦ Ideal.mem_span_singleton'.mpr ⟨x, hmul_e x hx⟩)
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr heL))
    have he0 : e ≠ 0 := fun h0 ↦ hL (by simp [hL_eq, h0])
    obtain ⟨e₁, e₂, h₁, h₂, h10, h20, h₁₂, h₂₁, hsum⟩ := hsplit e he_idem he0
    have hprim : TauCeti.IsPrimitiveIdempotent e :=
      (TauCeti.isPrimitiveIdempotent_iff_isIndecomposableModule he_idem).mpr (hL_eq ▸ hind)
    exact (hprim.eq_zero_or_eq_zero_of_add h₁ h₂ h₁₂ h₂₁ hsum.symm).elim h10 h20

/-- Every von Neumann regular ring `R` with `TauCeti.socle R R = ⊥` has no indecomposable left
direct summands. -/
theorem IsVonNeumannRegular.hasNoIndecomposableLeftSummands_of_socle_eq_bot {R : Type u} [Ring R]
    [Ring.IsVonNeumannRegular R] (hsoc : TauCeti.socle R R = ⊥) :
    HasNoIndecomposableLeftSummands R := by
  intro L K _ _ hind
  have hnot_simple : ¬ IsSimpleModule R L := TauCeti.socle_eq_bot_iff.mp hsoc L
  have : Nontrivial L := hind.nontrivial
  have hex_proper : ∃ N : Submodule R L, N ≠ ⊥ ∧ N ≠ ⊤ := by
    by_contra! hall
    exact hnot_simple ((isSimpleModule_iff R L).mpr ⟨fun N ↦ or_iff_not_imp_left.mpr (hall N)⟩)
  obtain ⟨N, hN_bot, hN_top⟩ := hex_proper
  obtain ⟨x, hxN, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN_bot
  obtain ⟨f, hf, hspan_f⟩ :=
    Ring.IsVonNeumannRegular.exists_isIdempotentElem_span_singleton x.1
  let A : Ideal R := Ideal.span ({f} : Set R)
  let C : Ideal R := Ideal.span ({1 - f} : Set R)
  have hAC : IsCompl A C := isCompl_span_singleton_one_sub hf
  have haA : x.1 ∈ A := by
    change x.1 ∈ Ideal.span ({f} : Set R); rw [← hspan_f]; exact Ideal.mem_span_singleton_self x.1
  have hA_le_N : Submodule.comap L.subtype A ≤ N := fun y hy ↦ by
    have hy_span : y.1 ∈ Ideal.span ({x.1} : Set R) := by
      change y.1 ∈ Ideal.span ({f} : Set R) at hy; rwa [← hspan_f] at hy
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hy_span
    exact (Subtype.ext hr.symm : y = r • x) ▸ N.smul_mem r hxN
  have hA_le_L : A ≤ L := by
    change Ideal.span ({f} : Set R) ≤ L; rw [← hspan_f]
    exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr x.2)
  have hcompl_L : IsCompl (Submodule.comap L.subtype A) (Submodule.comap L.subtype (L ⊓ C)) := by
    refine ⟨disjoint_iff_inf_le.mpr fun y ⟨hyA, hyC⟩ ↦ ?_,
      codisjoint_iff_le_sup.mpr fun y _ ↦ ?_⟩
    · exact (Submodule.mem_bot R).mpr
        (Subtype.ext ((Submodule.mem_bot R).mp (hAC.inf_eq_bot ▸ ⟨hyA, hyC.2⟩)))
    · obtain ⟨u, huA, v, hvC, huv⟩ :=
        Submodule.mem_sup.mp (hAC.sup_eq_top ▸ (Submodule.mem_top : y.1 ∈ ⊤))
      have huL : u ∈ L := hA_le_L huA
      have hvL : v ∈ L := eq_sub_of_add_eq' huv ▸ L.sub_mem y.2 huL
      exact Submodule.mem_sup.mpr ⟨⟨u, huL⟩, huA, ⟨v, hvL⟩, ⟨hvL, hvC⟩, Subtype.ext huv⟩
  rcases hind.eq_bot_or_eq_bot hcompl_L with hAbot | hCbot
  · exact hx0 ((Submodule.mem_bot R).mp (hAbot ▸ (haA : x ∈ Submodule.comap L.subtype A)))
  · have hAtop : Submodule.comap L.subtype A = ⊤ := by simpa [hCbot] using hcompl_L.sup_eq_top
    exact hN_top (top_le_iff.mp (hAtop ▸ hA_le_N))

/-- Every simple non-semisimple von Neumann regular ring has no indecomposable left direct
summands. -/
theorem IsVonNeumannRegular.hasNoIndecomposableLeftSummands_of_isSimpleRing {R : Type u} [Ring R]
    [Ring.IsVonNeumannRegular R] [IsSimpleRing R] (h : ¬ IsSemisimpleRing R) :
    HasNoIndecomposableLeftSummands R :=
  IsVonNeumannRegular.hasNoIndecomposableLeftSummands_of_socle_eq_bot
    (socle_self_eq_bot_of_isSimpleRing h)

/-! ### 2. Binary Idempotent Trees and Herbera's Continuum Simple-Module Theorem -/

section HerberaProof

private noncomputable def splitPair {R : Type u} [Ring R]
    (hR : HasNoIndecomposableLeftSummands R) (x : R) : R × R := by
  classical
  exact if hx : IsIdempotentElem x ∧ x ≠ 0 then
    let hex := (hasNoIndecomposableLeftSummands_iff_forall_isIdempotentElem.mp hR) x hx.1 hx.2
    (hex.choose, hex.choose_spec.choose)
  else (0, 0)

private lemma splitPair_spec {R : Type u} [Ring R] (hR : HasNoIndecomposableLeftSummands R)
    {x : R} (hx : IsIdempotentElem x) (hx0 : x ≠ 0) :
    let p := splitPair hR x
    IsIdempotentElem p.1 ∧ IsIdempotentElem p.2 ∧ p.1 ≠ 0 ∧ p.2 ≠ 0 ∧
      p.1 * p.2 = 0 ∧ p.2 * p.1 = 0 ∧ x = p.1 + p.2 := by
  classical
  dsimp only [splitPair]; split_ifs with hcond
  · exact ((hasNoIndecomposableLeftSummands_iff_forall_isIdempotentElem.mp hR)
      x hcond.1 hcond.2).choose_spec.choose_spec
  · exact absurd ⟨hx, hx0⟩ hcond

private noncomputable def treeIdem {R : Type u} [Ring R]
    (hR : HasNoIndecomposableLeftSummands R) (w : List Bool) : R :=
  w.foldl (fun x b ↦ cond b (splitPair hR x).2 (splitPair hR x).1) 1

private lemma treeIdem_append_singleton {R : Type u} [Ring R]
    (hR : HasNoIndecomposableLeftSummands R) (w : List Bool) (b : Bool) :
    treeIdem hR (w ++ [b]) = cond b (splitPair hR (treeIdem hR w)).2
      (splitPair hR (treeIdem hR w)).1 := by simp [treeIdem]

private lemma treeIdem_idem_and_ne_zero {R : Type u} [Ring R] [Nontrivial R]
    (hR : HasNoIndecomposableLeftSummands R) (w : List Bool) :
    IsIdempotentElem (treeIdem hR w) ∧ treeIdem hR w ≠ 0 := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨IsIdempotentElem.one, one_ne_zero⟩
  | append_singleton w b ih =>
    have hsp := splitPair_spec hR ih.1 ih.2
    rw [treeIdem_append_singleton]
    cases b
    · exact ⟨hsp.1, hsp.2.2.1⟩
    · exact ⟨hsp.2.1, hsp.2.2.2.1⟩

private lemma treeIdem_step_props {R : Type u} [Ring R] [Nontrivial R]
    (hR : HasNoIndecomposableLeftSummands R) (w : List Bool) :
    treeIdem hR w = treeIdem hR (w ++ [false]) + treeIdem hR (w ++ [true]) ∧
      treeIdem hR (w ++ [false]) * treeIdem hR (w ++ [true]) = 0 ∧
      treeIdem hR (w ++ [true]) * treeIdem hR (w ++ [false]) = 0 := by
  obtain ⟨hidem, hne⟩ := treeIdem_idem_and_ne_zero hR w
  have hsp := splitPair_spec hR hidem hne
  rw [treeIdem_append_singleton, treeIdem_append_singleton]
  exact ⟨hsp.2.2.2.2.2.2, hsp.2.2.2.2.1, hsp.2.2.2.2.2.1⟩

private lemma treeIdem_mul_append_singleton {R : Type u} [Ring R] [Nontrivial R]
    (hR : HasNoIndecomposableLeftSummands R) (w : List Bool) (b : Bool) :
    treeIdem hR w * treeIdem hR (w ++ [b]) = treeIdem hR (w ++ [b]) ∧
      treeIdem hR (w ++ [b]) * treeIdem hR w = treeIdem hR (w ++ [b]) := by
  obtain ⟨hsum, h01, h10⟩ := treeIdem_step_props hR w
  have hb := (treeIdem_idem_and_ne_zero hR (w ++ [b])).1
  cases b
  · exact ⟨by rw [hsum, add_mul, hb.eq, h10, add_zero],
      by rw [hsum, mul_add, hb.eq, h01, add_zero]⟩
  · exact ⟨by rw [hsum, add_mul, h01, hb.eq, zero_add],
      by rw [hsum, mul_add, h10, hb.eq, zero_add]⟩

private lemma treeIdem_mul_append {R : Type u} [Ring R] [Nontrivial R]
    (hR : HasNoIndecomposableLeftSummands R) (w u : List Bool) :
    treeIdem hR w * treeIdem hR (w ++ u) = treeIdem hR (w ++ u) ∧
      treeIdem hR (w ++ u) * treeIdem hR w = treeIdem hR (w ++ u) := by
  induction u using List.reverseRecOn with
  | nil => simp only [List.append_nil]; have hw := (treeIdem_idem_and_ne_zero hR w).1
           exact ⟨hw.eq, hw.eq⟩
  | append_singleton u b ih =>
    rw [← List.append_assoc]
    obtain ⟨hl, hr⟩ := treeIdem_mul_append_singleton hR (w ++ u) b
    exact ⟨by rw [← hl, ← mul_assoc, ih.1], by rw [← hr, mul_assoc, ih.2]⟩

private lemma span_one_sub_treeIdem_le_append {R : Type u} [Ring R] [Nontrivial R]
    (hR : HasNoIndecomposableLeftSummands R) (w u : List Bool) :
    Ideal.span ({1 - treeIdem hR w} : Set R) ≤
      Ideal.span ({1 - treeIdem hR (w ++ u)} : Set R) := by
  rw [Ideal.span_le, Set.singleton_subset_iff]
  refine Ideal.mem_span_singleton'.mpr ⟨1 - treeIdem hR w, ?_⟩
  have hmul := (treeIdem_mul_append hR w u).1
  calc (1 - treeIdem hR w) * (1 - treeIdem hR (w ++ u))
      = 1 - treeIdem hR (w ++ u) - treeIdem hR w + treeIdem hR w * treeIdem hR (w ++ u) := by
        noncomm_ring
    _ = 1 - treeIdem hR w := by rw [hmul]; abel

private lemma treeIdem_mul_eq_zero_of_length_eq {R : Type u} [Ring R] [Nontrivial R]
    (hR : HasNoIndecomposableLeftSummands R) {w₁ w₂ : List Bool}
    (hlen : w₁.length = w₂.length) (hne : w₁ ≠ w₂) :
    treeIdem hR w₁ * treeIdem hR w₂ = 0 := by
  induction w₁ using List.reverseRecOn generalizing w₂ with
  | nil => exact absurd (List.length_eq_zero_iff.mp hlen.symm).symm hne
  | append_singleton u₁ b₁ ih =>
    induction w₂ using List.reverseRecOn with
    | nil => simp at hlen
    | append_singleton u₂ b₂ _ =>
      simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hlen
      by_cases hu : u₁ = u₂
      · subst hu
        have hb : b₁ ≠ b₂ := fun h ↦ hne (by rw [h])
        obtain ⟨-, h01, h10⟩ := treeIdem_step_props hR u₁
        cases b₁ <;> cases b₂ <;> first | exact absurd rfl hb | exact h01 | exact h10
      · calc treeIdem hR (u₁ ++ [b₁]) * treeIdem hR (u₂ ++ [b₂])
            = (treeIdem hR (u₁ ++ [b₁]) * treeIdem hR u₁) *
                (treeIdem hR u₂ * treeIdem hR (u₂ ++ [b₂])) := by
              rw [(treeIdem_mul_append_singleton hR u₁ b₁).2,
                (treeIdem_mul_append_singleton hR u₂ b₂).1]
          _ = treeIdem hR (u₁ ++ [b₁]) * (treeIdem hR u₁ * treeIdem hR u₂) *
                treeIdem hR (u₂ ++ [b₂]) := by simp only [mul_assoc]
          _ = 0 := by rw [ih hlen hu, mul_zero, zero_mul]

private def branchPfx (σ : ℕ → Bool) (m : ℕ) : List Bool := (List.range m).map σ

private lemma branchPfx_length (σ : ℕ → Bool) (m : ℕ) : (branchPfx σ m).length = m := by
  simp [branchPfx]

private lemma branchPfx_mono_span {R : Type u} [Ring R] [Nontrivial R]
    (hR : HasNoIndecomposableLeftSummands R) (σ : ℕ → Bool) :
    Monotone (fun m : ℕ ↦ Ideal.span ({1 - treeIdem hR (branchPfx σ m)} : Set R)) := by
  refine monotone_nat_of_le_succ fun m ↦ ?_
  have hsucc : branchPfx σ (m + 1) = branchPfx σ m ++ [σ m] := by simp [branchPfx, List.range_succ]
  exact hsucc ▸ span_one_sub_treeIdem_le_append hR (branchPfx σ m) [σ m]

private lemma branchPfx_ne_of_lt {σ τ : ℕ → Bool} {k m : ℕ} (hk : σ k ≠ τ k) (hkm : k < m) :
    branchPfx σ m ≠ branchPfx τ m := fun heq ↦
  hk (by simpa [branchPfx, hkm] using congrArg (fun l : List Bool ↦ l[k]?) heq)

private lemma exists_branchMaximal {R : Type u} [Ring R] [Nontrivial R]
    (hR : HasNoIndecomposableLeftSummands R) (σ : ℕ → Bool) :
    ∃ 𝔪 : Ideal R, 𝔪.IsMaximal ∧ ∀ m : ℕ, 1 - treeIdem hR (branchPfx σ m) ∈ 𝔪 := by
  let chain : ℕ → Ideal R := fun m ↦ Ideal.span ({1 - treeIdem hR (branchPfx σ m)} : Set R)
  have hmono : Monotone chain := branchPfx_mono_span hR σ
  let I : Ideal R := ⨆ m : ℕ, chain m
  have hne_top : I ≠ ⊤ := fun htop ↦ by
    have h1 : (1 : R) ∈ I := htop ▸ Submodule.mem_top
    change (1 : R) ∈ ⨆ m : ℕ, chain m at h1
    rcases (Submodule.mem_iSup_of_directed chain hmono.directed_le).mp h1 with ⟨m, hm⟩
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hm
    obtain ⟨hidem, hne0⟩ := treeIdem_idem_and_ne_zero hR (branchPfx σ m)
    refine hne0 ?_
    calc treeIdem hR (branchPfx σ m) = 1 * treeIdem hR (branchPfx σ m) := (one_mul _).symm
      _ = r * (1 - treeIdem hR (branchPfx σ m)) * treeIdem hR (branchPfx σ m) :=
        congrArg (· * treeIdem hR (branchPfx σ m)) hr.symm
      _ = r * ((1 - treeIdem hR (branchPfx σ m)) * treeIdem hR (branchPfx σ m)) := mul_assoc _ _ _
      _ = 0 := by rw [hidem.one_sub_mul_self, mul_zero]
  obtain ⟨𝔪, hmax, hle⟩ := Ideal.exists_le_maximal I hne_top
  exact ⟨𝔪, hmax, fun m ↦ hle (Submodule.mem_iSup_of_mem m (Ideal.mem_span_singleton_self _))⟩

/-- **Herbera's Continuum Simple-Module Theorem (central module-span form, same-universe family)**:
if `R : Type u` is a nontrivial ring with no indecomposable left direct summands and `R` is spanned
over `Subring.center R` by a subset `s : Set R` with `#s < Cardinal.lift.{u} 𝔠`, then there exists
an indexed family `M : ι → Ideal R` (`ι : Type u`) of maximal left ideals of cardinality
`Cardinal.lift.{u} 𝔠` whose simple quotients `R ⧸ M i` are pairwise non-isomorphic. -/
theorem exists_isCoatom_pairwise_isEmpty_of_span_center {R : Type u} [Ring R] [Nontrivial R]
    (hR : HasNoIndecomposableLeftSummands R) {s : Set R}
    (hspan : Submodule.span (Subring.center R) s = ⊤)
    (hs : #s < Cardinal.lift.{u, 0} 𝔠) :
    ∃ (ι : Type u) (M : ι → Ideal R), (∀ i, IsCoatom (M i)) ∧
      #ι = Cardinal.lift.{u, 0} 𝔠 ∧
      Pairwise fun i j ↦ IsEmpty ((R ⧸ M i) ≃ₗ[R] (R ⧸ M j)) := by
  classical
  let X : Type u := ULift.{u} (ℕ → Bool)
  have hcardX : #X = Cardinal.lift.{u, 0} 𝔠 := by simp [X]
  choose 𝔪 h𝔪_max h𝔪_mem using fun x : X ↦ exists_branchMaximal hR x.down
  let κ : Cardinal.{u} := max ℵ₀ #s
  have haleph0_le : ℵ₀ ≤ κ := le_max_left ℵ₀ #s
  have hs_le : #s ≤ κ := le_max_right ℵ₀ #s
  have hκ_lt : κ < Cardinal.lift.{u, 0} 𝔠 :=
    max_lt (by simpa using Cardinal.aleph0_lt_continuum) hs
  have hfiber : ∀ x₀ : X,
      #{x : X // Nonempty ((R ⧸ 𝔪 x) ≃ₗ[R] (R ⧸ 𝔪 x₀))} ≤ κ := fun x₀ ↦ by
    let S₀ : Type u := R ⧸ 𝔪 x₀
    have : IsSimpleModule R S₀ :=
      isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp (h𝔪_max x₀))
    let D : Type u := Module.End R S₀
    let c : ∀ x : X, R ⧸ 𝔪 x := fun x ↦ Submodule.Quotient.mk 1
    have hc_ne : ∀ x : X, c x ≠ 0 := fun x h0 ↦
      (h𝔪_max x).ne_top ((Ideal.eq_top_iff_one (𝔪 x)).mpr ((Submodule.Quotient.mk_eq_zero _).mp h0))
    have hc_fix : ∀ (x : X) (m : ℕ), treeIdem hR (branchPfx x.down m) • c x = c x := fun x m ↦ by
      have hmem : (1 - treeIdem hR (branchPfx x.down m)) • c x = 0 := by
        change Submodule.Quotient.mk ((1 - treeIdem hR (branchPfx x.down m)) * 1) = 0
        rw [mul_one]; exact (Submodule.Quotient.mk_eq_zero _).mpr (h𝔪_mem x m)
      rwa [sub_smul, one_smul, sub_eq_zero, eq_comm] at hmem
    have hc_kill : ∀ {x y : X} {m : ℕ}, branchPfx y.down m ≠ branchPfx x.down m →
        treeIdem hR (branchPfx y.down m) • c x = 0 := fun {x y m} hne ↦ by
      have hmul0 := treeIdem_mul_eq_zero_of_length_eq hR
        ((branchPfx_length _ m).trans (branchPfx_length _ m).symm) hne
      rw [← hc_fix x m, ← mul_smul, hmul0, zero_smul]
    let F : Type u := {x : X // Nonempty ((R ⧸ 𝔪 x) ≃ₗ[R] S₀)}
    let φ : ∀ x : F, (R ⧸ 𝔪 x.1) ≃ₗ[R] S₀ := fun x ↦ x.2.some
    let v : F → S₀ := fun x ↦ φ x (c x.1)
    have hv_lin : LinearIndependent D v := by
      rw [linearIndependent_iff']
      intro E g hsum y₀ hy₀E
      have hdiff : ∀ x : {x : F // x ∈ E.erase y₀}, ∃ k : ℕ, x.1.1.down k ≠ y₀.1.down k :=
        fun x ↦ Function.ne_iff.mp fun h ↦
          (Finset.mem_erase.mp x.2).1 (Subtype.ext (ULift.ext h))
      choose k hk using hdiff
      let m : ℕ := 1 + ∑ x ∈ (E.erase y₀).attach, k x
      have hm_gt : ∀ (x : F) (hx : x ∈ E.erase y₀), k ⟨x, hx⟩ < m := fun x hx ↦ by
        have hle := Finset.single_le_sum (f := k) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_attach _ ⟨x, hx⟩)
        omega
      have hv_fix : treeIdem hR (branchPfx y₀.1.down m) • v y₀ = v y₀ := by
        change treeIdem hR (branchPfx y₀.1.down m) • φ y₀ (c y₀.1) = φ y₀ (c y₀.1)
        rw [← (φ y₀).map_smul, hc_fix]
      have hv_kill : ∀ x ∈ E.erase y₀, treeIdem hR (branchPfx y₀.1.down m) • v x = 0 :=
        fun x hx ↦ by
          change treeIdem hR (branchPfx y₀.1.down m) • φ x (c x.1) = 0
          rw [← (φ x).map_smul,
            hc_kill (branchPfx_ne_of_lt (hk ⟨x, hx⟩) (hm_gt x hx)).symm, map_zero]
      have hact : treeIdem hR (branchPfx y₀.1.down m) • ∑ x ∈ E, g x • v x = 0 := by
        rw [hsum, smul_zero]
      rw [Finset.smul_sum] at hact
      have hcomm : ∀ x : F, treeIdem hR (branchPfx y₀.1.down m) • (g x • v x) =
          g x • (treeIdem hR (branchPfx y₀.1.down m) • v x) := fun x ↦
        ((g x).map_smul (treeIdem hR (branchPfx y₀.1.down m)) (v x)).symm
      simp_rw [hcomm] at hact
      rw [← Finset.add_sum_erase E _ hy₀E, hv_fix,
        Finset.sum_eq_zero (fun x hx ↦ by rw [hv_kill x hx, smul_zero]), add_zero] at hact
      exact (smul_eq_zero.mp hact).resolve_right
        fun h0 ↦ hc_ne y₀.1 ((φ y₀).map_eq_zero_iff.mp h0)
    let c₀ : S₀ := c x₀
    let gen : s → S₀ := fun w ↦ w.1 • c₀
    have hspan_D : Submodule.span D (Set.range gen) = ⊤ := by
      refine eq_top_iff.mpr fun y _ ↦ ?_
      obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      have hrc : (Submodule.Quotient.mk r : S₀) = r • c₀ := by
        change Submodule.Quotient.mk r = Submodule.Quotient.mk (r * 1); rw [mul_one]
      rw [hrc]
      have hr : r ∈ Submodule.span (Subring.center R) s := hspan ▸ Submodule.mem_top
      refine Submodule.span_induction (fun w hw ↦ Submodule.subset_span ⟨⟨w, hw⟩, rfl⟩)
        (by simp) (fun r₁ r₂ _ _ ih₁ ih₂ ↦ by rw [add_smul]; exact add_mem ih₁ ih₂)
        (fun z r _ ih ↦ ?_) hr
      let zEnd : D :=
        { toFun u := z.1 • u
          map_add' := smul_add z.1
          map_smul' a u := by
            simp only [RingHom.id_apply]
            rw [← mul_smul, ← Subring.mem_center_iff.mp z.2 a, mul_smul] }
      have hz_eq : (z • r) • c₀ = zEnd • (r • c₀) := mul_smul z.1 r c₀
      exact hz_eq ▸ Submodule.smul_mem _ zEnd ih
    have hrank_le : Module.rank D S₀ ≤ #s := by
      calc Module.rank D S₀ = Module.rank D (⊤ : Submodule D S₀) := (rank_top D S₀).symm
        _ = Module.rank D (Submodule.span D (Set.range gen)) := by rw [hspan_D]
        _ ≤ #(Set.range gen) := rank_span_le (Set.range gen)
        _ ≤ #s := Cardinal.mk_range_le
    exact (hv_lin.cardinal_le_rank.trans hrank_le).trans hs_le
  let rel : Setoid X :=
    { r x y := Nonempty ((R ⧸ 𝔪 x) ≃ₗ[R] (R ⧸ 𝔪 y))
      iseqv := ⟨fun _ ↦ ⟨LinearEquiv.refl R _⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩ }
  let Q : Type u := Quotient rel
  let rep : Q → X := Quotient.out
  let M : Q → Ideal R := fun q ↦ 𝔪 (rep q)
  have hCoatom : ∀ q : Q, IsCoatom (M q) := fun q ↦ Ideal.isMaximal_def.mp (h𝔪_max (rep q))
  have hPairwise : Pairwise fun i j : Q ↦ IsEmpty ((R ⧸ M i) ≃ₗ[R] (R ⧸ M j)) :=
    fun i j hij ↦ ⟨fun e ↦ hij (by simpa [rep] using (Quotient.sound ⟨e⟩ :
      Quotient.mk'' (rep i) = (Quotient.mk'' (rep j) : Q)))⟩
  have hQ_le : #Q ≤ Cardinal.lift.{u, 0} 𝔠 :=
    hcardX ▸ Cardinal.mk_le_of_surjective Quotient.mk''_surjective
  have hX_le : Cardinal.lift.{u, 0} 𝔠 ≤ #Q * κ := by
    rw [← hcardX, ← Cardinal.mk_congr (Equiv.sigmaFiberEquiv (Quotient.mk'' : X → Q)),
      Cardinal.mk_sigma]
    have hsum_le : Cardinal.sum (fun q : Q ↦ #{x : X // (Quotient.mk'' x : Q) = q}) ≤
        Cardinal.sum (fun _ : Q ↦ κ) := Cardinal.sum_le_sum _ _ fun q ↦ by
      have hfib_equiv : {x : X // (Quotient.mk'' x : Q) = q} ≃
          {x : X // Nonempty ((R ⧸ 𝔪 x) ≃ₗ[R] (R ⧸ 𝔪 (rep q)))} :=
        Equiv.subtypeEquivRight fun x ↦ by
          conv_lhs => rw [← Quotient.out_eq q]
          exact Quotient.eq''
      exact (Cardinal.mk_congr hfib_equiv).trans_le (hfiber (rep q))
    simpa using hsum_le
  have hQ_ge : Cardinal.lift.{u, 0} 𝔠 ≤ #Q := by
    have hprod_le : #Q * κ ≤ max #Q κ :=
      (mul_le_mul' (le_max_left #Q κ) (le_max_right #Q κ)).trans_eq
        (Cardinal.mul_eq_self (haleph0_le.trans (le_max_right #Q κ)))
    have hc_le_max : Cardinal.lift.{u, 0} 𝔠 ≤ max #Q κ := hX_le.trans hprod_le
    rcases le_total #Q κ with hQκ | hκQ
    · rw [max_eq_right hQκ] at hc_le_max; exact absurd (hc_le_max.trans_lt hκ_lt) (lt_irrefl _)
    · rwa [max_eq_left hκQ] at hc_le_max
  exact ⟨Q, M, hCoatom, le_antisymm hQ_le hQ_ge, hPairwise⟩

/-- **Herbera's Continuum Simple-Module Theorem (central module-span form, isomorphism classes)**:
under the hypotheses of `exists_isCoatom_pairwise_isEmpty_of_span_center`, the type
`Ring.SimpleModuleIsoClass R` of isomorphism classes of simple left `R`-modules has cardinality at
least `Cardinal.lift.{u + 1} 𝔠`. -/
theorem lift_continuum_le_simpleModuleIsoClass_of_span_center {R : Type u} [Ring R] [Nontrivial R]
    (hR : HasNoIndecomposableLeftSummands R) {s : Set R}
    (hspan : Submodule.span (Subring.center R) s = ⊤)
    (hs : #s < Cardinal.lift.{u, 0} 𝔠) :
    Cardinal.lift.{u + 1, 0} 𝔠 ≤ #(Ring.SimpleModuleIsoClass R) := by
  obtain ⟨ι, M, hM, hcard, hpair⟩ :=
    exists_isCoatom_pairwise_isEmpty_of_span_center hR hspan hs
  have : ∀ i : ι, IsSimpleModule R (R ⧸ M i) := fun i ↦ isSimpleModule_iff_isCoatom.mpr (hM i)
  have hemb : Function.Injective (fun i : ι ↦ Ring.SimpleModuleIsoClass.mk R (R ⧸ M i)) := by
    intro i j hij; by_contra hne
    obtain ⟨e⟩ := (Ring.SimpleModuleIsoClass.mk_eq_mk_iff (R ⧸ M i) (R ⧸ M j)).mp hij
    exact (hpair hne).false e
  simpa [hcard] using Cardinal.lift_mk_le_lift_mk_of_injective hemb

private lemma exists_span_center_lt_of_adjoin_center {R : Type u} [Ring R] {s : Set R}
    (hadj : Algebra.adjoin (Subring.center R) s = ⊤)
    (hs : #s < Cardinal.lift.{u, 0} 𝔠) :
    ∃ W : Set R, Submodule.span (Subring.center R) W = ⊤ ∧ #W < Cardinal.lift.{u, 0} 𝔠 := by
  let W : Set R := Set.range fun l : List s ↦ (l.map Subtype.val).prod
  have h1W : (1 : R) ∈ W := ⟨[], rfl⟩
  have hmulW : ∀ {a b : R}, a ∈ W → b ∈ W → a * b ∈ W := by
    rintro _ _ ⟨l₁, rfl⟩ ⟨l₂, rfl⟩; exact ⟨l₁ ++ l₂, by simp [List.map_append, List.prod_append]⟩
  let S₀ : Submodule (Subring.center R) R := Submodule.span (Subring.center R) W
  have hmulS₀ : ∀ {x y : R}, x ∈ S₀ → y ∈ S₀ → x * y ∈ S₀ := fun {x y} hx hy ↦ by
    refine Submodule.span_induction (fun a ha ↦ ?_) (by simp)
      (fun a₁ a₂ _ _ ih₁ ih₂ ↦ by rw [add_mul]; exact S₀.add_mem ih₁ ih₂)
      (fun z a _ ih ↦ by change (z.1 * a) * y ∈ S₀; rw [mul_assoc]; exact S₀.smul_mem z ih) hx
    refine Submodule.span_induction (fun b hb ↦ Submodule.subset_span (hmulW ha hb)) (by simp)
      (fun b₁ b₂ _ _ ih₁ ih₂ ↦ by rw [mul_add]; exact S₀.add_mem ih₁ ih₂)
      (fun z b _ ih ↦ by
        change a * (z.1 * b) ∈ S₀
        rw [← mul_assoc, Subring.mem_center_iff.mp z.2 a, mul_assoc]
        exact S₀.smul_mem z ih) hy
  let A : Subalgebra (Subring.center R) R :=
    { S₀ with
      one_mem' := Submodule.subset_span h1W
      mul_mem' := hmulS₀
      algebraMap_mem' z := by
        change (z : R) ∈ S₀; rw [show (z : R) = z • (1 : R) from (mul_one z.1).symm]
        exact S₀.smul_mem z (Submodule.subset_span h1W) }
  have hs_sub : s ⊆ A := fun x hx ↦ Submodule.subset_span ⟨[⟨x, hx⟩], by simp⟩
  have hS₀_top : S₀ = ⊤ := congrArg Subalgebra.toSubmodule
    (top_le_iff.mp (hadj ▸ Algebra.adjoin_le hs_sub))
  have hcardW : #W < Cardinal.lift.{u, 0} 𝔠 :=
    Cardinal.mk_range_le.trans_lt ((Cardinal.mk_list_le_max s).trans_lt
      (max_lt (by simpa using Cardinal.aleph0_lt_continuum) hs))
  exact ⟨W, hS₀_top, hcardW⟩

/-- **Herbera's Continuum Simple-Module Theorem (Herbera 2009, Theorem 2.5, explicit family)**:
if `R : Type u` is a nontrivial ring with no indecomposable left direct summands and
`Algebra.adjoin (Subring.center R) s = ⊤` for some `s : Set R` with `#s < Cardinal.lift.{u} 𝔠`,
then there exists a family `M : ι → Ideal R` (`ι : Type u`) of maximal left ideals of `R` with
`#ι = Cardinal.lift.{u} 𝔠` whose simple quotients `R ⧸ M i` are pairwise non-isomorphic. -/
theorem exists_isCoatom_pairwise_isEmpty_of_adjoin_center {R : Type u} [Ring R] [Nontrivial R]
    (hR : HasNoIndecomposableLeftSummands R) {s : Set R}
    (hadj : Algebra.adjoin (Subring.center R) s = ⊤)
    (hs : #s < Cardinal.lift.{u, 0} 𝔠) :
    ∃ (ι : Type u) (M : ι → Ideal R), (∀ i, IsCoatom (M i)) ∧
      #ι = Cardinal.lift.{u, 0} 𝔠 ∧
      Pairwise fun i j ↦ IsEmpty ((R ⧸ M i) ≃ₗ[R] (R ⧸ M j)) := by
  obtain ⟨W, hspan, hW⟩ := exists_span_center_lt_of_adjoin_center hadj hs
  exact exists_isCoatom_pairwise_isEmpty_of_span_center hR hspan hW

/-- **Herbera's Continuum Simple-Module Theorem (Herbera 2009, Theorem 2.5, isomorphism classes)**:
if `R : Type u` is a nontrivial ring with no indecomposable left direct summands and
`Algebra.adjoin (Subring.center R) s = ⊤` for some `s : Set R` with `#s < Cardinal.lift.{u} 𝔠`,
then `Cardinal.lift.{u + 1} 𝔠 ≤ #(Ring.SimpleModuleIsoClass R)`. -/
theorem lift_continuum_le_simpleModuleIsoClass_of_adjoin_center {R : Type u} [Ring R]
    [Nontrivial R] (hR : HasNoIndecomposableLeftSummands R) {s : Set R}
    (hadj : Algebra.adjoin (Subring.center R) s = ⊤)
    (hs : #s < Cardinal.lift.{u, 0} 𝔠) :
    Cardinal.lift.{u + 1, 0} 𝔠 ≤ #(Ring.SimpleModuleIsoClass R) := by
  obtain ⟨W, hspan, hW⟩ := exists_span_center_lt_of_adjoin_center hadj hs
  exact lift_continuum_le_simpleModuleIsoClass_of_span_center hR hspan hW

/-- `Type` specialization of Herbera's maximal-left-ideal theorem under central module-span without
`Cardinal.lift`. -/
theorem exists_isCoatom_card_continuum_of_span_center {R : Type} [Ring R] [Nontrivial R]
    (hR : HasNoIndecomposableLeftSummands R) {s : Set R}
    (hspan : Submodule.span (Subring.center R) s = ⊤) (hs : #s < 𝔠) :
    ∃ (ι : Type) (M : ι → Ideal R), (∀ i, IsCoatom (M i)) ∧
      #ι = 𝔠 ∧ Pairwise fun i j ↦ IsEmpty ((R ⧸ M i) ≃ₗ[R] (R ⧸ M j)) := by
  simpa using exists_isCoatom_pairwise_isEmpty_of_span_center hR hspan (by simpa using hs)

/-- `Type` specialization of Herbera's simple-module isomorphism-class bound under central
module-span without `Cardinal.lift`. -/
theorem continuum_le_simpleModuleIsoClass_of_span_center {R : Type} [Ring R] [Nontrivial R]
    (hR : HasNoIndecomposableLeftSummands R) {s : Set R}
    (hspan : Submodule.span (Subring.center R) s = ⊤) (hs : #s < 𝔠) :
    𝔠 ≤ #(Ring.SimpleModuleIsoClass R) := by
  simpa using lift_continuum_le_simpleModuleIsoClass_of_span_center hR hspan (by simpa using hs)

/-- `Type` specialization of Herbera's maximal-left-ideal theorem under central algebra generation
without `Cardinal.lift`. -/
theorem exists_isCoatom_card_continuum {R : Type} [Ring R] [Nontrivial R]
    (hR : HasNoIndecomposableLeftSummands R) {s : Set R}
    (hadj : Algebra.adjoin (Subring.center R) s = ⊤) (hs : #s < 𝔠) :
    ∃ (ι : Type) (M : ι → Ideal R), (∀ i, IsCoatom (M i)) ∧
      #ι = 𝔠 ∧ Pairwise fun i j ↦ IsEmpty ((R ⧸ M i) ≃ₗ[R] (R ⧸ M j)) := by
  simpa using exists_isCoatom_pairwise_isEmpty_of_adjoin_center hR hadj (by simpa using hs)

/-- `Type` specialization of Herbera's simple-module isomorphism-class bound under central algebra
generation without `Cardinal.lift`. -/
theorem continuum_le_simpleModuleIsoClass {R : Type} [Ring R] [Nontrivial R]
    (hR : HasNoIndecomposableLeftSummands R) {s : Set R}
    (hadj : Algebra.adjoin (Subring.center R) s = ⊤) (hs : #s < 𝔠) :
    𝔠 ≤ #(Ring.SimpleModuleIsoClass R) := by
  simpa using lift_continuum_le_simpleModuleIsoClass_of_adjoin_center hR hadj (by simpa using hs)

/-- Any nontrivial von Neumann regular ring `R` with `TauCeti.socle R R = ⊥` generated over its
center by fewer than `2 ^ ℵ₀` elements admits a continuum-sized family of maximal left ideals with
pairwise non-isomorphic simple quotients. -/
theorem IsVonNeumannRegular.exists_isCoatom_pairwise_isEmpty_of_socle_eq_bot {R : Type u} [Ring R]
    [Nontrivial R] [Ring.IsVonNeumannRegular R] (hsoc : TauCeti.socle R R = ⊥) {s : Set R}
    (hadj : Algebra.adjoin (Subring.center R) s = ⊤) (hs : #s < Cardinal.lift.{u, 0} 𝔠) :
    ∃ (ι : Type u) (M : ι → Ideal R), (∀ i, IsCoatom (M i)) ∧
      #ι = Cardinal.lift.{u, 0} 𝔠 ∧ Pairwise fun i j ↦ IsEmpty ((R ⧸ M i) ≃ₗ[R] (R ⧸ M j)) :=
  exists_isCoatom_pairwise_isEmpty_of_adjoin_center
    (IsVonNeumannRegular.hasNoIndecomposableLeftSummands_of_socle_eq_bot hsoc) hadj hs

/-- Any nontrivial von Neumann regular ring `R` with `TauCeti.socle R R = ⊥` generated over its
center by fewer than `2 ^ ℵ₀` elements has at least `Cardinal.lift.{u + 1} 𝔠` isomorphism classes
of simple left `R`-modules. -/
theorem IsVonNeumannRegular.lift_continuum_le_simpleModuleIsoClass_of_socle_eq_bot {R : Type u}
    [Ring R] [Nontrivial R] [Ring.IsVonNeumannRegular R] (hsoc : TauCeti.socle R R = ⊥)
    {s : Set R} (hadj : Algebra.adjoin (Subring.center R) s = ⊤)
    (hs : #s < Cardinal.lift.{u, 0} 𝔠) :
    Cardinal.lift.{u + 1, 0} 𝔠 ≤ #(Ring.SimpleModuleIsoClass R) :=
  lift_continuum_le_simpleModuleIsoClass_of_adjoin_center
    (IsVonNeumannRegular.hasNoIndecomposableLeftSummands_of_socle_eq_bot hsoc) hadj hs

/-- Any simple non-semisimple von Neumann regular ring `R` generated over its center by fewer than
`2 ^ ℵ₀` elements has at least `Cardinal.lift.{u + 1} 𝔠` isomorphism classes of simple left
`R`-modules. -/
theorem IsVonNeumannRegular.lift_continuum_le_simpleModuleIsoClass_of_isSimpleRing {R : Type u}
    [Ring R] [Ring.IsVonNeumannRegular R] [IsSimpleRing R] (hnot : ¬ IsSemisimpleRing R)
    {s : Set R} (hadj : Algebra.adjoin (Subring.center R) s = ⊤)
    (hs : #s < Cardinal.lift.{u, 0} 𝔠) :
    Cardinal.lift.{u + 1, 0} 𝔠 ≤ #(Ring.SimpleModuleIsoClass R) :=
  IsVonNeumannRegular.lift_continuum_le_simpleModuleIsoClass_of_socle_eq_bot
    (socle_self_eq_bot_of_isSimpleRing hnot) hadj hs

end HerberaProof

end PaperLib.RingTheory.Noncommutative
