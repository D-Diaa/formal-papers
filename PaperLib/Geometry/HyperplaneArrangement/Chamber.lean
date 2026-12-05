/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.HyperplaneArrangement.FiberType
public import PaperLib.Geometry.HyperplaneArrangement.Supersolvable

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Chambers, Region Posets, and Canonical Chambers of Hyperplane Arrangements

Chamber geometry, separating sets, Edelman region posets, subarrangement projections, linear
transport, and the Björner–Edelman–Ziegler (BEZ) Theorem 4.4 wall-crossing factorization for
supersolvable central arrangements `A : Finset (ℙ K (Module.Dual K V))` over any linearly ordered
field `K` (without `[Module.Finite K V]` or `[Nontrivial V]`).

## Main declarations

- `nonempty_centralComplement`, `sameSide`, `oppSide`, `sameSide_mk`, `oppSide_mk`
- `chamberOfPoint`, `IsChamber`, `Chamber`, `Chamber.rep`, `chamberAt`, `Chamber.neg`,
  `instNonemptyChamber`, `instFintypeChamber`, `card_chamber_empty`, `card_chamber_singleton`
- `sepSet`, `sepSet_eq_symmDiff`, `chamberDist`, `chamberDist_triangle`, `RegionPoset`,
  `chamberProj`, `chamberProj_surjective`, `sepSet_chamberProj`, `chamberEquivMapCentral`
- `HasLinearFiber`, `IsCanonicalChamber`, `IsCanonicalChamber.sum_X_pow_chamberDist`,
  `IsCanonicalChamber.sum_X_pow_chamberDist_eq_prod_filtrationExponents`,
  `IsSupersolvableFiltration.exists_isCanonicalChamber`,
  `IsSupersolvableFiltration.card_chamber_eq_prod_filtrationExponents`,
  `IsSupersolvable.exists_chamber_sum_X_pow_chamberDist`
- Witnesses: `braidChamberThree`, `sum_X_pow_chamberDist_braidChamberThree`,
  `gridArrangementThree`, `gridFiltrationThree`, `gridMidChamberThree`,
  `sum_X_pow_chamberDist_gridMidChamberThree_ne_prod`,
  `not_isCanonicalChamber_gridMidChamberThree`
-/

public section

namespace HyperplaneArrangement

open scoped LinearAlgebra.Projectivization Finset
open Module (Dual finrank)
open Polynomial (X)
open PaperLib.Projectivization (hyperplane hyperplane_mk hyperplane_injective
  mem_hyperplane_iff_rep finrank_quotient_hyperplane)

private lemma symmDiff_eq_sdiff_of_le {α : Type*} [DecidableEq α] {s t : Finset α} (h : t ⊆ s) :
    symmDiff s t = s \ t := by
  ext x; rw [Finset.mem_symmDiff]
  have hm : x ∈ s \ t ↔ x ∈ s ∧ x ∉ t := Finset.mem_sdiff
  rw [hm]; exact ⟨fun hx ↦ hx.elim id fun h' ↦ absurd (h h'.1) h'.2, Or.inl⟩

/-! ### 1. Complement and projectively invariant side relations -/

section Complement
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {A B : Finset (ℙ K (Dual K V))}

theorem neg_mem_centralComplement_iff {v : V} :
    -v ∈ centralComplement A ↔ v ∈ centralComplement A := by simp [mem_centralComplement_iff]

theorem mapCentral_mono (e : V ≃ₗ[K] W) (hBA : B ⊆ A) : mapCentral e B ⊆ mapCentral e A :=
  fun _ hH ↦ (mem_mapCentral_iff e).mpr (hBA ((mem_mapCentral_iff e).mp hH))

theorem map_mem_centralComplement_mapCentral_iff (e : V ≃ₗ[K] W) {v : V} :
    e v ∈ centralComplement (mapCentral e A) ↔ v ∈ centralComplement A := by
  rw [mem_centralComplement_mapCentral_iff, e.symm_apply_apply]

private lemma finrank_map_mkQ {P Q : Submodule K V} (h : P ≤ Q) [Module.Finite K (V ⧸ P)] :
    finrank K (Q.map P.mkQ) + finrank K (V ⧸ Q) = finrank K (V ⧸ P) := by
  have := (Submodule.quotientQuotientEquivQuotient P Q h).finrank_eq
  have := Submodule.finrank_quotient_add_finrank (Q.map P.mkQ); omega

private lemma le_of_map_mkQ_eq {P Q R : Submodule K V} (hPR : P ≤ R)
    (heq : Q.map P.mkQ = R.map P.mkQ) : Q ≤ R := fun v hv ↦ by
  obtain ⟨r, hr, hrv⟩ := Submodule.mem_map.mp (heq ▸ Submodule.mem_map_of_mem hv)
  simpa [add_sub_cancel] using R.add_mem hr (hPR ((Submodule.Quotient.eq P).mp hrv.symm))

private lemma le_of_map_mkQ_eq_bot {P Q : Submodule K V} (h : Q.map P.mkQ = ⊥) : Q ≤ P :=
  fun v hv ↦ (Submodule.Quotient.mk_eq_zero P).mp (by
    have hm := Submodule.mem_map_of_mem (f := P.mkQ) hv; rwa [h, Submodule.mem_bot] at hm)

private lemma hyperplane_eq_of_le {H₁ H₂ : ℙ K (Dual K V)} (h : hyperplane H₁ ≤ hyperplane H₂) :
    H₁ = H₂ := hyperplane_injective <| le_antisymm h <| le_of_map_mkQ_eq_bot <| by
  have := FiniteDimensional.of_finrank_eq_succ (finrank_quotient_hyperplane H₁)
  exact Submodule.finrank_eq_zero.mp (by
    have := finrank_map_mkQ h; have := finrank_quotient_hyperplane H₁
    have := finrank_quotient_hyperplane H₂; omega)
end Complement

section OrderedDef
variable {K V : Type*} [Field K] [LinearOrder K] [AddCommGroup V] [Module K V]
  {A : Finset (ℙ K (Dual K V))} {H : ℙ K (Dual K V)} {u v e : V}

/-- Two vectors `u, v : V` lie on the *same open side* of `H` when `0 < H.rep u * H.rep v`. -/
noncomputable def sameSide (H : ℙ K (Dual K V)) (u v : V) : Prop := 0 < H.rep u * H.rep v

lemma sameSide_def (H : ℙ K (Dual K V)) (u v : V) : sameSide H u v ↔ 0 < H.rep u * H.rep v := by rfl

/-- Two vectors `u, v : V` lie on *opposite open sides* of `H` when `H.rep u * H.rep v < 0`. -/
noncomputable def oppSide (H : ℙ K (Dual K V)) (u v : V) : Prop := H.rep u * H.rep v < 0

lemma oppSide_def (H : ℙ K (Dual K V)) (u v : V) : oppSide H u v ↔ H.rep u * H.rep v < 0 := by rfl

theorem sameSide_comm : sameSide H u v ↔ sameSide H v u := by
  rw [sameSide_def, sameSide_def, mul_comm]

theorem oppSide_comm : oppSide H u v ↔ oppSide H v u := by rw [oppSide_def, oppSide_def, mul_comm]

theorem not_mem_hyperplane_right_of_sameSide (h : sameSide H u v) : v ∉ hyperplane H :=
  fun hv ↦ by simp [sameSide_def, mem_hyperplane_iff_rep.mp hv] at h

theorem sameSide_add_smul_of_mem (he : e ∈ hyperplane H) (t : K) :
    sameSide H u (v + t • e) ↔ sameSide H u v := by
  rw [sameSide_def, sameSide_def, map_add, map_smul, mem_hyperplane_iff_rep.mp he, smul_zero,
    add_zero]

/-! ### 2. Chambers of a central hyperplane arrangement -/

/-- The open chamber cell determined by `u : V`. -/
noncomputable def chamberOfPoint (A : Finset (ℙ K (Dual K V))) (u : V) : Set V :=
  {v : V | ∀ H ∈ A, sameSide H u v}

lemma chamberOfPoint_def (A : Finset (ℙ K (Dual K V))) (u : V) :
    chamberOfPoint A u = {v : V | ∀ H ∈ A, sameSide H u v} := by rfl

@[simp, grind =] theorem mem_chamberOfPoint_iff :
    v ∈ chamberOfPoint A u ↔ ∀ H ∈ A, sameSide H u v := by rfl

/-- A subset `C ⊆ V` is a *chamber* of `A` if `C = chamberOfPoint A u` for some
`u ∈ centralComplement A`. -/
def IsChamber (A : Finset (ℙ K (Dual K V))) (C : Set V) : Prop :=
  ∃ u ∈ centralComplement A, C = chamberOfPoint A u

lemma isChamber_def (A : Finset (ℙ K (Dual K V))) (C : Set V) :
    IsChamber A C ↔ ∃ u ∈ centralComplement A, C = chamberOfPoint A u := by rfl

/-- The type of open chambers of a finite central hyperplane arrangement `A`. -/
@[expose] def Chamber (A : Finset (ℙ K (Dual K V))) : Type _ := {C : Set V // IsChamber A C}

instance instSetLikeChamber (A : Finset (ℙ K (Dual K V))) : SetLike (Chamber A) V where
  coe := Subtype.val
  coe_injective := Subtype.val_injective

@[ext] theorem Chamber.ext {C D : Chamber A} (h : (C : Set V) = (D : Set V)) : C = D :=
  Subtype.ext h

private lemma Chamber.mem_of_val_eq {C : Chamber A} {s : Set V} (h : C.1 = s) (hv : v ∈ C) :
    v ∈ s := h ▸ (show v ∈ C.1 from hv)

theorem Chamber.subset_centralComplement (C : Chamber A) : (C : Set V) ⊆ centralComplement A :=
  let ⟨_, _, hC⟩ := C.2
  fun _ hv H hH ↦ not_mem_hyperplane_right_of_sameSide (Chamber.mem_of_val_eq hC hv H hH)

/-- The chamber of `A` containing a complement point `u ∈ centralComplement A`. -/
noncomputable def chamberAt (A : Finset (ℙ K (Dual K V))) {u : V} (hu : u ∈ centralComplement A) :
    Chamber A := ⟨chamberOfPoint A u, ⟨u, hu, rfl⟩⟩

lemma chamberAt_def (A : Finset (ℙ K (Dual K V))) {u : V} (hu : u ∈ centralComplement A) :
    (chamberAt A hu : Set V) = chamberOfPoint A u := by rfl

@[simp, grind =] theorem mem_chamberAt_iff (hu : u ∈ centralComplement A) :
    v ∈ chamberAt A hu ↔ ∀ H ∈ A, sameSide H u v := by rfl

/-- Edelman's poset of regions `P(A, B)` rooted at `B : Chamber A`. -/
@[expose] def RegionPoset (_B : Chamber A) : Type _ := Chamber A

/-- Underlying chamber of an element of `RegionPoset B`. -/
def RegionPoset.toChamber {B : Chamber A} (C : RegionPoset B) : Chamber A := C

/-- View a chamber as an element of `RegionPoset B`. -/
def RegionPoset.ofChamber (B : Chamber A) (C : Chamber A) : RegionPoset B := C

@[simp] theorem RegionPoset.toChamber_ofChamber (B C : Chamber A) :
    (RegionPoset.ofChamber B C).toChamber = C := by rfl
end OrderedDef

section OrderedStrict
variable {K V W : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {A B C : Finset (ℙ K (Dual K V))} {H : ℙ K (Dual K V)} {u v w : V}

/-- Projective invariance of `sameSide`: independent of the chosen nonzero functional `α`. -/
@[simp, grind =] theorem sameSide_mk {α : Dual K V} (hα : α ≠ 0) (u v : V) :
    sameSide (Projectivization.mk K α hα) u v ↔ 0 < α u * α v := by
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp
    (Projectivization.mk_rep (Projectivization.mk K α hα))
  have hc0 : c ≠ 0 := fun h0 ↦
    (Projectivization.mk K α hα).rep_ne_zero (by rw [← hc, h0, zero_smul])
  rw [sameSide_def, ← LinearMap.congr_fun hc u, ← LinearMap.congr_fun hc v]
  simp only [LinearMap.smul_apply, smul_eq_mul]
  rw [show (c * α u) * (c * α v) = (c * c) * (α u * α v) by ring,
    mul_pos_iff_of_pos_left (mul_self_pos.mpr hc0)]

@[simp] theorem sameSide_neg_right_iff : sameSide H u (-v) ↔ oppSide H u v := by
  simp [oppSide_def, sameSide_def]

@[simp] theorem oppSide_neg_right_iff : oppSide H u (-v) ↔ sameSide H u v := by
  simp [oppSide_def, sameSide_def]

/-- Projective invariance of `oppSide`: independent of the chosen nonzero functional `α`. -/
@[simp, grind =] theorem oppSide_mk {α : Dual K V} (hα : α ≠ 0) (u v : V) :
    oppSide (Projectivization.mk K α hα) u v ↔ α u * α v < 0 := by
  rw [← sameSide_neg_right_iff, sameSide_mk, map_neg, mul_neg, neg_pos]

theorem sameSide_self_iff : sameSide H u u ↔ u ∉ hyperplane H := by
  rw [sameSide_def, mem_hyperplane_iff_rep, mul_self_pos]

theorem sameSide_trans (h₁ : sameSide H u v) (h₂ : sameSide H v w) : sameSide H u w :=
  (mul_pos_iff_of_pos_left (mul_self_pos.mpr (mem_hyperplane_iff_rep.not.mp
    (not_mem_hyperplane_right_of_sameSide h₁)))).mp (by
    rw [show (H.rep v * H.rep v) * (H.rep u * H.rep w) =
      (H.rep u * H.rep v) * (H.rep v * H.rep w) by ring]; exact mul_pos h₁ h₂)

theorem oppSide_iff_not_sameSide (hu : u ∉ hyperplane H) (hv : v ∉ hyperplane H) :
    oppSide H u v ↔ ¬ sameSide H u v := by
  rw [oppSide_def, sameSide_def, not_lt]
  exact ⟨le_of_lt, fun h ↦ lt_of_le_of_ne h
    (mul_ne_zero (mem_hyperplane_iff_rep.not.mp hu) (mem_hyperplane_iff_rep.not.mp hv))⟩

theorem oppSide_of_sameSide_left (h₁ : sameSide H u v) (h₂ : oppSide H v w) : oppSide H u w :=
  sameSide_neg_right_iff.mp (sameSide_trans h₁ (sameSide_neg_right_iff.mpr h₂))

theorem sameSide_of_oppSide_oppSide (h₁ : oppSide H u v) (h₂ : oppSide H v w) : sameSide H u w :=
  sameSide_trans (sameSide_neg_right_iff.mpr h₁) (by simpa [sameSide_def, oppSide_def] using h₂)

private lemma oppSide_iff_xor (hu : u ∉ hyperplane H) (hv : v ∉ hyperplane H)
    (hw : w ∉ hyperplane H) : oppSide H u w ↔ Xor (oppSide H u v) (oppSide H v w) := by
  have h1 := oppSide_iff_not_sameSide hu hv; have h2 := oppSide_iff_not_sameSide hv hw
  have h3 := oppSide_iff_not_sameSide hu hw; rw [Xor]
  by_cases ho1 : oppSide H u v <;> by_cases ho2 : oppSide H v w
  · exact ⟨fun h ↦ absurd (sameSide_of_oppSide_oppSide ho1 ho2) (h3.mp h), fun _ ↦ by tauto⟩
  · exact ⟨fun _ ↦ Or.inl ⟨ho1, ho2⟩, fun _ ↦ oppSide_comm.mp (oppSide_of_sameSide_left
      (sameSide_comm.mp (not_not.mp (h2.not.mp ho2))) (oppSide_comm.mp ho1))⟩
  · exact ⟨fun _ ↦ Or.inr ⟨ho2, ho1⟩, fun _ ↦
      oppSide_of_sameSide_left (not_not.mp (h1.not.mp ho1)) ho2⟩
  · exact ⟨fun h ↦ absurd (sameSide_trans (not_not.mp (h1.not.mp ho1))
      (not_not.mp (h2.not.mp ho2))) (h3.mp h), fun _ ↦ by tauto⟩

@[simp, grind =] theorem sameSide_mapDual (e : V ≃ₗ[K] W) (H : ℙ K (Dual K V)) (u v : V) :
    sameSide (mapDual e H) (e u) (e v) ↔ sameSide H u v := by
  induction H using Projectivization.ind with | h α hα =>
  simp [mapDual_mk, sameSide_mk, LinearEquiv.dualMap_apply]

@[simp, grind =] theorem oppSide_mapDual (e : V ≃ₗ[K] W) (H : ℙ K (Dual K V)) (u v : V) :
    oppSide (mapDual e H) (e u) (e v) ↔ oppSide H u v := by
  rw [← sameSide_neg_right_iff, ← sameSide_neg_right_iff, ← map_neg, sameSide_mapDual]

/-- Over any linearly ordered field `K`, the complement of every finite central arrangement `A` in
any `K`-vector space `V` is nonempty (no finite-dimensionality or nontriviality required). -/
theorem nonempty_centralComplement (A : Finset (ℙ K (Dual K V))) :
    (centralComplement A).Nonempty :=
  nonempty_centralComplement_of_infinite A

theorem chamberOfPoint_eq_of_mem (hv : v ∈ chamberOfPoint A u) :
    chamberOfPoint A v = chamberOfPoint A u := by
  ext w; exact ⟨fun hw H hH ↦ sameSide_trans (hv H hH) (hw H hH),
    fun hw H hH ↦ sameSide_trans (sameSide_comm.mp (hv H hH)) (hw H hH)⟩

theorem Chamber.nonempty (C : Chamber A) : (C : Set V).Nonempty :=
  let ⟨u, hu, hC⟩ := C.2
  ⟨u, by change u ∈ C.1; rw [hC]; exact fun H hH ↦ sameSide_self_iff.mpr (hu H hH)⟩

/-- An arbitrarily chosen representative point `C.rep ∈ C`. -/
noncomputable def Chamber.rep (C : Chamber A) : V := C.nonempty.choose

theorem Chamber.rep_mem (C : Chamber A) : C.rep ∈ C := C.nonempty.choose_spec

theorem Chamber.rep_mem_centralComplement (C : Chamber A) : C.rep ∈ centralComplement A :=
  C.subset_centralComplement C.rep_mem

theorem Chamber.sameSide_of_mem {C : Chamber A} (hu : u ∈ C) (hv : v ∈ C) (hH : H ∈ A) :
    sameSide H u v := let ⟨_, _, hC⟩ := C.2
  sameSide_trans (sameSide_comm.mp (Chamber.mem_of_val_eq hC hu H hH))
    (Chamber.mem_of_val_eq hC hv H hH)

theorem Chamber.eq_of_mem_mem {C D : Chamber A} (hvC : v ∈ C) (hvD : v ∈ D) : C = D :=
  let ⟨_, _, hC⟩ := C.2; let ⟨_, _, hD⟩ := D.2
  Chamber.ext (by change C.1 = D.1; rw [hC, hD,
    ← chamberOfPoint_eq_of_mem (Chamber.mem_of_val_eq hC hvC),
    chamberOfPoint_eq_of_mem (Chamber.mem_of_val_eq hD hvD)])

theorem self_mem_chamberAt (hu : u ∈ centralComplement A) : u ∈ chamberAt A hu :=
  fun H hH ↦ sameSide_self_iff.mpr (hu H hH)

theorem chamberAt_eq_of_mem {C : Chamber A} (hu : u ∈ C) :
    chamberAt A (C.subset_centralComplement hu) = C :=
  Chamber.eq_of_mem_mem (self_mem_chamberAt _) hu

theorem chamberAt_eq_iff (hu : u ∈ centralComplement A) (hv : v ∈ centralComplement A) :
    chamberAt A hu = chamberAt A hv ↔ ∀ H ∈ A, sameSide H u v :=
  ⟨fun h ↦ (mem_chamberAt_iff hu).mp (h ▸ self_mem_chamberAt hv),
    fun h ↦ (chamberAt_eq_of_mem (C := chamberAt A hu) ((mem_chamberAt_iff hu).mpr h)).symm⟩

/-- The antipodal chamber `-C` of a chamber `C : Chamber A`. -/
noncomputable def Chamber.neg (C : Chamber A) : Chamber A :=
  chamberAt A (neg_mem_centralComplement_iff.mpr C.rep_mem_centralComplement)

@[simp, grind =] theorem Chamber.mem_neg_iff (C : Chamber A) : v ∈ C.neg ↔ -v ∈ C := by
  conv_rhs => rw [← chamberAt_eq_of_mem C.rep_mem]
  rw [Chamber.neg, mem_chamberAt_iff, mem_chamberAt_iff]
  exact forall₂_congr fun _ _ ↦ by simp [sameSide_def]

@[simp] theorem Chamber.neg_neg (C : Chamber A) : C.neg.neg = C := by ext v; simp

/-- Every finite central arrangement over a linearly ordered field has at least one chamber. -/
noncomputable instance instNonemptyChamber (A : Finset (ℙ K (Dual K V))) : Nonempty (Chamber A) :=
  let ⟨_, hu⟩ := nonempty_centralComplement A; ⟨chamberAt A hu⟩

/-- Every finite central hyperplane arrangement has finitely many chambers. -/
noncomputable instance instFintypeChamber (A : Finset (ℙ K (Dual K V))) : Fintype (Chamber A) := by
  classical
  have : Finite (Chamber A) := Finite.of_injective
    (fun (C : Chamber A) (H : A) ↦ decide (0 < H.1.rep C.rep)) fun C D hCD ↦ Chamber.eq_of_mem_mem
    (by rw [← chamberAt_eq_of_mem C.rep_mem, mem_chamberAt_iff]; intro H hH
        have hb := decide_eq_decide.mp (congrFun hCD ⟨H, hH⟩)
        rcases lt_or_gt_of_ne
          (mem_hyperplane_iff_rep.not.mp (C.rep_mem_centralComplement H hH)) with h1 | h1
        · exact mul_pos_of_neg_of_neg h1 (lt_of_le_of_ne (not_lt.mp fun h2 ↦ (not_lt_of_gt h1)
            (hb.mpr h2)) (mem_hyperplane_iff_rep.not.mp (D.rep_mem_centralComplement H hH)))
        · exact mul_pos h1 (hb.mp h1)) D.rep_mem
  exact Fintype.ofFinite (Chamber A)

/-- The empty central arrangement has a unique chamber (`Set.univ`). -/
@[simp] theorem card_chamber_empty : Fintype.card (Chamber (∅ : Finset (ℙ K (Dual K V)))) = 1 := by
  have : Subsingleton (Chamber (∅ : Finset (ℙ K (Dual K V)))) := ⟨fun C D ↦ by
    rw [← chamberAt_eq_of_mem C.rep_mem, ← chamberAt_eq_of_mem D.rep_mem, chamberAt_eq_iff]
    exact fun H hH ↦ absurd hH (Finset.notMem_empty H)⟩
  have := uniqueOfSubsingleton (Classical.arbitrary (Chamber (∅ : Finset (ℙ K (Dual K V)))))
  exact Fintype.card_unique

/-! ### 3. Separating sets, gallery distance, region poset, projection, and transport -/

/-- The set `sepSet C D` of hyperplanes in `A` separating two chambers `C, D : Chamber A`. -/
noncomputable def sepSet (C D : Chamber A) : Finset (ℙ K (Dual K V)) := by
  classical exact A.filter fun H ↦ oppSide H C.rep D.rep

@[simp, grind =] theorem mem_sepSet_iff {C D : Chamber A} :
    H ∈ sepSet C D ↔ H ∈ A ∧ oppSide H C.rep D.rep := by classical simp [sepSet]

theorem sepSet_def (C D : Chamber A)
    [DecidablePred fun H : ℙ K (Dual K V) ↦ oppSide H C.rep D.rep] :
    sepSet C D = A.filter fun H ↦ oppSide H C.rep D.rep := by ext H; simp [mem_sepSet_iff]

theorem mem_sepSet_iff_of_mem {C D : Chamber A} (hu : u ∈ C) (hv : v ∈ D) :
    H ∈ sepSet C D ↔ H ∈ A ∧ oppSide H u v := by
  rw [mem_sepSet_iff]; refine and_congr_right fun hH ↦ ?_
  have h1 := C.sameSide_of_mem C.rep_mem hu hH; have h2 := D.sameSide_of_mem D.rep_mem hv hH
  exact ⟨fun ho ↦ oppSide_comm.mp (oppSide_of_sameSide_left (sameSide_comm.mp h2)
      (oppSide_comm.mp (oppSide_of_sameSide_left (sameSide_comm.mp h1) ho))),
    fun ho ↦ oppSide_comm.mp (oppSide_of_sameSide_left h2
      (oppSide_comm.mp (oppSide_of_sameSide_left h1 ho)))⟩

theorem sepSet_subset (C D : Chamber A) : sepSet C D ⊆ A := fun _ hH ↦ (mem_sepSet_iff.mp hH).1

@[simp] theorem sepSet_self (C : Chamber A) : sepSet C C = ∅ := by
  ext H; simp only [mem_sepSet_iff, Finset.notMem_empty, iff_false, not_and]; intro hH ho
  have hc := C.rep_mem_centralComplement H hH
  exact (oppSide_iff_not_sameSide hc hc).mp ho (sameSide_self_iff.mpr hc)

theorem sepSet_comm (C D : Chamber A) : sepSet C D = sepSet D C := by
  ext H; simp only [mem_sepSet_iff, oppSide_comm]

@[simp] theorem sepSet_eq_empty_iff {C D : Chamber A} : sepSet C D = ∅ ↔ C = D :=
  ⟨fun h ↦ Chamber.eq_of_mem_mem (by
    rw [← chamberAt_eq_of_mem C.rep_mem, mem_chamberAt_iff]; intro H hH; by_contra hns
    exact Finset.notMem_empty H (h ▸ mem_sepSet_iff.mpr ⟨hH, (oppSide_iff_not_sameSide
      (C.rep_mem_centralComplement H hH) (D.rep_mem_centralComplement H hH)).mpr hns⟩)) D.rep_mem,
    fun h ↦ h ▸ sepSet_self C⟩

theorem mem_sepSet_iff_xor (C D E : Chamber A) :
    H ∈ sepSet C E ↔ Xor (H ∈ sepSet C D) (H ∈ sepSet D E) := by
  by_cases hH : H ∈ A
  · simp only [mem_sepSet_iff, hH, true_and]
    exact oppSide_iff_xor (C.rep_mem_centralComplement H hH) (D.rep_mem_centralComplement H hH)
      (E.rep_mem_centralComplement H hH)
  · simp [mem_sepSet_iff, hH, Xor]

/-- Symmetric-difference identity: `sepSet C E = symmDiff (sepSet C D) (sepSet D E)`. -/
theorem sepSet_eq_symmDiff [DecidableEq (ℙ K (Dual K V))] (C D E : Chamber A) :
    sepSet C E = symmDiff (sepSet C D) (sepSet D E) := by
  ext H; rw [Finset.mem_symmDiff, mem_sepSet_iff_xor C D E]; rfl

@[simp] theorem sepSet_neg_right (C : Chamber A) : sepSet C C.neg = A := by
  ext H; have hm : -C.rep ∈ C.neg := (Chamber.mem_neg_iff C).mpr (by simpa using C.rep_mem)
  rw [mem_sepSet_iff_of_mem C.rep_mem hm, oppSide_neg_right_iff]
  exact ⟨(·.1), fun hH ↦ ⟨hH, sameSide_self_iff.mpr (C.rep_mem_centralComplement H hH)⟩⟩

/-- Gallery (wall-crossing) distance between chambers, equal to `(sepSet C D).card`. -/
noncomputable def chamberDist (C D : Chamber A) : ℕ := (sepSet C D).card

lemma chamberDist_def (C D : Chamber A) : chamberDist C D = (sepSet C D).card := by rfl

@[simp] theorem chamberDist_self (C : Chamber A) : chamberDist C C = 0 := by simp [chamberDist_def]

theorem chamberDist_comm (C D : Chamber A) : chamberDist C D = chamberDist D C := by
  rw [chamberDist_def, chamberDist_def, sepSet_comm]

@[simp] theorem chamberDist_eq_zero_iff {C D : Chamber A} : chamberDist C D = 0 ↔ C = D := by
  rw [chamberDist_def, Finset.card_eq_zero, sepSet_eq_empty_iff]

/-- Triangle inequality for chamber distance. -/
theorem chamberDist_triangle (C D E : Chamber A) :
    chamberDist C E ≤ chamberDist C D + chamberDist D E := by
  classical
  rw [chamberDist_def, chamberDist_def, chamberDist_def, sepSet_eq_symmDiff C D E]
  exact (Finset.card_le_card Finset.symmDiff_subset_union).trans (Finset.card_union_le _ _)

/-- Exact additivity of chamber distance when `sepSet C D ⊆ sepSet C E`. -/
theorem chamberDist_add_of_sepSet_subset {C D E : Chamber A} (h : sepSet C D ⊆ sepSet C E) :
    chamberDist C D + chamberDist D E = chamberDist C E := by
  classical
  rw [chamberDist_def, chamberDist_def, chamberDist_def, sepSet_eq_symmDiff D C E, sepSet_comm D C,
    symmDiff_comm, symmDiff_eq_sdiff_of_le h, add_comm, Finset.card_sdiff_add_card_eq_card h]

instance instPartialOrderRegionPoset (B : Chamber A) : PartialOrder (RegionPoset B) where
  le C D := sepSet B C.toChamber ⊆ sepSet B D.toChamber
  le_refl _ := Finset.Subset.rfl
  le_trans _ _ _ h1 h2 := h1.trans h2
  le_antisymm C D h1 h2 := by
    classical
    have h : sepSet C.toChamber D.toChamber = ∅ := by
      rw [sepSet_eq_symmDiff C.toChamber B D.toChamber, sepSet_comm C.toChamber B,
        Finset.Subset.antisymm h1 h2, symmDiff_self, Finset.bot_eq_empty]
    exact sepSet_eq_empty_iff.mp h

@[simp, grind =] theorem RegionPoset.le_iff {B : Chamber A} {C D : RegionPoset B} :
    C ≤ D ↔ sepSet B C.toChamber ⊆ sepSet B D.toChamber := by rfl

noncomputable instance instBoundedOrderRegionPoset (B : Chamber A) :
    BoundedOrder (RegionPoset B) where
  bot := RegionPoset.ofChamber B B
  bot_le _ := by simp [RegionPoset.le_iff]
  top := RegionPoset.ofChamber B B.neg
  le_top C := by
    rw [RegionPoset.le_iff, RegionPoset.toChamber_ofChamber, sepSet_neg_right]
    exact sepSet_subset B C.toChamber

theorem RegionPoset.chamberDist_lt_of_lt {B : Chamber A} {C D : RegionPoset B} (h : C < D) :
    chamberDist B C.toChamber < chamberDist B D.toChamber := by
  classical
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨h.le, fun heq ↦
    h.ne (le_antisymm h.le (RegionPoset.le_iff.mpr heq.symm.subset))⟩)

private lemma univ_chamber_singleton (H : ℙ K (Dual K V))
    [DecidableEq (Chamber ({H} : Finset (ℙ K (Dual K V))))]
    (B₀ : Chamber ({H} : Finset (ℙ K (Dual K V)))) :
    B₀ ≠ B₀.neg ∧ (Finset.univ : Finset (Chamber ({H} : Finset (ℙ K (Dual K V))))) =
      {B₀, B₀.neg} := by
  classical
  refine ⟨fun h ↦ Finset.singleton_ne_empty H (by
    have := congrArg (sepSet B₀) h; rw [sepSet_self, sepSet_neg_right] at this; exact this.symm),
    ?_⟩
  ext C; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  by_cases hH : H ∈ sepSet B₀ C
  · right; exact sepSet_eq_empty_iff.mp (by rw [sepSet_eq_symmDiff C B₀ B₀.neg, sepSet_comm C B₀,
      sepSet_neg_right, Finset.Subset.antisymm (sepSet_subset B₀ C)
        (Finset.singleton_subset_iff.mpr hH), symmDiff_self, Finset.bot_eq_empty])
  · left; exact (sepSet_eq_empty_iff.mp (Finset.eq_empty_iff_forall_notMem.mpr fun H' hH' ↦
      hH ((Finset.mem_singleton.mp (sepSet_subset B₀ C hH')) ▸ hH'))).symm

/-- A single central hyperplane divides `V` into exactly `2` chambers. -/
@[simp] theorem card_chamber_singleton (H : ℙ K (Dual K V)) :
    Fintype.card (Chamber ({H} : Finset (ℙ K (Dual K V)))) = 2 := by
  classical
  obtain ⟨hne, huniv⟩ := univ_chamber_singleton H (Classical.arbitrary _)
  rw [← Finset.card_univ, huniv, Finset.card_pair hne]

/-- Restriction (projection) of a chamber `R : Chamber A` to a subarrangement `B ⊆ A`. -/
noncomputable def chamberProj (hBA : B ⊆ A) (R : Chamber A) : Chamber B :=
  chamberAt B (centralComplement_mono hBA R.rep_mem_centralComplement)

lemma chamberProj_def (hBA : B ⊆ A) (R : Chamber A) :
    chamberProj hBA R =
      chamberAt B (centralComplement_mono hBA R.rep_mem_centralComplement) := by rfl

theorem subset_chamberProj (hBA : B ⊆ A) (R : Chamber A) :
    (R : Set V) ⊆ (chamberProj hBA R : Set V) :=
  fun _ hv _ hH ↦ R.sameSide_of_mem R.rep_mem hv (hBA hH)

theorem chamberProj_eq_iff_subset (hBA : B ⊆ A) (R : Chamber A) (R₀ : Chamber B) :
    chamberProj hBA R = R₀ ↔ (R : Set V) ⊆ (R₀ : Set V) :=
  ⟨fun h ↦ h ▸ subset_chamberProj hBA R, fun hsub ↦
    Chamber.eq_of_mem_mem (subset_chamberProj hBA R R.rep_mem) (hsub R.rep_mem)⟩

@[simp, grind =] theorem chamberProj_chamberAt (hBA : B ⊆ A) (hu : u ∈ centralComplement A) :
    chamberProj hBA (chamberAt A hu) = chamberAt B (centralComplement_mono hBA hu) :=
  (chamberProj_eq_iff_subset hBA _ _).mpr fun _ hv _ hH ↦ hv _ (hBA hH)

@[simp] theorem chamberProj_rfl (R : Chamber A) : chamberProj Finset.Subset.rfl R = R :=
  (chamberProj_eq_iff_subset Finset.Subset.rfl R R).mpr Set.Subset.rfl

theorem chamberProj_comp (hCB : C ⊆ B) (hBA : B ⊆ A) (R : Chamber A) :
    chamberProj hCB (chamberProj hBA R) = chamberProj (hCB.trans hBA) R :=
  (chamberProj_eq_iff_subset hCB _ _).mpr <| by
    rw [← chamberAt_eq_of_mem (subset_chamberProj hBA R R.rep_mem),
      ← chamberAt_eq_of_mem (subset_chamberProj (hCB.trans hBA) R R.rep_mem)]
    exact fun _ hv _ hH ↦ hv _ (hCB hH)

theorem mem_sepSet_chamberProj_iff (hBA : B ⊆ A) (R₁ R₂ : Chamber A) :
    H ∈ sepSet (chamberProj hBA R₁) (chamberProj hBA R₂) ↔ H ∈ sepSet R₁ R₂ ∧ H ∈ B := by
  rw [mem_sepSet_iff_of_mem (subset_chamberProj hBA R₁ R₁.rep_mem)
      (subset_chamberProj hBA R₂ R₂.rep_mem), mem_sepSet_iff]
  exact ⟨fun ⟨hHB, ho⟩ ↦ ⟨⟨hBA hHB, ho⟩, hHB⟩, fun ⟨⟨_, ho⟩, hHB⟩ ↦ ⟨hHB, ho⟩⟩

theorem sepSet_chamberProj [DecidableEq (ℙ K (Dual K V))] (hBA : B ⊆ A) (R₁ R₂ : Chamber A) :
    sepSet (chamberProj hBA R₁) (chamberProj hBA R₂) = sepSet R₁ R₂ ∩ B := by
  ext H; rw [Finset.mem_inter, mem_sepSet_chamberProj_iff]

/-- Every chamber of `B ⊆ A` contains a chamber of `A` (purely algebraic over any ordered `K`). -/
theorem chamberProj_surjective (hBA : B ⊆ A) : Function.Surjective (chamberProj hBA) := by
  classical
  intro R₀; let u := R₀.rep; obtain ⟨w, hw⟩ := nonempty_centralComplement A
  let f : ℙ K (Dual K V) → K := fun H ↦ (H.rep u * H.rep u) / (|H.rep u * H.rep w| + 1)
  let bounds := insert (1 : K) (B.image f); let M := bounds.min' (Finset.insert_nonempty 1 _)
  have hMpos : 0 < M := (Finset.lt_min'_iff _ _).mpr fun r hr ↦ (Finset.mem_insert.mp hr).elim
    (· ▸ zero_lt_one) fun hr' ↦ let ⟨H, hHB, hEq⟩ := Finset.mem_image.mp hr'
      hEq ▸ div_pos (mul_self_pos.mpr (mem_hyperplane_iff_rep.not.mp
        (R₀.rep_mem_centralComplement H hHB))) (by positivity)
  have hanti : StrictAnti (fun n : ℕ ↦ M / ((n : K) + 2)) := fun m n h ↦
    div_lt_div_of_pos_left hMpos (by positivity) (by exact_mod_cast Nat.add_lt_add_right h 2)
  have hIoo : (Set.Ioo (0 : K) M).Infinite := Set.infinite_of_injective_forall_mem hanti.injective
    fun n ↦ ⟨div_pos hMpos (by positivity), (div_lt_iff₀ (by positivity)).mpr
      (by nlinarith [Nat.cast_nonneg (α := K) n])⟩
  obtain ⟨t, htIoo, htbad⟩ := hIoo.exists_notMem_finset (A.image fun H ↦ -(H.rep u) / (H.rep w))
  have hmemA : u + t • w ∈ centralComplement A := fun H hH hzero ↦ by
    rw [mem_hyperplane_iff_rep, map_add, map_smul, smul_eq_mul] at hzero
    exact htbad (Finset.mem_image.mpr ⟨H, hH, ((eq_div_iff (mem_hyperplane_iff_rep.not.mp
      (hw H hH))).mpr (eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hzero))).symm⟩)
  refine ⟨chamberAt A hmemA, ?_⟩
  rw [chamberProj_chamberAt]; apply chamberAt_eq_of_mem
  rw [← chamberAt_eq_of_mem R₀.rep_mem, mem_chamberAt_iff]; intro H hHB
  have hlt : t * (|H.rep u * H.rep w| + 1) < H.rep u * H.rep u := (lt_div_iff₀ (by positivity)).mp
    (lt_of_lt_of_le htIoo.2 (Finset.min'_le bounds (f H)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem f hHB))))
  rw [sameSide_def, map_add, map_smul, smul_eq_mul, mul_add]
  nlinarith [htIoo.1, neg_abs_le (H.rep u * H.rep w)]

private noncomputable def mapChamberFun (e : V ≃ₗ[K] W) (C : Chamber A) :
    Chamber (mapCentral e A) :=
  chamberAt (mapCentral e A)
    ((map_mem_centralComplement_mapCentral_iff e).mpr C.rep_mem_centralComplement)

private lemma mem_mapChamberFun_iff (e : V ≃ₗ[K] W) (C : Chamber A) {w : W} :
    w ∈ mapChamberFun e C ↔ e.symm w ∈ C := by
  conv_rhs => rw [← chamberAt_eq_of_mem C.rep_mem]
  rw [mapChamberFun, mem_chamberAt_iff, mem_chamberAt_iff]
  refine ⟨fun h H hH ↦ ?_, fun h H' hH' ↦ ?_⟩
  · have hs := h (mapDual e H) ((mem_mapCentral_iff_exists e).mpr ⟨H, hH, rfl⟩)
    rwa [← e.apply_symm_apply w, sameSide_mapDual] at hs
  · obtain ⟨H, hH, rfl⟩ := (mem_mapCentral_iff_exists e).mp hH'
    rw [← e.apply_symm_apply w, sameSide_mapDual]; exact h H hH

/-- Bijection `Chamber A ≃ Chamber (mapCentral e A)` induced by `e : V ≃ₗ[K] W`. -/
noncomputable def chamberEquivMapCentral (e : V ≃ₗ[K] W) (A : Finset (ℙ K (Dual K V))) :
    Chamber A ≃ Chamber (mapCentral e A) where
  toFun := mapChamberFun e
  invFun C' := chamberAt A ((map_mem_centralComplement_mapCentral_iff e).mp
    (by rw [e.apply_symm_apply]; exact C'.rep_mem_centralComplement))
  left_inv C := chamberAt_eq_of_mem ((mem_mapChamberFun_iff e C).mp (mapChamberFun e C).rep_mem)
  right_inv C' := Chamber.eq_of_mem_mem
    ((mem_mapChamberFun_iff e _).mpr (self_mem_chamberAt _)) C'.rep_mem

@[simp, grind =] theorem mem_chamberEquivMapCentral_iff (e : V ≃ₗ[K] W)
    (A : Finset (ℙ K (Dual K V))) (C : Chamber A) {w : W} :
    w ∈ chamberEquivMapCentral e A C ↔ e.symm w ∈ C := mem_mapChamberFun_iff e C

theorem sepSet_chamberEquivMapCentral (e : V ≃ₗ[K] W) (A : Finset (ℙ K (Dual K V)))
    (C D : Chamber A) :
    sepSet (chamberEquivMapCentral e A C) (chamberEquivMapCentral e A D) =
      mapCentral e (sepSet C D) := by
  ext H'
  have hC : e C.rep ∈ chamberEquivMapCentral e A C := by simp [C.rep_mem]
  have hD : e D.rep ∈ chamberEquivMapCentral e A D := by simp [D.rep_mem]
  rw [mem_sepSet_iff_of_mem hC hD, mem_mapCentral_iff_exists e (A := sepSet C D)]
  refine ⟨fun ⟨hH', ho⟩ ↦ ?_, fun ⟨H, hHsep, hEq⟩ ↦ ?_⟩
  · obtain ⟨H, hH, rfl⟩ := (mem_mapCentral_iff_exists e).mp hH'
    exact ⟨H, mem_sepSet_iff.mpr ⟨hH, (oppSide_mapDual e H _ _).mp ho⟩, rfl⟩
  · obtain ⟨hH, ho⟩ := mem_sepSet_iff.mp hHsep
    exact ⟨(mem_mapCentral_iff_exists e).mpr ⟨H, hH, hEq⟩, hEq ▸ (oppSide_mapDual e H _ _).mpr ho⟩

@[simp] theorem chamberDist_chamberEquivMapCentral (e : V ≃ₗ[K] W) (A : Finset (ℙ K (Dual K V)))
    (C D : Chamber A) :
    chamberDist (chamberEquivMapCentral e A C) (chamberEquivMapCentral e A D) =
      chamberDist C D := by
  rw [chamberDist_def, chamberDist_def, sepSet_chamberEquivMapCentral, card_mapCentral]

theorem chamberProj_chamberEquivMapCentral (e : V ≃ₗ[K] W) (hBA : B ⊆ A) (C : Chamber A) :
    chamberProj (mapCentral_mono e hBA) (chamberEquivMapCentral e A C) =
      chamberEquivMapCentral e B (chamberProj hBA C) :=
  (chamberProj_eq_iff_subset _ _ _).mpr fun _ hw ↦ by
    rw [SetLike.mem_coe, mem_chamberEquivMapCentral_iff] at hw ⊢; exact subset_chamberProj hBA C hw

/-- Wall-crossing generating polynomials are invariant under linear equivalences. -/
theorem sum_X_pow_chamberDist_mapCentral (e : V ≃ₗ[K] W) (A : Finset (ℙ K (Dual K V)))
    (R : Type*) [CommSemiring R] (B₀ : Chamber A) :
    (∑ C : Chamber (mapCentral e A),
        (X : Polynomial R) ^ chamberDist (chamberEquivMapCentral e A B₀) C) =
      ∑ C : Chamber A, (X : Polynomial R) ^ chamberDist B₀ C := by
  rw [← Equiv.sum_comp (chamberEquivMapCentral e A)]
  exact Finset.sum_congr rfl fun C _ ↦ by rw [chamberDist_chamberEquivMapCentral]
end OrderedStrict

/-! ### 4. Canonical chambers and Björner–Edelman–Ziegler Theorem 4.4 -/

section ModularDir
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {B A : Finset (ℙ K (Dual K V))}

private def IsModularStep (B A : Finset (ℙ K (Dual K V))) : Prop :=
  B ⊆ A ∧ rank B + 1 = rank A ∧ B = localize A (center B) ∧
  ∀ H₁ ∈ A, ∀ H₂ ∈ A, H₁ ∉ B → H₂ ∉ B → H₁ ≠ H₂ →
    ∃ H₃ ∈ B, hyperplane H₁ ⊓ hyperplane H₂ ≤ hyperplane H₃

private noncomputable def fiberRoot (e : V) (H : ℙ K (Dual K V)) (u : V) : K :=
  -(H.rep u) / (H.rep e)

private lemma rep_add_smul_eq (e : V) {H : ℙ K (Dual K V)} (he : H.rep e ≠ 0) (u : V) (t : K) :
    H.rep (u + t • e) = H.rep e * (t - fiberRoot e H u) := by
  rw [fiberRoot, map_add, map_smul, smul_eq_mul, neg_div, sub_neg_eq_add, mul_add,
    mul_div_cancel₀ _ he]; ring

private lemma fiberRoot_add_smul (e : V) {H : ℙ K (Dual K V)} (he : H.rep e ≠ 0) (u : V) (t : K) :
    fiberRoot e H (u + t • e) = fiberRoot e H u - t := by
  rw [fiberRoot, fiberRoot, map_add, map_smul, smul_eq_mul, neg_add, add_div, neg_div, neg_div,
    mul_div_cancel_right₀ _ he, sub_eq_add_neg]

private lemma card_eq_one_of_rank_one (hA : rank A = 1) : ∃ H, A = {H} := by
  classical
  obtain ⟨H, hH⟩ : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h ↦ by
    rw [h, rank_empty] at hA; omega
  refine ⟨H, Finset.ext fun H' ↦ ⟨fun hH' ↦ Finset.mem_singleton.mpr (by_contra fun hne ↦ ?_),
    fun h ↦ (Finset.mem_singleton.mp h) ▸ hH⟩⟩
  have hle := rank_mono (Finset.insert_subset_iff.mpr ⟨hH', Finset.singleton_subset_iff.mpr hH⟩)
  rw [rank_def, center_insert, center_singleton, finrank_quotient_inf_hyperplane hne] at hle; omega

private lemma isModularStep_of_filtration {r : ℕ} {F : Fin (r + 1) → Finset (ℙ K (Dual K V))}
    (hF : IsSupersolvableFiltration A F) (i : Fin r) : IsModularStep (F i.castSucc) (F i.succ) := by
  have hFd := (isSupersolvableFiltration_def A F).mp hF
  refine ⟨hFd.2.2.1 i, ?_, ?_, hFd.2.2.2.2 i⟩
  · have h1 := hFd.2.2.2.1 i.castSucc; have h2 := hFd.2.2.2.1 i.succ
    simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2; omega
  · ext H; rw [mem_localize_iff]
    exact ⟨fun hH ↦ ⟨hFd.2.2.1 i hH, center_le_hyperplane hH⟩, fun ⟨hHs, hle⟩ ↦ by
      rw [hF.localize_center_eq i.castSucc, mem_localize_iff]; exact ⟨hF.subset i.succ hHs, hle⟩⟩

private lemma isModularStep_singleton_rank_two (hA : rank A = 2) {H₀ : ℙ K (Dual K V)}
    (hH₀ : H₀ ∈ A) : IsModularStep {H₀} A := by
  refine ⟨Finset.singleton_subset_iff.mpr hH₀, by rw [rank_singleton, hA], ?_, ?_⟩
  · ext H; rw [Finset.mem_singleton, mem_localize_iff, center_singleton]
    exact ⟨fun h ↦ ⟨h ▸ hH₀, h ▸ le_rfl⟩, fun ⟨_, hle⟩ ↦ (hyperplane_eq_of_le hle).symm⟩
  · intro H₁ h₁ H₂ h₂ _ _ hne; refine ⟨H₀, Finset.mem_singleton_self H₀, ?_⟩
    exact (le_of_map_mkQ_eq_bot (Submodule.finrank_eq_zero.mp (by
      have := finrank_map_mkQ (le_inf (center_le_hyperplane h₁) (center_le_hyperplane h₂))
      have := finrank_quotient_inf_hyperplane hne; rw [rank_def] at hA; omega))).trans
      (center_le_hyperplane hH₀)

private lemma exists_fiber_dir (hM : IsModularStep B A) :
    ∃ e : V, e ∈ center B ∧ ∀ H ∈ A, H ∉ B → H.rep e ≠ 0 := by
  have hCB : center A ≤ center B := center_mono hM.1
  have hdim1 : finrank K ((center B).map (center A).mkQ) = 1 := by
    have := finrank_map_mkQ hCB; have hr := hM.2.1; rw [rank_def, rank_def] at hr; omega
  obtain ⟨_, hqmem, hqne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show (center B).map (center A).mkQ ≠ ⊥ from fun h ↦ by rw [h, finrank_bot] at hdim1; omega)
  obtain ⟨e, heB, rfl⟩ := Submodule.mem_map.mp hqmem
  refine ⟨e, heB, fun H hHA hHB hzero ↦ ?_⟩
  let S := center B ⊓ hyperplane H
  have hlt : S.map (center A).mkQ < (center B).map (center A).mkQ :=
    lt_of_le_of_ne (Submodule.map_mono inf_le_left) fun heq ↦ by
      rw [hM.2.2.1, mem_localize_iff] at hHB
      exact hHB ⟨hHA, (le_of_map_mkQ_eq (le_inf hCB (center_le_hyperplane hHA)) heq.symm).trans
        inf_le_right⟩
  have hSbot : S.map (center A).mkQ = ⊥ :=
    Submodule.finrank_eq_zero.mp (by have := Submodule.finrank_lt_finrank_of_lt hlt; omega)
  exact hqne (by
    have hm := Submodule.mem_map_of_mem (f := (center A).mkQ)
      (show e ∈ S from ⟨heB, mem_hyperplane_iff_rep.mpr hzero⟩)
    rwa [hSbot, Submodule.mem_bot] at hm)

private lemma fiberRoot_ne_of_ne (hM : IsModularStep B A) {e : V} (heB : e ∈ center B)
    (heA : ∀ H ∈ A, H ∉ B → H.rep e ≠ 0) {u : V} (hu : u ∈ centralComplement B)
    {H₁ H₂ : ℙ K (Dual K V)} (h₁ : H₁ ∈ A) (h₂ : H₂ ∈ A) (hn₁ : H₁ ∉ B) (hn₂ : H₂ ∉ B)
    (hne : H₁ ≠ H₂) : fiberRoot e H₁ u ≠ fiberRoot e H₂ u := fun heq ↦ by
  obtain ⟨H₃, h₃B, hle₃⟩ := hM.2.2.2 H₁ h₁ H₂ h₂ hn₁ hn₂ hne
  have hm3 : u + fiberRoot e H₁ u • e ∈ hyperplane H₃ := hle₃
    ⟨mem_hyperplane_iff_rep.mpr (by rw [rep_add_smul_eq e (heA H₁ h₁ hn₁), sub_self, mul_zero]),
     mem_hyperplane_iff_rep.mpr (by
       rw [rep_add_smul_eq e (heA H₂ h₂ hn₂), heq, sub_self, mul_zero])⟩
  rw [mem_hyperplane_iff_rep, map_add, map_smul,
    mem_hyperplane_iff_rep.mp (center_le_hyperplane h₃B heB), smul_zero, add_zero] at hm3
  exact hu H₃ h₃B (mem_hyperplane_iff_rep.mpr hm3)
end ModularDir

section CanonicalBEZ
variable {K V W : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {r : ℕ} {B A : Finset (ℙ K (Dual K V))} {F : Fin (r + 1) → Finset (ℙ K (Dual K V))}

/-- For `hBA : B ⊆ A`, `B₀ : Chamber A` has a *linearly ordered fiber* over `B` if any two chambers
in its fiber over `B` are comparable in `RegionPoset B₀`. -/
def HasLinearFiber (hBA : B ⊆ A) (B₀ : Chamber A) : Prop :=
  ∀ C₁ C₂ : Chamber A, chamberProj hBA C₁ = chamberProj hBA B₀ →
    chamberProj hBA C₂ = chamberProj hBA B₀ →
    sepSet B₀ C₁ ⊆ sepSet B₀ C₂ ∨ sepSet B₀ C₂ ⊆ sepSet B₀ C₁

lemma hasLinearFiber_def (hBA : B ⊆ A) (B₀ : Chamber A) :
    HasLinearFiber hBA B₀ ↔ ∀ C₁ C₂ : Chamber A, chamberProj hBA C₁ = chamberProj hBA B₀ →
      chamberProj hBA C₂ = chamberProj hBA B₀ →
      sepSet B₀ C₁ ⊆ sepSet B₀ C₂ ∨ sepSet B₀ C₂ ⊆ sepSet B₀ C₁ := by rfl

theorem hasLinearFiber_mapCentral_iff (e : V ≃ₗ[K] W) (hBA : B ⊆ A) (B₀ : Chamber A) :
    HasLinearFiber (mapCentral_mono e hBA) (chamberEquivMapCentral e A B₀) ↔
      HasLinearFiber hBA B₀ := by
  rw [hasLinearFiber_def, hasLinearFiber_def]
  have hback : ∀ {S T : Finset (ℙ K (Dual K V))}, mapCentral e S ⊆ mapCentral e T → S ⊆ T := by
    intro _ _ h H hH
    simpa [mem_mapCentral_iff, ← mapDual_symm] using
      h ((mem_mapCentral_iff_exists e).mpr ⟨H, hH, rfl⟩)
  refine ⟨fun h C₁ C₂ h1 h2 ↦ ?_, fun h C₁' C₂' h1' h2' ↦ ?_⟩
  · have h' := h (chamberEquivMapCentral e A C₁) (chamberEquivMapCentral e A C₂)
      (by simp only [chamberProj_chamberEquivMapCentral e hBA, h1])
      (by simp only [chamberProj_chamberEquivMapCentral e hBA, h2])
    simp only [sepSet_chamberEquivMapCentral] at h'; exact h'.imp hback hback
  · obtain ⟨C₁, rfl⟩ := (chamberEquivMapCentral e A).surjective C₁'
    obtain ⟨C₂, rfl⟩ := (chamberEquivMapCentral e A).surjective C₂'
    simp only [chamberProj_chamberEquivMapCentral e hBA] at h1' h2'
    simpa only [sepSet_chamberEquivMapCentral] using (h C₁ C₂
      ((chamberEquivMapCentral e B).injective h1')
      ((chamberEquivMapCentral e B).injective h2')).imp (mapCentral_mono e) (mapCentral_mono e)

/-- A chamber `B₀ : Chamber A` is *canonical* with respect to a filtration `F` if `F` is a
supersolvable filtration of `A` and at every step `i : Fin r` with `2 ≤ i.1`, the projection of
`B₀` to `F i.succ` has a linearly ordered fiber over `F i.castSucc`. -/
def IsCanonicalChamber (F : Fin (r + 1) → Finset (ℙ K (Dual K V))) (B₀ : Chamber A) : Prop :=
  ∃ hF : IsSupersolvableFiltration A F, ∀ i : Fin r, 2 ≤ i.1 →
    HasLinearFiber (hF.monotone (Fin.castSucc_le_succ i)) (chamberProj (hF.subset i.succ) B₀)

lemma isCanonicalChamber_def (F : Fin (r + 1) → Finset (ℙ K (Dual K V))) (B₀ : Chamber A) :
    IsCanonicalChamber F B₀ ↔ ∃ hF : IsSupersolvableFiltration A F, ∀ i : Fin r, 2 ≤ i.1 →
      HasLinearFiber (hF.monotone (Fin.castSucc_le_succ i))
        (chamberProj (hF.subset i.succ) B₀) := by rfl

theorem IsCanonicalChamber.isSupersolvableFiltration {B₀ : Chamber A}
    (hB : IsCanonicalChamber F B₀) : IsSupersolvableFiltration A F :=
  let ⟨hF, _⟩ := (isCanonicalChamber_def F B₀).mp hB; hF

theorem isCanonicalChamber_iff_of_filtration (hF : IsSupersolvableFiltration A F) (B₀ : Chamber A) :
    IsCanonicalChamber F B₀ ↔ ∀ i : Fin r, 2 ≤ i.1 →
      HasLinearFiber (hF.monotone (Fin.castSucc_le_succ i)) (chamberProj (hF.subset i.succ) B₀) :=
  ⟨fun hB ↦ let ⟨_, h⟩ := (isCanonicalChamber_def F B₀).mp hB; h,
    fun h ↦ (isCanonicalChamber_def F B₀).mpr ⟨hF, h⟩⟩

theorem isCanonicalChamber_of_le_two (hr : r ≤ 2) (hF : IsSupersolvableFiltration A F)
    (B₀ : Chamber A) : IsCanonicalChamber F B₀ :=
  (isCanonicalChamber_iff_of_filtration hF B₀).mpr fun i hi ↦ absurd hi (by omega)

theorem IsCanonicalChamber.pred {k : ℕ} {F : Fin (k + 1 + 1) → Finset (ℙ K (Dual K V))}
    {B₀ : Chamber A} (hB : IsCanonicalChamber F B₀) :
    IsCanonicalChamber (fun i : Fin (k + 1) ↦ F i.castSucc)
      (chamberProj (hB.isSupersolvableFiltration.subset (Fin.last k).castSucc) B₀) :=
  let ⟨hF, hlin⟩ := (isCanonicalChamber_def F B₀).mp hB
  (isCanonicalChamber_def _ _).mpr ⟨hF.pred, fun i hi ↦ by
    have h := hlin i.castSucc hi; rwa [chamberProj_comp]⟩

theorem isCanonicalChamber_succ_iff {k : ℕ} (hk : 2 ≤ k)
    {F : Fin (k + 1 + 1) → Finset (ℙ K (Dual K V))} (hF : IsSupersolvableFiltration A F)
    (B₀ : Chamber A) :
    IsCanonicalChamber F B₀ ↔
      HasLinearFiber (hF.monotone (Fin.castSucc_le_succ (Fin.last k)))
        (chamberProj (hF.subset (Fin.last k).succ) B₀) ∧
      IsCanonicalChamber (fun i : Fin (k + 1) ↦ F i.castSucc)
        (chamberProj (hF.subset (Fin.last k).castSucc) B₀) := by
  refine ⟨fun hB ↦ ⟨((isCanonicalChamber_iff_of_filtration hF B₀).mp hB) (Fin.last k) hk, hB.pred⟩,
    fun ⟨htop, hprev⟩ ↦ (isCanonicalChamber_iff_of_filtration hF B₀).mpr fun i hi ↦ ?_⟩
  revert hi; refine Fin.lastCases (fun _ ↦ htop) (fun j hj ↦ ?_) i
  simpa [chamberProj_comp] using ((isCanonicalChamber_iff_of_filtration hF.pred _).mp hprev) j hj

theorem isCanonicalChamber_mapCentral_iff (e : V ≃ₗ[K] W)
    (F : Fin (r + 1) → Finset (ℙ K (Dual K V))) (B₀ : Chamber A) :
    IsCanonicalChamber (fun i ↦ mapCentral e (F i)) (chamberEquivMapCentral e A B₀) ↔
      IsCanonicalChamber F B₀ := by
  refine ⟨fun hB' ↦ ?_, fun hB ↦ ?_⟩
  · obtain ⟨hF', hlin'⟩ := (isCanonicalChamber_def _ _).mp hB'
    have hF : IsSupersolvableFiltration A F := by
      simpa [mapCentral_symm_mapCentral] using hF'.mapCentral e.symm
    exact (isCanonicalChamber_iff_of_filtration hF B₀).mpr fun i hi ↦
      (hasLinearFiber_mapCentral_iff e (hF.monotone (Fin.castSucc_le_succ i)) _).mp
        (by rw [← chamberProj_chamberEquivMapCentral e (hF.subset i.succ) B₀]; exact hlin' i hi)
  · obtain ⟨hF, hlin⟩ := (isCanonicalChamber_def F B₀).mp hB
    exact (isCanonicalChamber_iff_of_filtration (hF.mapCentral e) _).mpr fun i hi ↦ by
      rw [chamberProj_chamberEquivMapCentral e (hF.subset i.succ) B₀,
        hasLinearFiber_mapCentral_iff e (hF.monotone (Fin.castSucc_le_succ i))]; exact hlin i hi

private lemma hasLinearFiber_cast {A' : Finset (ℙ K (Dual K V))} (hEq : A' = A)
    (hsub : B ⊆ A') (hsubA : A' ⊆ A) (B₀ : Chamber A) :
    HasLinearFiber hsub (chamberProj hsubA B₀) ↔ HasLinearFiber (hEq ▸ hsub : B ⊆ A) B₀ := by
  subst hEq; simp [chamberProj_rfl]

private lemma sameSide_iff_fiberRoot_neg {e : V} {H : ℙ K (Dual K V)} (he : H.rep e ≠ 0) (u : V) :
    sameSide H u e ↔ fiberRoot e H u < 0 := by
  rw [sameSide_def, fiberRoot, show H.rep u * H.rep e =
    (H.rep e * H.rep e) * (-(-(H.rep u) / (H.rep e))) by
      rw [neg_div, neg_neg, mul_assoc, mul_div_cancel₀ _ he, mul_comm],
    mul_pos_iff_of_pos_left (mul_self_pos.mpr he), neg_pos]

private lemma exists_cut_ordered {n : ℕ} (L : Fin n ↪o K) (k : Fin (n + 1)) :
    ∃ t : K, ∀ j : Fin n, (j.1 < k.1 → L j < t) ∧ (k.1 ≤ j.1 → t < L j) := by
  rcases eq_or_ne k.1 0 with h0 | h0
  · rcases eq_or_ne n 0 with rfl | hn
    · exact ⟨0, fun j ↦ absurd j.2 (by omega)⟩
    · refine ⟨L ⟨0, by omega⟩ - 1, fun j ↦ ⟨fun _ ↦ by omega, fun _ ↦ ?_⟩⟩
      have := L.monotone (show (⟨0, by omega⟩ : Fin n) ≤ j from Fin.mk_le_mk.mpr (Nat.zero_le _))
      linarith
  · rcases lt_or_ge k.1 n with hn | hn
    · refine ⟨(L ⟨k.1 - 1, by omega⟩ + L ⟨k.1, hn⟩) / 2, fun j ↦ ?_⟩
      have := L.strictMono (show (⟨k.1 - 1, by omega⟩ : Fin n) < ⟨k.1, hn⟩ from
        Fin.mk_lt_mk.mpr (by omega))
      exact ⟨fun h ↦ by linarith [L.monotone (show j ≤ ⟨k.1 - 1, by omega⟩ from
          Fin.mk_le_mk.mpr (by omega))],
        fun h ↦ by linarith [L.monotone (show ⟨k.1, hn⟩ ≤ j from Fin.mk_le_mk.mpr h)]⟩
    · refine ⟨L ⟨n - 1, by omega⟩ + 1, fun j ↦ ⟨fun _ ↦ ?_, fun _ ↦ by omega⟩⟩
      have := L.monotone (show j ≤ ⟨n - 1, by omega⟩ from Fin.mk_le_mk.mpr (by omega)); linarith

private lemma fiberRoot_lt_iff_of_mem (hM : IsModularStep B A) {e : V} (heB : e ∈ center B)
    (heA : ∀ H ∈ A, H ∉ B → H.rep e ≠ 0) {C₀ : Chamber B} {u v : V} (hu : u ∈ C₀) (hv : v ∈ C₀)
    {H₁ H₂ : ℙ K (Dual K V)} (h₁ : H₁ ∈ A) (h₂ : H₂ ∈ A) (hn₁ : H₁ ∉ B) (hn₂ : H₂ ∉ B)
    (hne : H₁ ≠ H₂) :
    fiberRoot e H₁ u < fiberRoot e H₂ u ↔ fiberRoot e H₁ v < fiberRoot e H₂ v := by
  obtain ⟨H₃, h₃B, hle₃⟩ := hM.2.2.2 H₁ h₁ H₂ h₂ hn₁ hn₂ hne
  have he1 := heA H₁ h₁ hn₁; have he2 := heA H₂ h₂ hn₂
  let φ : Dual K V := (H₂.rep e)⁻¹ • H₂.rep - (H₁.rep e)⁻¹ • H₁.rep
  have hφ : ∀ w : V, φ w = fiberRoot e H₁ w - fiberRoot e H₂ w := fun w ↦ by
    simp only [φ, fiberRoot, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      div_eq_inv_mul]; ring
  have hφ_ne : φ ≠ 0 := fun h0 ↦ hne <| by
    rw [← Projectivization.mk_rep H₁, ← Projectivization.mk_rep H₂]
    exact (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr ⟨(H₁.rep e) * (H₂.rep e)⁻¹, by
      rw [mul_smul, sub_eq_zero.mp h0, smul_smul, mul_inv_cancel₀ he1, one_smul]⟩
  let S := hyperplane H₁ ⊓ hyperplane H₂; let U := S ⊔ Submodule.span K {e}
  have hU3 : U ≤ hyperplane H₃ := sup_le hle₃
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (center_le_hyperplane h₃B heB)))
  have hUφ : U ≤ LinearMap.ker φ := sup_le (fun w ⟨hw1, hw2⟩ ↦ by
      rw [LinearMap.mem_ker, hφ, fiberRoot, fiberRoot, mem_hyperplane_iff_rep.mp hw1,
        mem_hyperplane_iff_rep.mp hw2]; simp)
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (by
      rw [SetLike.mem_coe, LinearMap.mem_ker, hφ, fiberRoot, fiberRoot, neg_div, neg_div,
        div_self he1, div_self he2, sub_self])))
  have : Module.Finite K (V ⧸ S) :=
    FiniteDimensional.of_finrank_eq_succ (finrank_quotient_inf_hyperplane hne)
  have hH3dim : finrank K ((hyperplane H₃).map S.mkQ) = 1 := by
    have := finrank_map_mkQ (P := S) hle₃; have := finrank_quotient_hyperplane H₃
    have h2 : finrank K (V ⧸ S) = 2 := finrank_quotient_inf_hyperplane hne; omega
  have hUpos : 0 < finrank K (U.map S.mkQ) := Nat.pos_of_ne_zero fun h0 ↦ he1 <|
    mem_hyperplane_iff_rep.mp (le_of_map_mkQ_eq_bot (Submodule.finrank_eq_zero.mp h0)
      (le_sup_right (a := S) (Submodule.mem_span_singleton_self e))).1
  have h3eq : H₃ = Projectivization.mk K φ hφ_ne := hyperplane_eq_of_le <|
    (le_of_map_mkQ_eq le_sup_left (Submodule.eq_of_le_of_finrank_eq (Submodule.map_mono hU3)
      (le_antisymm (Submodule.finrank_mono (Submodule.map_mono hU3)) (by omega))).symm).trans
      (by rw [hyperplane_mk]; exact hUφ)
  have hs := C₀.sameSide_of_mem hu hv h₃B; rw [h3eq, sameSide_mk, hφ, hφ] at hs
  exact ⟨fun h ↦ sub_neg.mp ((mul_pos_iff.mp hs).elim
      (fun h' ↦ absurd h'.1 (not_lt_of_gt (sub_neg.mpr h))) (·.2)),
    fun h ↦ sub_neg.mp ((mul_pos_iff.mp hs).elim
      (fun h' ↦ absurd h'.2 (not_lt_of_gt (sub_neg.mpr h))) (·.1))⟩

private noncomputable def posSet (B A : Finset (ℙ K (Dual K V))) (e : V) (C : Chamber A) :
    Finset (ℙ K (Dual K V)) := by classical exact (A \ B).filter fun H ↦ sameSide H C.rep e

private lemma mem_posSet_iff {e : V} {C : Chamber A} {H : ℙ K (Dual K V)} :
    H ∈ posSet B A e C ↔ H ∈ A ∧ H ∉ B ∧ sameSide H C.rep e := by classical simp [posSet, and_assoc]

private lemma posSet_subset_sdiff [DecidableEq (ℙ K (Dual K V))] (e : V) (C : Chamber A) :
    posSet B A e C ⊆ A \ B := fun _ hH ↦
  let ⟨hA, hB, _⟩ := mem_posSet_iff.mp hH; Finset.mem_sdiff.mpr ⟨hA, hB⟩

private lemma posSet_subset_or_subset (hM : IsModularStep B A) {e : V} (heB : e ∈ center B)
    (heA : ∀ H ∈ A, H ∉ B → H.rep e ≠ 0) {C₁ C₂ : Chamber A}
    (hproj : chamberProj hM.1 C₁ = chamberProj hM.1 C₂) :
    posSet B A e C₁ ⊆ posSet B A e C₂ ∨ posSet B A e C₂ ⊆ posSet B A e C₁ := by
  by_contra hnot; push Not at hnot
  obtain ⟨H₁, h₁₁, h₁₂⟩ := Finset.not_subset.mp hnot.1
  obtain ⟨H₂, h₂₂, h₂₁⟩ := Finset.not_subset.mp hnot.2
  obtain ⟨h₁A, h₁nB, hs₁₁⟩ := mem_posSet_iff.mp h₁₁
  obtain ⟨h₂A, h₂nB, hs₂₂⟩ := mem_posSet_iff.mp h₂₂
  have hr11 := (sameSide_iff_fiberRoot_neg (heA H₁ h₁A h₁nB) _).mp hs₁₁
  have hr22 := (sameSide_iff_fiberRoot_neg (heA H₂ h₂A h₂nB) _).mp hs₂₂
  have hr12 : 0 ≤ fiberRoot e H₁ C₂.rep := not_lt.mp fun h ↦
    h₁₂ (mem_posSet_iff.mpr ⟨h₁A, h₁nB, (sameSide_iff_fiberRoot_neg (heA H₁ h₁A h₁nB) _).mpr h⟩)
  have hr21 : 0 ≤ fiberRoot e H₂ C₁.rep := not_lt.mp fun h ↦
    h₂₁ (mem_posSet_iff.mpr ⟨h₂A, h₂nB, (sameSide_iff_fiberRoot_neg (heA H₂ h₂A h₂nB) _).mpr h⟩)
  linarith [(fiberRoot_lt_iff_of_mem hM heB heA (subset_chamberProj hM.1 C₁ C₁.rep_mem)
    (hproj ▸ subset_chamberProj hM.1 C₂ C₂.rep_mem) h₁A h₂A h₁nB h₂nB
    (fun h ↦ h₁₂ (h ▸ h₂₂))).mp (lt_of_lt_of_le hr11 hr21)]

private lemma eq_of_posSet_eq (hM : IsModularStep B A) {e : V}
    (heA : ∀ H ∈ A, H ∉ B → H.rep e ≠ 0) {C₁ C₂ : Chamber A}
    (hproj : chamberProj hM.1 C₁ = chamberProj hM.1 C₂)
    (hpos : posSet B A e C₁ = posSet B A e C₂) : C₁ = C₂ :=
  Chamber.eq_of_mem_mem (by
    rw [← chamberAt_eq_of_mem C₁.rep_mem, mem_chamberAt_iff]; intro H hH
    by_cases hHB : H ∈ B
    · exact (chamberProj hM.1 C₁).sameSide_of_mem (subset_chamberProj hM.1 C₁ C₁.rep_mem)
        (hproj ▸ subset_chamberProj hM.1 C₂ C₂.rep_mem) hHB
    · have hiff : sameSide H C₁.rep e ↔ sameSide H C₂.rep e := by
        simpa [mem_posSet_iff, hH, hHB] using Finset.ext_iff.mp hpos H
      have heH : e ∉ hyperplane H := mem_hyperplane_iff_rep.not.mpr (heA H hH hHB)
      by_cases hs1 : sameSide H C₁.rep e
      · exact sameSide_trans hs1 (sameSide_comm.mp (hiff.mp hs1))
      · exact sameSide_of_oppSide_oppSide
          ((oppSide_iff_not_sameSide (C₁.rep_mem_centralComplement H hH) heH).mpr hs1)
          (oppSide_comm.mp ((oppSide_iff_not_sameSide (C₂.rep_mem_centralComplement H hH) heH).mpr
            (mt hiff.mpr hs1)))) C₂.rep_mem

private lemma fiber_card_posSet_bijective [DecidableEq (ℙ K (Dual K V))] (hM : IsModularStep B A)
    {e : V} (heB : e ∈ center B) (heA : ∀ H ∈ A, H ∉ B → H.rep e ≠ 0) (C₀ : Chamber B) :
    Function.Bijective (fun C : {C : Chamber A // chamberProj hM.1 C = C₀} ↦
      (⟨(posSet B A e C.1).card, Nat.lt_succ_of_le (Finset.card_le_card
        (posSet_subset_sdiff e C.1))⟩ : Fin ((A \ B).card + 1))) := by
  refine ⟨fun C₁ C₂ hcard ↦ ?_, fun k ↦ ?_⟩
  · have heqc := congrArg Fin.val hcard; have hproj := C₁.2.trans C₂.2.symm
    exact Subtype.ext (eq_of_posSet_eq hM heA hproj ((posSet_subset_or_subset hM heB heA hproj).elim
      (fun h ↦ Finset.eq_of_subset_of_card_le h heqc.ge)
      (fun h ↦ (Finset.eq_of_subset_of_card_le h heqc.le).symm)))
  · let u := C₀.rep; let S : Finset K := (A \ B).image (fiberRoot e · u)
    have hinj : Set.InjOn (fiberRoot e · u) ((A \ B : Finset _) : Set _) := fun H₁ h₁ H₂ h₂ hEq ↦
      by_contra fun hne ↦ let ⟨h1A, h1B⟩ := Finset.mem_sdiff.mp (Finset.mem_coe.mp h₁)
        let ⟨h2A, h2B⟩ := Finset.mem_sdiff.mp (Finset.mem_coe.mp h₂)
        fiberRoot_ne_of_ne hM heB heA C₀.rep_mem_centralComplement h1A h2A h1B h2B hne hEq
    have hScard : S.card = (A \ B).card := Finset.card_image_of_injOn hinj
    let L : Fin (A \ B).card ↪o K := S.orderEmbOfFin hScard
    obtain ⟨t, hLt⟩ := exists_cut_ordered L k
    have hvB : ∀ H ∈ B, sameSide H u (u + t • e) := fun H hHB ↦
      (sameSide_add_smul_of_mem (center_le_hyperplane hHB heB) t).mpr
        (sameSide_self_iff.mpr (C₀.rep_mem_centralComplement H hHB))
    have hvA : u + t • e ∈ centralComplement A := fun H hHA hzero ↦ by
      by_cases hHB : H ∈ B
      · exact not_mem_hyperplane_right_of_sameSide (hvB H hHB) hzero
      · have hmS : fiberRoot e H u ∈ (S : Set K) :=
          Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨hHA, hHB⟩))
        rw [← Finset.range_orderEmbOfFin S hScard] at hmS; obtain ⟨j, hj⟩ := hmS
        rw [mem_hyperplane_iff_rep, rep_add_smul_eq e (heA H hHA hHB), mul_eq_zero, sub_eq_zero]
          at hzero
        have ht_eq : t = L j := (hzero.resolve_left (heA H hHA hHB)).trans hj.symm
        exact (lt_or_ge j.1 k.1).elim (fun h ↦ ((hLt j).1 h).ne ht_eq.symm)
          (fun h ↦ ((hLt j).2 h).ne' ht_eq.symm)
    let C : Chamber A := chamberAt A hvA
    have hCproj : chamberProj hM.1 C = C₀ := by
      rw [chamberProj_chamberAt]; apply chamberAt_eq_of_mem
      rw [← chamberAt_eq_of_mem C₀.rep_mem, mem_chamberAt_iff]; exact hvB
    refine ⟨⟨C, hCproj⟩, Fin.ext ?_⟩
    have hpos_eq : posSet B A e C = (A \ B).filter fun H ↦ fiberRoot e H u < t := by
      ext H; rw [mem_posSet_iff, Finset.mem_filter, Finset.mem_sdiff, and_assoc]
      refine and_congr_right fun hHA ↦ and_congr_right fun hHB ↦ ?_
      have hsC := C.sameSide_of_mem C.rep_mem (self_mem_chamberAt hvA) hHA
      rw [show sameSide H C.rep e ↔ sameSide H (u + t • e) e from
          ⟨fun h ↦ sameSide_trans (sameSide_comm.mp hsC) h, fun h ↦ sameSide_trans hsC h⟩,
        sameSide_iff_fiberRoot_neg (heA H hHA hHB), fiberRoot_add_smul e (heA H hHA hHB), sub_neg]
    have himg : ((A \ B).filter fun H ↦ fiberRoot e H u < t).image (fiberRoot e · u) =
        (Finset.univ.filter fun j : Fin (A \ B).card ↦ j.1 < k.1).image L := by
      ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨H, ⟨hHD, hlt⟩, hx⟩ ↦ ?_, fun ⟨j, hjk, hx⟩ ↦ ?_⟩
      · have hmS : fiberRoot e H u ∈ (S : Set K) :=
          Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hHD)
        rw [← Finset.range_orderEmbOfFin S hScard] at hmS; obtain ⟨j, hj⟩ := hmS
        exact ⟨j, by_contra fun hge ↦ lt_asymm hlt (hj ▸ (hLt j).2 (not_lt.mp hge)), hj.trans hx⟩
      · obtain ⟨H, hHD, hH⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem S hScard j)
        exact ⟨H, ⟨hHD, hH.symm ▸ (hLt j).1 hjk⟩, hH.trans hx⟩
    have hbi : (Finset.univ.filter fun j : Fin (A \ B).card ↦ j.1 < k.1).image Fin.val =
        Finset.range k.1 := by
      ext n; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range]; exact ⟨fun ⟨_, hj, h⟩ ↦ h ▸ hj, fun hn ↦ ⟨⟨n, by omega⟩, hn, rfl⟩⟩
    dsimp only
    rw [hpos_eq, ← Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _)), himg,
      Finset.card_image_of_injective _ L.injective, ← Finset.card_image_of_injective _
        Fin.val_injective, hbi, Finset.card_range]

private lemma hasLinearFiber_iff_endpoint [DecidableEq (ℙ K (Dual K V))] (hM : IsModularStep B A)
    {e : V} (heB : e ∈ center B) (heA : ∀ H ∈ A, H ∉ B → H.rep e ≠ 0) (B₀ : Chamber A) :
    HasLinearFiber hM.1 B₀ ↔ posSet B A e B₀ = ∅ ∨ posSet B A e B₀ = A \ B := by
  have hsep_fiber : ∀ C : Chamber A, chamberProj hM.1 C = chamberProj hM.1 B₀ →
      sepSet B₀ C = symmDiff (posSet B A e B₀) (posSet B A e C) := fun C hproj ↦ by
    ext H; rw [Finset.mem_symmDiff, mem_sepSet_iff, mem_posSet_iff, mem_posSet_iff]
    by_cases hHA : H ∈ A
    · by_cases hHB : H ∈ B
      · have hs := (chamberProj hM.1 B₀).sameSide_of_mem (subset_chamberProj hM.1 B₀ B₀.rep_mem)
          (hproj ▸ subset_chamberProj hM.1 C C.rep_mem) hHB
        simp [hHA, hHB, (oppSide_iff_not_sameSide (B₀.rep_mem_centralComplement H hHA)
          (C.rep_mem_centralComplement H hHA)).not.mpr (not_not.mpr hs)]
      · simp only [hHA, hHB, not_false_eq_true, true_and]
        have hB := B₀.rep_mem_centralComplement H hHA; have hC := C.rep_mem_centralComplement H hHA
        have heH : e ∉ hyperplane H := mem_hyperplane_iff_rep.not.mpr (heA H hHA hHB)
        rw [oppSide_iff_xor hB heH hC, oppSide_iff_not_sameSide hB heH, oppSide_comm (u := e),
          oppSide_iff_not_sameSide hC heH, Xor]; tauto
    · simp [hHA]
  refine ⟨fun hlin ↦ by_contra fun hnot ↦ ?_, fun hend C₁ C₂ hC₁ hC₂ ↦ ?_⟩
  · push Not at hnot
    have hpos : 0 < (posSet B A e B₀).card := Finset.card_pos.mpr hnot.1
    have hlt : (posSet B A e B₀).card < (A \ B).card := lt_of_le_of_ne
      (Finset.card_le_card (posSet_subset_sdiff e B₀))
      (fun h ↦ hnot.2 (Finset.eq_of_subset_of_card_le (posSet_subset_sdiff e B₀) h.ge))
    have hsurj := (fiber_card_posSet_bijective hM heB heA (chamberProj hM.1 B₀)).2
    obtain ⟨⟨C₁, hC₁⟩, hcard₁⟩ := hsurj ⟨(posSet B A e B₀).card - 1, by omega⟩
    obtain ⟨⟨C₂, hC₂⟩, hcard₂⟩ := hsurj ⟨(posSet B A e B₀).card + 1, by omega⟩
    have hc1 := congrArg Fin.val hcard₁; have hc2 := congrArg Fin.val hcard₂
    have hsub1 : posSet B A e C₁ ⊆ posSet B A e B₀ := (posSet_subset_or_subset hM heB heA hC₁).elim
      id fun h ↦ absurd (Finset.card_le_card h) (by dsimp at hc1; omega)
    have hsub2 : posSet B A e B₀ ⊆ posSet B A e C₂ :=
      (posSet_subset_or_subset hM heB heA hC₂.symm).elim id fun h ↦
        absurd (Finset.card_le_card h) (by dsimp at hc2; omega)
    have hsep1 : sepSet B₀ C₁ = posSet B A e B₀ \ posSet B A e C₁ := by
      rw [hsep_fiber C₁ hC₁, symmDiff_eq_sdiff_of_le hsub1]
    have hsep2 : sepSet B₀ C₂ = posSet B A e C₂ \ posSet B A e B₀ := by
      rw [hsep_fiber C₂ hC₂, symmDiff_comm, symmDiff_eq_sdiff_of_le hsub2]
    rcases hlin C₁ C₂ hC₁ hC₂ with h12 | h21
    · obtain ⟨H, hH⟩ : (sepSet B₀ C₁).Nonempty :=
        Finset.card_pos.mp (by rw [hsep1, Finset.card_sdiff_of_subset hsub1]; dsimp at hc1; omega)
      exact (Finset.mem_sdiff.mp (hsep2 ▸ h12 hH)).2 (Finset.mem_sdiff.mp (hsep1 ▸ hH)).1
    · obtain ⟨H, hH⟩ : (sepSet B₀ C₂).Nonempty :=
        Finset.card_pos.mp (by rw [hsep2, Finset.card_sdiff_of_subset hsub2]; dsimp at hc2; omega)
      exact (Finset.mem_sdiff.mp (hsep2 ▸ hH)).2 (Finset.mem_sdiff.mp (hsep1 ▸ h21 hH)).1
  · rw [hsep_fiber C₁ hC₁, hsep_fiber C₂ hC₂]
    rcases hend with hem | hfull
    · rw [hem, ← Finset.bot_eq_empty, bot_symmDiff, bot_symmDiff]
      exact posSet_subset_or_subset hM heB heA (hC₁.trans hC₂.symm)
    · rw [hfull, symmDiff_eq_sdiff_of_le (posSet_subset_sdiff e C₁),
        symmDiff_eq_sdiff_of_le (posSet_subset_sdiff e C₂)]
      exact (posSet_subset_or_subset hM heB heA (hC₁.trans hC₂.symm)).elim
        (fun h ↦ Or.inr (Finset.sdiff_subset_sdiff Finset.Subset.rfl h))
        (fun h ↦ Or.inl (Finset.sdiff_subset_sdiff Finset.Subset.rfl h))

private lemma sum_X_pow_chamberDist_step (R : Type*) [CommSemiring R]
    [DecidableEq (ℙ K (Dual K V))] (hM : IsModularStep B A) {B₀ : Chamber A}
    (hlin : HasLinearFiber hM.1 B₀) :
    (∑ C : Chamber A, (X : Polynomial R) ^ chamberDist B₀ C) =
      (∑ D₀ : Chamber B, (X : Polynomial R) ^ chamberDist (chamberProj hM.1 B₀) D₀) *
        ∑ j ∈ Finset.range ((A \ B).card + 1), (X : Polynomial R) ^ j := by
  classical
  obtain ⟨e₀, he₀B, he₀A⟩ := exists_fiber_dir hM
  obtain ⟨e, heB, heA, hem⟩ : ∃ e : V, e ∈ center B ∧ (∀ H ∈ A, H ∉ B → H.rep e ≠ 0) ∧
      posSet B A e B₀ = ∅ := by
    rcases (hasLinearFiber_iff_endpoint hM he₀B he₀A B₀).mp hlin with hem | hfull
    · exact ⟨e₀, he₀B, he₀A, hem⟩
    · refine ⟨-e₀, Submodule.neg_mem _ he₀B, fun H hHA hHB h0 ↦ he₀A H hHA hHB (by simpa using h0),
        Finset.eq_empty_iff_forall_notMem.mpr fun H hH ↦ ?_⟩
      obtain ⟨hHA, hHB, hs⟩ := mem_posSet_iff.mp hH
      have hs0 := (mem_posSet_iff.mp (hfull.symm ▸ Finset.mem_sdiff.mpr ⟨hHA, hHB⟩)).2.2
      exact (oppSide_iff_not_sameSide (B₀.rep_mem_centralComplement H hHA)
        (mem_hyperplane_iff_rep.not.mpr (he₀A H hHA hHB))).mp (sameSide_neg_right_iff.mp hs) hs0
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := chamberProj hM.1) (fun _ _ ↦ Finset.mem_univ _)
      (f := fun C : Chamber A ↦ (X : Polynomial R) ^ chamberDist B₀ C), Finset.sum_mul]
  refine Finset.sum_congr rfl fun D₀ _ ↦ ?_
  have hsub : (∑ C ∈ Finset.univ.filter fun C : Chamber A ↦ chamberProj hM.1 C = D₀,
      (X : Polynomial R) ^ chamberDist B₀ C) =
      ∑ C : {C : Chamber A // chamberProj hM.1 C = D₀}, (X : Polynomial R) ^ chamberDist B₀ C.1 :=
    Finset.sum_subtype (p := fun C : Chamber A ↦ chamberProj hM.1 C = D₀) _ (fun _ ↦ by simp) _
  rw [hsub]
  have hdist : ∀ C : Chamber A, chamberProj hM.1 C = D₀ →
      chamberDist B₀ C = chamberDist (chamberProj hM.1 B₀) D₀ + (posSet B A e C).card :=
    fun C hC ↦ by
      have hadd := (Finset.card_filter_add_card_filter_not (s := sepSet B₀ C) (p := (· ∈ B))).symm
      have hBpart : (sepSet B₀ C).filter (· ∈ B) = sepSet (chamberProj hM.1 B₀) D₀ := by
        ext H; rw [Finset.mem_filter, ← hC, mem_sepSet_chamberProj_iff]
      have hNBpart : (sepSet B₀ C).filter (· ∉ B) = posSet B A e C := by
        ext H; simp only [Finset.mem_filter, mem_sepSet_iff, mem_posSet_iff]
        by_cases hHA : H ∈ A
        · by_cases hHB : H ∈ B
          · simp [hHA, hHB]
          · simp only [hHA, hHB, not_false_eq_true, true_and, and_true]
            have heH : e ∉ hyperplane H := mem_hyperplane_iff_rep.not.mpr (heA H hHA hHB)
            have hoBe : oppSide H B₀.rep e := (oppSide_iff_not_sameSide
              (B₀.rep_mem_centralComplement H hHA) heH).mpr fun hs ↦
                Finset.notMem_empty H (hem ▸ mem_posSet_iff.mpr ⟨hHA, hHB, hs⟩)
            exact ⟨fun ho ↦ sameSide_of_oppSide_oppSide (oppSide_comm.mp ho) hoBe,
              fun hs ↦ oppSide_comm.mp (oppSide_of_sameSide_left hs (oppSide_comm.mp hoBe))⟩
        · simp [hHA]
      rw [chamberDist_def, chamberDist_def, hadd, hBpart, hNBpart]
  let eFib := Equiv.ofBijective _ (fiber_card_posSet_bijective hM heB heA D₀)
  rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
  exact Fintype.sum_equiv eFib _ _ fun C ↦ by rw [hdist C.1 C.2, pow_add]; rfl

private lemma sum_X_pow_chamberDist_singleton (R : Type*) [CommSemiring R]
    (H : ℙ K (Dual K V)) (B₀ : Chamber ({H} : Finset (ℙ K (Dual K V)))) :
    (∑ C : Chamber ({H} : Finset (ℙ K (Dual K V))), (X : Polynomial R) ^ chamberDist B₀ C) =
      1 + X := by
  classical
  obtain ⟨hne, huniv⟩ := univ_chamber_singleton H B₀
  rw [huniv, Finset.sum_pair hne, chamberDist_self, pow_zero, chamberDist_def, sepSet_neg_right,
    Finset.card_singleton, pow_one]

private lemma sum_X_pow_chamberDist_rank_two (R : Type*) [CommSemiring R]
    (hA : rank A = 2) (B₀ : Chamber A) :
    (∑ C : Chamber A, (X : Polynomial R) ^ chamberDist B₀ C) =
      (1 + X) * ∑ j ∈ Finset.range A.card, (X : Polynomial R) ^ j := by
  classical
  obtain ⟨H₁, hH₁⟩ : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h ↦ by
    rw [h, rank_empty] at hA; omega
  have hM₁ := isModularStep_singleton_rank_two hA hH₁
  obtain ⟨e, heB, heA⟩ := exists_fiber_dir hM₁
  obtain ⟨H₀, hH₀, hlin⟩ : ∃ (H₀ : ℙ K (Dual K V)) (hH₀ : H₀ ∈ A),
      HasLinearFiber (isModularStep_singleton_rank_two hA hH₀).1 B₀ := by
    by_cases hend : posSet {H₁} A e B₀ = ∅ ∨ posSet {H₁} A e B₀ = A \ {H₁}
    · exact ⟨H₁, hH₁, (hasLinearFiber_iff_endpoint hM₁ heB heA B₀).mpr hend⟩
    · push Not at hend
      obtain ⟨H₀, hH₀pos, hH₀max⟩ := Finset.exists_max_image _ (fiberRoot e · B₀.rep) hend.1
      obtain ⟨hH₀A, hH₀n1, hsH₀⟩ := mem_posSet_iff.mp hH₀pos
      let u := B₀.rep; let t₀ := fiberRoot e H₀ u; let e' := u + t₀ • e
      have he'0 : e' ∈ center ({H₀} : Finset (ℙ K (Dual K V))) := by
        rw [center_singleton, mem_hyperplane_iff_rep,
          rep_add_smul_eq e (heA H₀ hH₀A hH₀n1), sub_self, mul_zero]
      have hsame : ∀ H ∈ A, H ∉ ({H₀} : Finset _) → sameSide H u e' := fun H hHA hHn0 ↦ by
        by_cases hH1 : H = H₁
        · rw [hH1]; exact (sameSide_add_smul_of_mem (center_le_hyperplane
            (Finset.mem_singleton_self H₁) heB) t₀).mpr
            (sameSide_self_iff.mpr (B₀.rep_mem_centralComplement H₁ hH₁))
        · have hHn1 : H ∉ ({H₁} : Finset _) := fun h ↦ hH1 (Finset.mem_singleton.mp h)
          have heH := heA H hHA hHn1
          have hr0 : t₀ < 0 := (sameSide_iff_fiberRoot_neg (heA H₀ hH₀A hH₀n1) u).mp hsH₀
          have hmul : H.rep u * H.rep e' =
              (H.rep e * H.rep e) * ((-fiberRoot e H u) * (t₀ - fiberRoot e H u)) := by
            rw [rep_add_smul_eq e heH u t₀, show H.rep u = -(H.rep e * fiberRoot e H u) by
              rw [fiberRoot, neg_div, mul_neg, mul_div_cancel₀ _ heH, neg_neg]]; ring
          rw [sameSide_def, hmul, mul_pos_iff_of_pos_left (mul_self_pos.mpr heH)]
          have hrne : fiberRoot e H u ≠ 0 := fun h0 ↦ by
            rw [fiberRoot, neg_div, neg_eq_zero, div_eq_zero_iff] at h0
            exact h0.elim (mem_hyperplane_iff_rep.not.mp (B₀.rep_mem_centralComplement H hHA)) heH
          rcases lt_or_gt_of_ne hrne with hlt0 | hgt0
          · exact mul_pos (neg_pos.mpr hlt0) (sub_pos.mpr (lt_of_le_of_ne (hH₀max H
              (mem_posSet_iff.mpr ⟨hHA, hHn1, (sameSide_iff_fiberRoot_neg heH u).mpr hlt0⟩))
              (fiberRoot_ne_of_ne hM₁ heB heA
                (centralComplement_mono hM₁.1 B₀.rep_mem_centralComplement) hHA
                hH₀A hHn1 hH₀n1 (fun h ↦ hHn0 (Finset.mem_singleton.mpr h)))))
          · exact mul_pos_of_neg_of_neg (neg_neg_of_pos hgt0) (sub_neg.mpr (lt_trans hr0 hgt0))
      have he'A : ∀ H ∈ A, H ∉ ({H₀} : Finset _) → H.rep e' ≠ 0 := fun H hHA hHn0 ↦
        mem_hyperplane_iff_rep.not.mp (not_mem_hyperplane_right_of_sameSide (hsame H hHA hHn0))
      refine ⟨H₀, hH₀A, (hasLinearFiber_iff_endpoint (isModularStep_singleton_rank_two hA hH₀A)
        he'0 he'A B₀).mpr (Or.inr ?_)⟩
      ext H; rw [mem_posSet_iff, Finset.mem_sdiff]
      exact ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun ⟨hHA, hHn0⟩ ↦ ⟨hHA, hHn0, hsame H hHA hHn0⟩⟩
  rw [sum_X_pow_chamberDist_step R (isModularStep_singleton_rank_two hA hH₀) hlin,
    sum_X_pow_chamberDist_singleton R H₀]
  have hcard := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hH₀)
  rw [Finset.card_singleton] at hcard; rw [hcard]

/-- **Björner–Edelman–Ziegler wall-crossing factorization**: for a supersolvable
filtration `F` of `A` and a canonical chamber `B₀ : Chamber A`, the wall-crossing polynomial
factors as `∏ i, (1 + X + ⋯ + X ^ |F (i + 1) \ F i|)`. -/
theorem IsCanonicalChamber.sum_X_pow_chamberDist (R : Type*) [CommSemiring R]
    [DecidableEq (ℙ K (Dual K V))] {B₀ : Chamber A} (hB : IsCanonicalChamber F B₀) :
    (∑ C : Chamber A, (X : Polynomial R) ^ chamberDist B₀ C) =
      ∏ i : Fin r, ∑ j ∈ Finset.range ((F i.succ \ F i.castSucc).card + 1),
        (X : Polynomial R) ^ j := by
  induction r generalizing A with
  | zero =>
    have hFd := (isSupersolvableFiltration_def A F).mp hB.isSupersolvableFiltration
    have hA : A = ∅ := hFd.2.1.symm.trans hFd.1; subst hA
    have : Unique (Chamber (∅ : Finset (ℙ K (Dual K V)))) :=
      (Fintype.card_eq_one_iff_nonempty_unique.mp card_chamber_empty).some
    simp [Unique.eq_default B₀]
  | succ k ih =>
    have hF := hB.isSupersolvableFiltration; have hFd := (isSupersolvableFiltration_def A F).mp hF
    rcases (by omega : k = 0 ∨ k = 1 ∨ 2 ≤ k) with rfl | rfl | hk2
    · obtain ⟨H, rfl⟩ := card_eq_one_of_rank_one hF.rank_eq.symm
      rw [Fin.prod_univ_one, sum_X_pow_chamberDist_singleton]
      change 1 + (X : Polynomial R) =
        ∑ j ∈ Finset.range ((F (Fin.last 1) \ F 0).card + 1), (X : Polynomial R) ^ j
      rw [hFd.1, hFd.2.1, Finset.sdiff_empty, Finset.card_singleton, Finset.sum_range_succ,
        Finset.sum_range_one, pow_zero, pow_one]
    · obtain ⟨H₁, hF1⟩ := card_eq_one_of_rank_one (hFd.2.2.2.1 1)
      rw [sum_X_pow_chamberDist_rank_two R hF.rank_eq.symm B₀, Fin.prod_univ_two]
      have h0 : (F 1 \ F 0).card = 1 := by
        rw [hFd.1, Finset.sdiff_empty, hF1, Finset.card_singleton]
      have h1 : (F 2 \ F 1).card + 1 = A.card := by
        have hc := Finset.card_sdiff_add_card_eq_card (hFd.2.2.1 1)
        change (F 2 \ F 1).card + (F 1).card = (F 2).card at hc
        have h2 : (F 2).card = A.card := congrArg Finset.card hFd.2.1
        have h1' : (F 1).card = 1 := by rw [hF1, Finset.card_singleton]
        omega
      change (1 + X) * ∑ j ∈ Finset.range A.card, (X : Polynomial R) ^ j =
        (∑ j ∈ Finset.range ((F 1 \ F 0).card + 1), (X : Polynomial R) ^ j) *
          ∑ j ∈ Finset.range ((F 2 \ F 1).card + 1), (X : Polynomial R) ^ j
      rw [h0, h1, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]
    · have htop_eq : F (Fin.last k).succ = A := hFd.2.1
      have hM : IsModularStep (F (Fin.last k).castSucc) A := by
        have h := isModularStep_of_filtration hF (Fin.last k); rwa [htop_eq] at h
      have hlin : HasLinearFiber hM.1 B₀ :=
        (hasLinearFiber_cast htop_eq (hF.monotone (Fin.castSucc_le_succ (Fin.last k)))
          (hF.subset (Fin.last k).succ) B₀).mp
          (((isCanonicalChamber_iff_of_filtration hF B₀).mp hB) (Fin.last k) hk2)
      rw [sum_X_pow_chamberDist_step R hM hlin, ih hB.pred, Fin.prod_univ_castSucc, htop_eq]
      exact congrArg (· * _) (Finset.prod_congr rfl fun (i : Fin k) _ ↦ by
        rw [show i.castSucc.succ = i.succ.castSucc from Fin.ext rfl])

/-- Multiset-exponents form of the Björner–Edelman–Ziegler wall-crossing factorization
(no `[DecidableEq]` needed). -/
theorem IsCanonicalChamber.sum_X_pow_chamberDist_eq_prod_filtrationExponents (R : Type*)
    [CommSemiring R] {B₀ : Chamber A} (hB : IsCanonicalChamber F B₀) :
    (∑ C : Chamber A, (X : Polynomial R) ^ chamberDist B₀ C) =
      ((filtrationExponents F).map fun d : ℕ ↦
        ∑ j ∈ Finset.range (d + 1), (X : Polynomial R) ^ j).prod := by
  classical rw [hB.sum_X_pow_chamberDist R, filtrationExponents_def, Multiset.map_map]; rfl

/-- Every supersolvable filtration of a central arrangement over a linearly ordered field admits at
least one canonical chamber. -/
theorem IsSupersolvableFiltration.exists_isCanonicalChamber (hF : IsSupersolvableFiltration A F) :
    ∃ B₀ : Chamber A, IsCanonicalChamber F B₀ := by
  classical
  induction r generalizing A with
  | zero => exact ⟨Classical.arbitrary _, isCanonicalChamber_of_le_two (by omega) hF _⟩
  | succ k ih =>
    rcases lt_or_ge k 2 with hk | hk
    · exact ⟨Classical.arbitrary _, isCanonicalChamber_of_le_two (by omega) hF _⟩
    · obtain ⟨C₀, hC₀⟩ := ih hF.pred
      have htop_eq : F (Fin.last k).succ = A := ((isSupersolvableFiltration_def A F).mp hF).2.1
      have hM : IsModularStep (F (Fin.last k).castSucc) A := by
        have h := isModularStep_of_filtration hF (Fin.last k); rwa [htop_eq] at h
      obtain ⟨e, heB, heA⟩ := exists_fiber_dir hM
      obtain ⟨⟨B₀, hB₀proj⟩, hcard0⟩ :=
        (fiber_card_posSet_bijective hM heB heA C₀).2 ⟨0, Nat.zero_lt_succ _⟩
      exact ⟨B₀, (isCanonicalChamber_succ_iff hk hF B₀).mpr
        ⟨(hasLinearFiber_cast htop_eq (hF.monotone (Fin.castSucc_le_succ (Fin.last k)))
          (hF.subset (Fin.last k).succ) B₀).mpr ((hasLinearFiber_iff_endpoint hM heB heA B₀).mpr
            (Or.inl (Finset.card_eq_zero.mp (congrArg Fin.val hcard0)))), hB₀proj.symm ▸ hC₀⟩⟩

/-- Chamber enumeration for supersolvable arrangements (evaluating the wall-crossing polynomial
at `t = 1`). -/
theorem IsSupersolvableFiltration.card_chamber_eq_prod_filtrationExponents
    (hF : IsSupersolvableFiltration A F) :
    Fintype.card (Chamber A) = ((filtrationExponents F).map (· + 1)).prod := by
  classical
  obtain ⟨B₀, hB₀⟩ := hF.exists_isCanonicalChamber
  have hpoly := congrArg (Polynomial.evalRingHom (1 : ℕ))
    (hB₀.sum_X_pow_chamberDist_eq_prod_filtrationExponents ℕ)
  rw [map_sum, map_multiset_prod, Multiset.map_map] at hpoly
  simpa [show Multiset.map (Polynomial.evalRingHom 1 ∘ fun d : ℕ ↦
      ∑ j ∈ Finset.range (d + 1), (X : Polynomial ℕ) ^ j) (filtrationExponents F) =
      (filtrationExponents F).map (· + 1) from Multiset.map_congr rfl fun d _ ↦ by simp] using hpoly

/-- Every supersolvable central arrangement over a linearly ordered field admits a supersolvable
filtration and a canonical chamber whose wall-crossing polynomial factors over its exponents. -/
theorem IsSupersolvable.exists_chamber_sum_X_pow_chamberDist (R : Type*) [CommSemiring R]
    (hA : IsSupersolvable A) :
    ∃ (F : Fin (rank A + 1) → Finset (ℙ K (Dual K V))) (B₀ : Chamber A),
      IsCanonicalChamber F B₀ ∧
      (∑ C : Chamber A, (X : Polynomial R) ^ chamberDist B₀ C) =
        ((filtrationExponents F).map fun d : ℕ ↦
          ∑ j ∈ Finset.range (d + 1), (X : Polynomial R) ^ j).prod := by
  obtain ⟨F, hF⟩ := (isSupersolvable_iff_exists_isSupersolvableFiltration A).mp hA
  obtain ⟨B₀, hB₀⟩ := hF.exists_isCanonicalChamber
  exact ⟨F, B₀, hB₀, hB₀.sum_X_pow_chamberDist_eq_prod_filtrationExponents R⟩
end CanonicalBEZ

/-! ### 5. Positive and negative witnesses -/

section Witnesses
variable (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Positive witness: the fundamental chamber `{x₀ < x₁ < x₂}` of `braidCentral K 3`. -/
noncomputable def braidChamberThree : Chamber (braidCentral K 3) :=
  chamberAt (braidCentral K 3) (u := fun i : Fin 3 ↦ (i : K)) fun H hH hm ↦ by
    obtain ⟨i, j, hij, rfl⟩ := (mem_braidCentral_iff K).mp hH
    rw [hyperplane_mk, LinearMap.mem_ker, braidForm_apply, sub_eq_zero] at hm
    exact hij.ne (Fin.ext (Nat.cast_injective hm))

theorem isCanonicalChamber_braidChamberThree :
    IsCanonicalChamber (braidFiltration K 2) (braidChamberThree K) :=
  isCanonicalChamber_of_le_two le_rfl (isSupersolvableFiltration_braidFiltration K 2) _

/-- Explicit BEZ wall-crossing polynomial for `braidCentral K 3`: `(1 + X)(1 + X + X^2)`. -/
theorem sum_X_pow_chamberDist_braidChamberThree :
    (∑ C : Chamber (braidCentral K 3),
        (X : Polynomial ℤ) ^ chamberDist (braidChamberThree K) C) =
      (1 + X) * (1 + X + X ^ 2) := by
  classical
  rw [(isCanonicalChamber_braidChamberThree K).sum_X_pow_chamberDist ℤ, Fin.prod_univ_two,
    card_sdiff_braidFiltration K 2 0, card_sdiff_braidFiltration K 2 1]
  simp only [Fin.val_zero, Fin.val_one, zero_add, Nat.reduceAdd, Finset.sum_range_succ,
    Finset.sum_range_zero, pow_zero, pow_one]

theorem card_chamber_braidCentral_three : Fintype.card (Chamber (braidCentral K 3)) = 6 := by
  classical
  rw [(isSupersolvableFiltration_braidFiltration K 2).card_chamber_eq_prod_filtrationExponents,
    filtrationExponents_def, Multiset.map_map]
  change ∏ i : Fin 2, ((braidFiltration K 2 i.succ \ braidFiltration K 2 i.castSucc).card + 1) = 6
  rw [Fin.prod_univ_two, card_sdiff_braidFiltration K 2 0, card_sdiff_braidFiltration K 2 1]
  norm_num

private def proj3 (j : Fin 3) : Dual K (Fin 3 → K) := LinearMap.proj j

private def gridForm : Fin 5 → Dual K (Fin 3 → K)
  | 0 => proj3 K 2 | 1 => proj3 K 0 | 2 => proj3 K 0 - proj3 K 2
  | 3 => proj3 K 1 | 4 => proj3 K 1 - proj3 K 2

private lemma gridForm_ne (i : Fin 5) : gridForm K i ≠ 0 := fun h ↦ by
  have h' := LinearMap.congr_fun h
    ((![![0, 0, 1], ![1, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 1, 0]] : Fin 5 → Fin 3 → K) i)
  fin_cases i <;> simp [gridForm, proj3] at h'

private def gridH (i : Fin 5) : ℙ K (Dual K (Fin 3 → K)) :=
  Projectivization.mk K (gridForm K i) (gridForm_ne K i)

private lemma gridH_injective : Function.Injective (gridH K) := by
  intro i j heq; obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp heq
  have h0 := LinearMap.congr_fun hc ![1, 0, 0]; have h1 := LinearMap.congr_fun hc ![0, 1, 0]
  have h2 := LinearMap.congr_fun hc ![0, 0, 1]
  fin_cases i <;> fin_cases j <;> simp [gridForm, proj3] at h0 h1 h2 <;>
    first | rfl | exact absurd (by linarith : (0 : K) = 1) zero_ne_one

/-- Supersolvable filtration `∅ ⊆ {z=0} ⊆ {z=0, x=0, x-z=0} ⊆ {z, x, x-z, y, y-z}` in `K³`. -/
noncomputable def gridFiltrationThree (k : Fin 4) : Finset (ℙ K (Dual K (Fin 3 → K))) := by
  classical exact (Finset.univ.filter fun i : Fin 5 ↦ i.1 < ![0, 1, 3, 5] k).image (gridH K)

/-- Supersolvable rank-3 arrangement `{z=0, x=0, x-z=0, y=0, y-z=0}` in `Fin 3 → K` (exponents
`1, 2, 2`), used as a negative witness for non-canonical chambers. -/
noncomputable def gridArrangementThree : Finset (ℙ K (Dual K (Fin 3 → K))) :=
  gridFiltrationThree K 3

private lemma mem_gridFiltration_iff (k : Fin 4) (H : ℙ K (Dual K (Fin 3 → K))) :
    H ∈ gridFiltrationThree K k ↔ ∃ i : Fin 5, i.1 < ![0, 1, 3, 5] k ∧ gridH K i = H := by
  classical simp [gridFiltrationThree]

theorem isSupersolvableFiltration_gridFiltrationThree :
    IsSupersolvableFiltration (gridArrangementThree K) (gridFiltrationThree K) := by
  refine (isSupersolvableFiltration_def _ _).mpr ⟨by classical simp [gridFiltrationThree], rfl,
    ?_, ?_, ?_⟩
  · intro k H hH; obtain ⟨i, hi, rfl⟩ := (mem_gridFiltration_iff K k.castSucc H).mp hH
    exact (mem_gridFiltration_iff K k.succ _).mpr ⟨i, by fin_cases k <;> simp at hi ⊢; omega, rfl⟩
  · intro k; fin_cases k
    · change rank (gridFiltrationThree K 0) = 0
      rw [show gridFiltrationThree K 0 = ∅ by classical simp [gridFiltrationThree], rank_empty]
    · have h1 : gridFiltrationThree K 1 = {gridH K 0} := by
        ext H; rw [mem_gridFiltration_iff, Finset.mem_singleton]
        exact ⟨fun ⟨i, hi, h⟩ ↦ by fin_cases i <;> simp at hi; exact h.symm,
          fun h ↦ ⟨0, by simp, h.symm⟩⟩
      change rank (gridFiltrationThree K 1) = 1; rw [h1, rank_singleton]
    · let φ : (Fin 3 → K) →ₗ[K] (Fin 2 → K) := LinearMap.pi ![proj3 K 0, proj3 K 2]
      have hker : LinearMap.ker φ = center (gridFiltrationThree K 2) := by
        ext x; rw [LinearMap.mem_ker, mem_center_iff]
        refine ⟨fun hx H hH ↦ ?_, fun hx ↦ ?_⟩
        · obtain ⟨i, hi, rfl⟩ := (mem_gridFiltration_iff K 2 H).mp hH
          have h0 : x 0 = 0 := congrFun hx 0; have h2 : x 2 = 0 := congrFun hx 1
          fin_cases i <;> simp at hi <;> simp [gridH, hyperplane_mk, gridForm, proj3, h0, h2]
        · ext j; fin_cases j
          · simpa [φ, gridH, hyperplane_mk, gridForm, proj3] using
              hx _ ((mem_gridFiltration_iff K 2 _).mpr ⟨1, by simp, rfl⟩)
          · simpa [φ, gridH, hyperplane_mk, gridForm, proj3] using
              hx _ ((mem_gridFiltration_iff K 2 _).mpr ⟨0, by simp, rfl⟩)
      change rank (gridFiltrationThree K 2) = 2
      rw [rank_def, ← hker, (φ.quotKerEquivOfSurjective fun y ↦
        ⟨![y 0, 0, y 1], by ext j; fin_cases j <;> simp [φ, proj3]⟩).finrank_eq,
        Module.finrank_fin_fun]
    · have hbot : center (gridArrangementThree K) = ⊥ := (Submodule.eq_bot_iff _).mpr fun x hx ↦ by
        rw [mem_center_iff] at hx; ext j; fin_cases j
        · simpa [gridH, hyperplane_mk, gridForm, proj3] using
            hx _ ((mem_gridFiltration_iff K 3 _).mpr ⟨1, by simp, rfl⟩)
        · simpa [gridH, hyperplane_mk, gridForm, proj3] using
            hx _ ((mem_gridFiltration_iff K 3 _).mpr ⟨3, by simp, rfl⟩)
        · simpa [gridH, hyperplane_mk, gridForm, proj3] using
            hx _ ((mem_gridFiltration_iff K 3 _).mpr ⟨0, by simp, rfl⟩)
      change rank (gridArrangementThree K) = 3
      rw [rank_def, hbot, (Submodule.quotEquivOfEqBot ⊥ rfl).finrank_eq, Module.finrank_fin_fun]
  · intro k H₁ h₁ H₂ h₂ hn₁ hn₂ hne
    obtain ⟨i, hi, rfl⟩ := (mem_gridFiltration_iff K k.succ H₁).mp h₁
    obtain ⟨j, hj, rfl⟩ := (mem_gridFiltration_iff K k.succ H₂).mp h₂
    have hij : i ≠ j := fun h ↦ hne (congrArg _ h)
    have hni : ¬ i.1 < ![0, 1, 3, 5] k.castSucc := fun h ↦
      hn₁ ((mem_gridFiltration_iff K k.castSucc _).mpr ⟨i, h, rfl⟩)
    have hnj : ¬ j.1 < ![0, 1, 3, 5] k.castSucc := fun h ↦
      hn₂ ((mem_gridFiltration_iff K k.castSucc _).mpr ⟨j, h, rfl⟩)
    by_cases hk0 : k = 0
    · subst hk0; fin_cases i <;> fin_cases j <;> simp at hi hj hni hnj hij
    · refine ⟨gridH K 0, (mem_gridFiltration_iff K k.castSucc _).mpr
        ⟨0, by fin_cases k <;> simp_all, rfl⟩, fun x ⟨hx1, hx2⟩ ↦ ?_⟩
      fin_cases k <;> fin_cases i <;> fin_cases j <;> simp at hk0 hi hj hni hnj hij
      all_goals simp [gridH, hyperplane_mk, gridForm, proj3] at hx1 hx2 ⊢; linarith

private lemma grid_pt_mem (v : Fin 3 → K)
    (h : v 2 ≠ 0 ∧ v 0 ≠ 0 ∧ v 0 - v 2 ≠ 0 ∧ v 1 ≠ 0 ∧ v 1 - v 2 ≠ 0) :
    v ∈ centralComplement (gridArrangementThree K) := by
  intro H hH; obtain ⟨i, -, rfl⟩ := (mem_gridFiltration_iff K 3 H).mp hH
  rw [gridH, hyperplane_mk, LinearMap.mem_ker]; fin_cases i <;> simp [gridForm, proj3, h]

/-- Negative witness: the middle chamber containing `(1, 1, 2)` in `gridArrangementThree K`. -/
noncomputable def gridMidChamberThree : Chamber (gridArrangementThree K) :=
  chamberAt (gridArrangementThree K) (grid_pt_mem K ![1, 1, 2]
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)

private def gridNbPts : Fin 4 → Fin 3 → K
  | 0 => ![-1, 1, 2] | 1 => ![3, 1, 2] | 2 => ![1, -1, 2] | 3 => ![1, 3, 2]

private lemma gridNbPts_mem (a : Fin 4) :
    gridNbPts K a ∈ centralComplement (gridArrangementThree K) :=
  grid_pt_mem K (gridNbPts K a) (by fin_cases a <;> simp [gridNbPts] <;> norm_num)

private lemma sepSet_gridNb (a : Fin 4) :
    sepSet (gridMidChamberThree K) (chamberAt (gridArrangementThree K) (gridNbPts_mem K a)) =
      {gridH K a.succ} := by
  have hm0 : ![1, 1, 2] ∈ gridMidChamberThree K := self_mem_chamberAt _
  ext H; rw [mem_sepSet_iff_of_mem hm0 (self_mem_chamberAt _), Finset.mem_singleton]
  refine ⟨fun ⟨hH, ho⟩ ↦ ?_,
    fun h ↦ ⟨h ▸ (mem_gridFiltration_iff K 3 _).mpr ⟨a.succ, a.succ.2, rfl⟩, ?_⟩⟩
  · obtain ⟨i, -, rfl⟩ := (mem_gridFiltration_iff K 3 H).mp hH
    fin_cases a <;> fin_cases i <;>
      first | rfl | (exfalso; revert ho; simp only [gridH, gridNbPts, oppSide_mk, gridForm, proj3,
        LinearMap.sub_apply, LinearMap.proj_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]; norm_num)
  · rw [h]; fin_cases a <;> simp [gridH, gridNbPts, oppSide_mk, gridForm, proj3] <;> norm_num

/-- The wall-crossing polynomial of the non-canonical chamber `gridMidChamberThree K` does NOT
equal the canonical exponent product `(1 + X)(1 + X + X^2)^2` (linear coefficient `≥ 4` vs `3`). -/
theorem sum_X_pow_chamberDist_gridMidChamberThree_ne_prod :
    (∑ C : Chamber (gridArrangementThree K),
        (X : Polynomial ℤ) ^ chamberDist (gridMidChamberThree K) C) ≠
      ((filtrationExponents (gridFiltrationThree K)).map fun d : ℕ ↦
        ∑ j ∈ Finset.range (d + 1), (X : Polynomial ℤ) ^ j).prod := by
  classical
  have hF := isSupersolvableFiltration_gridFiltrationThree K
  have hcard : ∀ k : Fin 4, (gridFiltrationThree K k).card = ![0, 1, 3, 5] k := fun k ↦ by
    rw [gridFiltrationThree, Finset.card_image_of_injective _ (gridH_injective K)]
    fin_cases k <;> decide
  have hrhs : (((filtrationExponents (gridFiltrationThree K)).map fun d : ℕ ↦
      ∑ j ∈ Finset.range (d + 1), (X : Polynomial ℤ) ^ j).prod).coeff 1 = 3 := by
    rw [filtrationExponents_def, Multiset.map_map]
    change (∏ k : Fin 3, ∑ j ∈ Finset.range ((gridFiltrationThree K k.succ \
      gridFiltrationThree K k.castSucc).card + 1), (X : Polynomial ℤ) ^ j).coeff 1 = 3
    simp only [Fin.prod_univ_three, Finset.card_sdiff_of_subset
        (hF.monotone (Fin.castSucc_le_succ _)), hcard, Fin.succ_zero_eq_one, Fin.castSucc_zero,
      Fin.succ_one_eq_two, Fin.castSucc_one, Fin.reduceSucc, Fin.reduceCastSucc,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, pow_zero, pow_one, Polynomial.coeff_mul,
      Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
    decide
  let f : Fin 4 → Chamber (gridArrangementThree K) := fun a ↦
    chamberAt (gridArrangementThree K) (gridNbPts_mem K a)
  have hfinj : Function.Injective f := fun a b hab ↦ Fin.succ_injective _ <| gridH_injective K <|
    Finset.singleton_injective (by
      simpa only [f, sepSet_gridNb] using congrArg (sepSet (gridMidChamberThree K)) hab)
  have hlhs : (4 : ℤ) ≤ (∑ C : Chamber (gridArrangementThree K),
      (X : Polynomial ℤ) ^ chamberDist (gridMidChamberThree K) C).coeff 1 := by
    rw [show (∑ C : Chamber (gridArrangementThree K),
        (X : Polynomial ℤ) ^ chamberDist (gridMidChamberThree K) C).coeff 1 =
        ∑ C : Chamber (gridArrangementThree K),
          ((X : Polynomial ℤ) ^ chamberDist (gridMidChamberThree K) C).coeff 1 from
      map_sum (Polynomial.lcoeff ℤ 1) _ _]
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (s := Finset.univ.image f)
      (Finset.subset_univ _) (f := fun C : Chamber (gridArrangementThree K) ↦
        ((X : Polynomial ℤ) ^ chamberDist (gridMidChamberThree K) C).coeff 1)
      (fun C _ _ ↦ by rw [Polynomial.coeff_X_pow]; split_ifs <;> norm_num)
    have hval : (∑ C ∈ Finset.univ.image f,
        ((X : Polynomial ℤ) ^ chamberDist (gridMidChamberThree K) C).coeff 1) = 4 := by
      rw [Finset.sum_image (fun a _ b _ h ↦ hfinj h)]; simp [f, chamberDist_def, sepSet_gridNb]
    linarith
  intro heq; have h1 := congrArg (fun p : Polynomial ℤ ↦ p.coeff 1) heq; linarith

/-- The middle chamber `gridMidChamberThree K` is not canonical for `gridFiltrationThree K`. -/
theorem not_isCanonicalChamber_gridMidChamberThree :
    ¬ IsCanonicalChamber (gridFiltrationThree K) (gridMidChamberThree K) := fun h ↦
  sum_X_pow_chamberDist_gridMidChamberThree_ne_prod K
    (h.sum_X_pow_chamberDist_eq_prod_filtrationExponents ℤ)
end Witnesses

end HyperplaneArrangement
