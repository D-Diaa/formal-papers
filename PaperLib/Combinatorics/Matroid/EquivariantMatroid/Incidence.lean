/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Matroid.EquivariantMatroid.PosetKLS

import PaperLib.Combinatorics.Matroid.OrlikSolomon.Brieskorn
import TauCeti.RepresentationTheory.RepresentationRing.Injective

/-!
# Fixed-Flat Posets and Equivariant Incidence Characteristic Polynomials

Equivariant incidence-algebra infrastructure on finite loopless matroids: fixed-flat subposets
`PaperLib.Matroid.FixedFlats W M w`, stabilizer restriction/contraction interval order
isomorphisms, conjugation compatibility, character-evaluation projections
(`PaperLib.Matroid.evalChar`), and the equivariant incidence Möbius function
(`PaperLib.Matroid.equivariantIncidenceMobius`) and characteristic polynomial
(`PaperLib.Matroid.equivariantIncidenceCharPoly`).

## Main definitions
- `PaperLib.Matroid.Flat.instLooplessRestrict`, `PaperLib.Matroid.Flat.instLooplessContract`,
  `PaperLib.Matroid.FixedFlats`, `PaperLib.Matroid.evalChar`,
  `PaperLib.Matroid.equivariantIncidenceMobius`,
  `PaperLib.Matroid.equivariantIncidenceCharPoly`.

## Main results
- `PaperLib.Matroid.Flat.coe_bot_of_loopless`, `PaperLib.Matroid.Flat.rk_map_of_orderIso`,
  `PaperLib.Matroid.repRingCharacter_equivariantIncidenceMobius`,
  `PaperLib.Matroid.map_evalChar_equivariantIncidenceCharPoly`,
  `PaperLib.Matroid.equivariantIncidenceCharPoly_map_of_flatOrderIso`.

## References
- G.-C. Rota, *On the foundations of combinatorial theory I. Theory of Möbius functions*,
  Z. Wahrscheinlichkeitstheorie und Verw. Gebiete **2** (1964), 340–368,
  doi:10.1007/bf00531932.
- R. P. Stanley, *Enumerative Combinatorics, Volume 1*, Cambridge Stud. Adv. Math. **49**,
  Cambridge Univ. Press, 1997, doi:10.1017/cbo9780511805967.
- K. Gedeon, N. Proudfoot, and B. Young, *The equivariant Kazhdan–Lusztig polynomial of a
  matroid*, J. Combin. Theory Ser. A **150** (2017), 267–294,
  doi:10.1016/j.jcta.2017.03.007.
- B. Elias, N. Proudfoot, and M. Wakefield, *The Kazhdan–Lusztig polynomial of a matroid*,
  Adv. Math. **299** (2016), 36–70, doi:10.1016/j.aim.2016.05.005.
-/

public section

open Set Set.Notation TauCeti Polynomial
open scoped Pointwise Matroid

namespace PaperLib
open PosetKLS

namespace Matroid
open scoped PaperLib.Matroid PaperLib.Matroid.Flat
universe u₁ u₂

section FixedFlats

/-- Restricting a loopless matroid to any flat remains loopless. -/
scoped instance Flat.instLooplessRestrict {α : Type*} (M : _root_.Matroid α) [M.Loopless]
    (F : M.Flat) : (M ↾ (F : Set α)).Loopless := by
  rw [_root_.Matroid.loopless_iff_forall_not_isLoop]; intro e _ h
  rw [← _root_.Matroid.singleton_dep, _root_.Matroid.restrict_dep_iff] at h
  exact h.1 (M.subsingleton_indep subsingleton_singleton (h.2.trans F.subset_ground))

/-- Contracting any flat of a matroid produces a loopless matroid. -/
scoped instance Flat.instLooplessContract {α : Type*} (M : _root_.Matroid α) (F : M.Flat) :
    (M ／ (F : Set α)).Loopless := by
  have h := _root_.Matroid.minor_interval_loopless M (le_top : F ≤ ⊤)
  rwa [_root_.Matroid.Flat.coe_top, _root_.Matroid.restrict_ground_eq_self] at h

/-- On a loopless matroid, the bottom flat has empty carrier. -/
theorem Flat.coe_bot_of_loopless {α : Type*} (M : _root_.Matroid α) [M.Loopless] :
    ((⊥ : M.Flat) : Set α) = ∅ := by rw [_root_.Matroid.Flat.coe_bot, M.loops_eq_empty]

lemma polynomial_map_zsmul {R S : Type*} [Ring R] [Ring S] (φ : R →+* S) (n : ℤ)
    (p : Polynomial R) : Polynomial.map φ (n • p) = n • Polynomial.map φ p :=
  map_zsmul (Polynomial.mapRingHom φ) n p

lemma polyRev_polyOrbitIndSum {W : Type*} [Group W] [Fintype W] {ι : Type*} [Fintype ι]
    [MulAction W ι] (r : ℕ)
    (f : (i : ι) → Polynomial (TauCeti.repRing ℂ (MulAction.stabilizer W i))) :
    polyRev r (polyOrbitIndSum W f) = polyOrbitIndSum W (fun i ↦ polyRev r (f i)) := by
  classical rw [polyOrbitIndSum_def, polyRev_sum, polyOrbitIndSum_def]
  exact Finset.sum_congr rfl fun _ _ ↦ (polyRev_polyMapAddHom _ r _).symm

lemma repRingInd_eq_of_eq_top {W : Type*} [Group W] [Finite W] {H : Subgroup W}
    (hH : H = ⊤) (eTop : H ≃* W) (he : ∀ x : H, (eTop x : W) = x.1)
    (x : TauCeti.repRing ℂ W) :
    TauCeti.repRingInd ℂ H (TauCeti.repRingRes ℂ eTop.toMonoidHom x) = x := by
  subst hH; classical apply TauCeti.repRingCharacter_injective; ext w
  have hc := TauCeti.repRingCharacter_conj (TauCeti.repRingRes ℂ eTop.toMonoidHom x)
  rw [TauCeti.repRingCharacter_repRingInd, Subgroup.indClassFun_top hc,
    TauCeti.repRingCharacter_repRingRes_apply, MulEquiv.coe_toMonoidHom, he]

lemma Flat.smul_inf {W : Type*} [Group W] {α : Type*} {M : _root_.Matroid α} [MulAction W α]
    [Equivariant W M] (w : W) (F₁ F₂ : M.Flat) : w • (F₁ ⊓ F₂) = w • F₁ ⊓ w • F₂ :=
  let e : M.Flat ≃o M.Flat :=
    ⟨⟨fun F ↦ w • F, fun F ↦ w⁻¹ • F, inv_smul_smul w, smul_inv_smul w⟩,
      Flat.smul_le_smul_iff w⟩
  e.map_inf F₁ F₂

lemma Flat.smul_sup {W : Type*} [Group W] {α : Type*} {M : _root_.Matroid α} [MulAction W α]
    [Equivariant W M] (w : W) (F₁ F₂ : M.Flat) : w • (F₁ ⊔ F₂) = w • F₁ ⊔ w • F₂ :=
  let e : M.Flat ≃o M.Flat :=
    ⟨⟨fun F ↦ w • F, fun F ↦ w⁻¹ • F, inv_smul_smul w, smul_inv_smul w⟩,
      Flat.smul_le_smul_iff w⟩
  e.map_sup F₁ F₂

/-- Equivariance predicate equivalence `⊥ < w • F ↔ ⊥ < F`. -/
lemma bot_lt_smul_iff {W : Type*} [Group W] {α : Type*} {M : _root_.Matroid α} [MulAction W α]
    [Equivariant W M] (w : W) (F : M.Flat) : ⊥ < w • F ↔ ⊥ < F := by
  conv_lhs => rw [← Flat.smul_bot (M := M) w]
  rw [lt_iff_le_and_ne, lt_iff_le_and_ne, Flat.smul_le_smul_iff, ne_eq, ne_eq,
    (MulAction.bijective w).injective.eq_iff]

/-- Equivariance predicate equivalence `w • F < ⊤ ↔ F < ⊤`. -/
lemma smul_lt_top_iff {W : Type*} [Group W] {α : Type*} {M : _root_.Matroid α} [MulAction W α]
    [Equivariant W M] (w : W) (F : M.Flat) : w • F < ⊤ ↔ F < ⊤ := by
  conv_lhs => rw [← Flat.smul_top (M := M) w]
  rw [lt_iff_le_and_ne, lt_iff_le_and_ne, Flat.smul_le_smul_iff, ne_eq, ne_eq,
    (MulAction.bijective w).injective.eq_iff]

lemma restrict_flat_rank {α : Type*} (M : _root_.Matroid α) (F : M.Flat) :
    (M ↾ (F : Set α)).rank = M.rk (F : Set α) := by
  rw [← _root_.Matroid.rk_ground, _root_.Matroid.restrict_ground_eq,
    _root_.Matroid.restrict_rk_eq M Subset.rfl]

lemma restrict_flat_isFlat_iff {α : Type*} (M : _root_.Matroid α) (F : M.Flat) {X : Set α} :
    (M ↾ (F : Set α)).IsFlat X ↔ X ⊆ (F : Set α) ∧ M.IsFlat X := by
  refine ⟨fun hX ↦ ⟨by simpa using hX.subset_ground, ?_⟩, fun ⟨hXF, hFlat⟩ ↦ ?_⟩
  · have hXF : X ⊆ (F : Set α) := by simpa using hX.subset_ground
    rw [_root_.Matroid.isFlat_iff_closure_eq]; have hcl := hX.closure
    rwa [_root_.Matroid.restrict_closure_eq M hXF F.subset_ground,
      inter_eq_self_of_subset_left (F.closure_coe ▸ M.closure_subset_closure hXF)] at hcl
  · rw [_root_.Matroid.isFlat_iff_closure_eq,
      _root_.Matroid.restrict_closure_eq M hXF F.subset_ground, hFlat.closure,
      inter_eq_self_of_subset_left hXF]

/-- Order isomorphism `(M ↾ F).Flat ≃o Set.Iic F`. -/
@[expose] def flatRestrictOrderIsoIic {α : Type*} (M : _root_.Matroid α) (F : M.Flat) :
    (M ↾ (F : Set α)).Flat ≃o Set.Iic F where
  toFun G := ⟨⟨G.1, ((restrict_flat_isFlat_iff M F).mp G.isFlat).2⟩,
    ((restrict_flat_isFlat_iff M F).mp G.isFlat).1⟩
  invFun H := ⟨H.1.1, (restrict_flat_isFlat_iff M F).mpr ⟨H.2, H.1.isFlat⟩⟩
  left_inv _ := rfl; right_inv _ := rfl; map_rel_iff' := Iff.rfl

lemma contract_flat_isFlat_iff {α : Type*} (M : _root_.Matroid α) (F : M.Flat) {X : Set α} :
    (M ／ (F : Set α)).IsFlat X ↔ X ⊆ M.E \ F ∧ M.IsFlat (X ∪ F) := by
  refine ⟨fun hX ↦ ?_, fun ⟨hX, hFlat⟩ ↦ ?_⟩
  · have hsub : X ⊆ M.E \ F := by simpa [_root_.Matroid.contract_ground] using hX.subset_ground
    refine ⟨hsub, _root_.Matroid.isFlat_iff_closure_eq.mpr ?_⟩
    have hcl : M.closure (X ∪ F) \ F = X := by
      simpa [_root_.Matroid.contract_closure_eq] using hX.closure
    have hFsub : (F : Set α) ⊆ M.closure (X ∪ F) := by
      calc (F : Set α) = M.closure (F : Set α) := F.closure_coe.symm
        _ ⊆ M.closure (X ∪ F) := M.closure_subset_closure subset_union_right
    rw [← hcl, sdiff_union_of_subset hFsub, M.closure_closure]
  · rw [_root_.Matroid.isFlat_iff_closure_eq, _root_.Matroid.contract_closure_eq, hFlat.closure]
    exact Set.ext fun e ↦ ⟨fun ⟨he, heF⟩ ↦ he.resolve_right heF,
      fun he ↦ ⟨Or.inl he, (hX he).2⟩⟩

/-- Order isomorphism `(M ／ F).Flat ≃o Set.Ici F`. -/
@[expose] def flatContractOrderIsoIci {α : Type*} (M : _root_.Matroid α) (F : M.Flat) :
    (M ／ (F : Set α)).Flat ≃o Set.Ici F where
  toFun G := ⟨⟨(G : Set α) ∪ F, ((contract_flat_isFlat_iff M F).mp G.coe_isFlat).2⟩,
    subset_union_right⟩
  invFun H := ⟨(H.1 : Set α) \ F, (contract_flat_isFlat_iff M F).mpr
    ⟨sdiff_subset_sdiff_left H.1.subset_ground, (sdiff_union_of_subset H.2).symm ▸ H.1.isFlat⟩⟩
  left_inv G := SetLike.coe_injective <| by
    have hG := ((contract_flat_isFlat_iff M F).mp G.coe_isFlat).1
    exact Set.ext fun _ ↦ ⟨fun ⟨hx, hxF⟩ ↦ hx.resolve_right hxF, fun hx ↦ ⟨Or.inl hx, (hG hx).2⟩⟩
  right_inv H := Subtype.ext <| SetLike.coe_injective <| sdiff_union_of_subset H.2
  map_rel_iff' {G₁ _} := ⟨fun h ↦ by
    have h1 := ((contract_flat_isFlat_iff M F).mp G₁.coe_isFlat).1
    intro e he; exact (h (Or.inl he)).resolve_right (h1 he).2, fun h ↦ union_subset_union_left _ h⟩

private lemma rk_le_of_orderIso {γ : Type u₁} {δ : Type u₂} {A : _root_.Matroid γ}
    {B : _root_.Matroid δ} [A.Finite] [B.Finite] (f : A.Flat ≃o B.Flat) :
    ∀ (n : ℕ) (X : A.Flat), A.rk (X : Set γ) ≤ n → A.rk (X : Set γ) ≤ B.rk (f X : Set δ) := by
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro X _; by_cases hX0 : A.rk (X : Set γ) = 0
    · rw [hX0]; exact Nat.zero_le _
    · have hbot : ⊥ < X := bot_lt_iff_ne_bot.mpr fun h ↦ hX0 <| by
        rw [h, _root_.Matroid.Flat.coe_bot, _root_.Matroid.loops,
          _root_.Matroid.rk_closure_eq, _root_.Matroid.rk_empty]
      obtain ⟨Y, hYlt, hYmax⟩ := ({Y : A.Flat | Y < X}).toFinite.exists_maximal ⟨⊥, hbot⟩
      have hcov : Y ⋖ X := ⟨hYlt, fun Z hYZ hZX ↦ hYZ.not_ge (hYmax hZX hYZ.le)⟩
      have hcovB : f Y ⋖ f X := ⟨f.lt_iff_lt.mpr hcov.1, fun Z h1 h2 ↦
        hcov.2 (by rwa [← f.lt_iff_lt, f.apply_symm_apply])
          (by rwa [← f.lt_iff_lt, f.apply_symm_apply])⟩
      have hgrA := Nat.covBy_iff_add_one_eq.mp (hcov.grade ℕ)
      have hgrB := Nat.covBy_iff_add_one_eq.mp (hcovB.grade ℕ)
      change A.rk (Y : Set γ) + 1 = A.rk (X : Set γ) at hgrA
      change B.rk (f Y : Set δ) + 1 = B.rk (f X : Set δ) at hgrB
      have := ih (A.rk (Y : Set γ)) (by omega) Y le_rfl; omega

/-- An order isomorphism `e : N.Flat ≃o M.Flat` between flat lattices of finite matroids
preserves natural-number flat ranks. -/
theorem Flat.rk_map_of_orderIso {α β : Type*} {N : _root_.Matroid β} {M : _root_.Matroid α}
    [N.Finite] [M.Finite] (e : N.Flat ≃o M.Flat) (F : N.Flat) :
    M.rk (e F : Set α) = N.rk (F : Set β) :=
  le_antisymm (by simpa using rk_le_of_orderIso e.symm (M.rk (e F : Set α)) (e F) le_rfl)
    (rk_le_of_orderIso e (N.rk (F : Set β)) F le_rfl)

lemma flatOrderIso_rank_eq {α β : Type*} {N : _root_.Matroid β} {M : _root_.Matroid α}
    [N.Finite] [M.Finite] (e : N.Flat ≃o M.Flat) : M.rank = N.rank := by
  simpa [_root_.Matroid.Flat.coe_top, _root_.Matroid.rk_ground] using
    Flat.rk_map_of_orderIso e (⊤ : N.Flat)

/-- Character evaluation ring homomorphism `TauCeti.repRing ℂ W →+* ℂ` at `w : W`. -/
@[expose] noncomputable def evalChar (W : Type*) [Group W] (w : W) :
    TauCeti.repRing ℂ W →+* ℂ :=
  (Pi.evalRingHom (fun _ : W ↦ ℂ) w).comp (TauCeti.repRingCharacter ℂ W)

lemma evalChar_apply {W : Type*} [Group W] (w : W) (x : TauCeti.repRing ℂ W) :
    evalChar W w x = TauCeti.repRingCharacter ℂ W x w := rfl

lemma evalChar_comp_repRingRes {H W : Type*} [Group H] [Group W] (φ : H →* W) (h : H) :
    (evalChar H h).comp (TauCeti.repRingRes ℂ φ) = evalChar W (φ h) := by
  ext; simp [evalChar_apply]

lemma eq_of_map_evalChar {W : Type*} [Group W] [Finite W]
    {p q : Polynomial (TauCeti.repRing ℂ W)}
    (h : ∀ w : W, Polynomial.map (evalChar W w) p = Polynomial.map (evalChar W w) q) :
    p = q := by
  ext d; apply TauCeti.repRingCharacter_injective; ext w
  simpa only [← evalChar_apply, ← Polynomial.coeff_map] using congrArg (·.coeff d) (h w)

/-- Subposet of `M.Flat` consisting of flats fixed by `w : W`. -/
abbrev FixedFlats (W : Type*) [Group W] {α : Type*} (M : _root_.Matroid α) [MulAction W α]
    [Equivariant W M] (w : W) : Type _ := {F : M.Flat // w • F = F}

section FixedFlatOps
variable {W : Type*} [Group W] {α : Type*} {M : _root_.Matroid α} [MulAction W α]
  [Equivariant W M]

/-- Fintype instance on fixed flats `FixedFlats W M w` for finite matroids `M`. -/
noncomputable scoped instance instFintypeFixedFlats [M.Finite] (w : W) :
    Fintype (FixedFlats W M w) := by
  have : Finite M.E := M.ground_finite.to_subtype
  have : Finite (FixedFlats W M w) := Finite.of_injective
    (fun F : FixedFlats W M w ↦ ((↑) ⁻¹' (F.1 : Set α) : Set M.E)) fun F₁ F₂ h ↦
    Subtype.ext <| SetLike.coe_injective <| Set.ext fun e ↦ by
      by_cases he : e ∈ M.E
      · exact (Set.ext_iff.mp h ⟨e, he⟩)
      · exact iff_of_false (fun h1 ↦ he (F₁.1.subset_ground h1))
          (fun h2 ↦ he (F₂.1.subset_ground h2))
  exact Fintype.ofFinite _

/-- Locally finite order instance on `FixedFlats W M w` for finite matroids `M`. -/
noncomputable scoped instance instLocallyFiniteOrderFixedFlats [M.Finite] (w : W) :
    LocallyFiniteOrder (FixedFlats W M w) :=
  .ofFiniteIcc fun _ _ ↦ Set.toFinite _

/-- Bounded order instance on `FixedFlats W M w`. -/
scoped instance instBoundedOrderFixedFlats (w : W) : BoundedOrder (FixedFlats W M w) where
  top := ⟨⊤, Flat.smul_top w⟩; le_top F := le_top (a := F.1)
  bot := ⟨⊥, Flat.smul_bot w⟩; bot_le F := bot_le (a := F.1)

@[simp] lemma FixedFlats.coe_bot (w : W) : ((⊥ : FixedFlats W M w).1 : M.Flat) = ⊥ := rfl

@[simp] lemma FixedFlats.coe_top (w : W) : ((⊤ : FixedFlats W M w).1 : M.Flat) = ⊤ := rfl

/-- Matroid rank function on `FixedFlats W M w`. -/
@[expose] noncomputable def fixedFlatsRk {w : W} (F : FixedFlats W M w) : ℕ := M.rk (F.1 : Set α)

/-- Order isomorphism between fixed-flat posets induced by an equivariant flat-lattice iso. -/
@[expose] def fixedFlatsOrderIso {H : Type*} [Group H] {β : Type*} {N : _root_.Matroid β}
    [MulAction H β] [Equivariant H N] (φ : H →* W) (e : N.Flat ≃o M.Flat)
    (he : ∀ (h : H) (F : N.Flat), e (h • F) = φ h • e F) (h : H) :
    FixedFlats H N h ≃o FixedFlats W M (φ h) where
  toFun F := ⟨e F.1, by rw [← he, F.2]⟩
  invFun G := ⟨e.symm G.1, e.injective (by rw [he, e.apply_symm_apply, G.2])⟩
  left_inv F := Subtype.ext (e.symm_apply_apply F.1)
  right_inv G := Subtype.ext (e.apply_symm_apply G.1)
  map_rel_iff' := e.map_rel_iff

lemma fixedFlatsOrderIso_convex {H : Type*} [Group H] {β : Type*} {N : _root_.Matroid β}
    [MulAction H β] [Equivariant H N] (φ : H →* W) (e : N.Flat ≃o M.Flat)
    (he : ∀ (h : H) (F : N.Flat), e (h • F) = φ h • e F) (h : H) :
    let e' := fixedFlatsOrderIso φ e he h
    ∀ ⦃x z : FixedFlats H N h⦄ ⦃y : FixedFlats W M (φ h)⦄,
      e' x ≤ y → y ≤ e' z → ∃ w', e' w' = y :=
  fun _ _ y _ _ ↦
    ⟨(fixedFlatsOrderIso φ e he h).symm y, (fixedFlatsOrderIso φ e he h).apply_symm_apply y⟩

lemma fixedFlatsOrderIso_rk {H : Type*} [Group H] {β : Type*} {N : _root_.Matroid β}
    [MulAction H β] [N.Finite] [Equivariant H N] [M.Finite] (φ : H →* W) (e : N.Flat ≃o M.Flat)
    (he : ∀ (h : H) (F : N.Flat), e (h • F) = φ h • e F) (h : H)
    {x y : FixedFlats H N h} (_hxy : x ≤ y) :
    fixedFlatsRk (fixedFlatsOrderIso φ e he h y) - fixedFlatsRk (fixedFlatsOrderIso φ e he h x) =
      fixedFlatsRk y - fixedFlatsRk x := by
  change M.rk (e y.1 : Set α) - M.rk (e x.1 : Set α) = N.rk (y.1 : Set β) - N.rk (x.1 : Set β)
  rw [Flat.rk_map_of_orderIso e, Flat.rk_map_of_orderIso e]

end FixedFlatOps

section FixedFlatMaps
variable {W : Type*} [Group W] {α : Type*} (M : _root_.Matroid α) [MulAction W α]
  [Equivariant W M]

lemma strictMono_fixedFlatsRk [_root_.Matroid.RankFinite M] (w : W) :
    StrictMono (fixedFlatsRk (W := W) (M := M) (w := w)) :=
  fun _ _ hlt ↦ grade_strictMono (𝕆 := ℕ) (show (_ : M.Flat) < _ from hlt)

lemma fixedFlats_bot_lt_top_iff [_root_.Matroid.RankFinite M] (w : W) :
    (⊥ : FixedFlats W M w) < ⊤ ↔ 0 < M.rank := by
  constructor
  · intro hlt; have h := strictMono_fixedFlatsRk M w hlt
    change M.rk ((⊥ : M.Flat) : Set α) < M.rk ((⊤ : M.Flat) : Set α) at h
    rwa [_root_.Matroid.Flat.coe_top, _root_.Matroid.rk_ground, _root_.Matroid.Flat.coe_bot,
      _root_.Matroid.loops, _root_.Matroid.rk_closure_eq, _root_.Matroid.rk_empty] at h
  · intro hpos; refine lt_of_le_of_ne bot_le fun hEq ↦ ?_
    have hrk := congrArg (fixedFlatsRk (W := W) (M := M) (w := w)) hEq
    change M.rk ((⊥ : M.Flat) : Set α) = M.rk ((⊤ : M.Flat) : Set α) at hrk
    rw [_root_.Matroid.Flat.coe_bot, _root_.Matroid.loops, _root_.Matroid.rk_closure_eq,
      _root_.Matroid.rk_empty, _root_.Matroid.Flat.coe_top, _root_.Matroid.rk_ground] at hrk
    omega

lemma fixedFlats_bot_eq_top_of_rank_zero [_root_.Matroid.RankFinite M] (w : W) (h0 : M.rank = 0) :
    (⊥ : FixedFlats W M w) = ⊤ := by
  by_contra hne
  have := (fixedFlats_bot_lt_top_iff M w).mp (lt_of_le_of_ne bot_le hne)
  omega

lemma fixedFlats_rank_sub_bot (w : W) :
    fixedFlatsRk (⊤ : FixedFlats W M w) - fixedFlatsRk (⊥ : FixedFlats W M w) = M.rank := by
  change M.rk ((⊤ : M.Flat) : Set α) - M.rk ((⊥ : M.Flat) : Set α) = M.rank
  rw [_root_.Matroid.Flat.coe_top, _root_.Matroid.rk_ground, _root_.Matroid.Flat.coe_bot,
    _root_.Matroid.loops, _root_.Matroid.rk_closure_eq, _root_.Matroid.rk_empty, Nat.sub_zero]

/-- Convex order embedding of the fixed-flat poset of `M ↾ F` into `FixedFlats W M w`. -/
@[expose] def fixedFlatsRestrictEmb {w : W} (F : FixedFlats W M w) :
    FixedFlats (MulAction.stabilizer W F.1) (M ↾ (F.1 : Set α))
      ⟨w, MulAction.mem_stabilizer_iff.mpr F.2⟩ ↪o FixedFlats W M w where
  toFun G := ⟨(flatRestrictOrderIsoIic M F.1 G.1).1, SetLike.coe_injective <| by
    change w • (G.1 : Set α) = (G.1 : Set α)
    exact congrArg (SetLike.coe : (M ↾ (F.1 : Set α)).Flat → Set α) G.2⟩
  inj' _ _ h := Subtype.ext <| SetLike.coe_injective <|
    congrArg (fun x : FixedFlats W M w ↦ (x.1 : Set α)) h
  map_rel_iff' := Iff.rfl

lemma fixedFlatsRestrictEmb_convex {w : W} (F : FixedFlats W M w) :
    ∀ ⦃x z : FixedFlats (MulAction.stabilizer W F.1) (M ↾ (F.1 : Set α))
        ⟨w, MulAction.mem_stabilizer_iff.mpr F.2⟩⦄ ⦃y : FixedFlats W M w⦄,
      fixedFlatsRestrictEmb M F x ≤ y → y ≤ fixedFlatsRestrictEmb M F z →
        ∃ u, fixedFlatsRestrictEmb M F u = y := fun _ z y _ hyz ↦ by
  have hyF : y.1 ≤ F.1 := le_trans hyz (flatRestrictOrderIsoIic M F.1 z.1).2
  refine ⟨⟨(flatRestrictOrderIsoIic M F.1).symm ⟨y.1, hyF⟩, SetLike.coe_injective ?_⟩,
    Subtype.ext rfl⟩
  change w • (y.1 : Set α) = (y.1 : Set α)
  exact congrArg (SetLike.coe : M.Flat → Set α) y.2

/-- Convex order embedding of the fixed-flat poset of `M ／ F` into `FixedFlats W M w`. -/
@[expose] def fixedFlatsContractEmb {w : W} (F : FixedFlats W M w) :
    FixedFlats (MulAction.stabilizer W F.1) (M ／ (F.1 : Set α))
      ⟨w, MulAction.mem_stabilizer_iff.mpr F.2⟩ ↪o FixedFlats W M w where
  toFun G := ⟨(flatContractOrderIsoIci M F.1 G.1).1, SetLike.coe_injective <| by
    have hF := congrArg SetLike.coe F.2; have hG := congrArg SetLike.coe G.2
    change w • ((G.1 : Set α) ∪ F.1) = (G.1 : Set α) ∪ F.1
    rw [Set.smul_set_union]; exact congrArg₂ (· ∪ ·) hG hF⟩
  inj' _ _ h := Subtype.ext <| (flatContractOrderIsoIci M F.1).injective <| Subtype.ext <|
    SetLike.coe_injective <| by
      simpa [flatContractOrderIsoIci] using
        congrArg (fun x : FixedFlats W M w ↦ (x.1 : Set α)) h
  map_rel_iff' := (flatContractOrderIsoIci M F.1).map_rel_iff

lemma fixedFlatsContractEmb_convex {w : W} (F : FixedFlats W M w) :
    ∀ ⦃x z : FixedFlats (MulAction.stabilizer W F.1) (M ／ (F.1 : Set α))
        ⟨w, MulAction.mem_stabilizer_iff.mpr F.2⟩⦄ ⦃y : FixedFlats W M w⦄,
      fixedFlatsContractEmb M F x ≤ y → y ≤ fixedFlatsContractEmb M F z →
        ∃ u, fixedFlatsContractEmb M F u = y := fun x _ y hxy _ ↦ by
  have hFy : F.1 ≤ y.1 := le_trans (flatContractOrderIsoIci M F.1 x.1).2 hxy
  refine ⟨⟨(flatContractOrderIsoIci M F.1).symm ⟨y.1, hFy⟩, SetLike.coe_injective ?_⟩,
    Subtype.ext (SetLike.coe_injective (sdiff_union_of_subset hFy))⟩
  have hF := congrArg SetLike.coe F.2; have hy := congrArg SetLike.coe y.2
  change w • ((y.1 : Set α) \ F.1) = (y.1 : Set α) \ F.1
  rw [Set.smul_set_sdiff]; exact congrArg₂ (· \ ·) hy hF

lemma fixedFlatsRestrictEmb_rk {w : W} (F : FixedFlats W M w) (G) :
    fixedFlatsRk (fixedFlatsRestrictEmb M F G) = fixedFlatsRk G := by
  change M.rk (G.1 : Set α) = (M ↾ (F.1 : Set α)).rk (G.1 : Set α)
  exact (_root_.Matroid.restrict_rk_eq M (flatRestrictOrderIsoIic M F.1 G.1).2).symm

lemma fixedFlatsContractEmb_rk_sub [_root_.Matroid.RankFinite M] {w : W} (F : FixedFlats W M w)
    {G₁ G₂} :
    fixedFlatsRk (fixedFlatsContractEmb M F G₂) - fixedFlatsRk (fixedFlatsContractEmb M F G₁) =
      fixedFlatsRk G₂ - fixedFlatsRk G₁ := by
  have h1 := M.contract_rk_add_rk_eq (F.1 : Set α) (G₁.1 : Set α)
  have h2 := M.contract_rk_add_rk_eq (F.1 : Set α) (G₂.1 : Set α)
  change M.rk ((G₂.1 : Set α) ∪ F.1) - M.rk ((G₁.1 : Set α) ∪ F.1) =
    (M ／ (F.1 : Set α)).rk G₂.1 - (M ／ (F.1 : Set α)).rk G₁.1; omega

lemma fixedFlatsRestrictEmb_bot [M.Loopless] {w : W} (F : FixedFlats W M w) :
    fixedFlatsRestrictEmb M F ⊥ = ⊥ :=
  Subtype.ext <| SetLike.coe_injective <| by
    change ((⊥ : (M ↾ (F.1 : Set α)).Flat) : Set α) = ((⊥ : M.Flat) : Set α)
    rw [Flat.coe_bot_of_loopless, Flat.coe_bot_of_loopless]

lemma fixedFlatsRestrictEmb_top {w : W} (F : FixedFlats W M w) :
    fixedFlatsRestrictEmb M F ⊤ = F :=
  Subtype.ext (SetLike.coe_injective rfl)

lemma fixedFlatsContractEmb_bot {w : W} (F : FixedFlats W M w) :
    fixedFlatsContractEmb M F ⊥ = F :=
  Subtype.ext <| SetLike.coe_injective <| by
    change ((⊥ : (M ／ (F.1 : Set α)).Flat) : Set α) ∪ F.1 = F.1
    rw [Flat.coe_bot_of_loopless, empty_union]

lemma fixedFlatsContractEmb_top {w : W} (F : FixedFlats W M w) :
    fixedFlatsContractEmb M F ⊤ = ⊤ :=
  Subtype.ext <| SetLike.coe_injective <| by
    change ((⊤ : (M ／ (F.1 : Set α)).Flat) : Set α) ∪ F.1 = (⊤ : M.Flat)
    simp [_root_.Matroid.Flat.coe_top, _root_.Matroid.contract_ground,
      union_eq_left.mpr F.1.subset_ground]

/-- Conjugation order isomorphism between restriction flat lattices `(M ↾ F).Flat` and
`(M ↾ (w • F)).Flat`. -/
@[expose] def conjRestrictFlatIso (w : W) (F : M.Flat) :
    (M ↾ (F : Set α)).Flat ≃o (M ↾ ((w • F : M.Flat) : Set α)).Flat where
  toFun G := (flatRestrictOrderIsoIic M (w • F)).symm ⟨w • (flatRestrictOrderIsoIic M F G).1,
    Set.smul_set_mono (flatRestrictOrderIsoIic M F G).2⟩
  invFun H := (flatRestrictOrderIsoIic M F).symm ⟨w⁻¹ • (flatRestrictOrderIsoIic M (w • F) H).1, by
    change (w⁻¹ • ((flatRestrictOrderIsoIic M (w • F) H).1 : Set α)) ⊆ (F : Set α)
    have h : w⁻¹ • ((flatRestrictOrderIsoIic M (w • F) H).1 : Set α) ⊆
        w⁻¹ • (w • (F : Set α)) := by
      simpa only [coe_smul_flat] using Set.smul_set_mono (a := w⁻¹)
        (flatRestrictOrderIsoIic M (w • F) H).2
    rwa [inv_smul_smul] at h⟩
  left_inv _ := SetLike.coe_injective (inv_smul_smul w _)
  right_inv _ := SetLike.coe_injective (smul_inv_smul w _)
  map_rel_iff' := by
    intro G₁ G₂; change w • (G₁ : Set α) ⊆ w • (G₂ : Set α) ↔ (G₁ : Set α) ⊆ (G₂ : Set α)
    exact Set.smul_set_subset_smul_set_iff

/-- Conjugation order isomorphism between contraction flat lattices `(M ／ F).Flat` and
`(M ／ (w • F)).Flat`. -/
@[expose] def conjContractFlatIso (w : W) (F : M.Flat) :
    (M ／ (F : Set α)).Flat ≃o (M ／ ((w • F : M.Flat) : Set α)).Flat where
  toFun G := (flatContractOrderIsoIci M (w • F)).symm ⟨w • (flatContractOrderIsoIci M F G).1,
    Set.smul_set_mono (flatContractOrderIsoIci M F G).2⟩
  invFun H := (flatContractOrderIsoIci M F).symm ⟨w⁻¹ • (flatContractOrderIsoIci M (w • F) H).1, by
    change (F : Set α) ⊆ w⁻¹ • ((flatContractOrderIsoIci M (w • F) H).1 : Set α)
    have h : w⁻¹ • (w • (F : Set α)) ⊆
        w⁻¹ • ((flatContractOrderIsoIci M (w • F) H).1 : Set α) := by
      simpa only [coe_smul_flat] using Set.smul_set_mono (a := w⁻¹)
        (flatContractOrderIsoIci M (w • F) H).2
    rwa [inv_smul_smul] at h⟩
  left_inv G := (flatContractOrderIsoIci M F).injective <| by
    dsimp only; simp only [OrderIso.apply_symm_apply]
    exact Subtype.ext (SetLike.coe_injective (inv_smul_smul w _))
  right_inv H := (flatContractOrderIsoIci M (w • F)).injective <| by
    dsimp only; simp only [OrderIso.apply_symm_apply]
    exact Subtype.ext (SetLike.coe_injective (smul_inv_smul w _))
  map_rel_iff' := by
    intro G₁ G₂; change (flatContractOrderIsoIci M (w • F)).symm _ ≤
      (flatContractOrderIsoIci M (w • F)).symm _ ↔ G₁ ≤ G₂
    rw [(flatContractOrderIsoIci M (w • F)).symm.map_rel_iff]
    exact (Flat.smul_le_smul_iff w).trans (flatContractOrderIsoIci M F).map_rel_iff

lemma conjRestrictFlatIso_equiv (w : W) (F : M.Flat) (u : MulAction.stabilizer W F)
    (G : (M ↾ (F : Set α)).Flat) :
    conjRestrictFlatIso M w F (u • G) = conjStabilizerEquiv w F u • conjRestrictFlatIso M w F G :=
  SetLike.coe_injective <| by
    change w • ((u : W) • (G : Set α)) = (w * (u : W) * w⁻¹) • (w • (G : Set α))
    rw [← mul_smul, ← mul_smul]; simp [mul_assoc]

lemma conjContractFlatIso_equiv (w : W) (F : M.Flat) (u : MulAction.stabilizer W F)
    (G : (M ／ (F : Set α)).Flat) :
    conjContractFlatIso M w F (u • G) = conjStabilizerEquiv w F u • conjContractFlatIso M w F G :=
  (flatContractOrderIsoIci M (w • F)).injective <| Subtype.ext <| SetLike.coe_injective <| by
    have hL : (((flatContractOrderIsoIci M (w • F) (conjContractFlatIso M w F (u • G))).1 :
        M.Flat) : Set α) = w • (((u : W) • (G : Set α)) ∪ (F : Set α)) := by
      change (flatContractOrderIsoIci M (w • F)
        ((flatContractOrderIsoIci M (w • F)).symm ⟨w • (flatContractOrderIsoIci M F (u • G)).1,
          _⟩)).1.1 = _
      rw [OrderIso.apply_symm_apply]; rfl
    have hCG : ((conjContractFlatIso M w F G : (M ／ ((w • F : M.Flat) : Set α)).Flat) : Set α) =
        (w • ((G : Set α) ∪ (F : Set α))) \ (w • (F : Set α)) := rfl
    have hu : (w * (u : W) * w⁻¹) • (w • (F : Set α)) = w • (F : Set α) := by
      rw [← coe_smul_flat w F]
      exact congrArg SetLike.coe (MulAction.mem_stabilizer_iff.mp (conjStabilizerEquiv w F u).2)
    have hu' : (u : W) • (F : Set α) = (F : Set α) :=
      congrArg SetLike.coe (MulAction.mem_stabilizer_iff.mp u.2)
    have hEq : ((conjStabilizerEquiv w F u : W) •
        (conjContractFlatIso M w F G : (M ／ ((w • F : M.Flat) : Set α)).Flat) : Set α) ∪
        ((w • F : M.Flat) : Set α) = w • (((u : W) • (G : Set α)) ∪ (F : Set α)) := by
      have h1 : ((conjStabilizerEquiv w F u : W) •
          (conjContractFlatIso M w F G : (M ／ ((w • F : M.Flat) : Set α)).Flat) : Set α) =
          (w * (u : W) * w⁻¹) • (w • ((G : Set α) ∪ (F : Set α)) \ (w • (F : Set α))) := by
        rw [hCG]; rfl
      rw [h1, coe_smul_flat, Set.smul_set_sdiff]
      conv_lhs => rhs; rw [← hu]
      rw [Set.sdiff_union_self, ← mul_smul, ← mul_smul]
      simp only [mul_assoc, inv_mul_cancel, mul_one]
      rw [mul_smul, Set.smul_set_union, mul_smul w (u : W) (F : Set α), hu', ← Set.smul_set_union,
        Set.union_assoc, Set.union_self]
    exact hL.trans hEq.symm

end FixedFlatMaps

section FixedFlatEval
variable {W : Type*} [Group W] {α : Type*} {M : _root_.Matroid α} [MulAction W α]
  [Equivariant W M]

lemma evalChar_polyOrbitIndSum_Icc [Fintype W] [M.Finite] [Fintype M.Flat]
    {f : (F : M.Flat) → Polynomial (TauCeti.repRing ℂ (MulAction.stabilizer W F))}
    (hf : IsPolyConjEquivariant f) (w : W) :
    Polynomial.map (evalChar W w) (polyOrbitIndSum W f) =
      ∑ y ∈ Finset.Icc (⊥ : FixedFlats W M w) ⊤,
        Polynomial.map (evalChar _ ⟨w, MulAction.mem_stabilizer_iff.mpr y.2⟩) (f y.1) := by
  classical
  ext d; rw [Polynomial.coeff_map, evalChar_apply, repRingCharacter_coeff_polyOrbitIndSum hf d w,
    Polynomial.finsetSum_coeff]
  refine Finset.sum_bij (fun x _ ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩)
    (fun _ _ ↦ Finset.mem_Icc.mpr ⟨bot_le, le_top⟩)
    (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun z : FixedFlats W M w ↦ z.1) h))
    (fun y _ ↦ ⟨⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩⟩, Finset.mem_attach _ _, rfl⟩)
    fun _ _ ↦ by rw [Polynomial.coeff_map, evalChar_apply]

lemma evalChar_polyOrbitIndSum_pred [Fintype W]
    {p : M.Flat → Prop} (hp : ∀ (g : W) (F : M.Flat), p (g • F) ↔ p F)
    [Fintype (invariantSubMulAction (W := W) p hp)]
    {f : (F : M.Flat) → Polynomial (TauCeti.repRing ℂ (MulAction.stabilizer W F))}
    (hf : IsPolyConjEquivariant f) (w : W) (s : Finset (FixedFlats W M w))
    (hs : ∀ y : FixedFlats W M w, y ∈ s ↔ p y.1) :
    Polynomial.map (evalChar W w)
        (polyOrbitIndSum W (polyRestrictSubMulAction (invariantSubMulAction (W := W) p hp) f)) =
      ∑ y ∈ s, Polynomial.map (evalChar (MulAction.stabilizer W y.1)
        ⟨w, MulAction.mem_stabilizer_iff.mpr y.2⟩) (f y.1) := by
  classical
  ext d
  rw [Polynomial.coeff_map, evalChar_apply, coeff_polyOrbitIndSum,
    repRingCharacter_orbitIndSum_ite ((isPolyConjEquivariant_iff_coeff.mp
      (hf.polyRestrictSubMulAction _)) d) w,
    (Finset.sum_filter_of_ne (p := fun x : invariantSubMulAction (W := W) p hp ↦ w • x = x)
      fun x _ hne ↦ by by_contra h; exact hne (dite_eq_right h)).symm,
    Polynomial.finsetSum_coeff]
  refine Finset.sum_bij (fun x hx ↦ ⟨x.1, congrArg Subtype.val (Finset.mem_filter.mp hx).2⟩)
    (fun x _ ↦ (hs _).mpr x.2)
    (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun z : FixedFlats W M w ↦ z.1) h))
    (fun y hy ↦ ⟨⟨y.1, (hs y).mp hy⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext y.2⟩, rfl⟩)
    fun x hx ↦ by
      rw [dite_eq_left (Finset.mem_filter.mp hx).2]; dsimp only [polyRestrictSubMulAction]
      rw [Polynomial.coeff_map, TauCeti.repRingCharacter_repRingRes_apply,
        Polynomial.coeff_map, evalChar_apply]; rfl
end FixedFlatEval
end FixedFlats

section EquivariantMobiusAndCharPoly

private lemma repRingCharacter_orbitIndSum_pred {W : Type*} [Group W] [Fintype W] {α : Type*}
    {M : _root_.Matroid α} [MulAction W α] [Equivariant W M]
    {p : M.Flat → Prop} (hp : ∀ (g : W) (F : M.Flat), p (g • F) ↔ p F)
    [Fintype (invariantSubMulAction (W := W) p hp)]
    {f : (F : M.Flat) → TauCeti.repRing ℂ (MulAction.stabilizer W F)} (hf : IsConjEquivariant f)
    (w : W) (s : Finset (FixedFlats W M w)) (hs : ∀ y : FixedFlats W M w, y ∈ s ↔ p y.1) :
    TauCeti.repRingCharacter ℂ W
        (orbitIndSum W (restrictSubMulAction (invariantSubMulAction (W := W) p hp) f)) w =
      ∑ y ∈ s, TauCeti.repRingCharacter ℂ _ (f y.1) ⟨w, MulAction.mem_stabilizer_iff.mpr y.2⟩ := by
  classical
  have hpoly := congrArg (·.coeff 0) (evalChar_polyOrbitIndSum_pred hp
    (f := fun F ↦ Polynomial.C (f F))
    (isPolyConjEquivariant_iff.mpr fun g F ↦ by
      rw [Polynomial.map_C, isConjEquivariant_iff.mp hf g F]) w s hs)
  have horb : (polyOrbitIndSum W (polyRestrictSubMulAction (invariantSubMulAction (W := W) p hp)
      fun F ↦ Polynomial.C (f F))).coeff 0 =
      orbitIndSum W (restrictSubMulAction (invariantSubMulAction (W := W) p hp) f) := by
    rw [coeff_polyOrbitIndSum]
    congr 1; ext x
    simp only [coeff_polyRestrictSubMulAction, Polynomial.coeff_C_zero]
  rw [Polynomial.coeff_map, horb, evalChar_apply, Polynomial.finsetSum_coeff] at hpoly
  refine hpoly.trans (Finset.sum_congr rfl fun y _ ↦ ?_)
  rw [Polynomial.coeff_map, Polynomial.coeff_C, ite_eq_left rfl, evalChar_apply]

/-- Auxiliary rank-bounded recursion for `PaperLib.Matroid.equivariantIncidenceMobius`. -/
noncomputable def mobiusAux {α : Type u₂} : (n : ℕ) → ∀ {W : Type u₁} [Group W] [Finite W]
    (M : _root_.Matroid α) [MulAction W α] [M.Finite] [M.Loopless] [Equivariant W M],
    M.rank ≤ n → TauCeti.repRing ℂ W
  | 0, _, _, _, _, _, _, _, _, _ => 1
  | n + 1, W, _, _, M, _, _, _, _, _ =>
    if M.rank = 0 then 1
    else by
      classical
      let _ := Fintype.ofFinite W
      let _ := Fintype.ofFinite M.Flat
      let _ := Fintype.ofFinite (invariantSubMulAction (W := W) (fun F : M.Flat ↦ F < ⊤)
        smul_lt_top_iff)
      let _ : DecidablePred (fun F : M.Flat ↦ F < ⊤) := Classical.decPred _
      exact -orbitIndSum W (restrictSubMulAction (invariantSubMulAction (W := W)
        (fun F : M.Flat ↦ F < ⊤) smul_lt_top_iff) fun F ↦ if hF : F < ⊤ then
          mobiusAux n (M ↾ (F : Set α)) (by
            have hgr := grade_strictMono (𝕆 := ℕ) hF
            rw [_root_.Matroid.Flat.grade_nat_eq_rk, _root_.Matroid.Flat.grade_nat_eq_rk,
              _root_.Matroid.Flat.coe_top, _root_.Matroid.rk_ground] at hgr
            rw [restrict_flat_rank]; omega)
        else 0)

lemma mobiusAux_evalChar_and_map {α : Type u₂} (n : ℕ) :
    (∀ {W : Type u₁} [Group W] [Finite W] (M : _root_.Matroid α) [MulAction W α] [M.Finite]
        [M.Loopless] [Equivariant W M] (hn : M.rank ≤ n) (w : W) [DecidableEq (FixedFlats W M w)],
        TauCeti.repRingCharacter ℂ W (mobiusAux n M hn) w =
          IncidenceAlgebra.mu ℂ (⊥ : FixedFlats W M w) ⊤) ∧
    (∀ {H W : Type u₁} [Group H] [Finite H] [Group W] [Finite W] (φ : H →* W)
        (N M : _root_.Matroid α) [MulAction H α] [MulAction W α] [N.Finite] [N.Loopless]
        [Equivariant H N] [M.Finite] [M.Loopless] [Equivariant W M] (hN : N.rank ≤ n)
        (hM : M.rank ≤ n) (e : N.Flat ≃o M.Flat),
        (∀ (h : H) (F : N.Flat), e (h • F) = φ h • e F) →
        TauCeti.repRingRes ℂ φ (mobiusAux n M hM) = mobiusAux n N hN) := by
  classical induction n with
  | zero =>
    have h0 : ∀ {W : Type u₁} [Group W] [Finite W] (M : _root_.Matroid α) [MulAction W α]
        [M.Finite] [M.Loopless] [Equivariant W M] (hn : M.rank ≤ 0) (w : W)
        [DecidableEq (FixedFlats W M w)],
        TauCeti.repRingCharacter ℂ W (mobiusAux 0 M hn) w =
          IncidenceAlgebra.mu ℂ (⊥ : FixedFlats W M w) ⊤ := by
      intro W _ _ M _ _ _ _ hn w _; dsimp only [mobiusAux]
      rw [map_one, Pi.one_apply, fixedFlats_bot_eq_top_of_rank_zero M w (by omega),
        IncidenceAlgebra.mu_self]
    refine ⟨h0, fun φ N M _ _ _ _ _ _ _ _ hN hM _ _ ↦ ?_⟩
    apply TauCeti.repRingCharacter_injective; ext h
    rw [TauCeti.repRingCharacter_repRingRes_apply, h0 M hM (φ h), h0 N hN h,
      fixedFlats_bot_eq_top_of_rank_zero M (φ h) (by omega),
      fixedFlats_bot_eq_top_of_rank_zero N h (by omega), IncidenceAlgebra.mu_self,
      IncidenceAlgebra.mu_self]
  | succ n ih =>
    have hchar : ∀ {W : Type u₁} [Group W] [Finite W] (M : _root_.Matroid α) [MulAction W α]
        [M.Finite] [M.Loopless] [Equivariant W M] (hn : M.rank ≤ n + 1) (w : W)
        [DecidableEq (FixedFlats W M w)],
        TauCeti.repRingCharacter ℂ W (mobiusAux (n + 1) M hn) w =
          IncidenceAlgebra.mu ℂ (⊥ : FixedFlats W M w) ⊤ := by
      intro W _ _ M _ _ _ _ hn w _; dsimp only [mobiusAux]; split_ifs with h0
      · rw [map_one, Pi.one_apply, fixedFlats_bot_eq_top_of_rank_zero M w h0,
          IncidenceAlgebra.mu_self]
      · let _ : Fintype W := Fintype.ofFinite _; let _ : Fintype M.Flat := Fintype.ofFinite _
        let _ := Fintype.ofFinite (invariantSubMulAction (W := W) (fun F : M.Flat ↦ F < ⊤)
          smul_lt_top_iff)
        have hlt_bt : (⊥ : FixedFlats W M w) < ⊤ :=
          (fixedFlats_bot_lt_top_iff M w).mpr (Nat.pos_of_ne_zero h0)
        let f : (F : M.Flat) → TauCeti.repRing ℂ (MulAction.stabilizer W F) := fun F ↦
          if hF : F < ⊤ then mobiusAux n (M ↾ (F : Set α)) (by
            have hgr := grade_strictMono (𝕆 := ℕ) hF
            rw [_root_.Matroid.Flat.grade_nat_eq_rk, _root_.Matroid.Flat.grade_nat_eq_rk,
              _root_.Matroid.Flat.coe_top, _root_.Matroid.rk_ground] at hgr
            rw [restrict_flat_rank]; omega) else 0
        have hf_conj : IsConjEquivariant f := isConjEquivariant_iff.mpr fun g F ↦ by
          dsimp only [f]; by_cases hF : F < ⊤
          · rw [dite_eq_left hF, dite_eq_left ((smul_lt_top_iff g F).mpr hF)]
            exact ih.2 (conjStabilizerEquiv g F).toMonoidHom (M ↾ (F : Set α))
              (M ↾ ((g • F : M.Flat) : Set α)) _ _ (conjRestrictFlatIso M g F)
              (conjRestrictFlatIso_equiv M g F)
          · rw [dite_eq_right hF, dite_eq_right (mt (smul_lt_top_iff g F).mp hF), map_zero]
        rw [map_neg, Pi.neg_apply, repRingCharacter_orbitIndSum_pred smul_lt_top_iff hf_conj w
            (Finset.Ico ⊥ ⊤) (fun y ↦ by simp only [Finset.mem_Ico]; exact ⟨fun h ↦ h.2,
              fun (h : y.1 < ⊤) ↦ ⟨bot_le, h⟩⟩),
          IncidenceAlgebra.mu_eq_neg_sum_Ico_of_ne hlt_bt.ne]; congr 1
        refine Finset.sum_congr rfl fun y hy ↦ ?_; dsimp only [f]
        rw [dite_eq_left (show y.1 < ⊤ from (Finset.mem_Ico.mp hy).2), ih.1]
        have hmu := mu_orderEmb_convex (fixedFlatsRestrictEmb M y)
          (fixedFlatsRestrictEmb_convex M y) ⊥ ⊤
        rw [fixedFlatsRestrictEmb_bot, fixedFlatsRestrictEmb_top] at hmu
        exact hmu.symm
    refine ⟨hchar, fun φ N M _ _ _ _ _ _ _ _ hN hM e he ↦ ?_⟩
    apply TauCeti.repRingCharacter_injective; ext h
    rw [TauCeti.repRingCharacter_repRingRes_apply, hchar M hM (φ h), hchar N hN h]
    let e' := fixedFlatsOrderIso φ e he h
    simpa only [OrderIso.coe_toOrderEmbedding, e'.map_bot, e'.map_top] using
      mu_orderEmb_convex e'.toOrderEmbedding (fixedFlatsOrderIso_convex φ e he h) ⊥ ⊤

/-- **Equivariant incidence Möbius function** $\mu_{\mathcal{L}(M)}^W(\hat{0}, \hat{1})$ in
`TauCeti.repRing ℂ W`. -/
noncomputable def equivariantIncidenceMobius (W : Type*) [Group W] [Finite W] {α : Type*}
    (M : _root_.Matroid α) [MulAction W α] [M.Finite] [M.Loopless] [Equivariant W M] :
    TauCeti.repRing ℂ W := mobiusAux M.rank M le_rfl

/-- **Equivariant incidence characteristic polynomial** $\chi_M^W(t)$ in
`Polynomial (TauCeti.repRing ℂ W)`. -/
noncomputable def equivariantIncidenceCharPoly (W : Type*) [Group W] [Finite W] {α : Type*}
    (M : _root_.Matroid α) [MulAction W α] [M.Finite] [M.Loopless] [Equivariant W M] :
    Polynomial (TauCeti.repRing ℂ W) := by
  classical let _ := Fintype.ofFinite W; let _ := Fintype.ofFinite M.Flat
  exact polyOrbitIndSum W fun F : M.Flat ↦ Polynomial.monomial (M.rank - M.rk (F : Set α))
    (equivariantIncidenceMobius (MulAction.stabilizer W F) (M ↾ (F : Set α)))

lemma repRingCharacter_equivariantIncidenceMobius (W : Type*) [Group W] [Finite W]
    {α : Type*} (M : _root_.Matroid α) [MulAction W α] [M.Finite] [M.Loopless] [Equivariant W M]
    (w : W) [DecidableEq (FixedFlats W M w)] :
    TauCeti.repRingCharacter ℂ W (equivariantIncidenceMobius W M) w =
      IncidenceAlgebra.mu ℂ (⊥ : FixedFlats W M w) ⊤ :=
  (mobiusAux_evalChar_and_map M.rank).1 M le_rfl w

lemma equivariantIncidenceMobius_map_of_flatOrderIso {H W : Type*} [Group H] [Finite H]
    [Group W] [Finite W] {α β : Type*} {N : _root_.Matroid β} {M : _root_.Matroid α}
    [MulAction H β] [MulAction W α] [N.Finite] [N.Loopless] [Equivariant H N] [M.Finite]
    [M.Loopless] [Equivariant W M] (φ : H →* W) (e : N.Flat ≃o M.Flat)
    (he : ∀ (h : H) (F : N.Flat), e (h • F) = φ h • e F) :
    TauCeti.repRingRes ℂ φ (equivariantIncidenceMobius W M) = equivariantIncidenceMobius H N := by
  classical
  apply TauCeti.repRingCharacter_injective; ext h
  rw [TauCeti.repRingCharacter_repRingRes_apply, repRingCharacter_equivariantIncidenceMobius,
    repRingCharacter_equivariantIncidenceMobius]
  let e' := fixedFlatsOrderIso φ e he h
  simpa only [OrderIso.coe_toOrderEmbedding, e'.map_bot, e'.map_top] using
    mu_orderEmb_convex e'.toOrderEmbedding (fixedFlatsOrderIso_convex φ e he h) ⊥ ⊤

lemma map_evalChar_equivariantIncidenceCharPoly (W : Type*) [Group W] [Finite W]
    {α : Type*} (M : _root_.Matroid α) [MulAction W α] [M.Finite] [M.Loopless] [Equivariant W M]
    (w : W) : Polynomial.map (evalChar W w) (equivariantIncidenceCharPoly W M) =
      posetCharPolyIA (fixedFlatsRk (W := W) (M := M) (w := w)) ⊥ ⊤ := by
  classical
  let _ : Fintype W := Fintype.ofFinite _; let _ : Fintype M.Flat := Fintype.ofFinite _
  have hconj : IsPolyConjEquivariant (fun F : M.Flat ↦
      Polynomial.monomial (M.rank - M.rk (F : Set α))
        (equivariantIncidenceMobius (MulAction.stabilizer W F) (M ↾ (F : Set α)))) :=
    IsConjEquivariant.monomial (fun w F ↦ by rw [rk_smul_flat])
      (isConjEquivariant_iff.mpr fun w F ↦
        equivariantIncidenceMobius_map_of_flatOrderIso (conjStabilizerEquiv w F).toMonoidHom
          (conjRestrictFlatIso M w F) (conjRestrictFlatIso_equiv M w F))
  rw [equivariantIncidenceCharPoly, evalChar_polyOrbitIndSum_Icc hconj w, posetCharPolyIA_apply]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hmu := mu_orderEmb_convex (fixedFlatsRestrictEmb M y) (fixedFlatsRestrictEmb_convex M y) ⊥ ⊤
  rw [fixedFlatsRestrictEmb_bot, fixedFlatsRestrictEmb_top] at hmu
  rw [Polynomial.map_monomial, evalChar_apply, repRingCharacter_equivariantIncidenceMobius, hmu,
    ← Polynomial.C_mul_X_pow_eq_monomial]
  congr 2; change M.rank - M.rk (y.1 : Set α) = M.rk ((⊤ : M.Flat) : Set α) - M.rk (y.1 : Set α)
  rw [_root_.Matroid.Flat.coe_top, _root_.Matroid.rk_ground]

/-- Functoriality of `equivariantIncidenceCharPoly` under equivariant flat-lattice isomorphisms. -/
theorem equivariantIncidenceCharPoly_map_of_flatOrderIso {H W : Type*} [Group H] [Finite H]
    [Group W] [Finite W] {α β : Type*} {N : _root_.Matroid β} {M : _root_.Matroid α}
    [MulAction H β] [MulAction W α] [N.Finite] [N.Loopless] [Equivariant H N] [M.Finite]
    [M.Loopless] [Equivariant W M] (φ : H →* W) (e : N.Flat ≃o M.Flat)
    (he : ∀ (h : H) (F : N.Flat), e (h • F) = φ h • e F) :
    Polynomial.map (TauCeti.repRingRes ℂ φ) (equivariantIncidenceCharPoly W M) =
      equivariantIncidenceCharPoly H N := by
  classical refine eq_of_map_evalChar fun h ↦ ?_
  rw [Polynomial.map_map, evalChar_comp_repRingRes, map_evalChar_equivariantIncidenceCharPoly,
    map_evalChar_equivariantIncidenceCharPoly]
  let e' := fixedFlatsOrderIso φ e he h
  simpa only [OrderIso.coe_toOrderEmbedding, e'.map_bot, e'.map_top] using
    posetCharPolyIA_orderEmb_convex e'.toOrderEmbedding
      (fixedFlatsOrderIso_convex φ e he h) (fixedFlatsOrderIso_rk φ e he h) ⊥ ⊤
end EquivariantMobiusAndCharPoly

end Matroid
end PaperLib
