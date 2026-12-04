module

public import PaperLib.KnotTheory.Legendrian.ThurstonBennequinRuling.LegendrianFrontBennequin
public import PaperLib.KnotTheory.Legendrian.ThurstonBennequinRuling.LegendrianFrontPairing

import PaperLib.KnotTheory.Legendrian.FrontThurstonBennequin.NormalRulingMoves
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Legendrian Knot Parity on Slice-by-Slice Front Diagrams

Proves the modulo-`2` Seifert circle and link-component parity identities
`orbitCount (seifertPerm D) ≡ frontUpCuspCount D (mod 2)`,
`frontComponentCount D ≡ frontDownCuspCount D + frontCrossingCount D (mod 2)`,
`seifertCircleCount D ≡ frontUpCuspCount D (mod 2)`, and Legendrian front and knot parity
`tb(D) + rot(D) ≡ frontComponentCount D (mod 2)` on `LegendrianFrontDiagram` under standard Lean
axioms.

## Main definitions

- `PaperLib.KnotTheory.ConcordanceUnknotLegend.SeifertSliceInv`: slice-by-slice invariant
  matching Seifert-smoothing first-return paths of `seifertPerm D` to a planar non-crossing
  opposite-direction pairing.

## Main results

- `PaperLib.KnotTheory.ConcordanceUnknotLegend.orbitCount_seifertPerm_modEq_upwardCuspCount`:
  modulo-`2` orbit count `orbitCount (seifertPerm D) ≡ frontUpCuspCount D (mod 2)`.
- `frontComponentCount_modEq_upwardCuspCount_add_crossingCount` and
  `frontComponentCount_modEq_downCuspCount_add_crossingCount`:
  modulo-`2` component count via open-arc transitions and chord-crossing parity.
- `PaperLib.KnotTheory.ConcordanceUnknotLegend.seifertCircleCount_modEq_upwardCuspCount`:
  modulo-`2` Seifert circle congruence `seifertCircleCount D ≡ frontUpCuspCount D (mod 2)`.
- `PaperLib.KnotTheory.ConcordanceUnknotLegend.tb_add_rot_modEq_componentCount` and
  `PaperLib.KnotTheory.ConcordanceUnknotLegend.tb_add_rot_modEq_one_of_isKnot`:
  Legendrian front and knot parity `tb(D) + rot(D) ≡ frontComponentCount D (mod 2)`.

## References

- J. B. Etnyre, *Legendrian and transversal knots*, in *Handbook of Knot Theory*, Elsevier, 2005,
  105–185.
- D. Fuchs and S. Tabachnikov, *Invariants of Legendrian and transverse knots in the standard
  contact space*, Topology **36** (1997), 1025–1053.
-/

public section

namespace PaperLib.KnotTheory.ConcordanceUnknotLegend

open KnotTheory.LegendrianHyperbolicRandom

private theorem dirAtPoint_eq (D : LegendrianFrontDiagram) (v : SlicePoint D) :
    dirAtPoint D v = (D.sliceAt v.1.1)[v.2.1]'v.2.isLt := rfl

private theorem portEventIdx_eq (D : LegendrianFrontDiagram) (v : SlicePoint D) :
    portEventIdx D v = if dirAtPoint D v = .right then v.1.1 else v.1.1 - 1 := by
  have h : portEventIdx D v =
      match dirAtPoint D v with | .right => v.1.1 | .left => v.1.1 - 1 := rfl
  rw [h]; cases dirAtPoint D v <;> rfl

private theorem leftOutMod2_of_nil (ρ : List ℕ) : leftOutMod2 [] ρ = 0 :=
  Finset.sum_eq_zero fun i _ ↦ absurd i.2 (by simp)

private theorem zmod2_cancel {a b x : ZMod 2} (h : a = b + 2 * x) : a = b := by
  rw [h, show (2 : ZMod 2) = 0 from rfl, zero_mul, add_zero]

private theorem decide_between_succ {a b pos : ℕ}
    (ha0 : a ≠ pos) (ha1 : a ≠ pos + 1) (hb0 : b ≠ pos) (hb1 : b ≠ pos + 1) :
    decide (min a b < pos ∧ pos < max a b) =
      decide (min a b < pos + 1 ∧ pos + 1 < max a b) := by
  rw [decide_eq_decide]
  rcases min_choice a b with hmin | hmin <;> rcases max_choice a b with hmax | hmax <;>
    rw [hmin, hmax] <;> omega

/-! ### Seifert Orbit Parity `orbitCount (seifertPerm D) ≡ frontUpCuspCount D (mod 2)` -/

private noncomputable def closedSeifertOrbits (D : LegendrianFrontDiagram) (k : ℕ) :
    Finset (Quotient (Equiv.Perm.SameCycle.setoid (seifertPerm D))) := by
  classical
  exact Finset.univ.filter fun q ↦ ∀ v : SlicePoint D, Quotient.mk _ v = q → portEventIdx D v < k

/-- Slice-by-slice invariant tracking a non-crossing opposite-direction pairing `ρ` at slice `k`
of `D` whose pairs realize first-return paths of `seifertPerm D` strictly to the left of `k`. -/
def SeifertSliceInv (D : LegendrianFrontDiagram) (k : ℕ) (ρ : List ℕ) : Prop :=
  ∃ hopp : IsOppDirPairing (D.sliceAt k) ρ,
    (slicePairingToPerm hopp.toSlicePairing).IsNoncrossingMatching ∧
    ∀ i (hi : i < (D.sliceAt k).length), (D.sliceAt k)[i] = .left →
      ∃ hρ : ρ[i]?.getD 0 < (D.sliceAt k).length,
      ∃ hk : k ≤ D.events.length, ∃ t : ℕ, 0 < t ∧
        (seifertPerm D ^ t) ⟨⟨k, by omega⟩, ⟨i, hi⟩⟩ =
          ⟨⟨k, by omega⟩, ⟨ρ[i]?.getD 0, hρ⟩⟩ ∧
        ∀ s, 0 < s → s < t →
          portEventIdx D ((seifertPerm D ^ s) ⟨⟨k, by omega⟩, ⟨i, hi⟩⟩) < k

/-- Extract the underlying `IsOppDirPairing` from `SeifertSliceInv`. -/
theorem SeifertSliceInv.isOppDirPairing {D : LegendrianFrontDiagram} {k : ℕ} {ρ : List ℕ}
    (h : SeifertSliceInv D k ρ) : IsOppDirPairing (D.sliceAt k) ρ := h.1

/-- Extract non-crossing matching from `SeifertSliceInv`. -/
theorem SeifertSliceInv.isNoncrossingMatching {D : LegendrianFrontDiagram} {k : ℕ} {ρ : List ℕ}
    (h : SeifertSliceInv D k ρ) :
    (slicePairingToPerm h.isOppDirPairing.toSlicePairing).IsNoncrossingMatching := h.2.1

private theorem sameCycle_nat_lt_of_pow_eq_self {α : Type*} (π : Equiv.Perm α) {x y : α}
    {n : ℕ} (hn : 0 < n) (hfix : (π ^ n) x = x) (hsc : π.SameCycle x y) :
    ∃ s : ℕ, s < n ∧ (π ^ s) x = y := by
  obtain ⟨m, rfl⟩ := hsc
  have hmod : (m % (n : ℤ)).toNat < n := by
    have := Int.emod_nonneg m (by omega : (n : ℤ) ≠ 0)
    have := Int.emod_lt_of_pos m (by omega : 0 < (n : ℤ)); omega
  refine ⟨(m % (n : ℤ)).toNat, hmod, ?_⟩
  have hq : ∀ q : ℤ, (π ^ ((n : ℤ) * q)) x = x := fun q ↦ by
    rw [zpow_mul, zpow_natCast]; induction q using Int.induction_on with
    | zero => simp
    | succ q ih => rw [add_comm (q : ℤ) 1, zpow_add, zpow_one, Equiv.Perm.mul_apply, ih, hfix]
    | pred q ih =>
      rw [sub_eq_add_neg, add_comm (-(q : ℤ)) (-1), zpow_add, Equiv.Perm.mul_apply, ih,
        zpow_neg_one]; exact (π ^ n).injective (by simp [hfix])
  have hm : m = ↑(m % (n : ℤ)).toNat + (n : ℤ) * (m / n) := by
    have := Int.mul_ediv_add_emod m n; have := Int.emod_nonneg m (by omega : (n : ℤ) ≠ 0); omega
  conv_rhs => rw [hm, zpow_add, Equiv.Perm.mul_apply, zpow_natCast, hq (m / n)]

private theorem slicePoint_slice_pos {D : LegendrianFrontDiagram} (v : SlicePoint D) :
    0 < v.1.1 := Nat.pos_of_ne_zero fun h0 ↦ by
  have hlen : (D.sliceAt v.1.1).length = 0 := by rw [h0, sliceAt_zero]; rfl
  exact absurd v.2.isLt (by omega)

private theorem portEventIdx_le (D : LegendrianFrontDiagram) (v : SlicePoint D) :
    portEventIdx D v ≤ v.1.1 := by
  rw [portEventIdx_eq]; split_ifs <;> omega

private theorem seifertSliceInv_step2_path {D : LegendrianFrontDiagram} {k t : ℕ}
    {v₀ v₁ v₂ v₃ : SlicePoint D} (ht : 0 < t)
    (h1 : seifertPerm D v₀ = v₁) (hpow : (seifertPerm D ^ t) v₁ = v₂)
    (h2 : seifertPerm D v₂ = v₃) (hv₁ : v₁.1.1 ≤ k) (hv₂ : v₂.1.1 ≤ k)
    (hinter : ∀ s, 0 < s → s < t → portEventIdx D ((seifertPerm D ^ s) v₁) < k) :
    ∃ t' : ℕ, 0 < t' ∧ (seifertPerm D ^ t') v₀ = v₃ ∧
      ∀ s, 0 < s → s < t' → portEventIdx D ((seifertPerm D ^ s) v₀) < k + 1 := by
  refine ⟨t + 2, by omega, ?_, fun s hs0 hslt ↦ ?_⟩
  · rw [show t + 2 = 1 + t + 1 by omega, pow_add, pow_add, pow_one, Equiv.Perm.mul_apply,
      Equiv.Perm.mul_apply, h1, hpow, h2]
  · rcases Nat.eq_or_lt_of_le hs0 with rfl | hs_gt1
    · rw [pow_one, h1]; exact Nat.lt_succ_of_le ((portEventIdx_le D _).trans hv₁)
    · rcases Nat.lt_or_eq_of_le (by omega : s ≤ t + 1) with hs_le | rfl
      · rw [show s = (s - 1) + 1 by omega, pow_add, pow_one, Equiv.Perm.mul_apply, h1]
        exact Nat.lt_succ_of_lt (hinter (s - 1) (by omega) (by omega))
      · rw [pow_add, pow_one, Equiv.Perm.mul_apply, h1, hpow]
        exact Nat.lt_succ_of_le ((portEventIdx_le D _).trans hv₂)

private theorem closedOrbits_step_of_noTurn {D : LegendrianFrontDiagram} (k : Fin D.events.length)
    (hno : ∀ i (hi : i < (D.sliceAt k.1).length), (D.sliceAt k.1)[i] = .right →
      portEventIdx D (seifertPerm D ⟨⟨k.1, by omega⟩, ⟨i, hi⟩⟩) = k.1 + 1) :
    closedSeifertOrbits D (k.1 + 1) = closedSeifertOrbits D k.1 := by
  classical
  ext q; simp only [closedSeifertOrbits, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun h v hv ↦ ?_, fun h v hv ↦ Nat.lt_succ_of_lt (h v hv)⟩
  by_contra hge; have hlt := h v hv; have hpe : portEventIdx D v = k.1 := by omega
  cases hdf : dirAtPoint D v with
  | left =>
    have := portEventIdx_seifertPerm_inv_of_left hdf; have hpos := slicePoint_slice_pos v
    have hv1 : v.1.1 = k.1 + 1 := by
      simp only [portEventIdx_eq, hdf, reduceCtorEq, ↓reduceIte] at hpe; omega
    have hsc : Quotient.mk (Equiv.Perm.SameCycle.setoid (seifertPerm D))
        ((seifertPerm D)⁻¹ v) = q := hv ▸ Quotient.sound ⟨1, by simp⟩
    have := h ((seifertPerm D)⁻¹ v) hsc; omega
  | right =>
    have hv1 : v.1.1 = k.1 := by simp only [portEventIdx_eq, hdf, ↓reduceIte] at hpe; exact hpe
    have hdt' : (D.sliceAt k.1)[v.2.1]'(by rw [← hv1]; exact v.2.isLt) = .right := by
      simpa [dirAtPoint_eq, hv1] using hdf
    have hsc : Quotient.mk (Equiv.Perm.SameCycle.setoid (seifertPerm D)) (seifertPerm D v) = q :=
      hv ▸ Quotient.sound ⟨-1, by simp⟩
    have := h (seifertPerm D v) hsc; have hev := hno v.2.1 _ hdt'
    have hv_eq : (⟨⟨k.1, by omega⟩, ⟨v.2.1, by rw [← hv1]; exact v.2.isLt⟩⟩ : SlicePoint D) = v :=
      slicePoint_ext hv1.symm rfl
    rw [hv_eq] at hev; omega

private theorem closedOrbits_step_of_turn {D : LegendrianFrontDiagram} (k : Fin D.events.length)
    {ρ : List ℕ} (hinv : SeifertSliceInv D k.1 ρ) {pos : ℕ}
    (hl : pos + 1 < (D.sliceAt k.1).length)
    (hne : (D.sliceAt k.1)[pos]'(Nat.lt_of_succ_lt hl) ≠ (D.sliceAt k.1)[pos + 1]'hl)
    (hturn_all : ∀ x (hx : x < (D.sliceAt k.1).length), (D.sliceAt k.1)[x] = .right →
      x = pos ∨ x = pos + 1 → ∃ xF_lt : (if x = pos then pos + 1 else pos) <
        (D.sliceAt k.1).length, seifertPerm D ⟨⟨k.1, by omega⟩, ⟨x, hx⟩⟩ =
        ⟨⟨k.1, by omega⟩, ⟨if x = pos then pos + 1 else pos, xF_lt⟩⟩)
    (hother : ∀ i (hi : i < (D.sliceAt k.1).length), (D.sliceAt k.1)[i] = .right →
      i ≠ (if (D.sliceAt k.1)[pos]'(Nat.lt_of_succ_lt hl) = .right then pos else pos + 1) →
      portEventIdx D (seifertPerm D ⟨⟨k.1, by omega⟩, ⟨i, hi⟩⟩) = k.1 + 1) :
    (closedSeifertOrbits D (k.1 + 1)).card = (closedSeifertOrbits D k.1).card +
      if ρ[pos]?.getD 0 = pos + 1 then 1 else 0 := by
  classical
  obtain ⟨hopp, _, hpath⟩ := hinv
  obtain ⟨hlen, hfn⟩ := (slicePairing_def (D.sliceAt k.1).length ρ).mp hopp.toSlicePairing
  let iT := if (D.sliceAt k.1)[pos]'(Nat.lt_of_succ_lt hl) = .right then pos else pos + 1
  let iF := if (D.sliceAt k.1)[pos]'(Nat.lt_of_succ_lt hl) = .right then pos + 1 else pos
  have hT : iT < (D.sliceAt k.1).length := by dsimp only [iT]; split_ifs <;> omega
  have hF : iF < (D.sliceAt k.1).length := by dsimp only [iF]; split_ifs <;> omega
  let vT : SlicePoint D := ⟨⟨k.1, by omega⟩, ⟨iT, hT⟩⟩
  let vF : SlicePoint D := ⟨⟨k.1, by omega⟩, ⟨iF, hF⟩⟩
  let qT : Quotient (Equiv.Perm.SameCycle.setoid (seifertPerm D)) := Quotient.mk _ vT
  have hpos_opp : ∀ d : FrontStrandDir, (D.sliceAt k.1)[pos]'(Nat.lt_of_succ_lt hl) = d →
      (D.sliceAt k.1)[pos + 1]'hl = d.flip := fun d hd ↦ by
    cases d <;> cases h1 : (D.sliceAt k.1)[pos + 1]'hl <;>
      first | rfl | exact absurd (hd.trans h1.symm) hne
  have hdT : dirAtPoint D vT = .right := by
    rw [dirAtPoint_eq]; dsimp only [vT, iT]
    by_cases h0 : (D.sliceAt k.1)[pos]'(Nat.lt_of_succ_lt hl) = .right
    · simp only [h0, ↓reduceIte]
    · simp only [h0, ↓reduceIte]
      exact hpos_opp .left
        (by revert h0; cases (D.sliceAt k.1)[pos]'(Nat.lt_of_succ_lt hl) <;> simp)
  have hdF : dirAtPoint D vF = .left := by
    rw [dirAtPoint_eq]; dsimp only [vF, iF]
    by_cases h0 : (D.sliceAt k.1)[pos]'(Nat.lt_of_succ_lt hl) = .right
    · simp only [h0, ↓reduceIte]; exact hpos_opp .right h0
    · simp only [h0, ↓reduceIte]
      exact show (D.sliceAt k.1)[pos]'(Nat.lt_of_succ_lt hl) = .left by
        revert h0; cases (D.sliceAt k.1)[pos]'(Nat.lt_of_succ_lt hl) <;> simp
  have hturn : seifertPerm D vT = vF := by
    obtain ⟨_, hs⟩ := hturn_all iT hT (by simpa [dirAtPoint_eq, vT] using hdT)
      (by dsimp only [iT]; split_ifs <;> simp)
    exact hs.trans (slicePoint_ext rfl (by dsimp only [vF, iT, iF]; split_ifs <;> omega))
  have hsub : closedSeifertOrbits D k.1 ⊆ closedSeifertOrbits D (k.1 + 1) := fun q hq ↦ by
    simp only [closedSeifertOrbits, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    exact fun v hv ↦ Nat.lt_succ_of_lt (hq v hv)
  have huniq : ∀ q ∈ closedSeifertOrbits D (k.1 + 1) \ closedSeifertOrbits D k.1, q = qT := by
    intro q hq; rw [Finset.mem_sdiff, closedSeifertOrbits, Finset.mem_filter, closedSeifertOrbits,
      Finset.mem_filter] at hq; simp only [Finset.mem_univ, true_and, not_forall, not_lt] at hq
    obtain ⟨h1, v, hv, hge⟩ := hq; have hpe : portEventIdx D v = k.1 := by have := h1 v hv; omega
    cases hdf : dirAtPoint D v with
    | left =>
      have := portEventIdx_seifertPerm_inv_of_left hdf; have hpos := slicePoint_slice_pos v
      have hv1 : v.1.1 = k.1 + 1 := by
        simp only [portEventIdx_eq, hdf, reduceCtorEq, ↓reduceIte] at hpe; omega
      have hsc : Quotient.mk _ ((seifertPerm D)⁻¹ v) = q := hv ▸ Quotient.sound ⟨1, by simp⟩
      have := h1 ((seifertPerm D)⁻¹ v) hsc; omega
    | right =>
      have hv1 : v.1.1 = k.1 := by simp only [portEventIdx_eq, hdf, ↓reduceIte] at hpe; exact hpe
      have hdt' : (D.sliceAt k.1)[v.2.1]'(by rw [← hv1]; exact v.2.isLt) = .right := by
        simpa [dirAtPoint_eq, hv1] using hdf
      have hv_eq : (⟨⟨k.1, by omega⟩, ⟨v.2.1, by rw [← hv1]; exact v.2.isLt⟩⟩ :
          SlicePoint D) = v := slicePoint_ext hv1.symm rfl
      by_cases hvi : v.2.1 = iT
      · exact hv ▸ congrArg (Quotient.mk _) (slicePoint_ext hv1 hvi)
      · have := h1 (seifertPerm D v) (hv ▸ Quotient.sound ⟨-1, by simp⟩)
        have hev := hother v.2.1 _ hdt' hvi; rw [hv_eq] at hev; omega
  have hmem_F : (D.sliceAt k.1)[iF]'hF = .left := by simpa [dirAtPoint_eq, vF] using hdF
  obtain ⟨hρF, _, t, htpos, hpow, hinter⟩ := hpath iF hF hmem_F
  have hpair_symm : ρ[pos]?.getD 0 = pos + 1 ↔ ρ[pos + 1]?.getD 0 = pos := by
    obtain ⟨j0, hj0, hjn0, _, hinv0⟩ := hfn pos (Nat.lt_of_succ_lt hl)
    obtain ⟨j1, hj1, _, _, hinv1⟩ := hfn (pos + 1) hl
    have e0 : ρ[pos]?.getD 0 = j0 := by rw [hj0, Option.getD_some]
    have e1 : ρ[pos + 1]?.getD 0 = j1 := by rw [hj1, Option.getD_some]
    constructor <;> intro he
    · rw [e0] at he; subst he; rw [hj1] at hinv0; exact e1.trans (Option.some.inj hinv0)
    · rw [e1] at he; subst he; rw [hj0] at hinv1; exact e0.trans (Option.some.inj hinv1)
  split_ifs with hpair
  · have hρeq : ρ[iF]?.getD 0 = iT := by
      dsimp only [iT, iF]
      by_cases h0 : (D.sliceAt k.1)[pos]'(Nat.lt_of_succ_lt hl) = .right
      · simp only [h0, ↓reduceIte]; exact hpair_symm.mp hpair
      · simp only [h0, ↓reduceIte]; exact hpair
    have hpow' : (seifertPerm D ^ t) vF = vT := hpow.trans (slicePoint_ext rfl hρeq)
    have hcyc : (seifertPerm D ^ (t + 1)) vF = vF := by
      rw [pow_succ', Equiv.Perm.mul_apply, hpow']; exact hturn
    have hq_mem : qT ∈ closedSeifertOrbits D (k.1 + 1) \ closedSeifertOrbits D k.1 := by
      rw [Finset.mem_sdiff, closedSeifertOrbits, Finset.mem_filter, closedSeifertOrbits,
        Finset.mem_filter]; refine ⟨⟨Finset.mem_univ _, fun w hw ↦ ?_⟩, fun hnot ↦ ?_⟩
      · have hsc : (seifertPerm D).SameCycle vF w :=
          (Equiv.Perm.SameCycle.symm ⟨1, by simpa using hturn⟩).trans (Quotient.exact hw.symm)
        obtain ⟨s, hs_lt, hs_eq⟩ :=
          sameCycle_nat_lt_of_pow_eq_self (seifertPerm D) (by omega) hcyc hsc
        rw [← hs_eq]; rcases Nat.eq_zero_or_pos s with rfl | hs_pos
        · simp [portEventIdx_eq, hdF, vF]
        · rcases Nat.lt_trichotomy s t with hlt | rfl | hgt
          · exact Nat.lt_succ_of_lt (hinter s hs_pos hlt)
          · rw [hpow']; simp [portEventIdx_eq, hdT, vT]
          · omega
      · have := hnot.2 vT rfl; simp [portEventIdx_eq, hdT, vT] at this
    rw [← Finset.card_sdiff_add_card_inter (closedSeifertOrbits D (k.1 + 1))
        (closedSeifertOrbits D k.1), Finset.inter_eq_right.mpr hsub,
      Finset.eq_singleton_iff_unique_mem.mpr ⟨hq_mem, huniq⟩, Finset.card_singleton]; omega
  · have hρne : ρ[iF]?.getD 0 ≠ iT := fun he ↦ hpair <| by
      dsimp only [iT, iF] at he
      by_cases h0 : (D.sliceAt k.1)[pos]'(Nat.lt_of_succ_lt hl) = .right
      · simp only [h0, ↓reduceIte] at he; exact hpair_symm.mpr he
      · simp only [h0, ↓reduceIte] at he; exact he
    have hmem_T : (D.sliceAt k.1)[ρ[iF]?.getD 0]'hρF = .right := by
      obtain ⟨_, heq_opp⟩ := hopp.opp hF; rw [heq_opp, hmem_F]; rfl
    have hnot_mem : qT ∉ closedSeifertOrbits D (k.1 + 1) := fun hmem ↦ by
      rw [closedSeifertOrbits, Finset.mem_filter] at hmem
      let vR : SlicePoint D := ⟨⟨k.1, by omega⟩, ⟨ρ[iF]?.getD 0, hρF⟩⟩
      have h1 : (seifertPerm D).SameCycle vF vR := ⟨(t : ℤ), by simpa using hpow⟩
      have h2 : (seifertPerm D).SameCycle vT vF := ⟨1, by simpa using hturn⟩
      have hsc : Quotient.mk _ (seifertPerm D vR) = qT :=
        Quotient.sound (h2.trans (h1.trans ⟨1, by simp⟩)).symm
      have hmem_lt : portEventIdx D (seifertPerm D vR) < k.1 + 1 := hmem.2 (seifertPerm D vR) hsc
      dsimp only [vR] at hmem_lt; have hev := hother _ hρF hmem_T hρne; omega
    have heq : closedSeifertOrbits D (k.1 + 1) = closedSeifertOrbits D k.1 :=
      Finset.Subset.antisymm (fun q hq ↦ by
        by_contra hnot; have := huniq q (Finset.mem_sdiff.mpr ⟨hq, hnot⟩); subst this
        exact hnot_mem hq) hsub
    rw [heq, add_zero]

private theorem seifertSliceInv_turn_path {D : LegendrianFrontDiagram} {k : Fin D.events.length}
    {ρ : List ℕ} (hinv : SeifertSliceInv D k.1 ρ) {pos : ℕ}
    (hl : pos + 1 < (D.sliceAt k.1).length)
    (hne : (D.sliceAt k.1)[pos]'(Nat.lt_of_succ_lt hl) ≠ (D.sliceAt k.1)[pos + 1]'hl)
    (hturn : ∀ u (hu : u < (D.sliceAt k.1).length), (D.sliceAt k.1)[u] = .right →
      u = pos ∨ u = pos + 1 →
      ∃ uF_lt : (if u = pos then pos + 1 else pos) < (D.sliceAt k.1).length,
        seifertPerm D ⟨⟨k.1, by omega⟩, ⟨u, hu⟩⟩ =
          ⟨⟨k.1, by omega⟩, ⟨if u = pos then pos + 1 else pos, uF_lt⟩⟩)
    {j i₀ i_end i₁ : ℕ} (hj : j < (D.sliceAt (k.1 + 1)).length)
    (hi₀ : i₀ < (D.sliceAt k.1).length) (hdi₀ : (D.sliceAt k.1)[i₀] = .left)
    (hstep1 : seifertPerm D ⟨⟨k.1 + 1, by omega⟩, ⟨j, hj⟩⟩ = ⟨⟨k.1, by omega⟩, ⟨i₀, hi₀⟩⟩)
    (hi₁ : i₁ < (D.sliceAt (k.1 + 1)).length)
    (h_end : ∀ w (hw : w < (D.sliceAt k.1).length), (D.sliceAt k.1)[w] = .right →
      w ≠ pos → w ≠ pos + 1 →
      w = i_end → seifertPerm D ⟨⟨k.1, by omega⟩, ⟨w, hw⟩⟩ = ⟨⟨k.1 + 1, by omega⟩, ⟨i₁, hi₁⟩⟩)
    (hw_eq : (if ρ[i₀]?.getD 0 = pos ∨ ρ[i₀]?.getD 0 = pos + 1 then
        ρ[if ρ[i₀]?.getD 0 = pos then pos + 1 else pos]?.getD 0 else ρ[i₀]?.getD 0) = i_end) :
    ∃ t : ℕ, 0 < t ∧
      (seifertPerm D ^ t) ⟨⟨k.1 + 1, by omega⟩, ⟨j, hj⟩⟩ = ⟨⟨k.1 + 1, by omega⟩, ⟨i₁, hi₁⟩⟩ ∧
      ∀ s, 0 < s → s < t →
        portEventIdx D ((seifertPerm D ^ s) ⟨⟨k.1 + 1, by omega⟩, ⟨j, hj⟩⟩) < k.1 + 1 := by
  obtain ⟨hopp, _, hpath⟩ := hinv
  obtain ⟨_, hfn⟩ := (slicePairing_def (D.sliceAt k.1).length ρ).mp hopp.toSlicePairing
  obtain ⟨hρ₁_lt, _, t₁, ht₁pos, hpow₁, hinter₁⟩ := hpath i₀ hi₀ hdi₀
  set u := ρ[i₀]?.getD 0
  have hinv_pair : ∀ x < (D.sliceAt k.1).length,
      ρ[x]?.getD 0 < (D.sliceAt k.1).length ∧ ρ[x]?.getD 0 ≠ x ∧
      ρ[ρ[x]?.getD 0]?.getD 0 = x := fun x hx ↦ by
    obtain ⟨y, hy, hyn, hne_y, hyx⟩ := hfn x hx
    have ey : ρ[x]?.getD 0 = y := by rw [hy, Option.getD_some]
    refine ⟨ey ▸ hyn, ey ▸ hne_y, ?_⟩; rw [ey, hyx, Option.getD_some]
  have hdu : (D.sliceAt k.1)[u]'hρ₁_lt = .right := by
    obtain ⟨_, heq⟩ := hopp.opp hi₀; rw [heq, hdi₀]; rfl
  by_cases hup : u = pos ∨ u = pos + 1
  · let uF := if u = pos then pos + 1 else pos
    have huF_lt : uF < (D.sliceAt k.1).length := by dsimp [uF]; split_ifs <;> omega
    have hduF : (D.sliceAt k.1)[uF]'huF_lt = .left := by
      have hdu_eq : ∀ {x} (hx : x < (D.sliceAt k.1).length), u = x →
          (D.sliceAt k.1)[x] = .right := fun {x} hx e ↦ by subst e; exact hdu
      cases h0 : (D.sliceAt k.1)[pos]'(Nat.lt_of_succ_lt hl) <;>
        cases h1 : (D.sliceAt k.1)[pos + 1]'hl
      · exact absurd (h0.trans h1.symm) hne
      · rcases hup with hu_eq | hu_eq
        · dsimp [uF]; simp only [hu_eq, ↓reduceIte]; exact h1
        · exact absurd ((hdu_eq hl hu_eq).symm.trans h1) (by decide)
      · rcases hup with hu_eq | hu_eq
        · exact absurd ((hdu_eq (Nat.lt_of_succ_lt hl) hu_eq).symm.trans h0) (by decide)
        · dsimp [uF]; simp only [show u ≠ pos by omega, ↓reduceIte]; exact h0
      · exact absurd (h0.trans h1.symm) hne
    obtain ⟨_, hstep_turn⟩ := hturn u hρ₁_lt hdu hup
    obtain ⟨hρ₂_lt, _, t₂, ht₂pos, hpow₂, hinter₂⟩ := hpath uF huF_lt hduF
    set w := ρ[uF]?.getD 0
    have hdw : (D.sliceAt k.1)[w]'hρ₂_lt = .right := by
      obtain ⟨_, heq⟩ := hopp.opp huF_lt; rw [heq, hduF]; rfl
    have hw_ne : w ≠ pos ∧ w ≠ pos + 1 := by
      have hw_nuF : w ≠ uF := (hinv_pair uF huF_lt).2.1
      have hw_nu : w ≠ u := fun h ↦ by
        have hui : uF = i₀ := (hinv_pair uF huF_lt).2.2.symm.trans
          ((congrArg (fun z ↦ ρ[z]?.getD 0) h).trans (hinv_pair i₀ hi₀).2.2)
        have h_eq_pt : (⟨⟨k.1, by omega⟩, ⟨if u = pos then pos + 1 else pos, huF_lt⟩⟩ :
            SlicePoint D) = ⟨⟨k.1, by omega⟩, ⟨i₀, hi₀⟩⟩ := slicePoint_ext rfl hui
        have hsp := (seifertPerm D).injective (hstep_turn.trans (h_eq_pt.trans hstep1.symm))
        have := congrArg (fun x : SlicePoint D ↦ x.1.1) hsp; dsimp only at this; omega
      rcases hup with hu_eq | hu_eq
      · exact ⟨fun h ↦ hw_nu (h.trans hu_eq.symm), fun h ↦ hw_nuF (h.trans (by simp [uF, hu_eq]))⟩
      · exact ⟨fun h ↦ hw_nuF (h.trans (by simp [uF, show u ≠ pos by omega])),
          fun h ↦ hw_nu (h.trans hu_eq.symm)⟩
    have hw_i₁ : w = i_end := by simpa [w, uF, u, hup] using hw_eq
    have hstep_w := h_end w hρ₂_lt hdw hw_ne.1 hw_ne.2 hw_i₁
    have hU : (seifertPerm D ^ (1 + t₁ + 1)) ⟨⟨k.1 + 1, by omega⟩, ⟨j, hj⟩⟩ =
        ⟨⟨k.1, by omega⟩, ⟨uF, huF_lt⟩⟩ := by
      rw [pow_add, pow_add, pow_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        hstep1, hpow₁, hstep_turn]
    refine ⟨1 + (t₂ + (1 + t₁ + 1)), by omega, ?_, fun s hs0 hslt ↦ ?_⟩
    · rw [pow_add, pow_one, Equiv.Perm.mul_apply, pow_add, Equiv.Perm.mul_apply,
        hU, hpow₂, hstep_w]
    · rcases Nat.eq_or_lt_of_le hs0 with rfl | hs_gt1
      · rw [pow_one, hstep1]; exact Nat.lt_succ_of_le (portEventIdx_le D _)
      · rcases Nat.lt_trichotomy s (t₁ + 1) with hs1 | rfl | hs1
        · rw [show s = (s - 1) + 1 by omega, pow_add, pow_one, Equiv.Perm.mul_apply, hstep1]
          exact Nat.lt_succ_of_lt (hinter₁ (s - 1) (by omega) (by omega))
        · rw [pow_add, pow_one, Equiv.Perm.mul_apply, hstep1, hpow₁]
          exact Nat.lt_succ_of_le (portEventIdx_le D _)
        · rcases Nat.eq_or_lt_of_le (by omega : 1 + t₁ + 1 ≤ s) with rfl | hs2
          · rw [hU]; exact Nat.lt_succ_of_le (portEventIdx_le D _)
          · rcases Nat.lt_or_eq_of_le (by omega : s ≤ t₂ + (1 + t₁ + 1)) with hs3 | rfl
            · rw [show s = (s - (1 + t₁ + 1)) + (1 + t₁ + 1) by omega, pow_add,
                Equiv.Perm.mul_apply, hU]
              exact Nat.lt_succ_of_lt (hinter₂ _ (by omega) (by omega))
            · rw [pow_add, Equiv.Perm.mul_apply, hU, hpow₂]
              exact Nat.lt_succ_of_le (portEventIdx_le D _)
  · obtain ⟨hu0, hu1⟩ := not_or.mp hup
    exact seifertSliceInv_step2_path ht₁pos hstep1 hpow₁
      (h_end u hρ₁_lt hdu hu0 hu1 (by simpa [u, hup] using hw_eq)) le_rfl le_rfl hinter₁

private theorem frontUpCuspCount_take_succ {D : LegendrianFrontDiagram} (k : Fin D.events.length) :
    ((frontUpCuspCountList (D.events.take (k.1 + 1)) : ℕ) : ZMod 2) =
      ((frontUpCuspCountList (D.events.take k.1) : ℕ) : ZMod 2) +
        match D.events[k.1] with
        | .leftCusp _ u | .rightCusp _ u => if u then (1 : ZMod 2) else 0
        | .crossing _ => 0 := by
  have htake : D.events.take (k.1 + 1) = D.events.take k.1 ++ [D.events[k.1]] :=
    List.take_add_one.trans (by simp [k.2])
  rw [htake, frontUpCuspCountList_append, Nat.cast_add]
  cases D.events[k.1] <;>
    simp [frontUpCuspCountList_cons_leftCusp, frontUpCuspCountList_cons_rightCusp,
      frontUpCuspCountList_cons_crossing]

private theorem pairingLeftCusp_getD {p j : ℕ} {ρ : List ℕ}
    (hp : p ≤ ρ.length) (hj : j < ρ.length + 2) :
    (pairingLeftCusp p ρ)[j]?.getD 0 =
      if j < p then shiftUp2 p (ρ[j]?.getD 0) else if j = p then p + 1
      else if j = p + 1 then p else shiftUp2 p (ρ[j - 2]?.getD 0) := by
  rw [getElem?_pairingLeftCusp p ρ hp j]
  split_ifs with h1 h2 h3
  · have hk : j < ρ.length := by omega
    rw [List.getElem?_eq_getElem hk, Option.map_some, Option.getD_some, Option.getD_some]
  · rfl
  · rfl
  · have hk : j - 2 < ρ.length := by omega
    rw [List.getElem?_eq_getElem hk, Option.map_some, Option.getD_some, Option.getD_some]

private theorem shiftUp2_unshift2 {p i : ℕ} (h1 : i ≠ p) (h2 : i ≠ p + 1) :
    shiftUp2 p (unshift2 p i) = i := by
  rw [shiftUp2_def, unshift2_def]; split_ifs <;> omega

private theorem unshift2_lt {p n i : ℕ} (hp : p + 1 < n) (hi : i < n) (h1 : i ≠ p)
    (h2 : i ≠ p + 1) : unshift2 p i < n - 2 := by
  rw [unshift2_def]; split_ifs <;> omega

private theorem pairingLeftCusp_getD_ite {p j : ℕ} {ρ : List ℕ}
    (hp : p ≤ ρ.length) (hj : j < ρ.length + 2) :
    (pairingLeftCusp p ρ)[j]?.getD 0 = if j = p then p + 1 else if j = p + 1 then p
      else shiftUp2 p (ρ[unshift2 p j]?.getD 0) := by
  rw [pairingLeftCusp_getD hp hj]
  by_cases hjp : j < p
  · simp [hjp, show j ≠ p by omega, show j ≠ p + 1 by omega]
  · by_cases hj0 : j = p
    · subst hj0; simp
    · by_cases hj1 : j = p + 1
      · subst hj1; simp
      · simp [hjp, hj0, hj1, unshift2_of_le (by omega : p ≤ j)]

private theorem seifertSliceInv_crossing {D : LegendrianFrontDiagram} (k : Fin D.events.length)
    {pos : ℕ} (he : D.events[k.1] = .crossing pos) {ρ : List ℕ} (hinv : SeifertSliceInv D k.1 ρ) :
    ∃ ρ' : List ℕ, SeifertSliceInv D (k.1 + 1) ρ' ∧
      ((closedSeifertOrbits D (k.1 + 1)).card : ZMod 2) +
        leftOutMod2 (D.sliceAt (k.1 + 1)) ρ' +
        ((frontUpCuspCountList (D.events.take (k.1 + 1)) : ℕ) : ZMod 2) =
      ((closedSeifertOrbits D k.1).card : ZMod 2) + leftOutMod2 (D.sliceAt k.1) ρ +
        ((frontUpCuspCountList (D.events.take k.1) : ℕ) : ZMod 2) := by
  have hs := he ▸ stepFrontSlice_sliceAt k.2; have hp := stepFrontSlice_crossing_props hs
  have hup_step := frontUpCuspCount_take_succ k; obtain ⟨hopp, hnc, hpath⟩ := hinv
  have hspec := seifertPerm_at_crossing he; dsimp only at hspec
  by_cases hsame : (D.sliceAt k.1)[pos]'(Nat.lt_of_succ_lt hp.1) = (D.sliceAt k.1)[pos + 1]'hp.1
  · simp only [hsame, ↓reduceIte] at hspec; obtain ⟨hfwd, hbak⟩ := hspec
    have hdeq : D.sliceAt (k.1 + 1) = D.sliceAt k.1 := List.ext_getElem hp.2.1 fun i hi _ ↦ by
      have hsw_lt : swapAdj pos i < (D.sliceAt k.1).length := by
        rw [swapAdj_def]; split_ifs <;> omega
      have := hp.2.2 (swapAdj pos i) hsw_lt (by simpa [swapAdj_swapAdj] using hi)
      simp only [swapAdj_swapAdj] at this; rw [this]; simp only [swapAdj_def]
      split_ifs with h0 h1 <;> [ (subst h0; exact hsame.symm); (subst h1; exact hsame); rfl]
    have hcl : closedSeifertOrbits D (k.1 + 1) = closedSeifertOrbits D k.1 :=
      closedOrbits_step_of_noTurn k fun i hi hdt ↦ by
        rw [hfwd i hi hdt]; simp [portEventIdx_eq, dirAtPoint_eq, hdeq, hdt]
    refine ⟨ρ, ⟨hdeq ▸ hopp, (isNoncrossingMatching_toPerm_iff _).mpr
      ((isNoncrossingMatching_toPerm_iff hopp.toSlicePairing).mp hnc), fun j hj hdf ↦ ?_⟩,
      by rw [hcl, hdeq, hup_step, he]; simp⟩
    have hdj : (D.sliceAt k.1)[j]'(hp.2.1 ▸ hj) = .left := by simpa [hdeq] using hdf
    obtain ⟨hρj, _, t, htpos, hpow, hinter⟩ := hpath j (hp.2.1 ▸ hj) hdj
    have hdt' : (D.sliceAt k.1)[ρ[j]?.getD 0]'hρj = .right := by
      obtain ⟨_, heq⟩ := hopp.opp (hp.2.1 ▸ hj); rw [heq, hdj]; rfl
    exact ⟨hdeq ▸ hρj, by omega, seifertSliceInv_step2_path htpos (hbak j hj hdf) hpow
      (hfwd _ hρj hdt') le_rfl le_rfl hinter⟩
  · split at hspec
    · rename_i h_if; exact absurd h_if hsame
    obtain ⟨hfwd, hbak⟩ := hspec
    let d_mid := (D.sliceAt k.1).take pos ++ (D.sliceAt k.1).drop (pos + 2)
    let u : Bool := decide ((D.sliceAt k.1)[pos]'(Nat.lt_of_succ_lt hp.1) = .right)
    have hpair_r : [(D.sliceAt k.1)[pos]'(Nat.lt_of_succ_lt hp.1),
        (D.sliceAt k.1)[pos + 1]'hp.1] = frontRightPair u := by
      dsimp only [u]
      cases h0 : (D.sliceAt k.1)[pos]'(Nat.lt_of_succ_lt hp.1) <;>
        cases h1 : (D.sliceAt k.1)[pos + 1]'hp.1 <;>
        first | exact absurd (h0.trans h1.symm) hsame | simp [frontRightPair_true]
    have hrc : stepFrontSlice (D.sliceAt k.1) (.rightCusp pos u) = some d_mid := by
      rw [stepFrontSlice_rightCusp, List.getElem?_eq_getElem (Nat.lt_of_succ_lt hp.1),
        List.getElem?_eq_getElem hp.1]; dsimp only
      simp only [hpair_r, ↓reduceIte]; rfl
    have hpair_l : [(D.sliceAt k.1)[pos + 1]'hp.1,
        (D.sliceAt k.1)[pos]'(Nat.lt_of_succ_lt hp.1)] = frontLeftPair u := by
      dsimp only [u]
      cases h0 : (D.sliceAt k.1)[pos]'(Nat.lt_of_succ_lt hp.1) <;>
        cases h1 : (D.sliceAt k.1)[pos + 1]'hp.1 <;>
        first | exact absurd (h0.trans h1.symm) hsame | simp [frontLeftPair_true]
    have hlc : stepFrontSlice d_mid (.leftCusp pos u) = some (D.sliceAt (k.1 + 1)) := by
      have hl0 : pos ≤ (D.sliceAt k.1).length := Nat.le_of_lt (Nat.lt_of_succ_lt hp.1)
      have hlt_mid : pos ≤ d_mid.length := by simp [d_mid, List.length_take_of_le hl0]
      have hstep_c := hs; rw [stepFrontSlice_crossing,
        List.getElem?_eq_getElem (Nat.lt_of_succ_lt hp.1), List.getElem?_eq_getElem hp.1] at hstep_c
      have hslice_eq : D.sliceAt (k.1 + 1) = (D.sliceAt k.1).take pos ++
          [(D.sliceAt k.1)[pos + 1]'hp.1, (D.sliceAt k.1)[pos]'(Nat.lt_of_succ_lt hp.1)] ++
          (D.sliceAt k.1).drop (pos + 2) := (Option.some.inj hstep_c).symm
      simp only [stepFrontSlice_leftCusp, hlt_mid, ↓reduceIte]; congr 1
      rw [hslice_eq, ← hpair_l]
      simp [d_mid, List.length_take_of_le hl0, List.append_assoc]
    obtain ⟨hoppM, hncM, hmodM⟩ := pairMerge_props hrc hopp hnc
    obtain ⟨hopp', hnc', hmodL⟩ := pairingLeftCusp_props hlc hoppM hncM
    let ρ' := pairingLeftCusp pos (pairMerge pos ρ)
    have hturn : ∀ x (hx : x < (D.sliceAt k.1).length), (D.sliceAt k.1)[x] = .right →
        x = pos ∨ x = pos + 1 → ∃ xF_lt : (if x = pos then pos + 1 else pos) <
          (D.sliceAt k.1).length, seifertPerm D ⟨⟨k.1, by omega⟩, ⟨x, hx⟩⟩ =
          ⟨⟨k.1, by omega⟩, ⟨if x = pos then pos + 1 else pos, xF_lt⟩⟩ := fun x hx hdx hup ↦ by
      have hsp := hfwd x hx hdx; rcases hup with rfl | rfl
      · simp only [↓reduceIte] at hsp ⊢; exact ⟨hp.1, hsp⟩
      · simp only [Nat.add_eq_left, Nat.one_ne_zero, ↓reduceIte] at hsp ⊢
        exact ⟨Nat.lt_of_succ_lt hp.1, hsp⟩
    have hcl := closedOrbits_step_of_turn k ⟨hopp, hnc, hpath⟩ hp.1 hsame hturn
      (fun i hi hdt hneT ↦ by
        have hsp := hfwd i hi hdt; have hi0 : i ≠ pos := fun h ↦ hneT (by subst h; simp [hdt])
        have hi1 : i ≠ pos + 1 := fun h ↦ hneT (by
          subst h; cases h0 : (D.sliceAt k.1)[pos]'(Nat.lt_of_succ_lt hp.1) <;>
            first | exact absurd (h0.trans hdt.symm) hsame | rfl)
        simp only [hi0, hi1, ↓reduceIte] at hsp; rw [hsp]
        have hdi' := hp.2.2 i hi
          (by simp only [swapAdj_def, hi0, hi1, ↓reduceIte]; exact hp.2.1 ▸ hi)
        simp only [swapAdj_def, hi0, hi1, ↓reduceIte, hdt] at hdi'
        simp [portEventIdx_eq, dirAtPoint_eq, hdi'])
    refine ⟨ρ', ⟨hopp', hnc', fun j hj hdf ↦ ?_⟩, ?_⟩
    · have hρj_lt := (hopp'.opp hj).1
      refine ⟨hρj_lt, by omega, ?_⟩
      have hlenM : (pairMerge pos ρ).length = d_mid.length :=
        ((slicePairing_def d_mid.length (pairMerge pos ρ)).mp hoppM.toSlicePairing).1
      have hpm_le : pos ≤ (pairMerge pos ρ).length := by
        rw [hlenM]; exact (stepFrontSlice_leftCusp_props hlc).1
      have hj_pm : j < (pairMerge pos ρ).length + 2 := by
        have := (stepFrontSlice_leftCusp_props hlc).2.1; omega
      have hρ₁ := pairingLeftCusp_getD_ite (j := j) hpm_le hj_pm
      by_cases h01 : j = pos ∨ j = pos + 1
      · have hb := hbak j hj hdf; simp only [h01, ↓reduceIte] at hb; obtain ⟨_, hsp_eq, _⟩ := hb
        refine ⟨1, Nat.one_pos, ?_, fun s hs0 hs1 ↦ by omega⟩
        rw [pow_one, hsp_eq]; refine slicePoint_ext rfl ?_
        dsimp only [ρ']; rw [hρ₁]; rcases h01 with rfl | rfl <;> simp
      · obtain ⟨hj0, hj1⟩ := not_or.mp h01
        have hstep1 := hbak j hj hdf; simp only [h01, ↓reduceIte] at hstep1
        have hdj : (D.sliceAt k.1)[j]'(hp.2.1 ▸ hj) = .left := by
          have := hp.2.2 j (hp.2.1 ▸ hj)
            (by simp only [swapAdj_def, hj0, hj1, ↓reduceIte]; exact hj)
          simp only [swapAdj_def, hj0, hj1, ↓reduceIte, hdf] at this; exact this.symm
        have hpm_lt : unshift2 pos j < (pairMerge pos ρ).length := by
          rw [hlenM, (stepFrontSlice_rightCusp_props hrc).2.2.2.1]
          exact unshift2_lt hp.1 (hp.2.1 ▸ hj) hj0 hj1
        have hρ_eq : unshift2 pos (if ρ[j]?.getD 0 = pos ∨ ρ[j]?.getD 0 = pos + 1 then
            ρ[if ρ[j]?.getD 0 = pos then pos + 1 else pos]?.getD 0 else ρ[j]?.getD 0) =
            (pairMerge pos ρ)[unshift2 pos j]?.getD 0 := by
          rw [List.getElem?_eq_getElem hpm_lt, Option.getD_some, pairMerge_getElem hpm_lt,
            shiftUp2_unshift2 hj0 hj1]
          by_cases h1 : ρ[j]?.getD 0 = pos
          · simp [h1]
          · by_cases h2 : ρ[j]?.getD 0 = pos + 1 <;> simp [h1, h2]
        have h_end : ∀ w (hw : w < (D.sliceAt k.1).length), (D.sliceAt k.1)[w] = .right →
            w ≠ pos → w ≠ pos + 1 → w = ρ'[j]?.getD 0 → seifertPerm D ⟨⟨k.1, by omega⟩,
              ⟨w, hw⟩⟩ = ⟨⟨k.1 + 1, by omega⟩, ⟨ρ'[j]?.getD 0, hρj_lt⟩⟩ :=
            fun w hw hdw hw0 hw1 hw_eq' ↦ by
          have hsp := hfwd w hw hdw; simp only [hw0, hw1, ↓reduceIte] at hsp
          rw [hsp]; exact slicePoint_ext rfl hw_eq'
        have hne_nxt := pairMerge_nxt_ne hopp hp.1 (hp.2.1 ▸ hj) hj0 hj1
        have hw_eq : (if ρ[j]?.getD 0 = pos ∨ ρ[j]?.getD 0 = pos + 1 then
            ρ[if ρ[j]?.getD 0 = pos then pos + 1 else pos]?.getD 0 else ρ[j]?.getD 0) =
            ρ'[j]?.getD 0 := by
          simp only [hj0, hj1, ↓reduceIte] at hρ₁
          rw [show ρ'[j]?.getD 0 = _ from hρ₁, ← hρ_eq, shiftUp2_unshift2 hne_nxt.1 hne_nxt.2]
        exact seifertSliceInv_turn_path ⟨hopp, hnc, hpath⟩ hp.1 hsame hturn hj (hp.2.1 ▸ hj) hdj
          hstep1 hρj_lt h_end hw_eq
    · rw [hcl, hmodL, hup_step, he, add_zero, show leftOutMod2 d_mid (pairMerge pos ρ) =
        leftOutMod2 (D.sliceAt k.1) ρ + (if ρ[pos]?.getD 0 = pos + 1 then (1 : ZMod 2) else 0) +
          (if u = true then (1 : ZMod 2) else 0) by rw [eq_add_of_sub_eq hmodM]; ring]
      simp only [Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      exact zmod2_cancel
        (x := (if ρ[pos]?.getD 0 = pos + 1 then 1 else 0) + (if u = true then 1 else 0)) (by ring)

private theorem seifertSliceInv_step {D : LegendrianFrontDiagram} (k : Fin D.events.length)
    {ρ : List ℕ} (hinv : SeifertSliceInv D k.1 ρ) :
    ∃ ρ' : List ℕ, SeifertSliceInv D (k.1 + 1) ρ' ∧
      ((closedSeifertOrbits D (k.1 + 1)).card : ZMod 2) +
        leftOutMod2 (D.sliceAt (k.1 + 1)) ρ' +
        ((frontUpCuspCountList (D.events.take (k.1 + 1)) : ℕ) : ZMod 2) =
      ((closedSeifertOrbits D k.1).card : ZMod 2) + leftOutMod2 (D.sliceAt k.1) ρ +
        ((frontUpCuspCountList (D.events.take k.1) : ℕ) : ZMod 2) := by
  have hs := stepFrontSlice_sliceAt k.2; have hup_step := frontUpCuspCount_take_succ k
  cases he : D.events[k.1] with
  | crossing pos => exact seifertSliceInv_crossing k he hinv
  | leftCusp pos u =>
    obtain ⟨hopp, hnc, hpath⟩ := hinv
    have hs' := he ▸ hs; obtain ⟨hopp', hnc', hmod⟩ := pairingLeftCusp_props hs' hopp hnc
    have q := stepFrontSlice_leftCusp_props hs'; obtain ⟨hfwd, hbak⟩ := seifertPerm_at_leftCusp he
    have hcl : closedSeifertOrbits D (k.1 + 1) = closedSeifertOrbits D k.1 :=
      closedOrbits_step_of_noTurn k fun i hi hdt ↦ by
        obtain ⟨hi', hsp⟩ := hfwd i hi hdt
        rw [hsp]; simp [portEventIdx_eq, dirAtPoint_eq, q.2.2.2.2 i hi hi' ▸ hdt]
    refine ⟨pairingLeftCusp pos ρ, ⟨hopp', hnc', fun j hj hdf ↦ ?_⟩, ?_⟩
    · have hρj_lt := (hopp'.opp hj).1
      refine ⟨hρj_lt, by omega, ?_⟩
      have hlen : ρ.length = (D.sliceAt k.1).length :=
        ((slicePairing_def (D.sliceAt k.1).length ρ).mp hopp.toSlicePairing).1
      have hj_pm : j < ρ.length + 2 := by omega
      have hρ₁ := pairingLeftCusp_getD_ite (j := j) (hlen ▸ q.1) hj_pm
      by_cases h01 : j = pos ∨ j = pos + 1
      · have hb := hbak j hj hdf; simp only [h01, ↓reduceIte] at hb; obtain ⟨_, hsp_eq, _⟩ := hb
        refine ⟨1, Nat.one_pos, ?_, fun s hs0 hs1 ↦ by omega⟩
        rw [pow_one, hsp_eq]; exact slicePoint_ext rfl (by rcases h01 with rfl | rfl <;> simp [hρ₁])
      · obtain ⟨hn0, hn1⟩ := not_or.mp h01
        have hb := hbak j hj hdf; simp only [h01, ↓reduceIte] at hb; obtain ⟨hj', hstep1⟩ := hb
        have hdj' : (D.sliceAt k.1)[unshift2 pos j]'hj' = .left := by
          have := q.2.2.2.2 _ hj' (by simpa [shiftUp2_unshift2 hn0 hn1] using hj)
          simpa [shiftUp2_unshift2 hn0 hn1, hdf] using this.symm
        obtain ⟨hρj', _, t, htpos, hpow, hinter⟩ := hpath (unshift2 pos j) hj' hdj'
        have hdt' : (D.sliceAt k.1)[ρ[unshift2 pos j]?.getD 0]'hρj' = .right := by
          obtain ⟨_, heq⟩ := hopp.opp hj'; rw [heq, hdj']; rfl
        obtain ⟨hsi', hstep2⟩ := hfwd _ hρj' hdt'
        obtain ⟨t', ht', heq', hinter'⟩ :=
          seifertSliceInv_step2_path htpos hstep1 hpow hstep2 le_rfl le_rfl hinter
        exact ⟨t', ht', heq'.trans (slicePoint_ext rfl (by
          simp only [hn0, hn1, ↓reduceIte] at hρ₁; exact hρ₁.symm)), hinter'⟩
    · rw [hcl, hmod, hup_step, he]
      exact zmod2_cancel (x := if u = true then 1 else 0) (by ring)
  | rightCusp pos u =>
    obtain ⟨hopp, hnc, hpath⟩ := hinv
    have hs' := he ▸ hs; obtain ⟨hopp', hnc', hmod⟩ := pairMerge_props hs' hopp hnc
    obtain ⟨hl, hp0_dir, hp1_dir, hlen', hdm⟩ := stepFrontSlice_rightCusp_props hs'
    obtain ⟨hfwd, hbak⟩ := seifertPerm_at_rightCusp he
    have hne : (D.sliceAt k.1)[pos]'(Nat.lt_of_succ_lt hl) ≠ (D.sliceAt k.1)[pos + 1]'hl := by
      rw [hp0_dir, hp1_dir]; cases u <;> simp
    have hturn : ∀ x (hx : x < (D.sliceAt k.1).length), (D.sliceAt k.1)[x] = .right →
        x = pos ∨ x = pos + 1 → ∃ xF_lt : (if x = pos then pos + 1 else pos) <
          (D.sliceAt k.1).length, seifertPerm D ⟨⟨k.1, by omega⟩, ⟨x, hx⟩⟩ =
          ⟨⟨k.1, by omega⟩, ⟨if x = pos then pos + 1 else pos, xF_lt⟩⟩ := fun x hx hdx hup ↦ by
      have hsp := hfwd x hx hdx; rcases hup with rfl | rfl
      · simp only [↓reduceIte]; exact ⟨hl, by simpa using hsp⟩
      · simp only [Nat.add_eq_left, Nat.one_ne_zero, ↓reduceIte]
        exact ⟨Nat.lt_of_succ_lt hl, by simpa [show pos + 1 ≠ pos by omega] using hsp⟩
    have hcl := closedOrbits_step_of_turn k ⟨hopp, hnc, hpath⟩ hl hne hturn
      (fun i hi hdt hneT ↦ by
        have hsp := hfwd i hi hdt; have hi0 : i ≠ pos := fun h ↦ hneT (by subst h; simp [hdt])
        have hi1 : i ≠ pos + 1 := fun h ↦ hneT (by
          subst h; cases h0 : (D.sliceAt k.1)[pos]'(Nat.lt_of_succ_lt hl) <;>
            first | exact absurd (h0.trans hdt.symm) hne | rfl)
        simp only [hi0, hi1, ↓reduceIte] at hsp; obtain ⟨hi', hsp'⟩ := hsp
        rw [hsp']; simp [portEventIdx_eq, dirAtPoint_eq, hdm i hi hi0 hi1 hi', hdt])
    refine ⟨pairMerge pos ρ, ⟨hopp', hnc', fun j hj hdf ↦ ?_⟩, ?_⟩
    · have hρj_lt := (hopp'.opp hj).1
      refine ⟨hρj_lt, by omega, ?_⟩
      obtain ⟨hj', hstep1⟩ := hbak j hj hdf
      have hsh_ne : shiftUp2 pos j ≠ pos ∧ shiftUp2 pos j ≠ pos + 1 :=
        by rw [shiftUp2_def]; split_ifs <;> omega
      have hdj' : (D.sliceAt k.1)[shiftUp2 pos j]'hj' = .left := by
        have h1 : FrontStrandDir.left = (D.sliceAt k.1)[shiftUp2 pos j]'hj' := by
          simpa [unshift2_shiftUp2, hdf] using
            hdm (shiftUp2 pos j) hj' hsh_ne.1 hsh_ne.2 (by simpa [unshift2_shiftUp2] using hj)
        exact h1.symm
      have h_end : ∀ w (hw : w < (D.sliceAt k.1).length), (D.sliceAt k.1)[w] = .right →
          w ≠ pos → w ≠ pos + 1 → w = shiftUp2 pos ((pairMerge pos ρ)[j]?.getD 0) →
          seifertPerm D ⟨⟨k.1, by omega⟩, ⟨w, hw⟩⟩ = ⟨⟨k.1 + 1, by omega⟩,
            ⟨(pairMerge pos ρ)[j]?.getD 0, hρj_lt⟩⟩ := fun w hw hdw hw0 hw1 hw_eq ↦ by
        have hsp := hfwd w hw hdw; simp only [hw0, hw1, ↓reduceIte] at hsp
        obtain ⟨hw', hsp'⟩ := hsp; rw [hsp']; exact slicePoint_ext rfl (by
          simp [hw_eq, unshift2_shiftUp2])
      have hne_nxt := pairMerge_nxt_ne hopp hl hj' hsh_ne.1 hsh_ne.2
      have hlen'₁ : (pairMerge pos ρ).length = (D.sliceAt (k.1 + 1)).length :=
        ((slicePairing_def (D.sliceAt (k.1 + 1)).length (pairMerge pos ρ)).mp
          hopp'.toSlicePairing).1
      have hpm_getD : unshift2 pos (if ρ[shiftUp2 pos j]?.getD 0 = pos ∨
          ρ[shiftUp2 pos j]?.getD 0 = pos + 1 then
          ρ[if ρ[shiftUp2 pos j]?.getD 0 = pos then pos + 1 else pos]?.getD 0
          else ρ[shiftUp2 pos j]?.getD 0) = (pairMerge pos ρ)[j]?.getD 0 := by
        have hj_pm : j < (pairMerge pos ρ).length := by omega
        rw [List.getElem?_eq_getElem hj_pm, Option.getD_some, pairMerge_getElem hj_pm]
        by_cases h1 : ρ[shiftUp2 pos j]?.getD 0 = pos
        · simp [h1]
        · by_cases h2 : ρ[shiftUp2 pos j]?.getD 0 = pos + 1 <;> simp [h1, h2]
      exact seifertSliceInv_turn_path ⟨hopp, hnc, hpath⟩ hl hne hturn hj hj' hdj' hstep1 hρj_lt
        h_end (by rw [← hpm_getD, shiftUp2_unshift2 hne_nxt.1 hne_nxt.2])
    · rw [hcl, hup_step, he, eq_add_of_sub_eq hmod]
      simp only [Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      exact zmod2_cancel
        (x := (if ρ[pos]?.getD 0 = pos + 1 then 1 else 0) + (if u = true then 1 else 0)) (by ring)

/-- Modulo `2`, the orbit count of `seifertPerm D` equals `frontUpCuspCount D`. -/
theorem orbitCount_seifertPerm_modEq_upwardCuspCount (D : LegendrianFrontDiagram) :
    (TauCeti.orbitCount (seifertPerm D) : ℤ) ≡ (frontUpCuspCount D : ℤ) [ZMOD 2] := by
  classical
  have hinv : ∀ k ≤ D.events.length, ∃ ρ : List ℕ, SeifertSliceInv D k ρ ∧
      ((closedSeifertOrbits D k).card : ZMod 2) + leftOutMod2 (D.sliceAt k) ρ +
        ((frontUpCuspCountList (D.events.take k) : ℕ) : ZMod 2) = 0 := fun k hk ↦ by
    induction k with
    | zero =>
      have hz : D.sliceAt 0 = [] := sliceAt_zero D
      have hopp0 : IsOppDirPairing (D.sliceAt 0) [] := hz ▸ isOppDirPairing_nil
      refine ⟨[], ⟨hopp0, (isNoncrossingMatching_toPerm_iff hopp0.toSlicePairing).mpr
        fun _ _ hi _ ↦ absurd hi (by simp), fun _ hi ↦ absurd (hz ▸ hi) (by simp)⟩, ?_⟩
      have h0 : closedSeifertOrbits D 0 = ∅ := Finset.filter_eq_empty_iff.mpr fun q _ ↦
        Quotient.inductionOn q fun v ↦ by push Not; exact ⟨v, rfl, Nat.zero_le _⟩
      rw [h0, sliceAt_zero, leftOutMod2_of_nil]; simp
    | succ k ih =>
      obtain ⟨ρ, hinv_k, hsum_k⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨ρ', hinv', heq⟩ := seifertSliceInv_step ⟨k, hk⟩ hinv_k
      exact ⟨ρ', hinv', heq.trans hsum_k⟩
  obtain ⟨ρ, _, hfin⟩ := hinv D.events.length le_rfl
  have hcl : closedSeifertOrbits D D.events.length = Finset.univ :=
    Finset.filter_eq_self.mpr fun q _ v _ ↦ portEventIdx_lt D v
  have hcard : (closedSeifertOrbits D D.events.length).card =
      TauCeti.orbitCount (seifertPerm D) :=
    by rw [hcl, Finset.card_univ, TauCeti.orbitCount_def, Nat.card_eq_fintype_card]
  have hlo : leftOutMod2 (D.sliceAt D.events.length) ρ = 0 := by
    rw [sliceAt_length, leftOutMod2_of_nil]
  have hup : frontUpCuspCountList (D.events.take D.events.length) = frontUpCuspCount D :=
    by rw [List.take_length, frontUpCuspCount_def]
  rw [hcard, hlo, hup, add_zero] at hfin
  refine Int.natCast_modEq_iff.mpr ((ZMod.natCast_eq_natCast_iff _ _ 2).mp (sub_eq_zero.mp ?_))
  calc ((TauCeti.orbitCount (seifertPerm D) : ZMod 2) - (frontUpCuspCount D : ZMod 2))
      = ((TauCeti.orbitCount (seifertPerm D) : ZMod 2) + (frontUpCuspCount D : ZMod 2)) -
          2 * (frontUpCuspCount D : ZMod 2) := by ring
    _ = 0 := by rw [hfin, show (2 : ZMod 2) = 0 from rfl]; simp

/-! ### Component Count, Seifert Circle Count, and Legendrian Parity -/

private def ArcInv (s : List FrontStrandDir) (arcs : List (ℕ × ℕ)) : Prop :=
  (∀ p ∈ arcs, p.1 < s.length ∧ p.2 < s.length ∧ s[p.1]? = some .right ∧
    s[p.2]? = some .left) ∧
  (arcs.map Prod.fst).Nodup ∧ (arcs.map Prod.snd).Nodup ∧
  (∀ i < s.length, (s[i]? = some .right → ∃ l, (i, l) ∈ arcs) ∧
    (s[i]? = some .left → ∃ r, (r, i) ∈ arcs))

private theorem arcInv_nil : ArcInv [] [] :=
  ⟨fun _ h ↦ (by cases h), List.nodup_nil, List.nodup_nil,
    fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩

private theorem arcInv_ne {s : List FrontStrandDir} {arcs : List (ℕ × ℕ)} (hinv : ArcInv s arcs)
    {p : ℕ × ℕ} (hp : p ∈ arcs) : p.1 ≠ p.2 := fun he ↦ by
  obtain ⟨_, _, hr, hl⟩ := hinv.1 p hp; rw [he] at hr; rw [hr] at hl; cases hl

private theorem arcInv_all_ne {s : List FrontStrandDir} {arcs : List (ℕ × ℕ)}
    (hinv : ArcInv s arcs) {p q : ℕ × ℕ} (hp : p ∈ arcs) (hq : q ∈ arcs) (hpq : p ≠ q) :
    p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2 := by
  have hrp := (hinv.1 p hp).2.2.1; have hlp := (hinv.1 p hp).2.2.2
  have hrq := (hinv.1 q hq).2.2.1; have hlq := (hinv.1 q hq).2.2.2
  have hnd_eq : ∀ {f : ℕ × ℕ → ℕ}, (arcs.map f).Nodup → f p = f q → p = q := fun hnd he ↦ by
    rcases List.getElem_of_mem hp with ⟨i, hi, rfl⟩
    rcases List.getElem_of_mem hq with ⟨j, hj, rfl⟩
    have hij := Fin.mk.inj ((List.nodup_iff_injective_getElem (l := arcs.map _)).mp hnd
      (a₁ := ⟨i, by simp [hi]⟩) (a₂ := ⟨j, by simp [hj]⟩) (by simp [he])); subst hij; rfl
  exact ⟨fun e ↦ hpq (hnd_eq hinv.2.1 e), fun e ↦ (by rw [e] at hrp; rw [hlq] at hrp; cases hrp),
    fun e ↦ (by rw [e] at hlp; rw [hrq] at hlp; cases hlp), fun e ↦ hpq (hnd_eq hinv.2.2.1 e)⟩

private def arcsLeftCount (arcs : List (ℕ × ℕ)) : ℕ :=
  arcs.countP fun p ↦ decide (p.2 < p.1)

private def chordsCross (p q : ℕ × ℕ) : Bool :=
  let a := min p.1 p.2; let b := max p.1 p.2
  let c := min q.1 q.2; let d := max q.1 q.2
  (decide (a < c) && decide (c < b) && decide (b < d)) ||
    (decide (c < a) && decide (a < d) && decide (d < b))

private theorem chordsCross_symm (p q : ℕ × ℕ) : chordsCross p q = chordsCross q p :=
  by simp only [chordsCross, Bool.or_comm]

private theorem chordsCross_flip_fst (a b : ℕ) (q : ℕ × ℕ) :
    chordsCross (b, a) q = chordsCross (a, b) q :=
  by simp only [chordsCross, min_comm b a, max_comm b a]

private theorem chordsCross_flip_snd (p : ℕ × ℕ) (a b : ℕ) :
    chordsCross p (a, b) = chordsCross p (b, a) :=
  by simp only [chordsCross, min_comm a b, max_comm a b]

private def chordCrossingCount : List (ℕ × ℕ) → ℕ
  | [] => 0
  | p :: ps => ps.countP (chordsCross p) + chordCrossingCount ps

private def arcParity (arcs : List (ℕ × ℕ)) : ZMod 2 :=
  (arcsLeftCount arcs : ZMod 2) + (chordCrossingCount arcs : ZMod 2)

private theorem arcsLeftCount_perm {l₁ l₂ : List (ℕ × ℕ)} (h : l₁.Perm l₂) :
    arcsLeftCount l₁ = arcsLeftCount l₂ := h.countP_eq _

private theorem chordCrossingCount_perm {l₁ l₂ : List (ℕ × ℕ)} (h : l₁.Perm l₂) :
    chordCrossingCount l₁ = chordCrossingCount l₂ := by
  induction h with
  | nil => rfl
  | cons a hp ih => simp only [chordCrossingCount]; rw [hp.countP_eq _, ih]
  | swap a b l => simp only [chordCrossingCount, List.countP_cons, chordsCross_symm a b]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem arcParity_perm {l₁ l₂ : List (ℕ × ℕ)} (h : l₁.Perm l₂) :
    arcParity l₁ = arcParity l₂ := by
  simp [arcParity, arcsLeftCount_perm h, chordCrossingCount_perm h]

private theorem arcParity_map_strictMono (f : ℕ → ℕ) (arcs : List (ℕ × ℕ))
    (hf : ∀ p q, p ∈ arcs → q ∈ arcs → (p.1 < q.1 ↔ f p.1 < f q.1) ∧
      (p.1 < q.2 ↔ f p.1 < f q.2) ∧ (p.2 < q.1 ↔ f p.2 < f q.1) ∧
      (p.2 < q.2 ↔ f p.2 < f q.2)) :
    arcParity (arcs.map fun p ↦ (f p.1, f p.2)) = arcParity arcs := by
  have hl : arcsLeftCount (arcs.map fun p ↦ (f p.1, f p.2)) = arcsLeftCount arcs := by
    simp only [arcsLeftCount, List.countP_map]
    exact List.countP_congr fun p hp ↦ by simp only [Function.comp_def, (hf p p hp hp).2.2.1]
  have hc : ∀ l : List (ℕ × ℕ),
      (∀ x ∈ l, ∀ y ∈ l, (x.1 < y.1 ↔ f x.1 < f y.1) ∧ (x.1 < y.2 ↔ f x.1 < f y.2) ∧
        (x.2 < y.1 ↔ f x.2 < f y.1) ∧ (x.2 < y.2 ↔ f x.2 < f y.2)) →
      chordCrossingCount (l.map fun p ↦ (f p.1, f p.2)) = chordCrossingCount l := fun l ↦ by
    induction l with
    | nil => intro _; rfl
    | cons p ps ih =>
      intro hsub
      have htail : chordCrossingCount (ps.map fun p ↦ (f p.1, f p.2)) = chordCrossingCount ps :=
        ih fun x hx y hy ↦ hsub x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)
      simp only [List.map_cons, chordCrossingCount, List.countP_map, htail]; congr 1
      apply List.countP_congr; intro q hq
      have hpq := hsub p List.mem_cons_self q (List.mem_cons_of_mem _ hq)
      have hqp := hsub q (List.mem_cons_of_mem _ hq) p List.mem_cons_self
      have hpp := hsub p List.mem_cons_self p List.mem_cons_self
      have hqq := hsub q (List.mem_cons_of_mem _ hq) q (List.mem_cons_of_mem _ hq)
      dsimp only [Function.comp_def, chordsCross]
      have hp_le : p.1 ≤ p.2 → f p.1 ≤ f p.2 := fun h ↦
        not_lt.mp fun hf ↦ not_le.mpr (hpp.2.2.1.mpr hf) h
      have hq_le : q.1 ≤ q.2 → f q.1 ≤ f q.2 := fun h ↦
        not_lt.mp fun hf ↦ not_le.mpr (hqq.2.2.1.mpr hf) h
      rcases le_or_gt p.1 p.2 with hp12 | hp21 <;> rcases le_or_gt q.1 q.2 with hq12 | hq21
      · simp [min_eq_left hp12, max_eq_right hp12, min_eq_left hq12, max_eq_right hq12,
          min_eq_left (hp_le hp12), max_eq_right (hp_le hp12), min_eq_left (hq_le hq12),
          max_eq_right (hq_le hq12), hpq, hqp]
      · have hfq : f q.2 < f q.1 := hqq.2.2.1.mp hq21
        simp [min_eq_left hp12, max_eq_right hp12, min_eq_right hq21.le, max_eq_left hq21.le,
          min_eq_left (hp_le hp12), max_eq_right (hp_le hp12), min_eq_right hfq.le,
          max_eq_left hfq.le, hpq, hqp]
      · have hfp : f p.2 < f p.1 := hpp.2.2.1.mp hp21
        simp [min_eq_right hp21.le, max_eq_left hp21.le, min_eq_left hq12, max_eq_right hq12,
          min_eq_right hfp.le, max_eq_left hfp.le, min_eq_left (hq_le hq12),
          max_eq_right (hq_le hq12), hpq, hqp]
      · have hfp := hpp.2.2.1.mp hp21; have hfq := hqq.2.2.1.mp hq21
        simp [min_eq_right hp21.le, max_eq_left hp21.le, min_eq_right hq21.le, max_eq_left hq21.le,
          min_eq_right hfp.le, max_eq_left hfp.le, min_eq_right hfq.le, max_eq_left hfq.le,
          hpq, hqp]
  simp only [arcParity, hl, hc arcs fun x hx y hy ↦ hf x y hx hy]

private theorem chordsCross_eq_xor {a b c d : ℕ} (_hab : a ≠ b) (_hcd : c ≠ d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    chordsCross (a, b) (c, d) =
      xor (decide (min a b < c ∧ c < max a b)) (decide (min a b < d ∧ d < max a b)) := by
  dsimp only [chordsCross]; rcases le_or_gt c d with hcd_le | hcd_gt <;>
    [simp only [min_eq_left hcd_le, max_eq_right hcd_le];
     simp only [min_eq_right hcd_gt.le, max_eq_left hcd_gt.le]] <;>
    cases hc : decide (min a b < c ∧ c < max a b) <;>
    cases hd : decide (min a b < d ∧ d < max a b) <;> simp_all <;> omega

private theorem swapAdj_lt_iff {pos x y : ℕ} (hy1 : y ≠ pos) (hy2 : y ≠ pos + 1) :
    (swapAdj pos x < y ↔ x < y) ∧ (y < swapAdj pos x ↔ y < x) := by
  rw [swapAdj_def]; split_ifs <;>
    exact ⟨by constructor <;> intro <;> omega, by constructor <;> intro <;> omega⟩

private theorem chordsCross_swap_other {pos : ℕ} {a b r₁ r₂ : ℕ}
    (h1 : r₁ ≠ pos) (h2 : r₁ ≠ pos + 1) (h3 : r₂ ≠ pos) (h4 : r₂ ≠ pos + 1) :
    chordsCross (swapAdj pos a, swapAdj pos b) (r₁, r₂) = chordsCross (a, b) (r₁, r₂) := by
  have hm1 : min r₁ r₂ ≠ pos ∧ min r₁ r₂ ≠ pos + 1 := by
    rcases min_choice r₁ r₂ with e | e <;> rw [e] <;> [exact ⟨h1, h2⟩; exact ⟨h3, h4⟩]
  have hm2 : max r₁ r₂ ≠ pos ∧ max r₁ r₂ ≠ pos + 1 := by
    rcases max_choice r₁ r₂ with e | e <;> rw [e] <;> [exact ⟨h1, h2⟩; exact ⟨h3, h4⟩]
  have hmm : ∀ w, w ≠ pos → w ≠ pos + 1 →
      (min (swapAdj pos a) (swapAdj pos b) < w ↔ min a b < w) ∧
      (w < min (swapAdj pos a) (swapAdj pos b) ↔ w < min a b) ∧
      (max (swapAdj pos a) (swapAdj pos b) < w ↔ max a b < w) ∧
      (w < max (swapAdj pos a) (swapAdj pos b) ↔ w < max a b) := fun w hw1 hw2 ↦ by
    simp only [min_lt_iff, lt_min_iff, max_lt_iff, lt_max_iff,
      (swapAdj_lt_iff hw1 hw2).1, (swapAdj_lt_iff hw1 hw2).2]
    exact ⟨trivial, trivial, trivial, trivial⟩
  have k1 := hmm (min r₁ r₂) hm1.1 hm1.2; have k2 := hmm (max r₁ r₂) hm2.1 hm2.2
  simp only [chordsCross, k1.1, k1.2.1, k1.2.2.2, k2.1, k2.2.2.1, k2.2.2.2]

private theorem chordsCross_swap_adj_pair {pos u v : ℕ}
    (hu0 : u ≠ pos) (hu1 : u ≠ pos + 1) (hv0 : v ≠ pos) (hv1 : v ≠ pos + 1) (huv : u ≠ v) :
    chordsCross (pos + 1, u) (pos, v) = !chordsCross (pos, u) (pos + 1, v) := by
  have hbool : ∀ a b : Bool, (a = true ↔ ¬b = true) → a = !b := by decide
  apply hbool
  simp only [chordsCross, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    min_lt_iff, lt_min_iff, max_lt_iff, lt_max_iff]
  omega

private theorem countP_xor_zmod {α : Type*} (l : List α) (f g h : α → Bool)
    (hx : ∀ x ∈ l, f x = xor (g x) (h x)) :
    (l.countP f : ZMod 2) = (l.countP g : ZMod 2) + (l.countP h : ZMod 2) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := hx a List.mem_cons_self
    have hl := ih fun x hxm ↦ hx x (List.mem_cons_of_mem _ hxm)
    simp only [List.countP_cons, Nat.cast_add, hl, ha]
    cases g a <;> cases h a
    · simp
    · simp [add_assoc]
    · simp [add_right_comm]
    · simp only [Bool.true_xor, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.cast_zero,
        Nat.cast_one]
      exact (zmod2_cancel (x := 1) (by ring)).symm

private theorem arcInv_map_of_spec {s' : List FrontStrandDir} (f : ℕ → ℕ) (L : List (ℕ × ℕ))
    (hs_ok : ∀ p ∈ L, f p.1 < s'.length ∧ f p.2 < s'.length ∧
      s'[f p.1]? = some .right ∧ s'[f p.2]? = some .left)
    (hnd1 : (L.map Prod.fst).Nodup) (hnd2 : (L.map Prod.snd).Nodup)
    (hinj : ∀ x y, (x ∈ L.map Prod.fst ∨ x ∈ L.map Prod.snd) →
      (y ∈ L.map Prod.fst ∨ y ∈ L.map Prod.snd) → f x = f y → x = y)
    (hcomp : ∀ i < s'.length, (s'[i]? = some .right → ∃ p ∈ L, f p.1 = i) ∧
      (s'[i]? = some .left → ∃ p ∈ L, f p.2 = i)) :
    ArcInv s' (L.map fun p ↦ (f p.1, f p.2)) := by
  refine ⟨fun p hp ↦ ?_, ?_, ?_, fun i hi ↦ ?_⟩
  · rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; exact hs_ok q hq
  · rw [List.map_map, show Prod.fst ∘ (fun p : ℕ × ℕ ↦ (f p.1, f p.2)) = f ∘ Prod.fst from rfl,
      ← List.map_map, List.nodup_map_iff_inj_on hnd1]
    exact fun x hx y hy hxy ↦ hinj x y (Or.inl hx) (Or.inl hy) hxy
  · rw [List.map_map, show Prod.snd ∘ (fun p : ℕ × ℕ ↦ (f p.1, f p.2)) = f ∘ Prod.snd from rfl,
      ← List.map_map, List.nodup_map_iff_inj_on hnd2]
    exact fun x hx y hy hxy ↦ hinj x y (Or.inr hx) (Or.inr hy) hxy
  · constructor <;> intro hdir
    · obtain ⟨p, hp, hfp⟩ := (hcomp i hi).1 hdir
      exact ⟨f p.2, List.mem_map.mpr ⟨p, hp, hfp ▸ rfl⟩⟩
    · obtain ⟨p, hp, hfp⟩ := (hcomp i hi).2 hdir
      exact ⟨f p.1, List.mem_map.mpr ⟨p, hp, hfp ▸ rfl⟩⟩

private theorem stepArcs_leftCusp_inv {s s' : List FrontStrandDir} {arcs : List (ℕ × ℕ)}
    {pos : ℕ} {u : Bool} (hs : stepFrontSlice s (.leftCusp pos u) = some s')
    (hinv : ArcInv s arcs) :
    ArcInv s' (stepArcs arcs (.leftCusp pos u)).2 ∧
      arcParity (stepArcs arcs (.leftCusp pos u)).2 = arcParity arcs + (if u then 1 else 0) := by
  have q := stepFrontSlice_leftCusp_props hs; rw [stepArcs_leftCusp]; dsimp only
  have hsh_lt : ∀ x y : ℕ, x < y ↔ shiftUp2 pos x < shiftUp2 pos y := fun x y ↦ by
    rw [shiftUp2_def, shiftUp2_def]; split_ifs <;> omega
  have hsh_ne : ∀ x : ℕ, shiftUp2 pos x ≠ pos ∧ shiftUp2 pos x ≠ pos + 1 := fun x ↦ by
    rw [shiftUp2_def]; split_ifs <;> omega
  have hsh_s : ∀ x < s.length, s'[shiftUp2 pos x]? = s[x]? := fun x hx ↦ by
    have hlt : shiftUp2 pos x < s'.length := by rw [q.2.1, shiftUp2_def]; split_ifs <;> omega
    rw [List.getElem?_eq_getElem hlt, List.getElem?_eq_getElem hx, q.2.2.2.2 x hx hlt]
  have hnd_inj : Function.Injective (shiftUp2 pos) := fun x y h ↦ by
    rw [shiftUp2_def, shiftUp2_def] at h; split_ifs at h <;> omega
  have hlt_sh : ∀ x, x < s.length → shiftUp2 pos x < s'.length := fun x hx ↦ by
    rw [q.2.1, shiftUp2_def]; split_ifs <;> omega
  refine ⟨⟨fun p hp ↦ ?_, ?_, ?_, fun i hi ↦ ?_⟩, ?_⟩
  · rcases List.mem_cons.mp hp with rfl | hp'
    · cases u <;> [simp only [Bool.false_eq_true, ↓reduceIte]; simp only [↓reduceIte]] <;>
        refine ⟨by omega, by omega, ?_, ?_⟩ <;> first
        | (rw [List.getElem?_eq_getElem (by omega : pos < s'.length), q.2.2.1 (by omega)]; simp)
        | (rw [List.getElem?_eq_getElem (by omega : pos + 1 < s'.length),
            q.2.2.2.1 (by omega)]; simp)
    · rcases List.mem_map.mp hp' with ⟨e, he, rfl⟩; obtain ⟨h1, h2, hr, hl⟩ := hinv.1 e he
      exact ⟨hlt_sh e.1 h1, hlt_sh e.2 h2, (hsh_s e.1 h1).trans hr, (hsh_s e.2 h2).trans hl⟩
  · rw [List.map_cons, List.nodup_cons]; refine ⟨fun hm ↦ ?_, ?_⟩
    · rcases List.mem_map.mp hm with ⟨p, hp, he⟩; rcases List.mem_map.mp hp with ⟨e, _, rfl⟩
      cases u <;> [simp only [Bool.false_eq_true, ↓reduceIte] at he; simp only [↓reduceIte] at he]
        <;> [exact (hsh_ne e.1).1 he; exact (hsh_ne e.1).2 he]
    · rw [List.map_map, show Prod.fst ∘ (fun p : ℕ × ℕ ↦ (shiftUp2 pos p.1, shiftUp2 pos p.2)) =
        shiftUp2 pos ∘ Prod.fst from rfl, ← List.map_map]; exact hinv.2.1.map hnd_inj
  · rw [List.map_cons, List.nodup_cons]; refine ⟨fun hm ↦ ?_, ?_⟩
    · rcases List.mem_map.mp hm with ⟨p, hp, he⟩; rcases List.mem_map.mp hp with ⟨e, _, rfl⟩
      cases u <;> [simp only [Bool.false_eq_true, ↓reduceIte] at he; simp only [↓reduceIte] at he]
        <;> [exact (hsh_ne e.2).2 he; exact (hsh_ne e.2).1 he]
    · rw [List.map_map, show Prod.snd ∘ (fun p : ℕ × ℕ ↦ (shiftUp2 pos p.1, shiftUp2 pos p.2)) =
        shiftUp2 pos ∘ Prod.snd from rfl, ← List.map_map]; exact hinv.2.2.1.map hnd_inj
  · by_cases hi0 : i = pos
    · subst hi0; rw [List.getElem?_eq_getElem hi, q.2.2.1 hi]; cases u <;> simp
    · by_cases hi1 : i = pos + 1
      · subst hi1; rw [List.getElem?_eq_getElem hi, q.2.2.2.1 hi]; cases u <;> simp
      · have hj : unshift2 pos i < s.length := by rw [unshift2_def]; split_ifs <;> omega
        rw [← shiftUp2_unshift2 hi0 hi1, hsh_s _ hj]; constructor <;> intro hdir
        · obtain ⟨l, hl⟩ := (hinv.2.2.2 _ hj).1 hdir
          exact ⟨shiftUp2 pos l, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, hl, rfl⟩)⟩
        · obtain ⟨r, hr⟩ := (hinv.2.2.2 _ hj).2 hdir
          exact ⟨shiftUp2 pos r, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, hr, rfl⟩)⟩
  · have hcc_pair : ((arcs.map fun p : ℕ × ℕ ↦ (shiftUp2 pos p.1, shiftUp2 pos p.2)).countP
        (chordsCross (if u then (pos + 1, pos) else (pos, pos + 1)))) = 0 := by
      rw [List.countP_eq_zero]; intro q hq; rcases List.mem_map.mp hq with ⟨e, _, rfl⟩
      have := hsh_ne e.1; have := hsh_ne e.2
      dsimp only [chordsCross]; cases u <;> simp <;> omega
    have hpar_sh : arcParity (arcs.map fun p : ℕ × ℕ ↦ (shiftUp2 pos p.1, shiftUp2 pos p.2)) =
        arcParity arcs := arcParity_map_strictMono (shiftUp2 pos) arcs fun _ _ _ _ ↦
      ⟨hsh_lt _ _, hsh_lt _ _, hsh_lt _ _, hsh_lt _ _⟩
    have ht1 : decide (pos < pos + 1) = true := decide_eq_true (Nat.lt_succ_self _)
    have hf1 : decide (pos + 1 < pos) = false := decide_eq_false (Nat.not_lt.mpr (Nat.le_succ _))
    dsimp only [arcParity, arcsLeftCount, chordCrossingCount] at hpar_sh ⊢
    rw [List.countP_cons, hcc_pair, zero_add, Nat.cast_add]
    cases u <;> simp only [Bool.false_eq_true, ↓reduceIte, ht1, hf1, Nat.cast_zero, Nat.cast_one,
      add_zero] <;> [rw [← hpar_sh]; rw [add_right_comm, ← hpar_sh]]

private theorem stepArcs_crossing_inv {s s' : List FrontStrandDir} {arcs : List (ℕ × ℕ)}
    {pos : ℕ} (hs : stepFrontSlice s (.crossing pos) = some s') (hinv : ArcInv s arcs) :
    ArcInv s' (stepArcs arcs (.crossing pos)).2 ∧
      arcParity (stepArcs arcs (.crossing pos)).2 = arcParity arcs + 1 := by
  have hp := stepFrontSlice_crossing_props hs; rw [stepArcs_crossing]; dsimp only
  have hsw_inj : Function.Injective (swapAdj pos) := fun x y h ↦ by
    simpa [swapAdj_swapAdj] using congrArg (swapAdj pos) h
  have hsw_s : ∀ x < s.length, s'[swapAdj pos x]? = s[x]? := fun x hx ↦ by
    have hlt : swapAdj pos x < s'.length := by rw [hp.2.1, swapAdj_def]; split_ifs <;> omega
    rw [List.getElem?_eq_getElem hlt, List.getElem?_eq_getElem hx, hp.2.2 x hx hlt]
  refine ⟨arcInv_map_of_spec (swapAdj pos) arcs (fun e he ↦ by
      obtain ⟨h1, h2, hr, hl⟩ := hinv.1 e he
      exact ⟨by rw [hp.2.1, swapAdj_def]; split_ifs <;> omega,
        by rw [hp.2.1, swapAdj_def]; split_ifs <;> omega, hsw_s _ h1 ▸ hr, hsw_s _ h2 ▸ hl⟩)
    hinv.2.1 hinv.2.2.1 (fun x y _ _ h ↦ hsw_inj h) (fun i hi ↦ by
      have hsi : swapAdj pos i < s.length := by rw [swapAdj_def]; split_ifs <;> omega
      have hsw : s'[i]? = s[swapAdj pos i]? := by
        have := hsw_s (swapAdj pos i) hsi; rwa [swapAdj_swapAdj] at this
      rw [hsw]; exact ⟨fun hdr ↦ by
        obtain ⟨l, hl⟩ := (hinv.2.2.2 _ hsi).1 hdr; exact ⟨_, hl, swapAdj_swapAdj _ _⟩,
        fun hdl ↦ by
        obtain ⟨r, hr⟩ := (hinv.2.2.2 _ hsi).2 hdl; exact ⟨_, hr, swapAdj_swapAdj _ _⟩⟩), ?_⟩
  have hmem_at : ∀ x < s.length, ∃ p ∈ arcs, p.1 = x ∨ p.2 = x := fun x hx ↦ by
    cases d : s[x]'hx with
    | right => obtain ⟨l, hl⟩ := (hinv.2.2.2 x hx).1 (by rw [List.getElem?_eq_getElem hx, d])
               exact ⟨_, hl, Or.inl rfl⟩
    | left => obtain ⟨r, hr⟩ := (hinv.2.2.2 x hx).2 (by rw [List.getElem?_eq_getElem hx, d])
              exact ⟨_, hr, Or.inr rfl⟩
  obtain ⟨p, hp_mem, hp_eq⟩ := hmem_at pos (Nat.lt_of_succ_lt hp.1)
  obtain ⟨q, hq_mem, hq_eq⟩ := hmem_at (pos + 1) hp.1
  have harcs_nd : arcs.Nodup := List.Nodup.of_map Prod.fst hinv.2.1
  let swapP : ℕ × ℕ → ℕ × ℕ := fun e ↦ (swapAdj pos e.1, swapAdj pos e.2)
  have hswx : ∀ a, a ≠ pos → a ≠ pos + 1 → swapAdj pos a = a := fun a h0 h1 ↦ by
    rw [swapAdj_def]; split_ifs <;> omega
  have hmap_rest : ∀ rest : List (ℕ × ℕ),
      (∀ r ∈ rest, r.1 ≠ pos ∧ r.1 ≠ pos + 1 ∧ r.2 ≠ pos ∧ r.2 ≠ pos + 1) →
      rest.map swapP = rest := fun rest hrest ↦ by
    induction rest with | nil => rfl | cons r rs ih =>
      have h1 := hrest r List.mem_cons_self
      simp [swapP, hswx r.1 h1.1 h1.2.1, hswx r.2 h1.2.2.1 h1.2.2.2,
        ih fun x hx ↦ hrest x (List.mem_cons_of_mem _ hx)]
  by_cases hpq : p = q
  · subst hpq; let rest := arcs.erase p
    have hperm : arcs.Perm (p :: rest) := List.perm_cons_erase hp_mem
    have hp_nmem : p ∉ rest := harcs_nd.not_mem_erase
    have hne_p : p.1 ≠ p.2 := arcInv_ne hinv hp_mem
    have hr_rest : ∀ r ∈ rest, r.1 ≠ pos ∧ r.1 ≠ pos + 1 ∧ r.2 ≠ pos ∧ r.2 ≠ pos + 1 := by
      intro r hr; have h4 := arcInv_all_ne hinv (List.mem_of_mem_erase hr) hp_mem
        (fun h ↦ hp_nmem (h ▸ hr))
      rcases hp_eq with h0 | h0 <;> rcases hq_eq with h1 | h1 <;> omega
    have hswap_p : swapP p = (p.2, p.1) := by
      dsimp only [swapP]; rcases hp_eq with h0 | h0 <;> rcases hq_eq with h1 | h1 <;>
        first | omega | rw [h0, h1, swapAdj_left, swapAdj_right]
    rw [arcParity_perm (hperm.map swapP), arcParity_perm hperm, List.map_cons,
      hmap_rest rest hr_rest, hswap_p]
    have hcc : rest.countP (chordsCross (p.2, p.1)) = rest.countP (chordsCross p) :=
      List.countP_congr fun r _ ↦ by rw [chordsCross_flip_fst p.1 p.2 r]
    simp only [arcParity, arcsLeftCount, chordCrossingCount, List.countP_cons, hcc, Nat.cast_add]
    rcases Nat.lt_or_gt_of_ne hne_p with hlt | hlt
    · simp only [decide_eq_true hlt, decide_eq_false (Nat.not_lt.mpr hlt.le), Bool.false_eq_true,
        ↓reduceIte, Nat.cast_zero, Nat.cast_one, add_zero]; ring
    · simp only [hlt, Nat.lt_asymm hlt, decide_true, decide_false]
      apply sub_eq_zero.mp; ring_nf; decide
  · let rest₀ := arcs.erase p; have hperm0 : arcs.Perm (p :: rest₀) := List.perm_cons_erase hp_mem
    have hp_nmem0 : p ∉ rest₀ := harcs_nd.not_mem_erase
    have hq_mem0 : q ∈ rest₀ := (List.mem_erase_of_ne (Ne.symm hpq)).mpr hq_mem
    let rest := rest₀.erase q
    have hperm : arcs.Perm (p :: q :: rest) := hperm0.trans ((List.perm_cons_erase hq_mem0).cons p)
    have hq_nmem : q ∉ rest := (harcs_nd.erase p).not_mem_erase
    have hp_nmem : p ∉ rest := fun h ↦ hp_nmem0 (List.mem_of_mem_erase h)
    have hall := arcInv_all_ne hinv hp_mem hq_mem hpq
    have hr_rest : ∀ r ∈ rest, r.1 ≠ pos ∧ r.1 ≠ pos + 1 ∧ r.2 ≠ pos ∧ r.2 ≠ pos + 1 := by
      intro r hr; have hr_mem := List.mem_of_mem_erase (List.mem_of_mem_erase hr)
      have h4p := arcInv_all_ne hinv hr_mem hp_mem (fun h ↦ hp_nmem (h ▸ hr))
      have h4q := arcInv_all_ne hinv hr_mem hq_mem (fun h ↦ hq_nmem (h ▸ hr))
      rcases hp_eq with h0 | h0 <;> rcases hq_eq with h1 | h1 <;> omega
    rw [arcParity_perm (hperm.map swapP), arcParity_perm hperm, List.map_cons, List.map_cons,
      hmap_rest rest hr_rest]
    have hl_p : decide ((swapP p).2 < (swapP p).1) = decide (p.2 < p.1) := by
      have hne_p : p.1 ≠ pos + 1 ∧ p.2 ≠ pos + 1 := by
        rcases hp_eq with h0 | h0 <;> rcases hq_eq with h1 | h1 <;> omega
      rw [decide_eq_decide]; dsimp only [swapP]; rw [swapAdj_def, swapAdj_def]
      split_ifs <;> constructor <;> intro <;> omega
    have hl_q : decide ((swapP q).2 < (swapP q).1) = decide (q.2 < q.1) := by
      have hne_q : q.1 ≠ pos ∧ q.2 ≠ pos := by
        rcases hp_eq with h0 | h0 <;> rcases hq_eq with h1 | h1 <;> omega
      rw [decide_eq_decide]; dsimp only [swapP]; rw [swapAdj_def, swapAdj_def]
      split_ifs <;> constructor <;> intro <;> omega
    have hc_sw : ∀ x : ℕ × ℕ, rest.countP (chordsCross (swapP x)) = rest.countP (chordsCross x) :=
      fun x ↦ List.countP_congr fun r hr ↦ by
        have h := hr_rest r hr; dsimp only [swapP]
        rw [show r = (r.1, r.2) from rfl, chordsCross_swap_other h.1 h.2.1 h.2.2.1 h.2.2.2]
    have hc_pq : chordsCross (swapP p) (swapP q) = !chordsCross p q := by
      have hnep := arcInv_ne hinv hp_mem; have hneq := arcInv_ne hinv hq_mem
      conv_rhs => rw [show p = (p.1, p.2) from rfl, show q = (q.1, q.2) from rfl]
      dsimp only [swapP]; rcases hp_eq with h0 | h0 <;> rcases hq_eq with h1 | h1
      · rw [h0, h1, swapAdj_left, swapAdj_right, hswx p.2 (by omega) (by omega), hswx q.2
          (by omega) (by omega)]
        exact chordsCross_swap_adj_pair (by omega) (by omega) (by omega) (by omega) hall.2.2.2
      · rw [h0, h1, swapAdj_left, swapAdj_right, hswx p.2 (by omega) (by omega), hswx q.1
          (by omega) (by omega), chordsCross_flip_snd _ q.1 pos,
          chordsCross_flip_snd _ q.1 (pos + 1)]
        exact chordsCross_swap_adj_pair (by omega) (by omega) (by omega) (by omega) hall.2.2.1
      · rw [h0, h1, swapAdj_left, swapAdj_right, hswx p.1 (by omega) (by omega), hswx q.2
          (by omega) (by omega), chordsCross_flip_fst (pos + 1) p.1, chordsCross_flip_fst pos p.1]
        exact chordsCross_swap_adj_pair (by omega) (by omega) (by omega) (by omega) hall.2.1
      · rw [h0, h1, swapAdj_left, swapAdj_right, hswx p.1 (by omega) (by omega), hswx q.1
          (by omega) (by omega), chordsCross_flip_fst (pos + 1) p.1,
          chordsCross_flip_snd _ q.1 pos, chordsCross_flip_fst pos p.1,
          chordsCross_flip_snd _ q.1 (pos + 1)]
        exact chordsCross_swap_adj_pair (by omega) (by omega) (by omega) (by omega) hall.1
    dsimp only [arcParity, arcsLeftCount, chordCrossingCount]
    simp only [List.countP_cons, hl_p, hl_q, hc_sw p, hc_sw q, hc_pq]
    cases chordsCross p q <;>
      [simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_zero];
       simp only [↓reduceIte, Nat.cast_add, Nat.cast_one]] <;>
      (apply sub_eq_zero.mp; ring_nf; decide)

private theorem rightCusp_splice_zmod {pos r l : ℕ} (u : Bool)
    (hrl : r ≠ l) (hr0 : r ≠ pos) (hr1 : r ≠ pos + 1) (hl0 : l ≠ pos) (hl1 : l ≠ pos + 1) :
    (if decide (l < r) then (1 : ZMod 2) else 0) +
      ((if decide (l < if u then pos else pos + 1) then 1 else 0) +
        (if decide ((if u then pos + 1 else pos) < r) then 1 else 0) +
        (if chordsCross (if u then pos else pos + 1, l) (r, if u then pos + 1 else pos)
          then 1 else 0)) + (if u then 1 else 0) = 0 := by
  cases u <;> [simp only [Bool.false_eq_true, ↓reduceIte]; simp only [↓reduceIte]] <;>
    simp only [chordsCross, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      min_lt_iff, lt_min_iff, max_lt_iff, lt_max_iff] <;>
    split_ifs <;> first | decide | omega

private theorem arcInv_unshift2_of_spec {s s' : List FrontStrandDir} {pos : ℕ} {u : Bool}
    (hs : stepFrontSlice s (.rightCusp pos u) = some s') (L : List (ℕ × ℕ))
    (h1 : ∀ p ∈ L, p.1 < s.length ∧ p.2 < s.length ∧ s[p.1]? = some .right ∧
      s[p.2]? = some .left)
    (h2 : ∀ p ∈ L, p.1 ≠ pos ∧ p.1 ≠ pos + 1 ∧ p.2 ≠ pos ∧ p.2 ≠ pos + 1)
    (hnd1 : (L.map Prod.fst).Nodup) (hnd2 : (L.map Prod.snd).Nodup)
    (hcomp : ∀ i < s.length, i ≠ pos → i ≠ pos + 1 →
      (s[i]? = some .right → ∃ l, (i, l) ∈ L) ∧ (s[i]? = some .left → ∃ r, (r, i) ∈ L)) :
    ArcInv s' (L.map fun p ↦ (unshift2 pos p.1, unshift2 pos p.2)) := by
  obtain ⟨hl, _, _, hlen', hdm⟩ := stepFrontSlice_rightCusp_props hs
  have hun_s : ∀ x < s.length, x ≠ pos → x ≠ pos + 1 →
      s'[unshift2 pos x]? = s[x]? := fun x hx h0 h1' ↦ by
    have hlt : unshift2 pos x < s'.length := hlen'.symm ▸ unshift2_lt hl hx h0 h1'
    rw [List.getElem?_eq_getElem hlt, List.getElem?_eq_getElem hx, hdm x hx h0 h1' hlt]
  refine arcInv_map_of_spec (unshift2 pos) L (fun q hq ↦ ?_) hnd1 hnd2 (fun x y hx hy hxy ↦ by
    have hxy_ne : ∀ z, (z ∈ L.map Prod.fst ∨ z ∈ L.map Prod.snd) → z ≠ pos ∧ z ≠ pos + 1 :=
      fun z hz ↦ by
        rcases hz with hm | hm <;> rcases List.mem_map.mp hm with ⟨p, hp, rfl⟩ <;>
          [exact ⟨(h2 p hp).1, (h2 p hp).2.1⟩; exact ⟨(h2 p hp).2.2.1, (h2 p hp).2.2.2⟩]
    have hx_ne := hxy_ne x hx; have hy_ne := hxy_ne y hy
    rw [unshift2_def, unshift2_def] at hxy; split_ifs at hxy <;> omega) (fun j hj ↦ by
    have hj' : shiftUp2 pos j < s.length := by
      rw [hlen'] at hj; rw [shiftUp2_def]; split_ifs <;> omega
    have hsh_ne : shiftUp2 pos j ≠ pos ∧ shiftUp2 pos j ≠ pos + 1 := by
      rw [shiftUp2_def]; split_ifs <;> omega
    have hsj : s'[j]? = s[shiftUp2 pos j]? := by
      have := hun_s (shiftUp2 pos j) hj' hsh_ne.1 hsh_ne.2; rwa [unshift2_shiftUp2] at this
    rw [hsj]; constructor <;> intro hdir
    · obtain ⟨l, hlq⟩ := (hcomp _ hj' hsh_ne.1 hsh_ne.2).1 hdir
      exact ⟨(shiftUp2 pos j, l), hlq, unshift2_shiftUp2 _ _⟩
    · obtain ⟨r, hrq⟩ := (hcomp _ hj' hsh_ne.1 hsh_ne.2).2 hdir
      exact ⟨(r, shiftUp2 pos j), hrq, unshift2_shiftUp2 _ _⟩)
  obtain ⟨ha, hb, hsr, hsl⟩ := h1 q hq; obtain ⟨h0a, h1a, h0b, h1b⟩ := h2 q hq
  exact ⟨hlen'.symm ▸ unshift2_lt hl ha h0a h1a, hlen'.symm ▸ unshift2_lt hl hb h0b h1b,
    (hun_s _ ha h0a h1a).trans hsr, (hun_s _ hb h0b h1b).trans hsl⟩

private theorem perm_cons_filter {α β : Type*} [DecidableEq β] (f : α → β) {l : List α} {a : α}
    (hnd : (l.map f).Nodup) (ha : a ∈ l) : l.Perm (a :: l.filter fun p ↦ f p != f a) := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.mp ha with rfl | hax
    · have hxs : xs.filter (fun p ↦ f p != f a) = xs :=
        List.filter_eq_self.mpr fun y hy ↦ bne_iff_ne.mpr fun he ↦ hnd.1 ⟨y, hy, he⟩
      rw [List.filter_cons_of_neg (by simp [bne_self_eq_false]), hxs]
    · have hne : f x ≠ f a := fun he ↦ hnd.1 ⟨a, hax, he.symm⟩
      simp only [List.filter_cons, bne_iff_ne.mpr hne, ↓reduceIte]
      exact ((ih hnd.2 hax).cons x).trans (List.Perm.swap a x _)

private theorem arcParity_filter_map_unshift2 {pos : ℕ} (L : List (ℕ × ℕ))
    (h : ∀ q ∈ L, q.1 ≠ pos ∧ q.1 ≠ pos + 1 ∧ q.2 ≠ pos ∧ q.2 ≠ pos + 1) :
    arcParity (L.map fun p ↦ (unshift2 pos p.1, unshift2 pos p.2)) = arcParity L := by
  refine arcParity_map_strictMono (unshift2 pos) L fun p q hp hq ↦ ?_
  have hp' := h p hp; have hq' := h q hq
  have hun : ∀ a b, a ≠ pos → a ≠ pos + 1 → b ≠ pos → b ≠ pos + 1 →
      (a < b ↔ unshift2 pos a < unshift2 pos b) := fun a b ha0 ha1 hb0 hb1 ↦ by
    rw [unshift2_def, unshift2_def]; split_ifs <;> omega
  exact ⟨hun _ _ hp'.1 hp'.2.1 hq'.1 hq'.2.1, hun _ _ hp'.1 hp'.2.1 hq'.2.2.1 hq'.2.2.2,
    hun _ _ hp'.2.2.1 hp'.2.2.2 hq'.1 hq'.2.1, hun _ _ hp'.2.2.1 hp'.2.2.2 hq'.2.2.1 hq'.2.2.2⟩

private theorem stepArcs_rightCusp_inv {s s' : List FrontStrandDir} {arcs : List (ℕ × ℕ)}
    {pos : ℕ} {u : Bool} (hs : stepFrontSlice s (.rightCusp pos u) = some s')
    (hinv : ArcInv s arcs) :
    ArcInv s' (stepArcs arcs (.rightCusp pos u)).2 ∧
      ((if (stepArcs arcs (.rightCusp pos u)).1 then (1 : ZMod 2) else 0) +
        arcParity (stepArcs arcs (.rightCusp pos u)).2 - arcParity arcs +
        (if u then 1 else 0) = 0) := by
  obtain ⟨hl, hp0_dir, hp1_dir, _, _⟩ := stepFrontSlice_rightCusp_props hs
  rw [stepArcs_rightCusp]; dsimp only
  let rPos := if u then pos else pos + 1; let lPos := if u then pos + 1 else pos
  have hrPos_lt : rPos < s.length := by dsimp [rPos]; split_ifs <;> omega
  have hlPos_lt : lPos < s.length := by dsimp [lPos]; split_ifs <;> omega
  have hs_rPos : s[rPos]? = some .right := by
    rw [List.getElem?_eq_getElem hrPos_lt]; dsimp [rPos]; cases u <;> simp [hp0_dir, hp1_dir]
  have hs_lPos : s[lPos]? = some .left := by
    rw [List.getElem?_eq_getElem hlPos_lt]; dsimp [lPos]; cases u <;> simp [hp0_dir, hp1_dir]
  obtain ⟨l₀, hl₀_mem⟩ := (hinv.2.2.2 rPos hrPos_lt).1 hs_rPos
  obtain ⟨r₀, hr₀_mem⟩ := (hinv.2.2.2 lPos hlPos_lt).2 hs_lPos
  obtain ⟨⟨a, l⟩, hfa⟩ := Option.isSome_iff_exists.mp
    ((List.find?_isSome (p := fun p : ℕ × ℕ ↦ p.1 == rPos)).mpr
      ⟨(rPos, l₀), hl₀_mem, beq_self_eq_true _⟩)
  obtain ⟨⟨r, b⟩, hfb⟩ := Option.isSome_iff_exists.mp
    ((List.find?_isSome (p := fun p : ℕ × ℕ ↦ p.2 == lPos)).mpr
      ⟨(r₀, lPos), hr₀_mem, beq_self_eq_true _⟩)
  obtain rfl : a = rPos := beq_iff_eq.mp (List.find?_some (p := fun p : ℕ × ℕ ↦ p.1 == rPos) hfa)
  obtain rfl : b = lPos := beq_iff_eq.mp (List.find?_some (p := fun p : ℕ × ℕ ↦ p.2 == lPos) hfb)
  have hfa' := hfa; have hfb' := hfb; dsimp only [rPos, lPos] at hfa' hfb'; simp only [hfa', hfb']
  have ha_mem : (rPos, l) ∈ arcs := List.mem_of_find?_eq_some hfa
  have hb_mem : (r, lPos) ∈ arcs := List.mem_of_find?_eq_some hfb
  by_cases hloop : l = lPos
  · subst hloop
    have hrr : r = rPos := (Prod.ext_iff.mp (by
      by_contra hne; exact (arcInv_all_ne hinv hb_mem ha_mem hne).2.2.2 rfl :
        (r, lPos) = (rPos, lPos))).1
    subst hrr; dsimp only [lPos]; simp only [beq_self_eq_true, ↓reduceIte]
    let rest := arcs.filter fun p ↦ p.1 != rPos
    have hrest_perm : arcs.Perm ((rPos, lPos) :: rest) := perm_cons_filter Prod.fst hinv.2.1 ha_mem
    have hnot_rest : (rPos, lPos) ∉ rest :=
      fun hm ↦ absurd rfl (bne_iff_ne.mp (List.mem_filter.mp hm).2)
    have hrest_ne : ∀ q ∈ rest, q.1 ≠ pos ∧ q.1 ≠ pos + 1 ∧ q.2 ≠ pos ∧ q.2 ≠ pos + 1 := by
      intro q hq
      have h4 := arcInv_all_ne hinv (List.mem_filter.mp hq).1 ha_mem (fun e ↦ hnot_rest (e ▸ hq))
      dsimp only [rPos, lPos] at h4; cases u <;> simp_all
    refine ⟨arcInv_unshift2_of_spec hs rest (fun q hq ↦ hinv.1 q (List.mem_filter.mp hq).1)
      hrest_ne ((hrest_perm.map Prod.fst).nodup_iff.mp hinv.2.1).of_cons
      ((hrest_perm.map Prod.snd).nodup_iff.mp hinv.2.2.1).of_cons (fun i hi h0 h1 ↦ ⟨fun hdr ↦ by
        obtain ⟨lq, hlq⟩ := (hinv.2.2.2 i hi).1 hdr
        exact ⟨lq, List.mem_filter.mpr ⟨hlq, bne_iff_ne.mpr fun he ↦ by
          dsimp only [rPos] at he; cases u <;> [exact h1 he; exact h0 he]⟩⟩, fun hdl ↦ by
        obtain ⟨rq, hrq⟩ := (hinv.2.2.2 i hi).2 hdl
        refine ⟨rq, List.mem_filter.mpr ⟨hrq, bne_iff_ne.mpr fun he ↦ by
          have h2 := (Prod.ext_iff.mp (by
            by_contra hne; exact (arcInv_all_ne hinv hrq ha_mem hne).1 he :
              (rq, i) = (rPos, lPos))).2
          dsimp only [lPos] at h2; cases u <;> [exact h0 h2; exact h1 h2]⟩⟩⟩), ?_⟩
    have hcc_zero : rest.countP (chordsCross (rPos, lPos)) = 0 := by
      rw [List.countP_eq_zero]; intro q hq; have := hrest_ne q hq
      dsimp only [chordsCross, rPos, lPos]; cases u <;> simp <;> omega
    rw [arcParity_filter_map_unshift2 rest hrest_ne, arcParity_perm hrest_perm]
    dsimp only [arcParity, arcsLeftCount, chordCrossingCount]
    rw [List.countP_cons, hcc_zero, zero_add, Nat.cast_add]
    cases u
    · simp only [rPos, lPos, Bool.false_eq_true, ↓reduceIte,
        decide_eq_true (Nat.lt_succ_self _), Nat.cast_one, add_zero]; ring
    · simp only [rPos, lPos, ↓reduceIte, decide_eq_false (Nat.not_lt.mpr (Nat.le_succ _))]
      apply sub_eq_zero.mp; ring_nf; decide
  · dsimp only [lPos] at hloop; simp only [beq_iff_eq, hloop, ↓reduceIte]
    have h4ab := arcInv_all_ne hinv ha_mem hb_mem (fun e ↦ hloop (Prod.ext_iff.mp e).2)
    have hne_rl : r ≠ l := fun e ↦ by
      have hsr := (hinv.1 (r, lPos) hb_mem).2.2.1
      rw [e, (hinv.1 (rPos, l) ha_mem).2.2.2] at hsr; cases hsr
    have hrl_pos : r ≠ pos ∧ r ≠ pos + 1 ∧ l ≠ pos ∧ l ≠ pos + 1 := by
      have hr_lPos := arcInv_ne hinv hb_mem; have hl_rPos := arcInv_ne hinv ha_mem
      dsimp only [rPos, lPos] at hr_lPos hl_rPos h4ab
      cases u <;> [simp only [Bool.false_eq_true, ↓reduceIte] at hr_lPos hl_rPos h4ab;
        simp only [↓reduceIte] at hr_lPos hl_rPos h4ab] <;> omega
    let rest := arcs.filter fun p ↦ p.1 != rPos && p.2 != lPos
    have hL'_perm : arcs.Perm ((rPos, l) :: arcs.filter fun p ↦ p.1 != rPos) :=
      perm_cons_filter Prod.fst hinv.2.1 ha_mem
    have hrest_perm : arcs.Perm ((rPos, l) :: (r, lPos) :: rest) := by
      refine hL'_perm.trans (List.Perm.cons (rPos, l) ?_)
      rw [show rest = (arcs.filter fun p ↦ p.1 != rPos).filter fun p ↦ p.2 != lPos by
        simp [rest, List.filter_filter, Bool.and_comm]]
      exact perm_cons_filter Prod.snd ((hL'_perm.map Prod.snd).nodup_iff.mp hinv.2.2.1).of_cons
        (List.mem_filter.mpr ⟨hb_mem, by simp [h4ab.1.symm]⟩)
    have hnot_a : (rPos, l) ∉ rest := fun h ↦ by have := (List.mem_filter.mp h).2; simp at this
    have hnot_b : (r, lPos) ∉ rest := fun h ↦ by have := (List.mem_filter.mp h).2; simp at this
    have hrest_rl : ∀ q ∈ rest, q.1 ≠ r ∧ q.1 ≠ l ∧ q.2 ≠ r ∧ q.2 ≠ l ∧
        q.1 ≠ rPos ∧ q.1 ≠ lPos ∧ q.2 ≠ rPos ∧ q.2 ≠ lPos := fun q hq ↦ by
      have hqm := (List.mem_filter.mp hq).1; have h4a := arcInv_all_ne hinv hqm ha_mem
        (fun e ↦ hnot_a (e ▸ hq)); have h4b := arcInv_all_ne hinv hqm hb_mem
        (fun e ↦ hnot_b (e ▸ hq))
      exact ⟨h4b.1, h4a.2.1, h4b.2.2.1, h4a.2.2.2, h4a.1, h4b.2.1, h4a.2.2.1, h4b.2.2.2⟩
    have hrest_ne : ∀ q ∈ rest, q.1 ≠ pos ∧ q.1 ≠ pos + 1 ∧ q.2 ≠ pos ∧ q.2 ≠ pos + 1 :=
      fun q hq ↦ by have h := hrest_rl q hq; dsimp only [rPos, lPos] at h; cases u <;> simp_all
    have hnew_ne : ∀ p ∈ (r, l) :: rest, p.1 ≠ pos ∧ p.1 ≠ pos + 1 ∧ p.2 ≠ pos ∧ p.2 ≠ pos + 1 :=
      fun p hp ↦ (List.mem_cons.mp hp).elim (fun e ↦ e ▸ hrl_pos) (hrest_ne p)
    refine ⟨arcInv_unshift2_of_spec hs ((r, l) :: rest) (fun p hp ↦ (List.mem_cons.mp hp).elim
      (fun e ↦ e ▸ ⟨(hinv.1 _ hb_mem).1, (hinv.1 _ ha_mem).2.1,
        (hinv.1 _ hb_mem).2.2.1, (hinv.1 _ ha_mem).2.2.2⟩)
      (fun hqr ↦ hinv.1 p (List.mem_filter.mp hqr).1)) hnew_ne
      (by rw [List.map_cons, List.nodup_cons]
          refine ⟨fun hm ↦ ?_, ((hrest_perm.map Prod.fst).nodup_iff.mp hinv.2.1).of_cons.of_cons⟩
          rcases List.mem_map.mp hm with ⟨q, hq, hqr⟩; exact (hrest_rl q hq).1 hqr)
      (by rw [List.map_cons, List.nodup_cons]
          refine ⟨fun hm ↦ ?_, ((hrest_perm.map Prod.snd).nodup_iff.mp hinv.2.2.1).of_cons.of_cons⟩
          rcases List.mem_map.mp hm with ⟨q, hq, hql⟩; exact (hrest_rl q hq).2.2.2.1 hql)
      (fun i hi h0 h1 ↦ ⟨fun hdr ↦ by
        obtain ⟨lq, hlq⟩ := (hinv.2.2.2 i hi).1 hdr; by_cases hir : i = r
        · subst hir; exact ⟨l, List.mem_cons_self⟩
        · have hne2 : lq ≠ lPos := fun e ↦ hir (Prod.ext_iff.mp (by
            by_contra hne; exact (arcInv_all_ne hinv hlq hb_mem hne).2.2.2 e : (i, lq) = _)).1
          have hne1 : i ≠ rPos := fun e ↦ by
            dsimp only [rPos] at e; cases u <;> [exact h1 e; exact h0 e]
          exact ⟨lq, List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hlq, by simp [hne1, hne2]⟩)⟩,
        fun hdl ↦ by
        obtain ⟨rq, hrq⟩ := (hinv.2.2.2 i hi).2 hdl; by_cases hil : i = l
        · subst hil; exact ⟨r, List.mem_cons_self⟩
        · have hne1 : rq ≠ rPos := fun e ↦ hil (Prod.ext_iff.mp (by
            by_contra hne; exact (arcInv_all_ne hinv hrq ha_mem hne).1 e : (rq, i) = _)).2
          have hne2 : i ≠ lPos := fun e ↦ by
            dsimp only [lPos] at e; cases u <;> [exact h0 e; exact h1 e]
          exact ⟨rq, List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hrq, by simp [hne1, hne2]⟩)⟩⟩),
      ?_⟩
    rw [arcParity_filter_map_unshift2 ((r, l) :: rest) hnew_ne, arcParity_perm hrest_perm]
    have hxor : ∀ q ∈ rest, chordsCross (r, l) q =
        xor (chordsCross (rPos, l) q) (chordsCross (r, lPos) q) := fun q hq ↦ by
      have hqr := hrest_rl q hq; have hq_ne : q.1 ≠ q.2 := arcInv_ne hinv (List.mem_filter.mp hq).1
      have hq_pos := hrest_ne q hq
      rw [chordsCross_symm (r, l) q, chordsCross_symm (rPos, l) q, chordsCross_symm (r, lPos) q,
        show q = (q.1, q.2) from rfl,
        chordsCross_eq_xor hq_ne hne_rl hqr.1 hqr.2.1 hqr.2.2.1 hqr.2.2.2.1,
        chordsCross_eq_xor hq_ne (arcInv_ne hinv ha_mem) hqr.2.2.2.2.1 hqr.2.1
          hqr.2.2.2.2.2.2.1 hqr.2.2.2.1,
        chordsCross_eq_xor hq_ne (arcInv_ne hinv hb_mem) hqr.1 hqr.2.2.2.2.2.1
          hqr.2.2.1 hqr.2.2.2.2.2.2.2]
      have hsame_adj : decide (min q.1 q.2 < rPos ∧ rPos < max q.1 q.2) =
          decide (min q.1 q.2 < lPos ∧ lPos < max q.1 q.2) := by
        dsimp only [rPos, lPos]; cases u
        · exact (decide_between_succ hq_pos.1 hq_pos.2.1 hq_pos.2.2.1 hq_pos.2.2.2).symm
        · exact decide_between_succ hq_pos.1 hq_pos.2.1 hq_pos.2.2.1 hq_pos.2.2.2
      rw [hsame_adj]
      cases decide (min q.1 q.2 < lPos ∧ lPos < max q.1 q.2) <;>
        cases decide (min q.1 q.2 < r ∧ r < max q.1 q.2) <;>
        cases decide (min q.1 q.2 < l ∧ l < max q.1 q.2) <;> rfl
    have hcnt_xor := countP_xor_zmod rest (chordsCross (r, l)) (chordsCross (rPos, l))
      (chordsCross (r, lPos)) hxor
    have hsp_z := rightCusp_splice_zmod u hne_rl hrl_pos.1 hrl_pos.2.1 hrl_pos.2.2.1 hrl_pos.2.2.2
    dsimp only [arcParity, arcsLeftCount, chordCrossingCount]
    simp only [List.countP_cons, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      Bool.false_eq_true, ↓reduceIte, zero_add]; rw [hcnt_xor]
    refine zmod2_cancel (b := 0) (x := -((if decide (l < rPos) then 1 else 0) +
        (if decide (lPos < r) then 1 else 0) +
        (if chordsCross (rPos, l) (r, lPos) then 1 else 0))) ?_
    conv_rhs => lhs; rw [← hsp_z]
    dsimp only [rPos, lPos]; ring

private theorem runArcs_parity_inv (s : List FrontStrandDir) (arcs : List (ℕ × ℕ))
    (es : List FrontEvent) (hinv : ArcInv s arcs) (hrun : runFrontEvents s es = some []) :
    let res := runArcs 0 arcs es
    (res.1 : ZMod 2) = arcParity arcs + (frontUpCuspCountList es : ZMod 2) +
      (frontCrossingCountList es : ZMod 2) := by
  have hgen : ∀ (closed : ℕ) (s : List FrontStrandDir) (arcs : List (ℕ × ℕ))
      (es : List FrontEvent), ArcInv s arcs → runFrontEvents s es = some [] →
      ((runArcs closed arcs es).1 : ZMod 2) = (closed : ZMod 2) + arcParity arcs +
        (frontUpCuspCountList es : ZMod 2) + (frontCrossingCountList es : ZMod 2) := by
    intro closed s arcs es; induction es generalizing closed s arcs with
    | nil =>
      intro _ hrun; simp only [runFrontEvents_nil, Option.some.injEq] at hrun; subst hrun
      have harcs_nil : arcs = [] := by cases arcs with
        | nil => rfl
        | cons p _ => exfalso; have := (‹ArcInv [] _›.1 p List.mem_cons_self).1; simp at this
      subst harcs_nil; simp [runArcs_nil, arcParity, arcsLeftCount, chordCrossingCount,
        frontUpCuspCountList_nil, frontCrossingCountList_nil]
    | cons e es ih =>
      intro hinv hrun; rcases run_split_one_step hrun with ⟨s₁, hstep, htail⟩
      cases e with
      | leftCusp pos u =>
        obtain ⟨hinv', hpar⟩ := stepArcs_leftCusp_inv hstep hinv
        have ih' := ih (closed + 0) s₁ _ hinv' htail
        simp only [add_zero] at ih'
        rw [runArcs_cons]; simp only [stepArcs_leftCusp_fst, Bool.false_eq_true, ↓reduceIte,
          add_zero]
        rw [ih', hpar, frontUpCuspCountList_cons_leftCusp, frontCrossingCountList_cons_leftCusp,
          Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]; ring
      | crossing pos =>
        obtain ⟨hinv', hpar⟩ := stepArcs_crossing_inv hstep hinv
        have ih' := ih (closed + 0) s₁ _ hinv' htail
        simp only [add_zero] at ih'
        rw [runArcs_cons]; simp only [stepArcs_crossing_fst, Bool.false_eq_true, ↓reduceIte,
          add_zero]
        rw [ih', hpar, frontUpCuspCountList_cons_crossing, frontCrossingCountList_cons_crossing,
          Nat.cast_add, Nat.cast_one]; ring
      | rightCusp pos u =>
        obtain ⟨hinv', hpar⟩ := stepArcs_rightCusp_inv hstep hinv
        have ih' := ih (closed + if (stepArcs arcs (.rightCusp pos u)).1 then 1 else 0)
          s₁ _ hinv' htail
        rw [runArcs_cons]; dsimp only at ih' ⊢
        rw [ih', frontUpCuspCountList_cons_rightCusp, frontCrossingCountList_cons_rightCusp]
        have hstep_z : ((if (stepArcs arcs (.rightCusp pos u)).1 then (1 : ZMod 2) else 0) :
            ZMod 2) + arcParity (stepArcs arcs (.rightCusp pos u)).2 =
            arcParity arcs - (if u then 1 else 0) := by
          rw [eq_add_of_sub_eq ((eq_sub_of_add_eq hpar).trans (zero_sub _)), neg_add_eq_sub]
        simp only [Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] at ih' ⊢
        rw [add_assoc (closed : ZMod 2), hstep_z]
        exact zmod2_cancel (x := -(if u = true then (1 : ZMod 2) else 0)) (by ring)
  simpa using hgen 0 s arcs es hinv hrun

/-- Modulo `2`, the link component count satisfies
`frontComponentCount D ≡ frontUpCuspCount D + frontCrossingCount D (mod 2)`. -/
theorem frontComponentCount_modEq_upwardCuspCount_add_crossingCount (D : LegendrianFrontDiagram) :
    (frontComponentCount D : ℤ) ≡
      (frontUpCuspCount D : ℤ) + (frontCrossingCount D : ℤ) [ZMOD 2] := by
  have hz := runArcs_parity_inv [] [] D.events arcInv_nil D.valid; dsimp only at hz
  rw [← frontComponentCount_def, ← frontUpCuspCount_def, ← frontCrossingCount_def] at hz
  have harc : arcParity [] = 0 := by simp [arcParity, arcsLeftCount, chordCrossingCount]
  rw [harc, zero_add, ← Nat.cast_add] at hz
  exact Int.natCast_modEq_iff.mpr ((ZMod.natCast_eq_natCast_iff _ _ 2).mp hz)

/-- Modulo `2`, the link component count satisfies
`frontComponentCount D ≡ frontDownCuspCount D + frontCrossingCount D (mod 2)`. -/
theorem frontComponentCount_modEq_downCuspCount_add_crossingCount (D : LegendrianFrontDiagram) :
    (frontComponentCount D : ℤ) ≡
      (frontDownCuspCount D : ℤ) + (frontCrossingCount D : ℤ) [ZMOD 2] := by
  have h1 := frontComponentCount_modEq_upwardCuspCount_add_crossingCount D
  have h2 := frontUpCuspCount_add_downCuspCount D
  have h3 := frontLeftCuspCount_eq_rightCuspCount D; have h4 := frontCuspCount_def D
  rw [Int.ModEq] at h1 ⊢; omega

private theorem orientedResolution_counts (s : List FrontStrandDir) (es : List FrontEvent)
    (h : ∃ s', runFrontEvents s es = some s') :
    frontCrossingCountList (orientedResolutionEvents s es) = 0 ∧
      (frontUpCuspCountList (orientedResolutionEvents s es) : ZMod 2) =
        (frontUpCuspCountList es : ZMod 2) := by
  induction es generalizing s with
  | nil => simp [orientedResolutionEvents_nil]
  | cons e es ih =>
    rcases h with ⟨s', hrun⟩; rcases run_split_one_step hrun with ⟨s₁, hstep, htail⟩
    obtain ⟨hc, hu⟩ := ih s₁ ⟨s', htail⟩
    cases e with
    | leftCusp pos u =>
      simp only [orientedResolutionEvents_cons_leftCusp, hstep, Option.getD_some,
        frontCrossingCountList_cons_leftCusp, frontUpCuspCountList_cons_leftCusp, Nat.cast_add]
      exact ⟨hc, hu ▸ rfl⟩
    | rightCusp pos u =>
      simp only [orientedResolutionEvents_cons_rightCusp, hstep, Option.getD_some,
        frontCrossingCountList_cons_rightCusp, frontUpCuspCountList_cons_rightCusp, Nat.cast_add]
      exact ⟨hc, hu ▸ rfl⟩
    | crossing pos =>
      simp only [orientedResolutionEvents_cons_crossing, hstep, Option.getD_some,
        frontUpCuspCountList_cons_crossing]
      cases hs0 : s[pos]? with | none => simp [hc, hu] | some a =>
        cases hs1 : s[pos + 1]? with | none => simp [hc, hu] | some b =>
          cases a <;> cases b <;> simp [frontCrossingCountList_cons_rightCusp,
            frontCrossingCountList_cons_leftCusp, frontUpCuspCountList_cons_rightCusp,
            frontUpCuspCountList_cons_leftCusp, hc, hu, Nat.cast_add, add_assoc,
            (by decide : (2 : ZMod 2) = 0)]

/-- Modulo `2`, the Seifert circle count equals `frontUpCuspCount D`:
`seifertCircleCount D ≡ frontUpCuspCount D (mod 2)`. -/
theorem seifertCircleCount_modEq_upwardCuspCount (D : LegendrianFrontDiagram) :
    (seifertCircleCount D : ℤ) ≡ (frontUpCuspCount D : ℤ) [ZMOD 2] := by
  have hcomp := frontComponentCount_modEq_upwardCuspCount_add_crossingCount (orientedResolution D)
  obtain ⟨hc, hu⟩ := orientedResolution_counts [] D.events ⟨[], D.valid⟩
  rw [← orientedResolution_events D] at hc hu; rw [← seifertCircleCount_def] at hcomp
  rw [frontCrossingCount_def, hc, Nat.cast_zero, add_zero] at hcomp
  exact hcomp.trans <| Int.natCast_modEq_iff.mpr <|
    (ZMod.natCast_eq_natCast_iff _ _ 2).mp (by simpa [frontUpCuspCount_def] using hu)

/-- **Legendrian front parity**: `tb(D) + rot(D) ≡ frontComponentCount D (mod 2)` for every
closed Legendrian front diagram `D`. -/
theorem tb_add_rot_modEq_componentCount (D : LegendrianFrontDiagram) :
    thurstonBennequinNumber D + rotationNumber D ≡ (frontComponentCount D : ℤ) [ZMOD 2] := by
  have h1 := thurstonBennequinNumber_def D; have h2 := rotationNumber_eq_down_sub_right D
  have h3 := frontNegCrossingCount_two_mul D
  have h4 := frontComponentCount_modEq_downCuspCount_add_crossingCount D
  rw [Int.ModEq] at h4 ⊢; omega

/-- **Legendrian knot parity**: every single-component Legendrian front diagram satisfies
`tb(D) + rot(D) ≡ 1 (mod 2)`. -/
theorem tb_add_rot_modEq_one_of_isKnot {D : LegendrianFrontDiagram}
    (h : frontComponentCount D = 1) :
    thurstonBennequinNumber D + rotationNumber D ≡ 1 [ZMOD 2] := by
  simpa [h] using tb_add_rot_modEq_componentCount D

-- Non-degenerate witness: the maximal-`tb` right trefoil satisfies `tb + rot = 1 ≡ 1 (mod 2)`
-- and `orbitCount (seifertPerm maxTbRightTrefoilFront) ≡ seifertCircleCount ≡ frontUpCuspCount`
-- modulo `2`.
example :
    thurstonBennequinNumber maxTbRightTrefoilFront + rotationNumber maxTbRightTrefoilFront ≡
      (frontComponentCount maxTbRightTrefoilFront : ℤ) [ZMOD 2] ∧
    (seifertCircleCount maxTbRightTrefoilFront : ℤ) ≡
      (frontUpCuspCount maxTbRightTrefoilFront : ℤ) [ZMOD 2] :=
  ⟨tb_add_rot_modEq_componentCount _, seifertCircleCount_modEq_upwardCuspCount _⟩

end PaperLib.KnotTheory.ConcordanceUnknotLegend
