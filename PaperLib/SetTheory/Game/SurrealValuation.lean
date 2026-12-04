module

public import PaperLib.SetTheory.Game.SurrealReal

import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Tactic.NormNum

/-!
# Gonshor Omega-Tower Index Bijection

This module constructs Gonshor's `ω`-tower index bijection
`kruskalIndexOrderIso : {y : Surreal.{u} // 0 < y} ≃o Surreal.{u}` by transfinite simplicity
recursion over positive Gonshor sign-expansions, proves the valuation growth inequality
`omegaVal y < kruskalIndex y` and surjectivity onto `Surreal.{u}`, and evaluates `kruskalIndex` on
positive natural numbers, `ω^1`, and `ω^(-1)`.

## Main definitions

* `PaperLib.SetTheory.Surreal.kruskalIndex`: Gonshor's `ω`-tower index map on positive surreals.
* `PaperLib.SetTheory.Surreal.kruskalIndexOrderIso`: order isomorphism
  `{y : Surreal.{u} // 0 < y} ≃o Surreal.{u}`.

## Main results

* `PaperLib.SetTheory.Surreal.omegaVal_lt_kruskalIndex`: `omegaVal y < kruskalIndex y` for `0 < y`.
* `PaperLib.SetTheory.Surreal.kruskalIndex_strictMono`: `kruskalIndex` is strictly monotone.
* `PaperLib.SetTheory.Surreal.kruskalIndex_surjective`: `kruskalIndex` is surjective onto `Surreal`.
* `PaperLib.SetTheory.Surreal.kruskalIndex_natCast`,
  `PaperLib.SetTheory.Surreal.kruskalIndex_omega`,
  `PaperLib.SetTheory.Surreal.kruskalIndex_omegaInv`: explicit values at `n ≥ 1`, `ω^1`, `ω^(-1)`.

## References

* [H. Gonshor, *An Introduction to the Theory of Surreal Numbers*][gonshor1986]
* [L. van den Dries and P. Ehrlich, *Fields of surreal numbers and exponentiation*][vandendries2001]
-/

public section

open Order Set
open scoped Ordinal

universe u

namespace PaperLib.SetTheory.Surreal

private theorem surreal_mul_lt_mul_of_pos_left {a b c : _root_.SetTheory.Surreal.{u}}
    (h : a < b) (hc : 0 < c) : c * a < c * b := by
  rw [← sub_pos, ← mul_sub]; exact mul_pos hc (sub_pos.mpr h)

private theorem surreal_mul_lt_mul_of_pos_right {a b c : _root_.SetTheory.Surreal.{u}}
    (h : a < b) (hc : 0 < c) : a * c < b * c := by
  rw [← sub_pos, ← sub_mul]; exact mul_pos (sub_pos.mpr h) hc

private theorem surreal_mul_le_mul_of_nonneg_left {a b c : _root_.SetTheory.Surreal.{u}}
    (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  rw [← sub_nonneg, ← mul_sub]; exact mul_nonneg hc (sub_nonneg.mpr h)

private theorem surreal_mul_le_mul_of_nonneg_right {a b c : _root_.SetTheory.Surreal.{u}}
    (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [← sub_nonneg, ← sub_mul]; exact mul_nonneg (sub_nonneg.mpr h) hc

private theorem surreal_mk_congr {X Y : _root_.SetTheory.PGame.{u}}
    [_root_.SetTheory.PGame.IsNumeric X] [_root_.SetTheory.PGame.IsNumeric Y]
    (h : X = Y) : _root_.SetTheory.Surreal.mk X = _root_.SetTheory.Surreal.mk Y := by
  subst h; rfl

private theorem two_zpow_pos (z : ℤ) :
    (0 : _root_.SetTheory.Surreal.{u}) < (2 : _root_.SetTheory.Surreal.{u}) ^ z :=
  zpow_pos (by norm_num) z

private noncomputable def kruskalLeftSet (s : _root_.SetTheory.SignSeq.{u})
    (hs : 0 < s.toSurreal)
    (ih : ∀ t : _root_.SetTheory.SignSeq.{u},
      InvImage (· < ·) _root_.SetTheory.SignSeq.len t s → _root_.SetTheory.Surreal.{u}) :
    Set _root_.SetTheory.Surreal.{u} :=
  Set.range (Sum.elim
    (fun (_ : ULift.{u} Unit) ↦ omegaVal ⟨s.toSurreal, hs⟩)
    (fun (i : {i : s.len.ToType //
        s.seq i = _root_.SetTheory.Sign.plus ∧ 0 < (s.prefix i.toOrd.1).toSurreal}) ↦
      ih (s.prefix i.1.toOrd.1) (by
        change (s.prefix i.1.toOrd.1).len < s.len
        rw [_root_.SetTheory.SignSeq.len_prefix_of_le i.1.toOrd.2.le]
        exact i.1.toOrd.2)))

private noncomputable def kruskalRightSet (s : _root_.SetTheory.SignSeq.{u})
    (ih : ∀ t : _root_.SetTheory.SignSeq.{u},
      InvImage (· < ·) _root_.SetTheory.SignSeq.len t s → _root_.SetTheory.Surreal.{u}) :
    Set _root_.SetTheory.Surreal.{u} :=
  Set.range (fun (j : {j : s.len.ToType // s.seq j = _root_.SetTheory.Sign.minus}) ↦
    ih (s.prefix j.1.toOrd.1) (by
      change (s.prefix j.1.toOrd.1).len < s.len
      rw [_root_.SetTheory.SignSeq.len_prefix_of_le j.1.toOrd.2.le]
      exact j.1.toOrd.2))

private instance instSmallKruskalLeftSet (s : _root_.SetTheory.SignSeq.{u})
    (hs : 0 < s.toSurreal)
    (ih : ∀ t : _root_.SetTheory.SignSeq.{u},
      InvImage (· < ·) _root_.SetTheory.SignSeq.len t s → _root_.SetTheory.Surreal.{u}) :
    Small.{u} (kruskalLeftSet s hs ih) :=
  small_range _

private instance instSmallKruskalRightSet (s : _root_.SetTheory.SignSeq.{u})
    (ih : ∀ t : _root_.SetTheory.SignSeq.{u},
      InvImage (· < ·) _root_.SetTheory.SignSeq.len t s → _root_.SetTheory.Surreal.{u}) :
    Small.{u} (kruskalRightSet s ih) :=
  small_range _

private noncomputable def kruskalStep (s : _root_.SetTheory.SignSeq.{u})
    (ih : ∀ t : _root_.SetTheory.SignSeq.{u},
      InvImage (· < ·) _root_.SetTheory.SignSeq.len t s → _root_.SetTheory.Surreal.{u}) :
    _root_.SetTheory.Surreal.{u} := by
  classical
  exact if hs : 0 < s.toSurreal then
    if hLR : ∀ l ∈ kruskalLeftSet s hs ih, ∀ r ∈ kruskalRightSet s ih, l < r then
      (_root_.SetTheory.Surreal.exists_simplest_between hLR).choose
    else 0
  else 0

private noncomputable def kruskalSeq :
    _root_.SetTheory.SignSeq.{u} → _root_.SetTheory.Surreal.{u} :=
  (InvImage.wf _root_.SetTheory.SignSeq.len wellFounded_lt).fix kruskalStep

private theorem kruskalSeq_eq (s : _root_.SetTheory.SignSeq.{u}) :
    kruskalSeq.{u} s = kruskalStep s (fun t _ ↦ kruskalSeq.{u} t) :=
  WellFounded.fix_eq (InvImage.wf _root_.SetTheory.SignSeq.len wellFounded_lt) kruskalStep s

private theorem prefix_pos_of_minus {s : _root_.SetTheory.SignSeq.{u}} (hs : 0 < s.toSurreal)
    {β : Ordinal.{u}} (hβ : β < s.len)
    (hm : s.seq (Ordinal.ToType.mk ⟨β, hβ⟩) = _root_.SetTheory.Sign.minus) :
    0 < (s.prefix β).toSurreal :=
  hs.trans (_root_.SetTheory.SignSeq.strictMono_toSurreal
    (_root_.SetTheory.SignSeq.lt_prefix_of_eq_minus hβ hm))

private theorem kruskalSeq_spec_of_len_le (o : Ordinal.{u}) :
    (∀ (s : _root_.SetTheory.SignSeq.{u}) (hs : 0 < s.toSurreal), s.len ≤ o →
      let L := kruskalLeftSet s hs (fun t _ ↦ kruskalSeq.{u} t)
      let R := kruskalRightSet s (fun t _ ↦ kruskalSeq.{u} t)
      (∀ l ∈ L, ∀ r ∈ R, l < r) ∧
        (kruskalSeq.{u} s).Fits L R ∧
        (∀ w : _root_.SetTheory.Surreal.{u}, w.Fits L R →
          (kruskalSeq.{u} s).birthday ≤ w.birthday) ∧
        omegaVal ⟨s.toSurreal, hs⟩ < kruskalSeq.{u} s) ∧
    (∀ s₁ s₂ : _root_.SetTheory.SignSeq.{u}, s₁.len ≤ o → s₂.len ≤ o → 0 < s₁.toSurreal →
      s₁ < s₂ → kruskalSeq.{u} s₁ < kruskalSeq.{u} s₂) := by
  induction o using WellFoundedLT.induction with
  | ind o ih =>
    have hnode : ∀ (s : _root_.SetTheory.SignSeq.{u}) (hs : 0 < s.toSurreal), s.len ≤ o →
        let L := kruskalLeftSet s hs (fun t _ ↦ kruskalSeq.{u} t)
        let R := kruskalRightSet s (fun t _ ↦ kruskalSeq.{u} t)
        (∀ l ∈ L, ∀ r ∈ R, l < r) ∧
          (kruskalSeq.{u} s).Fits L R ∧
          (∀ w : _root_.SetTheory.Surreal.{u}, w.Fits L R →
            (kruskalSeq.{u} s).birthday ≤ w.birthday) ∧
          omegaVal ⟨s.toSurreal, hs⟩ < kruskalSeq.{u} s := by
      intro s hs hso
      let L := kruskalLeftSet s hs (fun t _ ↦ kruskalSeq.{u} t)
      let R := kruskalRightSet s (fun t _ ↦ kruskalSeq.{u} t)
      have hLR : ∀ l ∈ L, ∀ r ∈ R, l < r := by
        rintro _ ⟨_ | ⟨i, hp, hpos_i⟩, rfl⟩ _ ⟨⟨j, hm⟩, rfl⟩
        · obtain ⟨⟨β, hβ⟩, rfl⟩ := Ordinal.ToType.mk.surjective j
          have hord : (Ordinal.ToType.mk ⟨β, hβ⟩).toOrd.1 = β :=
            congrArg Subtype.val (Ordinal.ToType.mk.symm_apply_apply ⟨β, hβ⟩)
          have hpos_j := prefix_pos_of_minus hs hβ hm
          have hlt_j : s.toSurreal < (s.prefix β).toSurreal :=
            _root_.SetTheory.SignSeq.strictMono_toSurreal
              (_root_.SetTheory.SignSeq.lt_prefix_of_eq_minus hβ hm)
          have hval_le := omegaVal_mono (y₁ := ⟨s.toSurreal, hs⟩)
            (y₂ := ⟨(s.prefix β).toSurreal, hpos_j⟩) hlt_j.le
          have hβo : β < o := hβ.trans_le hso
          have hih := (ih β hβo).1 (s.prefix β) hpos_j
            (_root_.SetTheory.SignSeq.len_prefix_of_le hβ.le).le
          simpa [hord] using hval_le.trans_lt hih.2.2.2
        · obtain ⟨⟨α, hα⟩, rfl⟩ := Ordinal.ToType.mk.surjective i
          obtain ⟨⟨β, hβ⟩, rfl⟩ := Ordinal.ToType.mk.surjective j
          have hordα : (Ordinal.ToType.mk ⟨α, hα⟩).toOrd.1 = α :=
            congrArg Subtype.val (Ordinal.ToType.mk.symm_apply_apply ⟨α, hα⟩)
          have hordβ : (Ordinal.ToType.mk ⟨β, hβ⟩).toOrd.1 = β :=
            congrArg Subtype.val (Ordinal.ToType.mk.symm_apply_apply ⟨β, hβ⟩)
          have hpos_α : 0 < (s.prefix α).toSurreal := by simpa [hordα] using hpos_i
          have hlt_pre : s.prefix α < s.prefix β :=
            (_root_.SetTheory.SignSeq.prefix_lt_of_eq_plus hα hp).trans
              (_root_.SetTheory.SignSeq.lt_prefix_of_eq_minus hβ hm)
          have hmo : max α β < o := max_lt (hα.trans_le hso) (hβ.trans_le hso)
          simpa [hordα, hordβ] using (ih (max α β) hmo).2 (s.prefix α) (s.prefix β)
            ((_root_.SetTheory.SignSeq.len_prefix_of_le hα.le).trans_le (le_max_left α β))
            ((_root_.SetTheory.SignSeq.len_prefix_of_le hβ.le).trans_le (le_max_right α β))
            hpos_α hlt_pre
      have : Small.{u} L := instSmallKruskalLeftSet s hs _
      have : Small.{u} R := instSmallKruskalRightSet s _
      have heq : kruskalSeq.{u} s =
          (_root_.SetTheory.Surreal.exists_simplest_between hLR).choose := by
        rw [kruskalSeq_eq]; unfold kruskalStep
        split_ifs; rfl
      have hspec := (_root_.SetTheory.Surreal.exists_simplest_between hLR).choose_spec.1
      rw [← heq] at hspec
      refine ⟨hLR, hspec.1, hspec.2, ?_⟩
      exact (_root_.SetTheory.Surreal.fits_iff.mp hspec.1).1 _ ⟨Sum.inl (ULift.up ()), rfl⟩
    refine ⟨hnode, fun s₁ s₂ hs₁ hs₂ hpos₁ hlt ↦ ?_⟩
    have hpos₂ : 0 < s₂.toSurreal := hpos₁.trans (_root_.SetTheory.SignSeq.strictMono_toSurreal hlt)
    obtain ⟨γ, hpre, hdiff⟩ := _root_.SetTheory.SignSeq.lt_iff.mp hlt
    have hlt_len : ∀ {w : _root_.SetTheory.SignSeq.{u}} {c : _root_.SetTheory.Sign},
        w.at γ = some c → γ < w.len :=
      fun ha ↦ not_le.mp fun hle ↦ by rw [_root_.SetTheory.SignSeq.at_of_le hle] at ha; cases ha
    rcases _root_.SetTheory.SignSeq.optLt_iff.mp hdiff with ⟨ha₁, ha₂⟩ | ⟨ha₁, ha₂⟩ | ⟨ha₁, ha₂⟩
    · have hγ₁ := hlt_len ha₁
      have hm₁ : s₁.seq (Ordinal.ToType.mk ⟨γ, hγ₁⟩) = _root_.SetTheory.Sign.minus :=
        Option.some.inj (_root_.SetTheory.SignSeq.at_of_lt hγ₁ ▸ ha₁)
      have hs₂_eq : s₂ = s₁.prefix γ := _root_.SetTheory.SignSeq.ext_iff_at.mpr fun δ ↦ by
        rw [_root_.SetTheory.SignSeq.at_prefix]; split_ifs with hδγ
        · exact (hpre δ hδγ).symm
        · exact _root_.SetTheory.SignSeq.at_of_le
            ((_root_.SetTheory.SignSeq.at_eq_none_iff.mp ha₂).trans (not_lt.mp hδγ))
      rw [hs₂_eq]
      have hord : (Ordinal.ToType.mk ⟨γ, hγ₁⟩).toOrd.1 = γ :=
        congrArg Subtype.val (Ordinal.ToType.mk.symm_apply_apply ⟨γ, hγ₁⟩)
      have hf₁ := _root_.SetTheory.Surreal.fits_iff.mp (hnode s₁ hpos₁ hs₁).2.1
      simpa [hord] using hf₁.2 _ ⟨⟨Ordinal.ToType.mk ⟨γ, hγ₁⟩, hm₁⟩, rfl⟩
    · have hγ₂ := hlt_len ha₂
      have hp₂ : s₂.seq (Ordinal.ToType.mk ⟨γ, hγ₂⟩) = _root_.SetTheory.Sign.plus :=
        Option.some.inj (_root_.SetTheory.SignSeq.at_of_lt hγ₂ ▸ ha₂)
      have hs₁_eq : s₁ = s₂.prefix γ := _root_.SetTheory.SignSeq.ext_iff_at.mpr fun δ ↦ by
        rw [_root_.SetTheory.SignSeq.at_prefix]; split_ifs with hδγ
        · exact hpre δ hδγ
        · exact _root_.SetTheory.SignSeq.at_of_le
            ((_root_.SetTheory.SignSeq.at_eq_none_iff.mp ha₁).trans (not_lt.mp hδγ))
      have hpos_pre : 0 < (s₂.prefix γ).toSurreal := hs₁_eq ▸ hpos₁
      have hord : (Ordinal.ToType.mk ⟨γ, hγ₂⟩).toOrd.1 = γ :=
        congrArg Subtype.val (Ordinal.ToType.mk.symm_apply_apply ⟨γ, hγ₂⟩)
      have hf₂ := _root_.SetTheory.Surreal.fits_iff.mp (hnode s₂ hpos₂ hs₂).2.1
      have hmem := hf₂.1 _ ⟨Sum.inr ⟨Ordinal.ToType.mk ⟨γ, hγ₂⟩, hp₂,
        by simpa [hord] using hpos_pre⟩, rfl⟩
      simpa [hs₁_eq, hord] using hmem
    · have hγ₁ := hlt_len ha₁
      have hγ₂ := hlt_len ha₂
      have hm₁ : s₁.seq (Ordinal.ToType.mk ⟨γ, hγ₁⟩) = _root_.SetTheory.Sign.minus :=
        Option.some.inj (_root_.SetTheory.SignSeq.at_of_lt hγ₁ ▸ ha₁)
      have hp₂ : s₂.seq (Ordinal.ToType.mk ⟨γ, hγ₂⟩) = _root_.SetTheory.Sign.plus :=
        Option.some.inj (_root_.SetTheory.SignSeq.at_of_lt hγ₂ ▸ ha₂)
      have hpre_eq : s₁.prefix γ = s₂.prefix γ := _root_.SetTheory.SignSeq.ext_iff_at.mpr fun δ ↦ by
        rw [_root_.SetTheory.SignSeq.at_prefix, _root_.SetTheory.SignSeq.at_prefix]
        split_ifs with hδγ
        · exact hpre δ hδγ
        · rfl
      have hpos_pre : 0 < (s₂.prefix γ).toSurreal :=
        hpre_eq ▸ prefix_pos_of_minus hpos₁ hγ₁ hm₁
      have hord₁ : (Ordinal.ToType.mk ⟨γ, hγ₁⟩).toOrd.1 = γ :=
        congrArg Subtype.val (Ordinal.ToType.mk.symm_apply_apply ⟨γ, hγ₁⟩)
      have hord₂ : (Ordinal.ToType.mk ⟨γ, hγ₂⟩).toOrd.1 = γ :=
        congrArg Subtype.val (Ordinal.ToType.mk.symm_apply_apply ⟨γ, hγ₂⟩)
      have hf₁ := _root_.SetTheory.Surreal.fits_iff.mp (hnode s₁ hpos₁ hs₁).2.1
      have hf₂ := _root_.SetTheory.Surreal.fits_iff.mp (hnode s₂ hpos₂ hs₂).2.1
      have h1 : kruskalSeq.{u} s₁ < kruskalSeq.{u} (s₁.prefix γ) := by
        simpa [hord₁] using hf₁.2 _ ⟨⟨Ordinal.ToType.mk ⟨γ, hγ₁⟩, hm₁⟩, rfl⟩
      have h2 : kruskalSeq.{u} (s₂.prefix γ) < kruskalSeq.{u} s₂ := by
        simpa [hord₂] using hf₂.1 _
          ⟨Sum.inr ⟨Ordinal.ToType.mk ⟨γ, hγ₂⟩, hp₂, by simpa [hord₂] using hpos_pre⟩, rfl⟩
      exact h1.trans (hpre_eq ▸ h2)

/-- Gonshor's `ω`-tower index map `kruskalIndex y` on positive surreal numbers `y > 0`. -/
noncomputable def kruskalIndex (y : {y : _root_.SetTheory.Surreal.{u} // 0 < y}) :
    _root_.SetTheory.Surreal.{u} :=
  kruskalSeq.{u} (_root_.SetTheory.SignSeq.toSurrealOrderIso.symm y.1)

/-- Strict valuation lower bound `omegaVal y < kruskalIndex y` for every positive surreal `y`. -/
theorem omegaVal_lt_kruskalIndex (y : {y : _root_.SetTheory.Surreal.{u} // 0 < y}) :
    omegaVal y < kruskalIndex y := by
  let s := _root_.SetTheory.SignSeq.toSurrealOrderIso.symm y.1
  have hs_eq : s.toSurreal = y.1 := by
    rw [← _root_.SetTheory.SignSeq.toSurrealOrderIso_apply, OrderIso.apply_symm_apply]
  have h := (kruskalSeq_spec_of_len_le s.len).1 s (hs_eq ▸ y.2) le_rfl
  change omegaVal y < kruskalSeq.{u} s
  have hy_sub : (⟨s.toSurreal, hs_eq ▸ y.2⟩ : {w : _root_.SetTheory.Surreal.{u} // 0 < w}) = y :=
    Subtype.ext hs_eq
  simpa [hy_sub] using h.2.2.2

/-- `kruskalIndex` is strictly monotone on `{y : Surreal.{u} // 0 < y}`. -/
theorem kruskalIndex_strictMono :
    StrictMono (kruskalIndex : {y : _root_.SetTheory.Surreal.{u} // 0 < y} → _) := by
  intro y₁ y₂ hlt
  let s₁ := _root_.SetTheory.SignSeq.toSurrealOrderIso.symm y₁.1
  let s₂ := _root_.SetTheory.SignSeq.toSurrealOrderIso.symm y₂.1
  have hs₁ : s₁.toSurreal = y₁.1 := by
    rw [← _root_.SetTheory.SignSeq.toSurrealOrderIso_apply, OrderIso.apply_symm_apply]
  have hlt_s : s₁ < s₂ := _root_.SetTheory.SignSeq.toSurrealOrderIso.symm.strictMono hlt
  exact (kruskalSeq_spec_of_len_le (max s₁.len s₂.len)).2 s₁ s₂
    (le_max_left _ _) (le_max_right _ _) (hs₁ ▸ y₁.2) hlt_s

private theorem omegaVal_eq_of_isAppreciablePos {y : {y : _root_.SetTheory.Surreal.{u} // 0 < y}}
    {c : _root_.SetTheory.Surreal.{u}}
    (hc : IsAppreciablePos (y.1 * _root_.SetTheory.Surreal.omegaMap (-c))) :
    omegaVal y = c :=
  (existsUnique_omegaVal y.2).unique (isAppreciablePos_mul_omegaMap_neg_omegaVal y) hc

private theorem omegaVal_two_neg_pow (m : ℕ) :
    omegaVal ⟨(2 : _root_.SetTheory.Surreal.{u}) ^ (-(m : ℤ)), two_zpow_pos _⟩ = 0 := by
  refine omegaVal_eq_of_isAppreciablePos ?_
  rw [neg_zero, _root_.SetTheory.Surreal.omegaMap_zero, mul_one]
  refine ⟨2 ^ m, Nat.one_le_pow m 2 (by decide), ?_, ?_⟩
  · dsimp only
    rw [zpow_neg, zpow_natCast]; push_cast; exact le_rfl
  · dsimp only
    have h1 : (2 : _root_.SetTheory.Surreal.{u}) ^ (-(m : ℤ)) ≤ 1 :=
      zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
    exact h1.trans (by exact_mod_cast Nat.one_le_pow m 2 (by decide))

/-- `kruskalIndex` is surjective onto `SetTheory.Surreal.{u}`. -/
theorem kruskalIndex_surjective :
    Function.Surjective (kruskalIndex : {y : _root_.SetTheory.Surreal.{u} // 0 < y} → _) := by
  suffices ∀ o : Ordinal.{u}, ∀ z : _root_.SetTheory.Surreal.{u}, z.birthday ≤ o →
      ∃ y : {y : _root_.SetTheory.Surreal.{u} // 0 < y}, kruskalIndex y = z from
    fun z ↦ this z.birthday z le_rfl
  intro o
  induction o using WellFoundedLT.induction with
  | ind o ih =>
    intro z hzo
    let sz := _root_.SetTheory.SignSeq.toSurrealOrderIso.symm z
    have hsz_eq : sz.toSurreal = z := by
      rw [← _root_.SetTheory.SignSeq.toSurrealOrderIso_apply, OrderIso.apply_symm_apply]
    have hsz_len : sz.len ≤ o := by
      rwa [_root_.SetTheory.Surreal.birthday_toSurrealOrderIso_symm]
    let Pz := sz.toPGame
    have hbdL : ∀ i : Pz.LeftMoves, (_root_.SetTheory.Surreal.mk (Pz.moveLeft i)).birthday < o := by
      intro i
      let i' := Equiv.cast (_root_.SetTheory.SignSeq.leftMoves_toPGame sz) i
      have hm := _root_.SetTheory.PGame.moveLeft_of_eq_mk
        (_root_.SetTheory.SignSeq.toPGame_def sz) (_root_.SetTheory.SignSeq.leftMoves_toPGame sz) i
      have hmk : _root_.SetTheory.Surreal.mk (Pz.moveLeft i) =
          (sz.prefix i'.1.toOrd.1).toSurreal := by
        rw [_root_.SetTheory.SignSeq.toSurreal_def]; exact surreal_mk_congr hm
      rw [hmk, _root_.SetTheory.SignSeq.birthday_toSurreal,
        _root_.SetTheory.SignSeq.len_prefix_of_le i'.1.toOrd.2.le]
      exact i'.1.toOrd.2.trans_le hsz_len
    have hbdR : ∀ j : Pz.RightMoves,
        (_root_.SetTheory.Surreal.mk (Pz.moveRight j)).birthday < o := by
      intro j
      let j' := Equiv.cast (_root_.SetTheory.SignSeq.rightMoves_toPGame sz) j
      have hm := _root_.SetTheory.PGame.moveRight_of_eq_mk
        (_root_.SetTheory.SignSeq.toPGame_def sz) (_root_.SetTheory.SignSeq.rightMoves_toPGame sz) j
      have hmk : _root_.SetTheory.Surreal.mk (Pz.moveRight j) =
          (sz.prefix j'.1.toOrd.1).toSurreal := by
        rw [_root_.SetTheory.SignSeq.toSurreal_def]; exact surreal_mk_congr hm
      rw [hmk, _root_.SetTheory.SignSeq.birthday_toSurreal,
        _root_.SetTheory.SignSeq.len_prefix_of_le j'.1.toOrd.2.le]
      exact j'.1.toOrd.2.trans_le hsz_len
    let yL (i : Pz.LeftMoves) : {y : _root_.SetTheory.Surreal.{u} // 0 < y} :=
      (ih _ (hbdL i) _ le_rfl).choose
    have hyL (i : Pz.LeftMoves) : kruskalIndex (yL i) =
        _root_.SetTheory.Surreal.mk (Pz.moveLeft i) := (ih _ (hbdL i) _ le_rfl).choose_spec
    let yR (j : Pz.RightMoves) : {y : _root_.SetTheory.Surreal.{u} // 0 < y} :=
      (ih _ (hbdR j) _ le_rfl).choose
    have hyR (j : Pz.RightMoves) : kruskalIndex (yR j) =
        _root_.SetTheory.Surreal.mk (Pz.moveRight j) := (ih _ (hbdR j) _ le_rfl).choose_spec
    let Ltilde : Set _root_.SetTheory.Surreal.{u} :=
      Set.range (Sum.elim (fun (_ : ULift.{u} Unit) ↦ (0 : _root_.SetTheory.Surreal.{u}))
        (fun i : Pz.LeftMoves ↦ (yL i).1))
    let Rtilde : Set _root_.SetTheory.Surreal.{u} :=
      Set.range (Sum.elim (fun j : Pz.RightMoves ↦ (yR j).1)
        (fun m : ULift.{u} ℕ ↦
          (2 : _root_.SetTheory.Surreal.{u}) ^ (-(m.down : ℤ)) *
            _root_.SetTheory.Surreal.omegaMap z))
    have hLRtilde : ∀ l ∈ Ltilde, ∀ r ∈ Rtilde, l < r := by
      rintro _ ⟨_ | i, rfl⟩ _ ⟨j | m, rfl⟩
      · exact (yR j).2
      · exact mul_pos (two_zpow_pos _) (_root_.SetTheory.Surreal.omegaMap_pos z)
      · dsimp only [Sum.elim_inr, Sum.elim_inl]
        exact Subtype.coe_lt_coe.mpr (kruskalIndex_strictMono.lt_iff_lt.mp (by
          rw [hyL i, hyR j]
          exact _root_.SetTheory.Surreal.mk_lt_mk.mpr
            (_root_.SetTheory.PGame.IsNumeric.moveLeft_lt_moveRight Pz i j)))
      · dsimp only [Sum.elim_inr, Sum.elim_inl]
        have hval : omegaVal (yL i) < z :=
          (omegaVal_lt_kruskalIndex (yL i)).trans
            ((hyL i).trans_lt (hsz_eq ▸ _root_.SetTheory.SignSeq.toSurreal_def sz ▸
              _root_.SetTheory.Surreal.mk_lt_mk.mpr
                (_root_.SetTheory.PGame.IsNumeric.moveLeft_lt Pz i)))
        obtain ⟨n, _, _, hR_app⟩ := isAppreciablePos_mul_omegaMap_neg_omegaVal (yL i)
        have hyle : (yL i).1 ≤ (n : _root_.SetTheory.Surreal.{u}) *
            _root_.SetTheory.Surreal.omegaMap (omegaVal (yL i)) := by
          have hm := surreal_mul_le_mul_of_nonneg_right hR_app
            (_root_.SetTheory.Surreal.omegaMap_pos (omegaVal (yL i))).le
          rwa [mul_assoc, ← _root_.SetTheory.Surreal.omegaMap_add, neg_add_cancel,
            _root_.SetTheory.Surreal.omegaMap_zero, mul_one] at hm
        have hdom := _root_.SetTheory.Surreal.rat_mul_omegaMap_lt_of_lt
          ((n : ℚ) * (2 : ℚ) ^ (m.down : ℕ)) hval
        push_cast at hdom
        have hm' := surreal_mul_lt_mul_of_pos_left hdom (two_zpow_pos (-(m.down : ℤ)))
        rw [← mul_assoc,
          show (2 : _root_.SetTheory.Surreal.{u}) ^ (-(m.down : ℤ)) *
              ((n : _root_.SetTheory.Surreal.{u}) *
                (2 : _root_.SetTheory.Surreal.{u}) ^ m.down) =
              (n : _root_.SetTheory.Surreal.{u}) by
            rw [mul_left_comm, ← zpow_natCast, ← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero,
              mul_one]] at hm'
        exact hyle.trans_lt hm'
    obtain ⟨y, ⟨hy_fits_raw, hy_min⟩, _⟩ :=
      _root_.SetTheory.Surreal.exists_simplest_between hLRtilde
    have hy_fits := _root_.SetTheory.Surreal.fits_iff.mp hy_fits_raw
    have hy_pos : 0 < y := hy_fits.1 _ ⟨Sum.inl (ULift.up ()), rfl⟩
    let ysub : {w : _root_.SetTheory.Surreal.{u} // 0 < w} := ⟨y, hy_pos⟩
    refine ⟨ysub, ?_⟩
    let sy := _root_.SetTheory.SignSeq.toSurrealOrderIso.symm y
    have hsy_eq : sy.toSurreal = y := by
      rw [← _root_.SetTheory.SignSeq.toSurrealOrderIso_apply, OrderIso.apply_symm_apply]
    have hy_val_lt : omegaVal ysub < z := by
      by_contra hge; rw [not_lt] at hge
      obtain ⟨n, hn, hL_app, _⟩ := isAppreciablePos_mul_omegaMap_neg_omegaVal ysub
      have hy_ge : (n : _root_.SetTheory.Surreal.{u})⁻¹ *
          _root_.SetTheory.Surreal.omegaMap z ≤ y := by
        have hm := surreal_mul_le_mul_of_nonneg_right hL_app
          (_root_.SetTheory.Surreal.omegaMap_pos (omegaVal ysub)).le
        rw [mul_assoc, ← _root_.SetTheory.Surreal.omegaMap_add, neg_add_cancel,
          _root_.SetTheory.Surreal.omegaMap_zero, mul_one] at hm
        exact (surreal_mul_le_mul_of_nonneg_left
          (_root_.SetTheory.Surreal.omegaMap_le_omegaMap_iff.mpr hge)
          (inv_nonneg.mpr (Nat.cast_nonneg n))).trans hm
      have hlt_pow : (2 : _root_.SetTheory.Surreal.{u}) ^ (-(n : ℤ)) <
          (n : _root_.SetTheory.Surreal.{u})⁻¹ := by
        have hn_pos : (0 : _root_.SetTheory.Surreal.{u}) < n := Nat.cast_pos.mpr (by omega)
        have hpow : (n : _root_.SetTheory.Surreal.{u}) <
            (2 : _root_.SetTheory.Surreal.{u}) ^ n := by
          exact_mod_cast Nat.lt_pow_self (by decide : 1 < 2)
        rw [zpow_neg, zpow_natCast]
        exact inv_strictAnti₀ hn_pos hpow
      have hup := hy_fits.2 _ ⟨Sum.inr (ULift.up n), rfl⟩
      exact (hy_ge.trans_lt hup).not_gt
        (surreal_mul_lt_mul_of_pos_right hlt_pow (_root_.SetTheory.Surreal.omegaMap_pos z))
    have hspec_y := (kruskalSeq_spec_of_len_le sy.len).1 sy (hsy_eq ▸ hy_pos) le_rfl
    let Ly := kruskalLeftSet sy (hsy_eq ▸ hy_pos) (fun t _ ↦ kruskalSeq.{u} t)
    let Ry := kruskalRightSet sy (fun t _ ↦ kruskalSeq.{u} t)
    have hz_fits_y : z.Fits Ly Ry := by
      refine _root_.SetTheory.Surreal.fits_iff.mpr ⟨?_, ?_⟩
      · rintro _ ⟨_ | ⟨i, hp, hpos_i⟩, rfl⟩
        · have hsub_eq :
              (⟨sy.toSurreal, hsy_eq ▸ hy_pos⟩ : {w : _root_.SetTheory.Surreal.{u} // 0 < w}) =
                ysub := Subtype.ext hsy_eq
          simpa [hsub_eq] using hy_val_lt
        · obtain ⟨⟨α, hα⟩, rfl⟩ := Ordinal.ToType.mk.surjective i
          have hord : (Ordinal.ToType.mk ⟨α, hα⟩).toOrd.1 = α :=
            congrArg Subtype.val (Ordinal.ToType.mk.symm_apply_apply ⟨α, hα⟩)
          let u := (sy.prefix α).toSurreal
          have hu_pos : 0 < u := by simpa [u, hord] using hpos_i
          have hu_lt_y : u < y :=
            hsy_eq ▸ _root_.SetTheory.SignSeq.strictMono_toSurreal
              (_root_.SetTheory.SignSeq.prefix_lt_of_eq_plus hα hp)
          have hbd_u : u.birthday < y.birthday := by
            rw [_root_.SetTheory.SignSeq.birthday_toSurreal,
              _root_.SetTheory.SignSeq.len_prefix_of_le hα.le,
              ← _root_.SetTheory.Surreal.birthday_toSurrealOrderIso_symm]
            exact hα
          have hnfits : ¬ u.Fits Ltilde Rtilde := fun hf ↦ hbd_u.not_ge (hy_min u hf)
          have hR_ok : ∀ r ∈ Rtilde, u < r := fun r hr ↦ hu_lt_y.trans (hy_fits.2 r hr)
          have hex : ∃ i₀ : Pz.LeftMoves, u ≤ (yL i₀).1 := by
            by_contra hno; push Not at hno
            refine hnfits (_root_.SetTheory.Surreal.fits_iff.mpr ⟨?_, hR_ok⟩)
            rintro _ ⟨_ | i₀, rfl⟩
            · exact hu_pos
            · exact hno i₀
          obtain ⟨i₀, hi₀⟩ := hex
          have hseq_u : _root_.SetTheory.SignSeq.toSurrealOrderIso.symm u = sy.prefix α := by
            apply _root_.SetTheory.SignSeq.strictMono_toSurreal.injective
            rw [← _root_.SetTheory.SignSeq.toSurrealOrderIso_apply, OrderIso.apply_symm_apply]
          have hk_le : kruskalIndex ⟨u, hu_pos⟩ ≤ kruskalIndex (yL i₀) :=
            kruskalIndex_strictMono.monotone hi₀
          have hlt_z : _root_.SetTheory.Surreal.mk (Pz.moveLeft i₀) < z :=
            hsz_eq ▸ _root_.SetTheory.SignSeq.toSurreal_def sz ▸
              _root_.SetTheory.Surreal.mk_lt_mk.mpr
                (_root_.SetTheory.PGame.IsNumeric.moveLeft_lt Pz i₀)
          change kruskalSeq.{u} (sy.prefix (Ordinal.ToType.mk ⟨α, hα⟩).toOrd.1) < z
          rw [hord, ← hseq_u]
          exact (hk_le.trans_eq (hyL i₀)).trans_lt hlt_z
      · rintro _ ⟨⟨j, hm⟩, rfl⟩
        obtain ⟨⟨β, hβ⟩, rfl⟩ := Ordinal.ToType.mk.surjective j
        have hord : (Ordinal.ToType.mk ⟨β, hβ⟩).toOrd.1 = β :=
          congrArg Subtype.val (Ordinal.ToType.mk.symm_apply_apply ⟨β, hβ⟩)
        let v := (sy.prefix β).toSurreal
        have hv_pos : 0 < v := prefix_pos_of_minus (hsy_eq ▸ hy_pos) hβ hm
        have hy_lt_v : y < v :=
          hsy_eq ▸ _root_.SetTheory.SignSeq.strictMono_toSurreal
            (_root_.SetTheory.SignSeq.lt_prefix_of_eq_minus hβ hm)
        have hbd_v : v.birthday < y.birthday := by
          rw [_root_.SetTheory.SignSeq.birthday_toSurreal,
            _root_.SetTheory.SignSeq.len_prefix_of_le hβ.le,
            ← _root_.SetTheory.Surreal.birthday_toSurrealOrderIso_symm]
          exact hβ
        have hnfits : ¬ v.Fits Ltilde Rtilde := fun hf ↦ hbd_v.not_ge (hy_min v hf)
        have hL_ok : ∀ l ∈ Ltilde, l < v := fun l hl ↦ (hy_fits.1 l hl).trans hy_lt_v
        have hex : (∃ j₀ : Pz.RightMoves, (yR j₀).1 ≤ v) ∨
            (∃ m : ℕ, (2 : _root_.SetTheory.Surreal.{u}) ^ (-(m : ℤ)) *
              _root_.SetTheory.Surreal.omegaMap z ≤ v) := by
          by_contra hno; push Not at hno
          refine hnfits (_root_.SetTheory.Surreal.fits_iff.mpr ⟨hL_ok, ?_⟩)
          rintro _ ⟨j₀ | m, rfl⟩
          · exact hno.1 j₀
          · exact hno.2 m.down
        have hseq_v : _root_.SetTheory.SignSeq.toSurrealOrderIso.symm v = sy.prefix β := by
          apply _root_.SetTheory.SignSeq.strictMono_toSurreal.injective
          rw [← _root_.SetTheory.SignSeq.toSurrealOrderIso_apply, OrderIso.apply_symm_apply]
        change z < kruskalSeq.{u} (sy.prefix (Ordinal.ToType.mk ⟨β, hβ⟩).toOrd.1)
        rw [hord, ← hseq_v]
        rcases hex with ⟨j₀, hj₀⟩ | ⟨m, hm_le⟩
        · have hgt_z : z < _root_.SetTheory.Surreal.mk (Pz.moveRight j₀) :=
            hsz_eq ▸ _root_.SetTheory.SignSeq.toSurreal_def sz ▸
              _root_.SetTheory.Surreal.mk_lt_mk.mpr
                (_root_.SetTheory.PGame.IsNumeric.lt_moveRight Pz j₀)
          have hmon : kruskalIndex (yR j₀) ≤ kruskalIndex ⟨v, hv_pos⟩ :=
            kruskalIndex_strictMono.monotone (show (yR j₀) ≤ ⟨v, hv_pos⟩ from hj₀)
          exact (hgt_z.trans_eq (hyR j₀).symm).trans_le hmon
        · have hz_le_val : z ≤ omegaVal ⟨v, hv_pos⟩ := by
            have hpos_m : (0 : _root_.SetTheory.Surreal.{u}) <
                (2 : _root_.SetTheory.Surreal.{u}) ^ (-(m : ℤ)) *
                  _root_.SetTheory.Surreal.omegaMap z :=
              mul_pos (two_zpow_pos _) (_root_.SetTheory.Surreal.omegaMap_pos z)
            have hv1 := omegaVal_mono (y₁ := ⟨_, hpos_m⟩) (y₂ := ⟨v, hv_pos⟩) hm_le
            have hmul_v := omegaVal_mul
              ⟨(2 : _root_.SetTheory.Surreal.{u}) ^ (-(m : ℤ)), two_zpow_pos _⟩
              ⟨_root_.SetTheory.Surreal.omegaMap z, _root_.SetTheory.Surreal.omegaMap_pos z⟩
            rw [omegaVal_two_neg_pow m, omegaVal_omegaMap, zero_add] at hmul_v
            exact hmul_v ▸ hv1
          exact hz_le_val.trans_lt (omegaVal_lt_kruskalIndex ⟨v, hv_pos⟩)
    have hbd1 : (kruskalIndex ysub).birthday ≤ z.birthday := hspec_y.2.2.1 z hz_fits_y
    let Lz := Set.range (fun i : Pz.LeftMoves ↦ _root_.SetTheory.Surreal.mk (Pz.moveLeft i))
    let Rz := Set.range (fun j : Pz.RightMoves ↦ _root_.SetTheory.Surreal.mk (Pz.moveRight j))
    have hky_fits_z : (kruskalIndex ysub).Fits Lz Rz := by
      refine _root_.SetTheory.Surreal.fits_iff.mpr ⟨?_, ?_⟩
      · rintro _ ⟨i, rfl⟩
        dsimp only
        rw [← hyL i]; exact kruskalIndex_strictMono (hy_fits.1 _ ⟨Sum.inr i, rfl⟩)
      · rintro _ ⟨j, rfl⟩
        dsimp only
        rw [← hyR j]; exact kruskalIndex_strictMono (hy_fits.2 _ ⟨Sum.inl j, rfl⟩)
    have hz_fits_z : z.Fits Lz Rz := by
      refine _root_.SetTheory.Surreal.fits_iff.mpr ⟨?_, ?_⟩
      · rintro _ ⟨i, rfl⟩
        exact hsz_eq ▸ _root_.SetTheory.SignSeq.toSurreal_def sz ▸
          _root_.SetTheory.Surreal.mk_lt_mk.mpr
            (_root_.SetTheory.PGame.IsNumeric.moveLeft_lt Pz i)
      · rintro _ ⟨j, rfl⟩
        exact hsz_eq ▸ _root_.SetTheory.SignSeq.toSurreal_def sz ▸
          _root_.SetTheory.Surreal.mk_lt_mk.mpr
            (_root_.SetTheory.PGame.IsNumeric.lt_moveRight Pz j)
    have hz_min : ∀ w : _root_.SetTheory.Surreal.{u}, w.Fits Lz Rz → z.birthday ≤ w.birthday := by
      intro w hw_raw
      have hw := _root_.SetTheory.Surreal.fits_iff.mp hw_raw
      by_contra hlt; rw [not_le] at hlt
      let sw := _root_.SetTheory.SignSeq.toSurrealOrderIso.symm w
      have hsw_eq : sw.toSurreal = w := by
        rw [← _root_.SetTheory.SignSeq.toSurrealOrderIso_apply, OrderIso.apply_symm_apply]
      have hlt_len : sw.len < sz.len := by
        rwa [_root_.SetTheory.Surreal.birthday_toSurrealOrderIso_symm,
          _root_.SetTheory.Surreal.birthday_toSurrealOrderIso_symm]
      rcases lt_trichotomy sw sz with h1 | heq | h2
      · obtain ⟨γ, hpre, hdiff⟩ := _root_.SetTheory.SignSeq.lt_iff.mp h1
        rcases _root_.SetTheory.SignSeq.optLt_iff.mp hdiff with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
        · have hle := _root_.SetTheory.SignSeq.at_eq_none_iff.mp hb
          have hgt : γ < sw.len := not_le.mp fun h ↦ by
            rw [_root_.SetTheory.SignSeq.at_of_le h] at ha; cases ha
          exact (hlt_len.trans_le hle).not_gt hgt
        · have hγ : γ < sz.len := not_le.mp fun h ↦ by
            rw [_root_.SetTheory.SignSeq.at_of_le h] at hb; cases hb
          have hp : sz.seq (Ordinal.ToType.mk ⟨γ, hγ⟩) = _root_.SetTheory.Sign.plus :=
            Option.some.inj (_root_.SetTheory.SignSeq.at_of_lt hγ ▸ hb)
          have hsw_pre : sw = sz.prefix γ := _root_.SetTheory.SignSeq.ext_iff_at.mpr fun δ ↦ by
            rw [_root_.SetTheory.SignSeq.at_prefix]; split_ifs with hδγ
            · exact hpre δ hδγ
            · exact _root_.SetTheory.SignSeq.at_of_le
                ((_root_.SetTheory.SignSeq.at_eq_none_iff.mp ha).trans (not_lt.mp hδγ))
          let i' : {k : sz.len.ToType // sz.seq k = _root_.SetTheory.Sign.plus} :=
            ⟨Ordinal.ToType.mk ⟨γ, hγ⟩, hp⟩
          let i : Pz.LeftMoves :=
            (Equiv.cast (_root_.SetTheory.SignSeq.leftMoves_toPGame sz)).symm i'
          have hm := _root_.SetTheory.PGame.moveLeft_of_eq_mk
            (_root_.SetTheory.SignSeq.toPGame_def sz)
            (_root_.SetTheory.SignSeq.leftMoves_toPGame sz) i
          rw [Equiv.apply_symm_apply] at hm
          have hord : (Ordinal.ToType.mk ⟨γ, hγ⟩).toOrd.1 = γ :=
            congrArg Subtype.val (Ordinal.ToType.mk.symm_apply_apply ⟨γ, hγ⟩)
          have hmk_eq : _root_.SetTheory.Surreal.mk (Pz.moveLeft i) = w := by
            have h1' : _root_.SetTheory.Surreal.mk (Pz.moveLeft i) =
                (sz.prefix γ).toSurreal := by
              rw [_root_.SetTheory.SignSeq.toSurreal_def]
              exact surreal_mk_congr (by simpa [i', hord] using hm)
            rw [h1', ← hsw_pre, hsw_eq]
          exact lt_irrefl w (hmk_eq ▸ hw.1 _ ⟨i, rfl⟩)
        · have hγw : γ < sw.len := not_le.mp fun h ↦ by
            rw [_root_.SetTheory.SignSeq.at_of_le h] at ha; cases ha
          have hγz : γ < sz.len := not_le.mp fun h ↦ by
            rw [_root_.SetTheory.SignSeq.at_of_le h] at hb; cases hb
          have hp : sz.seq (Ordinal.ToType.mk ⟨γ, hγz⟩) = _root_.SetTheory.Sign.plus :=
            Option.some.inj (_root_.SetTheory.SignSeq.at_of_lt hγz ▸ hb)
          have hm : sw.seq (Ordinal.ToType.mk ⟨γ, hγw⟩) = _root_.SetTheory.Sign.minus :=
            Option.some.inj (_root_.SetTheory.SignSeq.at_of_lt hγw ▸ ha)
          have hpre_eq : sw.prefix γ = sz.prefix γ :=
            _root_.SetTheory.SignSeq.ext_iff_at.mpr fun δ ↦ by
              rw [_root_.SetTheory.SignSeq.at_prefix, _root_.SetTheory.SignSeq.at_prefix]
              split_ifs with hδγ
              · exact hpre δ hδγ
              · rfl
          let i' : {k : sz.len.ToType // sz.seq k = _root_.SetTheory.Sign.plus} :=
            ⟨Ordinal.ToType.mk ⟨γ, hγz⟩, hp⟩
          let i : Pz.LeftMoves :=
            (Equiv.cast (_root_.SetTheory.SignSeq.leftMoves_toPGame sz)).symm i'
          have hmv := _root_.SetTheory.PGame.moveLeft_of_eq_mk
            (_root_.SetTheory.SignSeq.toPGame_def sz)
            (_root_.SetTheory.SignSeq.leftMoves_toPGame sz) i
          rw [Equiv.apply_symm_apply] at hmv
          have hord : (Ordinal.ToType.mk ⟨γ, hγz⟩).toOrd.1 = γ :=
            congrArg Subtype.val (Ordinal.ToType.mk.symm_apply_apply ⟨γ, hγz⟩)
          have hmk_eq : _root_.SetTheory.Surreal.mk (Pz.moveLeft i) = (sw.prefix γ).toSurreal := by
            rw [hpre_eq, _root_.SetTheory.SignSeq.toSurreal_def]
            exact surreal_mk_congr (by simpa [i', hord] using hmv)
          have hw_lt : w < (sw.prefix γ).toSurreal :=
            hsw_eq ▸ _root_.SetTheory.SignSeq.strictMono_toSurreal
              (_root_.SetTheory.SignSeq.lt_prefix_of_eq_minus hγw hm)
          exact (hw_lt.trans (hmk_eq ▸ hw.1 _ ⟨i, rfl⟩)).false
      · exact (heq ▸ hlt_len).false
      · obtain ⟨γ, hpre, hdiff⟩ := _root_.SetTheory.SignSeq.lt_iff.mp h2
        rcases _root_.SetTheory.SignSeq.optLt_iff.mp hdiff with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
        · have hγ : γ < sz.len := not_le.mp fun h ↦ by
            rw [_root_.SetTheory.SignSeq.at_of_le h] at ha; cases ha
          have hm : sz.seq (Ordinal.ToType.mk ⟨γ, hγ⟩) = _root_.SetTheory.Sign.minus :=
            Option.some.inj (_root_.SetTheory.SignSeq.at_of_lt hγ ▸ ha)
          have hsw_pre : sw = sz.prefix γ := _root_.SetTheory.SignSeq.ext_iff_at.mpr fun δ ↦ by
            rw [_root_.SetTheory.SignSeq.at_prefix]; split_ifs with hδγ
            · exact (hpre δ hδγ).symm
            · exact _root_.SetTheory.SignSeq.at_of_le
                ((_root_.SetTheory.SignSeq.at_eq_none_iff.mp hb).trans (not_lt.mp hδγ))
          let j' : {k : sz.len.ToType // sz.seq k = _root_.SetTheory.Sign.minus} :=
            ⟨Ordinal.ToType.mk ⟨γ, hγ⟩, hm⟩
          let j : Pz.RightMoves :=
            (Equiv.cast (_root_.SetTheory.SignSeq.rightMoves_toPGame sz)).symm j'
          have hmv := _root_.SetTheory.PGame.moveRight_of_eq_mk
            (_root_.SetTheory.SignSeq.toPGame_def sz)
            (_root_.SetTheory.SignSeq.rightMoves_toPGame sz) j
          rw [Equiv.apply_symm_apply] at hmv
          have hord : (Ordinal.ToType.mk ⟨γ, hγ⟩).toOrd.1 = γ :=
            congrArg Subtype.val (Ordinal.ToType.mk.symm_apply_apply ⟨γ, hγ⟩)
          have hmk_eq : _root_.SetTheory.Surreal.mk (Pz.moveRight j) = w := by
            have h1' : _root_.SetTheory.Surreal.mk (Pz.moveRight j) =
                (sz.prefix γ).toSurreal := by
              rw [_root_.SetTheory.SignSeq.toSurreal_def]
              exact surreal_mk_congr (by simpa [j', hord] using hmv)
            rw [h1', ← hsw_pre, hsw_eq]
          exact lt_irrefl w (hmk_eq ▸ hw.2 _ ⟨j, rfl⟩)
        · have hle := _root_.SetTheory.SignSeq.at_eq_none_iff.mp ha
          have hgt : γ < sw.len := not_le.mp fun h ↦ by
            rw [_root_.SetTheory.SignSeq.at_of_le h] at hb; cases hb
          exact (hlt_len.trans_le hle).not_gt hgt
        · have hγz : γ < sz.len := not_le.mp fun h ↦ by
            rw [_root_.SetTheory.SignSeq.at_of_le h] at ha; cases ha
          have hγw : γ < sw.len := not_le.mp fun h ↦ by
            rw [_root_.SetTheory.SignSeq.at_of_le h] at hb; cases hb
          have hm : sz.seq (Ordinal.ToType.mk ⟨γ, hγz⟩) = _root_.SetTheory.Sign.minus :=
            Option.some.inj (_root_.SetTheory.SignSeq.at_of_lt hγz ▸ ha)
          have hp : sw.seq (Ordinal.ToType.mk ⟨γ, hγw⟩) = _root_.SetTheory.Sign.plus :=
            Option.some.inj (_root_.SetTheory.SignSeq.at_of_lt hγw ▸ hb)
          have hpre_eq : sz.prefix γ = sw.prefix γ :=
            _root_.SetTheory.SignSeq.ext_iff_at.mpr fun δ ↦ by
              rw [_root_.SetTheory.SignSeq.at_prefix, _root_.SetTheory.SignSeq.at_prefix]
              split_ifs with hδγ
              · exact hpre δ hδγ
              · rfl
          let j' : {k : sz.len.ToType // sz.seq k = _root_.SetTheory.Sign.minus} :=
            ⟨Ordinal.ToType.mk ⟨γ, hγz⟩, hm⟩
          let j : Pz.RightMoves :=
            (Equiv.cast (_root_.SetTheory.SignSeq.rightMoves_toPGame sz)).symm j'
          have hmv := _root_.SetTheory.PGame.moveRight_of_eq_mk
            (_root_.SetTheory.SignSeq.toPGame_def sz)
            (_root_.SetTheory.SignSeq.rightMoves_toPGame sz) j
          rw [Equiv.apply_symm_apply] at hmv
          have hord : (Ordinal.ToType.mk ⟨γ, hγz⟩).toOrd.1 = γ :=
            congrArg Subtype.val (Ordinal.ToType.mk.symm_apply_apply ⟨γ, hγz⟩)
          have hmk_eq : _root_.SetTheory.Surreal.mk (Pz.moveRight j) = (sw.prefix γ).toSurreal := by
            rw [← hpre_eq, _root_.SetTheory.SignSeq.toSurreal_def]
            exact surreal_mk_congr (by simpa [j', hord] using hmv)
          have hw_gt : (sw.prefix γ).toSurreal < w :=
            hsw_eq ▸ _root_.SetTheory.SignSeq.strictMono_toSurreal
              (_root_.SetTheory.SignSeq.prefix_lt_of_eq_plus hγw hp)
          exact ((hw.2 _ ⟨j, rfl⟩).trans (hmk_eq.trans_lt hw_gt)).false
    exact (_root_.SetTheory.Surreal.simplicity_birthday_le hz_fits_z hz_min).2
      (kruskalIndex ysub) hky_fits_z hbd1

/-- Gonshor's `ω`-tower index bijection `{y : Surreal.{u} // 0 < y} ≃o Surreal.{u}`. -/
noncomputable def kruskalIndexOrderIso :
    {y : _root_.SetTheory.Surreal.{u} // 0 < y} ≃o _root_.SetTheory.Surreal.{u} where
  toEquiv := Equiv.ofBijective kruskalIndex
    ⟨kruskalIndex_strictMono.injective, kruskalIndex_surjective⟩
  map_rel_iff' := kruskalIndex_strictMono.le_iff_le

/-- Forward application of `kruskalIndexOrderIso` is `kruskalIndex`. -/
@[simp]
theorem kruskalIndexOrderIso_apply (y : {y : _root_.SetTheory.Surreal.{u} // 0 < y}) :
    kruskalIndexOrderIso.{u} y = kruskalIndex y := by rfl

/-! ### Explicit Evaluations at `n ≥ 1`, `ω^1`, and `ω^(-1)` -/

private theorem toPGame_natCast_succ_equiv (n : ℕ) :
    ((n + 1 : ℕ) : Ordinal.{u}).toPGame.Equiv ((n : Ordinal.{u}).toPGame + 1) := by
  refine Nat.strongRecOn n fun k ih ↦ _root_.SetTheory.PGame.equiv_iff_le_and_ge.mpr ⟨?_, ?_⟩
  · refine _root_.SetTheory.PGame.le_of_forall_lf (fun i ↦ ?_)
      (_root_.SetTheory.PGame.forall_rightMoves_add.mpr ⟨isEmptyElim, isEmptyElim⟩)
    rw [Ordinal.toPGame_moveLeft']
    have hi : (Ordinal.toLeftMovesToPGame ((k + 1 : ℕ) : Ordinal.{u}) i).1 <
        ((k + 1 : ℕ) : Ordinal.{u}) :=
      (Ordinal.toLeftMovesToPGame ((k + 1 : ℕ) : Ordinal.{u}) i).2
    obtain ⟨m, hm⟩ := Ordinal.eq_natCast_of_le_natCast hi.le
    have hmk : m ≤ k := Nat.lt_succ_iff.mp (Nat.cast_lt.mp (hm ▸ hi))
    have hle : (m : Ordinal.{u}).toPGame ≤ (k : Ordinal.{u}).toPGame + 0 :=
      (Ordinal.toPGame_le_iff.mpr (Nat.cast_le.mpr hmk)).trans
        (_root_.SetTheory.PGame.add_zero_equiv (k : Ordinal.{u}).toPGame).symm.le
    refine _root_.SetTheory.PGame.lf_of_le_moveLeft
      (i := _root_.SetTheory.PGame.toLeftMovesAdd.symm (Sum.inr default)) ?_
    simpa only [hm, _root_.SetTheory.PGame.add_moveLeft_inr,
      _root_.SetTheory.PGame.one_moveLeft] using hle
  · refine _root_.SetTheory.PGame.le_of_forall_lf
      (_root_.SetTheory.PGame.forall_leftMoves_add.mpr ⟨fun i ↦ ?_, fun i' ↦ ?_⟩) isEmptyElim
    · rw [_root_.SetTheory.PGame.add_moveLeft_inl, Ordinal.toPGame_moveLeft']
      have hi : (Ordinal.toLeftMovesToPGame (k : Ordinal.{u}) i).1 < (k : Ordinal.{u}) :=
        (Ordinal.toLeftMovesToPGame (k : Ordinal.{u}) i).2
      obtain ⟨m, hm⟩ := Ordinal.eq_natCast_of_le_natCast hi.le
      have hmk : m < k := Nat.cast_lt.mp (hm ▸ hi)
      have hm1 : ((m + 1 : ℕ) : Ordinal.{u}) < ((k + 1 : ℕ) : Ordinal.{u}) :=
        Nat.cast_lt.mpr (Nat.add_lt_add_right hmk 1)
      refine _root_.SetTheory.PGame.lf_of_le_moveLeft
        (i := (Ordinal.toLeftMovesToPGame ((k + 1 : ℕ) : Ordinal.{u})).symm ⟨_, hm1⟩) ?_
      rw [hm, Ordinal.toPGame_moveLeft]
      exact (ih m hmk).symm.le
    · rw [_root_.SetTheory.PGame.add_moveLeft_inr, _root_.SetTheory.PGame.one_moveLeft]
      have hk1 : (k : Ordinal.{u}) < ((k + 1 : ℕ) : Ordinal.{u}) :=
        Nat.cast_lt.mpr (Nat.lt_succ_self k)
      refine _root_.SetTheory.PGame.lf_of_le_moveLeft
        (i := (Ordinal.toLeftMovesToPGame ((k + 1 : ℕ) : Ordinal.{u})).symm ⟨_, hk1⟩) ?_
      rw [Ordinal.toPGame_moveLeft]
      exact (_root_.SetTheory.PGame.add_zero_equiv (k : Ordinal.{u}).toPGame).le

private theorem ordinal_natCast_toSurreal (n : ℕ) :
    ((n : Ordinal.{u})).toSurreal = (n : _root_.SetTheory.Surreal.{u}) := by
  induction n with
  | zero => simp [Ordinal.toSurreal_zero]
  | succ k ih =>
    have hEq := toPGame_natCast_succ_equiv.{u} k
    have hmk : ((k + 1 : ℕ) : Ordinal.{u}).toSurreal =
        ((k : Ordinal.{u})).toSurreal + 1 := by
      rw [Ordinal.toSurreal_def, Ordinal.toSurreal_def, ← _root_.SetTheory.Surreal.mk_one,
        ← _root_.SetTheory.Surreal.mk_add]
      exact _root_.SetTheory.Surreal.mk_eq_mk.mpr hEq
    rw [hmk, ih, Nat.cast_succ]

private theorem signSeq_le_ordinal_toSignSeq_len (s : _root_.SetTheory.SignSeq.{u}) :
    s ≤ s.len.toSignSeq := by
  by_contra hlt; rw [not_le] at hlt
  obtain ⟨γ, _, hdiff⟩ := _root_.SetTheory.SignSeq.lt_iff.mp hlt
  by_cases hγ : γ < s.len
  · have hat : s.len.toSignSeq.at γ = some _root_.SetTheory.Sign.plus :=
      _root_.SetTheory.SignSeq.at_of_lt (show γ < s.len.toSignSeq.len from hγ)
    rw [hat] at hdiff
    rcases _root_.SetTheory.SignSeq.optLt_iff.mp hdiff with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
  · have hle : s.len ≤ γ := not_lt.mp hγ
    rw [_root_.SetTheory.SignSeq.at_of_le (show s.len.toSignSeq.len ≤ γ from hle),
      _root_.SetTheory.SignSeq.at_of_le hle] at hdiff
    rcases _root_.SetTheory.SignSeq.optLt_iff.mp hdiff with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> cases h

private theorem surreal_le_birthday_toSurreal (w : _root_.SetTheory.Surreal.{u}) :
    w ≤ w.birthday.toSurreal := by
  let sw := _root_.SetTheory.SignSeq.toSurrealOrderIso.symm w
  have hsw : sw.toSurreal = w := by
    rw [← _root_.SetTheory.SignSeq.toSurrealOrderIso_apply, OrderIso.apply_symm_apply]
  have hlen : sw.len = w.birthday := _root_.SetTheory.Surreal.birthday_toSurrealOrderIso_symm w
  have hle := _root_.SetTheory.SignSeq.strictMono_toSurreal.monotone
    (signSeq_le_ordinal_toSignSeq_len sw)
  rwa [hsw, hlen, Ordinal.toSurreal_toSignSeq] at hle

private theorem kruskalSeq_natCast :
    ∀ n : ℕ, 1 ≤ n →
      kruskalSeq.{u} ((n : Ordinal.{u}).toSignSeq) = (n : _root_.SetTheory.Surreal.{u}) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    let yn : {y : _root_.SetTheory.Surreal.{u} // 0 < y} :=
      ⟨(n : _root_.SetTheory.Surreal.{u}), Nat.cast_pos.mpr (by omega)⟩
    have hval : omegaVal yn = 0 := by
      refine omegaVal_eq_of_isAppreciablePos ?_
      rw [neg_zero, _root_.SetTheory.Surreal.omegaMap_zero, mul_one]
      refine ⟨n, hn, ?_, le_rfl⟩
      have hge1 : (1 : _root_.SetTheory.Surreal.{u}) ≤ (n : _root_.SetTheory.Surreal.{u}) := by
        exact_mod_cast hn
      exact (inv_le_one_of_one_le₀ hge1).trans hge1
    let so := (n : Ordinal.{u}).toSignSeq
    have hso_eq : so.toSurreal = yn.1 := by
      rw [Ordinal.toSurreal_toSignSeq, ordinal_natCast_toSurreal]
    have hso_pos : 0 < so.toSurreal := hso_eq ▸ yn.2
    have hspec := (kruskalSeq_spec_of_len_le so.len).1 so hso_pos le_rfl
    let L := kruskalLeftSet so hso_pos (fun t _ ↦ kruskalSeq.{u} t)
    let R := kruskalRightSet so (fun t _ ↦ kruskalSeq.{u} t)
    have hsub : (⟨so.toSurreal, hso_pos⟩ : {w : _root_.SetTheory.Surreal.{u} // 0 < w}) = yn :=
      Subtype.ext hso_eq
    have hn_fits : (n : _root_.SetTheory.Surreal.{u}).Fits L R := by
      refine _root_.SetTheory.Surreal.fits_iff.mpr ⟨?_, ?_⟩
      · rintro _ ⟨_ | ⟨i, _, hpos_i⟩, rfl⟩
        · rw [hsub, hval]; exact yn.2
        · obtain ⟨⟨α, hα⟩, rfl⟩ := Ordinal.ToType.mk.surjective i
          have hord : (Ordinal.ToType.mk ⟨α, hα⟩).toOrd.1 = α :=
            congrArg Subtype.val (Ordinal.ToType.mk.symm_apply_apply ⟨α, hα⟩)
          have hαn : α < (n : Ordinal.{u}) := hα
          obtain ⟨m, rfl⟩ := Ordinal.eq_natCast_of_le_natCast hαn.le
          have hmn : m < n := Nat.cast_lt.mp hαn
          have hpre : so.prefix (m : Ordinal.{u}) = (m : Ordinal.{u}).toSignSeq :=
            Ordinal.prefix_toSignSeq hαn.le
          have hm_pos : 0 < (m : _root_.SetTheory.Surreal.{u}) := by
            simpa [hord, hpre, Ordinal.toSurreal_toSignSeq, ordinal_natCast_toSurreal] using hpos_i
          have hm1 : 1 ≤ m := by
            have h0 : 0 < m := Nat.cast_pos.mp hm_pos
            omega
          change kruskalSeq.{u} (so.prefix (Ordinal.ToType.mk ⟨_, hα⟩).toOrd.1) < n
          rw [hord, hpre, ih m hmn hm1]
          exact_mod_cast hmn
      · rintro _ ⟨⟨_, hm⟩, rfl⟩
        cases hm
    have hn_min : ∀ w : _root_.SetTheory.Surreal.{u}, w.Fits L R →
        (n : _root_.SetTheory.Surreal.{u}).birthday ≤ w.birthday := by
      intro w hw_raw
      have hw := _root_.SetTheory.Surreal.fits_iff.mp hw_raw
      have hbn : (n : _root_.SetTheory.Surreal.{u}).birthday = (n : Ordinal.{u}) := by
        rw [← ordinal_natCast_toSurreal, Ordinal.birthday_toSurreal]
      rw [hbn]
      by_contra hlt; rw [not_le] at hlt
      obtain ⟨m, hm_eq⟩ := Ordinal.eq_natCast_of_le_natCast hlt.le
      have hmn : m < n := Nat.cast_lt.mp (hm_eq ▸ hlt)
      have hw_le : w ≤ (m : _root_.SetTheory.Surreal.{u}) := by
        have h1 := surreal_le_birthday_toSurreal w
        rwa [hm_eq, ordinal_natCast_toSurreal] at h1
      rcases eq_or_ne m 0 with rfl | hm0
      · have h0_lt : (0 : _root_.SetTheory.Surreal.{u}) < w := by
          have hmem := hw.1 _ ⟨Sum.inl (ULift.up ()), rfl⟩
          rwa [hsub, hval] at hmem
        exact (h0_lt.trans_le (by simpa using hw_le)).false
      · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
        have hm_lt : (m : Ordinal.{u}) < so.len := Nat.cast_lt.mpr hmn
        let im := Ordinal.ToType.mk ⟨(m : Ordinal.{u}), hm_lt⟩
        have hord : im.toOrd.1 = (m : Ordinal.{u}) :=
          congrArg Subtype.val (Ordinal.ToType.mk.symm_apply_apply ⟨(m : Ordinal.{u}), hm_lt⟩)
        have hpre : so.prefix (m : Ordinal.{u}) = (m : Ordinal.{u}).toSignSeq :=
          Ordinal.prefix_toSignSeq (Nat.cast_le.mpr hmn.le)
        have hm_pos : 0 < (so.prefix im.toOrd.1).toSurreal := by
          rw [hord, hpre, Ordinal.toSurreal_toSignSeq, ordinal_natCast_toSurreal]
          exact Nat.cast_pos.mpr (by omega)
        have hmem := hw.1 _ ⟨Sum.inr ⟨im, rfl, hm_pos⟩, rfl⟩
        change kruskalSeq.{u} (so.prefix im.toOrd.1) < w at hmem
        rw [hord, hpre, ih m hmn hm1] at hmem
        exact (hmem.trans_le hw_le).false
    exact (_root_.SetTheory.Surreal.simplicity_birthday_le hn_fits hn_min).2 _
      hspec.2.1 (hspec.2.2.1 n hn_fits)

/-- For every integer `n ≥ 1`, `kruskalIndex n = n`. -/
theorem kruskalIndex_natCast (n : ℕ) (hn : 1 ≤ n) :
    kruskalIndex ⟨(n : _root_.SetTheory.Surreal.{u}), Nat.cast_pos.mpr (by omega)⟩ = n := by
  have hs : _root_.SetTheory.SignSeq.toSurrealOrderIso.symm (n : _root_.SetTheory.Surreal.{u}) =
      (n : Ordinal.{u}).toSignSeq := by
    apply _root_.SetTheory.SignSeq.strictMono_toSurreal.injective
    rw [← _root_.SetTheory.SignSeq.toSurrealOrderIso_apply, OrderIso.apply_symm_apply,
      Ordinal.toSurreal_toSignSeq, ordinal_natCast_toSurreal]
  change kruskalSeq.{u} (_root_.SetTheory.SignSeq.toSurrealOrderIso.symm
    (n : _root_.SetTheory.Surreal.{u})) = n
  rw [hs]
  exact kruskalSeq_natCast n hn

/-- At Conway's `ω = omegaMap 1`, `kruskalIndex (ω^1) = ω^1`. -/
theorem kruskalIndex_omega :
    kruskalIndex ⟨_root_.SetTheory.Surreal.omegaMap (1 : _root_.SetTheory.Surreal.{u}),
      _root_.SetTheory.Surreal.omegaMap_pos (1 : _root_.SetTheory.Surreal.{u})⟩ =
      _root_.SetTheory.Surreal.omegaMap (1 : _root_.SetTheory.Surreal.{u}) := by
  let yw : {y : _root_.SetTheory.Surreal.{u} // 0 < y} :=
    ⟨_root_.SetTheory.Surreal.omegaMap 1, _root_.SetTheory.Surreal.omegaMap_pos 1⟩
  have hsw_to : (Ordinal.omega0 : Ordinal.{u}).toSignSeq.toSurreal =
      _root_.SetTheory.Surreal.omegaMap 1 := by
    have h1 := Ordinal.toSurreal_toSignSeq_omega0_opow.{u} 1
    rwa [Ordinal.opow_one, Ordinal.toSurreal_one] at h1
  have hsw : _root_.SetTheory.SignSeq.toSurrealOrderIso.symm
      (_root_.SetTheory.Surreal.omegaMap (1 : _root_.SetTheory.Surreal.{u})) =
      (Ordinal.omega0 : Ordinal.{u}).toSignSeq := by
    apply _root_.SetTheory.SignSeq.strictMono_toSurreal.injective
    rw [← _root_.SetTheory.SignSeq.toSurrealOrderIso_apply, OrderIso.apply_symm_apply, hsw_to]
  let so := (Ordinal.omega0 : Ordinal.{u}).toSignSeq
  have hso_pos : 0 < so.toSurreal := hsw_to ▸ yw.2
  have hspec := (kruskalSeq_spec_of_len_le so.len).1 so hso_pos le_rfl
  let L := kruskalLeftSet so hso_pos (fun t _ ↦ kruskalSeq.{u} t)
  let R := kruskalRightSet so (fun t _ ↦ kruskalSeq.{u} t)
  have hsub : (⟨so.toSurreal, hso_pos⟩ : {w : _root_.SetTheory.Surreal.{u} // 0 < w}) = yw :=
    Subtype.ext hsw_to
  have hw_fits :
      (_root_.SetTheory.Surreal.omegaMap (1 : _root_.SetTheory.Surreal.{u})).Fits L R := by
    refine _root_.SetTheory.Surreal.fits_iff.mpr ⟨?_, ?_⟩
    · rintro _ ⟨_ | ⟨i, _, hpos_i⟩, rfl⟩
      · rw [hsub, omegaVal_omegaMap]
        have h1 : _root_.SetTheory.Surreal.omegaMap (0 : _root_.SetTheory.Surreal.{u}) <
            _root_.SetTheory.Surreal.omegaMap 1 :=
          _root_.SetTheory.Surreal.omegaMap_lt_omegaMap_iff.mpr zero_lt_one
        rwa [_root_.SetTheory.Surreal.omegaMap_zero] at h1
      · obtain ⟨⟨α, hα⟩, rfl⟩ := Ordinal.ToType.mk.surjective i
        have hord : (Ordinal.ToType.mk ⟨α, hα⟩).toOrd.1 = α :=
          congrArg Subtype.val (Ordinal.ToType.mk.symm_apply_apply ⟨α, hα⟩)
        obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.mp (show α < Ordinal.omega0 from hα)
        have hpre : so.prefix (m : Ordinal.{u}) = (m : Ordinal.{u}).toSignSeq :=
          Ordinal.prefix_toSignSeq (Ordinal.natCast_lt_omega0 m).le
        have hm_pos : 0 < (m : _root_.SetTheory.Surreal.{u}) := by
          simpa [hord, hpre, Ordinal.toSurreal_toSignSeq, ordinal_natCast_toSurreal] using hpos_i
        have hm1 : 1 ≤ m := by
          have h0 : 0 < m := Nat.cast_pos.mp hm_pos
          omega
        change kruskalSeq.{u} (so.prefix (Ordinal.ToType.mk ⟨_, hα⟩).toOrd.1) < _
        rw [hord, hpre, kruskalSeq_natCast m hm1]
        have hdom := _root_.SetTheory.Surreal.rat_mul_omegaMap_lt_of_lt (m : ℚ)
          (zero_lt_one : (0 : _root_.SetTheory.Surreal.{u}) < 1)
        rwa [_root_.SetTheory.Surreal.omegaMap_zero, mul_one, Rat.cast_natCast] at hdom
    · rintro _ ⟨⟨_, hm⟩, rfl⟩
      cases hm
  have hw_min : ∀ w : _root_.SetTheory.Surreal.{u}, w.Fits L R →
      (_root_.SetTheory.Surreal.omegaMap (1 : _root_.SetTheory.Surreal.{u})).birthday ≤
        w.birthday := by
    intro w hw_raw
    have hw := _root_.SetTheory.Surreal.fits_iff.mp hw_raw
    have hbw : (_root_.SetTheory.Surreal.omegaMap (1 : _root_.SetTheory.Surreal.{u})).birthday =
        Ordinal.omega0 := by
      rw [← hsw_to, Ordinal.toSurreal_toSignSeq, Ordinal.birthday_toSurreal]
    rw [hbw]
    by_contra hlt; rw [not_le] at hlt
    obtain ⟨m, hm_eq⟩ := Ordinal.lt_omega0.mp hlt
    have hw_le : w ≤ (m : _root_.SetTheory.Surreal.{u}) := by
      have h1 := surreal_le_birthday_toSurreal w
      rwa [hm_eq, ordinal_natCast_toSurreal] at h1
    have hm1_lt : ((m + 1 : ℕ) : Ordinal.{u}) < so.len := Ordinal.natCast_lt_omega0 (m + 1)
    have hord : (Ordinal.ToType.mk ⟨((m + 1 : ℕ) : Ordinal.{u}), hm1_lt⟩).toOrd.1 =
        ((m + 1 : ℕ) : Ordinal.{u}) :=
      congrArg Subtype.val (Ordinal.ToType.mk.symm_apply_apply ⟨_, hm1_lt⟩)
    have hpre : so.prefix ((m + 1 : ℕ) : Ordinal.{u}) = ((m + 1 : ℕ) : Ordinal.{u}).toSignSeq :=
      Ordinal.prefix_toSignSeq hm1_lt.le
    have hm_pos : 0 < (so.prefix
        (Ordinal.ToType.mk ⟨((m + 1 : ℕ) : Ordinal.{u}), hm1_lt⟩).toOrd.1).toSurreal := by
      rw [hord, hpre, Ordinal.toSurreal_toSignSeq, ordinal_natCast_toSurreal]
      exact Nat.cast_pos.mpr (Nat.succ_pos m)
    have hmem := hw.1 _
      ⟨Sum.inr ⟨Ordinal.ToType.mk ⟨((m + 1 : ℕ) : Ordinal.{u}), hm1_lt⟩, rfl, hm_pos⟩, rfl⟩
    change kruskalSeq.{u}
      (so.prefix (Ordinal.ToType.mk ⟨((m + 1 : ℕ) : Ordinal.{u}), hm1_lt⟩).toOrd.1) < w at hmem
    rw [hord, hpre, kruskalSeq_natCast (m + 1) (by omega)] at hmem
    have hlt_succ : (m : _root_.SetTheory.Surreal.{u}) <
        ((m + 1 : ℕ) : _root_.SetTheory.Surreal.{u}) := by
      exact_mod_cast Nat.lt_succ_self m
    exact (hmem.trans_le (hw_le.trans hlt_succ.le)).false
  change kruskalSeq.{u} (_root_.SetTheory.SignSeq.toSurrealOrderIso.symm
    (_root_.SetTheory.Surreal.omegaMap 1)) = _
  rw [hsw]
  exact (_root_.SetTheory.Surreal.simplicity_birthday_le hw_fits hw_min).2 _
    hspec.2.1 (hspec.2.2.1 _ hw_fits)

private theorem prefix_plusMinusSeq_one_add (η α : Ordinal.{u}) (hα : α ≤ η) :
    (_root_.SetTheory.SignSeq.plusMinusSeq η).prefix (1 + α) =
      _root_.SetTheory.SignSeq.plusMinusSeq α := by
  refine _root_.SetTheory.SignSeq.ext_iff_at.mpr fun β ↦ ?_
  rw [_root_.SetTheory.SignSeq.at_prefix]; split_ifs with hβ
  · rcases eq_or_ne β 0 with rfl | hβ0
    · rw [_root_.SetTheory.SignSeq.at_plusMinusSeq_zero,
        _root_.SetTheory.SignSeq.at_plusMinusSeq_zero]
    · have h1 : 1 ≤ β := by
        simpa [Order.succ_eq_add_one] using Order.succ_le_of_lt (pos_iff_ne_zero.mpr hβ0)
      have hsub : β - 1 < α := by
        by_contra hge
        have hle : 1 + α ≤ β := by
          calc
            1 + α ≤ 1 + (β - 1) := add_le_add_right (not_lt.mp hge) 1
            _ = β := Ordinal.add_sub_cancel_of_le h1
        exact hle.not_gt hβ
      nth_rw 1 [← Ordinal.add_sub_cancel_of_le h1]
      nth_rw 2 [← Ordinal.add_sub_cancel_of_le h1]
      rw [_root_.SetTheory.SignSeq.at_plusMinusSeq_one_add η (β - 1) (hsub.trans_le hα),
        _root_.SetTheory.SignSeq.at_plusMinusSeq_one_add α (β - 1) hsub]
  · exact (_root_.SetTheory.SignSeq.at_plusMinusSeq_of_le (not_lt.mp hβ)).symm

/-- At Conway's infinitesimal `ω^(-1) = omegaMap (-1)`, `kruskalIndex (ω^(-1)) = 0`. -/
theorem kruskalIndex_omegaInv :
    kruskalIndex ⟨_root_.SetTheory.Surreal.omegaMap (-1 : _root_.SetTheory.Surreal.{u}),
      _root_.SetTheory.Surreal.omegaMap_pos (-1 : _root_.SetTheory.Surreal.{u})⟩ = 0 := by
  let yinv : {y : _root_.SetTheory.Surreal.{u} // 0 < y} :=
    ⟨_root_.SetTheory.Surreal.omegaMap (-1), _root_.SetTheory.Surreal.omegaMap_pos (-1)⟩
  have hsinv_to : (_root_.SetTheory.SignSeq.negOmegaSeq (1 : Ordinal.{u})).toSurreal =
      _root_.SetTheory.Surreal.omegaMap (-1) := by
    have h1 := _root_.SetTheory.SignSeq.toSurreal_negOmegaSeq.{u} 1
    rwa [Ordinal.toSurreal_one] at h1
  have hsinv : _root_.SetTheory.SignSeq.toSurrealOrderIso.symm
      (_root_.SetTheory.Surreal.omegaMap (-1 : _root_.SetTheory.Surreal.{u})) =
      _root_.SetTheory.SignSeq.negOmegaSeq (1 : Ordinal.{u}) := by
    apply _root_.SetTheory.SignSeq.strictMono_toSurreal.injective
    rw [← _root_.SetTheory.SignSeq.toSurrealOrderIso_apply, OrderIso.apply_symm_apply, hsinv_to]
  let so := _root_.SetTheory.SignSeq.negOmegaSeq (1 : Ordinal.{u})
  have hso_pos : 0 < so.toSurreal := hsinv_to ▸ yinv.2
  have hspec := (kruskalSeq_spec_of_len_le so.len).1 so hso_pos le_rfl
  let L := kruskalLeftSet so hso_pos (fun t _ ↦ kruskalSeq.{u} t)
  let R := kruskalRightSet so (fun t _ ↦ kruskalSeq.{u} t)
  have hsub : (⟨so.toSurreal, hso_pos⟩ : {w : _root_.SetTheory.Surreal.{u} // 0 < w}) = yinv :=
    Subtype.ext hsinv_to
  have h0_fits : (0 : _root_.SetTheory.Surreal.{u}).Fits L R := by
    refine _root_.SetTheory.Surreal.fits_iff.mpr ⟨?_, ?_⟩
    · rintro _ ⟨_ | ⟨i, hp, hpos_i⟩, rfl⟩
      · rw [hsub, omegaVal_omegaMap]
        exact neg_lt_zero.mpr zero_lt_one
      · obtain ⟨⟨α, hα⟩, rfl⟩ := Ordinal.ToType.mk.surjective i
        have hord : (Ordinal.ToType.mk ⟨α, hα⟩).toOrd.1 = α :=
          congrArg Subtype.val (Ordinal.ToType.mk.symm_apply_apply ⟨α, hα⟩)
        have hα0 : α = 0 := by
          by_contra hne0
          have h1 : 1 ≤ α := by
            simpa [Order.succ_eq_add_one] using Order.succ_le_of_lt (pos_iff_ne_zero.mpr hne0)
          have hlen_eq : so.len = 1 + Ordinal.omega0 * 1 := rfl
          have hsub_lt : α - 1 < Ordinal.omega0 * 1 := by
            by_contra hge
            have hle : 1 + Ordinal.omega0 * 1 ≤ α := by
              calc
                1 + Ordinal.omega0 * 1 ≤ 1 + (α - 1) := add_le_add_right (not_lt.mp hge) 1
                _ = α := Ordinal.add_sub_cancel_of_le h1
            exact hle.not_gt (hlen_eq ▸ hα)
          have hat := _root_.SetTheory.SignSeq.at_negOmegaSeq_one_add 1 (α - 1) hsub_lt
          rw [Ordinal.add_sub_cancel_of_le h1, _root_.SetTheory.SignSeq.at_of_lt hα, hp] at hat
          cases hat
        have hpre0 : (so.prefix 0).toSurreal = 0 := by
          have hlen0 : (so.prefix 0).len = 0 :=
            _root_.SetTheory.SignSeq.len_prefix_of_le zero_le
          have heq : so.prefix 0 = (0 : Ordinal.{u}).toSignSeq :=
            _root_.SetTheory.SignSeq.ext_of_toOrd hlen0
              fun γ hγ _ ↦ (not_lt.mpr zero_le (hlen0 ▸ hγ)).elim
          rw [heq, Ordinal.toSurreal_toSignSeq, Ordinal.toSurreal_zero]
        rw [hord, hα0, hpre0] at hpos_i
        exact (lt_irrefl _ hpos_i).elim
    · rintro _ ⟨⟨j, hm⟩, rfl⟩
      obtain ⟨⟨β, hβ⟩, rfl⟩ := Ordinal.ToType.mk.surjective j
      have hord : (Ordinal.ToType.mk ⟨β, hβ⟩).toOrd.1 = β :=
        congrArg Subtype.val (Ordinal.ToType.mk.symm_apply_apply ⟨β, hβ⟩)
      have hβ0 : β ≠ 0 := by
        rintro rfl
        have hat := _root_.SetTheory.SignSeq.at_negOmegaSeq_zero (1 : Ordinal.{u})
        rw [_root_.SetTheory.SignSeq.at_of_lt hβ, hm] at hat
        cases hat
      have h1 : 1 ≤ β := by
        simpa [Order.succ_eq_add_one] using Order.succ_le_of_lt (pos_iff_ne_zero.mpr hβ0)
      have hlen_eq : so.len = 1 + Ordinal.omega0 * 1 := rfl
      have hsub_lt : β - 1 < Ordinal.omega0 * 1 := by
        by_contra hge
        have hle : 1 + Ordinal.omega0 * 1 ≤ β := by
          calc
            1 + Ordinal.omega0 * 1 ≤ 1 + (β - 1) := add_le_add_right (not_lt.mp hge) 1
            _ = β := Ordinal.add_sub_cancel_of_le h1
        exact hle.not_gt (hlen_eq ▸ hβ)
      have hsub_w : β - 1 < Ordinal.omega0 := by simpa using hsub_lt
      obtain ⟨k, hk⟩ := Ordinal.lt_omega0.mp hsub_w
      have hβ_eq : β = 1 + (k : Ordinal.{u}) := by
        rw [← hk, Ordinal.add_sub_cancel_of_le h1]
      have hpre_eq : so.prefix β = _root_.SetTheory.SignSeq.plusMinusSeq (k : Ordinal.{u}) := by
        change (_root_.SetTheory.SignSeq.plusMinusSeq (Ordinal.omega0 * 1)).prefix β = _
        rw [hβ_eq]
        exact prefix_plusMinusSeq_one_add _ _ (by simp [(Ordinal.natCast_lt_omega0 k).le])
      have hv_eq : (so.prefix β).toSurreal =
          (2 : _root_.SetTheory.Surreal.{u}) ^ (-(k : ℤ)) := by
        have hpm := _root_.SetTheory.SignSeq.toSurreal_plusMinusSeq.{u} 0 k
        rw [mul_zero, zero_add, Ordinal.toSurreal_zero, neg_zero,
          _root_.SetTheory.Surreal.omegaMap_zero, mul_one] at hpm
        rw [hpre_eq, hpm]
      have hv_pos : 0 < (so.prefix β).toSurreal := prefix_pos_of_minus hso_pos hβ hm
      have hseq_v : _root_.SetTheory.SignSeq.toSurrealOrderIso.symm (so.prefix β).toSurreal =
          so.prefix β := by
        apply _root_.SetTheory.SignSeq.strictMono_toSurreal.injective
        rw [← _root_.SetTheory.SignSeq.toSurrealOrderIso_apply, OrderIso.apply_symm_apply]
      have hval_0 : omegaVal ⟨(so.prefix β).toSurreal, hv_pos⟩ = 0 := by
        have hsub_v : (⟨(so.prefix β).toSurreal, hv_pos⟩ :
            {w : _root_.SetTheory.Surreal.{u} // 0 < w}) =
            ⟨(2 : _root_.SetTheory.Surreal.{u}) ^ (-(k : ℤ)), two_zpow_pos _⟩ :=
          Subtype.ext hv_eq
        rw [hsub_v, omegaVal_two_neg_pow k]
      change 0 < kruskalSeq.{u} (so.prefix (Ordinal.ToType.mk ⟨β, hβ⟩).toOrd.1)
      rw [hord, ← hseq_v, ← hval_0]
      exact omegaVal_lt_kruskalIndex ⟨(so.prefix β).toSurreal, hv_pos⟩
  have h0_min : ∀ w : _root_.SetTheory.Surreal.{u}, w.Fits L R →
      (0 : _root_.SetTheory.Surreal.{u}).birthday ≤ w.birthday := by
    intro w _
    rw [← Ordinal.toSurreal_zero, Ordinal.birthday_toSurreal]
    exact zero_le
  change kruskalSeq.{u} (_root_.SetTheory.SignSeq.toSurrealOrderIso.symm
    (_root_.SetTheory.Surreal.omegaMap (-1 : _root_.SetTheory.Surreal.{u}))) = 0
  rw [hsinv]
  exact (_root_.SetTheory.Surreal.simplicity_birthday_le h0_fits h0_min).2 _
    hspec.2.1 (hspec.2.2.1 0 h0_fits)

end PaperLib.SetTheory.Surreal
