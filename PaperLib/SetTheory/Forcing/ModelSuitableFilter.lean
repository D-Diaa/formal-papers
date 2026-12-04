/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.SetTheory.Forcing.ModelUltrafilter
public import PaperLib.Order.Filter.SuitableFilter

/-!
# Internal Encoding of Filters on `ω` and Suitable Filter Witnesses in `ZFClass`

This module defines the canonical `ZFSet` encoding `ZFSet.natFilter F` of a filter `F : Filter ℕ`
on `Ordinal.omega0.toZFSet`, relates external filter properties (`NeBot`, `IsFree`, `Ultrafilter`,
and `Filter.IsSuitable`) to their internal `ZFClass` counterparts in `(Set.univ : ZFClass.{u})`,
and provides positive and negative sharpness witnesses for `ZFClass.IsModelSuitableFilter`. All
results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `ZFSet.natFilter`: internal `ZFSet` encoding of a filter `F : Filter ℕ` inside
  `Ordinal.omega0.toZFSet.powerset`.

## Main results

* `ZFSet.natFilter_def`, `ZFSet.mem_natFilter_iff`: unfolding and membership characterization of
  `ZFSet.natFilter`.
* `ZFClass.isModelProperFilterOn_univ_natFilter_iff`: `IsModelProperFilterOn` on `natFilter F`
  iff `F.NeBot`.
* `ZFClass.isModelFreeFilterOn_univ_natFilter_iff`: `IsModelFreeFilterOn` on `natFilter F` iff
  `F.IsFree`.
* `ZFClass.isModelUltrafilterOn_univ_natFilter`: every `U : Ultrafilter ℕ` encodes to an
  internal ultrafilter on `ω` in `Set.univ`.
* `ZFClass.isModelSuitableFilter_univ_natFilter_iff`: `IsModelSuitableFilter` on `natFilter F`
  in `Set.univ` iff `F.NeBot ∧ F.IsSuitable`.
* `ZFClass.isModelSuitableFilter_hyperfilter_univ`,
  `ZFClass.not_isModelSuitableFilter_cofinite_univ`: positive and negative sharpness witnesses for
  `ZFClass.IsModelSuitableFilter`.

## References

* W. W. Comfort and S. Negrepontis, *The Theory of Ultrafilters*, Die Grundlehren der
  mathematischen Wissenschaften **211**, Springer, 1974, `doi:10.1007/978-3-642-65780-1`.
* K. Kunen, *Set Theory: An Introduction to Independence Proofs*, Studies in Logic and the
  Foundations of Mathematics **102**, North-Holland, 1980,
  `doi:10.1016/s0049-237x(08)x7037-5`, `ISBN 978-0-444-85400-1`.
* E. L. Wimmers, *The Shelah P-point independence theorem*, Israel Journal of Mathematics **43**
  (1982), no. 1, 28–48, `doi:10.1007/bf02761683`.

## Tags

forcing, ultrafilter, suitable filter, ZFSet, ZFClass, hyperfilter, cofinite filter
-/

public section

open Filter Set

universe u

namespace ZFSet

/-- Internal `ZFSet` encoding of a filter `F : Filter ℕ` on `Ordinal.omega0.toZFSet`. -/
@[expose] noncomputable def natFilter (F : Filter ℕ) : ZFSet.{u} :=
  Ordinal.omega0.toZFSet.powerset.sep fun A ↦
    {n : ℕ | (n : Ordinal.{u}).toZFSet ∈ A} ∈ F

/-- Definitional unfolding of `ZFSet.natFilter`. -/
theorem natFilter_def (F : Filter ℕ) :
    natFilter.{u} F = Ordinal.omega0.toZFSet.powerset.sep fun A ↦
      {n : ℕ | (n : Ordinal.{u}).toZFSet ∈ A} ∈ F := by
  rfl

/-- Membership characterization for `ZFSet.natFilter`. -/
@[simp]
theorem mem_natFilter_iff {F : Filter ℕ} {A : ZFSet.{u}} :
    A ∈ natFilter.{u} F ↔
      A ⊆ Ordinal.omega0.toZFSet ∧ {n : ℕ | (n : Ordinal.{u}).toZFSet ∈ A} ∈ F := by
  rw [natFilter, mem_sep, mem_powerset]

end ZFSet

namespace ZFClass

section ModelSuitableWitnesses

variable {u}

private theorem nat_toZFSet_mem_omega (n : ℕ) :
    (n : Ordinal.{u}).toZFSet ∈ Ordinal.omega0.toZFSet :=
  Ordinal.mem_toZFSet_iff.mpr ⟨(n : Ordinal.{u}), Ordinal.natCast_lt_omega0 n, rfl⟩

private theorem nat_toZFSet_inj {m n : ℕ}
    (h : (m : Ordinal.{u}).toZFSet = (n : Ordinal.{u}).toZFSet) : m = n :=
  Nat.cast_inj.mp (Ordinal.toZFSet_injective h)

private theorem mem_omega_exists_nat {x : ZFSet.{u}} (hx : x ∈ Ordinal.omega0.toZFSet) :
    ∃ n : ℕ, (n : Ordinal.{u}).toZFSet = x := by
  obtain ⟨α, hα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hα
  exact ⟨n, rfl⟩

private theorem nat_mem_omega_sdiff_singleton_eq (n : ℕ) :
    {k : ℕ | (k : Ordinal.{u}).toZFSet ∈
      Ordinal.omega0.toZFSet \ {(n : Ordinal.{u}).toZFSet}} = ({n} : Set ℕ)ᶜ := by
  ext k
  simp only [Set.mem_ofPred_eq, ZFSet.mem_sdiff, ZFSet.mem_singleton, Set.mem_compl_iff,
    Set.mem_singleton_iff]
  exact ⟨fun ⟨_, hne⟩ heq ↦ hne (heq ▸ rfl),
    fun hne ↦ ⟨nat_toZFSet_mem_omega k, fun heq ↦ hne (nat_toZFSet_inj heq)⟩⟩

private noncomputable def zfMkFunc (A B : ZFSet.{u}) (g : ZFSet.{u} → ZFSet.{u}) : ZFSet.{u} :=
  (A.prod B).sep fun z ↦ ∃ a ∈ A, z = ZFSet.pair a (g a)

private theorem zfMkFunc_isFunc {A B : ZFSet.{u}} {g : ZFSet.{u} → ZFSet.{u}}
    (hg : ∀ a ∈ A, g a ∈ B) : ZFSet.IsFunc A B (zfMkFunc A B g) := by
  refine ⟨ZFSet.sep_subset, fun a ha ↦ ⟨g a, ?_, ?_⟩⟩
  · exact ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨ha, hg a ha⟩, a, ha, rfl⟩
  · intro w hw
    obtain ⟨_, a', _, hpair⟩ := ZFSet.mem_sep.mp hw
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp hpair
    rfl

private theorem zfApp_zfMkFunc {A B : ZFSet.{u}} {g : ZFSet.{u} → ZFSet.{u}}
    (hg : ∀ a ∈ A, g a ∈ B) {a : ZFSet.{u}} (ha : a ∈ A) :
    (zfMkFunc A B g).zfApp a = g a :=
  ZFSet.zfApp_eq_of_pair_mem (zfMkFunc_isFunc hg).isZFPartialFunc
    (ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨ha, hg a ha⟩, a, ha, rfl⟩)

private theorem zfApp_mem_codomain {A B f a : ZFSet.{u}}
    (hf : ZFSet.IsFunc A B f) (ha : a ∈ A) : f.zfApp a ∈ B := by
  obtain ⟨w, hw, _⟩ := hf.2 a ha
  rw [ZFSet.zfApp_eq_of_pair_mem hf.isZFPartialFunc hw]
  exact (ZFSet.pair_mem_prod.mp (hf.1 hw)).2

private theorem pair_zfApp_mem_isFunc {A B f a : ZFSet.{u}}
    (hf : ZFSet.IsFunc A B f) (ha : a ∈ A) : ZFSet.pair a (f.zfApp a) ∈ f := by
  obtain ⟨w, hw, _⟩ := hf.2 a ha
  rwa [ZFSet.zfApp_eq_of_pair_mem hf.isZFPartialFunc hw]

private noncomputable def natSetToZF (S : Set ℕ) : ZFSet.{u} :=
  Ordinal.omega0.toZFSet.sep fun x ↦ ∃ n ∈ S, x = (n : Ordinal.{u}).toZFSet

private theorem mem_natSetToZF_iff {S : Set ℕ} {n : ℕ} :
    (n : Ordinal.{u}).toZFSet ∈ natSetToZF S ↔ n ∈ S := by
  rw [natSetToZF, ZFSet.mem_sep]
  exact ⟨fun ⟨_, m, hm, hmn⟩ ↦ (nat_toZFSet_inj hmn) ▸ hm,
    fun hn ↦ ⟨nat_toZFSet_mem_omega n, n, hn, rfl⟩⟩

private theorem natSetToZF_mem_natFilter_iff {F : Filter ℕ} {S : Set ℕ} :
    natSetToZF.{u} S ∈ ZFSet.natFilter.{u} F ↔ S ∈ F := by
  rw [ZFSet.mem_natFilter_iff]
  have hset : {n : ℕ | (n : Ordinal.{u}).toZFSet ∈ natSetToZF.{u} S} = S := by
    ext n; exact mem_natSetToZF_iff
  rw [hset]
  exact and_iff_right ZFSet.sep_subset

private theorem empty_ne_singleton_empty : (∅ : ZFSet.{u}) ≠ ({∅} : ZFSet.{u}) := by
  intro h
  have hm : (∅ : ZFSet.{u}) ∈ ({∅} : ZFSet.{u}) := ZFSet.mem_singleton.mpr rfl
  rw [← h] at hm
  exact ZFSet.notMem_empty ∅ hm

private noncomputable def bitToZF (b : Bool) : ZFSet.{u} :=
  cond b ({∅} : ZFSet.{u}) ∅

private noncomputable def zfToBit (z : ZFSet.{u}) : Bool := by
  classical
  exact if z = ({∅} : ZFSet.{u}) then true else false

private theorem bitToZF_mem_two {b : Bool} : bitToZF.{u} b ∈ ({∅, {∅}} : ZFSet.{u}) := by
  cases b <;> simp [bitToZF]

private theorem zfToBit_bitToZF (b : Bool) : zfToBit (bitToZF.{u} b) = b := by
  cases b <;> simp [zfToBit, bitToZF, empty_ne_singleton_empty]

private theorem bitToZF_zfToBit {z : ZFSet.{u}} (hz : z ∈ ({∅, {∅}} : ZFSet.{u})) :
    bitToZF (zfToBit z) = z := by
  simp only [ZFSet.mem_insert_iff, ZFSet.mem_singleton] at hz
  rcases hz with rfl | rfl <;> simp [bitToZF, zfToBit, empty_ne_singleton_empty]

private noncomputable def zfBitWords : ZFSet.{u} :=
  (Ordinal.omega0.toZFSet.prod ({∅, {∅}} : ZFSet.{u})).powerset.sep fun σ ↦
    ∃ n : ℕ, 0 < n ∧ ZFSet.IsFunc (n : Ordinal.{u}).toZFSet ({∅, {∅}} : ZFSet.{u}) σ

private noncomputable def natWordToZF (σ : Filter.NonemptyBitWord) : ZFSet.{u} :=
  ((σ.1.length : Ordinal.{u}).toZFSet.prod ({∅, {∅}} : ZFSet.{u})).sep fun z ↦
    ∃ i : Fin σ.1.length, z = ZFSet.pair (i.1 : Ordinal.{u}).toZFSet (bitToZF (σ.1[i.1]))

private theorem mem_natWordToZF_iff {σ : Filter.NonemptyBitWord} {z : ZFSet.{u}} :
    z ∈ natWordToZF.{u} σ ↔ ∃ i : Fin σ.1.length,
      z = ZFSet.pair (i.1 : Ordinal.{u}).toZFSet (bitToZF (σ.1[i.1])) := by
  rw [natWordToZF, ZFSet.mem_sep, and_iff_right_iff_imp]
  rintro ⟨i, rfl⟩
  exact ZFSet.pair_mem_prod.mpr
    ⟨Ordinal.mem_toZFSet_iff.mpr ⟨(i.1 : Ordinal.{u}), Nat.cast_lt.mpr i.2, rfl⟩,
      bitToZF_mem_two⟩

private theorem natWordToZF_isFunc (σ : Filter.NonemptyBitWord) :
    ZFSet.IsFunc (σ.1.length : Ordinal.{u}).toZFSet ({∅, {∅}} : ZFSet.{u})
      (natWordToZF σ) := by
  refine ⟨ZFSet.sep_subset, fun a ha ↦ ?_⟩
  obtain ⟨α, hα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
  obtain ⟨i, rfl⟩ := Ordinal.lt_omega0.mp (lt_trans hα (Ordinal.natCast_lt_omega0 _))
  have hi : i < σ.1.length := Nat.cast_lt.mp hα
  refine ⟨bitToZF (σ.1[i]'hi), mem_natWordToZF_iff.mpr ⟨⟨i, hi⟩, rfl⟩, fun w hw ↦ ?_⟩
  obtain ⟨j, hj⟩ := mem_natWordToZF_iff.mp hw
  obtain ⟨hji, rfl⟩ := ZFSet.pair_inj.mp hj
  obtain rfl := nat_toZFSet_inj hji
  rfl

private theorem zfApp_natWordToZF (σ : Filter.NonemptyBitWord) {i : ℕ} (hi : i < σ.1.length) :
    (natWordToZF σ).zfApp (i : Ordinal.{u}).toZFSet = bitToZF (σ.1[i]'hi) :=
  ZFSet.zfApp_eq_of_pair_mem (natWordToZF_isFunc σ).isZFPartialFunc
    (mem_natWordToZF_iff.mpr ⟨⟨i, hi⟩, rfl⟩)

private theorem isFunc_word_mem_words {n : ℕ} (hn : 0 < n) {w : ZFSet.{u}}
    (hw : ZFSet.IsFunc (n : Ordinal.{u}).toZFSet ({∅, {∅}} : ZFSet.{u}) w) :
    w ∈ zfBitWords.{u} := by
  rw [zfBitWords, ZFSet.mem_sep, ZFSet.mem_powerset]
  refine ⟨fun z hz ↦ ?_, n, hn, hw⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.mp (hw.1 hz)
  obtain ⟨α, hα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
  exact ZFSet.pair_mem_prod.mpr
    ⟨Ordinal.mem_toZFSet_iff.mpr ⟨α, lt_trans hα (Ordinal.natCast_lt_omega0 n), rfl⟩, hb⟩

private theorem natWordToZF_mem_words (σ : Filter.NonemptyBitWord) :
    natWordToZF.{u} σ ∈ zfBitWords.{u} :=
  isFunc_word_mem_words (List.length_pos_iff.mpr σ.2) (natWordToZF_isFunc σ)

private noncomputable def zfToNatWord (w : ZFSet.{u}) (n : ℕ) (hn : 0 < n) :
    Filter.NonemptyBitWord :=
  ⟨List.ofFn fun i : Fin n ↦ zfToBit (w.zfApp (i.1 : Ordinal.{u}).toZFSet), by simp [hn.ne']⟩

private theorem zfToNatWord_length (w : ZFSet.{u}) (n : ℕ) (hn : 0 < n) :
    (zfToNatWord w n hn).1.length = n := by
  simp [zfToNatWord]

private theorem natWordToZF_zfToNatWord {w : ZFSet.{u}} {n : ℕ} (hn : 0 < n)
    (hw : ZFSet.IsFunc (n : Ordinal.{u}).toZFSet ({∅, {∅}} : ZFSet.{u}) w) :
    natWordToZF (zfToNatWord w n hn) = w := by
  refine ZFSet.ext fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
  · obtain ⟨i, rfl⟩ := mem_natWordToZF_iff.mp hz
    have hi : i.1 < n := by simpa [zfToNatWord] using i.2
    have hai : (i.1 : Ordinal.{u}).toZFSet ∈ (n : Ordinal.{u}).toZFSet :=
      Ordinal.mem_toZFSet_iff.mpr ⟨(i.1 : Ordinal.{u}), Nat.cast_lt.mpr hi, rfl⟩
    simp only [zfToNatWord, List.getElem_ofFn]
    rw [bitToZF_zfToBit (zfApp_mem_codomain hw hai)]
    exact pair_zfApp_mem_isFunc hw hai
  · obtain ⟨a, ha, b, _, rfl⟩ := ZFSet.mem_prod.mp (hw.1 hz)
    obtain ⟨α, hα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
    obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp (lt_trans hα (Ordinal.natCast_lt_omega0 n))
    have hk : k < n := Nat.cast_lt.mp hα
    have hb : b = w.zfApp (k : Ordinal.{u}).toZFSet :=
      (ZFSet.zfApp_eq_of_pair_mem hw.isZFPartialFunc hz).symm
    refine mem_natWordToZF_iff.mpr ⟨⟨k, by simpa [zfToNatWord] using hk⟩, ?_⟩
    simp only [zfToNatWord, List.getElem_ofFn, ← hb]
    rw [hb, bitToZF_zfToBit (zfApp_mem_codomain hw ha)]

private theorem natWordToZF_injective : Function.Injective (natWordToZF.{u}) := by
  intro σ τ h
  have hlen_le : ∀ s t : Filter.NonemptyBitWord, natWordToZF.{u} s = natWordToZF.{u} t →
      s.1.length ≤ t.1.length := fun s t hst ↦ by
    by_contra hlt
    have hlt' : t.1.length < s.1.length := Nat.lt_of_not_le hlt
    have hin : ZFSet.pair (t.1.length : Ordinal.{u}).toZFSet
        (bitToZF (s.1[t.1.length]'hlt')) ∈ natWordToZF.{u} s :=
      mem_natWordToZF_iff.mpr ⟨⟨t.1.length, hlt'⟩, rfl⟩
    rw [hst] at hin
    obtain ⟨j, hj⟩ := mem_natWordToZF_iff.mp hin
    have hjeq := nat_toZFSet_inj (ZFSet.pair_inj.mp hj).1
    omega
  have hlen : σ.1.length = τ.1.length := le_antisymm (hlen_le σ τ h) (hlen_le τ σ h.symm)
  refine Subtype.ext (List.ext_get hlen fun i hi₁ hi₂ ↦ ?_)
  have h1 := zfApp_natWordToZF σ hi₁
  have h2 := zfApp_natWordToZF τ hi₂
  rw [h, h2] at h1
  simpa [zfToBit_bitToZF] using (congrArg zfToBit h1).symm

private theorem zfRestrict_nat_eq_natWordToZF {f : ZFSet.{u}}
    (hf : ZFSet.IsFunc Ordinal.omega0.toZFSet ({∅, {∅}} : ZFSet.{u}) f) (m : ℕ) :
    f.zfRestrict ((m + 1 : ℕ) : Ordinal.{u}).toZFSet =
      natWordToZF (Filter.bitPrefix (fun n ↦ zfToBit (f.zfApp (n : Ordinal.{u}).toZFSet)) m) := by
  have hm : ((m + 1 : ℕ) : Ordinal.{u}).toZFSet ⊆ Ordinal.omega0.toZFSet := fun x hx ↦ by
    obtain ⟨α, hα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
    exact Ordinal.mem_toZFSet_iff.mpr ⟨α, lt_trans hα (Ordinal.natCast_lt_omega0 _), rfl⟩
  have hr : ZFSet.IsFunc ((m + 1 : ℕ) : Ordinal.{u}).toZFSet ({∅, {∅}} : ZFSet.{u})
      (f.zfRestrict ((m + 1 : ℕ) : Ordinal.{u}).toZFSet) := by
    refine ⟨fun z hz ↦ ?_, fun a ha ↦ ?_⟩
    · obtain ⟨hzf, x, hx, y, rfl⟩ := ZFSet.mem_zfRestrict_iff.mp hz
      obtain ⟨_, _, _, hy, heq⟩ := ZFSet.mem_prod.mp (hf.1 hzf)
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp heq
      exact ZFSet.pair_mem_prod.mpr ⟨hx, hy⟩
    · refine ⟨f.zfApp a, ZFSet.mem_zfRestrict_iff.mpr
        ⟨pair_zfApp_mem_isFunc hf (hm ha), a, ha, f.zfApp a, rfl⟩, fun w hw ↦ ?_⟩
      exact (hf.2 a (hm ha)).unique (ZFSet.mem_zfRestrict_iff.mp hw).1
        (pair_zfApp_mem_isFunc hf (hm ha))
  rw [← natWordToZF_zfToNatWord (Nat.succ_pos m) hr]
  congr 1
  refine Subtype.ext (List.ext_get (by simp [zfToNatWord]) fun i hi₁ hi₂ ↦ ?_)
  have hi : i < m + 1 := by simpa [zfToNatWord] using hi₁
  have hai : (i : Ordinal.{u}).toZFSet ∈ ((m + 1 : ℕ) : Ordinal.{u}).toZFSet :=
    Ordinal.mem_toZFSet_iff.mpr ⟨(i : Ordinal.{u}), Nat.cast_lt.mpr hi, rfl⟩
  have hmem : ZFSet.pair (i : Ordinal.{u}).toZFSet (f.zfApp (i : Ordinal.{u}).toZFSet) ∈
      f.zfRestrict ((m + 1 : ℕ) : Ordinal.{u}).toZFSet :=
    ZFSet.mem_zfRestrict_iff.mpr ⟨pair_zfApp_mem_isFunc hf (nat_toZFSet_mem_omega i),
      _, hai, _, rfl⟩
  have happ := ZFSet.zfApp_eq_of_pair_mem hr.isZFPartialFunc hmem
  simp only [zfToNatWord, Filter.bitPrefix_def, List.get_eq_getElem, List.getElem_ofFn]
  exact congrArg zfToBit happ

/-- Characterization of `ZFClass.IsModelProperFilterOn` for `ZFSet.natFilter F` in `Set.univ`. -/
theorem isModelProperFilterOn_univ_natFilter_iff {F : Filter ℕ} :
    IsModelProperFilterOn (Set.univ : ZFClass.{u})
        (ZFSet.natFilter F) Ordinal.omega0.toZFSet ↔ F.NeBot := by
  rw [Filter.neBot_iff, ne_eq, ← Filter.empty_mem_iff_bot]
  refine ⟨fun h hemp ↦ h.2 ?_, fun hne ↦ ⟨⟨trivial, trivial, fun A hA ↦ ?_, ?_, ?_, ?_⟩, ?_⟩⟩
  · exact ZFSet.mem_natFilter_iff.mpr ⟨ZFSet.empty_subset _, by simpa using hemp⟩
  · exact mem_powersetM_iff.mpr ⟨(ZFSet.mem_natFilter_iff.mp hA).1, trivial⟩
  · exact ZFSet.mem_natFilter_iff.mpr ⟨Subset.rfl, by simp⟩
  · intro A hA B hB hAB
    rw [ZFSet.mem_natFilter_iff] at hA ⊢
    exact ⟨(mem_powersetM_iff.mp hB).1,
      Filter.mem_of_superset hA.2 fun n (hn : (n : Ordinal.{u}).toZFSet ∈ A) ↦ hAB hn⟩
  · intro A hA B hB
    rw [ZFSet.mem_natFilter_iff] at hA hB ⊢
    refine ⟨fun _ hx ↦ hA.1 (ZFSet.mem_inter.mp hx).1, ?_⟩
    convert Filter.inter_mem hA.2 hB.2 using 1
    ext n
    simp [ZFSet.mem_inter]
  · intro h0
    exact hne (by simpa using (ZFSet.mem_natFilter_iff.mp h0).2)

/-- Characterization of `ZFClass.IsModelFreeFilterOn` for `ZFSet.natFilter F` in `Set.univ`. -/
theorem isModelFreeFilterOn_univ_natFilter_iff {F : Filter ℕ} :
    IsModelFreeFilterOn (Set.univ : ZFClass.{u})
        (ZFSet.natFilter F) Ordinal.omega0.toZFSet ↔ F.IsFree := by
  rw [isModelFreeFilterOn_iff, isModelProperFilterOn_univ_natFilter_iff, Filter.isFree_iff]
  refine ⟨fun ⟨hne, hmem⟩ ↦ ⟨hne, Filter.le_cofinite_iff_compl_singleton_mem.mpr fun n ↦ ?_⟩,
      fun ⟨hne, hle⟩ ↦ ⟨hne, fun x hx ↦ ?_⟩⟩
  · have h := (ZFSet.mem_natFilter_iff.mp (hmem _ (nat_toZFSet_mem_omega n))).2
    rwa [nat_mem_omega_sdiff_singleton_eq n] at h
  · obtain ⟨n, rfl⟩ := mem_omega_exists_nat hx
    refine ZFSet.mem_natFilter_iff.mpr ⟨fun _ h ↦ (ZFSet.mem_sdiff.mp h).1, ?_⟩
    rw [nat_mem_omega_sdiff_singleton_eq n]
    exact hle (Filter.mem_cofinite.mpr (by simp))

/-- Every ultrafilter `U : Ultrafilter ℕ` yields an internal ultrafilter on `ω` in `Set.univ`. -/
theorem isModelUltrafilterOn_univ_natFilter (U : Ultrafilter ℕ) :
    IsModelUltrafilterOn (Set.univ : ZFClass.{u})
      (ZFSet.natFilter (U : Filter ℕ)) Ordinal.omega0.toZFSet := by
  refine ⟨isModelProperFilterOn_univ_natFilter_iff.mpr U.neBot, fun A hA ↦ ?_⟩
  rcases U.mem_or_compl_mem {n : ℕ | (n : Ordinal.{u}).toZFSet ∈ A} with h | h
  · exact .inl (ZFSet.mem_natFilter_iff.mpr ⟨(mem_powersetM_iff.mp hA).1, h⟩)
  · have hset : {n : ℕ | (n : Ordinal.{u}).toZFSet ∈ Ordinal.omega0.toZFSet \ A} =
        ({n : ℕ | (n : Ordinal.{u}).toZFSet ∈ A})ᶜ := by
      ext n
      simp only [Set.mem_ofPred_eq, ZFSet.mem_sdiff, Set.mem_compl_iff]
      exact ⟨fun ⟨_, hn⟩ ↦ hn, fun hn ↦ ⟨nat_toZFSet_mem_omega n, hn⟩⟩
    exact .inr (ZFSet.mem_natFilter_iff.mpr
      ⟨fun _ hx ↦ (ZFSet.mem_sdiff.mp hx).1, by rwa [hset]⟩)

private noncomputable def decodeZFBitWord (w : ZFSet.{u}) : Filter.NonemptyBitWord := by
  classical
  exact if h : ∃ σ, natWordToZF.{u} σ = w then Classical.choose h else ⟨[false], by simp⟩

private theorem decodeZFBitWord_natWordToZF (σ : Filter.NonemptyBitWord) :
    decodeZFBitWord (natWordToZF.{u} σ) = σ := by
  classical
  dsimp only [decodeZFBitWord]
  split_ifs with h
  · exact natWordToZF_injective (Classical.choose_spec h)
  · exact (h ⟨σ, rfl⟩).elim

private theorem wordIndex_zfToNatWord_lt_of_zf_lt {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    {σ τ : ZFSet.{u}} (hlt : k < l ∨ (k = l ∧ ∃ i < k,
      σ.zfApp (i : Ordinal.{u}).toZFSet = ∅ ∧
      τ.zfApp (i : Ordinal.{u}).toZFSet = ({∅} : ZFSet.{u}) ∧
      ∀ j < i, σ.zfApp (j : Ordinal.{u}).toZFSet = τ.zfApp (j : Ordinal.{u}).toZFSet)) :
    Filter.wordIndex (zfToNatWord σ k hk) < Filter.wordIndex (zfToNatWord τ l hl) := by
  simp only [Filter.wordIndex_lt_iff, zfToNatWord_length]
  rcases hlt with hkl | ⟨rfl, i, hik, hi0, hi1, hj⟩
  · exact .inl hkl
  · refine .inr ⟨rfl, i, by simp [hik], by simp [hik], ?_, ?_, ?_⟩
    · simp [zfToNatWord, zfToBit, hi0, empty_ne_singleton_empty]
    · simp [zfToNatWord, zfToBit, hi1]
    · intro j hji
      simp only [zfToNatWord, List.getElem_ofFn, zfToBit]
      rw [hj j hji]

private theorem isModelSuitableFilter_univ_natFilter_mp {F : Filter ℕ}
    (h : IsModelSuitableFilter (Set.univ : ZFClass.{u})
      (ZFSet.natFilter F) Ordinal.omega0.toZFSet) :
    F.NeBot ∧ F.IsSuitable := by
  classical
  -- Step 1: Extract properness and package an arbitrary `Filter.BinaryTree F` as internal maps.
  rw [isModelSuitableFilter_iff] at h
  refine ⟨(isModelProperFilterOn_univ_natFilter_iff (F := F)).mp h.1,
    Filter.isSuitable_iff.mpr fun T ↦ ?_⟩
  let W₀ := zfMkFunc zfBitWords (ZFSet.natFilter F) fun w ↦ natSetToZF (T.fst (decodeZFBitWord w))
  let W₁ := zfMkFunc zfBitWords (ZFSet.natFilter F) fun w ↦ natSetToZF (T.snd (decodeZFBitWord w))
  have hW₀_app : ∀ {w}, w ∈ zfBitWords.{u} →
      W₀.zfApp w = natSetToZF (T.fst (decodeZFBitWord w)) := fun hw ↦
    zfApp_zfMkFunc (fun _ _ ↦ natSetToZF_mem_natFilter_iff.mpr (T.fst_mem _)) hw
  have hW₁_app : ∀ {w}, w ∈ zfBitWords.{u} →
      W₁.zfApp w = natSetToZF (T.snd (decodeZFBitWord w)) := fun hw ↦
    zfApp_zfMkFunc (fun _ _ ↦ natSetToZF_mem_natFilter_iff.mpr (T.snd_mem _)) hw
  -- Step 2: Apply internal suitability to `(W₀, W₁)` to obtain an internal branch `f`.
  obtain ⟨f, _, hf_fn, hbr⟩ := h.2 W₀ W₁ trivial trivial
    ⟨zfMkFunc_isFunc fun _ _ ↦ natSetToZF_mem_natFilter_iff.mpr (T.fst_mem _),
      zfMkFunc_isFunc fun _ _ ↦ natSetToZF_mem_natFilter_iff.mpr (T.snd_mem _)⟩
    (fun w hw x hx ↦ by
      rw [hW₁_app hw] at hx; rw [hW₀_app hw]
      obtain ⟨n, rfl⟩ := mem_omega_exists_nat (ZFSet.sep_subset hx)
      exact mem_natSetToZF_iff.mpr (T.snd_subset_fst _ (mem_natSetToZF_iff.mp hx)))
    (fun k l hk hl σ τ hσ hτ hlt x hx ↦ by
      have hwσ := isFunc_word_mem_words hk hσ
      have hwτ := isFunc_word_mem_words hl hτ
      rw [hW₀_app hwτ, ← natWordToZF_zfToNatWord hl hτ, decodeZFBitWord_natWordToZF] at hx
      rw [hW₁_app hwσ, ← natWordToZF_zfToNatWord hk hσ, decodeZFBitWord_natWordToZF]
      obtain ⟨m, rfl⟩ := mem_omega_exists_nat (ZFSet.sep_subset hx)
      exact mem_natSetToZF_iff.mpr
        (T.fst_subset_snd_of_lt (wordIndex_zfToNatWord_lt_of_zf_lt hk hl hlt)
          (mem_natSetToZF_iff.mp hx)))
    (fun x hx ↦ by
      obtain ⟨n, rfl⟩ := mem_omega_exists_nat hx
      have hnot : n ∉ ⋂ σ : Filter.NonemptyBitWord, T.fst σ := by
        rw [T.inter_empty]; exact Set.notMem_empty _
      simp only [Set.mem_iInter, not_forall] at hnot
      obtain ⟨σ, hσ⟩ := hnot
      refine ⟨natWordToZF σ, natWordToZF_mem_words σ, ?_⟩
      rw [hW₀_app (natWordToZF_mem_words σ), decodeZFBitWord_natWordToZF]
      exact fun hm ↦ hσ (mem_natSetToZF_iff.mp hm))
  -- Step 3: Decode `f` to `b : ℕ → Bool` and transport branch-zero membership back to `F`.
  let b : ℕ → Bool := fun n ↦ zfToBit (f.zfApp (n : Ordinal.{u}).toZFSet)
  refine ⟨b, Filter.mem_of_superset (ZFSet.mem_natFilter_iff.mp hbr).2 fun n hn ↦ ?_⟩
  obtain ⟨_, m, hmpos, hm1, hm0⟩ := ZFSet.mem_sep.mp (Set.mem_ofPred_eq.mp hn)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hmpos.ne'
  rw [Filter.BinaryTree.mem_branchZero_iff]
  refine ⟨k, ?_, ?_⟩
  · rw [zfRestrict_nat_eq_natWordToZF hf_fn k,
      hW₁_app (natWordToZF_mem_words _), decodeZFBitWord_natWordToZF] at hm1
    exact mem_natSetToZF_iff.mp hm1
  · rw [zfRestrict_nat_eq_natWordToZF hf_fn (k + 1),
      hW₀_app (natWordToZF_mem_words _), decodeZFBitWord_natWordToZF] at hm0
    exact fun hm ↦ hm0 (mem_natSetToZF_iff.mpr hm)

private theorem isModelSuitableFilter_univ_natFilter_mpr {F : Filter ℕ}
    (h : F.NeBot ∧ F.IsSuitable) :
    IsModelSuitableFilter (Set.univ : ZFClass.{u})
      (ZFSet.natFilter F) Ordinal.omega0.toZFSet := by
  classical
  rcases h with ⟨hne, hsuit⟩
  rw [isModelSuitableFilter_iff, isModelProperFilterOn_univ_natFilter_iff]
  refine ⟨hne, fun W₀ W₁ _ _ ⟨hW₀_fn, hW₁_fn⟩ hsub hlt hemp ↦ ?_⟩
  -- Step 1: Pull `(W₀, W₁)` back along `n ↦ ň` to an external `Filter.BinaryTree F`.
  let T : Filter.BinaryTree F :=
    { fst := fun σ ↦ {n : ℕ | (n : Ordinal.{u}).toZFSet ∈ W₀.zfApp (natWordToZF σ)}
      snd := fun σ ↦ {n : ℕ | (n : Ordinal.{u}).toZFSet ∈ W₁.zfApp (natWordToZF σ)}
      fst_mem := fun σ ↦ (ZFSet.mem_natFilter_iff.mp
        (zfApp_mem_codomain hW₀_fn (natWordToZF_mem_words σ))).2
      snd_mem := fun σ ↦ (ZFSet.mem_natFilter_iff.mp
        (zfApp_mem_codomain hW₁_fn (natWordToZF_mem_words σ))).2
      snd_subset_fst := fun σ n (hx : (n : Ordinal.{u}).toZFSet ∈ W₁.zfApp (natWordToZF σ)) ↦
        hsub (natWordToZF σ) (natWordToZF_mem_words σ) hx
      fst_subset_snd_of_lt := fun {σ τ} hσt n
          (hx : (n : Ordinal.{u}).toZFSet ∈ W₀.zfApp (natWordToZF τ)) ↦ by
        rw [Filter.wordIndex_lt_iff] at hσt
        refine hlt σ.1.length τ.1.length (List.length_pos_iff.mpr σ.2)
          (List.length_pos_iff.mpr τ.2) (natWordToZF σ) (natWordToZF τ)
          (natWordToZF_isFunc σ) (natWordToZF_isFunc τ) ?_ hx
        rcases hσt with hlen | ⟨hlen, i, hi1, hi2, h0, h1, hj⟩
        · exact .inl hlen
        · refine .inr ⟨hlen, i, hi1, ?_, ?_, ?_⟩
          · rw [zfApp_natWordToZF σ hi1, h0]; rfl
          · rw [zfApp_natWordToZF τ hi2, h1]; rfl
          · intro j hji
            rw [zfApp_natWordToZF σ (lt_trans hji hi1), zfApp_natWordToZF τ (lt_trans hji hi2),
              hj j hji]
      inter_empty := by
        ext n
        simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
          not_forall]
        obtain ⟨w, hw, hnot⟩ := hemp (n : Ordinal.{u}).toZFSet (nat_toZFSet_mem_omega n)
        obtain ⟨_, k, hkpos, hkfn⟩ := ZFSet.mem_sep.mp hw
        refine ⟨zfToNatWord w k hkpos, ?_⟩
        rwa [natWordToZF_zfToNatWord hkpos hkfn] }
  -- Step 2: Obtain a branch `b` from `hsuit T` and encode it as an internal function `f`.
  obtain ⟨b, hb⟩ := (Filter.isSuitable_iff.mp hsuit) T
  let f := zfMkFunc Ordinal.omega0.toZFSet ({∅, {∅}} : ZFSet.{u}) fun x ↦
    if ∃ n : ℕ, (n : Ordinal.{u}).toZFSet = x ∧ b n = true then ({∅} : ZFSet.{u}) else ∅
  have hf_fn : ZFSet.IsFunc Ordinal.omega0.toZFSet ({∅, {∅}} : ZFSet.{u}) f :=
    zfMkFunc_isFunc fun _ _ ↦ by split_ifs <;> simp
  have hf_app : ∀ n : ℕ, f.zfApp (n : Ordinal.{u}).toZFSet = bitToZF (b n) := fun n ↦ by
    rw [zfApp_zfMkFunc (fun _ _ ↦ by split_ifs <;> simp) (nat_toZFSet_mem_omega n)]
    by_cases hbn : b n = true
    · have hex : ∃ m : ℕ, (m : Ordinal.{u}).toZFSet = (n : Ordinal.{u}).toZFSet ∧ b m = true :=
        ⟨n, rfl, hbn⟩
      simp [bitToZF, hbn, hex]
    · have hnex : ¬ ∃ m : ℕ, (m : Ordinal.{u}).toZFSet = (n : Ordinal.{u}).toZFSet ∧
          b m = true := by
        rintro ⟨m, hm, hmt⟩; exact hbn (nat_toZFSet_inj hm ▸ hmt)
      simp [bitToZF, Bool.eq_false_iff.mpr hbn, hnex]
  have hb_eq : (fun n : ℕ ↦ zfToBit (f.zfApp (n : Ordinal.{u}).toZFSet)) = b := by
    funext n; simp [hf_app n, zfToBit_bitToZF]
  refine ⟨f, trivial, hf_fn, ZFSet.mem_natFilter_iff.mpr ⟨ZFSet.sep_subset, ?_⟩⟩
  refine Filter.mem_of_superset hb fun n hn ↦ ?_
  obtain ⟨k, hk1, hk0⟩ := Filter.BinaryTree.mem_branchZero_iff.mp hn
  rw [Set.mem_ofPred_eq, ZFSet.mem_sep]
  refine ⟨nat_toZFSet_mem_omega n, k + 1, Nat.succ_pos k, ?_, ?_⟩
  · rwa [zfRestrict_nat_eq_natWordToZF hf_fn k, hb_eq]
  · rwa [zfRestrict_nat_eq_natWordToZF hf_fn (k + 1), hb_eq]

/-- Equivalence between `ZFClass.IsModelSuitableFilter` on `ZFSet.natFilter F` in `Set.univ`
and `F.NeBot ∧ F.IsSuitable`. -/
theorem isModelSuitableFilter_univ_natFilter_iff {F : Filter ℕ} :
    IsModelSuitableFilter (Set.univ : ZFClass.{u})
        (ZFSet.natFilter F) Ordinal.omega0.toZFSet ↔
      F.NeBot ∧ F.IsSuitable :=
  ⟨isModelSuitableFilter_univ_natFilter_mp, isModelSuitableFilter_univ_natFilter_mpr⟩

/-- Positive witness: in `Set.univ`, the hyperfilter on `ℕ` yields an internal free
ultrafilter on `ω` that is internally suitable. -/
theorem isModelSuitableFilter_hyperfilter_univ :
    IsModelSuitableFilter (Set.univ : ZFClass.{u})
      (ZFSet.natFilter (Filter.hyperfilter ℕ : Filter ℕ)) Ordinal.omega0.toZFSet :=
  isModelSuitableFilter_univ_natFilter_iff.mpr
    ⟨(Filter.hyperfilter ℕ).neBot, (Filter.hyperfilter ℕ).isSuitable⟩

/-- Negative witness: in `Set.univ`, the cofinite filter on `ℕ` is an internal free proper filter
on `ω` that fails `ZFClass.IsModelSuitableFilter`. -/
theorem not_isModelSuitableFilter_cofinite_univ :
    ¬ IsModelSuitableFilter (Set.univ : ZFClass.{u})
      (ZFSet.natFilter (Filter.cofinite : Filter ℕ)) Ordinal.omega0.toZFSet := fun h ↦
  Filter.not_isSuitable_cofinite (isModelSuitableFilter_univ_natFilter_iff.mp h).2

end ModelSuitableWitnesses

end ZFClass
