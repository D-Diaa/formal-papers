module

public import PaperLib.ModelTheory.Algebra.TameHenselianPCFCore.TameAKEStep

import PaperLib.ModelTheory.Algebra.TameHenselianPCFCore.OstrowskiTame
import Mathlib.ModelTheory.Skolem

/-!
# Initialization, Value-Group, and Immediate Extension Steps for Equal-Characteristic-Zero AKE

This module develops symmetry and countable colimits of `PartialIso` states, proves the
initialization (`exists_partialIso_init`), value-group enlargement (`exists_partialIso_extend_val`),
and immediate pseudo-Cauchy extension (`exists_partialIso_extend_immediate`) steps for the
equal-characteristic-zero Ax–Kochen–Ershov back-and-forth construction, all under standard Lean
axioms.
-/

public section

universe u v w

open FirstOrder FirstOrder.Language IsLocalRing Polynomial ValuationSubring Cardinal

open FirstOrder.ValuedField
open PaperLib.ValuationSubring

namespace PaperLib.FirstOrder.ValuedField

/-! ### 1. Characteristic-Zero, Power-Chain, and `PartialIso` Structural Helpers -/

section Helpers

private abbrev RStr (R : Type*) [_root_.CommRing R] : Language.ring.Structure R :=
  (FirstOrder.Ring.compatibleRingOfRing R).toStructure

/-- A valued field whose residue field has characteristic zero has characteristic zero. -/
theorem charZero_of_charZero_residueField {K : Type u} [_root_.Field K]
    (A : ValuationSubring K) [CharZero (ResidueField A)] : CharZero K := by
  have _ : CharZero A := charZero_of_ringHom (residue A)
  refine ⟨fun m n h ↦ Nat.cast_injective (R := A) (Subtype.val_injective ?_)⟩
  simpa only [SubringClass.coe_natCast] using h

private lemma pow_factorial_chain {K : Type*} [_root_.CommMonoid K] (γ : ℕ → K)
    (h : ∀ k, (γ (k + 1)) ^ (k + 1) = γ k) : ∀ k, (γ k) ^ k.factorial = γ 0
  | 0 => by simp
  | k + 1 => by rw [Nat.factorial_succ, pow_mul, h k]; exact pow_factorial_chain γ h k

private lemma pow_ratio_chain {K : Type*} [_root_.CommMonoid K] (γ : ℕ → K)
    (h : ∀ k, (γ (k + 1)) ^ (k + 1) = γ k) {k m : ℕ} (hkm : k ≤ m) :
    ∃ q : ℕ, 0 < q ∧ (∀ r : ℕ, k < r → r ≤ m → r ∣ q) ∧ (γ m) ^ q = γ k := by
  induction hkm with
  | refl => exact ⟨1, one_pos, fun r h1 h2 ↦ (not_lt_of_ge h2 h1).elim, pow_one _⟩
  | @step j hkj ih =>
    obtain ⟨q, hq0, hqdvd, hqeq⟩ := ih
    refine ⟨(j + 1) * q, Nat.mul_pos (Nat.succ_pos j) hq0, fun r hr1 hr2 ↦ ?_,
      by rw [pow_mul, h j, hqeq]⟩
    rcases eq_or_lt_of_le hr2 with rfl | hlt
    · exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (hqdvd r hr1 (Nat.lt_succ_iff.mp hlt)) _

private lemma val_pow_lt_pow_iff {G : Type*} [LinearOrderedCommGroupWithZero G]
    {n : ℕ} (hn : 0 < n) {x y : G} (hx : x ≠ 0) (hy : y ≠ 0) : x ^ n < y ^ n ↔ x < y := by
  have hle : y ^ n ≤ x ^ n ↔ y ≤ x :=
    pow_le_pow_iff_le_of_pos (G := Gˣ) hn (x := Units.mk0 y hy) (y := Units.mk0 x hx)
  rw [← not_le, ← not_le, hle]

private lemma ringHom_eq_on_adjoin_gen {K : Type u} {L : Type v} [_root_.Field K] [_root_.Field L]
    {E₁ E₂ : Subfield K} {F₁ F₂ : Subfield L} (hE : E₁ ≤ E₂) (g₁ : E₁ →+* F₁) (g₂ : E₂ →+* F₂)
    {C : Subfield K} (hCE₁ : C ≤ E₁) {t : K} (htE₁ : t ∈ E₁)
    (hC : ∀ c : C, (g₂ ⟨c.1, hE (hCE₁ c.2)⟩ : L) = (g₁ ⟨c.1, hCE₁ c.2⟩ : L))
    (ht : (g₂ ⟨t, hE htE₁⟩ : L) = (g₁ ⟨t, htE₁⟩ : L)) :
    ∀ x ∈ IntermediateField.adjoin C ({t} : Set K),
      ∃ hx : x ∈ E₁, (g₂ ⟨x, hE hx⟩ : L) = (g₁ ⟨x, hx⟩ : L) := by
  let S : IntermediateField C K :=
    { carrier := { x | ∃ hx : x ∈ E₁, (g₂ ⟨x, hE hx⟩ : L) = (g₁ ⟨x, hx⟩ : L) }
      mul_mem' := by rintro a b ⟨ha, hae⟩ ⟨hb, hbe⟩; refine ⟨E₁.mul_mem ha hb, ?_⟩
                     change (g₂ (⟨a, hE ha⟩ * ⟨b, hE hb⟩) : L) = (g₁ (⟨a, ha⟩ * ⟨b, hb⟩) : L)
                     rw [map_mul, map_mul]; change _ * _ = _ * _; rw [hae, hbe]
      one_mem' := ⟨E₁.one_mem, by change (g₂ 1 : L) = (g₁ 1 : L); simp⟩
      add_mem' := by rintro a b ⟨ha, hae⟩ ⟨hb, hbe⟩; refine ⟨E₁.add_mem ha hb, ?_⟩
                     change (g₂ (⟨a, hE ha⟩ + ⟨b, hE hb⟩) : L) = (g₁ (⟨a, ha⟩ + ⟨b, hb⟩) : L)
                     rw [map_add, map_add]; change _ + _ = _ + _; rw [hae, hbe]
      zero_mem' := ⟨E₁.zero_mem, by change (g₂ 0 : L) = (g₁ 0 : L); simp⟩
      inv_mem' := by rintro a ⟨ha, hae⟩; refine ⟨E₁.inv_mem ha, ?_⟩
                     change (g₂ (⟨a, hE ha⟩⁻¹) : L) = (g₁ (⟨a, ha⟩⁻¹) : L)
                     rw [map_inv₀, map_inv₀]; change _⁻¹ = _⁻¹; rw [hae]
      algebraMap_mem' := fun c ↦ ⟨hCE₁ c.2, hC c⟩ }
  exact (IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr ⟨htE₁, ht⟩) :
    IntermediateField.adjoin C {t} ≤ S)

private lemma val_torsionFree_of_divisible {K : Type u} [_root_.Field K] {A : ValuationSubring K}
    {E : Subfield K} (hdiv : (A.comap E.subtype).IsDivisibleValueGroup)
    {γ : ℕ → K} (hstep : ∀ k, (γ (k + 1)) ^ (k + 1) = γ k) (hγ0 : γ 0 ≠ 0)
    (hnot : ∀ c : E, A.valuation (γ 0) ≠ A.valuation (c : K)) (k n : ℕ) (hn : 0 < n) (c : E) :
    A.valuation (γ k) ^ n ≠ A.valuation (c : K) := by
  have hγk : γ k ≠ 0 := fun h0 ↦ hγ0
    (by rw [← pow_factorial_chain γ hstep k, h0, zero_pow (Nat.factorial_ne_zero k)])
  intro heq
  have hc0 : c ≠ 0 := fun h0 ↦ pow_ne_zero n (A.valuation.ne_zero_iff.mpr hγk)
    (heq.trans (by simp [h0]))
  have hpow : A.valuation (γ 0) ^ n = A.valuation ((c ^ k.factorial : E) : K) := by
    rw [← pow_factorial_chain γ hstep k, map_pow, ← pow_mul, mul_comm, pow_mul, heq]; simp
  obtain ⟨u, hu⟩ := (isDivisibleValueGroup_iff.mp hdiv) n hn.ne'
    (Units.mk0 ((A.comap E.subtype).valuation (c ^ k.factorial))
      ((A.comap E.subtype).valuation.ne_zero_iff.mpr (pow_ne_zero _ hc0)))
  obtain ⟨d, hd⟩ := (A.comap E.subtype).valuation_surjective (u : _)
  have hd0 : d ≠ 0 := fun h0 ↦ u.ne_zero (by rw [← hd, h0, map_zero])
  have hd_val : A.valuation (d : K) ^ n = A.valuation ((c ^ k.factorial : E) : K) := by
    simpa using (valuation_eq_iff_of_comap_eq (rfl : A.comap E.subtype = A.comap E.subtype)
      (x := d ^ n) (y := c ^ k.factorial)).mp (by rw [map_pow, hd]; exact congrArg Units.val hu)
  have h1 : A.valuation (γ 0) ^ n = A.valuation (d : K) ^ n := hpow.trans hd_val.symm
  have hdK0 : A.valuation (d : K) ≠ 0 := A.valuation.ne_zero_iff.mpr fun h0 ↦ hd0 (Subtype.ext h0)
  have hγ0' : A.valuation (γ 0) ≠ 0 := A.valuation.ne_zero_iff.mpr hγ0
  exact hnot d (le_antisymm
    (not_lt.mp fun h ↦ ne_of_lt ((val_pow_lt_pow_iff hn hdK0 hγ0').mpr h) h1.symm)
    (not_lt.mp fun h ↦ ne_of_lt ((val_pow_lt_pow_iff hn hγ0' hdK0).mpr h) h1))

private lemma card_ring_le_aleph0 : Language.ring.card ≤ ℵ₀ := by
  have _ : Countable (Σ n, Language.ring.Functions n) :=
    Function.Injective.countable (f := fun ⟨_, f⟩ ↦ match f with
      | .zero => (0 : Fin 5) | .one => 1 | .neg => 2 | .add => 3 | .mul => 4)
      (fun ⟨_, a⟩ ⟨_, b⟩ h ↦ by cases a <;> cases b <;> simp at h <;> rfl)
  have _ : IsEmpty (Σ n, Language.ring.Relations n) := ⟨fun ⟨_, r⟩ ↦ Empty.elim r⟩
  exact Cardinal.add_le_of_le le_rfl Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0

/-- Every countable subset of a characteristic-zero field is contained in a countable elementary
substructure in the language of rings. -/
theorem exists_countable_elemSub_superset {R : Type u} [_root_.Field R] [CharZero R]
    (s : Set R) [Countable s] : ∃ S : ElemSub R, s ⊆ (S : Set R) ∧ Countable S := by
  let _ := RStr R; have _ : Infinite R := Infinite.of_injective _ Nat.cast_injective
  obtain ⟨S, hsub, hcard⟩ := Language.exists_elementarySubstructure_card_eq Language.ring s
    (ℵ₀ : Cardinal.{u}) le_rfl (by simp [Cardinal.mk_le_aleph0])
    ((Cardinal.lift_le.{u}.mpr card_ring_le_aleph0).trans_eq (by simp))
    (by simp [Cardinal.aleph0_le_mk])
  exact ⟨S, hsub, Cardinal.mk_le_aleph0_iff.mp (by rw [← Cardinal.lift_le.{u, u}, hcard])⟩

private lemma isDivisibleValueGroup_iSup_nat {K : Type u} [_root_.Field K] {A : ValuationSubring K}
    (E : ℕ → Subfield K) (hE : Monotone E)
    (hdiv : ∀ n, (A.comap (E n).subtype).IsDivisibleValueGroup) :
    (A.comap (⨆ n, E n : Subfield K).subtype).IsDivisibleValueGroup := by
  let E_sup : Subfield K := ⨆ n, E n; rw [isDivisibleValueGroup_iff]; intro m hm g
  obtain ⟨z, hz⟩ := (A.comap E_sup.subtype).valuation_surjective (g : _)
  obtain ⟨n, hn⟩ := (Subfield.mem_iSup_of_directed hE.directed_le).mp z.2
  let zn : E n := ⟨z.1, hn⟩
  have hzn0 : zn ≠ 0 := fun h0 ↦ g.ne_zero
    (by rw [← hz, Valuation.zero_iff]; exact Subtype.ext (congrArg (fun u : E n ↦ (u : K)) h0))
  obtain ⟨u, hu⟩ := (isDivisibleValueGroup_iff.mp (hdiv n)) m hm
    (Units.mk0 ((A.comap (E n).subtype).valuation zn)
      ((A.comap (E n).subtype).valuation.ne_zero_iff.mpr hzn0))
  obtain ⟨w, hw⟩ := (A.comap (E n).subtype).valuation_surjective (u : _)
  have hw0 : w ≠ 0 := fun h0 ↦ u.ne_zero (by rw [← hw, h0, map_zero])
  let w' : E_sup := ⟨w.1, (Subfield.mem_iSup_of_directed hE.directed_le).mpr ⟨n, w.2⟩⟩
  refine ⟨Units.mk0 ((A.comap E_sup.subtype).valuation w')
    ((A.comap E_sup.subtype).valuation.ne_zero_iff.mpr fun h0 ↦
      hw0 (Subtype.ext (congrArg (fun x : E_sup ↦ (x : K)) h0))), Units.ext ?_⟩
  rw [Units.val_pow_eq_pow_val, Units.val_mk0, ← map_pow, ← hz,
    valuation_eq_iff_of_comap_eq (rfl : A.comap E_sup.subtype = A.comap E_sup.subtype)]
  have hwn : A.valuation ((E n).subtype (w ^ m)) = A.valuation ((E n).subtype zn) := by
    rw [← valuation_eq_iff_of_comap_eq (rfl : A.comap (E n).subtype = A.comap (E n).subtype),
      map_pow, hw]
    exact congrArg Units.val hu
  simpa [w', zn] using hwn

/-- Reflexivity of `PartialIso.le`. -/
theorem PartialIso.le_refl {K : Type u} {L : Type v} [_root_.Field K] [_root_.Field L]
    {A : ValuationSubring K} {B : ValuationSubring L} {kA : Subfield K} {kB : Subfield L}
    (t : PartialIso A B kA kB) : t.le t :=
  PartialIso.le_iff.mpr ⟨le_rfl, le_rfl, le_rfl, le_rfl, fun _ ↦ rfl⟩

/-- Transitivity of `PartialIso.le`. -/
theorem PartialIso.le_trans {K : Type u} {L : Type v} [_root_.Field K] [_root_.Field L]
    {A : ValuationSubring K} {B : ValuationSubring L} {kA : Subfield K} {kB : Subfield L}
    {t₁ t₂ t₃ : PartialIso A B kA kB} (h₁ : t₁.le t₂) (h₂ : t₂.le t₃) : t₁.le t₃ := by
  rcases PartialIso.le_iff.mp h₁ with ⟨hE1, hF1, hkE1, hkF1, hf1⟩
  rcases PartialIso.le_iff.mp h₂ with ⟨hE2, hF2, hkE2, hkF2, hf2⟩
  exact PartialIso.le_iff.mpr ⟨hE1.trans hE2, hF1.trans hF2, hkE1.trans hkE2, hkF1.trans hkF2,
    fun x ↦ (hf2 ⟨x.1, hE1 x.2⟩).trans (hf1 x)⟩

/-- Symmetry of a `PartialIso` state, swapping the source and target valued fields. -/
def PartialIso.symm {K : Type u} {L : Type v} [_root_.Field K] [_root_.Field L]
    {A : ValuationSubring K} {B : ValuationSubring L} {kA : Subfield K} {kB : Subfield L}
    (t : PartialIso A B kA kB) : PartialIso B A kB kA := by
  have hval' : (A.comap t.E.subtype).comap t.f.symm.toRingHom = B.comap t.F.subtype := by
    ext y; change (t.f.symm y : K) ∈ A ↔ (y : L) ∈ B
    simpa [ValuationSubring.mem_comap] using (SetLike.ext_iff.mp t.val (t.f.symm y)).symm
  have _ : HenselianLocalRing (A.comap t.E.subtype) := t.hens; have _ : Countable t.E := t.cnt
  refine
    { E := t.F, F := t.E, f := t.f.symm, cnt := Countable.of_equiv t.E t.f.toEquiv
      val := hval', hens := henselianLocalRing_of_ringEquiv_comap t.f t.val
      div := (isDivisibleValueGroup_iff_of_ringEquiv t.f t.val).mp t.div
      kE := t.kF, kF := t.kE, hE := t.hF, hF := t.hE, ek := t.ek.symm
      hfe := fun d ↦ by
        have h2 : t.f ⟨(t.ek.symm d).1.1, t.hE (t.ek.symm d)⟩ = ⟨d.1.1, t.hF d⟩ :=
          Subtype.ext (by simpa using t.hfe (t.ek.symm d))
        simpa using congrArg (fun z ↦ (t.f.symm z : K)) h2.symm
      hres := fun w hwB ↦ by
        obtain ⟨c, hc⟩ := t.hres (t.f.symm w) ((SetLike.ext_iff.mp hval' w).mpr hwB)
        refine ⟨t.ek c, ?_⟩
        have hlt := (valuation_lt_iff_of_comap_eq t.val
          (x := t.f.symm w - ⟨c.1.1, t.hE c⟩) (y := 1)).mp
            ((valuation_lt_iff_of_comap_eq (rfl : A.comap t.E.subtype = A.comap t.E.subtype)
              (x := t.f.symm w - ⟨c.1.1, t.hE c⟩) (y := 1)).mpr (by simpa using hc))
        simpa [map_sub, map_one, t.hfe c] using (valuation_lt_iff_of_comap_eq
          (rfl : B.comap t.F.subtype = B.comap t.F.subtype)
          (x := t.f (t.f.symm w - ⟨c.1.1, t.hE c⟩)) (y := t.f 1)).mp hlt }

/-- Source subfield of `t.symm`. -/
@[simp] theorem PartialIso.symm_E {K : Type u} {L : Type v} [_root_.Field K] [_root_.Field L]
    {A : ValuationSubring K} {B : ValuationSubring L} {kA : Subfield K} {kB : Subfield L}
    (t : PartialIso A B kA kB) : t.symm.E = t.F := by rfl

/-- Target subfield of `t.symm`. -/
@[simp] theorem PartialIso.symm_F {K : Type u} {L : Type v} [_root_.Field K] [_root_.Field L]
    {A : ValuationSubring K} {B : ValuationSubring L} {kA : Subfield K} {kB : Subfield L}
    (t : PartialIso A B kA kB) : t.symm.F = t.E := by rfl

/-- Evaluation of `t.symm.f`. -/
@[simp] theorem PartialIso.symm_f_apply {K : Type u} {L : Type v} [_root_.Field K] [_root_.Field L]
    {A : ValuationSubring K} {B : ValuationSubring L} {kA : Subfield K} {kB : Subfield L}
    (t : PartialIso A B kA kB) {y : L} (hy : y ∈ t.symm.E) :
    (t.symm.f ⟨y, hy⟩ : K) = (t.f.symm ⟨y, (PartialIso.symm_E t) ▸ hy⟩ : K) := by rfl

/-- Countable colimit of a chain of `PartialIso` states. -/
noncomputable def partialIsoISupNat {K : Type u} {L : Type v} [_root_.Field K] [_root_.Field L]
    {A : ValuationSubring K} {B : ValuationSubring L} {kA : Subfield K} {kB : Subfield L}
    (t : ℕ → PartialIso A B kA kB) (hstep : ∀ n, (t n).le (t (n + 1))) :
    PartialIso A B kA kB := by
  classical
  have hEm : Monotone fun n ↦ (t n).E :=
    monotone_nat_of_le_succ fun n ↦ (PartialIso.le_iff.mp (hstep n)).1
  have hFm : Monotone fun n ↦ (t n).F :=
    monotone_nat_of_le_succ fun n ↦ (PartialIso.le_iff.mp (hstep n)).2.1
  have hkEm : Monotone fun n ↦ (t n).kE :=
    monotone_nat_of_le_succ fun n ↦ (PartialIso.le_iff.mp (hstep n)).2.2.1
  have hkFm : Monotone fun n ↦ (t n).kF :=
    monotone_nat_of_le_succ fun n ↦ (PartialIso.le_iff.mp (hstep n)).2.2.2.1
  let E_sup : Subfield K := ⨆ n, (t n).E; let F_sup : Subfield L := ⨆ n, (t n).F
  let f_sup : E_sup ≃+* F_sup := subfieldRingEquivISupNat (fun n ↦ (t n).E) (fun n ↦ (t n).F)
    hEm hFm (fun n ↦ (t n).f) (fun n x ↦ (PartialIso.le_iff.mp (hstep n)).2.2.2.2 x)
  let kE_sup : ElemSub kA := elemSubISupNat (fun n ↦ (t n).kE) hkEm
  let kF_sup : ElemSub kB := elemSubISupNat (fun n ↦ (t n).kF) hkFm
  have hkEm' : Monotone fun n ↦ elemSubToSubfield (t n).kE := monotone_nat_of_le_succ fun n _ hx ↦
    mem_elemSubToSubfield_iff.mpr (hkEm (Nat.le_succ n) (mem_elemSubToSubfield_iff.mp hx))
  have hkFm' : Monotone fun n ↦ elemSubToSubfield (t n).kF := monotone_nat_of_le_succ fun n _ hx ↦
    mem_elemSubToSubfield_iff.mpr (hkFm (Nat.le_succ n) (mem_elemSubToSubfield_iff.mp hx))
  have hEk_le : elemSubToSubfield kE_sup = ⨆ n, elemSubToSubfield (t n).kE := by
    ext c; rw [mem_elemSubToSubfield_iff, mem_elemSubISupNat_iff,
      Subfield.mem_iSup_of_directed hkEm'.directed_le]; simp only [mem_elemSubToSubfield_iff]
  have hFk_le : elemSubToSubfield kF_sup = ⨆ n, elemSubToSubfield (t n).kF := by
    ext d; rw [mem_elemSubToSubfield_iff, mem_elemSubISupNat_iff,
      Subfield.mem_iSup_of_directed hkFm'.directed_le]; simp only [mem_elemSubToSubfield_iff]
  have hek_compat : ∀ n (c : elemSubToSubfield (t n).kE),
      ((t (n + 1)).ek ⟨c.1, hkEm' (Nat.le_succ n) c.2⟩ : kB) = ((t n).ek c : kB) := fun n c ↦ by
    apply Subtype.ext; rw [← (t (n + 1)).hfe ⟨c.1, hkEm' (Nat.le_succ n) c.2⟩, ← (t n).hfe c]
    exact (PartialIso.le_iff.mp (hstep n)).2.2.2.2 ⟨c.1.1, (t n).hE c⟩
  let ek_sup : elemSubToSubfield kE_sup ≃+* elemSubToSubfield kF_sup :=
    (RingEquiv.subfieldCongr hEk_le).trans
      ((subfieldRingEquivISupNat (fun n ↦ elemSubToSubfield (t n).kE)
        (fun n ↦ elemSubToSubfield (t n).kF) hkEm' hkFm' (fun n ↦ (t n).ek) hek_compat).trans
        (RingEquiv.subfieldCongr hFk_le.symm))
  have hE_sup : ∀ c : elemSubToSubfield kE_sup, (c.1 : K) ∈ E_sup := fun c ↦ by
    obtain ⟨n, hn⟩ := mem_elemSubISupNat_iff.mp (mem_elemSubToSubfield_iff.mp c.2)
    exact (Subfield.mem_iSup_of_directed hEm.directed_le).mpr
      ⟨n, (t n).hE ⟨c.1, mem_elemSubToSubfield_iff.mpr hn⟩⟩
  have hF_sup : ∀ d : elemSubToSubfield kF_sup, (d.1 : L) ∈ F_sup := fun d ↦ by
    obtain ⟨n, hn⟩ := mem_elemSubISupNat_iff.mp (mem_elemSubToSubfield_iff.mp d.2)
    exact (Subfield.mem_iSup_of_directed hFm.directed_le).mpr
      ⟨n, (t n).hF ⟨d.1, mem_elemSubToSubfield_iff.mpr hn⟩⟩
  refine
    { E := E_sup, F := F_sup, f := f_sup
      cnt := countable_iSup_nat (fun n ↦ (t n).E) hEm (fun n ↦ (t n).cnt)
      val := by
        ext z; obtain ⟨n, hn⟩ := (Subfield.mem_iSup_of_directed hEm.directed_le).mp z.2
        change (f_sup ⟨z.1, (Subfield.mem_iSup_of_directed hEm.directed_le).mpr ⟨n, hn⟩⟩ : L) ∈ B ↔
          (z : K) ∈ A
        dsimp only [f_sup]
        rw [subfieldRingEquivISupNat_apply (fun m ↦ (t m).E) (fun m ↦ (t m).F) hEm hFm
          (fun m ↦ (t m).f) (fun m x ↦ (PartialIso.le_iff.mp (hstep m)).2.2.2.2 x) n ⟨z.1, hn⟩]
        exact SetLike.ext_iff.mp (t n).val ⟨z.1, hn⟩
      hens := henselianLocalRing_iSup_nat hEm (fun n ↦ (t n).hens)
      div := isDivisibleValueGroup_iSup_nat (fun n ↦ (t n).E) hEm (fun n ↦ (t n).div)
      kE := kE_sup, kF := kF_sup, hE := hE_sup, hF := hF_sup, ek := ek_sup
      hfe := fun c ↦ by
        obtain ⟨n, hn⟩ := mem_elemSubISupNat_iff.mp (mem_elemSubToSubfield_iff.mp c.2)
        have hL := subfieldRingEquivISupNat_apply (fun m ↦ (t m).E) (fun m ↦ (t m).F) hEm hFm
          (fun m ↦ (t m).f) (fun m x ↦ (PartialIso.le_iff.mp (hstep m)).2.2.2.2 x) n
          ⟨c.1.1, (t n).hE ⟨c.1, mem_elemSubToSubfield_iff.mpr hn⟩⟩
        have hR := congrArg Subtype.val (subfieldRingEquivISupNat_apply _ _ hkEm' hkFm'
          (fun m ↦ (t m).ek) hek_compat n ⟨c.1, mem_elemSubToSubfield_iff.mpr hn⟩)
        exact hL.trans (((t n).hfe _).trans hR.symm)
      hres := fun z hzA ↦ by
        obtain ⟨n, hn⟩ := (Subfield.mem_iSup_of_directed hEm.directed_le).mp z.2
        obtain ⟨c, hc⟩ := (t n).hres ⟨z.1, hn⟩ hzA
        exact ⟨⟨c.1, mem_elemSubToSubfield_iff.mpr
          (mem_elemSubISupNat_iff.mpr ⟨n, mem_elemSubToSubfield_iff.mp c.2⟩)⟩, hc⟩ }

/-- Source subfield of `partialIsoISupNat`. -/
@[simp] theorem partialIsoISupNat_E {K : Type u} {L : Type v} [_root_.Field K] [_root_.Field L]
    {A : ValuationSubring K} {B : ValuationSubring L} {kA : Subfield K} {kB : Subfield L}
    (t : ℕ → PartialIso A B kA kB) (hstep : ∀ n, (t n).le (t (n + 1))) :
    (partialIsoISupNat t hstep).E = ⨆ n, (t n).E := by rfl

/-- Each stage embeds into `partialIsoISupNat`. -/
theorem partialIso_le_iSupNat {K : Type u} {L : Type v} [_root_.Field K] [_root_.Field L]
    {A : ValuationSubring K} {B : ValuationSubring L} {kA : Subfield K} {kB : Subfield L}
    (t : ℕ → PartialIso A B kA kB) (hstep : ∀ n, (t n).le (t (n + 1))) (n : ℕ) :
    (t n).le (partialIsoISupNat t hstep) := by
  have hEm : Monotone fun m ↦ (t m).E :=
    monotone_nat_of_le_succ fun m ↦ (PartialIso.le_iff.mp (hstep m)).1
  have hFm : Monotone fun m ↦ (t m).F :=
    monotone_nat_of_le_succ fun m ↦ (PartialIso.le_iff.mp (hstep m)).2.1
  exact PartialIso.le_iff.mpr ⟨le_iSup (fun m ↦ (t m).E) n, le_iSup (fun m ↦ (t m).F) n,
    fun _ hx ↦ mem_elemSubISupNat_iff.mpr ⟨n, hx⟩,
    fun _ hy ↦ mem_elemSubISupNat_iff.mpr ⟨n, hy⟩,
    fun x ↦ subfieldRingEquivISupNat_apply (fun m ↦ (t m).E) (fun m ↦ (t m).F) hEm hFm
      (fun m ↦ (t m).f) (fun m z ↦ (PartialIso.le_iff.mp (hstep m)).2.2.2.2 z) n x⟩

end Helpers

/-! ### 2. Initialization, Value-Group Enlargement, and Immediate Extension Steps -/

section ExtensionSteps

/-- Initialization of the back-and-forth family from a countable elementary substructure of the
coefficient field `kA`. -/
theorem exists_partialIso_init {K : Type u} {L : Type v} [_root_.Field K] [_root_.Field L]
    {A : ValuationSubring K} {B : ValuationSubring L}
    (hsatB : @Language.IsLambdaSaturated Language.valuedRing L (valStructure B) (Order.succ ℵ₀))
    {kA : Subfield K} {kB : Subfield L} (hkA : (kA : Set K) ⊆ A) (hkB : (kB : Set L) ⊆ B)
    (eA : kA ≃+* ResidueField A) (eB : kB ≃+* ResidueField B)
    [CharZero kA] (hres : RingElemEquiv (ResidueField A) (ResidueField B)) :
    Nonempty (PartialIso A B kA kB) := by
  have _ : Countable (∅ : Set kA) := inferInstance
  obtain ⟨k₀, -, hk₀_cnt⟩ := exists_countable_elemSub_superset (∅ : Set kA)
  have hREq_kAkB : RingElemEquiv kA kB :=
    (RingElemEquiv.of_ringEquiv eA).trans (hres.trans (RingElemEquiv.of_ringEquiv eB).symm)
  have hREq_empty : @Language.ElementarilyEquivalentOnTuples Language.ring kA kB
      (RStr kA) (RStr kB) PEmpty.{v + 1} ((Subtype.val : k₀ → kA) ∘ PEmpty.elim) PEmpty.elim := by
    let _ := RStr kA; let _ := RStr kB
    exact (Language.elementarilyEquivalentOnTuples_of_isEmpty_iff _ _).mpr
      (ringElemEquiv_def kA kB ▸ hREq_kAkB)
  obtain ⟨l₀, e₀, -⟩ := exists_elemEmbed_of_REq hsatB eA eB k₀
    (I := PEmpty.{v + 1}) PEmpty.elim PEmpty.elim hREq_empty
  let E : Subfield K := (elemSubToSubfield k₀).map kA.subtype
  let F : Subfield L := (elemSubToSubfield l₀).map kB.subtype
  let iE : elemSubToSubfield k₀ ≃+* E := RingEquiv.ofBijective
    ((kA.subtype.comp (elemSubToSubfield k₀).subtype).codRestrict E fun c ↦ ⟨c.1, c.2, rfl⟩)
    ⟨fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun u : E ↦ (u : K)) h)),
     fun ⟨_, c, hc, hce⟩ ↦ ⟨⟨c, hc⟩, Subtype.ext hce⟩⟩
  let iF : elemSubToSubfield l₀ ≃+* F := RingEquiv.ofBijective
    ((kB.subtype.comp (elemSubToSubfield l₀).subtype).codRestrict F fun d ↦ ⟨d.1, d.2, rfl⟩)
    ⟨fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun u : F ↦ (u : L)) h)),
     fun ⟨_, d, hd, hde⟩ ↦ ⟨⟨d, hd⟩, Subtype.ext hde⟩⟩
  let f : E ≃+* F := iE.symm.trans (e₀.trans iF)
  have hE_top : A.comap E.subtype = ⊤ := by
    ext ⟨_, c, _, rfl⟩; exact ⟨fun _ ↦ trivial, fun _ ↦ hkA c.2⟩
  have hF_top : B.comap F.subtype = ⊤ := by
    ext ⟨_, d, _, rfl⟩; exact ⟨fun _ ↦ trivial, fun _ ↦ hkB d.2⟩
  have hval : (B.comap F.subtype).comap f.toRingHom = A.comap E.subtype := by
    rw [hE_top, hF_top]; ext _; simp
  have hH_top : HenselianLocalRing (A.comap E.subtype) := by
    refine ⟨fun P _ a₀ ha₀ _ ↦ ⟨a₀, ?_, by simp⟩⟩
    by_contra hu0
    have hne : ((Polynomial.eval a₀ P : A.comap E.subtype).1 : E) ≠ 0 :=
      fun h0 ↦ hu0 (Subtype.ext h0)
    have hinv : ((Polynomial.eval a₀ P : A.comap E.subtype).1 : E)⁻¹ ∈ A.comap E.subtype :=
      (SetLike.ext_iff.mp hE_top _).mpr trivial
    exact ((IsLocalRing.mem_maximalIdeal _).mp ha₀)
      (isUnit_iff_exists_inv.mpr ⟨⟨_, hinv⟩, Subtype.ext (mul_inv_cancel₀ hne)⟩)
  have hdiv_top : (A.comap E.subtype).IsDivisibleValueGroup := by
    rw [isDivisibleValueGroup_iff]; intro _ _ g; refine ⟨1, ?_⟩; rw [one_pow]; apply Units.ext
    obtain ⟨z, hz⟩ := (A.comap E.subtype).valuation_surjective (g : (A.comap E.subtype).ValueGroup)
    have hz0 : z ≠ 0 := fun h0 ↦ g.ne_zero (by rw [← hz, h0, map_zero])
    have h1 : (A.comap E.subtype).valuation z = 1 := le_antisymm
      (((A.comap E.subtype).valuation_le_one_iff z).mpr (by rw [hE_top]; trivial))
      (by
        have hinv := ((A.comap E.subtype).valuation_le_one_iff z⁻¹).mpr (by rw [hE_top]; trivial)
        rwa [map_inv₀, inv_le_one₀ (zero_lt_iff.mpr ((A.comap E.subtype).valuation.ne_zero_iff.mpr
          hz0))] at hinv)
    exact (hz.symm.trans h1).symm
  have _ : Countable (elemSubToSubfield k₀) := Function.Injective.countable
    (f := fun c : elemSubToSubfield k₀ ↦ (⟨c.1, mem_elemSubToSubfield_iff.mp c.2⟩ : k₀))
    (fun _ _ h ↦ Subtype.ext (congrArg (fun u : k₀ ↦ (u : kA)) h))
  exact ⟨{
    E := E, F := F, f := f, cnt := Countable.of_equiv (elemSubToSubfield k₀) iE.toEquiv
    val := hval, hens := hH_top, div := hdiv_top, kE := k₀, kF := l₀
    hE := fun c ↦ ⟨c.1, c.2, rfl⟩, hF := fun d ↦ ⟨d.1, d.2, rfl⟩, ek := e₀
    hfe := fun c ↦ by
      change (iF (e₀ (iE.symm (iE c))) : L) = (e₀ c).1.1; rw [iE.symm_apply_apply]; rfl
    hres := fun ⟨_, c, hc, rfl⟩ _ ↦ ⟨⟨c, hc⟩, by simp⟩ }⟩

private lemma val_step_iSup_divisible {K : Type u} [_root_.Field K] {A : ValuationSubring K}
    {E : Subfield K} (hdiv : (A.comap E.subtype).IsDivisibleValueGroup)
    {γ : ℕ → K} (hγ_step : ∀ k, (γ (k + 1)) ^ (k + 1) = γ k) (hγ_ne : ∀ k, γ k ≠ 0)
    (hγ_tf : ∀ k n, 0 < n → ∀ c : E, A.valuation (γ k) ^ n ≠ A.valuation (c : K)) :
    ValuationSubring.IsDivisibleValueGroup
      (A.comap (⨆ k, (IntermediateField.adjoin E ({γ k} : Set K)).toSubfield :
        Subfield K).subtype) := by
  classical
  let Ek : ℕ → Subfield K := fun k ↦ (IntermediateField.adjoin E ({γ k} : Set K)).toSubfield
  have hEm : Monotone Ek := monotone_nat_of_le_succ fun k z hz ↦
    (IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr
      (hγ_step k ▸ pow_mem (IntermediateField.subset_adjoin E _ (Set.mem_singleton _))
        (k + 1)))) hz
  let E_inf : Subfield K := ⨆ k, Ek k
  have hex_rootE : ∀ (n : ℕ), 0 < n → ∀ x : E, x ≠ 0 →
      ∃ d : E, d ≠ 0 ∧ A.valuation (d : K) ^ n = A.valuation (x : K) := fun n hn x hx ↦ by
    obtain ⟨u, hu⟩ := (isDivisibleValueGroup_iff.mp hdiv) n hn.ne'
      (Units.mk0 ((A.comap E.subtype).valuation x)
        ((A.comap E.subtype).valuation.ne_zero_iff.mpr hx))
    obtain ⟨d, hd⟩ := (A.comap E.subtype).valuation_surjective
      (u : (A.comap E.subtype).ValueGroup)
    have hd0 : d ≠ 0 := fun h0 ↦ u.ne_zero (by rw [← hd, h0, map_zero])
    have hval := (valuation_eq_iff_of_comap_eq
      (rfl : A.comap E.subtype = A.comap E.subtype) (x := d ^ n) (y := x)).mp
      (by rw [map_pow, hd]; exact congrArg Units.val hu)
    exact ⟨d, hd0, by simpa using hval⟩
  rw [isDivisibleValueGroup_iff]; intro n hn g; have hn0 := Nat.pos_of_ne_zero hn
  obtain ⟨z, hz⟩ := (A.comap E_inf.subtype).valuation_surjective
    (g : (A.comap E_inf.subtype).ValueGroup)
  have hz0 : (z : K) ≠ 0 :=
    fun h0 ↦ g.ne_zero (by rw [← hz, Valuation.zero_iff]; exact Subtype.ext h0)
  obtain ⟨k, hk⟩ := (Subfield.mem_iSup_of_directed hEm.directed_le).mp z.2
  obtain ⟨P, Q, hQγ, hz_div⟩ := exists_aeval_div_of_mem_adjoin_eq hk
  have hP0 : P ≠ 0 := by rintro rfl; rw [map_zero, zero_div] at hz_div; exact hz0 hz_div
  have hQ0 : Q ≠ 0 := fun h0 ↦ hQγ (by simp [h0])
  obtain ⟨i, hi, hPmax⟩ := P.support.exists_max_image
    (fun r ↦ A.valuation (E.subtype (P.coeff r)) * A.valuation (γ k) ^ r)
    (Polynomial.support_nonempty.mpr hP0)
  obtain ⟨j, hj, hQmax⟩ := Q.support.exists_max_image
    (fun r ↦ A.valuation (E.subtype (Q.coeff r)) * A.valuation (γ k) ^ r)
    (Polynomial.support_nonempty.mpr hQ0)
  have hPval : A.valuation (Polynomial.aeval (γ k) P) =
      A.valuation ((P.coeff i : E) : K) * A.valuation (γ k) ^ i := by
    rw [valuation_aeval_eq_sup_of_valueGroup_torsionFree
      (rfl : A.comap E.subtype = A.comap E.subtype) (hγ_ne k) (hγ_tf k) P]
    exact le_antisymm (Finset.sup_le hPmax)
      (Finset.le_sup (f :=
        fun r ↦ A.valuation (E.subtype (P.coeff r)) * A.valuation (γ k) ^ r) hi)
  have hQval : A.valuation (Polynomial.aeval (γ k) Q) =
      A.valuation ((Q.coeff j : E) : K) * A.valuation (γ k) ^ j := by
    rw [valuation_aeval_eq_sup_of_valueGroup_torsionFree
      (rfl : A.comap E.subtype = A.comap E.subtype) (hγ_ne k) (hγ_tf k) Q]
    exact le_antisymm (Finset.sup_le hQmax)
      (Finset.le_sup (f :=
        fun r ↦ A.valuation (E.subtype (Q.coeff r)) * A.valuation (γ k) ^ r) hj)
  obtain ⟨d, hd0, hd_val⟩ := hex_rootE n hn0 (P.coeff i / Q.coeff j)
    (div_ne_zero (Polynomial.mem_support_iff.mp hi) (Polynomial.mem_support_iff.mp hj))
  let m : ℕ := (k + 1) * n
  have hkm : k < m := lt_of_lt_of_le (Nat.lt_succ_self k) (Nat.le_mul_of_pos_right (k + 1) hn0)
  obtain ⟨q, _, hqdvd, hqeq⟩ := pow_ratio_chain γ hγ_step hkm.le
  obtain ⟨r, hr⟩ := dvd_trans (dvd_mul_left n (k + 1)) (hqdvd m hkm le_rfl)
  let wK : K := (d : K) * (γ m) ^ (r * i) / (γ m) ^ (r * j)
  have hw_mem : wK ∈ E_inf := (Subfield.mem_iSup_of_directed hEm.directed_le).mpr ⟨m,
    (Ek m).div_mem ((Ek m).mul_mem (IntermediateField.algebraMap_mem _ d)
      (pow_mem (IntermediateField.subset_adjoin E _ (Set.mem_singleton _)) _))
      (pow_mem (IntermediateField.subset_adjoin E _ (Set.mem_singleton _)) _)⟩
  have hw_ne : (⟨wK, hw_mem⟩ : E_inf) ≠ 0 := fun h0 ↦
    div_ne_zero (mul_ne_zero (fun h ↦ hd0 (Subtype.ext h)) (pow_ne_zero _ (hγ_ne m)))
      (pow_ne_zero _ (hγ_ne m)) (congrArg Subtype.val h0)
  refine ⟨Units.mk0 ((A.comap E_inf.subtype).valuation ⟨wK, hw_mem⟩)
    ((A.comap E_inf.subtype).valuation.ne_zero_iff.mpr hw_ne), Units.ext ?_⟩
  rw [Units.val_pow_eq_pow_val, Units.val_mk0, ← map_pow, ← hz,
    valuation_eq_iff_of_comap_eq (rfl : A.comap E_inf.subtype = A.comap E_inf.subtype)]
  change A.valuation (wK ^ n) = A.valuation (z : K)
  have hγm_pow : A.valuation (γ m) ^ (r * n) = A.valuation (γ k) := by
    rw [← map_pow, mul_comm r n, ← hr, hqeq]
  have hw_pow : wK ^ n = ((d : K) ^ n * ((γ m) ^ (r * n)) ^ i) / ((γ m) ^ (r * n)) ^ j := by
    dsimp only [wK]
    rw [div_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
      show r * i * n = r * n * i by ring, show r * j * n = r * n * j by ring]
  rw [hz_div, map_div₀, hPval, hQval, hw_pow]
  simp only [map_div₀, map_mul, map_pow, hγm_pow, hd_val, Subfield.coe_div]
  rw [div_mul_eq_mul_div, div_div]

/-- Value-group enlargement step: extend a `PartialIso` state `t` to absorb the valuation of any
nonzero element `γ₀ ∈ K`. -/
theorem exists_partialIso_extend_val {K : Type u} {L : Type v} [_root_.Field K] [_root_.Field L]
    {A : ValuationSubring K} {B : ValuationSubring L}
    [HenselianLocalRing A] [HenselianLocalRing B] [CharZero K]
    (hsatA : @Language.IsLambdaSaturated Language.valuedRing K (valStructure A) (Order.succ ℵ₀))
    (hsatB : @Language.IsLambdaSaturated Language.valuedRing L (valStructure B) (Order.succ ℵ₀))
    (hB_ne : B ≠ ⊤) (hA_div : A.IsDivisibleValueGroup) (hB_div : B.IsDivisibleValueGroup)
    {kA : Subfield K} {kB : Subfield L}
    (t : PartialIso A B kA kB) {γ₀ : K} (hγ₀ : γ₀ ≠ 0) :
    ∃ t' : PartialIso A B kA kB,
      t.le t' ∧ ∃ c : t'.E, A.valuation (c : K) = A.valuation γ₀ := by
  classical
  by_cases hex : ∃ c : t.E, A.valuation (c : K) = A.valuation γ₀
  · exact ⟨t, t.le_refl, hex⟩
  push Not at hex; have _ : Countable t.E := t.cnt
  obtain ⟨γ, hγ0_val, hγ_step⟩ := exists_divisible_power_chain_same_val hsatA hA_div hγ₀
  have hγ0_ne : γ 0 ≠ 0 := A.valuation.ne_zero_iff.mp
    (by rw [hγ0_val]; exact A.valuation.ne_zero_iff.mpr hγ₀)
  have hγ_ne : ∀ k, γ k ≠ 0 := fun k h0 ↦ hγ0_ne (by
    rw [← pow_factorial_chain γ hγ_step k, h0, zero_pow (Nat.factorial_ne_zero k)])
  obtain ⟨enumE, henumE⟩ := exists_surjective_nat t.E
  let I := ULift.{v} ℕ; let e : I → t.E := fun i ↦ enumE i.down
  let cL : I → L := fun i ↦ (t.f (e i) : L)
  let lo : Set I := { i | e i ≠ 0 ∧ A.valuation (e i : K) < A.valuation (γ 0) }
  let hi : Set I := { i | e i ≠ 0 ∧ A.valuation (γ 0) < A.valuation (e i : K) }
  obtain ⟨δ, hδ0_ne, hδ_lo, hδ_hi, hδ_step⟩ := exists_divisible_power_chain_cut hsatB hB_ne hB_div
    cL lo hi
    (fun i hi0 h0 ↦ hi0.1 (t.f.injective (Subtype.ext (by simpa [cL] using h0))))
    (fun j hj0 h0 ↦ hj0.1 (t.f.injective (Subtype.ext (by simpa [cL] using h0))))
    (fun i hi0 j hj0 ↦ (valuation_lt_iff_of_comap_eq
      (rfl : B.comap t.F.subtype = B.comap t.F.subtype)).mp ((valuation_lt_iff_of_comap_eq t.val).mp
        ((valuation_lt_iff_of_comap_eq (rfl : A.comap t.E.subtype = A.comap t.E.subtype)).mpr
          (hi0.2.trans hj0.2))))
  have hδ_ne : ∀ k, δ k ≠ 0 := fun k h0 ↦ hδ0_ne (by
    rw [← pow_factorial_chain δ hδ_step k, h0, zero_pow (Nat.factorial_ne_zero k)])
  have hγ_tf := val_torsionFree_of_divisible t.div hγ_step hγ0_ne
    (fun c h ↦ hex c (h.symm.trans hγ0_val))
  have hδ0_not : ∀ y : t.F, B.valuation (δ 0) ≠ B.valuation (y : L) := fun y hy ↦ by
    obtain ⟨n, hn⟩ := henumE (t.f.symm y)
    have hyn : (y : L) = cL (ULift.up n) := by
      change (y : L) = (t.f (enumE n) : L); rw [hn, t.f.apply_symm_apply]
    by_cases hy0 : y = 0; · exact B.valuation.ne_zero_iff.mpr hδ0_ne (hy.trans (by simp [hy0]))
    have he0 : e (ULift.up n) ≠ 0 := fun h0 ↦ hy0 (t.f.symm.injective
      ((hn.symm.trans h0).trans (map_zero _).symm))
    rcases lt_trichotomy (A.valuation (e (ULift.up n) : K)) (A.valuation (γ 0)) with hlt | heq | hgt
    · exact ne_of_gt (hδ_lo (ULift.up n) ⟨he0, hlt⟩) (hy.trans (by rw [hyn]))
    · exact hex (e (ULift.up n)) (heq.trans hγ0_val)
    · exact ne_of_lt (hδ_hi (ULift.up n) ⟨he0, hgt⟩) (hy.trans (by rw [hyn]))
  have hδ_tf := val_torsionFree_of_divisible
    ((isDivisibleValueGroup_iff_of_ringEquiv t.f t.val).mp t.div) hδ_step hδ0_ne hδ0_not
  have hex_rootE : ∀ (n : ℕ), 0 < n → ∀ x : t.E, x ≠ 0 →
      ∃ d : t.E, d ≠ 0 ∧ A.valuation (d : K) ^ n = A.valuation (x : K) := fun n hn x hx ↦ by
    obtain ⟨u, hu⟩ := (isDivisibleValueGroup_iff.mp t.div) n hn.ne'
      (Units.mk0 ((A.comap t.E.subtype).valuation x)
        ((A.comap t.E.subtype).valuation.ne_zero_iff.mpr hx))
    obtain ⟨d, hd⟩ := (A.comap t.E.subtype).valuation_surjective
      (u : (A.comap t.E.subtype).ValueGroup)
    have hd0 : d ≠ 0 := fun h0 ↦ u.ne_zero (by rw [← hd, h0, map_zero])
    have hval := (valuation_eq_iff_of_comap_eq
      (rfl : A.comap t.E.subtype = A.comap t.E.subtype) (x := d ^ n) (y := x)).mp
      (by rw [map_pow, hd]; exact congrArg Units.val hu)
    exact ⟨d, hd0, by simpa using hval⟩
  have hcut0 : ∀ c : t.E, A.valuation (c : K) < A.valuation (γ 0) ↔
      B.valuation (t.f c : L) < B.valuation (δ 0) := fun c ↦ by
    by_cases hc0 : c = 0
    · subst hc0; simp [zero_lt_iff.mpr (A.valuation.ne_zero_iff.mpr hγ0_ne),
        zero_lt_iff.mpr (B.valuation.ne_zero_iff.mpr hδ0_ne)]
    obtain ⟨n, hn⟩ := henumE c; have hcn : e (ULift.up n) = c := hn
    refine ⟨fun hlt ↦ by simpa [cL, hcn] using hδ_lo (ULift.up n) ⟨hcn ▸ hc0, hcn ▸ hlt⟩,
      fun hlt ↦ by_contra fun hle ↦ ?_⟩
    rcases eq_or_lt_of_le (not_lt.mp hle) with heq | hgt
    · exact hex c (heq.symm.trans hγ0_val)
    · exact not_lt_of_gt hlt (by simpa [cL, hcn] using hδ_hi (ULift.up n) ⟨hcn ▸ hc0, hcn ▸ hgt⟩)
  have hcut_k : ∀ k (n : ℕ), 0 < n → ∀ c : t.E,
      A.valuation (c : K) < A.valuation (γ k) ^ n ↔
        B.valuation (t.f c : L) < B.valuation (δ k) ^ n := fun k n hn c ↦ by
    by_cases hc0 : c = 0
    · subst hc0; simp [pow_pos (zero_lt_iff.mpr (A.valuation.ne_zero_iff.mpr (hγ_ne k))),
        pow_pos (zero_lt_iff.mpr (B.valuation.ne_zero_iff.mpr (hδ_ne k)))]
    have hfk := Nat.factorial_pos k
    have hcK0 : A.valuation (c : K) ≠ 0 := A.valuation.ne_zero_iff.mpr fun h ↦ hc0 (Subtype.ext h)
    have hfcL0 : B.valuation (t.f c : L) ≠ 0 :=
      B.valuation.ne_zero_iff.mpr fun h ↦ hc0 (t.f.injective (Subtype.ext (by simpa using h)))
    obtain ⟨d, hd0, hd⟩ := hex_rootE n hn (c ^ k.factorial) (pow_ne_zero _ hc0)
    have hfd_val : B.valuation (t.f d : L) ^ n = B.valuation (t.f c : L) ^ k.factorial := by
      have h1 := (valuation_eq_iff_of_comap_eq (rfl : A.comap t.E.subtype = A.comap t.E.subtype)
        (x := d ^ n) (y := c ^ k.factorial)).mpr (by simpa using hd)
      simpa using (valuation_eq_iff_of_comap_eq
        (rfl : B.comap t.F.subtype = B.comap t.F.subtype)).mp
          ((valuation_eq_iff_of_comap_eq t.val).mp h1)
    have hγf : A.valuation (γ k) ^ k.factorial = A.valuation (γ 0) := by
      rw [← map_pow, pow_factorial_chain γ hγ_step k]
    have hδf : B.valuation (δ k) ^ k.factorial = B.valuation (δ 0) := by
      rw [← map_pow, pow_factorial_chain δ hδ_step k]
    rw [← val_pow_lt_pow_iff hfk hcK0 (pow_ne_zero _ (A.valuation.ne_zero_iff.mpr (hγ_ne k))),
      ← val_pow_lt_pow_iff hfk hfcL0 (pow_ne_zero _ (B.valuation.ne_zero_iff.mpr (hδ_ne k))),
      ← pow_mul, mul_comm n, pow_mul, hγf, ← pow_mul, mul_comm n, pow_mul, hδf,
      ← show A.valuation ((c ^ k.factorial : t.E) : K) = A.valuation (c : K) ^ k.factorial by simp,
      ← hd, ← hfd_val,
      val_pow_lt_pow_iff hn (A.valuation.ne_zero_iff.mpr fun h ↦ hd0 (Subtype.ext h))
        (A.valuation.ne_zero_iff.mpr hγ0_ne),
      val_pow_lt_pow_iff hn (B.valuation.ne_zero_iff.mpr fun h ↦ hd0 (t.f.injective
        (Subtype.ext (by simpa using h)))) (B.valuation.ne_zero_iff.mpr hδ0_ne)]
    exact hcut0 d
  have hgk := fun k ↦ exists_ringEquiv_adjoin_of_valueGroup_cut
    (rfl : A.comap t.E.subtype = A.comap t.E.subtype)
    (rfl : B.comap t.F.subtype = B.comap t.F.subtype) t.f t.val (hγ_ne k) (hγ_tf k)
    (hδ_ne k) (hδ_tf k) (hcut_k k)
  let Ek : ℕ → Subfield K := fun k ↦ (IntermediateField.adjoin t.E ({γ k} : Set K)).toSubfield
  let Fk : ℕ → Subfield L := fun k ↦ (IntermediateField.adjoin t.F ({δ k} : Set L)).toSubfield
  let gk : ∀ k, Ek k ≃+* Fk k := fun k ↦ Classical.choose (hgk k)
  have hgk_E := fun k ↦ (Classical.choose_spec (hgk k)).1
  have hgk_γ := fun k ↦ (Classical.choose_spec (hgk k)).2.1
  have hgk_val := fun k ↦ (Classical.choose_spec (hgk k)).2.2
  have hEm : Monotone Ek := monotone_nat_of_le_succ fun k z hz ↦
    (IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr
      (hγ_step k ▸ pow_mem (IntermediateField.subset_adjoin t.E _ (Set.mem_singleton _))
        (k + 1)))) hz
  have hFm : Monotone Fk := monotone_nat_of_le_succ fun k w hw ↦
    (IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr
      (hδ_step k ▸ pow_mem (IntermediateField.subset_adjoin t.F _ (Set.mem_singleton _))
        (k + 1)))) hw
  have hcompat : ∀ k (x : Ek k),
      (gk (k + 1) ⟨x.1, hEm (Nat.le_succ k) x.2⟩ : L) = (gk k x : L) := fun k x ↦ by
    have hγ_eq : (gk (k + 1) ⟨γ k, hEm (Nat.le_succ k) (IntermediateField.subset_adjoin t.E _
        (Set.mem_singleton _))⟩ : L) = (gk k ⟨γ k, IntermediateField.subset_adjoin t.E _
        (Set.mem_singleton _)⟩ : L) := by
      have h1 : (⟨γ k, hEm (Nat.le_succ k) (IntermediateField.subset_adjoin t.E _
          (Set.mem_singleton _))⟩ : Ek (k + 1)) =
          (⟨γ (k + 1), IntermediateField.subset_adjoin t.E _ (Set.mem_singleton _)⟩ :
            Ek (k + 1)) ^ (k + 1) := Subtype.ext (hγ_step k).symm
      rw [h1, map_pow]; change (gk (k + 1) _ : L) ^ (k + 1) = _
      rw [hgk_γ (k + 1), hδ_step k, hgk_γ k]
    obtain ⟨_, h⟩ := ringHom_eq_on_adjoin_gen (hEm (Nat.le_succ k)) (gk k).toRingHom
      (gk (k + 1)).toRingHom
      (fun c hc ↦ IntermediateField.algebraMap_mem (IntermediateField.adjoin t.E {γ k}) ⟨c, hc⟩)
      (IntermediateField.subset_adjoin t.E _ (Set.mem_singleton _))
      (fun c ↦ (hgk_E (k + 1) c).trans (hgk_E k c).symm) hγ_eq x.1 x.2
    exact h
  let E_inf : Subfield K := ⨆ k, Ek k; let F_inf : Subfield L := ⨆ k, Fk k
  let g_inf : E_inf ≃+* F_inf := subfieldRingEquivISupNat Ek Fk hEm hFm gk hcompat
  have hg_inf_val : (B.comap F_inf.subtype).comap g_inf.toRingHom = A.comap E_inf.subtype := by
    ext z; obtain ⟨k, hk⟩ := (Subfield.mem_iSup_of_directed hEm.directed_le).mp z.2
    change (g_inf ⟨z.1, (Subfield.mem_iSup_of_directed hEm.directed_le).mpr ⟨k, hk⟩⟩ : L) ∈ B ↔
      (z : K) ∈ A
    dsimp only [g_inf]
    rw [subfieldRingEquivISupNat_apply Ek Fk hEm hFm gk hcompat k ⟨z.1, hk⟩]
    exact (hgk_val k ⟨z.1, hk⟩).symm
  have hE_inf_div : (A.comap E_inf.subtype).IsDivisibleValueGroup :=
    val_step_iSup_divisible t.div hγ_step hγ_ne hγ_tf
  obtain ⟨E_h, F_h, g_h, hEinf_Eh, hFinf_Fh, hEh_alg, _, hg_h_ext, hg_h_comap, hH_Eh, hEh_val,
    hEh_res⟩ := exists_henselization_iso g_inf hg_inf_val
  have _ : Countable E_inf := countable_iSup_nat Ek hEm fun k ↦ countable_adjoin_singleton t.E (γ k)
  have _ : Countable (relAlgClosure K E_inf) := countable_relAlgClosure E_inf
  have hEh_cnt : Countable E_h := Function.Injective.countable
    (f := fun x : E_h ↦ (⟨x.1, hEh_alg x.2⟩ : relAlgClosure K E_inf))
    (fun _ _ h ↦ Subtype.ext (congrArg (fun u : relAlgClosure K E_inf ↦ (u : K)) h))
  have htE_Eh : t.E ≤ E_h := fun x hx ↦
    hEinf_Eh ((Subfield.mem_iSup_of_directed hEm.directed_le).mpr
      ⟨0, IntermediateField.algebraMap_mem (IntermediateField.adjoin t.E {γ 0}) ⟨x, hx⟩⟩)
  have htF_Fh : t.F ≤ F_h := fun y hy ↦
    hFinf_Fh ((Subfield.mem_iSup_of_directed hFm.directed_le).mpr
      ⟨0, IntermediateField.algebraMap_mem (IntermediateField.adjoin t.F {δ 0}) ⟨y, hy⟩⟩)
  have hgh_tE : ∀ x : t.E, (g_h ⟨x.1, htE_Eh x.2⟩ : L) = (t.f x : L) := fun x ↦
    (hg_h_ext ⟨x.1, (Subfield.mem_iSup_of_directed hEm.directed_le).mpr
      ⟨0, IntermediateField.algebraMap_mem _ x⟩⟩).trans
      ((subfieldRingEquivISupNat_apply Ek Fk hEm hFm gk hcompat 0
        ⟨x.1, IntermediateField.algebraMap_mem _ x⟩).trans (hgk_E 0 x))
  let t' : PartialIso A B kA kB :=
    { E := E_h, F := F_h, f := g_h, cnt := hEh_cnt, val := hg_h_comap, hens := hH_Eh
      div := isDivisibleValueGroup_of_exists_val_eq hEinf_Eh hE_inf_div hEh_val
      kE := t.kE, kF := t.kF, hE := fun c ↦ htE_Eh (t.hE c), hF := fun d ↦ htF_Fh (t.hF d)
      ek := t.ek, hfe := fun c ↦ (hgh_tE ⟨c.1.1, t.hE c⟩).trans (t.hfe c)
      hres := fun z hzA ↦ by
        obtain ⟨z₀, hz₀A, hz₀_lt⟩ := hEh_res z hzA
        obtain ⟨k, hk⟩ := (Subfield.mem_iSup_of_directed hEm.directed_le).mp z₀.2
        obtain ⟨x, hxA, hx_lt⟩ := exists_residue_eq_of_valueGroup_torsionFree
          (rfl : A.comap t.E.subtype = A.comap t.E.subtype) (hγ_ne k) (hγ_tf k) hk hz₀A
        obtain ⟨c, hc_lt⟩ := t.hres x hxA; refine ⟨c, ?_⟩
        rw [show (z : K) - c.1.1 =
          ((z : K) - z₀.1) + ((z₀.1 - (x : K)) + ((x : K) - c.1.1)) by ring]
        exact (A.valuation.map_add _ _).trans_lt (max_lt hz₀_lt
          ((A.valuation.map_add _ _).trans_lt (max_lt hx_lt hc_lt))) }
  exact ⟨t', PartialIso.le_iff.mpr ⟨htE_Eh, htF_Fh, le_rfl, le_rfl, hgh_tE⟩,
    ⟨⟨γ 0, hEinf_Eh ((Subfield.mem_iSup_of_directed hEm.directed_le).mpr
      ⟨0, IntermediateField.subset_adjoin t.E {γ 0} (Set.mem_singleton (γ 0))⟩)⟩, hγ0_val⟩⟩

/-- Immediate extension step: adjoin an element `x ∉ t.E` whose simple extension `t.E(x)/t.E` is
immediate, using `ℵ₁`-saturation of `(L, B)` to realize a matching pseudo-limit. -/
theorem exists_partialIso_extend_immediate {K : Type u} {L : Type v}
    [_root_.Field K] [_root_.Field L] {A : ValuationSubring K} {B : ValuationSubring L}
    [HenselianLocalRing A] [HenselianLocalRing B] [CharZero (ResidueField A)]
    (hsatB : @Language.IsLambdaSaturated Language.valuedRing L (valStructure B) (Order.succ ℵ₀))
    {kA : Subfield K} {kB : Subfield L}
    (t : PartialIso A B kA kB) {x : K} (hx_not : x ∉ t.E)
    (hvg : ∀ z ∈ IntermediateField.adjoin t.E ({x} : Set K),
      z ≠ 0 → ∃ d : t.E, A.valuation z = A.valuation (d : K))
    (hres : ∀ z ∈ IntermediateField.adjoin t.E ({x} : Set K),
      z ∈ A → ∃ e : t.E, (e : K) ∈ A ∧ A.valuation (z - e) < 1) :
    ∃ t' : PartialIso A B kA kB, t.le t' ∧ x ∈ t'.E := by
  classical
  have _ : Countable t.E := t.cnt; have _ : CharZero K := charZero_of_charZero_residueField A
  have _ : HenselianLocalRing (A.comap t.E.subtype) := t.hens
  have _ : CharZero (ResidueField (A.comap t.E.subtype)) :=
    charZero_of_ringHom (residueMapOfComap (rfl : A.comap t.E.subtype = A.comap t.E.subtype))
  obtain ⟨a, ha_pc, hx_lim, hnolim⟩ := exists_pseudoCauchy_of_immediate_countable
    (rfl : A.comap t.E.subtype = A.comap t.E.subtype) (fun ⟨c, hc⟩ ↦ hx_not (hc ▸ c.2)) hvg hres
  have htr := ha_pc.isTranscendentalType_of_no_pseudoLimit_of_charZero_residueField hnolim
  have hb_pc : IsPseudoCauchy B (fun n ↦ (t.f (a n) : L)) :=
    (ha_pc.map t.val).map (rfl : B.comap t.F.subtype = B.comap t.F.subtype)
  obtain ⟨y, hy_lim⟩ := exists_pseudoLimit_of_aleph1_saturated hsatB hb_pc
  obtain ⟨g₀, hg₀_E, _, hg₀_val⟩ := ha_pc.exists_ringEquiv_adjoin_of_isTranscendentalType
    (rfl : A.comap t.E.subtype = A.comap t.E.subtype)
    (rfl : B.comap t.F.subtype = B.comap t.F.subtype) t.f t.val htr hx_lim hy_lim
  let Ex : Subfield K := (IntermediateField.adjoin t.E ({x} : Set K)).toSubfield
  let Fy : Subfield L := (IntermediateField.adjoin t.F ({y} : Set L)).toSubfield
  obtain ⟨E_h, F_h, g_h, hEx_Eh, hFy_Fh, hEh_alg, _, hg_h_ext, hg_h_comap, hH_Eh, hEh_val,
    hEh_res⟩ := exists_henselization_iso g₀ (by ext z; exact (hg₀_val z).symm)
  have _ : Countable Ex := countable_adjoin_singleton t.E x
  have _ : Countable (relAlgClosure K Ex) := countable_relAlgClosure Ex
  have hEh_cnt : Countable E_h := Function.Injective.countable
    (f := fun z : E_h ↦ (⟨z.1, hEh_alg z.2⟩ : relAlgClosure K Ex))
    (fun _ _ h ↦ Subtype.ext (congrArg (fun u : relAlgClosure K Ex ↦ (u : K)) h))
  have htE_Eh : t.E ≤ E_h := fun c hc ↦
    hEx_Eh (IntermediateField.algebraMap_mem (IntermediateField.adjoin t.E {x}) ⟨c, hc⟩)
  have htF_Fh : t.F ≤ F_h := fun d hd ↦
    hFy_Fh (IntermediateField.algebraMap_mem (IntermediateField.adjoin t.F {y}) ⟨d, hd⟩)
  have hgh_E : ∀ c : t.E, (g_h ⟨c.1, htE_Eh c.2⟩ : L) = (t.f c : L) := fun c ↦
    (hg_h_ext ⟨c.1, IntermediateField.algebraMap_mem (IntermediateField.adjoin t.E {x}) c⟩).trans
      (hg₀_E c)
  let t' : PartialIso A B kA kB :=
    { E := E_h, F := F_h, f := g_h, cnt := hEh_cnt, val := hg_h_comap, hens := hH_Eh
      div := isDivisibleValueGroup_of_exists_val_eq htE_Eh t.div fun z ↦ by
        obtain ⟨z₀, hz₀⟩ := hEh_val z
        obtain ⟨c, hc⟩ := ha_pc.exists_valuation_eq_of_isTranscendentalType
          (rfl : A.comap t.E.subtype = A.comap t.E.subtype) htr hx_lim z₀.2
        exact ⟨c, hz₀.trans hc⟩
      kE := t.kE, kF := t.kF, hE := fun c ↦ htE_Eh (t.hE c), hF := fun d ↦ htF_Fh (t.hF d)
      ek := t.ek, hfe := fun c ↦ (hgh_E ⟨c.1.1, t.hE c⟩).trans (t.hfe c)
      hres := fun z hzA ↦ by
        obtain ⟨z₀, hz₀A, hz₀_lt⟩ := hEh_res z hzA
        obtain ⟨e, heA, he_lt⟩ := ha_pc.exists_residue_eq_of_isTranscendentalType
          (rfl : A.comap t.E.subtype = A.comap t.E.subtype) htr hx_lim z₀.2 hz₀A
        obtain ⟨c, hc_lt⟩ := t.hres e heA; refine ⟨c, ?_⟩
        rw [show (z : K) - c.1.1 =
          ((z : K) - z₀.1) + ((z₀.1 - (e : K)) + ((e : K) - c.1.1)) by ring]
        exact (A.valuation.map_add _ _).trans_lt (max_lt hz₀_lt
          ((A.valuation.map_add _ _).trans_lt (max_lt he_lt hc_lt))) }
  exact ⟨t', PartialIso.le_iff.mpr ⟨htE_Eh, htF_Fh, le_rfl, le_rfl, hgh_E⟩,
    hEx_Eh (IntermediateField.subset_adjoin t.E {x} (Set.mem_singleton x))⟩

end ExtensionSteps

end PaperLib.FirstOrder.ValuedField
