module

public import PaperLib.KnotTheory.Braid.LawrenceKrammerBirman.FadellNeuwirthExact
public import PaperLib.GroupTheory.LimitGroup.Magnus
public import PaperLib.GroupTheory.MarkedGroup.Orderable
public import Mathlib.Data.List.Shortlex
public import Mathlib.GroupTheory.Nilpotent

import PaperLib.Algebra.Order.LeftOrderable
import PaperLib.GroupTheory.Commutator.ThreeSubgroups
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Monoid
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Find
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Nilpotent.LowerCentralSeries
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Algebra.FreeMonoid.Antidiagonal
import TauCeti.RingTheory.WordSeries.Basic

/-!
# Magnus Filtration, Bi-Orderability, and Residual Torsion-Free Nilpotence of Pure Braids

This module establishes the orderability and nilpotent residual structure of free groups and the
Artin pure braid groups `pureSubgroup n` under standard Lean axioms, building on
`FadellNeuwirthExact`:

1. **Magnus filtration and residual torsion-free nilpotence of free groups**: defines the Magnus
   dimension filtration on `MagnusUnitGroup X` and proves that every `FreeGroup X` is residually
   torsion-free nilpotent (`freeGroup_residually_torsionFree_nilpotent`) with trivial lower
   central series intersection (`freeGroup_iInf_lowerCentralSeries_eq_bot`).
2. **Magnus shortlex bi-order and coherent pure braid cone tower**: constructs the Magnus shortlex
   bi-positive cone `magnusShortlexCone n`, proves basis-conjugating invariance under
   `pureArtinRep n p`, and inductively builds the stabilized pure braid bi-positive cone tower
   `pureBiPositiveCone n`, deriving bi-orderability, left-orderability, local indicability,
   unique roots, and torsion-freeness of `pureSubgroup n`, along with non-bi-orderability of
   `BraidGroup m` for `3 ≤ m`.
3. **Residual torsion-free nilpotence of pure braids**: realizes the pure Artin action as
   unitriangular automorphisms of nilpotent quotients of `FreeGroup (Fin n)`, proving that every
   `pureSubgroup n` is residually torsion-free nilpotent with trivial lower central series
   intersection (`pureBraid_biOrderable_magnusResidNilp`, `pureBraid_lcs_witness`).

## Main declarations

- **Free-group residual torsion-free nilpotence**:
  `KnotTheory.KrammerGenusThurston.freeGroup_residually_torsionFree_nilpotent`,
  `KnotTheory.KrammerGenusThurston.freeGroup_iInf_lowerCentralSeries_eq_bot`.
- **Magnus shortlex cone & pure braid orderability tower**:
  `KnotTheory.KrammerGenusThurston.magnusShortlexCone`,
  `KnotTheory.KrammerGenusThurston.mem_magnusShortlexCone_iff`,
  `KnotTheory.KrammerGenusThurston.mem_magnusShortlexCone_of`,
  `KnotTheory.KrammerGenusThurston.magnusShortlexCone_pureArtinRep_invariant`,
  `KnotTheory.KrammerGenusThurston.pureBiPositiveCone`,
  `KnotTheory.KrammerGenusThurston.mem_pureBiPositiveCone_zero`,
  `KnotTheory.KrammerGenusThurston.mem_pureBiPositiveCone_combing`,
  `KnotTheory.KrammerGenusThurston.mem_pureBiPositiveCone_succ`,
  `KnotTheory.KrammerGenusThurston.mem_pureBiPositiveCone_pureCastSuccHom`,
  `KnotTheory.KrammerGenusThurston.pureBraid_isBiOrderable`,
  `KnotTheory.KrammerGenusThurston.pureBraid_isLeftOrderable`,
  `KnotTheory.KrammerGenusThurston.pureBraid_isLocallyIndicable`,
  `KnotTheory.KrammerGenusThurston.pureBraid_hasUniqueRoots`,
  `KnotTheory.KrammerGenusThurston.pureBraid_isMulTorsionFree`,
  `KnotTheory.KrammerGenusThurston.not_isBiOrderable_braidGroup`.
- **Pure braid residual torsion-free nilpotence & witness**:
  `KnotTheory.KrammerGenusThurston.pureBraid_residually_torsionFree_nilpotent`,
  `KnotTheory.KrammerGenusThurston.pureBraid_iInf_lowerCentralSeries_eq_bot`,
  `KnotTheory.KrammerGenusThurston.pureBraid_biOrderable_magnusResidNilp`,
  `KnotTheory.KrammerGenusThurston.pureBraid_lcs_witness`.
-/

public section

namespace KnotTheory.KrammerGenusThurston

open TauCeti TauCeti.BraidGroup

/-! ### Magnus Filtration, Bi-Orderability, and Residual Torsion-Free Nilpotence -/

section MagnusOrderAndNilpotence

universe u
open TauCeti.WordSeries

private lemma braidGroup_zero_eq_one (x : BraidGroup 0) : x = 1 :=
  BraidGroup.sigma_induction_on (p := fun x ↦ x = 1) x (fun i ↦ Fin.elim0 i) rfl
    (fun _ _ ha hb ↦ by simp [ha, hb]) (fun _ ha ↦ by simp [ha])


private def unitSeries {X : Type*} (u : MagnusUnitGroup X) : WordSeries X ℤ :=
    (u : (WordSeries X ℤ)ˣ)

private lemma unitSeries_one {X : Type*} : unitSeries (1 : MagnusUnitGroup X) = 1 := rfl

private lemma unitSeries_mul {X : Type*} (u v : MagnusUnitGroup X) :
    unitSeries (u * v) = unitSeries u * unitSeries v := rfl

private lemma unitSeries_injective {X : Type*} : Function.Injective (unitSeries (X := X)) :=
  fun _ _ h ↦ Subtype.ext (Units.ext h)

private lemma unitSeries_inv_mul {X : Type*} (u : MagnusUnitGroup X) :
    unitSeries u⁻¹ * unitSeries u = 1 := by rw [← unitSeries_mul, inv_mul_cancel, unitSeries_one]

private lemma unitSeries_mul_inv {X : Type*} (u : MagnusUnitGroup X) :
    unitSeries u * unitSeries u⁻¹ = 1 := by rw [← unitSeries_mul, mul_inv_cancel, unitSeries_one]

private def inIdeal {X : Type*} (k : ℕ) (f : WordSeries X ℤ) : Prop :=
  ∀ w : FreeMonoid X, w.toList.length < k → coeff w f = 0

private lemma inIdeal_zero {X : Type*} (k : ℕ) : inIdeal k (0 : WordSeries X ℤ) :=
  fun _ _ ↦ coeff_zero _

private lemma inIdeal_add {X : Type*} {k : ℕ} {f g : WordSeries X ℤ}
    (hf : inIdeal k f) (hg : inIdeal k g) : inIdeal k (f + g) := fun w hw ↦ by
  rw [coeff_add, hf w hw, hg w hw, add_zero]

private lemma inIdeal_neg {X : Type*} {k : ℕ} {f : WordSeries X ℤ} (hf : inIdeal k f) :
    inIdeal k (-f) := fun w hw ↦ by rw [coeff_neg, hf w hw, neg_zero]

private lemma inIdeal_sub {X : Type*} {k : ℕ} {f g : WordSeries X ℤ}
    (hf : inIdeal k f) (hg : inIdeal k g) : inIdeal k (f - g) := by
  rw [sub_eq_add_neg]; exact inIdeal_add hf (inIdeal_neg hg)

private lemma inIdeal_mono {X : Type*} {a b : ℕ} (hab : a ≤ b) {f : WordSeries X ℤ}
    (hf : inIdeal b f) : inIdeal a f := fun w hw ↦ hf w (lt_of_lt_of_le hw hab)

private lemma inIdeal_mul {X : Type*} {a b : ℕ} {f g : WordSeries X ℤ}
    (hf : inIdeal a f) (hg : inIdeal b g) : inIdeal (a + b) (f * g) := fun w hw ↦ by
  rw [coeff_mul]; refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hlen : p.1.toList.length + p.2.toList.length = w.toList.length := by
    rw [← List.length_append, ← FreeMonoid.toList_mul, Finset.mem_mulAntidiagonal.mp hp]
  by_cases h1 : p.1.toList.length < a
  · rw [hf p.1 h1, zero_mul]
  · rw [hg p.2 (by omega), mul_zero]

private lemma inIdeal_mul_left {X : Type*} {k : ℕ} (g : WordSeries X ℤ) {f : WordSeries X ℤ}
    (hf : inIdeal k f) : inIdeal k (g * f) := by
  simpa using inIdeal_mul (a := 0) (fun _ h ↦ (Nat.not_lt_zero _ h).elim) hf

private lemma inIdeal_mul_right {X : Type*} {k : ℕ} {f : WordSeries X ℤ} (hf : inIdeal k f)
    (g : WordSeries X ℤ) : inIdeal k (f * g) := by
  simpa using inIdeal_mul (b := 0) hf (fun _ h ↦ (Nat.not_lt_zero _ h).elim)

private lemma inIdeal_one_sub {X : Type*} (u : MagnusUnitGroup X) :
    inIdeal 1 (unitSeries u - 1) := fun w hw ↦ by
  obtain rfl : w = 1 := FreeMonoid.ext (List.length_eq_zero_iff.mp (by omega))
  simp [sub_eq_add_neg, unitSeries, coeff_one_coe_magnusUnitSubgroup, coeff_one]

private lemma inIdeal_X {α : Type*} (i : α) : inIdeal 1 (X i : WordSeries α ℤ) := fun v hv ↦ by
  obtain rfl : v = 1 := FreeMonoid.ext (List.length_eq_zero_iff.mp (by omega)); simp

private def magnusFiltration (X : Type*) (k : ℕ) : Subgroup (MagnusUnitGroup X) where
  carrier := {u | inIdeal (k + 1) (unitSeries u - 1)}
  one_mem' := by simpa [unitSeries_one] using inIdeal_zero (X := X) (k + 1)
  mul_mem' {u v} hu hv := by
    change inIdeal (k + 1) _
    rw [show unitSeries (u * v) - 1 = (unitSeries u - 1) + unitSeries u * (unitSeries v - 1) by
      rw [unitSeries_mul, mul_sub, mul_one]; abel]
    exact inIdeal_add hu (inIdeal_mul_left _ hv)
  inv_mem' {u} hu := by
    change inIdeal (k + 1) _
    rw [show unitSeries u⁻¹ - 1 = -(unitSeries u⁻¹ * (unitSeries u - 1)) by
      rw [mul_sub, mul_one, unitSeries_inv_mul, neg_sub]]
    exact inIdeal_neg (inIdeal_mul_left _ hu)

private instance instNormalMagnusFiltration (X : Type*) (k : ℕ) :
    (magnusFiltration X k).Normal where
  conj_mem u hu h := by
    change inIdeal (k + 1) _
    rw [show unitSeries (h * u * h⁻¹) - 1 = unitSeries h * (unitSeries u - 1) * unitSeries h⁻¹ by
      rw [unitSeries_mul, unitSeries_mul, mul_sub, sub_mul, mul_one, unitSeries_mul_inv]]
    exact inIdeal_mul_right (inIdeal_mul_left _ hu) _

private lemma magnusFiltration_zero (X : Type*) : magnusFiltration X 0 = ⊤ :=
  eq_top_iff.mpr fun u _ ↦ inIdeal_one_sub u

private lemma magnusFiltration_antitone (X : Type*) {a b : ℕ} (hab : a ≤ b) :
    magnusFiltration X b ≤ magnusFiltration X a := fun _ hu ↦
  inIdeal_mono (Nat.add_le_add_right hab 1) hu

private lemma commutator_magnusFiltration_le (X : Type*) (a b : ℕ) :
    ⁅magnusFiltration X a, magnusFiltration X b⁆ ≤ magnusFiltration X (a + b + 1) := by
  rw [Subgroup.commutator_le]; intro u hu v hv
  change inIdeal (a + b + 1 + 1) (unitSeries (u * v * u⁻¹ * v⁻¹) - 1)
  have hinv : unitSeries v * unitSeries u * (unitSeries u⁻¹ * unitSeries v⁻¹) = 1 := by
    rw [← unitSeries_mul, ← unitSeries_mul, ← unitSeries_mul,
      show v * u * (u⁻¹ * v⁻¹) = 1 by group, unitSeries_one]
  rw [show unitSeries (u * v * u⁻¹ * v⁻¹) - 1 =
      ((unitSeries u - 1) * (unitSeries v - 1) - (unitSeries v - 1) * (unitSeries u - 1)) *
        (unitSeries u⁻¹ * unitSeries v⁻¹) by
    rw [show (unitSeries u - 1) * (unitSeries v - 1) - (unitSeries v - 1) * (unitSeries u - 1) =
      unitSeries u * unitSeries v - unitSeries v * unitSeries u by
        simp only [sub_mul, mul_sub, one_mul, mul_one]; abel,
      sub_mul, hinv, unitSeries_mul, unitSeries_mul, unitSeries_mul, mul_assoc, mul_assoc],
    show a + b + 1 + 1 = (a + 1) + (b + 1) by omega]
  exact inIdeal_mul_right (inIdeal_sub (inIdeal_mul hu hv)
    (by rw [add_comm (a + 1)]; exact inIdeal_mul hv hu)) _

private lemma magnusQuot_isNilpotent (X : Type*) (k : ℕ) :
    Group.IsNilpotent (MagnusUnitGroup X ⧸ magnusFiltration X k) := by
  have hle : ∀ r, (⊤ : Subgroup (MagnusUnitGroup X)).lowerCentralSeries r ≤
      magnusFiltration X r := fun r ↦ by
    induction r with
    | zero => rw [Subgroup.lowerCentralSeries_zero, magnusFiltration_zero]
    | succ r ih =>
      rw [Subgroup.lowerCentralSeries_succ]
      calc ⁅(⊤ : Subgroup (MagnusUnitGroup X)).lowerCentralSeries r, ⊤⁆
          ≤ ⁅magnusFiltration X r, magnusFiltration X 0⁆ := by
            rw [magnusFiltration_zero]; exact Subgroup.commutator_mono ih le_rfl
        _ ≤ magnusFiltration X (r + 1) := by simpa using commutator_magnusFiltration_le X r 0
  rw [Subgroup.nilpotent_iff_lowerCentralSeries]; refine ⟨k, ?_⟩
  rw [← Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective (magnusFiltration X k)),
    ← Subgroup.map_lowerCentralSeries, eq_bot_iff, Subgroup.map_le_iff_le_comap]
  exact (hle k).trans fun u hu ↦ (QuotientGroup.eq_one_iff u).mpr hu

private lemma magnusQuot_isMulTorsionFree (X : Type*) (k : ℕ) :
    IsMulTorsionFree (MagnusUnitGroup X ⧸ magnusFiltration X k) := by
  classical
  have hpow : ∀ (u : MagnusUnitGroup X) {d : ℕ} (_ : 1 ≤ d), inIdeal d (unitSeries u - 1) →
      ∀ m : ℕ, inIdeal (d + 1) (unitSeries (u ^ m) - 1 - C (m : ℤ) * (unitSeries u - 1)) :=
    fun u d hd hu m ↦ by
      induction m with
      | zero => simpa [unitSeries_one] using inIdeal_zero (X := X) (d + 1)
      | succ m ih =>
        have hpm : inIdeal d (unitSeries (u ^ m) - 1) := by
          simpa [sub_add_cancel] using inIdeal_add (inIdeal_mono (by omega : d ≤ d + 1) ih)
            (inIdeal_mul_left (C (m : ℤ)) hu)
        rw [show unitSeries (u ^ (m + 1)) - 1 - C ((m + 1 : ℕ) : ℤ) * (unitSeries u - 1) =
            (unitSeries (u ^ m) - 1 - C (m : ℤ) * (unitSeries u - 1)) +
              (unitSeries (u ^ m) - 1) * (unitSeries u - 1) by
          simp only [pow_succ, unitSeries_mul, Nat.cast_add, Nat.cast_one, map_add, map_one,
            add_mul, one_mul, sub_mul, mul_sub, mul_one]; abel]
        exact inIdeal_add ih (inIdeal_mono (by omega : d + 1 ≤ d + d) (inIdeal_mul hpm hu))
  rw [isMulTorsionFree_iff_not_isOfFinOrder]; intro q hq hfin
  obtain ⟨m, hm, hqm⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hqm
  apply hq; rw [QuotientGroup.eq_one_iff]; by_contra hnot
  have hex : ∃ d, ¬ inIdeal (d + 1) (unitSeries u - 1) := ⟨k, hnot⟩
  let d₀ := Nat.find hex
  have hd₀_not : ¬ inIdeal (d₀ + 1) (unitSeries u - 1) := Nat.find_spec hex
  have hd₀_le : d₀ ≤ k := Nat.find_min' hex hnot
  have hd₀_pos : 1 ≤ d₀ := by
    by_contra h0; rw [show d₀ = 0 by omega] at hd₀_not; exact hd₀_not (inIdeal_one_sub u)
  have hd₀_in : inIdeal d₀ (unitSeries u - 1) := by
    have h := Nat.find_min hex (by omega : d₀ - 1 < d₀); push Not at h
    rwa [show d₀ - 1 + 1 = d₀ by omega] at h
  have hsmul : inIdeal (d₀ + 1) (C (m : ℤ) * (unitSeries u - 1)) := by
    simpa [sub_sub_cancel] using inIdeal_sub
      (inIdeal_mono (by omega : d₀ + 1 ≤ k + 1) hqm) (hpow u hd₀_pos hd₀_in m)
  apply hd₀_not; intro w hw
  have h0 := hsmul w hw; rw [coeff_C_mul] at h0
  exact (mul_eq_zero.mp h0).resolve_left (Int.natCast_ne_zero.mpr (by omega))

private lemma iInf_lowerCentralSeries_eq_bot_of_residNilp {G : Type u} [Group G]
    (h : ∀ g : G, g ≠ 1 → ∃ (Q : Type u) (_ : Group Q) (_ : Group.IsNilpotent Q)
      (φ : G →* Q), φ g ≠ 1) : ⨅ k : ℕ, (⊤ : Subgroup G).lowerCentralSeries k = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]; intro g hg; by_contra hg1
  obtain ⟨Q, _, hnil, φ, hφ⟩ := h g hg1
  obtain ⟨c, hc⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp hnil
  have hle : ((⊤ : Subgroup G).map φ).lowerCentralSeries c ≤
      (⊤ : Subgroup Q).lowerCentralSeries c := Subgroup.lowerCentralSeries_mono c le_top
  rw [← Subgroup.map_lowerCentralSeries] at hle
  have hmem := hle ⟨g, (Subgroup.mem_iInf.mp hg) c, rfl⟩
  rw [hc, Subgroup.mem_bot] at hmem; exact hφ hmem

/-- Every free group `FreeGroup X` is residually torsion-free nilpotent via the Magnus
dimension filtration on `MagnusUnitGroup X`. -/
theorem freeGroup_residually_torsionFree_nilpotent (X : Type u) (g : FreeGroup X) (hg : g ≠ 1) :
    ∃ (Q : Type u) (_ : Group Q) (_ : Group.IsNilpotent Q) (_ : IsMulTorsionFree Q)
      (φ : FreeGroup X →* Q), φ g ≠ 1 := by
  have hne : FreeGroup.magnusHom ℤ g ≠ 1 := fun h ↦
    hg (FreeGroup.magnusHom_int_injective X (h.trans (map_one _).symm))
  obtain ⟨w, hw⟩ : ∃ w : FreeMonoid X, coeff w (unitSeries (FreeGroup.magnusHom ℤ g) - 1) ≠ 0 := by
    by_contra hall; push Not at hall
    exact hne (unitSeries_injective (sub_eq_zero.mp
      (WordSeries.ext fun w ↦ by simpa [unitSeries_one, coeff_zero] using hall w)))
  refine ⟨MagnusUnitGroup X ⧸ magnusFiltration X w.toList.length, inferInstance,
    magnusQuot_isNilpotent X _, magnusQuot_isMulTorsionFree X _,
    (QuotientGroup.mk' (magnusFiltration X w.toList.length)).comp (FreeGroup.magnusHom ℤ),
    fun h1 ↦ hw ((QuotientGroup.eq_one_iff _).mp h1 w (Nat.lt_succ_self _))⟩

/-- Magnus's theorem: the lower central series of every free group has trivial intersection. -/
theorem freeGroup_iInf_lowerCentralSeries_eq_bot (X : Type u) :
    ⨅ k : ℕ, (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k = ⊥ :=
  iInf_lowerCentralSeries_eq_bot_of_residNilp fun g hg ↦ by
    obtain ⟨Q, hG, hN, _, φ, hφ⟩ := freeGroup_residually_torsionFree_nilpotent X g hg
    exact ⟨Q, hG, hN, φ, hφ⟩

/-! #### Continuous Substitution on `WordSeries (Fin n) ℤ` -/

private noncomputable def wordsOfLen (n : ℕ) : ℕ → Finset (FreeMonoid (Fin n))
  | 0 => {1}
  | d + 1 => by
    classical
    exact (Finset.univ : Finset (Fin n)).biUnion fun i ↦
      (wordsOfLen n d).image (fun w ↦ FreeMonoid.of i * w)

private lemma mem_wordsOfLen {n d : ℕ} {w : FreeMonoid (Fin n)} :
    w ∈ wordsOfLen n d ↔ w.toList.length = d := by
  classical induction d generalizing w with
  | zero => simp [wordsOfLen, FreeMonoid.ext_iff]
  | succ d ih =>
    simp only [wordsOfLen, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, ih]
    refine ⟨by rintro ⟨i, u, hu, rfl⟩; simp [hu], fun hlen ↦ ?_⟩
    cases hl : w.toList with
    | nil => simp [hl] at hlen
    | cons i tl =>
      exact ⟨i, FreeMonoid.ofList tl, by simp [hl] at hlen; omega, FreeMonoid.ext (by simp [hl])⟩

private noncomputable def wordsLe (n L : ℕ) : Finset (FreeMonoid (Fin n)) := by
  classical
  exact (Finset.range (L + 1)).biUnion (wordsOfLen n)

private lemma mem_wordsLe {n L : ℕ} {w : FreeMonoid (Fin n)} :
    w ∈ wordsLe n L ↔ w.toList.length ≤ L := by
  classical simp only [wordsLe, Finset.mem_biUnion, Finset.mem_range, mem_wordsOfLen]
  exact ⟨fun ⟨_, _, heq⟩ ↦ by omega, fun hle ↦ ⟨w.toList.length, by omega, rfl⟩⟩

private noncomputable def wordEval {n : ℕ} (h : Fin n → WordSeries (Fin n) ℤ)
    (w : FreeMonoid (Fin n)) : WordSeries (Fin n) ℤ := (w.toList.map h).prod

private lemma inIdeal_list_prod {n : ℕ} {h : Fin n → WordSeries (Fin n) ℤ}
    (hh : ∀ i, inIdeal 1 (h i)) (l : List (Fin n)) : inIdeal l.length (l.map h).prod := by
  induction l with
  | nil => exact fun _ h0 ↦ (Nat.not_lt_zero _ h0).elim
  | cons a tl ih => simpa [List.length_cons, add_comm 1] using inIdeal_mul (hh a) ih

private lemma inIdeal_wordEval_sub_monomial {n : ℕ} {h : Fin n → WordSeries (Fin n) ℤ}
    (hh : ∀ i, inIdeal 2 (h i - X i)) (w : FreeMonoid (Fin n)) :
    inIdeal (w.toList.length + 1) (wordEval h w - monomial w 1) := by
  have hh1 : ∀ i, inIdeal 1 (h i) := fun i ↦ by
    simpa [sub_add_cancel] using inIdeal_add (inIdeal_mono (by omega : 1 ≤ 2) (hh i)) (inIdeal_X i)
  have haux : ∀ l : List (Fin n),
      inIdeal (l.length + 1) ((l.map h).prod - monomial (FreeMonoid.ofList l) 1) := fun l ↦ by
    induction l with
    | nil =>
      rw [List.map_nil, List.prod_nil, show monomial (FreeMonoid.ofList ([] : List (Fin n)))
        (1 : ℤ) = 1 by ext v; simp [coeff_monomial, coeff_one], sub_self]
      exact inIdeal_zero _
    | cons a tl ih =>
      have hmono : monomial (FreeMonoid.ofList (a :: tl)) (1 : ℤ) =
          X a * monomial (FreeMonoid.ofList tl) 1 := by
        rw [← list_prod_X, ← list_prod_X, List.map_cons, List.prod_cons]
      rw [show ((a :: tl).map h).prod - monomial (FreeMonoid.ofList (a :: tl)) 1 =
          (h a - X a) * (tl.map h).prod +
            X a * ((tl.map h).prod - monomial (FreeMonoid.ofList tl) 1) by
        rw [List.map_cons, List.prod_cons, hmono]; simp only [sub_mul, mul_sub]; abel,
        List.length_cons]
      exact inIdeal_add (inIdeal_mono (by omega : tl.length + 1 + 1 ≤ 2 + tl.length)
        (inIdeal_mul (hh a) (inIdeal_list_prod hh1 tl)))
        (inIdeal_mono (by omega : tl.length + 1 + 1 ≤ 1 + (tl.length + 1))
          (inIdeal_mul (inIdeal_X a) ih))
  simpa [wordEval] using haux w.toList

private lemma coeff_finset_sum {X ι : Type*} (s : Finset ι) (F : ι → WordSeries X ℤ)
    (v : FreeMonoid X) : coeff v (∑ i ∈ s, F i) = ∑ i ∈ s, coeff v (F i) := by
  classical induction s using Finset.induction_on with
  | empty => simp [coeff_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, coeff_add, ih, Finset.sum_insert ha]

private noncomputable def evalTrunc {n : ℕ} (h : Fin n → WordSeries (Fin n) ℤ) (L : ℕ)
    (f : WordSeries (Fin n) ℤ) : WordSeries (Fin n) ℤ :=
  ∑ w ∈ wordsLe n L, C (coeff w f) * wordEval h w

private noncomputable def substSeries {n : ℕ} (h : Fin n → WordSeries (Fin n) ℤ)
    (f : WordSeries (Fin n) ℤ) : WordSeries (Fin n) ℤ :=
  WordSeries.mk fun v ↦ ∑ w ∈ wordsLe n v.toList.length, coeff w f * coeff v (wordEval h w)

private lemma coeff_substSeries_eq_evalTrunc {n : ℕ} {h : Fin n → WordSeries (Fin n) ℤ}
    (hh : ∀ i, inIdeal 1 (h i)) {L : ℕ} (f : WordSeries (Fin n) ℤ) {v : FreeMonoid (Fin n)}
    (hv : v.toList.length ≤ L) : coeff v (substSeries h f) = coeff v (evalTrunc h L f) := by
  rw [substSeries, coeff_mk, evalTrunc, coeff_finset_sum]; simp only [coeff_C_mul]
  exact Finset.sum_subset (fun w hw ↦ mem_wordsLe.mpr (le_trans (mem_wordsLe.mp hw) hv))
    fun w _ hw_not ↦ by
      rw [wordEval, inIdeal_list_prod hh w.toList v (by have := mt mem_wordsLe.mpr hw_not; omega),
        mul_zero]

private noncomputable def substSeriesRingHom {n : ℕ} (h : Fin n → WordSeries (Fin n) ℤ)
    (hh : ∀ i, inIdeal 1 (h i)) : WordSeries (Fin n) ℤ →+* WordSeries (Fin n) ℤ where
  toFun := substSeries h
  map_one' := by
    classical
    ext v
    rw [substSeries, coeff_mk, ← Finset.add_sum_erase (wordsLe n v.toList.length) _
      (mem_wordsLe.mpr (by simp : (1 : FreeMonoid (Fin n)).toList.length ≤ _)), coeff_one,
      ite_eq_left_iff.mpr (fun h0 ↦ (h0 rfl).elim), one_mul, Finset.sum_eq_zero, add_zero]
    · simp [wordEval, coeff_one]
    · intro w hw; rcases Finset.mem_erase.mp hw with ⟨hw1, _⟩
      rw [coeff_one, ite_eq_right_iff.mpr (fun h0 ↦ (hw1 h0).elim), zero_mul]
  map_zero' := by ext v; simp [substSeries, coeff_mk, coeff_zero]
  map_add' f g := by ext v; simp only [substSeries, coeff_mk, coeff_add, add_mul,
    Finset.sum_add_distrib]
  map_mul' f g := by
    classical
    ext v; set L := v.toList.length
    have hdiff : ∀ a, inIdeal (L + 1) (substSeries h a - evalTrunc h L a) := fun a u hu ↦ by
      rw [sub_eq_add_neg, coeff_add, coeff_neg,
        coeff_substSeries_eq_evalTrunc hh a (L := L) (by omega), add_neg_cancel]
    have hprod_in : inIdeal (L + 1) (substSeries h f * substSeries h g -
        evalTrunc h L f * evalTrunc h L g) := by
      rw [show substSeries h f * substSeries h g - evalTrunc h L f * evalTrunc h L g =
          (substSeries h f - evalTrunc h L f) * substSeries h g +
            evalTrunc h L f * (substSeries h g - evalTrunc h L g) by
        simp only [sub_mul, mul_sub]; abel]
      exact inIdeal_add (inIdeal_mul_right (hdiff f) _) (inIdeal_mul_left _ (hdiff g))
    have hstep1 : coeff v (substSeries h f * substSeries h g) =
        coeff v (evalTrunc h L f * evalTrunc h L g) := by
      have h0 := hprod_in v (Nat.lt_succ_self L)
      rw [sub_eq_add_neg, coeff_add, coeff_neg] at h0; omega
    have hCcomm : ∀ (r : ℤ) (s : WordSeries (Fin n) ℤ), C r * s = s * C r := fun r s ↦ by
      ext x; rw [coeff_C_mul, coeff_mul_C, mul_comm]
    have hterm : ∀ u w : FreeMonoid (Fin n),
        C (coeff u f) * wordEval h u * (C (coeff w g) * wordEval h w) =
          C (coeff u f * coeff w g) * wordEval h (u * w) := fun u w ↦ by
      rw [show wordEval h (u * w) = wordEval h u * wordEval h w by simp [wordEval], map_mul,
        mul_assoc, ← mul_assoc (wordEval h u), ← hCcomm, mul_assoc, mul_assoc]
    rw [hstep1, coeff_substSeries_eq_evalTrunc hh (f * g) le_rfl, evalTrunc, evalTrunc, evalTrunc,
      Finset.sum_mul]; simp_rw [Finset.mul_sum, hterm]; simp only [coeff_finset_sum, coeff_C_mul]
    rw [← Finset.sum_product (s := wordsLe n L) (t := wordsLe n L)
      (f := fun p ↦ (coeff p.1 f * coeff p.2 g) * coeff v (wordEval h (p.1 * p.2)))]
    have h_lhs : ∑ z ∈ wordsLe n L, coeff z (f * g) * coeff v (wordEval h z) =
        ∑ p ∈ (wordsLe n L).biUnion Finset.mulAntidiagonal,
          (coeff p.1 f * coeff p.2 g) * coeff v (wordEval h (p.1 * p.2)) := by
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [coeff_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun p hp ↦ by rw [Finset.mem_mulAntidiagonal.mp hp]
      · intro z₁ _ z₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
        intro p hp1 hp2
        exact hne
          ((Finset.mem_mulAntidiagonal.mp hp1).symm.trans (Finset.mem_mulAntidiagonal.mp hp2))
    rw [h_lhs]
    refine Finset.sum_subset (fun p hp ↦ ?_) (fun p _ hp_not ↦ ?_)
    · rcases Finset.mem_biUnion.mp hp with ⟨z, hz, hpz⟩
      have hlen : p.1.toList.length + p.2.toList.length ≤ L := by
        rw [← List.length_append, ← FreeMonoid.toList_mul, Finset.mem_mulAntidiagonal.mp hpz]
        exact mem_wordsLe.mp hz
      exact Finset.mem_product.mpr ⟨mem_wordsLe.mpr (by omega), mem_wordsLe.mpr (by omega)⟩
    · have hgt : L < (p.1 * p.2).toList.length := by
        by_contra hle; exact hp_not (Finset.mem_biUnion.mpr ⟨p.1 * p.2, mem_wordsLe.mpr (by omega),
          Finset.mem_mulAntidiagonal.mpr rfl⟩)
      rw [wordEval, inIdeal_list_prod hh (p.1 * p.2).toList v hgt, mul_zero]

private lemma pureArtinRep_magnus_sub_self_inIdeal (n : ℕ) (p : pureSubgroup n) {d : ℕ}
    {w : FreeGroup (Fin n)} (hw : inIdeal d (unitSeries (FreeGroup.magnusHom ℤ w) - 1)) :
    inIdeal (d + 1) (unitSeries (FreeGroup.magnusHom ℤ (pureArtinRep n p w)) -
      unitSeries (FreeGroup.magnusHom ℤ w)) := by
  classical
  let h : Fin n → WordSeries (Fin n) ℤ :=
    fun i ↦ unitSeries (FreeGroup.magnusHom ℤ (pureArtinRep n p (FreeGroup.of i))) - 1
  have hh2 : ∀ i, inIdeal 2 (h i - X i) := fun i ↦ by
    obtain ⟨c, hc⟩ := exists_conj_artinRep_of n p.1 i
    rw [mem_pureSubgroup.mp p.2, Equiv.Perm.one_apply] at hc
    set C := unitSeries (FreeGroup.magnusHom ℤ c)
    set Cinv := unitSeries (FreeGroup.magnusHom ℤ c)⁻¹
    have h1 : h i + 1 = C * (1 + X i) * Cinv := by
      simp only [h, sub_add_cancel, pureArtinRep_apply, hc, map_mul, map_inv, unitSeries_mul]
      rw [show unitSeries (FreeGroup.magnusHom ℤ (FreeGroup.of i)) = 1 + X i from
        FreeGroup.coe_magnusHom_of ℤ i]
    rw [show h i - X i = (C - 1) * X i * Cinv + X i * (Cinv - 1) by
      have hCC : C * Cinv = 1 := unitSeries_mul_inv _
      have := congrArg (fun x ↦ x - 1 - X i) h1; simp only [add_sub_cancel_right] at this
      rw [this]; simp only [mul_add, mul_one, add_mul, sub_mul, mul_sub, one_mul, hCC]; abel]
    exact inIdeal_add (inIdeal_mul_right (inIdeal_mul (inIdeal_one_sub _) (inIdeal_X i)) _)
      (inIdeal_mul (inIdeal_X i) (inIdeal_one_sub _))
  have hh1 : ∀ i, inIdeal 1 (h i) := fun _ ↦ inIdeal_one_sub _
  let F := substSeriesRingHom h hh1
  have hconst : ∀ u : MagnusUnitGroup (Fin n), constantCoeff (F (unitSeries u)) = 1 := fun u ↦ by
    rw [constantCoeff_apply]; change coeff 1 (substSeries h (unitSeries u)) = 1
    rw [substSeries, coeff_mk, show wordsLe n (1 : FreeMonoid (Fin n)).toList.length = {1} by
      ext x; simp [mem_wordsLe, FreeMonoid.ext_iff], Finset.sum_singleton, unitSeries,
      coeff_one_coe_magnusUnitSubgroup, one_mul]; simp [wordEval, coeff_one]
  let Φ : MagnusUnitGroup (Fin n) →* MagnusUnitGroup (Fin n) :=
    { toFun := fun u ↦ magnusUnitOfConstantCoeffEqOne (F (unitSeries u)) (hconst u)
      map_one' := unitSeries_injective (by
        rw [unitSeries, coe_magnusUnitOfConstantCoeffEqOne, unitSeries_one, map_one])
      map_mul' := fun u v ↦ unitSeries_injective (by
        have hu_eq : ∀ x, unitSeries (magnusUnitOfConstantCoeffEqOne (F (unitSeries x))
            (hconst x)) = F (unitSeries x) := fun x ↦ by
          dsimp only [unitSeries]; exact coe_magnusUnitOfConstantCoeffEqOne _ _
        rw [hu_eq, unitSeries_mul (magnusUnitOfConstantCoeffEqOne _ _), hu_eq, hu_eq,
          unitSeries_mul, map_mul]) }
  have hFX : ∀ i, F (X i) = h i := fun i ↦ by
    ext v; change coeff v (substSeries h (X i)) = coeff v (h i)
    by_cases hv : v = 1
    · subst hv; rw [substSeries, coeff_mk, hh1 i 1 (by simp)]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      obtain rfl : x = 1 := FreeMonoid.ext (List.length_eq_zero_iff.mp (by
        have := mem_wordsLe.mp hx; simp only [FreeMonoid.toList_one,
          List.length_nil] at this; omega))
      simp [coeff_X]
    · have hpos : 1 ≤ v.toList.length :=
        Nat.pos_of_ne_zero fun h0 ↦ hv (FreeMonoid.ext (List.length_eq_zero_iff.mp h0))
      rw [substSeries, coeff_mk, ← Finset.add_sum_erase _ _
        (mem_wordsLe.mpr (by simpa using hpos : (FreeMonoid.of i).toList.length ≤ v.toList.length)),
        coeff_X, ite_eq_left_iff.mpr (fun h0 ↦ (h0 rfl).elim), one_mul,
        show wordEval h (FreeMonoid.of i) = h i by simp [wordEval], Finset.sum_eq_zero, add_zero]
      intro x hx; rcases Finset.mem_erase.mp hx with ⟨hne, _⟩
      rw [coeff_X, ite_eq_right_iff.mpr (fun h0 ↦ (hne h0).elim), zero_mul]
  have hhom : Φ.comp (FreeGroup.magnusHom ℤ) =
      (FreeGroup.magnusHom ℤ).comp (pureArtinRep n p).toMonoidHom := by
    apply FreeGroup.ext_hom; intro i; apply unitSeries_injective
    simp only [MonoidHom.comp_apply, Φ, MonoidHom.coe_mk, OneHom.coe_mk, unitSeries,
      coe_magnusUnitOfConstantCoeffEqOne]
    rw [show ((FreeGroup.magnusHom ℤ (FreeGroup.of i) : (WordSeries (Fin n) ℤ)ˣ) :
        WordSeries (Fin n) ℤ) = 1 + X i from FreeGroup.coe_magnusHom_of ℤ i, map_add, map_one, hFX]
    simp [h, unitSeries]
  have hsub : substSeries h (unitSeries (FreeGroup.magnusHom ℤ w)) =
      unitSeries (FreeGroup.magnusHom ℤ (pureArtinRep n p w)) := by
    have hval := congrArg unitSeries (DFunLike.congr_fun hhom w)
    change unitSeries (Φ (FreeGroup.magnusHom ℤ w)) =
      unitSeries (FreeGroup.magnusHom ℤ (pureArtinRep n p w)) at hval
    dsimp only [Φ, MonoidHom.coe_mk, OneHom.coe_mk] at hval
    rw [unitSeries, coe_magnusUnitOfConstantCoeffEqOne] at hval
    exact hval
  have heq : substSeries h (unitSeries (FreeGroup.magnusHom ℤ w) - 1) -
      (unitSeries (FreeGroup.magnusHom ℤ w) - 1) =
      unitSeries (FreeGroup.magnusHom ℤ (pureArtinRep n p w)) -
        unitSeries (FreeGroup.magnusHom ℤ w) := by
    change F (unitSeries (FreeGroup.magnusHom ℤ w) - 1) - _ = _
    rw [map_sub, map_one]; change substSeries h _ - 1 - _ = _; rw [hsub]; abel
  rw [← heq]; intro v hv
  set f := unitSeries (FreeGroup.magnusHom ℤ w) - 1
  rw [sub_eq_add_neg, coeff_add, coeff_neg, substSeries, coeff_mk]
  have hsum : ∑ x ∈ wordsLe n v.toList.length, coeff x f * coeff v (wordEval h x) = coeff v f := by
    rw [← Finset.add_sum_erase _ _ (mem_wordsLe.mpr le_rfl)]
    have hdiag : coeff v f * coeff v (wordEval h v) = coeff v f := by
      by_cases hlt : v.toList.length < d; · rw [hw v hlt, zero_mul]
      have h0 := inIdeal_wordEval_sub_monomial hh2 v v (Nat.lt_succ_self _)
      rw [sub_eq_add_neg, coeff_add, coeff_neg, coeff_monomial,
        ite_eq_left_iff.mpr (fun h0 ↦ (h0 rfl).elim)] at h0
      rw [show coeff v (wordEval h v) = 1 by omega, mul_one]
    have hoff : ∑ x ∈ (wordsLe n v.toList.length).erase v, coeff x f * coeff v (wordEval h x) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        rcases Finset.mem_erase.mp hx with ⟨hne, hxm⟩
        have hxle := mem_wordsLe.mp hxm
        by_cases hlt : x.toList.length < d; · rw [hw x hlt, zero_mul]
        have h0 := inIdeal_wordEval_sub_monomial hh2 x v (by omega)
        rw [sub_eq_add_neg, coeff_add, coeff_neg, coeff_monomial,
          ite_eq_right_iff.mpr (fun h0 ↦ (hne h0.symm).elim), neg_zero, add_zero] at h0
        rw [h0, mul_zero]
    rw [hdiag, hoff, add_zero]
  rw [hsum, add_neg_cancel]

/-! #### Magnus Shortlex Bi-Order and Coherent Pure Braid Bi-Positive Cone Tower -/

private def wordLt {n : ℕ} (u v : FreeMonoid (Fin n)) : Prop :=
  List.Shortlex (· < ·) u.toList v.toList

private lemma wordLt_wf (n : ℕ) : WellFounded (wordLt (n := n)) :=
  InvImage.wf FreeMonoid.toList (List.Shortlex.wf wellFounded_lt)

private lemma listLex_trans {n : ℕ} : ∀ {a b c : List (Fin n)},
    List.Lex (· < ·) a b → List.Lex (· < ·) b c → List.Lex (· < ·) a c
  | _, _, _, .nil, .rel _ => .nil
  | _, _, _, .nil, .cons _ => .nil
  | _, _, _, .rel h1, .rel h2 => .rel (lt_trans h1 h2)
  | _, _, _, .rel h1, .cons _ => .rel h1
  | _, _, _, .cons _, .rel h2 => .rel h2
  | _, _, _, .cons h1, .cons h2 => .cons (listLex_trans h1 h2)

private lemma wordLt_trans {n : ℕ} {a b c : FreeMonoid (Fin n)}
    (hab : wordLt a b) (hbc : wordLt b c) : wordLt a c := by
  change Prod.Lex (· < ·) (List.Lex (· < ·)) (a.toList.length, a.toList)
    (b.toList.length, b.toList) at hab
  change Prod.Lex (· < ·) (List.Lex (· < ·)) (b.toList.length, b.toList)
    (c.toList.length, c.toList) at hbc
  change Prod.Lex (· < ·) (List.Lex (· < ·)) (a.toList.length, a.toList)
    (c.toList.length, c.toList)
  rw [Prod.lex_def] at hab hbc ⊢
  rcases hab with h1 | ⟨he1, h1⟩ <;> rcases hbc with h2 | ⟨he2, h2⟩
  · exact Or.inl (lt_trans h1 h2)
  · exact Or.inl (he2 ▸ h1)
  · exact Or.inl (he1 ▸ h2)
  · exact Or.inr ⟨he1.trans he2, listLex_trans h1 h2⟩

private lemma wordLt_len_le {n : ℕ} {a b : FreeMonoid (Fin n)} (h : wordLt a b) :
    a.toList.length ≤ b.toList.length := by
  change Prod.Lex (· < ·) (List.Lex (· < ·)) _ _ at h; rw [Prod.lex_def] at h
  dsimp only at h
  rcases h with h | ⟨h, _⟩ <;> omega

private lemma wordLt_of_len_lt {n : ℕ} {a b : FreeMonoid (Fin n)}
    (h : a.toList.length < b.toList.length) : wordLt a b := Prod.Lex.left _ _ h

private def isMagnusPos {n : ℕ} (u : MagnusUnitGroup (Fin n)) : Prop :=
  ∃ w₀ : FreeMonoid (Fin n), w₀ ≠ 1 ∧
    (∀ w, wordLt w w₀ → w ≠ 1 → coeff w (unitSeries u) = 0) ∧ 0 < coeff w₀ (unitSeries u)

private lemma inIdeal_of_min {n : ℕ} {u : MagnusUnitGroup (Fin n)} {w₀ : FreeMonoid (Fin n)}
    (hmin : ∀ w, wordLt w w₀ → w ≠ 1 → coeff w (unitSeries u) = 0) :
    inIdeal w₀.toList.length (unitSeries u - 1) := fun w hw ↦ by
  by_cases hw1 : w = 1
  · subst hw1; exact inIdeal_one_sub u 1 (by simp)
  · classical rw [sub_eq_add_neg, coeff_add, coeff_neg, hmin w (wordLt_of_len_lt hw) hw1,
      coeff_one, ite_eq_right_iff.mpr fun h ↦ (hw1 h).elim]; simp

private lemma isMagnusPos_of_mod {n : ℕ} {u v : MagnusUnitGroup (Fin n)} (hu : isMagnusPos u)
    (hmod : ∀ d, 1 ≤ d → inIdeal d (unitSeries u - 1) →
      inIdeal (d + 1) (unitSeries v - unitSeries u)) : isMagnusPos v := by
  obtain ⟨w₀, hw₀, hmin, hpos⟩ := hu
  have hd : 1 ≤ w₀.toList.length := Nat.pos_of_ne_zero fun h ↦
    hw₀ (FreeMonoid.ext (List.length_eq_zero_iff.mp h))
  have hdiff := hmod w₀.toList.length hd (inIdeal_of_min hmin)
  have heq : ∀ w, w.toList.length ≤ w₀.toList.length →
      coeff w (unitSeries v) = coeff w (unitSeries u) := fun w hw ↦ by
    have h0 := hdiff w (by omega); rw [sub_eq_add_neg, coeff_add, coeff_neg] at h0; omega
  exact ⟨w₀, hw₀, fun w hlt hw1 ↦ by rw [heq w (wordLt_len_le hlt)]; exact hmin w hlt hw1,
    by rwa [heq w₀ le_rfl]⟩

private lemma coeff_mul_of_wordLt {n : ℕ} {u v : MagnusUnitGroup (Fin n)}
    {w₀ w : FreeMonoid (Fin n)}
    (hu : ∀ x, wordLt x w₀ → x ≠ 1 → coeff x (unitSeries u) = 0)
    (hw : wordLt w w₀ ∨ w = w₀) (hw1 : w ≠ 1) :
    coeff w (unitSeries (u * v)) = coeff w (unitSeries u) + coeff w (unitSeries v) := by
  classical
  have hwl : w.toList.length ≤ w₀.toList.length := hw.elim wordLt_len_le fun h ↦ h ▸ le_rfl
  have h1w : (1, w) ∈ Finset.mulAntidiagonal w := Finset.mem_mulAntidiagonal.mpr (one_mul w)
  have hw1m : (w, 1) ∈ (Finset.mulAntidiagonal w).erase (1, w) :=
    Finset.mem_erase.mpr ⟨fun h ↦ hw1 (Prod.mk.inj h).1,
      Finset.mem_mulAntidiagonal.mpr (mul_one w)⟩
  rw [unitSeries_mul, coeff_mul,
    ← Finset.add_sum_erase (Finset.mulAntidiagonal w) _ h1w,
    ← Finset.add_sum_erase ((Finset.mulAntidiagonal w).erase (1, w)) _ hw1m]
  have h1 : coeff 1 (unitSeries u) = 1 := coeff_one_coe_magnusUnitSubgroup u
  have h2 : coeff 1 (unitSeries v) = 1 := coeff_one_coe_magnusUnitSubgroup v
  have hrest : ∑ p ∈ ((Finset.mulAntidiagonal w).erase (1, w)).erase (w, 1),
      coeff p.1 (unitSeries u) * coeff p.2 (unitSeries v) = 0 := Finset.sum_eq_zero fun p hp ↦ by
    rcases Finset.mem_erase.mp hp with ⟨hpw, hp'⟩; rcases Finset.mem_erase.mp hp' with ⟨hp1, hpm⟩
    have hmul := Finset.mem_mulAntidiagonal.mp hpm
    have hp1n : p.1 ≠ 1 := fun h ↦ hp1 (Prod.ext h (by simpa [h] using hmul))
    have hp2n : p.2 ≠ 1 := fun h ↦ hpw (Prod.ext (by simpa [h] using hmul) h)
    have hlen : p.1.toList.length + p.2.toList.length = w.toList.length := by
      rw [← List.length_append, ← FreeMonoid.toList_mul, hmul]
    have h2pos : 0 < p.2.toList.length :=
      Nat.pos_of_ne_zero fun h ↦ hp2n (FreeMonoid.ext (List.length_eq_zero_iff.mp h))
    rw [hu p.1 (wordLt_of_len_lt (by omega)) hp1n, zero_mul]
  rw [hrest, add_zero, h1, h2, one_mul, mul_one, add_comm]

private noncomputable def magnusUnitShortlexCone (n : ℕ) :
    Group.BiPositiveCone (MagnusUnitGroup (Fin n)) where
  carrier := {u | isMagnusPos u}
  one_notMem' := by
    classical
    rintro ⟨w₀, hw₀, _, hpos⟩
    rw [unitSeries_one, coeff_one, ite_eq_right_iff.mpr fun h ↦ (hw₀ h).elim] at hpos
    exact lt_irrefl 0 hpos
  mul_mem' {u v} := by
    rintro ⟨w₁, hw₁, hmin₁, hpos₁⟩ ⟨w₂, hw₂, hmin₂, hpos₂⟩
    rcases trichotomous_of (List.Shortlex (· < ·)) w₁.toList w₂.toList with h12 | heq | h21
    · have hm₂ : ∀ x, wordLt x w₁ → x ≠ 1 → coeff x (unitSeries v) = 0 := fun x hx hx1 ↦
        hmin₂ x (wordLt_trans hx h12) hx1
      refine ⟨w₁, hw₁, fun w hlt hw1 ↦ ?_, ?_⟩
      · rw [coeff_mul_of_wordLt hmin₁ (Or.inl hlt) hw1, hmin₁ w hlt hw1, hm₂ w hlt hw1,
        add_zero]
      · rw [coeff_mul_of_wordLt hmin₁ (Or.inr rfl) hw₁, hmin₂ w₁ h12 hw₁, add_zero]; exact hpos₁
    · obtain rfl := FreeMonoid.ext heq
      refine ⟨w₁, hw₁, fun w hlt hw1 ↦ ?_, ?_⟩
      · rw [coeff_mul_of_wordLt hmin₁ (Or.inl hlt) hw1, hmin₁ w hlt hw1, hmin₂ w hlt hw1,
          add_zero]
      · rw [coeff_mul_of_wordLt hmin₁ (Or.inr rfl) hw₁]; exact add_pos hpos₁ hpos₂
    · have hm₁ : ∀ x, wordLt x w₂ → x ≠ 1 → coeff x (unitSeries u) = 0 := fun x hx hx1 ↦
        hmin₁ x (wordLt_trans hx h21) hx1
      refine ⟨w₂, hw₂, fun w hlt hw1 ↦ ?_, ?_⟩
      · rw [coeff_mul_of_wordLt hm₁ (Or.inl hlt) hw1, hm₁ w hlt hw1, hmin₂ w hlt hw1,
        add_zero]
      · rw [coeff_mul_of_wordLt hm₁ (Or.inr rfl) hw₂, hmin₁ w₂ h21 hw₂, zero_add]; exact hpos₂
  trichotomy' u := by
    classical
    by_cases hu1 : u = 1; · exact Or.inl hu1
    right
    let S : Set (FreeMonoid (Fin n)) := {w | w ≠ 1 ∧ coeff w (unitSeries u) ≠ 0}
    have hSne : S.Nonempty := by
      by_contra hne; rw [Set.not_nonempty_iff_eq_empty] at hne
      apply hu1; apply unitSeries_injective; ext w
      by_cases hw1 : w = 1
      · subst hw1; rw [unitSeries_one, coeff_one]; simp [unitSeries,
        coeff_one_coe_magnusUnitSubgroup]
      · rw [unitSeries_one, coeff_one, ite_eq_right_iff.mpr fun h ↦ (hw1 h).elim]
        by_contra hc; have hmem : w ∈ S := ⟨hw1, hc⟩; rw [hne] at hmem; exact hmem
    let w₀ := (wordLt_wf n).min S hSne
    have hw₀S : w₀ ∈ S := (wordLt_wf n).min_mem S hSne
    have hmin : ∀ w, wordLt w w₀ → w ≠ 1 → coeff w (unitSeries u) = 0 := fun w hlt hw1 ↦
      by_contra fun hc ↦ (wordLt_wf n).not_lt_min S ⟨hw1, hc⟩ hlt
    rcases lt_trichotomy 0 (coeff w₀ (unitSeries u)) with hpos | hzero | hneg
    · exact Or.inl ⟨w₀, hw₀S.1, hmin, hpos⟩
    · exact (hw₀S.2 hzero.symm).elim
    · right
      have hd₀_in := inIdeal_of_min hmin
      have hd₀_pos : 1 ≤ w₀.toList.length :=
        Nat.pos_of_ne_zero fun h ↦ hw₀S.1 (FreeMonoid.ext (List.length_eq_zero_iff.mp h))
      have hinv_in : inIdeal w₀.toList.length (unitSeries u⁻¹ - 1) := by
        rw [show unitSeries u⁻¹ - 1 = -(unitSeries u⁻¹ * (unitSeries u - 1)) by
          rw [mul_sub, mul_one, unitSeries_inv_mul, neg_sub]]
        exact inIdeal_neg (inIdeal_mul_left _ hd₀_in)
      have hinv_mod : inIdeal (w₀.toList.length + 1) (unitSeries u⁻¹ - 1 + (unitSeries u - 1)) := by
        rw [show unitSeries u⁻¹ - 1 + (unitSeries u - 1) =
            -((unitSeries u⁻¹ - 1) * (unitSeries u - 1)) by
          simp only [sub_mul, mul_sub, one_mul, mul_one, unitSeries_inv_mul]; abel]
        exact inIdeal_neg (inIdeal_mono (by omega : w₀.toList.length + 1 ≤
          w₀.toList.length + w₀.toList.length) (inIdeal_mul hinv_in hd₀_in))
      have hneg_c : ∀ w, w.toList.length ≤ w₀.toList.length → w ≠ 1 →
          coeff w (unitSeries u⁻¹) = -coeff w (unitSeries u) := fun w hwl hw1 ↦ by
        have h0 := hinv_mod w (by omega)
        simp only [sub_eq_add_neg, coeff_add, coeff_neg, coeff_one,
          ite_eq_right_iff.mpr fun h ↦ (hw1 h).elim] at h0; omega
      exact ⟨w₀, hw₀S.1, fun w hlt hw1 ↦ by
        rw [hneg_c w (wordLt_len_le hlt) hw1, hmin w hlt hw1, neg_zero],
        by rw [hneg_c w₀ le_rfl hw₀S.1]; exact neg_pos.mpr hneg⟩
  conj_mem' h {u} hu := isMagnusPos_of_mod hu fun d _ hid ↦ by
    rw [show unitSeries (h * u * h⁻¹) - unitSeries u =
        (unitSeries h - 1) * (unitSeries u - 1) * unitSeries h⁻¹ +
          (unitSeries u - 1) * (unitSeries h⁻¹ - 1) by
      simp only [unitSeries_mul, sub_mul, mul_sub, one_mul, mul_one, unitSeries_mul_inv]; abel]
    exact inIdeal_add (inIdeal_mul_right (inIdeal_mono (by omega : d + 1 ≤ 1 + d)
      (inIdeal_mul (inIdeal_one_sub h) hid)) _) (inIdeal_mul hid (inIdeal_one_sub h⁻¹))

/-- The Magnus shortlex bi-positive cone on `FreeGroup (Fin n)`, obtained by pulling back
the Magnus unit shortlex cone along the injective Magnus embedding. -/
noncomputable def magnusShortlexCone (n : ℕ) : Group.BiPositiveCone (FreeGroup (Fin n)) :=
  (magnusUnitShortlexCone n).comap (FreeGroup.magnusHom ℤ) (FreeGroup.magnusHom_int_injective _)

/-- Explicit characterization of membership in `magnusShortlexCone n`. -/
theorem mem_magnusShortlexCone_iff (n : ℕ) (w : FreeGroup (Fin n)) :
    w ∈ magnusShortlexCone n ↔
      ∃ w₀ : FreeMonoid (Fin n), w₀ ≠ 1 ∧
        (∀ v : FreeMonoid (Fin n), List.Shortlex (· < ·) v.toList w₀.toList → v ≠ 1 →
          coeff v
            (((FreeGroup.magnusHom ℤ w : MagnusUnitGroup (Fin n)) :
              (WordSeries (Fin n) ℤ)ˣ) : WordSeries (Fin n) ℤ) = 0) ∧
        0 < coeff w₀
          (((FreeGroup.magnusHom ℤ w : MagnusUnitGroup (Fin n)) :
            (WordSeries (Fin n) ℤ)ˣ) : WordSeries (Fin n) ℤ) := by
  rw [magnusShortlexCone, Group.BiPositiveCone.mem_comap_iff]
  rfl

/-- Every free generator `FreeGroup.of i` lies in `magnusShortlexCone n`. -/
theorem mem_magnusShortlexCone_of (n : ℕ) (i : Fin n) :
    FreeGroup.of i ∈ magnusShortlexCone n := by
  classical
  rw [magnusShortlexCone, Group.BiPositiveCone.mem_comap_iff]
  refine ⟨FreeMonoid.of i, by simp [FreeMonoid.ext_iff], fun w hlt hw1 ↦ ?_, ?_⟩
  · have hne : w ≠ FreeMonoid.of i := fun h ↦ irrefl_of (List.Shortlex (· < ·)) _ (h ▸ hlt)
    rw [unitSeries, FreeGroup.coe_magnusHom_of, coeff_add, coeff_one, coeff_X,
      ite_eq_right_iff.mpr fun h ↦ (hw1 h).elim, ite_eq_right_iff.mpr fun h ↦ (hne h).elim,
      add_zero]
  · rw [unitSeries, FreeGroup.coe_magnusHom_of, coeff_add, coeff_one, coeff_X]; simp

/-- Basis-conjugating invariance: the pure Artin action `pureArtinRep n p` preserves
`magnusShortlexCone n` for every `p : pureSubgroup n`. -/
theorem magnusShortlexCone_pureArtinRep_invariant (n : ℕ) (p : pureSubgroup n)
    {w : FreeGroup (Fin n)} (hw : w ∈ magnusShortlexCone n) :
    pureArtinRep n p w ∈ magnusShortlexCone n := by
  rw [magnusShortlexCone, Group.BiPositiveCone.mem_comap_iff] at hw ⊢
  exact isMagnusPos_of_mod hw fun _ _ hid ↦ pureArtinRep_magnus_sub_self_inIdeal n p hid

private def semidirectBiCone {N H : Type*} [Group N] [Group H] {φ : H →* MulAut N}
    (B_N : Group.BiPositiveCone N) (B_H : Group.BiPositiveCone H)
    (hinv : ∀ (h : H) {x : N}, x ∈ B_N → φ h x ∈ B_N) : Group.BiPositiveCone (N ⋊[φ] H) where
  carrier := {p | p.right ∈ B_H ∨ (p.right = 1 ∧ p.left ∈ B_N)}
  one_notMem' h := h.elim B_H.one_notMem fun ⟨_, hl⟩ ↦ B_N.one_notMem hl
  mul_mem' {a b} := by
    rintro (ha | ⟨ha1, hal⟩) (hb | ⟨hb1, hbl⟩)
    · exact Or.inl (B_H.mul_mem ha hb)
    · exact Or.inl (by simp [hb1, ha])
    · exact Or.inl (by simp [ha1, hb])
    · exact Or.inr ⟨by simp [ha1, hb1], by simpa [ha1] using B_N.mul_mem hal hbl⟩
  trichotomy' p := by
    rcases B_H.trichotomy p.right with h1 | hpos | hneg
    · rcases B_N.trichotomy p.left with l1 | lpos | lneg
      · exact Or.inl (SemidirectProduct.ext l1 h1)
      · exact Or.inr (Or.inl (Or.inr ⟨h1, lpos⟩))
      · refine Or.inr (Or.inr (Or.inr ⟨by simp [h1], ?_⟩))
        simpa [SemidirectProduct.inv_left, h1] using
          Group.BiPositiveCone.mem_toLeftPositiveCone_iff.mp lneg
    · exact Or.inr (Or.inl (Or.inl hpos))
    · exact Or.inr (Or.inr (Or.inl (by simpa using hneg)))
  conj_mem' g {p} := by
    rintro (hp | ⟨hp1, hpl⟩)
    · exact Or.inl (by simpa [mul_assoc] using B_H.conj_mem g.right hp)
    · refine Or.inr ⟨by simp [hp1], ?_⟩
      rw [show (g * p * g⁻¹).left = g.left * φ g.right p.left * g.left⁻¹ by
        simp [SemidirectProduct.mul_left, SemidirectProduct.inv_left, hp1, mul_assoc]]
      exact B_N.conj_mem g.left (hinv g.right hpl)

/-- Coherent recursive tower of bi-positive cones on the pure braid groups `pureSubgroup n`,
built inductively via the Fadell–Neuwirth combing isomorphism `pureBraidCombingEquiv n` and
the `pureArtinRep`-invariant Magnus shortlex cone `magnusShortlexCone n`. -/
noncomputable def pureBiPositiveCone : ∀ n : ℕ, Group.BiPositiveCone (pureSubgroup n)
  | 0 =>
    { carrier := ∅, one_notMem' := id, mul_mem' := fun h _ ↦ h.elim,
      trichotomy' := fun p ↦ Or.inl (Subtype.ext (braidGroup_zero_eq_one p.1)),
      conj_mem' := fun _ _ h ↦ h.elim }
  | n + 1 =>
    (semidirectBiCone (magnusShortlexCone n) (pureBiPositiveCone n)
      (magnusShortlexCone_pureArtinRep_invariant n)).comap
      (pureBraidCombingEquiv n).symm.toMonoidHom
      (show Function.Injective (pureBraidCombingEquiv n).symm.toMonoidHom from
        (pureBraidCombingEquiv n).symm.injective)

/-- Base case of `pureBiPositiveCone`: no element of `pureSubgroup 0` is positive. -/
theorem mem_pureBiPositiveCone_zero (p : pureSubgroup 0) : p ∉ pureBiPositiveCone 0 := by
  rw [pureBiPositiveCone]; exact id

/-- Combing-coordinates characterization of `pureBiPositiveCone (n + 1)`. -/
theorem mem_pureBiPositiveCone_combing (n : ℕ) (w : FreeGroup (Fin n)) (p : pureSubgroup n) :
    pureBraidCombingEquiv n ⟨w, p⟩ ∈ pureBiPositiveCone (n + 1) ↔
      p ∈ pureBiPositiveCone n ∨ (p = 1 ∧ w ∈ magnusShortlexCone n) := by
  rw [pureBiPositiveCone, Group.BiPositiveCone.mem_comap_iff, MulEquiv.coe_toMonoidHom,
    MulEquiv.symm_apply_apply]
  rfl

/-- Inductive characterization of `pureBiPositiveCone (n + 1)` via `pureForgetLastHom n`. -/
theorem mem_pureBiPositiveCone_succ (n : ℕ) (x : pureSubgroup (n + 1)) :
    x ∈ pureBiPositiveCone (n + 1) ↔
      pureForgetLastHom n x ∈ pureBiPositiveCone n ∨
        (pureForgetLastHom n x = 1 ∧
          ((pureBraidCombingEquiv n).symm x).left ∈ magnusShortlexCone n) := by
  rw [pureBiPositiveCone, Group.BiPositiveCone.mem_comap_iff, MulEquiv.coe_toMonoidHom,
    pureForgetLastHom_def]
  rfl

/-- Coherence of the pure braid bi-positive cone tower along the stabilization map
`pureCastSuccHom n : pureSubgroup n →* pureSubgroup (n + 1)`. -/
theorem mem_pureBiPositiveCone_pureCastSuccHom (n : ℕ) (p : pureSubgroup n) :
    pureCastSuccHom n p ∈ pureBiPositiveCone (n + 1) ↔ p ∈ pureBiPositiveCone n := by
  have hsymm : (pureBraidCombingEquiv n).symm (pureCastSuccHom n p) = SemidirectProduct.inr p :=
    (pureBraidCombingEquiv n).symm_apply_eq.mpr (by simp [pureBraidCombingEquiv_apply])
  rw [pureBiPositiveCone, Group.BiPositiveCone.mem_comap_iff, MulEquiv.coe_toMonoidHom, hsymm]
  change p ∈ pureBiPositiveCone n ∨ (p = 1 ∧ (1 : FreeGroup (Fin n)) ∈ magnusShortlexCone n) ↔ _
  exact ⟨fun h ↦ h.elim id fun ⟨_, h1⟩ ↦ ((magnusShortlexCone n).one_notMem h1).elim, Or.inl⟩

/-- Every pure braid group `pureSubgroup n` is bi-orderable. -/
theorem pureBraid_isBiOrderable (n : ℕ) : Group.IsBiOrderable (pureSubgroup n) :=
  Group.isBiOrderable_iff_nonempty_biPositiveCone.mpr ⟨pureBiPositiveCone n⟩

/-- Every pure braid group `pureSubgroup n` is left-orderable. -/
theorem pureBraid_isLeftOrderable (n : ℕ) : Group.IsLeftOrderable (pureSubgroup n) :=
  (pureBraid_isBiOrderable n).isLeftOrderable

/-- Every pure braid group `pureSubgroup n` is locally indicable. -/
theorem pureBraid_isLocallyIndicable (n : ℕ) : Group.IsLocallyIndicable (pureSubgroup n) :=
  (pureBraid_isBiOrderable n).isLocallyIndicable

/-- Every pure braid group `pureSubgroup n` has unique roots. -/
theorem pureBraid_hasUniqueRoots (n : ℕ) : HasUniqueRoots (pureSubgroup n) :=
  (pureBraid_isBiOrderable n).hasUniqueRoots

/-- Every pure braid group `pureSubgroup n` is torsion-free. -/
theorem pureBraid_isMulTorsionFree (n : ℕ) : IsMulTorsionFree (pureSubgroup n) :=
  (pureBraid_isBiOrderable n).isMulTorsionFree

/-- The full braid group `BraidGroup n` is NOT bi-orderable for any `n ≥ 3`: the half-twist
`σ₀ σ₁ σ₀` conjugates `σ₀` and `σ₁` into each other. -/
theorem not_isBiOrderable_braidGroup {n : ℕ} (hn : 3 ≤ n) :
    ¬ Group.IsBiOrderable (BraidGroup n) := by
  let s0 : BraidGroup n := sigma ⟨0, by omega⟩; let s1 : BraidGroup n := sigma ⟨1, by omega⟩
  have hbr : s0 * s1 * s0 = s1 * s0 * s1 := sigma_braid (Or.inl rfl)
  have hne : s0 ≠ s1 := fun h ↦ by
    have hp := congrArg (fun b : BraidGroup n ↦ permHom n b ⟨0, by omega⟩) h
    simp only [s0, s1, permHom_sigma, transposition_eq_swap] at hp
    rw [show strand (n := n) ⟨0, by omega⟩ = ⟨0, by omega⟩ from Fin.ext (val_strand _),
      show strandSucc (n := n) ⟨0, by omega⟩ = ⟨1, by omega⟩ from Fin.ext (val_strandSucc _),
      show strand (n := n) ⟨1, by omega⟩ = ⟨1, by omega⟩ from Fin.ext (val_strand _),
      show strandSucc (n := n) ⟨1, by omega⟩ = ⟨2, by omega⟩ from Fin.ext (val_strandSucc _),
      Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])] at hp
    have hv := congrArg Fin.val hp; simp at hv
  exact Group.not_isBiOrderable_of_conj_swap (s0 * s1 * s0) hne
    (calc (s0 * s1 * s0) * s0 * (s0 * s1 * s0)⁻¹
        = (s1 * s0 * s1) * s0 * (s0 * s1 * s0)⁻¹ := by rw [hbr]
      _ = s1 := by group)
    (calc (s0 * s1 * s0) * s1 * (s0 * s1 * s0)⁻¹
        = (s0 * s1 * s0) * s1 * (s1 * s0 * s1)⁻¹ := by rw [hbr]
      _ = s0 := by group)

/-! #### Residual Torsion-Free Nilpotence of `pureSubgroup n` via Unitriangular Automorphisms -/

private noncomputable def freeMagSub (n r : ℕ) : Subgroup (FreeGroup (Fin n)) :=
  (magnusFiltration (Fin n) r).comap (FreeGroup.magnusHom ℤ)

private instance instNormalFreeMagSub (n r : ℕ) : (freeMagSub n r).Normal :=
  Subgroup.Normal.comap (instNormalMagnusFiltration (Fin n) r) (FreeGroup.magnusHom ℤ)

private abbrev FreeMagQuot (n k : ℕ) := FreeGroup (Fin n) ⧸ freeMagSub n k

private noncomputable def freeMagChain (n k r : ℕ) : Subgroup (FreeMagQuot n k) :=
  (freeMagSub n r).map (QuotientGroup.mk' (freeMagSub n k))

private instance instNormalFreeMagChain (n k r : ℕ) : (freeMagChain n k r).Normal :=
  Subgroup.Normal.map inferInstance (QuotientGroup.mk' (freeMagSub n k))
    (QuotientGroup.mk'_surjective _)

private lemma freeMagQuot_isMulTorsionFree (n k : ℕ) : IsMulTorsionFree (FreeMagQuot n k) :=
  have := magnusQuot_isMulTorsionFree (Fin n) k
  Function.Injective.isMulTorsionFree
    (QuotientGroup.lift (freeMagSub n k)
      ((QuotientGroup.mk' (magnusFiltration (Fin n) k)).comp (FreeGroup.magnusHom ℤ))
      fun _ hw ↦ (QuotientGroup.eq_one_iff _).mpr
        (show FreeGroup.magnusHom ℤ _ ∈ magnusFiltration (Fin n) k from hw))
    (by
      rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]; intro x hx
      obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective x
      rw [MonoidHom.mem_ker] at hx
      change QuotientGroup.mk' (magnusFiltration (Fin n) k) (FreeGroup.magnusHom ℤ w) = 1 at hx
      rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hx
      exact (QuotientGroup.eq_one_iff w).mpr hx)

private lemma mem_freeMagChain_mk_iff {n k r : ℕ} (hr : r ≤ k) (w : FreeGroup (Fin n)) :
    (QuotientGroup.mk w : FreeMagQuot n k) ∈ freeMagChain n k r ↔
      FreeGroup.magnusHom ℤ w ∈ magnusFiltration (Fin n) r := by
  refine ⟨fun ⟨u, hu, heq⟩ ↦ ?_, fun hw ↦ ⟨w, hw, rfl⟩⟩
  have hdiff : u⁻¹ * w ∈ freeMagSub n k := QuotientGroup.eq.mp heq
  change FreeGroup.magnusHom ℤ u ∈ magnusFiltration (Fin n) r at hu
  change FreeGroup.magnusHom ℤ (u⁻¹ * w) ∈ magnusFiltration (Fin n) k at hdiff
  simpa [map_mul, map_inv] using
    mul_mem hu (magnusFiltration_antitone (Fin n) hr hdiff)

private lemma freeMagChain_zero (n k : ℕ) : freeMagChain n k 0 = ⊤ := by
  rw [freeMagChain, show freeMagSub n 0 = ⊤ by
    rw [freeMagSub, magnusFiltration_zero]; exact Subgroup.comap_top _]
  exact Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)

private lemma freeMagChain_ge (n k r : ℕ) (hr : k ≤ r) : freeMagChain n k r = ⊥ := by
  rw [eq_bot_iff, freeMagChain, Subgroup.map_le_iff_le_comap]
  exact fun w hw ↦ (QuotientGroup.eq_one_iff w).mpr (magnusFiltration_antitone (Fin n) hr hw)

private lemma freeMagChain_antitone (n k : ℕ) {a b : ℕ} (hab : a ≤ b) :
    freeMagChain n k b ≤ freeMagChain n k a :=
  Subgroup.map_mono (Subgroup.comap_mono (magnusFiltration_antitone (Fin n) hab))

private lemma freeMagChain_commutator (n k a b : ℕ) :
    ⁅freeMagChain n k a, freeMagChain n k b⁆ ≤ freeMagChain n k (a + b + 1) := by
  rw [freeMagChain, freeMagChain, ← Subgroup.map_commutator]
  refine Subgroup.map_mono (Subgroup.commutator_le.mpr fun u hu v hv ↦ ?_)
  change FreeGroup.magnusHom ℤ (commutatorElement.bracket u v) ∈ magnusFiltration (Fin n) (a + b +
    1)
  simpa [commutatorElement_def, map_mul, map_inv] using
    commutator_magnusFiltration_le (Fin n) a b (Subgroup.commutator_mem_commutator hu hv)

private lemma freeMagChain_pow_mem (n k r : ℕ) {m : ℕ} (hm : 0 < m) {x : FreeMagQuot n k}
    (hx : x ^ m ∈ freeMagChain n k r) : x ∈ freeMagChain n k r := by
  by_cases hr : r ≤ k
  · obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective x
    rw [← QuotientGroup.mk_pow, mem_freeMagChain_mk_iff hr] at hx
    rw [mem_freeMagChain_mk_iff hr]
    have := magnusQuot_isMulTorsionFree (Fin n) r
    have hq : (QuotientGroup.mk (FreeGroup.magnusHom ℤ w) :
        MagnusUnitGroup (Fin n) ⧸ magnusFiltration (Fin n) r) ^ m = 1 := by
      rw [← QuotientGroup.mk_pow, ← map_pow, QuotientGroup.eq_one_iff]; exact hx
    exact (QuotientGroup.eq_one_iff _).mp (pow_eq_one_iff.mp hq |>.resolve_right (by omega))
  · rw [freeMagChain_ge n k r (by omega), Subgroup.mem_bot] at hx ⊢
    have := freeMagQuot_isMulTorsionFree n k
    exact pow_eq_one_iff.mp hx |>.resolve_right (by omega)

private def unitriangSubgroup (n k j : ℕ) (hj : 1 ≤ j) : Subgroup (MulAut (FreeMagQuot n k)) where
  carrier := {φ | ∀ r, ∀ x ∈ freeMagChain n k r, φ x * x⁻¹ ∈ freeMagChain n k (r + j)}
  one_mem' _ x _ := by simp
  mul_mem' {φ ψ} hφ hψ r x hx := by
    have h1 := hψ r x hx
    have h2 := freeMagChain_antitone n k (by omega : r + j ≤ r + j + j) (hφ (r + j) _ h1)
    rw [show (φ * ψ) x * x⁻¹ = (φ (ψ x * x⁻¹) * (ψ x * x⁻¹)⁻¹) * (ψ x * x⁻¹) * (φ x * x⁻¹) by
      simp only [MulAut.mul_apply, map_mul, map_inv]; group]
    exact mul_mem (mul_mem h2 h1) (hφ r x hx)
  inv_mem' {φ} hφ r x hx := by
    have hpre : ∀ t ≤ r, φ⁻¹ x ∈ freeMagChain n k t := fun t ht ↦ by
      induction t with
      | zero => rw [freeMagChain_zero]; trivial
      | succ t ih =>
        have hstep : x * (φ⁻¹ x)⁻¹ ∈ freeMagChain n k (t + 1) := by
          simpa using freeMagChain_antitone n k (by omega : t + 1 ≤ t + j)
            (hφ t (φ⁻¹ x) (ih (by omega)))
        have hinv : (φ⁻¹ x)⁻¹ ∈ freeMagChain n k (t + 1) := by
          simpa [mul_assoc] using mul_mem (inv_mem (freeMagChain_antitone n k ht hx)) hstep
        simpa using inv_mem hinv
    simpa [mul_inv_rev] using inv_mem (hφ r (φ⁻¹ x) (hpre r le_rfl))

private lemma unitriangSubgroup_ge (n k j : ℕ) (hj : 1 ≤ j) (hjk : k ≤ j) :
    unitriangSubgroup n k j hj = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]; intro φ hφ; ext x
  have h1 := hφ 0 x (by rw [freeMagChain_zero]; trivial)
  rw [zero_add, freeMagChain_ge n k j hjk, Subgroup.mem_bot] at h1; exact mul_inv_eq_one.mp h1

private lemma pureArtinRep_unitriang (n : ℕ) (p : pureSubgroup n) (r : ℕ)
    {w : FreeGroup (Fin n)} (hw : w ∈ freeMagSub n r) :
    pureArtinRep n p w * w⁻¹ ∈ freeMagSub n (r + 1) := by
  change inIdeal (r + 1 + 1) (unitSeries (FreeGroup.magnusHom ℤ (pureArtinRep n p w * w⁻¹)) - 1)
  rw [show unitSeries (FreeGroup.magnusHom ℤ (pureArtinRep n p w * w⁻¹)) - 1 =
      (unitSeries (FreeGroup.magnusHom ℤ (pureArtinRep n p w)) -
        unitSeries (FreeGroup.magnusHom ℤ w)) * unitSeries (FreeGroup.magnusHom ℤ w)⁻¹ by
    rw [map_mul, map_inv, unitSeries_mul, sub_mul, unitSeries_mul_inv]]
  exact inIdeal_mul_right (pureArtinRep_magnus_sub_self_inIdeal n p hw) _

private lemma pureArtinRep_ker_le (n k : ℕ) (p : pureSubgroup n) :
    freeMagSub n k ≤ (freeMagSub n k).comap (pureArtinRep n p).toMonoidHom := fun w hw ↦ by
  have hdiff := magnusFiltration_antitone (Fin n) (Nat.le_succ k) (pureArtinRep_unitriang n p k hw)
  simpa [freeMagSub, map_mul, map_inv] using mul_mem hdiff hw

private noncomputable def pureAutQuotEquiv (n k : ℕ) (p : pureSubgroup n) :
    MulAut (FreeMagQuot n k) where
  toFun := QuotientGroup.map _ _ (pureArtinRep n p).toMonoidHom (pureArtinRep_ker_le n k p)
  invFun := QuotientGroup.map _ _ (pureArtinRep n p⁻¹).toMonoidHom (pureArtinRep_ker_le n k p⁻¹)
  left_inv x := by
    obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective x
    change QuotientGroup.mk (pureArtinRep n p⁻¹ (pureArtinRep n p w)) = QuotientGroup.mk w
    rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply]
  right_inv x := by
    obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective x
    change QuotientGroup.mk (pureArtinRep n p (pureArtinRep n p⁻¹ w)) = QuotientGroup.mk w
    rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
  map_mul' := map_mul _

private noncomputable def pureAutQuot (n k : ℕ) :
    pureSubgroup n →* unitriangSubgroup n k 1 le_rfl where
  toFun p := ⟨pureAutQuotEquiv n k p, fun r _ ⟨w, hw, h⟩ ↦ h ▸
    ⟨pureArtinRep n p w * w⁻¹, pureArtinRep_unitriang n p r hw, rfl⟩⟩
  map_one' := Subtype.ext (MulEquiv.ext fun x ↦ by
    obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective x
    change QuotientGroup.mk (pureArtinRep n 1 w) = QuotientGroup.mk w
    rw [map_one, MulAut.one_apply])
  map_mul' p q := Subtype.ext (MulEquiv.ext fun x ↦ by
    obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective x
    change QuotientGroup.mk (pureArtinRep n (p * q) w) =
      QuotientGroup.mk (pureArtinRep n p (pureArtinRep n q w))
    rw [map_mul, MulAut.mul_apply])

private abbrev UnitriangSemi (n k : ℕ) :=
  FreeMagQuot n k ⋊[(unitriangSubgroup n k 1 le_rfl).subtype] (unitriangSubgroup n k 1 le_rfl)

private lemma unitriangSemi_isNilpotent (n k : ℕ) : Group.IsNilpotent (UnitriangSemi n k) := by
  let inlC (r : ℕ) : Subgroup (UnitriangSemi n k) := (freeMagChain n k r).map SemidirectProduct.inl
  have hinlC_norm (r : ℕ) : (inlC r).Normal :=
    { conj_mem := fun _ ⟨a, ha, h⟩ g ↦ h ▸ ⟨g.left * g.right.1 a * g.left⁻¹,
        (instNormalFreeMagChain n k r).conj_mem _ (by
          simpa using mul_mem (freeMagChain_antitone n k (Nat.le_succ r) (g.right.2 r a ha)) ha)
          g.left, SemidirectProduct.ext (by simp [mul_assoc]) (by simp)⟩ }
  let inrU (j : ℕ) (hj : 1 ≤ j) : Subgroup (UnitriangSemi n k) :=
    ((unitriangSubgroup n k j hj).subgroupOf (unitriangSubgroup n k 1 le_rfl)).map
      SemidirectProduct.inr
  have hcomm_CU (r j : ℕ) (hj : 1 ≤ j) : ⁅inlC r, inrU j hj⁆ ≤ inlC (r + j) := by
    rw [Subgroup.commutator_le]; rintro _ ⟨a, ha, rfl⟩ _ ⟨φ, hφ, rfl⟩
    exact ⟨a * (φ.1 a)⁻¹, by simpa [mul_inv_rev] using inv_mem (hφ r a ha),
      SemidirectProduct.ext (by simp [commutatorElement_def, mul_assoc])
        (by simp [commutatorElement_def])⟩
  have hcomm_UU (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
      ⁅unitriangSubgroup n k a ha, unitriangSubgroup n k b hb⁆ ≤
        unitriangSubgroup n k (a + b) (by omega) := by
    rw [Subgroup.commutator_le]; intro φ hφ ψ hψ r x hx
    have := hinlC_norm (r + a + b)
    have h1 : ⁅⁅inrU b hb, inlC r⁆, inrU a ha⁆ ≤ inlC (r + a + b) := by
      rw [Subgroup.commutator_comm (inrU b hb) (inlC r), show r + a + b = r + b + a by omega]
      exact (Subgroup.commutator_mono (hcomm_CU r b hb) le_rfl).trans (hcomm_CU (r + b) a ha)
    have h3 : ⁅⁅inrU a ha, inrU b hb⁆, inlC r⁆ ≤ inlC (r + a + b) :=
      Subgroup.commutator_commutator_le_of_rotate h1
        ((Subgroup.commutator_mono (hcomm_CU r a ha) le_rfl).trans (hcomm_CU (r + a) b hb))
    have hφ1 : φ ∈ unitriangSubgroup n k 1 le_rfl := fun m y hy ↦
      freeMagChain_antitone n k (by omega : m + 1 ≤ m + a) (hφ m y hy)
    have hψ1 : ψ ∈ unitriangSubgroup n k 1 le_rfl := fun m y hy ↦
      freeMagChain_antitone n k (by omega : m + 1 ≤ m + b) (hψ m y hy)
    rcases h3 (Subgroup.commutator_mem_commutator (Subgroup.commutator_mem_commutator
        ⟨⟨φ, hφ1⟩, hφ, rfl⟩ ⟨⟨ψ, hψ1⟩, hψ, rfl⟩) ⟨x, hx, rfl⟩) with ⟨z, hz, hzeq⟩
    have hleft := congrArg SemidirectProduct.left hzeq
    simp only [commutatorElement_def, SemidirectProduct.mul_left, SemidirectProduct.inv_left,
      SemidirectProduct.mul_right, SemidirectProduct.inv_right, SemidirectProduct.left_inr,
      SemidirectProduct.right_inr, SemidirectProduct.left_inl, SemidirectProduct.right_inl,
      Subgroup.coe_subtype, Subgroup.coe_mul, InvMemClass.coe_inv, mul_one, one_mul, map_one,
      inv_one, mul_inv_cancel, MulAut.one_apply] at hleft
    rw [commutatorElement_def, show r + (a + b) = r + a + b by omega, ← hleft]; exact hz
  let L (r : ℕ) : Subgroup (UnitriangSemi n k) :=
    { carrier := {g | g.left ∈ freeMagChain n k r ∧
        g.right.1 ∈ unitriangSubgroup n k (r + 1) (by omega)}
      one_mem' := ⟨one_mem _, one_mem _⟩
      mul_mem' := fun {g₁ g₂} ⟨hl1, hr1⟩ ⟨hl2, hr2⟩ ↦
        ⟨mul_mem hl1 (by
          simpa using mul_mem (freeMagChain_antitone n k (by omega : r ≤ r + 1)
            (g₁.right.2 r g₂.left hl2)) hl2), mul_mem hr1 hr2⟩
      inv_mem' := fun {g} ⟨hl, hr⟩ ↦
        ⟨by
          simpa [SemidirectProduct.inv_left] using mul_mem
            (freeMagChain_antitone n k (by omega : r ≤ r + 1)
              ((inv_mem g.right.2) r g.left⁻¹ (inv_mem hl))) (inv_mem hl), inv_mem hr⟩ }
  have hLCS : ∀ r, (⊤ : Subgroup (UnitriangSemi n k)).lowerCentralSeries r ≤ L r := fun r ↦ by
    induction r with
    | zero =>
      rw [Subgroup.lowerCentralSeries_zero]; intro g _
      exact ⟨by rw [freeMagChain_zero]; trivial, g.right.2⟩
    | succ r ih =>
      rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_le]; intro g₁ hg₁ g₂ _
      obtain ⟨hl1, hr1⟩ := ih hg₁
      have hcommU : commutatorElement.bracket g₁.right.1 g₂.right.1 ∈
          unitriangSubgroup n k (r + 2) (by omega) :=
        hcomm_UU (r + 1) 1 (by omega) le_rfl (Subgroup.commutator_mem_commutator hr1 g₂.right.2)
      refine ⟨?_, by simpa [commutatorElement_def] using hcommU⟩
      let q := QuotientGroup.mk' (freeMagChain n k (r + 1))
      have hq_eq : ∀ {x y : FreeMagQuot n k}, x * y⁻¹ ∈ freeMagChain n k (r + 1) → q x = q y :=
        fun h ↦ eq_of_mul_inv_eq_one (by
          rw [← map_inv, ← map_mul]; exact (QuotientGroup.eq_one_iff _).mpr h)
      have hq_φ : ∀ y, q (g₁.right.1 y) = q y := fun y ↦
        hq_eq (by simpa using hr1 0 y (by rw [freeMagChain_zero]; trivial))
      have hq1 : q (commutatorElement.bracket g₁ g₂).left = 1 := by
        simp only [commutatorElement_def, SemidirectProduct.mul_left, SemidirectProduct.inv_left,
          SemidirectProduct.mul_right, SemidirectProduct.inv_right, Subgroup.coe_subtype,
          map_mul, map_inv]
        have hstep1 : q ((g₁.right.1 * g₂.right.1) (g₁.right.1⁻¹ g₁.left)) = q g₁.left := by
          rw [← MulAut.mul_apply]
          exact hq_eq ((mul_mem (mul_mem g₁.right.2 g₂.right.2) (inv_mem g₁.right.2)) r g₁.left hl1)
        have hstep2 : q ((g₁.right.1 * g₂.right.1 * g₁.right.1⁻¹) (g₂.right.1⁻¹ g₂.left)) =
            q g₂.left := by
          rw [← MulAut.mul_apply]
          exact hq_eq (freeMagChain_antitone n k (by omega : r + 1 ≤ 0 + (r + 2))
            (by simpa [commutatorElement_def] using
              hcommU 0 g₂.left (by rw [freeMagChain_zero]; trivial)))
        rw [hq_φ, hstep1, hstep2, ← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul]
        exact (QuotientGroup.eq_one_iff _).mpr (freeMagChain_commutator n k r 0
          (Subgroup.commutator_mem_commutator hl1 (by rw [freeMagChain_zero]; trivial)))
      exact (QuotientGroup.eq_one_iff _).mp hq1
  rw [Subgroup.nilpotent_iff_lowerCentralSeries]; refine ⟨k, ?_⟩
  rw [eq_bot_iff]; intro g hg; obtain ⟨hl, hr⟩ := hLCS k hg
  rw [freeMagChain_ge n k k le_rfl, Subgroup.mem_bot] at hl
  rw [unitriangSubgroup_ge n k (k + 1) (by omega) (by omega), Subgroup.mem_bot] at hr
  exact SemidirectProduct.ext hl (Subtype.ext hr)

private lemma unitriangSemi_isMulTorsionFree (n k : ℕ) : IsMulTorsionFree (UnitriangSemi n k) := by
  classical
  have hU_tf : IsMulTorsionFree (unitriangSubgroup n k 1 le_rfl) := by
    rw [isMulTorsionFree_iff_not_isOfFinOrder]; intro ⟨φ, hφ1⟩ hne hfin
    obtain ⟨m, hm, hφm⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
    have hpow : φ ^ m = 1 := congrArg Subtype.val hφm
    have hex : ∃ j, φ ∉ unitriangSubgroup n k (j + 1) (by omega) := ⟨k, fun hk ↦ by
      rw [unitriangSubgroup_ge n k (k + 1) (by omega) (by omega), Subgroup.mem_bot] at hk
      exact hne (Subtype.ext hk)⟩
    let j₀ := Nat.find hex
    have hj₀_not : φ ∉ unitriangSubgroup n k (j₀ + 1) (by omega) := Nat.find_spec hex
    have hj₀_pos : 1 ≤ j₀ := by
      by_contra h0
      rw [show unitriangSubgroup n k (j₀ + 1) (by omega) = unitriangSubgroup n k 1 le_rfl by
        congr 1; omega] at hj₀_not; exact hj₀_not hφ1
    have hj₀_in : φ ∈ unitriangSubgroup n k j₀ hj₀_pos := by
      have h := Nat.find_min hex (by omega : j₀ - 1 < j₀); push Not at h; convert h using 2; omega
    obtain ⟨r, x, hx, hδ_not⟩ :
        ∃ r, ∃ x ∈ freeMagChain n k r, φ x * x⁻¹ ∉ freeMagChain n k (r + j₀ + 1) := by
      by_contra hall; push Not at hall; exact hj₀_not fun r x hx ↦ by
        simpa [add_assoc] using hall r x hx
    set δ := φ x * x⁻¹; let N := freeMagChain n k (r + j₀ + 1); let q := QuotientGroup.mk' N
    have hpresN : ∀ y ∈ N, φ y ∈ N := fun y hy ↦ by
      simpa using mul_mem (freeMagChain_antitone n k (Nat.le_succ _) (hφ1 (r + j₀ + 1) y hy)) hy
    let φq := QuotientGroup.map N N φ.toMonoidHom hpresN
    have hφq_δ : φq (q δ) = q δ := by
      change QuotientGroup.mk (φ δ) = QuotientGroup.mk δ; rw [QuotientGroup.eq]
      simpa [mul_inv_rev] using (instNormalFreeMagChain n k (r + j₀ + 1)).conj_mem _
        (inv_mem (hφ1 (r + j₀) δ (hj₀_in r x hx))) δ⁻¹
    have hφq_x : φq (q x) = q δ * q x := by
      change QuotientGroup.mk (φ x) = QuotientGroup.mk δ * QuotientGroup.mk x
      rw [← QuotientGroup.mk_mul]; congr 1; simp [δ]
    have hpow_q : ∀ t : ℕ, φq^[t] (q x) = (q δ) ^ t * q x := fun t ↦ by
      induction t with
      | zero => simp
      | succ t ih =>
        rw [Function.iterate_succ_apply', ih, map_mul, map_pow, hφq_δ, hφq_x, ← mul_assoc,
          ← pow_succ]
    have hcomm : ∀ t y, φq^[t] (q y) = q ((φ ^ t) y) := fun t ↦ by
      induction t with
      | zero => intro y; simp
      | succ t ih =>
        intro y; rw [Function.iterate_succ_apply', ih, pow_succ', MulAut.mul_apply]; rfl
    have hδm1 : (q δ) ^ m = 1 := mul_right_cancel (by
      rw [← hpow_q m, hcomm m x, hpow, MulAut.one_apply, one_mul])
    have hqm1 : (QuotientGroup.mk (δ ^ m) : FreeMagQuot n k ⧸ N) = 1 := by
      simpa [q] using (map_pow q δ m).symm.trans hδm1
    exact hδ_not (freeMagChain_pow_mem n k (r + j₀ + 1) hm
      ((QuotientGroup.eq_one_iff _).mp hqm1))
  rw [isMulTorsionFree_iff_not_isOfFinOrder]; intro g hg hfin
  obtain ⟨m, hm, hgm⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  have hr : g.right ^ m = 1 := by
    have := congrArg SemidirectProduct.rightHom hgm; rwa [map_pow, map_one] at this
  have hr1 : g.right = 1 := pow_eq_one_iff.mp hr |>.resolve_right (by omega)
  have hl : g.left ^ m = 1 := by
    have hinl : g = SemidirectProduct.inl g.left := SemidirectProduct.ext rfl hr1
    rw [hinl, ← map_pow] at hgm; exact congrArg SemidirectProduct.left hgm
  have := freeMagQuot_isMulTorsionFree n k
  exact hg (SemidirectProduct.ext (pow_eq_one_iff.mp hl |>.resolve_right (by omega)) hr1)

/-- Every pure braid group `pureSubgroup n` is residually torsion-free nilpotent. -/
theorem pureBraid_residually_torsionFree_nilpotent (n : ℕ) (p : pureSubgroup n) (hp : p ≠ 1) :
    ∃ (Q : Type) (_ : Group Q) (_ : Group.IsNilpotent Q) (_ : IsMulTorsionFree Q)
      (φ : pureSubgroup n →* Q), φ p ≠ 1 := by
  induction n with
  | zero => exact (hp (Subtype.ext (braidGroup_zero_eq_one p.1))).elim
  | succ n ih =>
    set x := (pureBraidCombingEquiv n).symm p
    by_cases hxr : x.right = 1
    · have hxl : x.left ≠ 1 := fun hl ↦ hp ((pureBraidCombingEquiv n).symm.injective
        (by rw [map_one]; exact SemidirectProduct.ext hl hxr))
      have hne : FreeGroup.magnusHom ℤ x.left ≠ 1 := fun h ↦
        hxl (FreeGroup.magnusHom_int_injective _ (h.trans (map_one _).symm))
      obtain ⟨w₀, hw₀⟩ : ∃ w : FreeMonoid (Fin n),
          coeff w (unitSeries (FreeGroup.magnusHom ℤ x.left) - 1) ≠ 0 := by
        by_contra hall; push Not at hall
        exact hne (unitSeries_injective (sub_eq_zero.mp
          (WordSeries.ext fun w ↦ by simpa [unitSeries_one, coeff_zero] using hall w)))
      let k := w₀.toList.length
      let ψ_semi : FreeGroup (Fin n) ⋊[pureArtinRep n] pureSubgroup n →* UnitriangSemi n k :=
        SemidirectProduct.lift
          (SemidirectProduct.inl.comp (QuotientGroup.mk' (freeMagSub n k)))
          (SemidirectProduct.inr.comp (pureAutQuot n k)) fun q ↦ by
            apply FreeGroup.ext_hom; intro i; apply SemidirectProduct.ext
            · simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
                SemidirectProduct.mul_left, SemidirectProduct.inv_left,
                SemidirectProduct.mul_right, SemidirectProduct.left_inl,
                SemidirectProduct.right_inl, SemidirectProduct.left_inr,
                SemidirectProduct.right_inr, Subgroup.coe_subtype, QuotientGroup.mk'_apply,
                one_mul, mul_one, inv_one, map_one]; rfl
            · simp
      refine ⟨UnitriangSemi n k, inferInstance, unitriangSemi_isNilpotent n k,
        unitriangSemi_isMulTorsionFree n k,
        ψ_semi.comp (pureBraidCombingEquiv n).symm.toMonoidHom, fun h1 ↦ ?_⟩
      have hL : (ψ_semi x).left = 1 := congrArg SemidirectProduct.left h1
      rw [show x = SemidirectProduct.inl x.left from SemidirectProduct.ext rfl hxr,
        SemidirectProduct.lift_inl] at hL
      exact hw₀ ((QuotientGroup.eq_one_iff _).mp hL w₀ (Nat.lt_succ_self k))
    · obtain ⟨Q, hG, hN, hTF, φ, hφ⟩ := ih x.right hxr
      exact ⟨Q, hG, hN, hTF, φ.comp (pureForgetLastHom n), by simpa [pureForgetLastHom_def, x]⟩

/-- The lower central series of every pure braid group `pureSubgroup n` has trivial intersection. -/
theorem pureBraid_iInf_lowerCentralSeries_eq_bot (n : ℕ) :
    ⨅ k : ℕ, (⊤ : Subgroup (pureSubgroup n)).lowerCentralSeries k = ⊥ :=
  iInf_lowerCentralSeries_eq_bot_of_residNilp fun p hp ↦ by
    obtain ⟨Q, hG, hN, _, φ, hφ⟩ := pureBraid_residually_torsionFree_nilpotent n p hp
    exact ⟨Q, hG, hN, φ, hφ⟩

/-- Packaged main theorem: bi-orderability, left-orderability, local indicability, unique roots,
torsion-freeness, coherent bi-positive cone tower, non-bi-orderability of `BraidGroup m` for
`3 ≤ m`, and residual torsion-free nilpotence with trivial lower central series intersection for
`pureSubgroup n`. -/
theorem pureBraid_biOrderable_magnusResidNilp (n : ℕ) :
    Group.IsBiOrderable (pureSubgroup n) ∧
    Group.IsLeftOrderable (pureSubgroup n) ∧
    Group.IsLocallyIndicable (pureSubgroup n) ∧
    HasUniqueRoots (pureSubgroup n) ∧
    IsMulTorsionFree (pureSubgroup n) ∧
    (∀ p : pureSubgroup n,
      pureCastSuccHom n p ∈ pureBiPositiveCone (n + 1) ↔ p ∈ pureBiPositiveCone n) ∧
    (∀ m : ℕ, 3 ≤ m → ¬ Group.IsBiOrderable (BraidGroup m)) ∧
    (∀ p : pureSubgroup n, p ≠ 1 → ∃ (Q : Type) (_ : Group Q) (_ : Group.IsNilpotent Q)
      (_ : IsMulTorsionFree Q) (φ : pureSubgroup n →* Q), φ p ≠ 1) ∧
    (⨅ k : ℕ, (⊤ : Subgroup (pureSubgroup n)).lowerCentralSeries k = ⊥) :=
  ⟨pureBraid_isBiOrderable n, pureBraid_isLeftOrderable n, pureBraid_isLocallyIndicable n,
   pureBraid_hasUniqueRoots n, pureBraid_isMulTorsionFree n,
   mem_pureBiPositiveCone_pureCastSuccHom n, fun _ hm ↦ not_isBiOrderable_braidGroup hm,
   pureBraid_residually_torsionFree_nilpotent n, pureBraid_iInf_lowerCentralSeries_eq_bot n⟩

/-- Non-degenerate lower central series witness: the commutator `a * b * a⁻¹ * b⁻¹` of
`pureBraidGen 0 1` and `pureBraidGen 1 2` is a non-trivial element of
`(⊤ : Subgroup (pureSubgroup n)).lowerCentralSeries 1` for `n = 3` and `n = 4`. -/
theorem pureBraid_lcs_witness :
    let a3 : pureSubgroup 3 :=
      ⟨pureBraidGen (n := 3) 0 1 (by decide), pureBraidGen_mem_pureSubgroup _ _ _⟩
    let b3 : pureSubgroup 3 :=
      ⟨pureBraidGen (n := 3) 1 2 (by decide), pureBraidGen_mem_pureSubgroup _ _ _⟩
    let a4 : pureSubgroup 4 :=
      ⟨pureBraidGen (n := 4) 0 1 (by decide), pureBraidGen_mem_pureSubgroup _ _ _⟩
    let b4 : pureSubgroup 4 :=
      ⟨pureBraidGen (n := 4) 1 2 (by decide), pureBraidGen_mem_pureSubgroup _ _ _⟩
    (a3 * b3 * a3⁻¹ * b3⁻¹ ∈ (⊤ : Subgroup (pureSubgroup 3)).lowerCentralSeries 1 ∧
      a3 * b3 * a3⁻¹ * b3⁻¹ ≠ 1) ∧
    (a4 * b4 * a4⁻¹ * b4⁻¹ ∈ (⊤ : Subgroup (pureSubgroup 4)).lowerCentralSeries 1 ∧
      a4 * b4 * a4⁻¹ * b4⁻¹ ≠ 1) := by
  refine ⟨⟨?_, fun h ↦ pureBraidGen_noncommuting_witness.1
    (commutatorElement_eq_one_iff_mul_comm.mp h)⟩,
    ⟨?_, fun h ↦ pureBraidGen_noncommuting_witness.2
      (commutatorElement_eq_one_iff_mul_comm.mp h)⟩⟩ <;>
  · rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_zero]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

end MagnusOrderAndNilpotence

end KnotTheory.KrammerGenusThurston
