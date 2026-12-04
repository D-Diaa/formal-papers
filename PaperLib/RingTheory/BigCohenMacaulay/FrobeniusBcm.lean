module

public import PaperLib.RingTheory.BigCohenMacaulay.BartijnStrooker
public import PaperLib.RingTheory.BigCohenMacaulay.CohenDomain
public import PaperLib.RingTheory.BigCohenMacaulay.ModificationExtract

import Mathlib.Algebra.Algebra.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

/-!
# Equal-Characteristic `p` Big Cohen–Macaulay Algebras

Over a complete Noetherian local domain `(R, 𝔪)` of prime characteristic `p`, Cohen normalization
provides an injective module-finite embedding `A := k⟦X₀, …, X_{d-1}⟧ ↪ R` sending `X_i`
to a system of parameters `x`. Using elementary power-series regularity of
`(X₀^M, …, X_{d-1}^M)` and Frobenius perfection `RPerf := colim_F R`, every `c_e := of e (φ c)`
(where `c ∈ A \ {0}` clears denominators into a free `A`-submodule of `R`) is `x`-almost regular
on `RPerf`.
Comparing orders in `A` rules out `ModWitness R x R`, yielding a balanced big Cohen–Macaulay
`R`-algebra via `ColimMod` and the Bartijn–Strooker balancing theorem.
-/

@[expose] public section

universe u

open IsLocalRing RingTheory.Sequence AlgebraModification
open scoped TensorProduct

namespace BigCohenMacaulay

namespace FrobeniusBcm

/-! ### Elementary Power-Series Regularity -/

section PowerSeriesReg

private noncomputable def projBelow {k : Type*} [CommRing k] {d : ℕ}
    (l M : ℕ) (f : MvPowerSeries (Fin d) k) : MvPowerSeries (Fin d) k :=
  fun α ↦ if ∀ j : Fin d, j.val < l → α j < M then MvPowerSeries.coeff α f else 0

private lemma coeff_projBelow {k : Type*} [CommRing k] {d : ℕ}
    (l M : ℕ) (f : MvPowerSeries (Fin d) k) (α : Fin d →₀ ℕ) :
    MvPowerSeries.coeff α (projBelow l M f) =
      if ∀ j : Fin d, j.val < l → α j < M then MvPowerSeries.coeff α f else 0 :=
  rfl

private noncomputable def quotX {k : Type*} [CommRing k] {d : ℕ}
    (M : ℕ) (j : Fin d) (f : MvPowerSeries (Fin d) k) : MvPowerSeries (Fin d) k :=
  fun β ↦
    if ∀ t : Fin d, t.val < j.val → β t < M then
      MvPowerSeries.coeff (β + Finsupp.single j M) f
    else 0

private lemma coeff_quotX {k : Type*} [CommRing k] {d : ℕ}
    (M : ℕ) (j : Fin d) (f : MvPowerSeries (Fin d) k) (β : Fin d →₀ ℕ) :
    MvPowerSeries.coeff β (quotX M j f) =
      if ∀ t : Fin d, t.val < j.val → β t < M then
        MvPowerSeries.coeff (β + Finsupp.single j M) f
      else 0 :=
  rfl

private lemma coeff_X_pow_mul {k : Type*} [CommRing k] {d : ℕ}
    (j : Fin d) (M : ℕ) (g : MvPowerSeries (Fin d) k) (α : Fin d →₀ ℕ) :
    MvPowerSeries.coeff α ((MvPowerSeries.X j : MvPowerSeries (Fin d) k) ^ M * g) =
      if M ≤ α j then MvPowerSeries.coeff (α - Finsupp.single j M) g else 0 := by
  rw [MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial_mul, one_mul]
  have hle : Finsupp.single j M ≤ α ↔ M ≤ α j := by
    constructor
    · intro h
      simpa using h j
    · intro h i
      by_cases hi : i = j
      · subst hi; simpa using h
      · simp [hi]
  simp only [hle]

private lemma projBelow_add_sum_quotX {k : Type*} [CommRing k] {d : ℕ}
    (l : Fin d) (M : ℕ) (f : MvPowerSeries (Fin d) k) :
    f = projBelow l.val M f +
      ∑ j : Fin l.val,
        (MvPowerSeries.X ⟨j.val, lt_trans j.isLt l.isLt⟩ : MvPowerSeries (Fin d) k) ^ M *
          quotX M ⟨j.val, lt_trans j.isLt l.isLt⟩ f := by
  classical
  ext α
  rw [map_add, coeff_projBelow]
  simp_rw [map_sum, coeff_X_pow_mul]
  by_cases hlt : ∀ j : Fin d, j.val < l.val → α j < M
  · have hproj :
        (if ∀ j : Fin d, j.val < l.val → α j < M then MvPowerSeries.coeff α f else 0) =
          MvPowerSeries.coeff α f :=
      ite_eq_left_iff.mpr fun h ↦ absurd hlt h
    have hzero : ∀ j : Fin l.val,
        (if M ≤ α ⟨j.val, lt_trans j.isLt l.isLt⟩ then
          MvPowerSeries.coeff (α - Finsupp.single ⟨j.val, lt_trans j.isLt l.isLt⟩ M)
            (quotX M ⟨j.val, lt_trans j.isLt l.isLt⟩ f)
        else 0) = 0 := by
      intro j
      have hj : α ⟨j.val, lt_trans j.isLt l.isLt⟩ < M := hlt _ j.isLt
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hj)
    rw [hproj, Finset.sum_eq_zero (fun j _ ↦ hzero j), add_zero]
  · have hproj :
        (if ∀ j : Fin d, j.val < l.val → α j < M then MvPowerSeries.coeff α f else 0) = 0 :=
      ite_eq_right_iff.mpr fun h ↦ absurd h hlt
    rw [hproj, zero_add]
    push Not at hlt
    obtain ⟨j₀, hj₀_lt, hj₀_le⟩ := hlt
    have hex : ∃ n : ℕ, n < l.val ∧ ∃ hn : n < d, M ≤ α ⟨n, hn⟩ :=
      ⟨j₀.val, hj₀_lt, j₀.isLt, hj₀_le⟩
    let n₀ : ℕ := Nat.find hex
    have hn₀_spec := Nat.find_spec hex
    have hn₀_lt : n₀ < l.val := hn₀_spec.1
    obtain ⟨hn₀_d, hn₀_le⟩ := hn₀_spec.2
    let jstar : Fin l.val := ⟨n₀, hn₀_lt⟩
    rw [Finset.sum_eq_single jstar]
    · have hterm :
          (if M ≤ α ⟨jstar.val, lt_trans jstar.isLt l.isLt⟩ then
            MvPowerSeries.coeff
              (α - Finsupp.single ⟨jstar.val, lt_trans jstar.isLt l.isLt⟩ M)
              (quotX M ⟨jstar.val, lt_trans jstar.isLt l.isLt⟩ f)
          else 0) = MvPowerSeries.coeff α f := by
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hn₀_le h)]
        dsimp only [jstar]
        rw [coeff_quotX]
        have hmin : ∀ t : Fin d, t.val < n₀ →
            (α - Finsupp.single (⟨n₀, hn₀_d⟩ : Fin d) M) t < M := by
          intro t ht
          have hne : t ≠ (⟨n₀, hn₀_d⟩ : Fin d) := fun h ↦
            ne_of_lt ht (congrArg Fin.val h)
          simp only [Finsupp.tsub_apply, Finsupp.single_apply,
            ite_eq_right_iff.mpr (fun h ↦ absurd h hne.symm), tsub_zero]
          by_contra hge
          exact Nat.find_min hex ht ⟨lt_trans ht hn₀_lt, t.isLt, not_lt.mp hge⟩
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmin h)]
        have hadd : (α - Finsupp.single (⟨n₀, hn₀_d⟩ : Fin d) M) +
            Finsupp.single (⟨n₀, hn₀_d⟩ : Fin d) M = α := by
          ext i
          by_cases hi : i = (⟨n₀, hn₀_d⟩ : Fin d)
          · rw [hi, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
            exact Nat.sub_add_cancel hn₀_le
          · simp [hi]
        rw [hadd]
      exact hterm.symm
    · intro j _ hj_ne
      by_cases hM : M ≤ α ⟨j.val, lt_trans j.isLt l.isLt⟩
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hM h), coeff_quotX]
        have hj_gt : n₀ < j.val := by
          by_contra hle
          have hlt_j : j.val < n₀ := Nat.lt_of_le_of_ne (not_lt.mp hle)
            (fun h ↦ hj_ne (Fin.ext h))
          exact Nat.find_min hex hlt_j ⟨j.isLt, lt_trans j.isLt l.isLt, hM⟩
        rw [ite_eq_right_iff]
        intro hfalse
        have hne :
            (⟨n₀, hn₀_d⟩ : Fin d) ≠ ⟨j.val, lt_trans j.isLt l.isLt⟩ := fun h ↦
          ne_of_lt hj_gt (congrArg Fin.val h)
        have hlt_n₀ := hfalse ⟨n₀, hn₀_d⟩ hj_gt
        simp only [Finsupp.tsub_apply, Finsupp.single_apply,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hne.symm), tsub_zero] at hlt_n₀
        exact absurd hn₀_le (not_le_of_gt hlt_n₀)
      · exact ite_eq_right_iff.mpr (fun h ↦ absurd h hM)
    · intro hmem
      exact absurd (Finset.mem_univ jstar) hmem

private lemma mvPowerSeries_X_pow_regular {k : Type*} [CommRing k] {d : ℕ}
    (M : ℕ) (l : Fin d) (a : MvPowerSeries (Fin d) k)
    (r : Fin l.val → MvPowerSeries (Fin d) k)
    (hsyz : (MvPowerSeries.X l : MvPowerSeries (Fin d) k) ^ M * a =
      ∑ j : Fin l.val,
        (MvPowerSeries.X ⟨j.val, lt_trans j.isLt l.isLt⟩ :
          MvPowerSeries (Fin d) k) ^ M * r j) :
    ∃ q : Fin l.val → MvPowerSeries (Fin d) k,
      a = ∑ j : Fin l.val,
        (MvPowerSeries.X ⟨j.val, lt_trans j.isLt l.isLt⟩ :
          MvPowerSeries (Fin d) k) ^ M * q j := by
  let a₀ := projBelow l.val M a
  let q : Fin l.val → MvPowerSeries (Fin d) k :=
    fun j ↦ quotX M ⟨j.val, lt_trans j.isLt l.isLt⟩ a
  have ha_eq : a = a₀ + ∑ j : Fin l.val,
      (MvPowerSeries.X ⟨j.val, lt_trans j.isLt l.isLt⟩ : MvPowerSeries (Fin d) k) ^ M * q j :=
    projBelow_add_sum_quotX l M a
  have ha₀_zero : a₀ = 0 := by
    ext α
    rw [map_zero]
    by_cases hlt : ∀ j : Fin d, j.val < l.val → α j < M
    · have hsyz₀ : (MvPowerSeries.X l : MvPowerSeries (Fin d) k) ^ M * a₀ =
          ∑ j : Fin l.val,
            (MvPowerSeries.X ⟨j.val, lt_trans j.isLt l.isLt⟩ : MvPowerSeries (Fin d) k) ^ M *
              (r j - (MvPowerSeries.X l : MvPowerSeries (Fin d) k) ^ M * q j) := by
        calc (MvPowerSeries.X l : MvPowerSeries (Fin d) k) ^ M * a₀
            = (MvPowerSeries.X l : MvPowerSeries (Fin d) k) ^ M * a -
                ∑ j : Fin l.val,
                  (MvPowerSeries.X ⟨j.val, lt_trans j.isLt l.isLt⟩) ^ M *
                    ((MvPowerSeries.X l) ^ M * q j) := by
                conv_rhs => rw [ha_eq, mul_add, Finset.mul_sum]
                have hswap : (∑ j : Fin l.val,
                    (MvPowerSeries.X l : MvPowerSeries (Fin d) k) ^ M *
                      ((MvPowerSeries.X ⟨j.val, lt_trans j.isLt l.isLt⟩) ^ M * q j)) =
                    ∑ j : Fin l.val,
                      (MvPowerSeries.X ⟨j.val, lt_trans j.isLt l.isLt⟩) ^ M *
                        ((MvPowerSeries.X l) ^ M * q j) :=
                  Finset.sum_congr rfl fun j _ ↦ by ring
                rw [hswap, add_sub_cancel_right]
          _ = ∑ j : Fin l.val,
                (MvPowerSeries.X ⟨j.val, lt_trans j.isLt l.isLt⟩) ^ M *
                  (r j - (MvPowerSeries.X l) ^ M * q j) := by
                rw [hsyz, ← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun j _ ↦ by ring
      let β := α + Finsupp.single l M
      have hlhs : MvPowerSeries.coeff β
          ((MvPowerSeries.X l : MvPowerSeries (Fin d) k) ^ M * a₀) =
          MvPowerSeries.coeff α a₀ := by
        rw [MvPowerSeries.X_pow_eq, mul_comm, ← MvPowerSeries.X_pow_eq, MvPowerSeries.X_pow_eq,
          MvPowerSeries.coeff_add_mul_monomial, mul_one]
      have hrhs : MvPowerSeries.coeff β
          (∑ j : Fin l.val,
            (MvPowerSeries.X ⟨j.val, lt_trans j.isLt l.isLt⟩ : MvPowerSeries (Fin d) k) ^ M *
              (r j - (MvPowerSeries.X l : MvPowerSeries (Fin d) k) ^ M * q j)) = 0 := by
        rw [map_sum]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [coeff_X_pow_mul, ite_eq_right_iff]
        intro hle_β
        have hne : (⟨j.val, lt_trans j.isLt l.isLt⟩ : Fin d) ≠ l := fun h ↦ by
          have hval : j.val = l.val := congrArg Fin.val h
          have hj : j.val < l.val := j.isLt
          omega
        simp only [β, Finsupp.add_apply, Finsupp.single_apply,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hne.symm), add_zero] at hle_β
        exact absurd (hlt _ j.isLt) (not_lt_of_ge hle_β)
      rw [← hlhs, hsyz₀, hrhs]
    · dsimp only [a₀]
      rw [coeff_projBelow, ite_eq_right_iff.mpr (fun h ↦ absurd h hlt)]
  refine ⟨q, ?_⟩
  rw [ha_eq, ha₀_zero, zero_add]

end PowerSeriesReg

/-! ### Power-Series Order Bounds -/

section OrderBounds

private lemma order_mul_eq {k : Type*} [Field k] {d : ℕ}
    (f g : MvPowerSeries (Fin d) k) : (f * g).order = f.order + g.order := by
  refine le_antisymm ?_ MvPowerSeries.le_order_mul
  by_cases hf : f = 0
  · simp [hf]
  by_cases hg : g = 0
  · simp [hg]
  let m : ℕ := f.order.toNat
  let n : ℕ := g.order.toNat
  have hm : (m : ℕ∞) = f.order :=
    ENat.natCast_toNat (MvPowerSeries.order_eq_top_iff.not.mpr hf)
  have hn : (n : ℕ∞) = g.order :=
    ENat.natCast_toNat (MvPowerSeries.order_eq_top_iff.not.mpr hg)
  have hadd : ((m + n : ℕ) : ℕ∞) = (m : ℕ∞) + (n : ℕ∞) := Nat.cast_add m n
  rw [← hm, ← hn, ← hadd]
  have hcomp : (f * g).homogeneousComponent (m + n) =
      f.homogeneousComponent m * g.homogeneousComponent n :=
    MvPowerSeries.homogeneousComponent_mul_of_le_order (le_of_eq hm) (le_of_eq hn)
  have hf_ne : f.homogeneousComponent m ≠ 0 := MvPowerSeries.homogeneousComponent_of_order hm
  have hg_ne : g.homogeneousComponent n ≠ 0 := MvPowerSeries.homogeneousComponent_of_order hn
  have hprod_ne : (f * g).homogeneousComponent (m + n) ≠ 0 := by
    rw [hcomp]
    exact mul_ne_zero hf_ne hg_ne
  by_contra hgt
  rw [not_le] at hgt
  exact hprod_ne (MvPowerSeries.homogeneousComponent_of_lt_order_eq_zero hgt)

private lemma order_one_eq {k : Type*} [Field k] {d : ℕ} :
    (1 : MvPowerSeries (Fin d) k).order = 0 := by
  refine le_antisymm ?_ bot_le
  simpa using MvPowerSeries.order_le (d := (0 : Fin d →₀ ℕ)) (by simp)

private lemma order_pow_eq {k : Type*} [Field k] {d : ℕ}
    (f : MvPowerSeries (Fin d) k) (N : ℕ) : (f ^ N).order = N • f.order := by
  induction N with
  | zero => simp [order_one_eq]
  | succ N ih => rw [pow_succ, order_mul_eq, ih, succ_nsmul]

private lemma order_X_pow_eq {k : Type*} [Field k] {d : ℕ} (j : Fin d) (M : ℕ) :
    ((MvPowerSeries.X j : MvPowerSeries (Fin d) k) ^ M).order = M := by
  rw [MvPowerSeries.X_pow_eq, MvPowerSeries.order_monomial_of_ne_zero one_ne_zero]
  simp [Finsupp.degree_single]

private lemma le_order_span_X_pow {k : Type*} [Field k] {d : ℕ} (M : ℕ)
    {h : MvPowerSeries (Fin d) k}
    (hh : h ∈ Ideal.span (Set.range fun j : Fin d ↦
      (MvPowerSeries.X j : MvPowerSeries (Fin d) k) ^ M)) :
    (M : ℕ∞) ≤ h.order := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hh
  · rintro _ ⟨j, rfl⟩
    rw [order_X_pow_eq]
  · simp
  · intro x y _ _ hx hy
    refine MvPowerSeries.le_order fun α hα ↦ ?_
    rw [map_add, MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le hα hx),
      MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le hα hy), add_zero]
  · intro a x _ hx
    rw [smul_eq_mul]
    exact le_trans (le_trans hx le_add_self) MvPowerSeries.le_order_mul

end OrderBounds

/-! ### Frobenius Perfection and Almost Regularity -/

section FrobeniusPerfection

private def iterFrob (R : Type u) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] :
    ℕ → R →+* R
  | 0 => RingHom.id R
  | n + 1 => (frobenius R p).comp (iterFrob R p n)

private lemma iterFrob_apply (R : Type u) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (n : ℕ) (x : R) : iterFrob R p n x = x ^ (p ^ n) := by
  induction n with
  | zero => simp [iterFrob]
  | succ n ih =>
    rw [iterFrob, RingHom.comp_apply, frobenius_def, ih, ← pow_mul, ← pow_succ]

private def frobSys (R : Type u) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (i j : ℕ) (_ : i ≤ j) : R →+* R :=
  iterFrob R p (j - i)

private lemma frobSys_apply {R : Type u} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    {i j : ℕ} (h : i ≤ j) (x : R) :
    frobSys R p i j h x = x ^ (p ^ (j - i)) :=
  iterFrob_apply R p (j - i) x

private lemma frobSys_directed (R : Type u) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] :
    DirectedSystem (fun _ : ℕ ↦ R) (fun i j h x ↦ frobSys R p i j h x) where
  map_self i x := by simp [frobSys_apply]
  map_map {k j i} hij hjk x := by
    rw [frobSys_apply p hij, frobSys_apply p hjk, frobSys_apply p (hij.trans hjk), ← pow_mul,
      ← pow_add]
    congr 2
    omega

private lemma frobDirectLimit_exists_common_stage {R : Type u} [CommRing R] (p : ℕ)
    [Fact p.Prime] [CharP R p] :
    ∀ {l : ℕ}
      (z : Fin l → Ring.DirectLimit (fun _ : ℕ ↦ R) (fun i j h ↦ frobSys R p i j h)),
      ∃ (n : ℕ) (y : Fin l → R),
        ∀ a : Fin l, Ring.DirectLimit.of (fun _ : ℕ ↦ R)
          (fun i j h ↦ frobSys R p i j h) n (y a) = z a
  | 0, _ => ⟨0, Fin.elim0, fun a ↦ Fin.elim0 a⟩
  | l + 1, z => by
    let _ := frobSys_directed R p
    obtain ⟨n₁, y₁, hy₁⟩ :=
      frobDirectLimit_exists_common_stage p (fun a : Fin l ↦ z a.castSucc)
    obtain ⟨n₂, y₂, hy₂⟩ := Ring.DirectLimit.exists_of (z (Fin.last l))
    let k := max n₁ n₂
    have h₁k : n₁ ≤ k := le_max_left _ _
    have h₂k : n₂ ≤ k := le_max_right _ _
    refine ⟨k,
      Fin.snoc (fun a ↦ frobSys R p n₁ k h₁k (y₁ a)) (frobSys R p n₂ k h₂k y₂),
      fun a ↦ ?_⟩
    refine Fin.lastCases ?_ (fun b ↦ ?_) a
    · simp only [Fin.snoc_last]
      exact (Ring.DirectLimit.of_f (G := fun _ : ℕ ↦ R)
        (f := fun i j h ↦ frobSys R p i j h) h₂k y₂).trans hy₂
    · simp only [Fin.snoc_castSucc]
      exact (Ring.DirectLimit.of_f (G := fun _ : ℕ ↦ R)
        (f := fun i j h ↦ frobSys R p i j h) h₁k (y₁ b)).trans (hy₁ b)

end FrobeniusPerfection

/-! ### Elimination of `ModWitness` and Balanced Big Cohen–Macaulay Algebra -/

section MainTheorems

lemma exists_denom_clear {A R : Type*} [CommRing A] [IsDomain A]
    [CommRing R] [IsDomain R] [Algebra A R] [Module.Finite A R]
    (hinj : Function.Injective (algebraMap A R)) :
    ∃ (r : ℕ) (u : Fin r → R) (c : A),
      c ≠ 0 ∧ LinearIndependent A u ∧
        (∀ y : R, c • y ∈ Submodule.span A (Set.range u)) := by
  classical
  let K := FractionRing A
  let L := K ⊗[A] R
  let ι : R →ₗ[A] L := TensorProduct.mk A K R 1
  have hloc : IsLocalizedModule (nonZeroDivisors A) ι :=
    (isLocalizedModule_iff_isBaseChange (nonZeroDivisors A) K ι).2
      (TensorProduct.isBaseChange A R K)
  have hreg_nonZero : ∀ s : nonZeroDivisors A, IsSMulRegular R (s : A) := by
    intro s x y hxy
    change (s : A) • x = (s : A) • y at hxy
    rw [Algebra.smul_def, Algebra.smul_def] at hxy
    have hs0 : algebraMap A R (s : A) ≠ 0 := by
      intro h0
      exact nonZeroDivisors.ne_zero s.2 (hinj (h0.trans (map_zero _).symm))
    exact mul_left_cancel₀ hs0 hxy
  have hinj_ι : Function.Injective ι :=
    (IsLocalizedModule.injective_iff_isRegular (nonZeroDivisors A) ι).2 hreg_nonZero
  have : Module.Finite K L := by
    obtain ⟨m, f0, hf0⟩ := Module.Finite.exists_fin' A R
    let e0 : Fin m → R := fun i ↦ f0 (Pi.single i 1)
    refine Module.Finite.of_surjective
      (Fintype.linearCombination K fun i ↦ ι (e0 i)) fun z ↦ ?_
    induction z using TensorProduct.inductionOn with
    | tmul k r =>
      obtain ⟨v, rfl⟩ := hf0 r
      have hv : v = ∑ i : Fin m, v i • Pi.single i (1 : A) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      have hr : f0 v = ∑ i : Fin m, v i • e0 i := by
        conv_lhs => rw [hv]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul]
      refine ⟨fun i ↦ k * algebraMap A K (v i), ?_⟩
      rw [Fintype.linearCombination_apply]
      have h1 : k ⊗ₜ[A] f0 v =
          ∑ i : Fin m, (k * algebraMap A K (v i)) • (1 ⊗ₜ[A] e0 i) := by
        rw [hr, TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        calc k ⊗ₜ[A] (v i • e0 i)
            = (v i • k) ⊗ₜ[A] e0 i := (TensorProduct.smul_tmul _ _ _).symm
          _ = ((k * algebraMap A K (v i)) • (1 : K)) ⊗ₜ[A] e0 i := by
              rw [Algebra.smul_def, smul_eq_mul, mul_one, mul_comm k]
          _ = (k * algebraMap A K (v i)) • (1 ⊗ₜ[A] e0 i) :=
              (TensorProduct.smul_tmul' (k * algebraMap A K (v i)) (1 : K) (e0 i)).symm
      exact h1.symm
    | add _ _ hx hy =>
      obtain ⟨fx, hfx⟩ := hx
      obtain ⟨fy, hfy⟩ := hy
      exact ⟨fx + fy, by simp [map_add, hfx, hfy]⟩
  let b := Module.finBasis K L
  let r := Module.finrank K L
  have hbasis_surj :
      ∀ j : Fin r, ∃ u : R, ∃ d : nonZeroDivisors A, ι u = (d : A) • b j := by
    intro j
    obtain ⟨⟨u, d⟩, hud⟩ := IsLocalizedModule.surj (nonZeroDivisors A) ι (b j)
    exact ⟨u, d, hud.symm⟩
  choose u d hud using hbasis_surj
  have hu_indep : LinearIndependent A u := by
    rw [linearIndependent_iff']
    intro s a hsa i hi
    have h0 : ∑ j ∈ s, (algebraMap A K (a j * (d j : A))) • b j = 0 := by
      have h1 := congrArg ι hsa
      rw [map_sum, map_zero] at h1
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).symm.trans h1
      rw [map_mul, mul_smul, algebraMap_smul K (d j : A) (b j), ← hud j,
        algebraMap_smul K (a j) (ι (u j)), ← map_smul]
    have hc0 := (linearIndependent_iff'.mp b.linearIndependent) s _ h0 i hi
    have hmul0 : a i * (d i : A) = 0 := IsFractionRing.injective A K (hc0.trans (map_zero _).symm)
    exact eq_zero_of_ne_zero_of_mul_right_eq_zero (nonZeroDivisors.ne_zero (d i).2) hmul0
  obtain ⟨m, fgen, hfgen⟩ := Module.Finite.exists_fin' A R
  let e : Fin m → R := fun i ↦ fgen (Pi.single i 1)
  have he_span : ∀ y : R, y ∈ Submodule.span A (Set.range e) := by
    intro y
    obtain ⟨v, rfl⟩ := hfgen y
    have hv : v = ∑ i : Fin m, v i • Pi.single i (1 : A) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hrepr : ∀ i : Fin m, ∀ j : Fin r,
      ∃ num : A, ∃ den : nonZeroDivisors A,
        b.repr (ι (e i)) j * algebraMap A K (den : A) = algebraMap A K num := by
    intro i j
    obtain ⟨⟨num, den⟩, hnd⟩ :=
      IsLocalization.surj (nonZeroDivisors A) (b.repr (ι (e i)) j)
    exact ⟨num, den, hnd⟩
  choose num den hnd using hrepr
  let D : nonZeroDivisors A := ∏ j : Fin r, d j
  let E : nonZeroDivisors A := ∏ i : Fin m, ∏ j : Fin r, den i j
  let c : A := (D : A) * (E : A)
  have hc0 : c ≠ 0 := mul_ne_zero (nonZeroDivisors.ne_zero D.2) (nonZeroDivisors.ne_zero E.2)
  let F := Submodule.span A (Set.range u)
  have he_mem : ∀ i : Fin m, c • e i ∈ F := by
    intro i
    let coeff : Fin r → A := fun j ↦
      (∏ j' ∈ Finset.univ.erase j, (d j' : A)) *
        ((∏ i' ∈ Finset.univ.erase i, ∏ j' : Fin r, (den i' j' : A)) *
          ((∏ j' ∈ Finset.univ.erase j, (den i j' : A)) * num i j))
    have heq_ι : ι (c • e i) = ι (∑ j : Fin r, coeff j • u j) := by
      rw [map_smul, map_sum]
      have hdecomp : ι (e i) = ∑ j : Fin r, b.repr (ι (e i)) j • b j := (b.sum_repr _).symm
      calc c • ι (e i)
          = (algebraMap A K c) • ι (e i) := (algebraMap_smul K c (ι (e i))).symm
        _ = ∑ j : Fin r, ((algebraMap A K c) * b.repr (ι (e i)) j) • b j := by
              conv_lhs => rw [hdecomp, Finset.smul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [smul_smul]
        _ = ∑ j : Fin r, coeff j • ι (u j) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [hud j, ← algebraMap_smul K (coeff j) ((d j : A) • b j),
                ← algebraMap_smul K (d j : A) (b j), smul_smul]
              congr 1
              have hD_split : (D : A) = (d j : A) * ∏ j' ∈ Finset.univ.erase j, (d j' : A) := by
                change (nonZeroDivisors A).subtype (∏ j' : Fin r, d j') = _
                rw [map_prod]
                change ∏ j' : Fin r, (d j' : A) = _
                rw [← Finset.mul_prod_erase Finset.univ
                  (fun j' ↦ (d j' : A)) (Finset.mem_univ j)]
              have hE_split : (E : A) =
                  (∏ i' ∈ Finset.univ.erase i, ∏ j' : Fin r, (den i' j' : A)) *
                    ((den i j : A) * ∏ j' ∈ Finset.univ.erase j, (den i j' : A)) := by
                change (nonZeroDivisors A).subtype (∏ i' : Fin m, ∏ j' : Fin r, den i' j') = _
                rw [map_prod]
                simp_rw [map_prod]
                change (∏ i' : Fin m, ∏ j' : Fin r, (den i' j' : A)) = _
                rw [← Finset.mul_prod_erase Finset.univ
                  (fun i' ↦ ∏ j' : Fin r, (den i' j' : A)) (Finset.mem_univ i)]
                rw [← Finset.mul_prod_erase Finset.univ (fun j' ↦ (den i j' : A))
                  (Finset.mem_univ j)]
                ring
              dsimp only [c, coeff]
              rw [hD_split, hE_split]
              simp only [map_mul]
              calc (algebraMap A K (d j : A) *
                      algebraMap A K (∏ j' ∈ Finset.univ.erase j, (d j' : A))) *
                    (algebraMap A K
                        (∏ i' ∈ Finset.univ.erase i, ∏ j' : Fin r, (den i' j' : A)) *
                      (algebraMap A K (den i j : A) *
                        algebraMap A K (∏ j' ∈ Finset.univ.erase j, (den i j' : A)))) *
                    b.repr (ι (e i)) j
                  = algebraMap A K (∏ j' ∈ Finset.univ.erase j, (d j' : A)) *
                      algebraMap A K
                        (∏ i' ∈ Finset.univ.erase i, ∏ j' : Fin r, (den i' j' : A)) *
                      algebraMap A K (∏ j' ∈ Finset.univ.erase j, (den i j' : A)) *
                      (b.repr (ι (e i)) j * algebraMap A K (den i j : A)) *
                      algebraMap A K (d j : A) := by ring
                _ = algebraMap A K (∏ j' ∈ Finset.univ.erase j, (d j' : A)) *
                      algebraMap A K
                        (∏ i' ∈ Finset.univ.erase i, ∏ j' : Fin r, (den i' j' : A)) *
                      algebraMap A K (∏ j' ∈ Finset.univ.erase j, (den i j' : A)) *
                      algebraMap A K (num i j) *
                      algebraMap A K (d j : A) := by rw [hnd i j]
                _ = _ := by ring
        _ = ∑ j : Fin r, ι (coeff j • u j) :=
              Finset.sum_congr rfl fun j _ ↦ (map_smul ι _ _).symm
    rw [hinj_ι heq_ι]
    exact F.sum_mem fun j _ ↦ F.smul_mem _ (Submodule.subset_span ⟨j, rfl⟩)
  refine ⟨r, u, c, hc0, hu_indep, fun y ↦ ?_⟩
  have hy := he_span y
  rw [Submodule.mem_span_range_iff_exists_fun] at hy
  obtain ⟨a, rfl⟩ := hy
  rw [Finset.smul_sum]
  refine F.sum_mem fun i _ ↦ ?_
  rw [smul_comm]
  exact F.smul_mem _ (he_mem i)

/-- Every finite modification witness `ModWitness R x R` over a complete Noetherian local domain
`(R, 𝔪)` of prime characteristic `p` yields a contradiction for every list system of parameters
`x : List R`. -/
theorem not_exists_modWitness (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [IsDomain R] [IsAdicComplete (maximalIdeal R) R] (p : ℕ) [Fact p.Prime] [CharP R p]
    {x : List R} (hx : IsListSystemOfParameters R x) :
    IsEmpty (ModWitness R x R) := by
  refine ⟨fun w ↦ ?_⟩
  by_cases hx_nil : x = []
  · subst hx_nil
    have hreg : IsWeaklyRegular R ([] : List R) := by
      rw [isWeaklyRegular_iff_Fin]
      intro k
      exact Fin.elim0 k
    have h1 := w.one_mem_of_isWeaklyRegular hreg
    rw [mem_ofList_smul_top_iff] at h1
    obtain ⟨r, hr⟩ := h1
    simp at hr
  · have : CharP (ResidueField R) p := by
      refine CharP.mk fun n ↦ ⟨fun hn ↦ ?_, fun hn ↦ ?_⟩
      · by_contra hndiv
        have hcop : Nat.Coprime p n := (Fact.out : p.Prime).coprime_iff_not_dvd.mpr hndiv
        have hbez := Nat.gcd_eq_gcd_ab p n
        rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
        have h0 : IsLocalRing.residue R (n : R) = 0 := hn
        have hR : (p.gcdA n : R) * (p : R) + (p.gcdB n : R) * (n : R) = 1 := by
          have h1 := congrArg (Int.cast (R := R)) hbez
          simpa [mul_comm] using h1.symm
        rw [CharP.cast_eq_zero R p, mul_zero, zero_add] at hR
        have hres := congrArg (IsLocalRing.residue R) hR
        rw [map_mul, h0, mul_zero, map_one] at hres
        exact zero_ne_one hres
      · obtain ⟨k, rfl⟩ := hn
        change IsLocalRing.residue R ((p * k : ℕ) : R) = 0
        rw [Nat.cast_mul, CharP.cast_eq_zero R p, zero_mul, map_zero]
    let _ : Algebra (ZMod p) R := ZMod.algebra R p
    let d := x.length
    let x' : Fin d → R := fun i ↦ x[i]
    have hx' : IsSystemOfParameters R x' := by
      rw [IsLocalRing.isSystemOfParameters_iff_radical_and_le]
      have heq_span : Ideal.span (Set.range x') = Ideal.ofList x := by
        rw [Ideal.ofList]
        congr 1
        ext a
        simp only [Set.mem_range, Set.mem_ofPred_eq, List.mem_iff_getElem, x', d]
        exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.val, i.isLt, hi⟩,
          fun ⟨i, hi, h⟩ ↦ ⟨⟨i, hi⟩, h⟩⟩
      refine ⟨?_, ?_⟩
      · rw [heq_span]
        exact hx.radical_ofList_eq_maximalIdeal
      · exact le_of_eq hx.length_eq_ringKrullDim
    obtain ⟨s, φ, _, _, hφ_X, hinj_φ, hfin_φ⟩ :=
      exists_injective_moduleFinite_mvPowerSeries_of_isSystemOfParameters
        (R := R) (K := ZMod p) hx'
    let A := MvPowerSeries (Fin d) (ResidueField R)
    let _ : Algebra A R := φ.toAlgebra
    have hfin_AR : Module.Finite A R := hfin_φ
    obtain ⟨r, u, c, hc0, hu_indep, hspan_c⟩ := exists_denom_clear (A := A) (R := R) hinj_φ
    let F := Submodule.span A (Set.range u)
    let bF : Module.Basis (Fin r) A F := Module.Basis.span hu_indep
    let c1 : F := ⟨c • (1 : R), hspan_c 1⟩
    have hc1_ne : c1 ≠ 0 := by
      intro h0
      have hval : c • (1 : R) = 0 := congrArg Subtype.val h0
      rw [Algebra.smul_def, mul_one] at hval
      exact hc0 (hinj_φ (hval.trans (map_zero _).symm))
    have hex_coord : ∃ j₀ : Fin r, bF.repr c1 j₀ ≠ 0 := by
      by_contra hnone
      push Not at hnone
      apply hc1_ne
      apply bF.repr.injective
      rw [map_zero]
      exact Finsupp.ext hnone
    obtain ⟨j₀, hj₀⟩ := hex_coord
    let c₀ : A := bF.repr c1 j₀
    let ψ : R →ₗ[A] A :=
      { toFun := fun y ↦ bF.repr ⟨c • y, hspan_c y⟩ j₀
        map_add' := fun y₁ y₂ ↦ by
          have h1 : (⟨c • (y₁ + y₂), hspan_c (y₁ + y₂)⟩ : F) =
              ⟨c • y₁, hspan_c y₁⟩ + ⟨c • y₂, hspan_c y₂⟩ :=
            Subtype.ext (smul_add c y₁ y₂)
          rw [h1, map_add, Finsupp.add_apply]
        map_smul' := fun a y ↦ by
          have h1 : (⟨c • (a • y), hspan_c (a • y)⟩ : F) =
              a • ⟨c • y, hspan_c y⟩ := Subtype.ext (smul_comm c a y)
          rw [h1, map_smul, Finsupp.smul_apply, smul_eq_mul]
          rfl }
    have hψ_one : ψ 1 = c₀ := rfl
    let _ := frobSys_directed R p
    let RPerf : Type u := Ring.DirectLimit (fun _ : ℕ ↦ R) (fun i j h ↦ frobSys R p i j h)
    let ofP (n : ℕ) : R →+* RPerf :=
      Ring.DirectLimit.of (fun _ : ℕ ↦ R) (fun i j h ↦ frobSys R p i j h) n
    let _ : Algebra R RPerf := (ofP 0).toAlgebra
    let wP := w.map (Algebra.ofId R RPerf)
    let N := wP.witnessWeight
    let nc : ℕ := c.order.toNat
    let n0 : ℕ := c₀.order.toNat
    have hnc : (nc : ℕ∞) = c.order :=
      ENat.natCast_toNat (MvPowerSeries.order_eq_top_iff.not.mpr hc0)
    have hn0 : (n0 : ℕ∞) = c₀.order :=
      ENat.natCast_toNat (MvPowerSeries.order_eq_top_iff.not.mpr hj₀)
    let e : ℕ := N * nc + n0 + 1
    have he_lt : N * nc + n0 < p ^ e := by
      have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
      calc N * nc + n0 < e := Nat.lt_succ_self _
        _ < 2 ^ e := Nat.lt_two_pow_self
        _ ≤ p ^ e := Nat.pow_le_pow_left hp2 e
    let ce : RPerf := ofP e (φ c)
    have hofP_alg : ∀ n (r₀ : R), ofP n (r₀ ^ (p ^ n)) = algebraMap R RPerf r₀ := by
      intro n r₀
      rw [← Nat.sub_zero n, ← frobSys_apply p (Nat.zero_le n)]
      exact Ring.DirectLimit.of_f (G := fun _ : ℕ ↦ R)
        (f := fun i j h ↦ frobSys R p i j h) (Nat.zero_le n) r₀
    -- Show `AlmostRegular x RPerf ce`.
    have halmost : AlmostRegular x RPerf ce := by
      intro k a s hsyz
      obtain ⟨na, a₀, ha₀⟩ := Ring.DirectLimit.exists_of a
      obtain ⟨ns, s₀, hs₀⟩ := frobDirectLimit_exists_common_stage p s
      let E₁ := max e (max na ns)
      have heE₁ : e ≤ E₁ := le_max_left _ _
      have hnaE₁ : na ≤ E₁ := le_trans (le_max_left _ _) (le_max_right _ _)
      have hnsE₁ : ns ≤ E₁ := le_trans (le_max_right _ _) (le_max_right _ _)
      let a₁ : R := frobSys R p na E₁ hnaE₁ a₀
      let s₁ : Fin k.val → R := fun j ↦ frobSys R p ns E₁ hnsE₁ (s₀ j)
      have ha₁ : ofP E₁ a₁ = a :=
        (Ring.DirectLimit.of_f (G := fun _ : ℕ ↦ R)
          (f := fun i j h ↦ frobSys R p i j h) hnaE₁ a₀).trans ha₀
      have hs₁ : ∀ j, ofP E₁ (s₁ j) = s j := fun j ↦
        (Ring.DirectLimit.of_f (G := fun _ : ℕ ↦ R)
          (f := fun i j h ↦ frobSys R p i j h) hnsE₁ (s₀ j)).trans (hs₀ j)
      have hzero : ofP E₁ (x[k] ^ (p ^ E₁) * a₁ -
          ∑ j : Fin k.val,
            (x.get ⟨j.val, lt_trans j.isLt k.isLt⟩) ^ (p ^ E₁) * s₁ j) = 0 := by
        rw [map_sub, map_mul, map_sum, hofP_alg, ha₁]
        have hsum : (∑ j : Fin k.val, ofP E₁
            ((x.get ⟨j.val, lt_trans j.isLt k.isLt⟩) ^ (p ^ E₁) * s₁ j)) =
            ∑ j : Fin k.val,
              algebraMap R RPerf (x.get ⟨j.val, lt_trans j.isLt k.isLt⟩) * s j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_mul, hofP_alg, hs₁]
        rw [hsum, hsyz, sub_self]
      obtain ⟨E₂, hE₁E₂, hE₂⟩ := Ring.DirectLimit.of.zero_exact
        (G := fun _ : ℕ ↦ R) (f' := fun i j h ↦ frobSys R p i j h) hzero
      have hdiff := hE₂
      rw [map_sub, map_sum, sub_eq_zero] at hdiff
      let a₂ : R := frobSys R p E₁ E₂ hE₁E₂ a₁
      let s₂ : Fin k.val → R := fun j ↦ frobSys R p E₁ E₂ hE₁E₂ (s₁ j)
      have ha₂ : ofP E₂ a₂ = a :=
        (Ring.DirectLimit.of_f (G := fun _ : ℕ ↦ R)
          (f := fun i j h ↦ frobSys R p i j h) hE₁E₂ a₁).trans ha₁
      have hsyz_R : x[k] ^ (p ^ E₂) * a₂ =
          ∑ j : Fin k.val,
            (x.get ⟨j.val, lt_trans j.isLt k.isLt⟩) ^ (p ^ E₂) * s₂ j := by
        have hlhs : frobSys R p E₁ E₂ hE₁E₂ (x[k] ^ (p ^ E₁) * a₁) =
            x[k] ^ (p ^ E₂) * a₂ := by
          rw [map_mul, frobSys_apply p hE₁E₂, ← pow_mul, ← pow_add,
            Nat.add_sub_cancel' hE₁E₂]
        have hrhs : (∑ j : Fin k.val, frobSys R p E₁ E₂ hE₁E₂
            ((x.get ⟨j.val, lt_trans j.isLt k.isLt⟩) ^ (p ^ E₁) * s₁ j)) =
            ∑ j : Fin k.val,
              (x.get ⟨j.val, lt_trans j.isLt k.isLt⟩) ^ (p ^ E₂) * s₂ j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_mul, frobSys_apply p hE₁E₂, ← pow_mul, ← pow_add,
            Nat.add_sub_cancel' hE₁E₂]
        exact hlhs.symm.trans (hdiff.trans hrhs)
      have hX_syz : ∀ t : Fin r,
          (MvPowerSeries.X ⟨k.val, k.isLt⟩ : A) ^ (p ^ E₂) *
              bF.repr ⟨c • a₂, hspan_c a₂⟩ t =
            ∑ j : Fin k.val,
              (MvPowerSeries.X ⟨j.val, lt_trans j.isLt k.isLt⟩ : A) ^ (p ^ E₂) *
                bF.repr ⟨c • s₂ j, hspan_c (s₂ j)⟩ t := by
        intro t
        have hsyz_F :
            ((MvPowerSeries.X ⟨k.val, k.isLt⟩ : A) ^ (p ^ E₂)) •
                (⟨c • a₂, hspan_c a₂⟩ : F) =
            ∑ j : Fin k.val,
              ((MvPowerSeries.X ⟨j.val, lt_trans j.isLt k.isLt⟩ : A) ^ (p ^ E₂)) •
                (⟨c • s₂ j, hspan_c (s₂ j)⟩ : F) := by
          ext
          rw [Submodule.coe_sum]
          change φ ((MvPowerSeries.X ⟨k.val, k.isLt⟩ : A) ^ (p ^ E₂)) * (φ c * a₂) =
            ∑ j : Fin k.val,
              φ ((MvPowerSeries.X ⟨j.val, lt_trans j.isLt k.isLt⟩ : A) ^ (p ^ E₂)) *
                (φ c * s₂ j)
          simp only [map_pow, hφ_X, x']
          calc (x[k] ^ p ^ E₂) * (φ c * a₂) = φ c * (x[k] ^ p ^ E₂ * a₂) := by ring
            _ = φ c * ∑ j : Fin k.val,
                  (x.get ⟨j.val, lt_trans j.isLt k.isLt⟩) ^ (p ^ E₂) * s₂ j := by
                rw [hsyz_R]
            _ = ∑ j : Fin k.val,
                  (x.get ⟨j.val, lt_trans j.isLt k.isLt⟩) ^ (p ^ E₂) * (φ c * s₂ j) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                change φ c * (x.get ⟨j.val, lt_trans j.isLt k.isLt⟩ ^ p ^ E₂ * s₂ j) =
                  x.get ⟨j.val, lt_trans j.isLt k.isLt⟩ ^ p ^ E₂ * (φ c * s₂ j)
                ring
        have hfins_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → (Fin r →₀ A)),
            (∑ j ∈ s, f j) t = ∑ j ∈ s, f j t := by
          intro ι s f
          induction s using Finset.cons_induction with
          | empty => simp
          | cons a s ha ih => simp only [Finset.sum_cons, Finsupp.add_apply, ih]
        have hcoord := congrArg (fun f : F ↦ bF.repr f t) hsyz_F
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul, map_sum, hfins_sum] at hcoord
        refine hcoord.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
      choose qA hqA using fun t : Fin r ↦
        mvPowerSeries_X_pow_regular (p ^ E₂) k
          (bF.repr ⟨c • a₂, hspan_c a₂⟩ t)
          (fun j ↦ bF.repr ⟨c • s₂ j, hspan_c (s₂ j)⟩ t) (hX_syz t)
      let qF : Fin k.val → F :=
        fun j ↦ bF.repr.symm (Finsupp.equivFunOnFinite.symm fun t ↦ qA t j)
      have hca₂ : c • a₂ = ∑ j : Fin k.val,
          ((MvPowerSeries.X ⟨j.val, lt_trans j.isLt k.isLt⟩ : A) ^ (p ^ E₂)) •
            (qF j : R) := by
        have hfins_sum : ∀ (t : Fin r) (f : Fin k.val → (Fin r →₀ A)),
            (∑ j : Fin k.val, f j) t = ∑ j : Fin k.val, f j t := by
          intro t f
          have hgen : ∀ (s : Finset (Fin k.val)), (∑ j ∈ s, f j) t = ∑ j ∈ s, f j t := by
            intro s
            induction s using Finset.cons_induction with
            | empty => simp
            | cons a s ha ih => simp only [Finset.sum_cons, Finsupp.add_apply, ih]
          exact hgen Finset.univ
        have hF_eq : (⟨c • a₂, hspan_c a₂⟩ : F) =
            ∑ j : Fin k.val,
              ((MvPowerSeries.X ⟨j.val, lt_trans j.isLt k.isLt⟩ : A) ^ (p ^ E₂)) •
                qF j := by
          apply bF.repr.injective
          refine Finsupp.ext fun t ↦ ?_
          rw [map_sum, hfins_sum t, hqA t]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_smul, Finsupp.smul_apply, smul_eq_mul, LinearEquiv.apply_symm_apply]
          rfl
        have hcoe_sum : ∀ (s : Finset (Fin k.val)) (g : Fin k.val → F),
            ((∑ j ∈ s, g j : F) : R) = ∑ j ∈ s, (g j : R) := by
          intro s g
          induction s using Finset.cons_induction with
          | empty => simp
          | cons a s ha ih => simp only [Finset.sum_cons, Submodule.coe_add, ih]
        have hval := congrArg Subtype.val hF_eq
        rw [hcoe_sum Finset.univ] at hval
        exact hval
      have heE₂ : e ≤ E₂ := le_trans heE₁ hE₁E₂
      have hp_pos : 1 ≤ p ^ (E₂ - e) := Nat.pow_pos (Fact.out : p.Prime).pos
      let mult : R := (φ c) ^ (p ^ (E₂ - e) - 1)
      refine ⟨fun j ↦ ofP E₂ (mult * (qF j : R)), ?_⟩
      have hce_a : ce * a = ofP E₂ (mult * (φ c * a₂)) := by
        have hce_eq : ce = ofP E₂ ((φ c) ^ (p ^ (E₂ - e))) := by
          dsimp only [ce]
          rw [← Ring.DirectLimit.of_f (G := fun _ : ℕ ↦ R)
            (f := fun i j h ↦ frobSys R p i j h) heE₂ (φ c),
            frobSys_apply p heE₂]
        rw [hce_eq, ← ha₂, ← map_mul]
        congr 1
        dsimp only [mult]
        rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hp_pos]
      rw [hce_a]
      change ofP E₂ (mult * (c • a₂)) = _
      rw [hca₂, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hXj :
          ((MvPowerSeries.X ⟨j.val, lt_trans j.isLt k.isLt⟩ : A) ^ (p ^ E₂)) • (qF j : R) =
          (x.get ⟨j.val, lt_trans j.isLt k.isLt⟩) ^ (p ^ E₂) * (qF j : R) := by
        change φ ((MvPowerSeries.X ⟨j.val, lt_trans j.isLt k.isLt⟩ : A) ^ (p ^ E₂)) *
            (qF j : R) = _
        rw [map_pow, hφ_X]
        rfl
      rw [hXj]
      have hrw : mult * ((x.get ⟨j.val, lt_trans j.isLt k.isLt⟩) ^ (p ^ E₂) * (qF j : R)) =
          (x.get ⟨j.val, lt_trans j.isLt k.isLt⟩) ^ (p ^ E₂) * (mult * (qF j : R)) := by ring
      rw [hrw, map_mul, hofP_alg]
    -- Apply `ModWitness.pow_mem_of_almostRegular` to get `ce ^ N ∈ Ideal.ofList x • ⊤`.
    have hpow := wP.pow_mem_of_almostRegular halmost
    obtain ⟨t, ht⟩ := (mem_ofList_smul_top_iff x (ce ^ N)).mp hpow
    obtain ⟨nt, t₀, ht₀⟩ := frobDirectLimit_exists_common_stage p t
    let E₁ := max e nt
    have heE₁ : e ≤ E₁ := le_max_left _ _
    have hntE₁ : nt ≤ E₁ := le_max_right _ _
    let t₁ : Fin x.length → R := fun j ↦ frobSys R p nt E₁ hntE₁ (t₀ j)
    have ht₁ : ∀ j, ofP E₁ (t₁ j) = t j := fun j ↦
      (Ring.DirectLimit.of_f (G := fun _ : ℕ ↦ R)
        (f := fun i j h ↦ frobSys R p i j h) hntE₁ (t₀ j)).trans (ht₀ j)
    have hzero : ofP E₁ ((φ c) ^ (N * p ^ (E₁ - e)) -
        ∑ j : Fin x.length, x[j] ^ (p ^ E₁) * t₁ j) = 0 := by
      rw [map_sub, map_sum]
      have hlhs : ofP E₁ ((φ c) ^ (N * p ^ (E₁ - e))) = ce ^ N := by
        dsimp only [ce]
        rw [mul_comm N, pow_mul, map_pow, ← frobSys_apply p heE₁,
          Ring.DirectLimit.of_f (G := fun _ : ℕ ↦ R)
            (f := fun i j h ↦ frobSys R p i j h) heE₁]
      have hrhs : (∑ j : Fin x.length, ofP E₁ (x[j] ^ (p ^ E₁) * t₁ j)) =
          ∑ j : Fin x.length, algebraMap R RPerf x[j] * t j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_mul, hofP_alg, ht₁]
      rw [hlhs, hrhs, ht, sub_self]
    obtain ⟨E₂, hE₁E₂, hE₂⟩ := Ring.DirectLimit.of.zero_exact
      (G := fun _ : ℕ ↦ R) (f' := fun i j h ↦ frobSys R p i j h) hzero
    rw [map_sub, sub_eq_zero, map_sum] at hE₂
    have heE₂ : e ≤ E₂ := le_trans heE₁ hE₁E₂
    have hlhs_E₂ : frobSys R p E₁ E₂ hE₁E₂ ((φ c) ^ (N * p ^ (E₁ - e))) =
        (φ c) ^ (N * p ^ (E₂ - e)) := by
      rw [frobSys_apply p hE₁E₂, ← pow_mul, mul_assoc, ← pow_add,
        show E₁ - e + (E₂ - E₁) = E₂ - e by omega]
    have hrhs_E₂ :
        (∑ j : Fin x.length, frobSys R p E₁ E₂ hE₁E₂ (x[j] ^ (p ^ E₁) * t₁ j)) =
        ∑ j : Fin x.length, x[j] ^ (p ^ E₂) * frobSys R p E₁ E₂ hE₁E₂ (t₁ j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul, frobSys_apply p hE₁E₂, ← pow_mul, ← pow_add,
        Nat.add_sub_cancel' hE₁E₂]
    have hEq_R : (φ c) ^ (N * p ^ (E₂ - e)) =
        ∑ j : Fin x.length, x[j] ^ (p ^ E₂) * frobSys R p E₁ E₂ hE₁E₂ (t₁ j) :=
      hlhs_E₂.symm.trans (hE₂.trans hrhs_E₂)
    -- Apply `ψ` to obtain `c ^ (N * p ^ (E₂ - e)) * c₀ ∈ span {X_j ^ (p ^ E₂)}` in `A`.
    have hψ_lhs : ψ ((φ c) ^ (N * p ^ (E₂ - e))) = c ^ (N * p ^ (E₂ - e)) * c₀ := by
      have h1 : (φ c) ^ (N * p ^ (E₂ - e)) = (c ^ (N * p ^ (E₂ - e))) • (1 : R) := by
        change _ = φ (c ^ (N * p ^ (E₂ - e))) * 1
        rw [map_pow, mul_one]
      rw [h1, map_smul, smul_eq_mul, hψ_one]
    have hψ_rhs :
        ψ (∑ j : Fin x.length, x[j] ^ (p ^ E₂) * frobSys R p E₁ E₂ hE₁E₂ (t₁ j)) ∈
        Ideal.span (Set.range fun j : Fin d ↦ (MvPowerSeries.X j : A) ^ (p ^ E₂)) := by
      rw [map_sum]
      refine Ideal.sum_mem _ fun j _ ↦ ?_
      have h1 : x[j] ^ (p ^ E₂) * frobSys R p E₁ E₂ hE₁E₂ (t₁ j) =
          ((MvPowerSeries.X j : A) ^ (p ^ E₂)) • frobSys R p E₁ E₂ hE₁E₂ (t₁ j) := by
        change _ = φ ((MvPowerSeries.X j : A) ^ (p ^ E₂)) * _
        rw [map_pow, hφ_X]
      rw [h1, map_smul, smul_eq_mul, mul_comm]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
    have hmem_span : c ^ (N * p ^ (E₂ - e)) * c₀ ∈
        Ideal.span (Set.range fun j : Fin d ↦ (MvPowerSeries.X j : A) ^ (p ^ E₂)) := by
      rw [← hψ_lhs, hEq_R]
      exact hψ_rhs
    have hord_ge_enat : ((p ^ E₂ : ℕ) : ℕ∞) ≤ (c ^ (N * p ^ (E₂ - e)) * c₀).order :=
      le_order_span_X_pow (p ^ E₂) hmem_span
    rw [order_mul_eq, order_pow_eq, ← hnc, ← hn0, nsmul_eq_mul, ← Nat.cast_mul,
      ← Nat.cast_add, Nat.cast_le] at hord_ge_enat
    have hpE_split : p ^ E₂ = p ^ e * p ^ (E₂ - e) := by
      rw [← pow_add, Nat.add_sub_cancel' heE₂]
    have hscale : 1 ≤ p ^ (E₂ - e) := Nat.pow_pos (Fact.out : p.Prime).pos
    have hn0_le : n0 ≤ n0 * p ^ (E₂ - e) := Nat.le_mul_of_pos_right n0 hscale
    have hineq : p ^ e * p ^ (E₂ - e) ≤ (N * nc + n0) * p ^ (E₂ - e) := by
      calc p ^ e * p ^ (E₂ - e) = p ^ E₂ := hpE_split.symm
        _ ≤ N * p ^ (E₂ - e) * nc + n0 := hord_ge_enat
        _ ≤ N * nc * p ^ (E₂ - e) + n0 * p ^ (E₂ - e) := by
            have heq : N * p ^ (E₂ - e) * nc = N * nc * p ^ (E₂ - e) := by ring
            omega
        _ = (N * nc + n0) * p ^ (E₂ - e) := by ring
    have hle_e : p ^ e ≤ N * nc + n0 := Nat.le_of_mul_le_mul_right hineq hscale
    omega

/-- **Existence of Balanced Big Cohen–Macaulay Algebras (equal characteristic `p`)**:
every complete Noetherian local integral domain `(R, 𝔪)` of prime characteristic `p` admits a
commutative balanced big Cohen–Macaulay `R`-algebra `B` in the same universe. -/
theorem exists_balancedBigCohenMacaulay_algebra (R : Type u) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [IsDomain R] [IsAdicComplete (maximalIdeal R) R]
    (p : ℕ) [Fact p.Prime] [CharP R p] :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra R B),
      Module.IsBalancedBigCohenMacaulay R B := by
  obtain ⟨x, hx⟩ := IsLocalRing.exists_isListSystemOfParameters R
  let _ : Algebra R (ColimMod R x R) := colimModAlgebra R x R
  have hweak : IsWeaklyRegular (ColimMod R x R) x := isWeaklyRegular_colimMod R x R
  have hnot1 : (1 : ColimMod R x R) ∉ (Ideal.ofList x • (⊤ : Submodule R (ColimMod R x R))) :=
    fun h1 ↦ by
      obtain ⟨w⟩ := exists_modWitness_of_one_mem_colimMod (R := R) (x := x) (B₀ := R) h1
      exact (not_exists_modWitness R p hx).false w
  have hne_top : (Ideal.ofList x • (⊤ : Submodule R (ColimMod R x R))) ≠ ⊤ := fun htop ↦
    hnot1 (by rw [htop]; trivial)
  have hreg : IsRegular (ColimMod R x R) x :=
    (RingTheory.Sequence.isRegular_iff _ _).mpr ⟨hweak, hne_top.symm⟩
  have hbcm : Module.IsBigCohenMacaulay R (ColimMod R x R) x := ⟨hx, hreg⟩
  exact ⟨AdicCompletion ((maximalIdeal R).map (algebraMap R (ColimMod R x R))) (ColimMod R x R),
    inferInstance, inferInstance,
    BartijnStrooker.adicCompletion_isBalancedBigCohenMacaulay hbcm⟩

end MainTheorems

end FrobeniusBcm

end BigCohenMacaulay
