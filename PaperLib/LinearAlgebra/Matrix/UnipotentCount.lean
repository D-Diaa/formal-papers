module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.LinearAlgebra.SymplecticGroup
import PaperLib.LinearAlgebra.SymplecticGroup.Card

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.RingTheory.Finiteness.Nilpotent
import Mathlib.RingTheory.Nilpotent.Lemmas
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Transitivity

/-!
# Nilpotent and Unipotent Element Bounds in $\mathrm{GL}(n, F)$ and $\mathrm{Sp}(2m, F)$

This module establishes the Cayley transform bijection between unipotent and nilpotent elements in
odd characteristic, together with elementary sharp-order upper bounds on the number of nilpotent
and unipotent matrices in $\mathrm{GL}(n, F)$ and $\mathrm{Sp}(2m, F)$ over any finite field $F$.

## Main definitions

* `PaperLib.Matrix.cayleyOfUnipotent`: the Cayley transform $(u - 1)(u + 1)^{-1}$ of a unipotent
  element in a ring where $2$ is a unit.
* `PaperLib.Matrix.unipotentOfNilpotent`: the inverse Cayley transform $(1 + n)(1 - n)^{-1}$ of a
  nilpotent element.
* `PaperLib.Matrix.symplecticUnipotentEquivNilpotent`: the Cayley-transform bijection between
  unipotent matrices in $\mathrm{Sp}(2m, F)$ and nilpotent matrices in $\mathfrak{sp}(2m, F)$ when
  $(2 : F) \ne 0$.

## Main results

* `PaperLib.Matrix.finite_projectivization` and
  `PaperLib.Matrix.card_sub_one_mul_natCard_projectivization`: finiteness and exact cardinality
  $(|F| - 1) \cdot \#\mathbb{P}_F(V) = |F|^{\dim_F V} - 1$.
* `PaperLib.Matrix.card_sub_one_pow_mul_natCard_isNilpotent_le_GL`:
  $(|F| - 1)^n \cdot \#\{N \in M_n(F) \mid N\text{ nilpotent}\} \le \#\mathrm{GL}(n, F)$.
* `PaperLib.Matrix.card_sub_one_pow_mul_natCard_isNilpotent_end_le`:
  coordinate-free linear-endomorphism version on any finite-dimensional $F$-vector space $V$.
* `PaperLib.Matrix.card_sub_one_pow_mul_natCard_symplectic_nilpotent_le`:
  $(|F| - 1)^m \cdot \#\{N \in \mathfrak{sp}(2m, F) \mid N\text{ nilpotent}\} \le
  \#\mathrm{Sp}(2m, F)$.
* `PaperLib.Matrix.card_sub_one_pow_mul_natCard_symplectic_unipotent_le`:
  in odd characteristic,
  $(|F| - 1)^m \cdot \#\{U \in \mathrm{Sp}(2m, F) \mid U - I\text{ nilpotent}\} \le
  \#\mathrm{Sp}(2m, F)$.

## References

* N. J. Fine and I. N. Herstein, *The probability that a matrix be nilpotent*, Illinois J. Math.
  2 (1958), 499–504.
* R. Steinberg, *Endomorphisms of Linear Algebraic Groups*, Mem. Amer. Math. Soc. 80, 1968.
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix TauCeti
open scoped LinearAlgebra.Projectivization

/-! ### 1. Projective Space Cardinality over Finite Fields -/

section ProjectiveCount

/-- Projective space over a finite vector space is finite. -/
theorem finite_projectivization {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Finite V] : Finite (ℙ F V) :=
  Finite.of_surjective (fun v : {v : V // v ≠ 0} ↦ Projectivization.mk F v.1 v.2)
    fun p ↦ ⟨⟨p.rep, p.rep_ne_zero⟩, Projectivization.mk_rep p⟩

/-- Exact projective-space cardinality identity over a finite field $F$:
$(|F| - 1) \cdot \#\mathbb{P}_F(V) = |F|^{\dim_F V} - 1$. -/
theorem card_sub_one_mul_natCard_projectivization {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] :
    (Fintype.card F - 1) * Nat.card (ℙ F V) = Fintype.card F ^ Module.finrank F V - 1 := by
  classical
  have : Finite V := Module.finite_of_finite F
  have : Fintype V := Fintype.ofFinite V
  have hsmul_inj : ∀ {p q : ℙ F V} {c d : Fˣ}, q = p →
      (d : F) • q.rep = (c : F) • p.rep → d = c := by
    intro p q c d hq hd
    subst hq
    apply Units.ext
    have hsub : ((d : F) - (c : F)) • q.rep = 0 := by rw [sub_smul, hd, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right q.rep_ne_zero)
  let e : Fˣ × ℙ F V ≃ {v : V // v ≠ 0} :=
    { toFun := fun ⟨c, p⟩ ↦ ⟨(c : F) • p.rep, smul_ne_zero c.ne_zero p.rep_ne_zero⟩
      invFun := fun ⟨v, hv⟩ ↦
        let p := Projectivization.mk F v hv
        let h := (Projectivization.mk_eq_mk_iff F v p.rep hv p.rep_ne_zero).mp
          (Projectivization.mk_rep p).symm
        (h.choose, p)
      left_inv := fun ⟨c, p⟩ ↦ by
        have hp : Projectivization.mk F ((c : F) • p.rep) (smul_ne_zero c.ne_zero p.rep_ne_zero) =
            p := by
          conv_rhs => rw [← Projectivization.mk_rep p]
          rw [Projectivization.mk_eq_mk_iff]
          exact ⟨c, rfl⟩
        refine Prod.ext ?_ hp
        dsimp only
        have hspec :=
          ((Projectivization.mk_eq_mk_iff F _ _ _ _).mp
            (Projectivization.mk_rep (Projectivization.mk F ((c : F) • p.rep)
              (smul_ne_zero c.ne_zero p.rep_ne_zero))).symm).choose_spec
        exact hsmul_inj hp hspec
      right_inv := fun ⟨v, hv⟩ ↦ by
        apply Subtype.ext
        exact ((Projectivization.mk_eq_mk_iff F v _ hv _).mp
          (Projectivization.mk_rep (Projectivization.mk F v hv)).symm).choose_spec }
  have hcard := Nat.card_congr e
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Fˣ), Fintype.card_units,
    Nat.card_eq_fintype_card (α := {v : V // v ≠ 0}), Fintype.card_subtype_compl,
    Fintype.card_subtype_eq, Module.card_eq_pow_finrank (K := F) (V := V)] at hcard
  exact hcard

end ProjectiveCount

/-! ### 2. Cayley Transform between Unipotent and Nilpotent Elements -/

section CayleyTransform

variable {R : Type*} [Ring R]

/-- If `n : R` is nilpotent, then `1 - n` is a unit. -/
theorem isUnit_one_sub_of_isNilpotent {n : R} (hn : IsNilpotent n) : IsUnit (1 - n) := by
  rw [sub_eq_add_neg]
  exact hn.neg.isUnit_one_add

/-- If `2 : R` is a unit and `u - 1` is nilpotent, then `u + 1` is a unit. -/
theorem isUnit_add_one_of_isNilpotent_sub_one (h2 : IsUnit (2 : R)) {u : R}
    (hu : IsNilpotent (u - 1)) : IsUnit (u + 1) := by
  set twoU : Rˣ := h2.unit
  have htwo : (twoU : R) = 2 := IsUnit.unit_spec h2
  have hcomm : Commute ((twoU⁻¹ : Rˣ) : R) (u - 1) := by
    have hc : Commute (twoU : R) (u - 1) := by rw [htwo]; exact Commute.ofNat_left 2 (u - 1)
    exact hc.units_inv_left
  have hnil : IsNilpotent (((twoU⁻¹ : Rˣ) : R) * (u - 1)) := by
    obtain ⟨k, hk⟩ := hu
    exact ⟨k, by rw [hcomm.mul_pow, hk, mul_zero]⟩
  have h1 : IsUnit (1 + ((twoU⁻¹ : Rˣ) : R) * (u - 1)) := hnil.isUnit_one_add
  have heq : u + 1 = (twoU : R) * (1 + ((twoU⁻¹ : Rˣ) : R) * (u - 1)) := by
    rw [mul_add, mul_one, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul,
      htwo, ← one_add_one_eq_two]
    abel
  rw [heq]
  exact twoU.isUnit.mul h1

/-- Cayley transform of a unipotent element: `(u - 1) * (u + 1)⁻¹`. -/
noncomputable def cayleyOfUnipotent (h2 : IsUnit (2 : R)) {u : R}
    (hu : IsNilpotent (u - 1)) : R :=
  (u - 1) * (((isUnit_add_one_of_isNilpotent_sub_one h2 hu).unit⁻¹ : Rˣ) : R)

/-- Inverse Cayley transform of a nilpotent element: `(1 + n) * (1 - n)⁻¹`. -/
noncomputable def unipotentOfNilpotent {n : R} (hn : IsNilpotent n) : R :=
  (1 + n) * (((isUnit_one_sub_of_isNilpotent hn).unit⁻¹ : Rˣ) : R)

private theorem commute_sub_one_inv_add_one (h2 : IsUnit (2 : R)) {u : R}
    (hu : IsNilpotent (u - 1)) :
    Commute (u - 1) (((isUnit_add_one_of_isNilpotent_sub_one h2 hu).unit⁻¹ : Rˣ) : R) := by
  set a := (isUnit_add_one_of_isNilpotent_sub_one h2 hu).unit
  have ha : (a : R) = u + 1 := IsUnit.unit_spec _
  have hcomm : Commute (u - 1) (a : R) := by
    rw [ha]
    change (u - 1) * (u + 1) = (u + 1) * (u - 1)
    noncomm_ring
  exact hcomm.units_inv_right

theorem isNilpotent_cayleyOfUnipotent (h2 : IsUnit (2 : R)) {u : R}
    (hu : IsNilpotent (u - 1)) : IsNilpotent (cayleyOfUnipotent h2 hu) := by
  have hcomm := commute_sub_one_inv_add_one h2 hu
  obtain ⟨k, hk⟩ := hu
  exact ⟨k, by
    dsimp only [cayleyOfUnipotent]
    rw [hcomm.mul_pow, hk, zero_mul]⟩

theorem cayleyOfUnipotent_mul_add_one (h2 : IsUnit (2 : R)) {u : R}
    (hu : IsNilpotent (u - 1)) :
    cayleyOfUnipotent h2 hu * (u + 1) = u - 1 := by
  set a := (isUnit_add_one_of_isNilpotent_sub_one h2 hu).unit
  have ha : (a : R) = u + 1 := IsUnit.unit_spec _
  dsimp only [cayleyOfUnipotent]
  change (u - 1) * ((a⁻¹ : Rˣ) : R) * (u + 1) = u - 1
  rw [← ha, mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]

theorem add_one_mul_cayleyOfUnipotent (h2 : IsUnit (2 : R)) {u : R}
    (hu : IsNilpotent (u - 1)) :
    (u + 1) * cayleyOfUnipotent h2 hu = u - 1 := by
  set a := (isUnit_add_one_of_isNilpotent_sub_one h2 hu).unit
  have ha : (a : R) = u + 1 := IsUnit.unit_spec _
  dsimp only [cayleyOfUnipotent]
  change (u + 1) * ((u - 1) * ((a⁻¹ : Rˣ) : R)) = u - 1
  rw [← mul_assoc, show (u + 1) * (u - 1) = (u - 1) * (u + 1) by noncomm_ring,
    mul_assoc, ← ha, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]

theorem unipotentOfNilpotent_mul_one_sub {n : R} (hn : IsNilpotent n) :
    unipotentOfNilpotent hn * (1 - n) = 1 + n := by
  set b := (isUnit_one_sub_of_isNilpotent hn).unit
  have hb : (b : R) = 1 - n := IsUnit.unit_spec _
  dsimp only [unipotentOfNilpotent]
  change (1 + n) * ((b⁻¹ : Rˣ) : R) * (1 - n) = 1 + n
  rw [← hb, mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]

theorem one_sub_mul_unipotentOfNilpotent {n : R} (hn : IsNilpotent n) :
    (1 - n) * unipotentOfNilpotent hn = 1 + n := by
  set b := (isUnit_one_sub_of_isNilpotent hn).unit
  have hb : (b : R) = 1 - n := IsUnit.unit_spec _
  dsimp only [unipotentOfNilpotent]
  change (1 - n) * ((1 + n) * ((b⁻¹ : Rˣ) : R)) = 1 + n
  rw [← mul_assoc, show (1 - n) * (1 + n) = (1 + n) * (1 - n) by noncomm_ring,
    mul_assoc, ← hb, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]

theorem unipotentOfNilpotent_sub_one {n : R} (hn : IsNilpotent n) :
    unipotentOfNilpotent hn - 1 =
      (2 : R) * n * (((isUnit_one_sub_of_isNilpotent hn).unit⁻¹ : Rˣ) : R) := by
  set b := (isUnit_one_sub_of_isNilpotent hn).unit
  have hb : (b : R) = 1 - n := IsUnit.unit_spec _
  have hbinv : (b : R) * ((b⁻¹ : Rˣ) : R) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  dsimp only [unipotentOfNilpotent]
  calc (1 + n) * ((b⁻¹ : Rˣ) : R) - 1
      = (1 + n) * ((b⁻¹ : Rˣ) : R) - (1 - n) * ((b⁻¹ : Rˣ) : R) := by rw [← hb, hbinv]
    _ = ((1 + n) - (1 - n)) * ((b⁻¹ : Rˣ) : R) := (sub_mul _ _ _).symm
    _ = (2 : R) * n * ((b⁻¹ : Rˣ) : R) := by congr 1; rw [two_mul]; abel

theorem isNilpotent_unipotentOfNilpotent_sub_one {n : R} (hn : IsNilpotent n) :
    IsNilpotent (unipotentOfNilpotent hn - 1) := by
  rw [unipotentOfNilpotent_sub_one]
  set b := (isUnit_one_sub_of_isNilpotent hn).unit
  have hb : (b : R) = 1 - n := IsUnit.unit_spec _
  have h2n : IsNilpotent ((2 : R) * n) := by
    obtain ⟨k, hk⟩ := hn
    exact ⟨k, by rw [(Commute.ofNat_left 2 n).mul_pow, hk, mul_zero]⟩
  have hcomm : Commute ((2 : R) * n) ((b⁻¹ : Rˣ) : R) := by
    have hc : Commute ((2 : R) * n) (b : R) := by
      rw [hb]
      change (2 : R) * n * (1 - n) = (1 - n) * ((2 : R) * n)
      rw [two_mul]; noncomm_ring
    exact hc.units_inv_right
  obtain ⟨k, hk⟩ := h2n
  exact ⟨k, by rw [hcomm.mul_pow, hk, zero_mul]⟩

@[simp]
theorem unipotentOfNilpotent_zero (h0 : IsNilpotent (0 : R)) :
    unipotentOfNilpotent h0 = 1 := by
  have h1 := unipotentOfNilpotent_mul_one_sub h0
  simpa using h1

@[simp]
theorem unipotentOfNilpotent_cayleyOfUnipotent (h2 : IsUnit (2 : R)) {u : R}
    (hu : IsNilpotent (u - 1)) :
    unipotentOfNilpotent (isNilpotent_cayleyOfUnipotent h2 hu) = u := by
  set a := (isUnit_add_one_of_isNilpotent_sub_one h2 hu).unit
  have ha : (a : R) = u + 1 := IsUnit.unit_spec _
  have ha_mul : (a : R) * ((a⁻¹ : Rˣ) : R) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  set n := cayleyOfUnipotent h2 hu
  have h1sub : 1 - n = (2 : R) * ((a⁻¹ : Rˣ) : R) := by
    dsimp only [n, cayleyOfUnipotent]
    calc 1 - (u - 1) * ((a⁻¹ : Rˣ) : R)
        = (u + 1) * ((a⁻¹ : Rˣ) : R) - (u - 1) * ((a⁻¹ : Rˣ) : R) := by rw [← ha, ha_mul]
      _ = ((u + 1) - (u - 1)) * ((a⁻¹ : Rˣ) : R) := (sub_mul _ _ _).symm
      _ = (2 : R) * ((a⁻¹ : Rˣ) : R) := by congr 1; rw [← one_add_one_eq_two]; abel
  have h1add : 1 + n = (2 : R) * u * ((a⁻¹ : Rˣ) : R) := by
    dsimp only [n, cayleyOfUnipotent]
    calc 1 + (u - 1) * ((a⁻¹ : Rˣ) : R)
        = (u + 1) * ((a⁻¹ : Rˣ) : R) + (u - 1) * ((a⁻¹ : Rˣ) : R) := by rw [← ha, ha_mul]
      _ = ((u + 1) + (u - 1)) * ((a⁻¹ : Rˣ) : R) := (add_mul _ _ _).symm
      _ = (2 : R) * u * ((a⁻¹ : Rˣ) : R) := by congr 1; rw [two_mul]; abel
  set b := (isUnit_one_sub_of_isNilpotent (isNilpotent_cayleyOfUnipotent h2 hu)).unit
  have hb : (b : R) = 1 - n := IsUnit.unit_spec _
  have hmul : 1 + n = u * (b : R) := by
    rw [hb, h1sub, h1add, ← mul_assoc]
    congr 1
    exact (Commute.ofNat_left 2 u).eq
  have hinv : (b : R) * ((b⁻¹ : Rˣ) : R) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  dsimp only [unipotentOfNilpotent]
  change (1 + n) * ((b⁻¹ : Rˣ) : R) = u
  rw [hmul, mul_assoc, hinv, mul_one]

@[simp]
theorem cayleyOfUnipotent_unipotentOfNilpotent (h2 : IsUnit (2 : R)) {n : R}
    (hn : IsNilpotent n) :
    cayleyOfUnipotent h2 (isNilpotent_unipotentOfNilpotent_sub_one hn) = n := by
  set b := (isUnit_one_sub_of_isNilpotent hn).unit
  have hb : (b : R) = 1 - n := IsUnit.unit_spec _
  have hbinv : (b : R) * ((b⁻¹ : Rˣ) : R) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  set u := unipotentOfNilpotent hn
  have hu_add : u + 1 = (2 : R) * ((b⁻¹ : Rˣ) : R) := by
    dsimp only [u, unipotentOfNilpotent]
    calc (1 + n) * ((b⁻¹ : Rˣ) : R) + 1
        = (1 + n) * ((b⁻¹ : Rˣ) : R) + (1 - n) * ((b⁻¹ : Rˣ) : R) := by rw [← hb, hbinv]
      _ = ((1 + n) + (1 - n)) * ((b⁻¹ : Rˣ) : R) := (add_mul _ _ _).symm
      _ = (2 : R) * ((b⁻¹ : Rˣ) : R) := by congr 1; rw [← one_add_one_eq_two]; abel
  have hu_sub : u - 1 = n * (u + 1) := by
    rw [unipotentOfNilpotent_sub_one hn, hu_add, ← mul_assoc]
    congr 1
    exact (Commute.ofNat_left 2 n).eq
  set a := (isUnit_add_one_of_isNilpotent_sub_one h2
    (isNilpotent_unipotentOfNilpotent_sub_one hn)).unit
  have ha : (a : R) = u + 1 := IsUnit.unit_spec _
  have hainv : (a : R) * ((a⁻¹ : Rˣ) : R) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  dsimp only [cayleyOfUnipotent]
  change (u - 1) * ((a⁻¹ : Rˣ) : R) = n
  rw [hu_sub, ← ha, mul_assoc, hainv, mul_one]

end CayleyTransform

/-! ### 3. Nilpotent Upper Bound in $M_n(F)$ versus $\mathrm{GL}(n, F)$ -/

section GLNilpotent

private lemma exists_nonzero_ker_of_isNilpotent {F : Type*} [Field F] {n : ℕ}
    {N : _root_.Matrix (Fin (n + 1)) (Fin (n + 1)) F} (hN : IsNilpotent N) :
    ∃ v : Fin (n + 1) → F, v ≠ 0 ∧ N *ᵥ v = 0 := by
  by_cases h0 : N = 0
  · refine ⟨Pi.single 0 (1 : F), ?_, by simp [h0]⟩
    intro hv
    have h1 : (Pi.single 0 (1 : F) : Fin (n + 1) → F) 0 = 0 := congrFun hv 0
    simp at h1
  · obtain ⟨k, hk⟩ := hN
    have hk_ex : ∃ m : ℕ, N ^ (m + 1) = 0 := by
      cases k with
      | zero => simp at hk
      | succ m => exact ⟨m, hk⟩
    classical
    set m := Nat.find hk_ex with hm_def
    have hm_zero : N ^ (m + 1) = 0 := Nat.find_spec hk_ex
    have hm_ne : N ^ m ≠ 0 := by
      cases hm : m with
      | zero =>
        intro h1
        have h00 : ((1 : _root_.Matrix (Fin (n + 1)) (Fin (n + 1)) F) 0 0) = 0 := by
          simpa using congrFun (congrFun h1 0) 0
        simp at h00
      | succ m' =>
        have hlt : m' < Nat.find hk_ex := by rw [← hm_def, hm]; exact Nat.lt_succ_self m'
        exact Nat.find_min hk_ex hlt
    have hex_u : ∃ u : Fin (n + 1) → F, (N ^ m) *ᵥ u ≠ 0 := by
      by_contra hall; push Not at hall
      apply hm_ne
      ext i j
      have := congrFun (hall (Pi.single j 1)) i
      simpa [mulVec, dotProduct, Pi.single_apply] using this
    obtain ⟨u, hu⟩ := hex_u
    refine ⟨(N ^ m) *ᵥ u, hu, ?_⟩
    rw [mulVec_mulVec, ← pow_succ', hm_zero, zero_mulVec]

private lemma isNilpotent_submatrix_succ_of_col_zero {F : Type*} [CommRing F] {n : ℕ}
    {M : _root_.Matrix (Fin (n + 1)) (Fin (n + 1)) F}
    (hcol : ∀ i : Fin (n + 1), M i 0 = 0) (hM : IsNilpotent M) :
    IsNilpotent (M.submatrix Fin.succ Fin.succ) := by
  set M' := M.submatrix Fin.succ Fin.succ
  have hpow : ∀ k : ℕ, (M ^ k).submatrix Fin.succ Fin.succ = M' ^ k := by
    intro k
    induction k with
    | zero =>
      ext i j
      simp [Matrix.one_apply, Fin.succ_inj]
    | succ k ih =>
      ext i j
      rw [pow_succ', pow_succ', ← ih]
      simp only [Matrix.submatrix_apply, Matrix.mul_apply, Fin.sum_univ_succ, hcol, zero_mul,
        zero_add]
      rfl
  obtain ⟨k, hk⟩ := hM
  refine ⟨k, ?_⟩
  rw [← hpow k, hk]
  ext _ _; simp

private lemma exists_gl_mulVec_single_zero {F : Type*} [Field F] {n : ℕ}
    {v : Fin (n + 1) → F} (hv : v ≠ 0) :
    ∃ g : GL (Fin (n + 1)) F,
      (g : _root_.Matrix (Fin (n + 1)) (Fin (n + 1)) F) *ᵥ Pi.single 0 1 = v := by
  have hex_k : ∃ k : Fin (n + 1), v k ≠ 0 := by
    by_contra h; push Not at h; exact hv (funext h)
  obtain ⟨k, hk⟩ := hex_k
  let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 k
  let P : _root_.Matrix (Fin (n + 1)) (Fin (n + 1)) F := σ.permMatrix F
  let w : Fin (n + 1) → F := v ∘ σ
  have hw0 : w 0 ≠ 0 := by simpa [w, σ] using hk
  let E : _root_.Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
    Matrix.of fun i j ↦ if j = 0 then w i else if i = j then 1 else 0
  have hE_tri : E.BlockTriangular OrderDual.toDual := by
    intro i j hij
    have hlt : i < j := OrderDual.toDual_lt_toDual.mp hij
    have hj0 : j ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le i) hlt)
    have hij_ne : i ≠ j := ne_of_lt hlt
    simp [E, hj0, hij_ne]
  have hE_det : E.det = w 0 := by
    rw [Matrix.det_of_isLowerTriangular E hE_tri, Fin.prod_univ_succ]
    have hdiag0 : E 0 0 = w 0 := by simp [E]
    have hdiagS : ∀ j : Fin n, E j.succ j.succ = 1 := fun j ↦ by simp [E, Fin.succ_ne_zero]
    simp [hdiag0, hdiagS]
  have hP_unit : IsUnit P.det := by
    rw [Matrix.det_permutation]
    exact (Units.isUnit _).map (Int.castRingHom F)
  have hPE_unit : IsUnit (P * E).det := by
    rw [Matrix.det_mul, hE_det]
    exact hP_unit.mul (IsUnit.mk0 (w 0) hw0)
  refine ⟨((Matrix.isUnit_iff_isUnit_det _).mpr hPE_unit).unit, ?_⟩
  rw [IsUnit.unit_spec, ← mulVec_mulVec]
  have hE0 : E *ᵥ Pi.single 0 1 = w := by
    ext i
    simp [mulVec, dotProduct, E, Pi.single_apply]
  rw [hE0]
  ext i
  rw [Matrix.permMatrix_mulVec]
  change (v ∘ σ) (σ i) = v i
  dsimp only [Function.comp_apply, σ]
  by_cases h0 : i = 0
  · subst h0; simp
  · by_cases hk' : i = k
    · subst hk'; simp
    · simp [Equiv.swap_apply_of_ne_of_ne h0 hk']

/-- Exact multiplicative recurrence for `#GL(n, F)` via `Matrix.card_GL_field`. -/
theorem natCard_GL_succ {F : Type*} [Field F] [Fintype F] (n : ℕ) :
    Nat.card (GL (Fin (n + 1)) F) =
      (Fintype.card F ^ (n + 1) - 1) * Fintype.card F ^ n * Nat.card (GL (Fin n) F) := by
  have h1 := Matrix.card_GL_field (n := n + 1) (𝔽 := F)
  have h0 := Matrix.card_GL_field (n := n) (𝔽 := F)
  rw [h1, h0, Fin.prod_univ_succ]
  simp only [Fin.val_zero, pow_zero, Fin.val_succ]
  have hterm : ∀ i : Fin n,
      Fintype.card F ^ (n + 1) - Fintype.card F ^ ((i : ℕ) + 1) =
        Fintype.card F * (Fintype.card F ^ n - Fintype.card F ^ (i : ℕ)) := by
    intro i
    rw [Nat.mul_sub_left_distrib, ← pow_succ', ← pow_succ']
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

/-- **Nilpotent matrix upper bound in $M_n(F)$**: for every finite field $F$ and $n \in \mathbb{N}$,
$$(|F| - 1)^n \cdot \#\{N \in M_n(F) \mid N\text{ nilpotent}\} \le \#\mathrm{GL}(n, F).$$ -/
theorem card_sub_one_pow_mul_natCard_isNilpotent_le_GL {F : Type*} [Field F] [Fintype F]
    (n : ℕ) :
    (Fintype.card F - 1) ^ n *
        Nat.card {N : _root_.Matrix (Fin n) (Fin n) F // IsNilpotent N} ≤
      Nat.card (GL (Fin n) F) := by
  classical
  set q := Fintype.card F
  induction n with
  | zero =>
    simp only [pow_zero, one_mul]
    have h1 : Unique {N : _root_.Matrix (Fin 0) (Fin 0) F // IsNilpotent N} :=
      { default := ⟨0, IsNilpotent.zero⟩
        uniq := fun ⟨N, _⟩ ↦ Subtype.ext (Matrix.ext fun i ↦ Fin.elim0 i) }
    have h2 : Unique (GL (Fin 0) F) :=
      { default := 1
        uniq := fun g ↦ Units.ext (Matrix.ext fun i ↦ Fin.elim0 i) }
    rw [Nat.card_unique, Nat.card_unique]
  | succ n ih =>
    have hstep :
        Nat.card {N : _root_.Matrix (Fin (n + 1)) (Fin (n + 1)) F // IsNilpotent N} ≤
          Nat.card (ℙ F (Fin (n + 1) → F)) *
            (q ^ n * Nat.card {N : _root_.Matrix (Fin n) (Fin n) F // IsNilpotent N}) := by
      let Nilp := {N : _root_.Matrix (Fin (n + 1)) (Fin (n + 1)) F // IsNilpotent N}
      let Nilp0 := {N : _root_.Matrix (Fin n) (Fin n) F // IsNilpotent N}
      have : Finite (ℙ F (Fin (n + 1) → F)) := finite_projectivization
      have : Fintype (ℙ F (Fin (n + 1) → F)) := Fintype.ofFinite _
      have hfib : ∀ p : ℙ F (Fin (n + 1) → F),
          (Finset.univ.filter fun N : Nilp ↦ N.1 *ᵥ p.rep = 0).card ≤
            q ^ n * Nat.card Nilp0 := by
        intro p
        obtain ⟨g, hg⟩ := exists_gl_mulVec_single_zero p.rep_ne_zero
        let φ : {N : Nilp // N.1 *ᵥ p.rep = 0} → (Fin n → F) × Nilp0 := fun ⟨N, hNp⟩ ↦
          let M : _root_.Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
            ((g⁻¹ : GL (Fin (n + 1)) F) : _root_.Matrix (Fin (n + 1)) (Fin (n + 1)) F) * N.1 *
              (g : _root_.Matrix (Fin (n + 1)) (Fin (n + 1)) F)
          have hM_col : ∀ i : Fin (n + 1), M i 0 = 0 := by
            have hMv : M *ᵥ Pi.single 0 1 = 0 := by
              dsimp only [M]
              rw [← mulVec_mulVec, ← mulVec_mulVec, hg, hNp, mulVec_zero]
            intro i
            have := congrFun hMv i
            simpa [mulVec, dotProduct, Pi.single_apply] using this
          have hM_nilp : IsNilpotent M := by
            obtain ⟨k, hk⟩ := N.2
            refine ⟨k, ?_⟩
            have hpow : ∀ m : ℕ, M ^ m =
                ((g⁻¹ : GL (Fin (n + 1)) F) : _root_.Matrix (Fin (n + 1)) (Fin (n + 1)) F) *
                  N.1 ^ m * (g : _root_.Matrix (Fin (n + 1)) (Fin (n + 1)) F) := by
              intro m
              induction m with
              | zero =>
                simp [pow_zero]
              | succ m ihm =>
                rw [pow_succ, pow_succ, ihm]
                dsimp only [M]
                calc (((g⁻¹ : GL (Fin (n + 1)) F) : _root_.Matrix (Fin (n + 1)) (Fin (n + 1)) F) *
                      N.1 ^ m * (g : _root_.Matrix (Fin (n + 1)) (Fin (n + 1)) F)) *
                      (((g⁻¹ : GL (Fin (n + 1)) F) : _root_.Matrix (Fin (n + 1)) (Fin (n + 1)) F) *
                        N.1 * (g : _root_.Matrix (Fin (n + 1)) (Fin (n + 1)) F))
                    = ((g⁻¹ : GL (Fin (n + 1)) F) : _root_.Matrix (Fin (n + 1)) (Fin (n + 1)) F) *
                        N.1 ^ m * ((g : _root_.Matrix (Fin (n + 1)) (Fin (n + 1)) F) *
                          ((g⁻¹ : GL (Fin (n + 1)) F) :
                            _root_.Matrix (Fin (n + 1)) (Fin (n + 1)) F)) * N.1 *
                        (g : _root_.Matrix (Fin (n + 1)) (Fin (n + 1)) F) := by
                      simp only [Matrix.mul_assoc]
                  _ = ((g⁻¹ : GL (Fin (n + 1)) F) : _root_.Matrix (Fin (n + 1)) (Fin (n + 1)) F) *
                        (N.1 ^ m * N.1) * (g : _root_.Matrix (Fin (n + 1)) (Fin (n + 1)) F) := by
                      rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
                      simp only [Matrix.mul_assoc]
            rw [hpow k, hk, Matrix.mul_zero, Matrix.zero_mul]
          (fun j ↦ M 0 j.succ, ⟨M.submatrix Fin.succ Fin.succ,
            isNilpotent_submatrix_succ_of_col_zero hM_col hM_nilp⟩)
        have hφ_inj : Function.Injective φ := by
          rintro ⟨N₁, hN₁⟩ ⟨N₂, hN₂⟩ hEq
          set M₁ : _root_.Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
            ((g⁻¹ : GL (Fin (n + 1)) F) : _root_.Matrix (Fin (n + 1)) (Fin (n + 1)) F) * N₁.1 *
              (g : _root_.Matrix (Fin (n + 1)) (Fin (n + 1)) F)
          set M₂ : _root_.Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
            ((g⁻¹ : GL (Fin (n + 1)) F) : _root_.Matrix (Fin (n + 1)) (Fin (n + 1)) F) * N₂.1 *
              (g : _root_.Matrix (Fin (n + 1)) (Fin (n + 1)) F)
          have hrow : ∀ j : Fin n, M₁ 0 j.succ = M₂ 0 j.succ :=
            congrFun (congrArg Prod.fst hEq)
          have hsub : M₁.submatrix Fin.succ Fin.succ = M₂.submatrix Fin.succ Fin.succ :=
            congrArg Subtype.val (congrArg Prod.snd hEq)
          have hcol1 : ∀ i : Fin (n + 1), M₁ i 0 = 0 := by
            intro i
            have hv : (M₁ *ᵥ Pi.single 0 1) i = 0 := by
              dsimp only [M₁]
              rw [← mulVec_mulVec, ← mulVec_mulVec, hg, hN₁, mulVec_zero, Pi.zero_apply]
            simpa [mulVec, dotProduct, Pi.single_apply] using hv
          have hcol2 : ∀ i : Fin (n + 1), M₂ i 0 = 0 := by
            intro i
            have hv : (M₂ *ᵥ Pi.single 0 1) i = 0 := by
              dsimp only [M₂]
              rw [← mulVec_mulVec, ← mulVec_mulVec, hg, hN₂, mulVec_zero, Pi.zero_apply]
            simpa [mulVec, dotProduct, Pi.single_apply] using hv
          have hMeq : M₁ = M₂ := by
            ext i j
            refine Fin.cases ?_ (fun j' ↦ ?_) j
            · rw [hcol1 i, hcol2 i]
            · refine Fin.cases (hrow j') (fun i' ↦ ?_) i
              exact congrFun (congrFun hsub i') j'
          have hNeq : N₁.1 = N₂.1 := by
            set G : _root_.Matrix (Fin (n + 1)) (Fin (n + 1)) F := g.1
            set Ginv : _root_.Matrix (Fin (n + 1)) (Fin (n + 1)) F := (g⁻¹ : GL (Fin (n + 1)) F).1
            have hgg : G * Ginv = 1 := by
              dsimp only [G, Ginv]; rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
            calc N₁.1
                = (G * Ginv) * N₁.1 * (G * Ginv) := by rw [hgg, Matrix.one_mul, Matrix.mul_one]
              _ = G * M₁ * Ginv := by dsimp only [M₁, G, Ginv]; simp only [Matrix.mul_assoc]
              _ = G * M₂ * Ginv := by rw [hMeq]
              _ = (G * Ginv) * N₂.1 * (G * Ginv) := by
                  dsimp only [M₂, G, Ginv]; simp only [Matrix.mul_assoc]
              _ = N₂.1 := by rw [hgg, Matrix.one_mul, Matrix.mul_one]
          exact Subtype.ext (Subtype.ext hNeq)
        have hle := Fintype.card_le_of_injective φ hφ_inj
        rw [Fintype.card_subtype, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
          ← Nat.card_eq_fintype_card (α := Nilp0)] at hle
        exact hle
      have hcover : (Finset.univ : Finset Nilp) ⊆
          (Finset.univ : Finset (ℙ F (Fin (n + 1) → F))).biUnion fun p ↦
            Finset.univ.filter fun N : Nilp ↦ N.1 *ᵥ p.rep = 0 := by
        intro N _
        obtain ⟨v, hv, hNv⟩ := exists_nonzero_ker_of_isNilpotent N.2
        let p := Projectivization.mk F v hv
        obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff F v p.rep hv p.rep_ne_zero).mp
          (Projectivization.mk_rep p).symm
        refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        have hrep : p.rep = (c⁻¹ : Fˣ) • v := by
          rw [← hc, inv_smul_smul]
        rw [hrep, Units.smul_def, mulVec_smul, hNv, smul_zero]
      rw [Nat.card_eq_fintype_card]
      calc (Fintype.card Nilp)
          = (Finset.univ : Finset Nilp).card := (Finset.card_univ).symm
        _ ≤ ((Finset.univ : Finset (ℙ F (Fin (n + 1) → F))).biUnion fun p ↦
              Finset.univ.filter fun N : Nilp ↦ N.1 *ᵥ p.rep = 0).card :=
            Finset.card_le_card hcover
        _ ≤ ∑ p : ℙ F (Fin (n + 1) → F),
              (Finset.univ.filter fun N : Nilp ↦ N.1 *ᵥ p.rep = 0).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _p : ℙ F (Fin (n + 1) → F), (q ^ n * Nat.card Nilp0) :=
            Finset.sum_le_sum fun p _ ↦ hfib p
        _ = Nat.card (ℙ F (Fin (n + 1) → F)) * (q ^ n * Nat.card Nilp0) := by
            simp [Nat.card_eq_fintype_card]
    have hproj := card_sub_one_mul_natCard_projectivization (F := F) (V := Fin (n + 1) → F)
    rw [Module.finrank_fin_fun] at hproj
    rw [natCard_GL_succ]
    calc (q - 1) ^ (n + 1) *
          Nat.card {N : _root_.Matrix (Fin (n + 1)) (Fin (n + 1)) F // IsNilpotent N}
        ≤ (q - 1) ^ (n + 1) *
            (Nat.card (ℙ F (Fin (n + 1) → F)) *
              (q ^ n * Nat.card {N : _root_.Matrix (Fin n) (Fin n) F // IsNilpotent N})) :=
          Nat.mul_le_mul_left _ hstep
      _ = ((q - 1) * Nat.card (ℙ F (Fin (n + 1) → F))) * q ^ n *
            ((q - 1) ^ n * Nat.card {N : _root_.Matrix (Fin n) (Fin n) F // IsNilpotent N}) := by
          rw [pow_succ]; ring
      _ = (q ^ (n + 1) - 1) * q ^ n *
            ((q - 1) ^ n * Nat.card {N : _root_.Matrix (Fin n) (Fin n) F // IsNilpotent N}) := by
          rw [hproj]
      _ ≤ (q ^ (n + 1) - 1) * q ^ n * Nat.card (GL (Fin n) F) :=
          Nat.mul_le_mul_left _ ih

/-- Coordinate-free nilpotent endomorphism upper bound on any finite-dimensional $F$-vector space
$V$: $(|F| - 1)^{\dim_F V} \cdot \#\{N \in \mathrm{End}_F(V) \mid N\text{ nilpotent}\} \le
\#\mathrm{GL}_F(V)$. -/
theorem card_sub_one_pow_mul_natCard_isNilpotent_end_le {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] :
    (Fintype.card F - 1) ^ Module.finrank F V *
        Nat.card {N : Module.End F V // IsNilpotent N} ≤
      Nat.card (V ≃ₗ[F] V) := by
  let b : Module.Basis (Fin (Module.finrank F V)) F V := Module.finBasis F V
  let eEnd : Module.End F V ≃ₐ[F] _root_.Matrix (Fin (Module.finrank F V))
      (Fin (Module.finrank F V)) F := LinearMap.toMatrixAlgEquiv b
  let eNilp : {N : Module.End F V // IsNilpotent N} ≃
      {N : _root_.Matrix (Fin (Module.finrank F V)) (Fin (Module.finrank F V)) F //
        IsNilpotent N} :=
    { toFun := fun ⟨N, hN⟩ ↦ ⟨eEnd N, hN.map eEnd.toRingHom⟩
      invFun := fun ⟨M, hM⟩ ↦ ⟨eEnd.symm M, hM.map eEnd.symm.toRingHom⟩
      left_inv := fun ⟨N, _⟩ ↦ Subtype.ext (eEnd.symm_apply_apply N)
      right_inv := fun ⟨M, _⟩ ↦ Subtype.ext (eEnd.apply_symm_apply M) }
  let eEndUnits : (V ≃ₗ[F] V) ≃ (Module.End F V)ˣ :=
    { toFun := fun f ↦
        ⟨f.toLinearMap, f.symm.toLinearMap,
          LinearMap.ext fun v ↦ f.apply_symm_apply v,
          LinearMap.ext fun v ↦ f.symm_apply_apply v⟩
      invFun := fun u ↦
        LinearEquiv.ofLinearMap (u : Module.End F V) ((u⁻¹ : (Module.End F V)ˣ) : Module.End F V)
          (by
            change (u : Module.End F V) * ((u⁻¹ : (Module.End F V)ˣ) : Module.End F V) = 1
            rw [← Units.val_mul, mul_inv_cancel, Units.val_one])
          (by
            change ((u⁻¹ : (Module.End F V)ˣ) : Module.End F V) * (u : Module.End F V) = 1
            rw [← Units.val_mul, inv_mul_cancel, Units.val_one])
      left_inv := fun f ↦ LinearEquiv.ext fun _ ↦ rfl
      right_inv := fun u ↦ Units.ext rfl }
  let eGL : (V ≃ₗ[F] V) ≃ GL (Fin (Module.finrank F V)) F :=
    eEndUnits.trans (Units.mapEquiv eEnd.toMulEquiv).toEquiv
  rw [Nat.card_congr eNilp, Nat.card_congr eGL]
  exact card_sub_one_pow_mul_natCard_isNilpotent_le_GL (Module.finrank F V)

end GLNilpotent

/-! ### 4. Nilpotent and Unipotent Bounds in $\mathrm{Sp}(2m, F)$ -/

section SymplecticNilpotent

private lemma isUnit_two_matrix {n : Type*} [Fintype n] [DecidableEq n] {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) : IsUnit (2 : _root_.Matrix n n F) := by
  have h2eq : (2 : _root_.Matrix n n F) = (2 : F) • (1 : _root_.Matrix n n F) := by
    rw [two_smul, one_add_one_eq_two]
  rw [Matrix.isUnit_iff_isUnit_det, h2eq, Matrix.det_smul, Matrix.det_one, mul_one]
  exact IsUnit.mk0 _ (pow_ne_zero _ h2)

/-- The Cayley transform maps unipotent symplectic matrices bijectively onto nilpotent matrices in
the symplectic Lie algebra $\mathfrak{sp}(2m, F) = \{N \mid N^{\mathsf{T}} J + J N = 0\}$ when
$(2 : F) \ne 0$. -/
noncomputable def symplecticUnipotentEquivNilpotent {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (m : ℕ) :
    {U : _root_.Matrix.symplecticGroup (Fin m) F // IsNilpotent (U.1 - 1)} ≃
      {N : _root_.Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) F //
        Nᵀ * _root_.Matrix.J (Fin m) F + _root_.Matrix.J (Fin m) F * N = 0 ∧ IsNilpotent N} where
  toFun := fun ⟨U, hU⟩ ↦
    let h2m := isUnit_two_matrix (n := Fin m ⊕ Fin m) h2
    let N := cayleyOfUnipotent h2m hU
    have hlie : Nᵀ * _root_.Matrix.J (Fin m) F + _root_.Matrix.J (Fin m) F * N = 0 := by
      have hsymp : U.1ᵀ * _root_.Matrix.J (Fin m) F * U.1 = _root_.Matrix.J (Fin m) F :=
        (_root_.SymplecticGroup.mem_iff').mp U.2
      have hU_add : IsUnit (U.1 + 1) := isUnit_add_one_of_isNilpotent_sub_one h2m hU
      have hU_addT : IsUnit (U.1ᵀ + 1) := by
        rw [Matrix.isUnit_iff_isUnit_det] at hU_add ⊢
        rw [← Matrix.transpose_one, ← Matrix.transpose_add, Matrix.det_transpose]
        exact hU_add
      have hmul : (U.1ᵀ + 1) * (Nᵀ * _root_.Matrix.J (Fin m) F + _root_.Matrix.J (Fin m) F * N) *
          (U.1 + 1) = 0 := by
        have hN_right : N * (U.1 + 1) = U.1 - 1 := cayleyOfUnipotent_mul_add_one h2m hU
        have hNT_left : (U.1ᵀ + 1) * Nᵀ = U.1ᵀ - 1 := by
          have := congrArg Matrix.transpose hN_right
          simpa [Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_sub,
            Matrix.transpose_one] using this
        calc (U.1ᵀ + 1) * (Nᵀ * _root_.Matrix.J (Fin m) F + _root_.Matrix.J (Fin m) F * N) *
              (U.1 + 1)
            = ((U.1ᵀ + 1) * Nᵀ) * _root_.Matrix.J (Fin m) F * (U.1 + 1) +
                (U.1ᵀ + 1) * _root_.Matrix.J (Fin m) F * (N * (U.1 + 1)) := by
              simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]; abel
          _ = (U.1ᵀ - 1) * _root_.Matrix.J (Fin m) F * (U.1 + 1) +
                (U.1ᵀ + 1) * _root_.Matrix.J (Fin m) F * (U.1 - 1) := by
              rw [hNT_left, hN_right]
          _ = 2 • (U.1ᵀ * _root_.Matrix.J (Fin m) F * U.1 - _root_.Matrix.J (Fin m) F) := by
              simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub,
                Matrix.one_mul, Matrix.mul_one, two_smul]
              abel
          _ = 0 := by rw [hsymp, sub_self, smul_zero]
      have h1 : (Nᵀ * _root_.Matrix.J (Fin m) F + _root_.Matrix.J (Fin m) F * N) * (U.1 + 1) = 0 :=
        hU_addT.mul_left_cancel (by
          rw [Matrix.mul_zero]
          simpa only [Matrix.mul_assoc] using hmul)
      exact hU_add.mul_right_cancel (by rw [Matrix.zero_mul]; exact h1)
    ⟨N, hlie, isNilpotent_cayleyOfUnipotent h2m hU⟩
  invFun := fun ⟨N, hlie, hN⟩ ↦
    let U := unipotentOfNilpotent hN
    have hU_mem : U ∈ _root_.Matrix.symplecticGroup (Fin m) F := by
      rw [_root_.SymplecticGroup.mem_iff']
      have h1sub : IsUnit (1 - N) := isUnit_one_sub_of_isNilpotent hN
      have h1subT : IsUnit (1 - Nᵀ) := by
        rw [Matrix.isUnit_iff_isUnit_det] at h1sub ⊢
        rw [← Matrix.transpose_one, ← Matrix.transpose_sub, Matrix.det_transpose]
        exact h1sub
      have hmul : (1 - Nᵀ) * (Uᵀ * _root_.Matrix.J (Fin m) F * U - _root_.Matrix.J (Fin m) F) *
          (1 - N) = 0 := by
        have hU_right : U * (1 - N) = 1 + N := unipotentOfNilpotent_mul_one_sub hN
        have hUT_left : (1 - Nᵀ) * Uᵀ = 1 + Nᵀ := by
          have := congrArg Matrix.transpose hU_right
          simpa [Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_sub,
            Matrix.transpose_one] using this
        calc (1 - Nᵀ) * (Uᵀ * _root_.Matrix.J (Fin m) F * U - _root_.Matrix.J (Fin m) F) *
              (1 - N)
            = ((1 - Nᵀ) * Uᵀ) * _root_.Matrix.J (Fin m) F * (U * (1 - N)) -
                (1 - Nᵀ) * _root_.Matrix.J (Fin m) F * (1 - N) := by
              simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
          _ = (1 + Nᵀ) * _root_.Matrix.J (Fin m) F * (1 + N) -
                (1 - Nᵀ) * _root_.Matrix.J (Fin m) F * (1 - N) := by
              rw [hUT_left, hU_right]
          _ = 2 • (Nᵀ * _root_.Matrix.J (Fin m) F + _root_.Matrix.J (Fin m) F * N) := by
              simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub,
                Matrix.one_mul, Matrix.mul_one, two_smul]
              abel
          _ = 0 := by rw [hlie, smul_zero]
      have h1 : (Uᵀ * _root_.Matrix.J (Fin m) F * U - _root_.Matrix.J (Fin m) F) * (1 - N) = 0 :=
        h1subT.mul_left_cancel (by
          rw [Matrix.mul_zero]
          simpa only [Matrix.mul_assoc] using hmul)
      have h2' : Uᵀ * _root_.Matrix.J (Fin m) F * U - _root_.Matrix.J (Fin m) F = 0 :=
        h1sub.mul_right_cancel (by rw [Matrix.zero_mul]; exact h1)
      exact sub_eq_zero.mp h2'
    ⟨⟨U, hU_mem⟩, isNilpotent_unipotentOfNilpotent_sub_one hN⟩
  left_inv := fun ⟨U, hU⟩ ↦ by
    apply Subtype.ext; apply Subtype.ext
    exact unipotentOfNilpotent_cayleyOfUnipotent (isUnit_two_matrix (n := Fin m ⊕ Fin m) h2) hU
  right_inv := fun ⟨N, _, hN⟩ ↦ by
    apply Subtype.ext
    exact cayleyOfUnipotent_unipotentOfNilpotent (isUnit_two_matrix (n := Fin m ⊕ Fin m) h2) hN

/-- Reindexing equivalence between `Fin ((m + 1) + (m + 1))` and `Bool ⊕ Fin (m + m)` separating
the first hyperbolic plane `{e₀, f₀}` (`false` = `0.addNat`, `true` = `0.castAdd`) from the
complementary rank-`m` symplectic space. -/
private def sympSplitEquiv (m : ℕ) : Fin ((m + 1) + (m + 1)) ≃ Bool ⊕ Fin (m + m) where
  toFun := Fin.addCases
    (fun a ↦ if ha : a = 0 then Sum.inl true else Sum.inr ((a.pred ha).castAdd m))
    (fun a ↦ if ha : a = 0 then Sum.inl false else Sum.inr ((a.pred ha).addNat m))
  invFun
    | Sum.inl false => (0 : Fin (m + 1)).addNat (m + 1)
    | Sum.inl true => (0 : Fin (m + 1)).castAdd (m + 1)
    | Sum.inr k => finSumFinEquiv (Sum.map Fin.succ Fin.succ (finSumFinEquiv.symm k))
  left_inv x := by
    refine Fin.addCases (fun a ↦ ?_) (fun a ↦ ?_) x
    · simp only [Fin.addCases_left]
      by_cases ha : a = 0
      · subst ha; simp
      · simp [ha]
    · simp only [Fin.addCases_right]
      by_cases ha : a = 0
      · subst ha; simp [Fin.natAdd_eq_addNat]
      · simp only [ha, ↓reduceDIte, ← Fin.natAdd_eq_addNat, finSumFinEquiv_symm_apply_natAdd,
          Sum.map_inr, finSumFinEquiv_apply_right, Fin.succ_pred]
  right_inv y := by
    rcases y with (b | k)
    · cases b
      · simp only [← Fin.natAdd_eq_addNat, Fin.addCases_right, ↓reduceDIte]
      · simp only [Fin.addCases_left, ↓reduceDIte]
    · obtain ⟨a | a, rfl⟩ := finSumFinEquiv.surjective k
      · simp [Fin.succ_ne_zero]
      · simp only [finSumFinEquiv_apply_right, ← Fin.natAdd_eq_addNat,
          finSumFinEquiv_symm_apply_natAdd, Sum.map_inr, Fin.addCases_right, Fin.succ_ne_zero,
          ↓reduceDIte, Fin.pred_succ]

private def JBool (F : Type*) [Ring F] : _root_.Matrix Bool Bool F :=
  Matrix.of fun b₁ b₂ ↦ match b₁, b₂ with
    | false, true => 1
    | true, false => -1
    | _, _ => 0

private lemma reindex_sympSplitEquiv_JFin (F : Type*) [CommRing F] (m : ℕ) :
    Matrix.reindex (sympSplitEquiv m) (sympSplitEquiv m) (JFin (m + 1) F) =
      Matrix.fromBlocks (JBool F) 0 0 (JFin m F) := by
  have hJ : ∀ i j : Fin ((m + 1) + (m + 1)),
      JFin (m + 1) F i j =
        Matrix.J (Fin (m + 1)) F (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) := fun i j ↦ by
    rw [JFin_eq_submatrix, Matrix.submatrix_apply]
  ext (b₁ | k₁) (b₂ | k₂)
  · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, hJ]
    cases b₁ <;> cases b₂ <;>
      simp [sympSplitEquiv, JBool, Matrix.J, ← Fin.natAdd_eq_addNat]
  · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂,
      Matrix.zero_apply, hJ]
    have hk2 : finSumFinEquiv.symm ((sympSplitEquiv m).symm (Sum.inr k₂)) =
        Sum.map Fin.succ Fin.succ (finSumFinEquiv.symm k₂) := by
      simp [sympSplitEquiv]
    rw [hk2]
    rcases finSumFinEquiv.symm k₂ with a | a <;> cases b₁ <;>
      simp [sympSplitEquiv, Matrix.J, ← Fin.natAdd_eq_addNat, (Fin.succ_ne_zero a).symm]
  · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁,
      Matrix.zero_apply, hJ]
    have hk1 : finSumFinEquiv.symm ((sympSplitEquiv m).symm (Sum.inr k₁)) =
        Sum.map Fin.succ Fin.succ (finSumFinEquiv.symm k₁) := by
      simp [sympSplitEquiv]
    rw [hk1]
    rcases finSumFinEquiv.symm k₁ with a | a <;> cases b₂ <;>
      simp [sympSplitEquiv, Matrix.J, ← Fin.natAdd_eq_addNat, Fin.succ_ne_zero a]
  · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, hJ]
    have hk1 : finSumFinEquiv.symm ((sympSplitEquiv m).symm (Sum.inr k₁)) =
        Sum.map Fin.succ Fin.succ (finSumFinEquiv.symm k₁) := by
      simp [sympSplitEquiv]
    have hk2 : finSumFinEquiv.symm ((sympSplitEquiv m).symm (Sum.inr k₂)) =
        Sum.map Fin.succ Fin.succ (finSumFinEquiv.symm k₂) := by
      simp [sympSplitEquiv]
    rw [hk1, hk2, JFin_eq_submatrix, Matrix.submatrix_apply]
    rcases finSumFinEquiv.symm k₁ with a₁ | a₁ <;> rcases finSumFinEquiv.symm k₂ with a₂ | a₂ <;>
      simp [Matrix.J, Matrix.one_apply]

/-- Nilpotent bound in the symplectic Lie algebra `spFin m F = {N | Nᵀ J_m + J_m N = 0}` over a
finite field `F`:
`(|F| - 1)^m * #{N ∈ spFin m F | IsNilpotent N} ≤ #GLSymplecticFin m F`. -/
private theorem card_sub_one_pow_mul_natCard_spFin_nilpotent_le {F : Type*} [Field F] [Fintype F]
    (m : ℕ) :
    (Fintype.card F - 1) ^ m *
        Nat.card {N : _root_.Matrix (Fin (m + m)) (Fin (m + m)) F //
          Nᵀ * JFin m F + JFin m F * N = 0 ∧ IsNilpotent N} ≤
      SymplecticGroup.symplecticGroupOrder (Fintype.card F) m := by
  classical
  set q := Fintype.card F
  induction m with
  | zero =>
    simp only [pow_zero, one_mul, SymplecticGroup.symplecticGroupOrder_zero]
    have : Unique {N : _root_.Matrix (Fin 0) (Fin 0) F //
        Nᵀ * JFin 0 F + JFin 0 F * N = 0 ∧ IsNilpotent N} :=
      { default := ⟨0, by simp, IsNilpotent.zero⟩
        uniq := fun ⟨N, _⟩ ↦ Subtype.ext (Matrix.ext fun i ↦ Fin.elim0 i) }
    rw [Nat.card_unique]
  | succ m ih =>
    let SpNilp := {N : _root_.Matrix (Fin ((m + 1) + (m + 1))) (Fin ((m + 1) + (m + 1))) F //
      Nᵀ * JFin (m + 1) F + JFin (m + 1) F * N = 0 ∧ IsNilpotent N}
    let SpNilp0 := {N : _root_.Matrix (Fin (m + m)) (Fin (m + m)) F //
      Nᵀ * JFin m F + JFin m F * N = 0 ∧ IsNilpotent N}
    let e0 : Fin ((m + 1) + (m + 1)) → F := Pi.single ((0 : Fin (m + 1)).addNat (m + 1)) 1
    have he0_ne : e0 ≠ 0 := by
      intro h0
      have := congrFun h0 ((0 : Fin (m + 1)).addNat (m + 1))
      simp [e0] at this
    have hstep :
        Nat.card SpNilp ≤
          Nat.card (ℙ F (Fin ((m + 1) + (m + 1)) → F)) * (q ^ (2 * m + 1) * Nat.card SpNilp0) := by
      have : Finite (ℙ F (Fin ((m + 1) + (m + 1)) → F)) := finite_projectivization
      have : Fintype (ℙ F (Fin ((m + 1) + (m + 1)) → F)) := Fintype.ofFinite _
      have hfib : ∀ p : ℙ F (Fin ((m + 1) + (m + 1)) → F),
          (Finset.univ.filter fun N : SpNilp ↦ N.1 *ᵥ p.rep = 0).card ≤
            q ^ (2 * m + 1) * Nat.card SpNilp0 := by
        intro p
        obtain ⟨g, hg⟩ := GLSymplecticFin.exists_mulVec_eq (K := F) he0_ne p.rep_ne_zero
        have hg_symp : (g.1.1 : _root_.Matrix _ _ F)ᵀ * JFin (m + 1) F * g.1.1 =
            JFin (m + 1) F := GLSymplecticFin.mem_iff'.mp g.2
        have hginv_symp : ((g⁻¹ : GLSymplecticFin (m + 1) F).1.1 : _root_.Matrix _ _ F)ᵀ *
            JFin (m + 1) F * (g⁻¹ : GLSymplecticFin (m + 1) F).1.1 = JFin (m + 1) F :=
          GLSymplecticFin.mem_iff'.mp g⁻¹.2
        have hgg : (g.1.1 : _root_.Matrix _ _ F) *
            ((g⁻¹ : GLSymplecticFin (m + 1) F).1.1 : _root_.Matrix _ _ F) = 1 := by
          have : (g : GL (Fin ((m + 1) + (m + 1))) F) *
              ((g⁻¹ : GLSymplecticFin (m + 1) F) : GL _ F) = 1 := by
            rw [← Subgroup.coe_mul, mul_inv_cancel, Subgroup.coe_one]
          exact congrArg Units.val this
        have hgg' : ((g⁻¹ : GLSymplecticFin (m + 1) F).1.1 : _root_.Matrix _ _ F) *
            (g.1.1 : _root_.Matrix _ _ F) = 1 := by
          have : ((g⁻¹ : GLSymplecticFin (m + 1) F) : GL _ F) *
              (g : GL (Fin ((m + 1) + (m + 1))) F) = 1 := by
            rw [← Subgroup.coe_mul, inv_mul_cancel, Subgroup.coe_one]
          exact congrArg Units.val this
        -- Conjugate by `g` and reindex by `sympSplitEquiv m`.
        let conjReindex : SpNilp →
            _root_.Matrix (Bool ⊕ Fin (m + m)) (Bool ⊕ Fin (m + m)) F := fun N ↦
          Matrix.reindex (sympSplitEquiv m) (sympSplitEquiv m)
            (((g⁻¹ : GLSymplecticFin (m + 1) F).1.1 : _root_.Matrix _ _ F) * N.1 * g.1.1)
        have hconj_spec : ∀ (N : SpNilp), N.1 *ᵥ p.rep = 0 →
            let B := conjReindex N
            (∀ x, B x (Sum.inl false) = 0) ∧
            (∀ y, B (Sum.inl true) y = 0) ∧
            (∀ k : Fin (m + m),
              B (Sum.inr k) (Sum.inl true) =
                (JFin m F *ᵥ fun j ↦ B (Sum.inl false) (Sum.inr j)) k) ∧
            (B.toBlocks₂₂ᵀ * JFin m F + JFin m F * B.toBlocks₂₂ = 0) ∧
            IsNilpotent B.toBlocks₂₂ := by
          intro N hNp B
          set M := ((g⁻¹ : GLSymplecticFin (m + 1) F).1.1 : _root_.Matrix _ _ F) * N.1 * g.1.1
          have hM_lie : Mᵀ * JFin (m + 1) F + JFin (m + 1) F * M = 0 := by
            have hA : ((g⁻¹ : GLSymplecticFin (m + 1) F).1.1 : _root_.Matrix _ _ F)ᵀ *
                JFin (m + 1) F = JFin (m + 1) F * g.1.1 := by
              calc ((g⁻¹ : GLSymplecticFin (m + 1) F).1.1 : _root_.Matrix _ _ F)ᵀ *
                    JFin (m + 1) F
                  = (((g⁻¹ : GLSymplecticFin (m + 1) F).1.1 : _root_.Matrix _ _ F)ᵀ *
                      JFin (m + 1) F * (g⁻¹ : GLSymplecticFin (m + 1) F).1.1) * g.1.1 := by
                    simp only [Matrix.mul_assoc, hgg', Matrix.mul_one]
                _ = JFin (m + 1) F * g.1.1 := by rw [hginv_symp]
            have hB : JFin (m + 1) F *
                ((g⁻¹ : GLSymplecticFin (m + 1) F).1.1 : _root_.Matrix _ _ F) =
                g.1.1ᵀ * JFin (m + 1) F := by
              calc JFin (m + 1) F *
                    ((g⁻¹ : GLSymplecticFin (m + 1) F).1.1 : _root_.Matrix _ _ F)
                  = (g.1.1ᵀ * JFin (m + 1) F * g.1.1) *
                      ((g⁻¹ : GLSymplecticFin (m + 1) F).1.1 : _root_.Matrix _ _ F) := by
                    rw [hg_symp]
                _ = g.1.1ᵀ * JFin (m + 1) F := by
                    simp only [Matrix.mul_assoc, hgg, Matrix.mul_one]
            calc Mᵀ * JFin (m + 1) F + JFin (m + 1) F * M
                = g.1.1ᵀ * N.1ᵀ *
                    (((g⁻¹ : GLSymplecticFin (m + 1) F).1.1 : _root_.Matrix _ _ F)ᵀ *
                      JFin (m + 1) F) +
                  (JFin (m + 1) F *
                    ((g⁻¹ : GLSymplecticFin (m + 1) F).1.1 : _root_.Matrix _ _ F)) *
                    N.1 * g.1.1 := by
                  dsimp only [M]
                  simp only [Matrix.transpose_mul, Matrix.mul_assoc]
              _ = g.1.1ᵀ * (N.1ᵀ * JFin (m + 1) F + JFin (m + 1) F * N.1) * g.1.1 := by
                  rw [hA, hB]
                  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
              _ = 0 := by rw [N.2.1, Matrix.mul_zero, Matrix.zero_mul]
          have hB_lie : Bᵀ * Matrix.fromBlocks (JBool F) 0 0 (JFin m F) +
              Matrix.fromBlocks (JBool F) 0 0 (JFin m F) * B = 0 := by
            have hre := congrArg (Matrix.reindex (sympSplitEquiv m) (sympSplitEquiv m)) hM_lie
            have hre_add : ∀ X Y : _root_.Matrix (Fin ((m + 1) + (m + 1)))
                (Fin ((m + 1) + (m + 1))) F,
                Matrix.reindex (sympSplitEquiv m) (sympSplitEquiv m) (X + Y) =
                  Matrix.reindex (sympSplitEquiv m) (sympSplitEquiv m) X +
                    Matrix.reindex (sympSplitEquiv m) (sympSplitEquiv m) Y := fun _ _ ↦ rfl
            have hre_mul : ∀ X Y : _root_.Matrix (Fin ((m + 1) + (m + 1)))
                (Fin ((m + 1) + (m + 1))) F,
                Matrix.reindex (sympSplitEquiv m) (sympSplitEquiv m) (X * Y) =
                  Matrix.reindex (sympSplitEquiv m) (sympSplitEquiv m) X *
                    Matrix.reindex (sympSplitEquiv m) (sympSplitEquiv m) Y := fun _ _ ↦ by
              simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
            have hre_T : Matrix.reindex (sympSplitEquiv m) (sympSplitEquiv m) Mᵀ = Bᵀ := by
              ext i j; rfl
            rw [hre_add, hre_mul, hre_mul, hre_T, reindex_sympSplitEquiv_JFin] at hre
            exact hre
          have hcol : ∀ x, B x (Sum.inl false) = 0 := by
            have hMe0 : M *ᵥ e0 = 0 := by
              dsimp only [M]
              rw [← mulVec_mulVec, ← mulVec_mulVec, hg, hNp, mulVec_zero]
            intro x
            have hx := congrFun hMe0 ((sympSplitEquiv m).symm x)
            have h1 : (M *ᵥ e0) ((sympSplitEquiv m).symm x) =
                M ((sympSplitEquiv m).symm x) ((0 : Fin (m + 1)).addNat (m + 1)) := by
              simp [e0, mulVec, dotProduct, Pi.single_apply]
            rw [h1] at hx
            exact hx
          have hrow : ∀ y, B (Sum.inl true) y = 0 := by
            intro y
            have he := congrFun (congrFun hB_lie (Sum.inl false)) y
            simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
              Fintype.sum_sum_type, Matrix.zero_apply] at he
            have h1 : (∑ b : Bool, B (Sum.inl b) (Sum.inl false) *
                Matrix.fromBlocks (JBool F) 0 0 (JFin m F) (Sum.inl b) y) = 0 := by
              refine Finset.sum_eq_zero fun b _ ↦ ?_
              rw [hcol, zero_mul]
            have h2 : (∑ k : Fin (m + m), B (Sum.inr k) (Sum.inl false) *
                Matrix.fromBlocks (JBool F) 0 0 (JFin m F) (Sum.inr k) y) = 0 := by
              refine Finset.sum_eq_zero fun k _ ↦ ?_
              rw [hcol, zero_mul]
            have h3 : (∑ k : Fin (m + m), Matrix.fromBlocks (JBool F) 0 0 (JFin m F)
                (Sum.inl false) (Sum.inr k) * B (Sum.inr k) y) = 0 := by
              simp
            have h4 : (∑ b : Bool, Matrix.fromBlocks (JBool F) 0 0 (JFin m F)
                (Sum.inl false) (Sum.inl b) * B (Sum.inl b) y) = B (Sum.inl true) y := by
              simp [JBool]
            rw [h1, h2, h3, h4] at he
            simpa using he
          have hrel : ∀ k : Fin (m + m),
              B (Sum.inr k) (Sum.inl true) =
                (JFin m F *ᵥ fun j ↦ B (Sum.inl false) (Sum.inr j)) k := by
            -- Look at entry `(Sum.inr i, Sum.inl true)` of `hB_lie` and multiply by `-JFin m F`!
            have hJeq : ∀ i : Fin (m + m),
                (JFin m F *ᵥ fun k ↦ B (Sum.inr k) (Sum.inl true)) i =
                  -B (Sum.inl false) (Sum.inr i) := by
              intro i
              have he := congrFun (congrFun hB_lie (Sum.inr i)) (Sum.inl true)
              simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
                Fintype.sum_sum_type, Matrix.zero_apply] at he
              have h1 : (∑ b : Bool, B (Sum.inl b) (Sum.inr i) *
                  Matrix.fromBlocks (JBool F) 0 0 (JFin m F) (Sum.inl b) (Sum.inl true)) =
                  B (Sum.inl false) (Sum.inr i) := by
                simp [JBool]
              have h2 : (∑ k : Fin (m + m), B (Sum.inr k) (Sum.inr i) *
                  Matrix.fromBlocks (JBool F) 0 0 (JFin m F) (Sum.inr k) (Sum.inl true)) = 0 := by
                simp
              have h3 : (∑ b : Bool, Matrix.fromBlocks (JBool F) 0 0 (JFin m F)
                  (Sum.inr i) (Sum.inl b) * B (Sum.inl b) (Sum.inl true)) = 0 := by
                simp
              rw [h1, h2, h3] at he
              simp only [Matrix.fromBlocks_apply₂₂, add_zero, zero_add] at he
              change B (Sum.inl false) (Sum.inr i) +
                (JFin m F *ᵥ fun k ↦ B (Sum.inr k) (Sum.inl true)) i = 0 at he
              exact eq_neg_of_add_eq_zero_right he
            intro k
            have hvec : JFin m F *ᵥ (fun j ↦ B (Sum.inr j) (Sum.inl true)) =
                -(fun i ↦ B (Sum.inl false) (Sum.inr i)) := funext hJeq
            have hJJ : JFin m F * (-JFin m F) = 1 := by
              rw [Matrix.mul_neg, JFin_eq_submatrix, Matrix.submatrix_mul_equiv, Matrix.J_squared]
              ext i j; simp [Matrix.one_apply]
            have hJJ' : (-JFin m F) * JFin m F = 1 := by
              rw [Matrix.neg_mul, ← Matrix.mul_neg]; exact hJJ
            have hinv := congrArg (fun v ↦ (-JFin m F) *ᵥ v) hvec
            rw [mulVec_mulVec, hJJ', one_mulVec, Matrix.neg_mulVec, mulVec_neg, neg_neg] at hinv
            exact congrFun hinv k
          have h22_lie : B.toBlocks₂₂ᵀ * JFin m F + JFin m F * B.toBlocks₂₂ = 0 := by
            ext i j
            have he := congrFun (congrFun hB_lie (Sum.inr i)) (Sum.inr j)
            simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
              Fintype.sum_sum_type, Matrix.zero_apply, Matrix.fromBlocks_apply₁₂,
              Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, mul_zero, zero_mul,
              Finset.sum_const_zero, zero_add] at he
            exact he
          have h22_nilp : IsNilpotent B.toBlocks₂₂ := by
            have hB_nilp : IsNilpotent B := by
              obtain ⟨k, hk⟩ := N.2.2
              have hM_pow : ∀ l : ℕ, M ^ l =
                  ((g⁻¹ : GLSymplecticFin (m + 1) F).1.1 : _root_.Matrix _ _ F) * N.1 ^ l *
                    g.1.1 := by
                intro l
                induction l with
                | zero => simp [pow_zero]
                | succ l ihl =>
                  rw [pow_succ, pow_succ, ihl]
                  dsimp only [M]
                  calc (((g⁻¹ : GLSymplecticFin (m + 1) F).1.1 : _root_.Matrix _ _ F) *
                        N.1 ^ l * g.1.1) *
                        (((g⁻¹ : GLSymplecticFin (m + 1) F).1.1 : _root_.Matrix _ _ F) *
                          N.1 * g.1.1)
                      = ((g⁻¹ : GLSymplecticFin (m + 1) F).1.1 : _root_.Matrix _ _ F) *
                          N.1 ^ l * (g.1.1 *
                            ((g⁻¹ : GLSymplecticFin (m + 1) F).1.1 : _root_.Matrix _ _ F)) *
                          N.1 * g.1.1 := by simp only [Matrix.mul_assoc]
                    _ = ((g⁻¹ : GLSymplecticFin (m + 1) F).1.1 : _root_.Matrix _ _ F) *
                          (N.1 ^ l * N.1) * g.1.1 := by
                        rw [hgg, Matrix.mul_one]; simp only [Matrix.mul_assoc]
              have hB_pow : ∀ l : ℕ, B ^ l =
                  Matrix.reindex (sympSplitEquiv m) (sympSplitEquiv m) (M ^ l) := by
                intro l
                induction l with
                | zero => ext i j; simp [Matrix.one_apply]
                | succ l ihl =>
                  rw [pow_succ, pow_succ, ihl]
                  change Matrix.reindex (sympSplitEquiv m) (sympSplitEquiv m) (M ^ l) *
                    Matrix.reindex (sympSplitEquiv m) (sympSplitEquiv m) M =
                    Matrix.reindex (sympSplitEquiv m) (sympSplitEquiv m) (M ^ l * M)
                  simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
              refine ⟨k, ?_⟩
              rw [hB_pow k, hM_pow k, hk, Matrix.mul_zero, Matrix.zero_mul]
              ext _ _; simp
            have hpow22 : ∀ l : ℕ, (B ^ l).toBlocks₂₂ = B.toBlocks₂₂ ^ l := by
              intro l
              induction l with
              | zero => ext i j; simp [Matrix.toBlocks₂₂, Matrix.one_apply]
              | succ l ihl =>
                ext i j
                rw [pow_succ, pow_succ, ← ihl]
                simp only [Matrix.toBlocks₂₂, Matrix.of_apply, Matrix.mul_apply,
                  Fintype.sum_sum_type]
                have hzero : (∑ b : Bool, (B ^ l) (Sum.inr i) (Sum.inl b) *
                    B (Sum.inl b) (Sum.inr j)) = 0 := by
                  have hpow_col : ∀ t : ℕ, ∀ x, (B ^ (t + 1)) x (Sum.inl false) = 0 := by
                    intro t x
                    rw [pow_succ, Matrix.mul_apply]
                    exact Finset.sum_eq_zero fun y _ ↦ by rw [hcol y, mul_zero]
                  cases l with
                  | zero =>
                    simp
                  | succ l' =>
                    simp [hpow_col l', hrow]
                rw [hzero, zero_add]
            obtain ⟨k, hk⟩ := hB_nilp
            refine ⟨k, ?_⟩
            rw [← hpow22 k, hk]
            ext _ _; simp [Matrix.toBlocks₂₂]
          exact ⟨hcol, hrow, hrel, h22_lie, h22_nilp⟩
        let φ : {N : SpNilp // N.1 *ᵥ p.rep = 0} →
            (F × (Fin (m + m) → F)) × SpNilp0 := fun ⟨N, hNp⟩ ↦
          let B := conjReindex N
          have hs := hconj_spec N hNp
          ((B (Sum.inl false) (Sum.inl true), fun j ↦ B (Sum.inl false) (Sum.inr j)),
            ⟨B.toBlocks₂₂, hs.2.2.2.1, hs.2.2.2.2⟩)
        have hφ_inj : Function.Injective φ := by
          rintro ⟨N₁, hN₁⟩ ⟨N₂, hN₂⟩ hEq
          have hs₁ := hconj_spec N₁ hN₁
          have hs₂ := hconj_spec N₂ hN₂
          have hft : conjReindex N₁ (Sum.inl false) (Sum.inl true) =
              conjReindex N₂ (Sum.inl false) (Sum.inl true) :=
            congrArg (Prod.fst ∘ Prod.fst) hEq
          have hvec : (fun j ↦ conjReindex N₁ (Sum.inl false) (Sum.inr j)) =
              (fun j ↦ conjReindex N₂ (Sum.inl false) (Sum.inr j)) :=
            congrArg (Prod.snd ∘ Prod.fst) hEq
          have h22 : (conjReindex N₁).toBlocks₂₂ = (conjReindex N₂).toBlocks₂₂ :=
            congrArg (Subtype.val ∘ Prod.snd) hEq
          have hBeq : conjReindex N₁ = conjReindex N₂ := by
            ext (b₁ | i₁) (b₂ | i₂)
            · cases b₁ <;> cases b₂
              · rw [hs₁.1, hs₂.1]
              · exact hft
              · rw [hs₁.2.1, hs₂.2.1]
              · rw [hs₁.2.1, hs₂.2.1]
            · cases b₁
              · exact congrFun hvec i₂
              · rw [hs₁.2.1, hs₂.2.1]
            · cases b₂
              · rw [hs₁.1, hs₂.1]
              · rw [hs₁.2.2.1 i₁, hs₂.2.2.1 i₁, hvec]
            · exact congrFun (congrFun h22 i₁) i₂
          have hMeq :
              ((g⁻¹ : GLSymplecticFin (m + 1) F).1.1 : _root_.Matrix _ _ F) * N₁.1 * g.1.1 =
              ((g⁻¹ : GLSymplecticFin (m + 1) F).1.1 : _root_.Matrix _ _ F) * N₂.1 * g.1.1 := by
            have := congrArg (Matrix.reindex (sympSplitEquiv m).symm (sympSplitEquiv m).symm) hBeq
            simpa [conjReindex] using this
          have hNeq : N₁.1 = N₂.1 := by
            have h1 := congrArg (fun X ↦ g.1.1 * X *
              ((g⁻¹ : GLSymplecticFin (m + 1) F).1.1 : _root_.Matrix _ _ F)) hMeq
            simp only [Matrix.mul_assoc, ← Matrix.mul_assoc g.1.1, hgg, Matrix.one_mul] at h1
            simpa only [Matrix.mul_assoc, hgg, Matrix.mul_one] using h1
          exact Subtype.ext (Subtype.ext hNeq)
        have hle := Fintype.card_le_of_injective φ hφ_inj
        rw [Fintype.card_subtype, Fintype.card_prod, Fintype.card_prod, Fintype.card_fun,
          Fintype.card_fin, ← pow_succ', ← Nat.card_eq_fintype_card (α := SpNilp0)] at hle
        rwa [show m + m + 1 = 2 * m + 1 by omega] at hle
      have hcover : (Finset.univ : Finset SpNilp) ⊆
          (Finset.univ : Finset (ℙ F (Fin ((m + 1) + (m + 1)) → F))).biUnion fun p ↦
            Finset.univ.filter fun N : SpNilp ↦ N.1 *ᵥ p.rep = 0 := by
        intro N _
        have hdim : (m + 1) + (m + 1) = (2 * m + 1) + 1 := by omega
        let eFin : Fin ((m + 1) + (m + 1)) ≃ Fin ((2 * m + 1) + 1) := finCongr hdim
        have hnilp' : IsNilpotent (Matrix.reindex eFin eFin N.1) := by
          obtain ⟨k, hk⟩ := N.2.2
          refine ⟨k, ?_⟩
          have hpow : ∀ l : ℕ, (Matrix.reindex eFin eFin N.1) ^ l =
              Matrix.reindex eFin eFin (N.1 ^ l) := by
            intro l
            induction l with
            | zero => ext i j; simp [Matrix.one_apply]
            | succ l ihl =>
              rw [pow_succ, pow_succ, ihl]
              simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
          rw [hpow k, hk]; ext _ _; simp
        obtain ⟨v', hv', hNv'⟩ := exists_nonzero_ker_of_isNilpotent hnilp'
        let v : Fin ((m + 1) + (m + 1)) → F := v' ∘ eFin
        have hv : v ≠ 0 := fun h0 ↦ hv' (funext fun j ↦ by
          have := congrFun h0 (eFin.symm j); simpa [v] using this)
        have hNv : N.1 *ᵥ v = 0 := by
          ext i
          have h0 := congrFun hNv' (eFin i)
          simp only [Matrix.reindex_apply, mulVec, dotProduct, Matrix.submatrix_apply,
            Pi.zero_apply] at h0 ⊢
          have hsum : (∑ x : Fin ((m + 1) + (m + 1)), N.1 i x * v x) =
              ∑ y : Fin ((2 * m + 1) + 1), N.1 (eFin.symm (eFin i)) (eFin.symm y) * v' y := by
            rw [← Equiv.sum_comp eFin.symm]
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            simp [v]
          rw [hsum, h0]
        let p := Projectivization.mk F v hv
        obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff F v p.rep hv p.rep_ne_zero).mp
          (Projectivization.mk_rep p).symm
        refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        have hrep : p.rep = (c⁻¹ : Fˣ) • v := by rw [← hc, inv_smul_smul]
        rw [hrep, Units.smul_def, mulVec_smul, hNv, smul_zero]
      rw [Nat.card_eq_fintype_card]
      calc Fintype.card SpNilp
          = (Finset.univ : Finset SpNilp).card := Finset.card_univ.symm
        _ ≤ ((Finset.univ : Finset (ℙ F (Fin ((m + 1) + (m + 1)) → F))).biUnion fun p ↦
              Finset.univ.filter fun N : SpNilp ↦ N.1 *ᵥ p.rep = 0).card :=
            Finset.card_le_card hcover
        _ ≤ ∑ p : ℙ F (Fin ((m + 1) + (m + 1)) → F),
              (Finset.univ.filter fun N : SpNilp ↦ N.1 *ᵥ p.rep = 0).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _p : ℙ F (Fin ((m + 1) + (m + 1)) → F), (q ^ (2 * m + 1) * Nat.card SpNilp0) :=
            Finset.sum_le_sum fun p _ ↦ hfib p
        _ = Nat.card (ℙ F (Fin ((m + 1) + (m + 1)) → F)) *
              (q ^ (2 * m + 1) * Nat.card SpNilp0) := by
            simp [Nat.card_eq_fintype_card]
    have hproj := card_sub_one_mul_natCard_projectivization (F := F)
      (V := Fin ((m + 1) + (m + 1)) → F)
    rw [Module.finrank_fin_fun] at hproj
    have hproj' : (q - 1) * Nat.card (ℙ F (Fin ((m + 1) + (m + 1)) → F)) = q ^ (2 * m + 2) - 1 := by
      have hexp : (m + 1) + (m + 1) = 2 * m + 2 := by omega
      exact hproj.trans (by rw [hexp])
    rw [SymplecticGroup.symplecticGroupOrder_succ]
    calc (q - 1) ^ (m + 1) * Nat.card SpNilp
        ≤ (q - 1) ^ (m + 1) *
            (Nat.card (ℙ F (Fin ((m + 1) + (m + 1)) → F)) *
              (q ^ (2 * m + 1) * Nat.card SpNilp0)) :=
          Nat.mul_le_mul_left _ hstep
      _ = ((q - 1) * Nat.card (ℙ F (Fin ((m + 1) + (m + 1)) → F))) * q ^ (2 * m + 1) *
            ((q - 1) ^ m * Nat.card SpNilp0) := by
          rw [pow_succ]; ring
      _ = (q ^ (2 * m + 2) - 1) * q ^ (2 * m + 1) * ((q - 1) ^ m * Nat.card SpNilp0) := by
          rw [hproj']
      _ ≤ (q ^ (2 * m + 2) - 1) * q ^ (2 * m + 1) *
            SymplecticGroup.symplecticGroupOrder q m :=
          Nat.mul_le_mul_left _ ih

/-- **Nilpotent upper bound in $\mathfrak{sp}(2m, F)$**: for every finite field $F$ and
$m \in \mathbb{N}$,
$$(|F| - 1)^m \cdot \#\{N \in \mathfrak{sp}(2m, F) \mid N\text{ nilpotent}\} \le
\#\mathrm{Sp}(2m, F).$$ -/
theorem card_sub_one_pow_mul_natCard_symplectic_nilpotent_le {F : Type*} [Field F] [Fintype F]
    (m : ℕ) :
    (Fintype.card F - 1) ^ m *
        Nat.card {N : _root_.Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) F //
          Nᵀ * _root_.Matrix.J (Fin m) F + _root_.Matrix.J (Fin m) F * N = 0 ∧ IsNilpotent N} ≤
      Nat.card ↥(_root_.Matrix.symplecticGroup (Fin m) F) := by
  let e : {N : _root_.Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) F //
      Nᵀ * _root_.Matrix.J (Fin m) F + _root_.Matrix.J (Fin m) F * N = 0 ∧ IsNilpotent N} ≃
    {N : _root_.Matrix (Fin (m + m)) (Fin (m + m)) F //
      Nᵀ * JFin m F + JFin m F * N = 0 ∧ IsNilpotent N} :=
    { toFun := fun ⟨N, hlie, hnilp⟩ ↦
        ⟨Matrix.reindex finSumFinEquiv finSumFinEquiv N,
          by
            have hre := congrArg (Matrix.reindex finSumFinEquiv finSumFinEquiv) hlie
            have hJ : Matrix.reindex finSumFinEquiv finSumFinEquiv (_root_.Matrix.J (Fin m) F) =
                JFin m F := by rw [JFin_eq_submatrix]; rfl
            have hmul : ∀ X Y : _root_.Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) F,
                Matrix.reindex finSumFinEquiv finSumFinEquiv (X * Y) =
                  Matrix.reindex finSumFinEquiv finSumFinEquiv X *
                    Matrix.reindex finSumFinEquiv finSumFinEquiv Y := fun _ _ ↦ by
              simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
            have hT : Matrix.reindex finSumFinEquiv finSumFinEquiv Nᵀ =
                (Matrix.reindex finSumFinEquiv finSumFinEquiv N)ᵀ := by ext i j; rfl
            change Matrix.reindex finSumFinEquiv finSumFinEquiv (Nᵀ * _root_.Matrix.J (Fin m) F) +
              Matrix.reindex finSumFinEquiv finSumFinEquiv (_root_.Matrix.J (Fin m) F * N) =
              Matrix.reindex finSumFinEquiv finSumFinEquiv 0 at hre
            rw [hmul, hmul, hT, hJ] at hre
            simpa using hre,
          by
            obtain ⟨k, hk⟩ := hnilp
            refine ⟨k, ?_⟩
            have hpow : ∀ l : ℕ, (Matrix.reindex finSumFinEquiv finSumFinEquiv N) ^ l =
                Matrix.reindex finSumFinEquiv finSumFinEquiv (N ^ l) := by
              intro l
              induction l with
              | zero => ext i j; simp [Matrix.one_apply]
              | succ l ihl =>
                rw [pow_succ, pow_succ, ihl]
                simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
            rw [hpow k, hk]; ext _ _; simp⟩
      invFun := fun ⟨M, hlie, hnilp⟩ ↦
        ⟨Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm M,
          by
            have hre := congrArg (Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm) hlie
            have hJ : Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm (JFin m F) =
                _root_.Matrix.J (Fin m) F := by
              rw [JFin_eq_submatrix]; ext i j; simp
            have hmul : ∀ X Y : _root_.Matrix (Fin (m + m)) (Fin (m + m)) F,
                Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm (X * Y) =
                  Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm X *
                    Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm Y := fun _ _ ↦ by
              simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
            have hT : Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm Mᵀ =
                (Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm M)ᵀ := by ext i j; rfl
            change Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm (Mᵀ * JFin m F) +
              Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm (JFin m F * M) =
              Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm 0 at hre
            rw [hmul, hmul, hT, hJ] at hre
            simpa using hre,
          by
            obtain ⟨k, hk⟩ := hnilp
            refine ⟨k, ?_⟩
            have hpow : ∀ l : ℕ, (Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm M) ^ l =
                Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm (M ^ l) := by
              intro l
              induction l with
              | zero => ext i j; simp [Matrix.one_apply]
              | succ l ihl =>
                rw [pow_succ, pow_succ, ihl]
                simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
            rw [hpow k, hk]; ext _ _; simp⟩
      left_inv := fun ⟨N, _⟩ ↦ Subtype.ext (by ext i j; simp)
      right_inv := fun ⟨M, _⟩ ↦ Subtype.ext (by ext i j; simp) }
  rw [Nat.card_congr e, SymplecticGroup.natCard_eq]
  exact card_sub_one_pow_mul_natCard_spFin_nilpotent_le m

/-- **Unipotent upper bound in $\mathrm{Sp}(2m, F)$**: in odd characteristic (`(2 : F) ≠ 0`),
$$(|F| - 1)^m \cdot \#\{U \in \mathrm{Sp}(2m, F) \mid U - I\text{ nilpotent}\} \le
\#\mathrm{Sp}(2m, F).$$ -/
theorem card_sub_one_pow_mul_natCard_symplectic_unipotent_le {F : Type*} [Field F] [Fintype F]
    (h2 : (2 : F) ≠ 0) (m : ℕ) :
    (Fintype.card F - 1) ^ m *
        Nat.card {U : _root_.Matrix.symplecticGroup (Fin m) F // IsNilpotent (U.1 - 1)} ≤
      Nat.card ↥(_root_.Matrix.symplecticGroup (Fin m) F) := by
  rw [Nat.card_congr (symplecticUnipotentEquivNilpotent h2 m)]
  exact card_sub_one_pow_mul_natCard_symplectic_nilpotent_le m

end SymplecticNilpotent

end PaperLib.Matrix
