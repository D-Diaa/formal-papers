module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.Tactic

@[expose] public section

noncomputable section

namespace PaperLib.NumberTheory.Cyclotomic.Catalan.StickelbergerAnnihilation

/-!
# Stickelberger Ideal, Mihăilescu Ideal, and Cyclotomic Power Annihilation

This module develops the Stickelberger element, Stickelberger ideal, and the minus part
(Mihăilescu ideal) in the integral group ring `ℤ[(ZMod p)ˣ]` for an odd prime `p`, together with:

1. Basic structural properties of the Stickelberger element `θ_p ∈ ℚ[(ZMod p)ˣ]`, the integral
   Stickelberger generators `θ_c`, the Stickelberger ideal `S_p`, and its minus part `I_p⁻`.
2. The Galois group-ring action on a cyclotomic field `ℚ(ζ_p)` and Mihăilescu's theorem that
   every minus Stickelberger element annihilating `(x - ζ_p)` up to units yields a `q`-th power
   in `ℚ(ζ_p)` of unit complex absolute value at every complex embedding.
3. The explicit `ℤ`-basis and rank `(p - 1) / 2` of the minus part `R⁻`, pigeonhole existence
   of nontrivial low-weight elements in the Mihăilescu ideal, and the resulting inequality
   `p < 4 q^2`.
-/

open scoped BigOperators

/-! ### Part 1: Group Ring, Stickelberger Element, and Stickelberger Ideal -/

/-- The integral group ring `ℤ[(ZMod p)ˣ]` modeling `ℤ[Gal(ℚ(ζ_p)/ℚ)]`. -/
abbrev ZGroupRing (p : ℕ) := MonoidAlgebra ℤ (ZMod p)ˣ

/-- The rational group ring `ℚ[(ZMod p)ˣ]` modeling `ℚ[Gal(ℚ(ζ_p)/ℚ)]`. -/
abbrev QGroupRing (p : ℕ) := MonoidAlgebra ℚ (ZMod p)ˣ

/-- The basis element `σ_a ∈ ℤ[(ZMod p)ˣ]` corresponding to `a ∈ (ZMod p)ˣ`. -/
def sigma (p : ℕ) (a : (ZMod p)ˣ) : ZGroupRing p := MonoidAlgebra.single a 1

/-- The basis element `σ_a ∈ ℚ[(ZMod p)ˣ]` corresponding to `a ∈ (ZMod p)ˣ`. -/
def sigmaQ (p : ℕ) (a : (ZMod p)ˣ) : QGroupRing p := MonoidAlgebra.single a 1

/-- The complex conjugation element `ι = σ_{-1} ∈ ℤ[(ZMod p)ˣ]`. -/
def conjElem (p : ℕ) : ZGroupRing p := sigma p (-1)

/-- The complex conjugation element `ι = σ_{-1} ∈ ℚ[(ZMod p)ˣ]`. -/
def conjElemQ (p : ℕ) : QGroupRing p := sigmaQ p (-1)

/-- The norm element `N_p = ∑_{a ∈ (ZMod p)ˣ} σ_a ∈ ℤ[(ZMod p)ˣ]`. -/
def normElem (p : ℕ) [NeZero p] : ZGroupRing p := ∑ a : (ZMod p)ˣ, sigma p a

/-- The norm element `N_p = ∑_{a ∈ (ZMod p)ˣ} σ_a ∈ ℚ[(ZMod p)ˣ]`. -/
def normElemQ (p : ℕ) [NeZero p] : QGroupRing p := ∑ a : (ZMod p)ˣ, sigmaQ p a

/-- The canonical ring embedding `ℤ[(ZMod p)ˣ] →+* ℚ[(ZMod p)ˣ]`. -/
def intToQ (p : ℕ) : ZGroupRing p →+* QGroupRing p :=
  (MonoidAlgebra.lift ℤ (QGroupRing p) (ZMod p)ˣ (MonoidAlgebra.of ℚ (ZMod p)ˣ)).toRingHom

/-- The augmentation homomorphism `ε : ℤ[(ZMod p)ˣ] →+* ℤ`. -/
def aug (p : ℕ) : ZGroupRing p →+* ℤ :=
  (MonoidAlgebra.lift ℤ ℤ (ZMod p)ˣ (1 : (ZMod p)ˣ →* ℤ)).toRingHom

/-- The `ℓ¹`-weight `∑_a |α(a)|` of an element `α ∈ ℤ[(ZMod p)ˣ]`. -/
def l1Weight (p : ℕ) [NeZero p] (α : ZGroupRing p) : ℕ :=
  ∑ a : (ZMod p)ˣ, (α.coeff a).natAbs

/-- The Stickelberger element `θ_p = (1/p) ∑_{a ∈ (ZMod p)ˣ} val(a) · σ_a⁻¹ ∈ ℚ[(ZMod p)ˣ]`. -/
def stickelbergerElem (p : ℕ) [NeZero p] : QGroupRing p :=
  ∑ a : (ZMod p)ˣ, MonoidAlgebra.single a⁻¹ (((a : ZMod p).val : ℚ) / p)

/-- The integral Stickelberger generator `θ_c = ∑_a ⌊val(c) · val(a) / p⌋ · σ_a⁻¹`. -/
def stickelbergerGen (p : ℕ) [NeZero p] (c : (ZMod p)ˣ) : ZGroupRing p :=
  ∑ a : (ZMod p)ˣ, MonoidAlgebra.single a⁻¹ ((((c : ZMod p).val * (a : ZMod p).val) / p : ℕ) : ℤ)

@[simp]
lemma sigma_mul (p : ℕ) (a b : (ZMod p)ˣ) :
    sigma p a * sigma p b = sigma p (a * b) := by
  simp [sigma, MonoidAlgebra.single_mul_single]

@[simp]
lemma sigma_one (p : ℕ) : sigma p 1 = 1 := rfl

@[simp]
lemma conjElem_sq (p : ℕ) : conjElem p * conjElem p = 1 := by
  simp [conjElem]

@[simp]
lemma intToQ_apply (p : ℕ) (α : ZGroupRing p) (a : (ZMod p)ˣ) :
    (intToQ p α).coeff a = (α.coeff a : ℚ) := by
  induction α using MonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single b r =>
    by_cases h : b = a <;> simp [intToQ, MonoidAlgebra.of_apply, h]

lemma intToQ_injective (p : ℕ) : Function.Injective (intToQ p) := by
  intro α β h
  ext a
  have ha := congr_arg (fun x => x.coeff a) h
  simp only [intToQ_apply] at ha
  exact Int.cast_injective ha

lemma aug_eq_sum (p : ℕ) [NeZero p] (α : ZGroupRing p) :
    aug p α = ∑ a : (ZMod p)ˣ, α.coeff a := by
  have hα : α = ∑ a : (ZMod p)ˣ, MonoidAlgebra.single a (α.coeff a) := by
    ext b
    simp [MonoidAlgebra.coeff_single]
  conv_lhs => rw [hα]
  simp [aug]

lemma sigma_mul_coeff (p : ℕ) (b : (ZMod p)ˣ) (α : ZGroupRing p) (a : (ZMod p)ˣ) :
    (sigma p b * α).coeff a = α.coeff (b⁻¹ * a) := by
  refine MonoidAlgebra.induction_linear α ?_ ?_ ?_
  · simp
  · intro f g hf hg
    simp [mul_add, hf, hg]
  · intro g r
    simp [sigma, MonoidAlgebra.single_mul_single, Finsupp.single_apply, eq_inv_mul_iff_mul_eq]

lemma conjElem_mul_coeff (p : ℕ) (α : ZGroupRing p) (a : (ZMod p)ˣ) :
    (conjElem p * α).coeff a = α.coeff (-a) := by
  simp [conjElem, sigma_mul_coeff]

lemma normElem_coeff (p : ℕ) [NeZero p] (a : (ZMod p)ˣ) :
    (normElem p).coeff a = 1 := by
  simp [normElem, sigma, MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single]

lemma normElemQ_coeff (p : ℕ) [NeZero p] (a : (ZMod p)ˣ) :
    (normElemQ p).coeff a = 1 := by
  simp [normElemQ, sigmaQ, MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single]

lemma mul_normElem (p : ℕ) [NeZero p] (α : ZGroupRing p) :
    α * normElem p = aug p α • normElem p := by
  have hσ : ∀ b : (ZMod p)ˣ, sigma p b * normElem p = normElem p := fun b => by
    ext a
    rw [sigma_mul_coeff, normElem_coeff, normElem_coeff]
  have hα : α = ∑ b : (ZMod p)ˣ, α.coeff b • sigma p b := by
    ext a
    simp [sigma]
  conv_lhs => rw [hα]
  rw [Finset.sum_mul, aug_eq_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [smul_mul_assoc, hσ]

lemma intToQ_normElem (p : ℕ) [NeZero p] :
    intToQ p (normElem p) = normElemQ p := by
  ext a
  simp [normElem_coeff, normElemQ_coeff]

lemma stickelbergerElem_coeff (p : ℕ) [NeZero p] (a : (ZMod p)ˣ) :
    (stickelbergerElem p).coeff a = ((a⁻¹ : (ZMod p)ˣ) : ZMod p).val / (p : ℚ) := by
  simp [stickelbergerElem, MonoidAlgebra.coeff_sum, Finsupp.single_apply, inv_eq_iff_eq_inv]

lemma stickelbergerGen_coeff (p : ℕ) [NeZero p] (c a : (ZMod p)ˣ) :
    (stickelbergerGen p c).coeff a =
      ((((c : ZMod p).val * ((a⁻¹ : (ZMod p)ˣ) : ZMod p).val) / p : ℕ) : ℤ) := by
  classical
  simp [stickelbergerGen, Finsupp.single_apply, inv_eq_iff_eq_inv]

lemma stickelbergerGen_coeff_nonneg (p : ℕ) [NeZero p] (c a : (ZMod p)ˣ) :
    0 ≤ (stickelbergerGen p c).coeff a := by
  rw [stickelbergerGen_coeff]
  exact Int.natCast_nonneg _

lemma val_add_val_neg_unit (p : ℕ) [Fact p.Prime] (a : (ZMod p)ˣ) :
    (a : ZMod p).val + ((-a : (ZMod p)ˣ) : ZMod p).val = p := by
  have hxlt : (a : ZMod p).val < p := ZMod.val_lt (a : ZMod p)
  have hylt : ((-a : (ZMod p)ˣ) : ZMod p).val < p := ZMod.val_lt ((-a : (ZMod p)ˣ) : ZMod p)
  have hx0 : 0 < (a : ZMod p).val := by
    by_contra h
    have h0 : (a : ZMod p).val = 0 := by omega
    have ha0 : (a : ZMod p) = 0 := by
      rw [← ZMod.natCast_zmod_val (a : ZMod p), h0, Nat.cast_zero]
    exact Units.ne_zero a ha0
  have hdvd : p ∣ (a : ZMod p).val + ((-a : (ZMod p)ˣ) : ZMod p).val := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
      Units.val_neg, add_neg_cancel]
  rcases hdvd with ⟨k, hk⟩
  rcases k with _ | _ | k
  · omega
  · omega
  · nlinarith

/-- Fundamental symmetry of the Stickelberger element: `(1 + ι) θ_p = N_p`. -/
theorem one_add_conjElemQ_mul_stickelbergerElem (p : ℕ) [Fact p.Prime] :
    (1 + conjElemQ p) * stickelbergerElem p = normElemQ p := by
  have hp : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hconj : conjElemQ p * stickelbergerElem p =
      ∑ a : (ZMod p)ˣ, MonoidAlgebra.single a⁻¹ ((((-a : (ZMod p)ˣ) : ZMod p).val : ℚ) / p) := by
    rw [conjElemQ, sigmaQ, stickelbergerElem, Finset.mul_sum]
    simp only [MonoidAlgebra.single_mul_single, one_mul]
    exact Fintype.sum_equiv (Equiv.neg (ZMod p)ˣ) _ _ (fun a => by
      simp only [Equiv.neg_apply, neg_neg, neg_one_mul, neg_inv])
  rw [add_mul, one_mul, hconj, stickelbergerElem, ← Finset.sum_add_distrib, normElemQ]
  have hsum : ∑ a : (ZMod p)ˣ,
      (MonoidAlgebra.single a⁻¹ (((a : ZMod p).val : ℚ) / p) +
        MonoidAlgebra.single a⁻¹ ((((-a : (ZMod p)ˣ) : ZMod p).val : ℚ) / p)) =
      ∑ a : (ZMod p)ˣ, MonoidAlgebra.single a⁻¹ (1 : ℚ) := by
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [← MonoidAlgebra.single_add, ← add_div, ← Nat.cast_add, val_add_val_neg_unit p a,
      div_self hp]
  rw [hsum]
  exact Fintype.sum_equiv (Equiv.inv (ZMod p)ˣ) _ _ (fun a => rfl)

/-- Integral relation for Stickelberger generators: `θ_c = (val(c) - σ_c) θ_p` in `ℚ[(ZMod p)ˣ]`. -/
theorem stickelbergerGen_mul_eq (p : ℕ) [Fact p.Prime] (c : (ZMod p)ˣ) :
    intToQ p (stickelbergerGen p c) =
      intToQ p ((((c : ZMod p).val : ℤ) • (1 : ZGroupRing p)) - sigma p c) *
        stickelbergerElem p := by
  have hsig : intToQ p (sigma p c) = sigmaQ p c := by
    simp [intToQ, sigma, sigmaQ, MonoidAlgebra.of_apply]
  rw [map_sub, map_zsmul, map_one, hsig, sub_mul, smul_mul_assoc, one_mul]
  ext a
  have hmul : (sigmaQ p c * stickelbergerElem p).coeff a =
      (((c * a⁻¹ : (ZMod p)ˣ) : ZMod p).val : ℚ) / p := by
    rw [sigmaQ, MonoidAlgebra.coeff_single_mul_apply, one_mul, stickelbergerElem_coeff]
    have hinv : (c⁻¹ * a)⁻¹ = c * a⁻¹ := by
      rw [mul_inv, inv_inv, mul_comm]
    rw [hinv]
  change (intToQ p (stickelbergerGen p c)).coeff a =
    ((c : ZMod p).val : ℤ) • (stickelbergerElem p).coeff a -
      (sigmaQ p c * stickelbergerElem p).coeff a
  rw [intToQ_apply, stickelbergerGen_coeff, stickelbergerElem_coeff, hmul]
  have hp : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hdiv : ((c : ZMod p).val * ((a⁻¹ : (ZMod p)ˣ) : ZMod p).val / p) * p +
      ((c * a⁻¹ : (ZMod p)ˣ) : ZMod p).val =
      (c : ZMod p).val * ((a⁻¹ : (ZMod p)ˣ) : ZMod p).val := by
    rw [Units.val_mul, ZMod.val_mul, mul_comm _ p, Nat.div_add_mod]
  have hdivQ : ((((c : ZMod p).val * ((a⁻¹ : (ZMod p)ˣ) : ZMod p).val / p : ℕ) : ℚ)) * p +
      (((c * a⁻¹ : (ZMod p)ˣ) : ZMod p).val : ℚ) =
      ((c : ZMod p).val : ℚ) * (((a⁻¹ : (ZMod p)ˣ) : ZMod p).val : ℚ) := by
    exact_mod_cast hdiv
  simp only [zsmul_eq_mul, Int.cast_natCast]
  field_simp [hp]
  linarith

/-- The Stickelberger ideal `S_p = ℤ[(ZMod p)ˣ] ∩ ℤ[(ZMod p)ˣ] · θ_p`. -/
def stickelbergerIdeal (p : ℕ) [NeZero p] : Ideal (ZGroupRing p) where
  carrier := {α | ∃ β : ZGroupRing p, intToQ p α = intToQ p β * stickelbergerElem p}
  add_mem' := by
    rintro α₁ α₂ ⟨β₁, h₁⟩ ⟨β₂, h₂⟩
    exact ⟨β₁ + β₂, by rw [map_add, map_add, add_mul, h₁, h₂]⟩
  zero_mem' := ⟨0, by simp⟩
  smul_mem' := by
    rintro γ α ⟨β, h⟩
    exact ⟨γ * β, by simp [smul_eq_mul, map_mul, h, mul_assoc]⟩

lemma stickelbergerGen_mem_stickelbergerIdeal (p : ℕ) [Fact p.Prime] (c : (ZMod p)ˣ) :
    stickelbergerGen p c ∈ stickelbergerIdeal p :=
  ⟨(((c : ZMod p).val : ℤ) • (1 : ZGroupRing p)) - sigma p c, stickelbergerGen_mul_eq p c⟩

lemma normElem_mem_stickelbergerIdeal (p : ℕ) [Fact p.Prime] :
    normElem p ∈ stickelbergerIdeal p := by
  refine ⟨1 + conjElem p, ?_⟩
  rw [intToQ_normElem, ← one_add_conjElemQ_mul_stickelbergerElem, map_add, map_one]
  congr 2
  simp [intToQ, conjElem, conjElemQ, sigma, sigmaQ, MonoidAlgebra.of_apply]

/-- Every element `α ∈ S_p` satisfies `(1 + ι) α = m · N_p` for an integer `m`. -/
theorem one_add_conjElem_mul_mem_stickelbergerIdeal (p : ℕ) [Fact p.Prime] (α : ZGroupRing p)
    (hα : α ∈ stickelbergerIdeal p) :
    ∃ m : ℤ, (1 + conjElem p) * α = m • normElem p := by
  rcases hα with ⟨β, hβ⟩
  refine ⟨aug p β, intToQ_injective p ?_⟩
  have hconj : intToQ p (conjElem p) = conjElemQ p := by
    simp [intToQ, conjElem, conjElemQ, sigma, sigmaQ, MonoidAlgebra.of_apply]
  calc
    intToQ p ((1 + conjElem p) * α)
        = (1 + conjElemQ p) * (intToQ p β * stickelbergerElem p) := by
          rw [map_mul, map_add, map_one, hconj, hβ]
    _ = intToQ p β * ((1 + conjElemQ p) * stickelbergerElem p) := by
          rw [mul_left_comm]
    _ = intToQ p β * normElemQ p := by
          rw [one_add_conjElemQ_mul_stickelbergerElem]
    _ = intToQ p β * intToQ p (normElem p) := by
          rw [intToQ_normElem]
    _ = intToQ p (β * normElem p) := by
          rw [← map_mul]
    _ = intToQ p (aug p β • normElem p) := by
          rw [mul_normElem]

/-- The minus ideal `R⁻ = {α ∈ ℤ[(ZMod p)ˣ] | (1 + ι) α = 0}` of the group ring. -/
def minusPart (p : ℕ) : Ideal (ZGroupRing p) where
  carrier := {α | (1 + conjElem p) * α = 0}
  add_mem' := by
    intro α₁ α₂ h₁ h₂
    change (1 + conjElem p) * (α₁ + α₂) = 0
    rw [mul_add, h₁, h₂, add_zero]
  zero_mem' := by change (1 + conjElem p) * 0 = 0; simp
  smul_mem' := by
    intro γ α h
    change (1 + conjElem p) * (γ * α) = 0
    rw [mul_left_comm, h, mul_zero]

lemma mem_minusPart_iff (p : ℕ) (α : ZGroupRing p) :
    α ∈ minusPart p ↔ ∀ a : (ZMod p)ˣ, α.coeff (-a) = -α.coeff a := by
  change (1 + conjElem p) * α = 0 ↔ _
  constructor
  · intro h a
    have ha := congr_arg (fun x : ZGroupRing p => x.coeff a) h
    simp [add_mul, conjElem_mul_coeff] at ha
    omega
  · intro h
    ext a
    simp [add_mul, conjElem_mul_coeff, h a]

lemma one_sub_conjElem_mul_mem_minusPart (p : ℕ) (α : ZGroupRing p) :
    (1 - conjElem p) * α ∈ minusPart p := by
  change (1 + conjElem p) * ((1 - conjElem p) * α) = 0
  rw [← mul_assoc]
  have h : (1 + conjElem p) * (1 - conjElem p) = 0 := by
    rw [mul_sub, mul_one, add_mul, one_mul, conjElem_sq]
    abel
  rw [h, zero_mul]

/-- The minus part of the Stickelberger ideal (Mihăilescu ideal) `I_p⁻ = S_p ∩ R⁻`. -/
def minusStickelbergerIdeal (p : ℕ) [NeZero p] : Ideal (ZGroupRing p) :=
  stickelbergerIdeal p ⊓ minusPart p

/-- Characterization of `I_p⁻`: `α ∈ I_p⁻` iff `α = β θ_p` with `ε(β) = 0`. -/
theorem mem_minusStickelbergerIdeal_iff_exists_aug_zero (p : ℕ) [Fact p.Prime] (α : ZGroupRing p) :
    α ∈ minusStickelbergerIdeal p ↔
      ∃ β : ZGroupRing p, aug p β = 0 ∧ intToQ p α = intToQ p β * stickelbergerElem p := by
  have hconj : intToQ p (conjElem p) = conjElemQ p := by
    simp [intToQ, conjElem, conjElemQ, sigma, sigmaQ, MonoidAlgebra.of_apply]
  have hkey : ∀ β : ZGroupRing p,
      intToQ p α = intToQ p β * stickelbergerElem p →
      (1 + conjElem p) * α = aug p β • normElem p := by
    intro β hβ
    apply intToQ_injective p
    rw [map_mul, map_add, map_one, hconj, hβ, mul_left_comm,
      one_add_conjElemQ_mul_stickelbergerElem, ← intToQ_normElem, ← map_mul, mul_normElem]
  constructor
  · rintro ⟨⟨β, hβ⟩, hminus⟩
    refine ⟨β, ?_, hβ⟩
    have h0 : aug p β • normElem p = 0 := by
      rw [← hkey β hβ]
      exact hminus
    have h1 : aug p β * aug p (normElem p) = 0 := by
      simpa using congr_arg (aug p) h0
    have h2 : aug p (normElem p) ≠ 0 := by
      have : Nonempty (ZMod p)ˣ := ⟨1⟩
      rw [aug_eq_sum]
      simp [normElem_coeff, (Fact.out : p.Prime).ne_zero]
    exact (mul_eq_zero.mp h1).resolve_right h2
  · rintro ⟨β, haug, hβ⟩
    refine ⟨⟨β, hβ⟩, ?_⟩
    change (1 + conjElem p) * α = 0
    rw [hkey β hβ, haug, zero_smul]

lemma one_sub_conjElem_mul_stickelbergerGen_mem (p : ℕ) [Fact p.Prime] (c : (ZMod p)ˣ) :
    (1 - conjElem p) * stickelbergerGen p c ∈ minusStickelbergerIdeal p :=
  ⟨Ideal.mul_mem_left _ _ (stickelbergerGen_mem_stickelbergerIdeal p c),
    one_sub_conjElem_mul_mem_minusPart p _⟩

lemma aug_zero_mul_stickelbergerGen_mem_minusStickelbergerIdeal (p : ℕ) [Fact p.Prime]
    (β : ZGroupRing p) (hβ : aug p β = 0) (c : (ZMod p)ˣ) :
    β * stickelbergerGen p c ∈ minusStickelbergerIdeal p := by
  refine ⟨Ideal.mul_mem_left _ _ (stickelbergerGen_mem_stickelbergerIdeal p c), ?_⟩
  change (1 + conjElem p) * (β * stickelbergerGen p c) = 0
  obtain ⟨m, hm⟩ :=
    one_add_conjElem_mul_mem_stickelbergerIdeal p _ (stickelbergerGen_mem_stickelbergerIdeal p c)
  rw [mul_left_comm, hm, mul_smul_comm, mul_normElem, hβ, zero_smul, smul_zero]

/-- The annihilator ideal in `ℤ[(ZMod p)ˣ]` of any `ℤ[(ZMod p)ˣ]`-module (such as a class group). -/
def moduleAnnihilator (p : ℕ) (M : Type*) [AddCommGroup M] [Module (ZGroupRing p) M] :
    Ideal (ZGroupRing p) where
  carrier := {α | ∀ m : M, α • m = 0}
  add_mem' := by
    intro α₁ α₂ h₁ h₂ m
    change (α₁ + α₂) • m = 0
    rw [add_smul, h₁ m, h₂ m, add_zero]
  zero_mem' := by intro m; exact zero_smul _ m
  smul_mem' := by
    intro γ α h m
    change (γ * α) • m = 0
    rw [mul_smul, h m, smul_zero]

lemma minusStickelbergerIdeal_le_annihilator_of_stickelberger_le (p : ℕ) [NeZero p]
    (M : Type*) [AddCommGroup M] [Module (ZGroupRing p) M]
    (hS : stickelbergerIdeal p ≤ moduleAnnihilator p M) :
    minusStickelbergerIdeal p ≤ moduleAnnihilator p M :=
  le_trans inf_le_left hS

/-! ### Part 2: Galois Group-Ring Action and Mihăilescu's `q`-th Power Theorem -/

/-- The multiplicative action `x^θ = ∏_{a ∈ (ZMod p)ˣ} σ_a(x)^{θ(a)}` of `ℤ[(ZMod p)ˣ]` on `K`. -/
def galPow (p : ℕ) [NeZero p] {K : Type*} [Field K] [Algebra ℚ K]
    (σ : (ZMod p)ˣ →* (K ≃ₐ[ℚ] K)) (x : K) (θ : ZGroupRing p) : K :=
  ∏ a : (ZMod p)ˣ, (σ a x) ^ (θ.coeff a)

lemma galPow_zero (p : ℕ) [NeZero p] {K : Type*} [Field K] [Algebra ℚ K]
    (σ : (ZMod p)ˣ →* (K ≃ₐ[ℚ] K)) (x : K) :
    galPow p σ x 0 = 1 := by
  simp [galPow]

lemma galPow_single (p : ℕ) [NeZero p] {K : Type*} [Field K] [Algebra ℚ K]
    (σ : (ZMod p)ˣ →* (K ≃ₐ[ℚ] K)) (x : K) (a : (ZMod p)ˣ) :
    galPow p σ x (sigma p a) = σ a x := by
  simp only [galPow, sigma]
  rw [Finset.prod_eq_single a]
  · simp
  · intro b _ hba
    simp [hba]
  · simp

lemma galPow_one (p : ℕ) [NeZero p] {K : Type*} [Field K] [Algebra ℚ K]
    (σ : (ZMod p)ˣ →* (K ≃ₐ[ℚ] K)) (x : K) :
    galPow p σ x 1 = x := by
  simpa [sigma_one] using galPow_single p σ x 1

lemma galPow_ne_zero (p : ℕ) [NeZero p] {K : Type*} [Field K] [Algebra ℚ K]
    (σ : (ZMod p)ˣ →* (K ≃ₐ[ℚ] K)) (x : K) (hx : x ≠ 0) (θ : ZGroupRing p) :
    galPow p σ x θ ≠ 0 := by
  rw [galPow, Finset.prod_ne_zero_iff]
  intro a _
  exact zpow_ne_zero _ ((map_ne_zero_iff (σ a) (σ a).injective).mpr hx)

lemma galPow_add (p : ℕ) [NeZero p] {K : Type*} [Field K] [Algebra ℚ K]
    (σ : (ZMod p)ˣ →* (K ≃ₐ[ℚ] K)) (x : K) (hx : x ≠ 0) (θ₁ θ₂ : ZGroupRing p) :
    galPow p σ x (θ₁ + θ₂) = galPow p σ x θ₁ * galPow p σ x θ₂ := by
  simp only [galPow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  have hax : σ a x ≠ 0 := fun h => hx ((σ a).injective (by simpa using h))
  simp [zpow_add₀ hax]

lemma galPow_neg (p : ℕ) [NeZero p] {K : Type*} [Field K] [Algebra ℚ K]
    (σ : (ZMod p)ˣ →* (K ≃ₐ[ℚ] K)) (x : K) (_hx : x ≠ 0) (θ : ZGroupRing p) :
    galPow p σ x (-θ) = (galPow p σ x θ)⁻¹ := by
  simp [galPow, zpow_neg, Finset.prod_inv_distrib]

lemma galPow_mul (p : ℕ) [NeZero p] {K : Type*} [Field K] [Algebra ℚ K]
    (σ : (ZMod p)ˣ →* (K ≃ₐ[ℚ] K)) (x : K) (hx : x ≠ 0) (θ₁ θ₂ : ZGroupRing p) :
    galPow p σ x (θ₁ * θ₂) = galPow p σ (galPow p σ x θ₂) θ₁ := by
  refine MonoidAlgebra.induction_linear θ₁ ?_ ?_ ?_
  · simp [galPow_zero]
  · intro f g hf hg
    rw [add_mul, galPow_add p σ x hx, galPow_add p σ _ (galPow_ne_zero p σ x hx θ₂), hf, hg]
  · intro a c
    have hrhs : galPow p σ (galPow p σ x θ₂) (MonoidAlgebra.single a c) =
        (σ a (galPow p σ x θ₂)) ^ c := by
      unfold galPow
      rw [Finset.prod_eq_single a]
      · simp
      · intro b _ hba
        simp [Ne.symm hba]
      · intro ha
        exact absurd (Finset.mem_univ a) ha
    rw [hrhs]
    have hsingle : MonoidAlgebra.single a c = c • sigma p a := by
      simp [sigma, MonoidAlgebra.smul_single]
    rw [hsingle, smul_mul_assoc]
    unfold galPow
    simp_rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, sigma_mul_coeff,
      mul_comm c, zpow_mul]
    rw [Finset.prod_zpow]
    congr 1
    rw [map_prod]
    refine Fintype.prod_equiv (Equiv.mulLeft a⁻¹) _ _ (fun b => ?_)
    simp only [Equiv.coe_mulLeft, map_zpow₀]
    congr 1
    rw [← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel_left]

lemma galPow_conjElem (p : ℕ) [NeZero p] {K : Type*} [Field K] [Algebra ℚ K]
    (σ : (ZMod p)ˣ →* (K ≃ₐ[ℚ] K)) (x : K) :
    galPow p σ x (conjElem p) = σ (-1) x :=
  galPow_single p σ x (-1)

/-- For any `θ ∈ R⁻`, `x^θ · σ_{-1}(x^θ) = 1`. -/
theorem galPow_mul_conj_eq_one_of_mem_minusPart (p : ℕ) [NeZero p] {K : Type*} [Field K]
    [Algebra ℚ K] (σ : (ZMod p)ˣ →* (K ≃ₐ[ℚ] K)) (x : K) (hx : x ≠ 0) (θ : ZGroupRing p)
    (hθ : θ ∈ minusPart p) :
    galPow p σ x θ * σ (-1) (galPow p σ x θ) = 1 := by
  have h0 : (1 + conjElem p) * θ = 0 := hθ
  calc
    galPow p σ x θ * σ (-1) (galPow p σ x θ)
      = galPow p σ x θ * galPow p σ (galPow p σ x θ) (conjElem p) := by
          rw [galPow_conjElem]
    _ = galPow p σ x θ * galPow p σ x (conjElem p * θ) := by
          rw [galPow_mul p σ x hx]
    _ = galPow p σ x (θ + conjElem p * θ) := by
          rw [galPow_add p σ x hx]
    _ = galPow p σ x ((1 + conjElem p) * θ) := by
          rw [add_mul, one_mul]
    _ = galPow p σ x 0 := by
          rw [h0]
    _ = 1 := galPow_zero p σ x

/-- For any element `z ∈ K` with `z · σ_{-1}(z) = 1`, every compatible complex embedding gives
`|φ(z)| = 1`. -/
lemma norm_complexEmbedding_eq_one_of_mul_conj_eq_one {K : Type*} [Field K] [Algebra ℚ K]
    (ι : K ≃ₐ[ℚ] K) (z : K) (hz : z * ι z = 1)
    (φ : K →+* ℂ) (hφ : ∀ w : K, φ (ι w) = starRingEnd ℂ (φ w)) :
    ‖φ z‖ = 1 := by
  have h1 : φ z * starRingEnd ℂ (φ z) = 1 := by
    rw [← hφ z, ← map_mul, hz, map_one]
  have h2 : ‖φ z‖ * ‖φ z‖ = 1 := by
    simpa [norm_mul, Complex.norm_conj] using congrArg norm h1
  nlinarith [norm_nonneg (φ z)]

/-- Every minus-part Galois power `x^θ` has unit absolute value at every complex embedding. -/
theorem norm_complexEmbedding_galPow_eq_one_of_mem_minusPart (p : ℕ) [NeZero p] {K : Type*}
    [Field K] [Algebra ℚ K] (σ : (ZMod p)ˣ →* (K ≃ₐ[ℚ] K)) (x : K) (hx : x ≠ 0)
    (θ : ZGroupRing p) (hθ : θ ∈ minusPart p) (φ : K →+* ℂ)
    (hφ : ∀ w : K, φ (σ (-1) w) = starRingEnd ℂ (φ w)) :
    ‖φ (galPow p σ x θ)‖ = 1 :=
  norm_complexEmbedding_eq_one_of_mul_conj_eq_one (σ (-1)) (galPow p σ x θ)
    (galPow_mul_conj_eq_one_of_mem_minusPart p σ x hx θ hθ) φ hφ

lemma root_of_unity_is_qth_power {K : Type*} [Field K] (ω : K) (n q : ℕ)
    (hω : ω ^ n = 1) (hcop : Nat.Coprime q n) :
    ∃ η : K, η ^ q = ω := by
  rcases eq_or_ne ω 0 with rfl | hω0
  · have hn : n = 0 := by
      by_contra hn
      simp [zero_pow hn] at hω
    subst hn
    have hq : q = 1 := by simpa using hcop
    exact ⟨0, by simp [hq]⟩
  · refine ⟨ω ^ Nat.gcdA q n, ?_⟩
    have hgcd : (1 : ℤ) = (q : ℤ) * Nat.gcdA q n + (n : ℤ) * Nat.gcdB q n := by
      have h := Nat.gcd_eq_gcd_ab q n
      rwa [hcop.gcd_eq_one, Nat.cast_one] at h
    calc
      (ω ^ Nat.gcdA q n) ^ q = ω ^ (Nat.gcdA q n * (q : ℤ)) := by
        rw [← zpow_natCast, ← zpow_mul]
      _ = ω ^ ((q : ℤ) * Nat.gcdA q n) * (ω ^ n) ^ Nat.gcdB q n := by
        rw [hω, one_zpow, mul_one, mul_comm]
      _ = ω ^ ((q : ℤ) * Nat.gcdA q n + (n : ℤ) * Nat.gcdB q n) := by
        rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ hω0]
      _ = ω := by
        rw [← hgcd, zpow_one]

/-- Mihăilescu's `q`-th power lemma: if `z · ι(z) = 1` and `z = u · β^q` where `u / ι(u)` is a
`2p`-th root of unity with `q` an odd prime distinct from `p`, then `z` is a `q`-th power in `K`
whose `q`-th root has unit complex absolute value at every compatible embedding. -/
theorem mihailescu_qth_power_of_conj_inv {K : Type*} [Field K] [Algebra ℚ K] (p q : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hq2 : q ≠ 2) (hqp : q ≠ p)
    (ι : K ≃ₐ[ℚ] K) (z u β : K) (hu : u ≠ 0) (_hβ : β ≠ 0)
    (hz_conj : z * ι z = 1) (hz_eq : z = u * β ^ q)
    (hu_root : (u / ι u) ^ (2 * p) = 1) :
    ∃ γ : K, γ ^ q = z ∧
      ∀ φ : K →+* ℂ, (∀ w : K, φ (ι w) = starRingEnd ℂ (φ w)) → ‖φ γ‖ = 1 := by
  have hcop2 : Nat.Coprime q 2 := (Nat.coprime_primes hq Nat.prime_two).mpr hq2
  have hcopp : Nat.Coprime q p := (Nat.coprime_primes hq hp).mpr hqp
  have hcop : Nat.Coprime q (2 * p) := hcop2.mul_right hcopp
  obtain ⟨η, hη⟩ := root_of_unity_is_qth_power (u / ι u) (2 * p) q hu_root hcop
  have hιu : ι u ≠ 0 := (map_ne_zero_iff ι ι.injective).mpr hu
  have hu_mul : u * ι u * (β * ι β) ^ q = 1 := by
    have h1 : (u * β ^ q) * ι (u * β ^ q) = 1 := by rwa [← hz_eq]
    rw [map_mul, map_pow] at h1
    calc
      u * ι u * (β * ι β) ^ q = u * ι u * (β ^ q * (ι β) ^ q) := by rw [mul_pow]
      _ = u * β ^ q * (ι u * (ι β) ^ q) := by ring
      _ = 1 := h1
  have hu_mul_eq : u * ι u = ((β * ι β)⁻¹) ^ q := by
    rw [inv_pow]
    exact eq_inv_of_mul_eq_one_left hu_mul
  set δ : K := η * (β * ι β)⁻¹
  have hδ : u ^ 2 = δ ^ q := by
    rw [mul_pow, hη, ← hu_mul_eq]
    field_simp [hιu]
  obtain ⟨k, hk⟩ := hq.odd_of_ne_two hq2
  refine ⟨δ ^ (k + 1) * u⁻¹ * β, ?_, ?_⟩
  · have hγ_pow : (δ ^ (k + 1) * u⁻¹ * β) ^ q = z := by
      rw [hz_eq]
      calc
        (δ ^ (k + 1) * u⁻¹ * β) ^ q
            = (δ ^ (k + 1)) ^ q * (u⁻¹) ^ q * β ^ q := by rw [mul_pow, mul_pow]
        _ = (δ ^ q) ^ (k + 1) * (u ^ q)⁻¹ * β ^ q := by
              rw [← pow_mul, mul_comm (k + 1) q, pow_mul, inv_pow]
        _ = (u ^ 2) ^ (k + 1) * (u ^ q)⁻¹ * β ^ q := by rw [hδ]
        _ = u ^ (q + 1) * (u ^ q)⁻¹ * β ^ q := by
              rw [← pow_mul]
              have h2k : 2 * (k + 1) = q + 1 := by omega
              rw [h2k]
        _ = u * β ^ q := by
              rw [pow_succ, mul_comm (u ^ q) u, mul_assoc u (u ^ q),
                mul_inv_cancel₀ (pow_ne_zero q hu), mul_one]
    exact hγ_pow
  · intro φ hφ
    have hγ_pow : (δ ^ (k + 1) * u⁻¹ * β) ^ q = z := by
      rw [hz_eq]
      calc
        (δ ^ (k + 1) * u⁻¹ * β) ^ q
            = (δ ^ (k + 1)) ^ q * (u⁻¹) ^ q * β ^ q := by rw [mul_pow, mul_pow]
        _ = (δ ^ q) ^ (k + 1) * (u ^ q)⁻¹ * β ^ q := by
              rw [← pow_mul, mul_comm (k + 1) q, pow_mul, inv_pow]
        _ = (u ^ 2) ^ (k + 1) * (u ^ q)⁻¹ * β ^ q := by rw [hδ]
        _ = u ^ (q + 1) * (u ^ q)⁻¹ * β ^ q := by
              rw [← pow_mul]
              have h2k : 2 * (k + 1) = q + 1 := by omega
              rw [h2k]
        _ = u * β ^ q := by
              rw [pow_succ, mul_comm (u ^ q) u, mul_assoc u (u ^ q),
                mul_inv_cancel₀ (pow_ne_zero q hu), mul_one]
    have hz_norm : ‖φ z‖ = 1 :=
      norm_complexEmbedding_eq_one_of_mul_conj_eq_one ι z hz_conj φ hφ
    have hγ_norm_pow : ‖φ (δ ^ (k + 1) * u⁻¹ * β)‖ ^ q = 1 := by
      rw [← norm_pow, ← map_pow, hγ_pow, hz_norm]
    rcases lt_trichotomy ‖φ (δ ^ (k + 1) * u⁻¹ * β)‖ 1 with hlt | heq | hgt
    · exfalso
      have hlt' : ‖φ (δ ^ (k + 1) * u⁻¹ * β)‖ ^ q < 1 :=
        pow_lt_one₀ (norm_nonneg _) hlt hq.ne_zero
      linarith
    · exact heq
    · exfalso
      have hgt' : 1 < ‖φ (δ ^ (k + 1) * u⁻¹ * β)‖ ^ q := one_lt_pow₀ hgt hq.ne_zero
      linarith

/-- Mihăilescu's theorem for `(x - ζ_p)^θ`: every element `θ ∈ I_p⁻` yielding
`(x - ζ_p)^θ = u · β^q` with `u / σ_{-1}(u) ∈ μ_{2p}` produces a `q`-th power `γ^q = (x - ζ_p)^θ`
in `K` with `|φ(γ)| = 1` at every complex embedding `φ`. -/
theorem mihailescu_cyclotomic_qth_power (p q : ℕ) [Fact p.Prime] {K : Type*} [Field K]
    [Algebra ℚ K] (hq : q.Prime) (hq2 : q ≠ 2) (hqp : q ≠ p)
    (σ : (ZMod p)ˣ →* (K ≃ₐ[ℚ] K)) (ζ : K) (x : ℤ)
    (hxζ : (x : K) - ζ ≠ 0) (θ : ZGroupRing p) (hθ : θ ∈ minusStickelbergerIdeal p)
    (u β : K) (hu : u ≠ 0) (hβ : β ≠ 0)
    (hpow : galPow p σ ((x : K) - ζ) θ = u * β ^ q)
    (hu_root : (u / σ (-1) u) ^ (2 * p) = 1) :
    ∃ γ : K, γ ^ q = galPow p σ ((x : K) - ζ) θ ∧
      ∀ φ : K →+* ℂ, (∀ w : K, φ (σ (-1) w) = starRingEnd ℂ (φ w)) → ‖φ γ‖ = 1 :=
  mihailescu_qth_power_of_conj_inv p q (Fact.out : p.Prime) hq hq2 hqp (σ (-1))
    (galPow p σ ((x : K) - ζ) θ) u β hu hβ
    (galPow_mul_conj_eq_one_of_mem_minusPart p σ ((x : K) - ζ) hxζ θ hθ.2) hpow hu_root

/-! ### Part 3: Minus-Rank Bound, Low-Weight Elements, and `p < 4 q^2` -/

/-- The `i`-th representative unit in `{1, ..., (p - 1) / 2}` inside `(ZMod p)ˣ`. -/
def halfUnit (p : ℕ) [Fact p.Prime] (i : Fin ((p - 1) / 2)) : (ZMod p)ˣ :=
  Units.mk0 ((i.val + 1 : ℕ) : ZMod p) (by
    intro h
    have hp : p.Prime := Fact.out
    have hlt : i.val + 1 < p := by omega
    have hpos : 0 < i.val + 1 := Nat.succ_pos _
    have hdvd : p ∣ i.val + 1 := (ZMod.natCast_eq_zero_iff (i.val + 1) p).mp h
    exact Nat.not_lt.mpr (Nat.le_of_dvd hpos hdvd) hlt)

lemma halfUnit_val (p : ℕ) [Fact p.Prime] (i : Fin ((p - 1) / 2)) :
    ((halfUnit p i : (ZMod p)ˣ) : ZMod p).val = i.val + 1 := by
  have hi : i.val + 1 < p := by
    have := i.isLt
    omega
  simp only [halfUnit, Units.val_mk0, ZMod.val_natCast, Nat.mod_eq_of_lt hi]

lemma halfUnit_injective (p : ℕ) [Fact p.Prime] :
    Function.Injective (halfUnit p) := by
  intro i j h
  have hval := congrArg (fun u : (ZMod p)ˣ => (u : ZMod p).val) h
  simp only [halfUnit_val] at hval
  exact Fin.ext (by omega)

lemma halfUnit_ne_neg_halfUnit (p : ℕ) [Fact p.Prime] (_hp2 : p ≠ 2)
    (i j : Fin ((p - 1) / 2)) :
    halfUnit p i ≠ -halfUnit p j := by
  intro h
  have hsum := val_add_val_neg_unit p (halfUnit p j)
  rw [← h, halfUnit_val, halfUnit_val] at hsum
  have hi := i.isLt
  have hj := j.isLt
  have hp := (Fact.out : p.Prime).two_le
  omega

lemma unit_eq_halfUnit_or_neg (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (a : (ZMod p)ˣ) :
    (∃ i : Fin ((p - 1) / 2), a = halfUnit p i) ∨
      (∃ i : Fin ((p - 1) / 2), a = -halfUnit p i) := by
  have hp : p.Prime := Fact.out
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hpos : 0 < (a : ZMod p).val :=
    Nat.pos_of_ne_zero (fun h0 => Units.ne_zero a ((ZMod.val_eq_zero _).mp h0))
  by_cases h : (a : ZMod p).val ≤ (p - 1) / 2
  · left
    refine ⟨⟨(a : ZMod p).val - 1, by omega⟩, ?_⟩
    apply Units.ext
    simp only [halfUnit, Units.val_mk0]
    have hsub : (a : ZMod p).val - 1 + 1 = (a : ZMod p).val := by omega
    rw [hsub, ZMod.natCast_zmod_val]
  · right
    have hsum := val_add_val_neg_unit p a
    have hpos_neg : 0 < ((-a : (ZMod p)ˣ) : ZMod p).val :=
      Nat.pos_of_ne_zero (fun h0 => Units.ne_zero (-a) ((ZMod.val_eq_zero _).mp h0))
    let i : Fin ((p - 1) / 2) := ⟨((-a : (ZMod p)ˣ) : ZMod p).val - 1, by omega⟩
    refine ⟨i, ?_⟩
    have hneg : -a = halfUnit p i := by
      apply Units.ext
      simp only [halfUnit, Units.val_mk0, i]
      have hsub : ((-a : (ZMod p)ˣ) : ZMod p).val - 1 + 1 = ((-a : (ZMod p)ˣ) : ZMod p).val := by
        omega
      rw [hsub, ZMod.natCast_zmod_val]
    exact (neg_neg a).symm.trans (congrArg Neg.neg hneg)

/-- The reconstruction map `(Fin ((p - 1) / 2) → ℤ) → ZGroupRing p` into `R⁻`. -/
def minusPartBasisSum (p : ℕ) [Fact p.Prime] (v : Fin ((p - 1) / 2) → ℤ) : ZGroupRing p :=
  ∑ i : Fin ((p - 1) / 2), v i • (sigma p (halfUnit p i) - sigma p (-halfUnit p i))

lemma minusPartBasisSum_mem_minusPart (p : ℕ) [Fact p.Prime] (v : Fin ((p - 1) / 2) → ℤ) :
    minusPartBasisSum p v ∈ minusPart p := by
  refine Submodule.sum_mem (minusPart p) fun i _ => ?_
  refine zsmul_mem ?_ (v i)
  have h : sigma p (halfUnit p i) - sigma p (-halfUnit p i) =
      (1 - conjElem p) * sigma p (halfUnit p i) := by
    rw [sub_mul, one_mul, conjElem, sigma_mul, neg_one_mul]
  rw [h]
  exact one_sub_conjElem_mul_mem_minusPart p (sigma p (halfUnit p i))

lemma minusPartBasisSum_apply_halfUnit (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (v : Fin ((p - 1) / 2) → ℤ) (i : Fin ((p - 1) / 2)) :
    (minusPartBasisSum p v).coeff (halfUnit p i) = v i := by
  rw [minusPartBasisSum]
  have hsum : ∀ (s : Finset (Fin ((p - 1) / 2))) (f : Fin ((p - 1) / 2)
      → ZGroupRing p) (a : (ZMod p)ˣ),
      (∑ j ∈ s, f j).coeff a = ∑ j ∈ s, (f j).coeff a := by
    intro s f a
    induction s using Finset.cons_induction with
    | empty => simp
    | cons x s hx ih => simp
  rw [hsum, Finset.sum_eq_single i]
  · rw [MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_sub]
    simp [sigma, halfUnit_ne_neg_halfUnit p hp2]
  · intro j _ hji
    rw [MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_sub]
    have h1 : halfUnit p j ≠ halfUnit p i := fun h => hji (halfUnit_injective p h)
    have h2 : -halfUnit p j ≠ halfUnit p i := (halfUnit_ne_neg_halfUnit p hp2 i j).symm
    simp [sigma, h1.symm, h2.symm]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

lemma minusPartBasisSum_eq_self (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (α : ZGroupRing p) (hα : α ∈ minusPart p) :
    minusPartBasisSum p (fun i => α.coeff (halfUnit p i)) = α := by
  ext a
  rcases unit_eq_halfUnit_or_neg p hp2 a with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact minusPartBasisSum_apply_halfUnit p hp2 (fun i => α.coeff (halfUnit p i)) i
  · have h1 := (mem_minusPart_iff p _).mp
      (minusPartBasisSum_mem_minusPart p (fun i => α.coeff (halfUnit p i))) (halfUnit p i)
    have h2 := (mem_minusPart_iff p α).mp hα (halfUnit p i)
    rw [h1, h2, minusPartBasisSum_apply_halfUnit p hp2]

/-- Explicit `ℤ`-linear isomorphism `R⁻ ≃ₗ[ℤ] (Fin ((p - 1) / 2) → ℤ)`. -/
def minusPartEquiv (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    minusPart p ≃ₗ[ℤ] (Fin ((p - 1) / 2) → ℤ) where
  toFun α i := α.1.coeff (halfUnit p i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := ⟨minusPartBasisSum p v, minusPartBasisSum_mem_minusPart p v⟩
  left_inv α := Subtype.ext (minusPartBasisSum_eq_self p hp2 α.1 α.2)
  right_inv v := funext (minusPartBasisSum_apply_halfUnit p hp2 v)

/-- The minus part `R⁻` of `ℤ[(ZMod p)ˣ]` has `ℤ`-rank `(p - 1) / 2`. -/
theorem finrank_minusPart (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    Module.finrank ℤ (minusPart p) = (p - 1) / 2 := by
  rw [LinearEquiv.finrank_eq (minusPartEquiv p hp2)]
  simp

lemma l1Weight_eq_two_mul_sum_halfUnit (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (α : minusPart p) :
    l1Weight p α.1 = 2 * ∑ i : Fin ((p - 1) / 2), (α.1.coeff (halfUnit p i)).natAbs := by
  unfold l1Weight
  let S₁ : Finset (ZMod p)ˣ := Finset.univ.image (halfUnit p)
  let S₂ : Finset (ZMod p)ˣ := Finset.univ.image (fun i => -halfUnit p i)
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro a h1 h2
    rcases Finset.mem_image.mp h1 with ⟨i, -, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨j, -, hj⟩
    exact halfUnit_ne_neg_halfUnit p hp2 i j hj.symm
  have huniv : S₁ ∪ S₂ = Finset.univ := by
    rw [Finset.eq_univ_iff_forall]
    intro a
    rw [Finset.mem_union]
    rcases unit_eq_halfUnit_or_neg p hp2 a with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · left; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    · right; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  rw [← huniv, Finset.sum_union hdisj]
  have hS₁ : ∑ a ∈ S₁, (α.1.coeff a).natAbs =
      ∑ i : Fin ((p - 1) / 2), (α.1.coeff (halfUnit p i)).natAbs :=
    Finset.sum_image (fun i _ j _ hij => halfUnit_injective p hij)
  have hS₂ : ∑ a ∈ S₂, (α.1.coeff a).natAbs =
      ∑ i : Fin ((p - 1) / 2), (α.1.coeff (halfUnit p i)).natAbs := by
    rw [Finset.sum_image (fun i _ j _ hij => halfUnit_injective p (neg_injective hij))]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [(mem_minusPart_iff p α.1).mp α.2 (halfUnit p i), Int.natAbs_neg]
  rw [hS₁, hS₂, two_mul]

lemma l1Weight_even_of_mem_minusPart (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (α : ZGroupRing p)
    (hα : α ∈ minusPart p) :
    Even (l1Weight p α) :=
  ⟨∑ i : Fin ((p - 1) / 2), (α.coeff (halfUnit p i)).natAbs, by
    simpa [two_mul] using l1Weight_eq_two_mul_sum_halfUnit p hp2 ⟨α, hα⟩⟩

lemma l1Weight_add_le (p : ℕ) [NeZero p] (α β : ZGroupRing p) :
    l1Weight p (α + β) ≤ l1Weight p α + l1Weight p β := by
  simp only [l1Weight, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  simpa using Int.natAbs_add_le (α.coeff a) (β.coeff a)

lemma l1Weight_smul (p : ℕ) [NeZero p] (c : ℤ) (α : ZGroupRing p) :
    l1Weight p (c • α) = c.natAbs * l1Weight p α := by
  simp only [l1Weight, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  change (c • α.coeff a).natAbs = c.natAbs * (α.coeff a).natAbs
  simp [Int.natAbs_mul]

lemma l1Weight_sum_le {ι : Type*} (p : ℕ) [NeZero p] (s : Finset ι) (f : ι → ZGroupRing p) :
    l1Weight p (∑ i ∈ s, f i) ≤ ∑ i ∈ s, l1Weight p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [l1Weight]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (l1Weight_add_le p (f a) (∑ i ∈ s, f i)).trans (Nat.add_le_add_left ih _)

/-- For every odd prime `p`, the minus Stickelberger ideal `I_p⁻` is nontrivial. -/
lemma minusStickelbergerIdeal_nontrivial (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ∃ α ∈ minusStickelbergerIdeal p, α ≠ 0 := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  let c : (ZMod p)ˣ := Units.mk0 ((2 : ℕ) : ZMod p) (by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have := Nat.le_of_dvd (by norm_num) hdvd
    omega)
  refine ⟨(1 - conjElem p) * stickelbergerGen p c,
    one_sub_conjElem_mul_stickelbergerGen_mem p c, ?_⟩
  intro h0
  have hcoeff : ((1 - conjElem p) * stickelbergerGen p c).coeff (-1) = 0 := by
    rw [h0]
    rfl
  rw [sub_mul, one_mul] at hcoeff
  change (stickelbergerGen p c).coeff (-1) -
    (conjElem p * stickelbergerGen p c).coeff (-1) = 0 at hcoeff
  rw [conjElem_mul_coeff, neg_neg, stickelbergerGen_coeff, stickelbergerGen_coeff] at hcoeff
  have hc_val : (c : ZMod p).val = 2 := by
    change ((2 : ℕ) : ZMod p).val = 2
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have h1_val : ((1 : (ZMod p)ˣ) : ZMod p).val = 1 := by
    rw [Units.val_one, ← Nat.cast_one (R := ZMod p), ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hneg1_val : ((-1 : (ZMod p)ˣ) : ZMod p).val = p - 1 := by
    have hsum := val_add_val_neg_unit p 1
    omega
  have hdiv1 : (2 * (p - 1)) / p = 1 := by
    have hge : 1 ≤ (2 * (p - 1)) / p := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have hlt : (2 * (p - 1)) / p < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
    omega
  have hdiv0 : (2 * 1) / p = 0 := Nat.div_eq_of_lt (by omega)
  simp only [inv_neg, inv_one, hc_val, h1_val, hneg1_val, hdiv1, hdiv0] at hcoeff
  norm_num at hcoeff

/-- Box pigeonhole lemma: any additive homomorphism `Φ : (Fin n → ℤ) →+ A` into a finite group
with `|A| < (B + 1)^n` has a nonzero kernel element with `ℓ^∞`-norm at most `B`. -/
lemma exists_nonzero_mem_ker_linf_le (n B : ℕ) {A : Type*} [AddCommGroup A] [Fintype A]
    (Φ : (Fin n → ℤ) →+ A) (hcard : Fintype.card A < (B + 1) ^ n) :
    ∃ v : Fin n → ℤ, v ≠ 0 ∧ Φ v = 0 ∧ ∀ i, (v i).natAbs ≤ B := by
  let f : (Fin n → Fin (B + 1)) → A := fun u => Φ (fun i => ((u i : ℕ) : ℤ))
  have hlt : Fintype.card A < Fintype.card (Fin n → Fin (B + 1)) := by
    simpa using hcard
  obtain ⟨u₁, u₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
  refine ⟨fun i => ((u₁ i : ℕ) : ℤ) - ((u₂ i : ℕ) : ℤ), ?_, ?_, ?_⟩
  · intro hv
    apply hne
    funext i
    have hi : ((u₁ i : ℕ) : ℤ) - ((u₂ i : ℕ) : ℤ) = 0 := congr_fun hv i
    exact Fin.ext (by omega)
  · change Φ ((fun i => ((u₁ i : ℕ) : ℤ)) - (fun i => ((u₂ i : ℕ) : ℤ))) = 0
    rw [map_sub, sub_eq_zero]
    exact heq
  · intro i
    have h1 : (u₁ i : ℕ) ≤ B := Nat.lt_succ_iff.mp (u₁ i).isLt
    have h2 : (u₂ i : ℕ) ≤ B := Nat.lt_succ_iff.mp (u₂ i).isLt
    dsimp only
    omega

/-- Existence of a nontrivial low-weight element in the Mihăilescu ideal `I_p⁻` from a
`ℤ`-linearly independent family of rank `r` and uniform weight bound `W₀`. -/
theorem exists_low_weight_in_minusStickelbergerIdeal (p r B W₀ : ℕ) [NeZero p]
    {A : Type*} [AddCommGroup A] [Fintype A]
    (e : Fin r → minusStickelbergerIdeal p)
    (he_indep : LinearIndependent ℤ (fun i => (e i).1))
    (he_wt : ∀ i, l1Weight p (e i).1 ≤ W₀)
    (Φ : minusStickelbergerIdeal p →+ A)
    (hcard : Fintype.card A < (B + 1) ^ r) :
    ∃ θ : minusStickelbergerIdeal p, θ ≠ 0 ∧ Φ θ = 0 ∧ l1Weight p θ.1 ≤ r * B * W₀ := by
  let ψ : (Fin r → ℤ) →+ minusStickelbergerIdeal p :=
    { toFun := fun v => ∑ i : Fin r, v i • e i
      map_zero' := by simp
      map_add' := fun u v => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib] }
  obtain ⟨v, hv_ne, hΦv, hv_le⟩ :=
    exists_nonzero_mem_ker_linf_le r B (Φ.comp ψ) hcard
  refine ⟨ψ v, ?_, hΦv, ?_⟩
  · intro hθ
    have hsum : ∑ i : Fin r, v i • (e i).1 = 0 := by
      have hcoe := congrArg Subtype.val hθ
      simpa [ψ] using hcoe
    exact hv_ne (funext (Fintype.linearIndependent_iff.mp he_indep v hsum))
  · have hcoe : (ψ v).1 = ∑ i : Fin r, v i • (e i).1 := by simp [ψ]
    rw [hcoe]
    calc
      l1Weight p (∑ i : Fin r, v i • (e i).1)
          ≤ ∑ i : Fin r, l1Weight p (v i • (e i).1) := l1Weight_sum_le p Finset.univ _
      _ = ∑ i : Fin r, (v i).natAbs * l1Weight p (e i).1 :=
        Finset.sum_congr rfl fun i _ => l1Weight_smul p (v i) (e i).1
      _ ≤ ∑ _i : Fin r, B * W₀ :=
        Finset.sum_le_sum fun i _ => Nat.mul_le_mul (hv_le i) (he_wt i)
      _ = r * B * W₀ := by
        simp [mul_assoc]

lemma pow_self_lt_two_pow_two_mul_sq (q : ℕ) (hq : 1 ≤ q) :
    q ^ q < 2 ^ (2 * q ^ 2) := by
  have h1 : q < 2 ^ (2 * q) :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by omega) (by omega))
  calc
    q ^ q < (2 ^ (2 * q)) ^ q := Nat.pow_lt_pow_left h1 (by omega)
    _ = 2 ^ (2 * q ^ 2) := by rw [← pow_mul, mul_assoc, ← sq]

/-- Minus-rank bound implies `p < 4 q^2`: if a homomorphism `Φ : R⁻ →+ A` with `|A| ≤ q^q`
admits no nonzero kernel element in the `{-1, 0, 1}`-box, then `p < 4 q^2`. -/
theorem prime_lt_four_mul_sq_of_no_unit_box_kernel (p q : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (hq : 1 ≤ q) {A : Type*} [AddCommGroup A] [Fintype A]
    (Φ : minusPart p →+ A) (hA : Fintype.card A ≤ q ^ q)
    (hno : ∀ α : minusPart p, α ≠ 0 → Φ α = 0 → ∃ a : (ZMod p)ˣ, 1 < (α.1.coeff a).natAbs) :
    p < 4 * q ^ 2 := by
  by_contra hlt
  push Not at hlt
  have hp : p.Prime := Fact.out
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hhalf : 2 * q ^ 2 ≤ (p - 1) / 2 := by omega
  have hcard : Fintype.card A < (1 + 1) ^ ((p - 1) / 2) := by
    calc Fintype.card A ≤ q ^ q := hA
      _ < 2 ^ (2 * q ^ 2) := pow_self_lt_two_pow_two_mul_sq q hq
      _ ≤ 2 ^ ((p - 1) / 2) := Nat.pow_le_pow_right (by norm_num) hhalf
      _ = (1 + 1) ^ ((p - 1) / 2) := by norm_num
  let Ψ : (Fin ((p - 1) / 2) → ℤ) →+ A :=
    Φ.comp (minusPartEquiv p hp2).symm.toLinearMap.toAddMonoidHom
  obtain ⟨v, hv0, hvker, hvle⟩ :=
    exists_nonzero_mem_ker_linf_le ((p - 1) / 2) 1 Ψ hcard
  let α : minusPart p := (minusPartEquiv p hp2).symm v
  have hα0 : α ≠ 0 := by
    intro h
    apply hv0
    simpa [α] using congrArg (minusPartEquiv p hp2) h
  obtain ⟨a, ha⟩ := hno α hα0 hvker
  have hcoeff : ∀ i : Fin ((p - 1) / 2), α.1.coeff (halfUnit p i) = v i :=
    minusPartBasisSum_apply_halfUnit p hp2 v
  rcases unit_eq_halfUnit_or_neg p hp2 a with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · have hle : (α.1.coeff (halfUnit p i)).natAbs ≤ 1 := by
      rw [hcoeff i]
      exact hvle i
    omega
  · have hneg : α.1.coeff (-halfUnit p i) = -α.1.coeff (halfUnit p i) :=
      (mem_minusPart_iff p α.1).mp α.2 (halfUnit p i)
    have hle : (α.1.coeff (-halfUnit p i)).natAbs ≤ 1 := by
      rw [hneg, Int.natAbs_neg, hcoeff i]
      exact hvle i
    omega

/-- Mihăilescu's inequality `p < 4 q^2` from opposing archimedean and low-weight bounds on a
nontrivial element of the Mihăilescu ideal `I_p⁻`. -/
theorem prime_lt_four_mul_sq_of_weight_bounds (p q : ℕ) [NeZero p]
    (θ : ZGroupRing p) (h_upper : l1Weight p θ < 4 * q)
    (h_lower : p ≤ q * l1Weight p θ) :
    p < 4 * q ^ 2 := by
  have h1 : q * l1Weight p θ < q * (4 * q) := by
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp at h_upper
    · exact Nat.mul_lt_mul_of_pos_left h_upper hq
  linarith

end PaperLib.NumberTheory.Cyclotomic.Catalan.StickelbergerAnnihilation

end
