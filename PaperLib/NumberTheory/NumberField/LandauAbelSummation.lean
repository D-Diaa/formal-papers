module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeIntegral
public import TauCeti.NumberTheory.LFunctions.Hecke.Basic
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Count.Asymptotic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.GroupTheory.FiniteAbelian.Basic
import TauCeti.NumberTheory.NumberField.Global.RayClass.Count.TrivialModulus

/-!
# Ray-Class Character Orthogonality and Abel Summation Bounds

This module develops the finite abelian character orthogonality and Abel partial-summation tools
used in Landau's Riesz-mean contour-shift proof under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Finite abelian character orthogonality** and its application to ray-class ideal-counting
   Dirichlet coefficients `normCoeff K (rayClassCoeff 𝔪 c)`.
2. **Ideal-count upper bounds and Abel partial summation** for nonnegative sequences with linear
   partial-sum growth $\sum_{1 \le n \le M} a_n \le C M$:
   - `PaperLib.NumberField.abel_sum_Icc_rpow_neg_lt_one` ($\gamma \in [0, 1)$),
   - `PaperLib.NumberField.abel_sum_Icc_inv_le` ($\gamma = 1$), and
   - `PaperLib.NumberField.abel_tsum_tail_rpow_neg_le` ($\gamma > 1$).

## Main results

* `PaperLib.NumberField.rayClassIdealCountingFunction_eq_sum_Icc_normCoeff`: expresses
  `rayClassIdealCountingFunction 𝔪 c x` as a finite sum of `normCoeff K (rayClassCoeff 𝔪 c)`.
* `PaperLib.NumberField.rayClassCharacter_normCoeff_orthog`: expresses
  `normCoeff K (rayClassCoeff 𝔪 c) n` as the ray-class character average when
  `𝔪.support = ∅`.
* `PaperLib.NumberField.norm_normCoeff_char_le_dedekind` and
  `PaperLib.NumberField.normCoeff_char_zero`: coefficient bounds against `dedekindZetaCoeff`.
* `PaperLib.NumberField.exists_sum_dedekindZetaCoeff_Icc_le`: linear partial-sum bound for
  `dedekindZetaCoeff`.
* `PaperLib.NumberField.abel_sum_Ioc_le`, `PaperLib.NumberField.abel_sum_Icc_rpow_neg_lt_one`,
  `PaperLib.NumberField.abel_sum_Icc_inv_le`, and
  `PaperLib.NumberField.abel_tsum_tail_rpow_neg_le`: Abel partial-summation bounds.

## References

* E. Landau, *Einführung in die elementare und analytische Theorie der algebraischen Zahlen und
  der Ideale*, 2nd ed., Chelsea Publishing Co., New York, 1949.
* W. Narkiewicz, *Elementary and Analytic Theory of Algebraic Numbers*, Monografie Matematyczne
  57, PWN, Warsaw, 1974.
-/

public section

open Complex MeasureTheory Real Set
open TauCeti TauCeti.GlobalNumberFields TauCeti.LFunctions
open scoped BigOperators nonZeroDivisors NumberField

namespace PaperLib.NumberField

/-! ### Finite abelian character orthogonality -/

section CharacterOrthogonality

private lemma zmod_hom_card_and_sep {n : ℕ} (hn : 0 < n) :
    Nat.card (Multiplicative (ZMod n) →* ℂˣ) = n ∧
      ∀ a : Multiplicative (ZMod n), a ≠ 1 → ∃ φ : Multiplicative (ZMod n) →* ℂˣ, φ a ≠ 1 := by
  have hn_ne : NeZero n := ⟨hn.ne'⟩
  let toRoot (φ : Multiplicative (ZMod n) →* ℂˣ) : {z : ℂ // z ^ n = 1} :=
    ⟨(φ (Multiplicative.ofAdd 1) : ℂ), by
      have h1 : (Multiplicative.ofAdd (1 : ZMod n)) ^ n = 1 := by
        change Multiplicative.ofAdd (n • (1 : ZMod n)) = Multiplicative.ofAdd 0
        simp [nsmul_eq_mul]
      have h2 := congrArg (fun x : ℂˣ ↦ (x : ℂ)) (map_pow φ (Multiplicative.ofAdd 1) n)
      rw [h1, map_one, Units.val_one, Units.val_pow_eq_pow_val] at h2
      exact h2.symm⟩
  have hInj : Function.Injective toRoot := fun φ₁ φ₂ h ↦ by
    have hv : φ₁ (Multiplicative.ofAdd 1) = φ₂ (Multiplicative.ofAdd 1) :=
      Units.ext (congrArg Subtype.val h)
    refine DFunLike.ext φ₁ φ₂ fun x ↦ ?_
    obtain ⟨k, hk⟩ : ∃ k : ℕ, Multiplicative.ofAdd (1 : ZMod n) ^ k = x := by
      refine ⟨(Multiplicative.toAdd x).val, ?_⟩
      change Multiplicative.ofAdd ((Multiplicative.toAdd x).val • (1 : ZMod n)) = x
      simp [nsmul_eq_mul]
    rw [← hk, map_pow, map_pow, hv]
  have hcard_le : Nat.card (Multiplicative (ZMod n) →* ℂˣ) ≤ n := by
    have hp : (Polynomial.X ^ n - 1 : Polynomial ℂ) ≠ 0 := Polynomial.X_pow_sub_C_ne_zero hn 1
    let roots := (Polynomial.X ^ n - 1 : Polynomial ℂ).roots
    have hroots_card : roots.card ≤ n := by
      have hd := Polynomial.card_roots' (Polynomial.X ^ n - 1 : Polynomial ℂ)
      exact hd.trans (by rw [← Polynomial.C_1, Polynomial.natDegree_X_pow_sub_C])
    let toFin (φ : Multiplicative (ZMod n) →* ℂˣ) : {z : ℂ // z ∈ roots} :=
      ⟨(toRoot φ).1, by
        rw [Polynomial.mem_roots hp, Polynomial.IsRoot.def, Polynomial.eval_sub,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, sub_eq_zero]
        exact (toRoot φ).2⟩
    have hInj2 : Function.Injective toFin := fun φ₁ φ₂ h ↦
      hInj (Subtype.ext (congrArg (fun u : {z : ℂ // z ∈ roots} ↦ u.1) h))
    have hcard1 : Nat.card (Multiplicative (ZMod n) →* ℂˣ) ≤ Nat.card {z : ℂ // z ∈ roots} :=
      Nat.card_le_card_of_injective toFin hInj2
    have hcard2 : Nat.card {z : ℂ // z ∈ roots} ≤ roots.toFinset.card := by
      rw [Nat.card_eq_fintype_card]
      exact (Fintype.card_of_subtype roots.toFinset fun _ ↦ Multiset.mem_toFinset).le
    exact hcard1.trans (hcard2.trans ((Multiset.toFinset_card_le roots).trans hroots_card))
  let mkHom (k : Fin n) : Multiplicative (ZMod n) →* ℂˣ :=
    { toFun := fun x ↦ Units.mk0
        (Complex.exp (2 * Real.pi * I * ((k.1 * (Multiplicative.toAdd x).val : ℕ) : ℂ) / n))
        (Complex.exp_ne_zero _)
      map_one' := by ext; simp
      map_mul' := fun x y ↦ by
        ext
        simp only [Units.val_mk0, Units.val_mul, ← Complex.exp_add, toAdd_mul, ZMod.val_add]
        rw [← div_eq_one_iff_eq (Complex.exp_ne_zero _), ← Complex.exp_sub, Complex.exp_eq_one_iff]
        have hle : k.1 * (((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) % n) ≤
            k.1 * ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) :=
          Nat.mul_le_mul_left k.1 (Nat.mod_le _ n)
        have hdvd : n ∣ k.1 * ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) -
            k.1 * (((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) % n) := by
          have hmod :=
            Nat.mod_add_div ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) n
          refine ⟨k.1 * (((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) / n), ?_⟩
          have hsub_nat :
              k.1 * ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) -
                k.1 * (((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) % n) =
                k.1 * (n *
                  (((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) / n)) := by
            rw [← Nat.mul_sub_left_distrib]
            congr 1
            omega
          rw [hsub_nat]
          ring
        obtain ⟨m, hm⟩ := hdvd
        refine ⟨-m, ?_⟩
        have hsub :
            (2 * (Real.pi : ℂ) * I *
                ((k.1 * (((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) % n) : ℕ) :
                  ℂ) -
              2 * (Real.pi : ℂ) * I *
                ((k.1 * (Multiplicative.toAdd x).val : ℕ) : ℂ) -
              2 * (Real.pi : ℂ) * I *
                ((k.1 * (Multiplicative.toAdd y).val : ℕ) : ℂ)) / (n : ℂ) =
              ((-m : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * I) := by
          have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
          have hm_c : ((k.1 * ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) : ℕ) :
                ℂ) -
              ((k.1 * (((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) % n) : ℕ) :
                ℂ) = (n : ℂ) * (m : ℂ) := by
            have := congrArg (Nat.cast (R := ℂ)) hm
            rw [Nat.cast_sub hle] at this
            push_cast at this ⊢
            exact this
          rw [div_eq_iff hn0]
          push_cast at hm_c ⊢
          linear_combination -(2 * (Real.pi : ℂ) * I) * hm_c
        calc (2 * (Real.pi : ℂ) * I *
                ((k.1 * (((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) % n) : ℕ) :
                  ℂ) / (n : ℂ) -
              (2 * (Real.pi : ℂ) * I *
                ((k.1 * (Multiplicative.toAdd x).val : ℕ) : ℂ) / (n : ℂ) +
              2 * (Real.pi : ℂ) * I *
                ((k.1 * (Multiplicative.toAdd y).val : ℕ) : ℂ) / (n : ℂ)))
            = (2 * (Real.pi : ℂ) * I *
                ((k.1 * (((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) % n) : ℕ) :
                  ℂ) -
              2 * (Real.pi : ℂ) * I *
                ((k.1 * (Multiplicative.toAdd x).val : ℕ) : ℂ) -
              2 * (Real.pi : ℂ) * I *
                ((k.1 * (Multiplicative.toAdd y).val : ℕ) : ℂ)) / (n : ℂ) := by ring
          _ = ((-m : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * I) := hsub }
  have hmkInj : Function.Injective mkHom := fun k₁ k₂ h ↦ by
    have h1 := congrArg (fun φ : Multiplicative (ZMod n) →* ℂˣ ↦
      (φ (Multiplicative.ofAdd 1) : ℂ)) h
    simp only [mkHom, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk0, toAdd_ofAdd] at h1
    rw [← div_eq_one_iff_eq (Complex.exp_ne_zero _), ← Complex.exp_sub,
      Complex.exp_eq_one_iff] at h1
    obtain ⟨m, hm⟩ := h1
    have hpi : (2 : ℂ) * Real.pi * I ≠ 0 := by simp [Real.pi_ne_zero]
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hmul : (k₁.1 : ℂ) * ((1 : ZMod n).val : ℂ) - (k₂.1 : ℂ) * ((1 : ZMod n).val : ℂ) =
        m * n := by
      have h2 := congrArg (fun z : ℂ ↦ z * (n : ℂ) / (2 * Real.pi * I)) hm
      field_simp [hpi, hn0] at h2
      push_cast at h2 ⊢
      linear_combination h2
    rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hn) with h1 | hn1
    · have hn_eq : n = 1 := h1.symm; subst hn_eq; exact Fin.ext (by omega)
    · have hmod_eq : (k₁.1 : ℤ) - (k₂.1 : ℤ) = m * n := by
        have hval1 : (1 : ZMod n).val = 1 := ZMod.val_one'' (by omega)
        rw [hval1, Nat.cast_one, mul_one, mul_one] at hmul
        exact_mod_cast hmul
      have hk_lt : |(k₁.1 : ℤ) - (k₂.1 : ℤ)| < (n : ℤ) := by
        rw [abs_lt]; constructor <;> omega
      have hm0 : m = 0 := by
        by_contra hm_ne
        have h1 : (n : ℤ) ≤ |m * (n : ℤ)| := by
          rw [abs_mul, abs_of_pos (by omega : (0 : ℤ) < n)]
          exact le_mul_of_one_le_left (by omega) (Int.one_le_abs hm_ne)
        rw [← hmod_eq] at h1; omega
      rw [hm0, zero_mul] at hmod_eq
      exact Fin.ext (by omega)
  have hcard_ge : n ≤ Nat.card (Multiplicative (ZMod n) →* ℂˣ) := by
    have hle := Nat.card_le_card_of_injective mkHom hmkInj
    simpa [Nat.card_fin] using hle
  refine ⟨le_antisymm hcard_le hcard_ge, fun a ha ↦ ?_⟩
  rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hn) with h1 | hn1
  · have hn_eq : n = 1 := h1.symm; subst hn_eq
    exact absurd (Subsingleton.elim a 1) ha
  · refine ⟨mkHom ⟨1, hn1⟩, fun h1 ↦ ?_⟩
    have h1c := congrArg (fun u : ℂˣ ↦ (u : ℂ)) h1
    simp only [mkHom, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk0, Units.val_one, one_mul] at h1c
    rw [Complex.exp_eq_one_iff] at h1c
    obtain ⟨m, hm⟩ := h1c
    have hpi : (2 : ℂ) * Real.pi * I ≠ 0 := by simp [Real.pi_ne_zero]
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hval_eq : ((Multiplicative.toAdd a).val : ℂ) = m * n := by
      have h2 := congrArg (fun z : ℂ ↦ z * (n : ℂ) / (2 * Real.pi * I)) hm
      field_simp [hpi, hn0] at h2
      exact_mod_cast h2.trans (mul_comm _ _)
    have hval_int : ((Multiplicative.toAdd a).val : ℤ) = m * n := by exact_mod_cast hval_eq
    have hlt : (Multiplicative.toAdd a).val < n := ZMod.val_lt _
    have hm0 : m = 0 := by
      by_contra hm_ne
      have hge : (n : ℤ) ≤ |m * (n : ℤ)| := by
        rw [abs_mul, abs_of_pos (by omega : (0 : ℤ) < n)]
        exact le_mul_of_one_le_left (by omega) (Int.one_le_abs hm_ne)
      rw [← hval_int, abs_of_nonneg (by positivity)] at hge
      omega
    rw [hm0, zero_mul] at hval_int
    have ha0 : Multiplicative.toAdd a = 0 := by
      rw [← ZMod.natCast_zmod_val (Multiplicative.toAdd a),
        (by omega : (Multiplicative.toAdd a).val = 0)]
      simp
    exact ha (by simpa using congrArg Multiplicative.ofAdd ha0)

private lemma finite_commGroup_hom_card_and_sep (G : Type*) [CommGroup G] [Finite G] :
    Nat.card (G →* ℂˣ) = Nat.card G ∧
      ∀ g : G, g ≠ 1 → ∃ χ : G →* ℂˣ, χ g ≠ 1 := by
  obtain ⟨ι, _, p, _, e, ⟨heq⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite (Additive G)
  classical
  let ι₀ := {i : ι // 1 < p i ^ e i}
  have (i : ι) : NeZero (p i ^ e i) :=
    ⟨pow_ne_zero (e i) (‹∀ i, Nat.Prime (p i)› i).ne_zero⟩
  let injι₀ (i : ι₀) : Additive G := heq.symm (DirectSum.of (fun j ↦ ZMod (p j ^ e j)) i.1 1)
  have hinj : Function.Injective injι₀ := fun i₁ i₂ h ↦ by
    have h1 := heq.symm.injective h
    have h2 := congrArg (fun d ↦ d i₁.1) h1
    simp only [DirectSum.of_apply] at h2
    by_contra hne
    have hne1 : i₁.1 ≠ i₂.1 := fun he ↦ hne (Subtype.ext he)
    by_cases h12 : i₂.1 = i₁.1
    · exact absurd h12.symm hne1
    · simp only [h12, ↓reduceDIte] at h2
      have hval := congrArg ZMod.val h2
      have hlt := i₁.2
      rw [ZMod.val_one'' hlt.ne', ZMod.val_zero] at hval
      omega
  have : Finite ι₀ := Finite.of_injective injι₀ hinj
  let _ : Fintype ι₀ := Fintype.ofFinite ι₀
  let eDS : DirectSum ι (fun i ↦ ZMod (p i ^ e i)) ≃+ (∀ i : ι₀, ZMod (p i.1 ^ e i.1)) :=
    { toFun := fun d i ↦ d i.1
      invFun := fun f ↦ ∑ i : ι₀, DirectSum.of (fun j ↦ ZMod (p j ^ e j)) i.1 (f i)
      left_inv := fun d ↦ by
        ext j
        simp only [DirectSum.sum_apply]
        by_cases hj : 1 < p j ^ e j
        · rw [Finset.sum_eq_single ⟨j, hj⟩]
          · simp
          · intro i _ hne
            have hne1 : i.1 ≠ j := fun h ↦ hne (Subtype.ext h)
            simp [DirectSum.of_apply, hne1]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · have hsub : Subsingleton (ZMod (p j ^ e j)) := by
            have hle : p j ^ e j ≤ 1 := by omega
            have hpos : 0 < p j ^ e j := Nat.pos_of_ne_zero (NeZero.ne _)
            have heq1 : p j ^ e j = 1 := by omega
            rw [heq1]; infer_instance
          exact Subsingleton.elim _ _
      right_inv := fun f ↦ by
        ext i
        simp only [DirectSum.sum_apply]
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hne
          have hne1 : k.1 ≠ i.1 := fun h ↦ hne (Subtype.ext h)
          simp [DirectSum.of_apply, hne1]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      map_add' := fun d₁ d₂ ↦ by ext i; simp }
  let eG : G ≃* (∀ i : ι₀, Multiplicative (ZMod (p i.1 ^ e i.1))) :=
    { toFun := fun g i ↦ Multiplicative.ofAdd (eDS (heq (Additive.ofMul g)) i)
      invFun := fun f ↦ Additive.toMul (heq.symm (eDS.symm fun i ↦ Multiplicative.toAdd (f i)))
      left_inv := fun g ↦ by simp
      right_inv := fun f ↦ by simp
      map_mul' := fun g₁ g₂ ↦ by ext i; simp [map_add] }
  let eHom : (G →* ℂˣ) ≃ (∀ i : ι₀, (Multiplicative (ZMod (p i.1 ^ e i.1)) →* ℂˣ)) :=
    { toFun := fun χ i ↦
        { toFun := fun x ↦ χ (eG.symm fun j ↦ if h : j = i then h ▸ x else 1)
          map_one' := by
            have : (fun j : ι₀ ↦ if h : j = i then h ▸ (1 : Multiplicative (ZMod (p i.1 ^ e i.1)))
                else 1) = 1 := by
              ext j; by_cases h : j = i
              · subst h; simp
              · simp [h]
            simp [this]
          map_mul' := fun x y ↦ by
            rw [← map_mul]
            congr 1
            rw [← map_mul]
            congr 1
            ext j; by_cases h : j = i
            · subst h; simp
            · simp [h] }
      invFun := fun ψ ↦
        { toFun := fun g ↦ ∏ i : ι₀, ψ i (eG g i)
          map_one' := by simp
          map_mul' := fun g₁ g₂ ↦ by simp [Finset.prod_mul_distrib] }
      left_inv := fun χ ↦ by
        ext g
        simp only [MonoidHom.coe_mk, OneHom.coe_mk]
        have hdecomp : g = ∏ i : ι₀, eG.symm (fun j ↦ if h : j = i then h ▸ eG g i else 1) := by
          apply eG.injective
          rw [map_prod]
          ext j
          rw [Finset.prod_apply]
          simp only [eG.apply_symm_apply]
          rw [Finset.prod_eq_single j]
          · simp
          · intro k _ hne; simp [dite_eq_right_iff.mpr fun h ↦ absurd h hne.symm]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        conv_rhs => rw [hdecomp, map_prod]
      right_inv := fun ψ ↦ by
        refine funext fun i ↦ DFunLike.ext _ _ fun x ↦ ?_
        simp only [MonoidHom.coe_mk, OneHom.coe_mk, eG.apply_symm_apply]
        rw [Finset.prod_eq_single i]
        · simp
        · intro k _ hne; simp [dite_eq_right_iff.mpr fun h ↦ absurd h hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm }
  have hcard : Nat.card (G →* ℂˣ) = Nat.card G := by
    rw [Nat.card_congr eHom, Nat.card_pi, Nat.card_congr eG.toEquiv, Nat.card_pi]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hpos : 0 < p i.1 ^ e i.1 := Nat.pos_of_ne_zero (NeZero.ne _)
    rw [(zmod_hom_card_and_sep hpos).1, Nat.card_congr Multiplicative.toAdd,
      Nat.card_eq_fintype_card, ZMod.card]
  refine ⟨hcard, fun g hg ↦ ?_⟩
  have hne1 : eG g ≠ 1 := fun h ↦ hg (eG.injective (h.trans (map_one eG).symm))
  obtain ⟨i, hi⟩ : ∃ i : ι₀, eG g i ≠ 1 := by
    by_contra h
    push Not at h
    exact hne1 (funext h)
  obtain ⟨φ, hφ⟩ := (zmod_hom_card_and_sep (Nat.pos_of_ne_zero (NeZero.ne (p i.1 ^ e i.1)))).2
    (eG g i) hi
  refine ⟨eHom.symm fun j ↦ if h : j = i then h ▸ φ else 1, ?_⟩
  simp only [eHom, Equiv.coe_fn_symm_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [Finset.prod_eq_single i]
  · simpa using hφ
  · intro k _ hne; simp [dite_eq_right_iff.mpr fun h ↦ absurd h hne]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma sum_hom_eq_ite {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (g : G) :
    let _ : Fintype (G →* ℂˣ) := Fintype.ofFinite _
    ∑ χ : G →* ℂˣ, (χ g : ℂ) = if g = 1 then (Fintype.card G : ℂ) else 0 := by
  classical
  let _ : Fintype (G →* ℂˣ) := Fintype.ofFinite _
  by_cases hg : g = 1
  · subst hg
    simp only [map_one, Units.val_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      ite_true]
    exact_mod_cast (Nat.card_eq_fintype_card (α := G →* ℂˣ)).symm.trans
      ((finite_commGroup_hom_card_and_sep G).1.trans Nat.card_eq_fintype_card)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hg]
    obtain ⟨χ₀, hχ₀⟩ := (finite_commGroup_hom_card_and_sep G).2 g hg
    have hmul : (χ₀ g : ℂ) * ∑ χ : G →* ℂˣ, (χ g : ℂ) = ∑ χ : G →* ℂˣ, (χ g : ℂ) := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft χ₀) _ _ fun χ ↦ ?_
      simp [MonoidHom.mul_apply, Units.val_mul]
    have hne : (χ₀ g : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ hχ₀ (Units.ext h)
    exact mul_left_cancel₀ hne (by linear_combination hmul)

end CharacterOrthogonality

/-! ### Ideal-count bridge, character orthogonality, and Abel summation -/

section IdealCountAndAbel

/-- Express `rayClassIdealCountingFunction 𝔪 c x` (for $x \ge 0$) as the partial sum of the
norm-grouped ray-class ideal indicator `normCoeff K (rayClassCoeff 𝔪 c)`. -/
theorem rayClassIdealCountingFunction_eq_sum_Icc_normCoeff
    {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K) (c : RayClassGroup 𝔪)
    {x : ℝ} (hx : 0 ≤ x) :
    (rayClassIdealCountingFunction 𝔪 c x : ℂ) =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (normCoeff K (rayClassCoeff 𝔪 c)) n := by
  classical
  have hLHS_card : rayClassIdealCountingFunction 𝔪 c x =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ∑ I ∈ normFiber K n,
        (if ∃ (hI : 𝔪.IsCoprimeTo (I : Ideal (𝓞 K))),
            idealClass 𝔪 ⟨I, Modulus.mem_integralIdealsPrimeTo.mpr hI⟩ = c then 1 else 0) := by
    rw [rayClassIdealCountingFunction_def]
    have hcard_sum : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊,
        (∑ I ∈ normFiber K n, if ∃ (hI : 𝔪.IsCoprimeTo (I : Ideal (𝓞 K))),
            idealClass 𝔪 ⟨I, Modulus.mem_integralIdealsPrimeTo.mpr hI⟩ = c then 1 else 0) =
          (Finset.filter (fun I : (Ideal (𝓞 K))⁰ ↦
            ∃ (hI : 𝔪.IsCoprimeTo (I : Ideal (𝓞 K))),
              idealClass 𝔪 ⟨I, Modulus.mem_integralIdealsPrimeTo.mpr hI⟩ = c)
            (normFiber K n)).card := fun n _ ↦ by
      simp only [Finset.sum_boole, Nat.cast_id]
    rw [Finset.sum_congr rfl hcard_sum]
    have hdisj : (Finset.Icc 1 ⌊x⌋₊ : Set ℕ).PairwiseDisjoint (fun n ↦
        (normFiber K n).filter (fun I : (Ideal (𝓞 K))⁰ ↦
          ∃ (hI : 𝔪.IsCoprimeTo (I : Ideal (𝓞 K))),
            idealClass 𝔪 ⟨I, Modulus.mem_integralIdealsPrimeTo.mpr hI⟩ = c)) := by
      intro n₁ _ n₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro I h1 h2
      rw [Finset.mem_filter, mem_normFiber] at h1 h2
      exact hne (h1.1.symm.trans h2.1)
    rw [← Finset.card_biUnion hdisj]
    let S := (Finset.Icc 1 ⌊x⌋₊).biUnion (fun n ↦
      (normFiber K n).filter (fun I : (Ideal (𝓞 K))⁰ ↦
        ∃ (hI : 𝔪.IsCoprimeTo (I : Ideal (𝓞 K))),
          idealClass 𝔪 ⟨I, Modulus.mem_integralIdealsPrimeTo.mpr hI⟩ = c))
    let e : {I : integralIdealsPrimeTo 𝔪 //
        idealClass 𝔪 I = c ∧ (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ x} ≃ ↥S :=
      { toFun := fun I ↦
          let I₀ : (Ideal (𝓞 K))⁰ := ⟨I.1.1, mem_nonZeroDivisors_of_ne_zero
            (Modulus.isCoprimeTo_iff.mp (Modulus.mem_integralIdealsPrimeTo.mp I.1.2)).1⟩
          ⟨I₀, Finset.mem_biUnion.mpr ⟨Ideal.absNorm (I₀ : Ideal (𝓞 K)),
            Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt (Ideal.absNorm_pos_of_nonZeroDivisors I₀),
              (Nat.le_floor_iff hx).mpr I.2.2⟩,
            Finset.mem_filter.mpr ⟨(mem_normFiber K).mpr rfl,
              Modulus.mem_integralIdealsPrimeTo.mp I.1.2, I.2.1⟩⟩⟩
        invFun := fun I ↦
          let hm := Finset.mem_biUnion.mp I.2
          let hflt := (Finset.mem_filter.mp hm.choose_spec.2).2
          ⟨⟨I.1.1, Modulus.mem_integralIdealsPrimeTo.mpr hflt.choose⟩,
            ⟨hflt.choose_spec, by
              have hnorm : Ideal.absNorm (I.1 : Ideal (𝓞 K)) = hm.choose :=
                (mem_normFiber K).mp (Finset.mem_filter.mp hm.choose_spec.2).1
              change (Ideal.absNorm (I.1 : Ideal (𝓞 K)) : ℝ) ≤ x
              rw [hnorm]
              exact (Nat.cast_le.mpr (Finset.mem_Icc.mp hm.choose_spec.1).2).trans
                (Nat.floor_le hx)⟩⟩
        left_inv := fun I ↦ by ext; rfl
        right_inv := fun I ↦ by ext1; ext1; rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [hLHS_card]
  push_cast
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [normCoeff_eq_sum_normFiber]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [rayClassCoeff_apply]

/-- When `𝔪.support = ∅`, the ray-class Dirichlet coefficient `normCoeff K (rayClassCoeff 𝔪 c) n`
equals the average over `χ : RayClassCharacter 𝔪` of
`(χ c)⁻¹ * (normCoeff K χ.toUnitaryIdealWeight.toIdealArithmeticFunction) n`. -/
theorem rayClassCharacter_normCoeff_orthog
    {K : Type*} [Field K] [NumberField K] {𝔪 : Modulus K} (hsupp : 𝔪.support = ∅)
    (c : RayClassGroup 𝔪) (n : ℕ) :
    let _ : Fintype (RayClassGroup 𝔪) := Fintype.ofFinite _
    let _ : Fintype (RayClassCharacter 𝔪) := Fintype.ofFinite _
    ((Fintype.card (RayClassGroup 𝔪) : ℂ))⁻¹ *
        ∑ χ : RayClassCharacter 𝔪,
          ((χ c : ℂ)⁻¹ * (normCoeff K χ.toUnitaryIdealWeight.toIdealArithmeticFunction) n) =
      (normCoeff K (rayClassCoeff 𝔪 c)) n := by
  classical
  let _ : Fintype (RayClassGroup 𝔪) := Fintype.ofFinite _
  let _ : Fintype (RayClassCharacter 𝔪) := Fintype.ofFinite _
  simp_rw [normCoeff_eq_sum_normFiber]
  rw [Finset.mul_sum]
  calc ∑ χ : RayClassCharacter 𝔪,
        ((Fintype.card (RayClassGroup 𝔪) : ℂ))⁻¹ *
          ((χ c : ℂ)⁻¹ * ∑ I ∈ normFiber K n,
            (χ.toUnitaryIdealWeight.toIdealArithmeticFunction I : ℂ))
      = ∑ χ : RayClassCharacter 𝔪, ∑ I ∈ normFiber K n,
          ((Fintype.card (RayClassGroup 𝔪) : ℂ))⁻¹ *
            ((χ c : ℂ)⁻¹ * (χ.toUnitaryIdealWeight.toIdealArithmeticFunction I : ℂ)) := by
        refine Finset.sum_congr rfl fun χ _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
    _ = ∑ I ∈ normFiber K n, ∑ χ : RayClassCharacter 𝔪,
          ((Fintype.card (RayClassGroup 𝔪) : ℂ))⁻¹ *
            ((χ c : ℂ)⁻¹ * (χ.toUnitaryIdealWeight.toIdealArithmeticFunction I : ℂ)) :=
        Finset.sum_comm
    _ = ∑ I ∈ normFiber K n, (rayClassCoeff 𝔪 c I : ℂ) := by
        refine Finset.sum_congr rfl fun I _ ↦ ?_
        rw [← Finset.mul_sum]
        have hI_cop : 𝔪.IsCoprimeTo (I : Ideal (𝓞 K)) :=
          Modulus.isCoprimeTo_iff.mpr ⟨mem_nonZeroDivisors_iff_ne_zero.mp I.2,
            fun v hv ↦ by simp [hsupp] at hv⟩
        have hχ_eval (χ : RayClassCharacter 𝔪) :
            (χ.toUnitaryIdealWeight.toIdealArithmeticFunction I : ℂ) =
              (χ (idealClass 𝔪 ⟨I, Modulus.mem_integralIdealsPrimeTo.mpr hI_cop⟩) : ℂ) := by
          rw [UnitaryIdealWeight.toIdealArithmeticFunction_apply]
          have hI_prime : (I : Ideal (𝓞 K)).IsPrimeTo ↑𝔪.support :=
            Ideal.isPrimeTo_iff.mpr ⟨mem_nonZeroDivisors_iff_ne_zero.mp I.2,
              fun v hv ↦ by simp [hsupp] at hv⟩
          rw [RayClassCharacter.val_toUnitaryIdealWeight,
            RayClassCharacter.toMultiplicativeIdealWeight_apply_of_isPrimeTo χ hI_prime,
            RayClassCharacter.onIdeals_apply]
        simp_rw [hχ_eval]
        have hsum_eq : ∑ χ : RayClassCharacter 𝔪,
            (χ c : ℂ)⁻¹ * (χ (idealClass 𝔪 ⟨I, Modulus.mem_integralIdealsPrimeTo.mpr hI_cop⟩) : ℂ) =
            ∑ χ : RayClassCharacter 𝔪,
              (χ (c⁻¹ * idealClass 𝔪 ⟨I, Modulus.mem_integralIdealsPrimeTo.mpr hI_cop⟩) : ℂ) := by
          refine Finset.sum_congr rfl fun χ _ ↦ ?_
          rw [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val]
        rw [hsum_eq, sum_hom_eq_ite]
        have hrc : (rayClassCoeff 𝔪 c I : ℂ) =
            if c⁻¹ * idealClass 𝔪 ⟨I, Modulus.mem_integralIdealsPrimeTo.mpr hI_cop⟩ = 1
            then 1 else 0 := by
          rw [rayClassCoeff_apply]
          have hiff : (∃ hI : 𝔪.IsCoprimeTo (I : Ideal (𝓞 K)),
              idealClass 𝔪 ⟨I, Modulus.mem_integralIdealsPrimeTo.mpr hI⟩ = c) ↔
              c⁻¹ * idealClass 𝔪 ⟨I, Modulus.mem_integralIdealsPrimeTo.mpr hI_cop⟩ = 1 := by
            constructor
            · rintro ⟨_, hc⟩; rw [hc, inv_mul_cancel]
            · intro h1; refine ⟨hI_cop, ?_⟩; exact (inv_mul_eq_one.mp h1).symm
          split_ifs with h1 <;> simp_all
        rw [hrc]
        have hcard_ne : (Fintype.card (RayClassGroup 𝔪) : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
        split_ifs <;> simp [hcard_ne]

/-- Norm bound for the Dirichlet coefficients of a ray-class character with `𝔪.support = ∅`
against `dedekindZetaCoeff K n`. -/
theorem norm_normCoeff_char_le_dedekind
    {K : Type*} [Field K] [NumberField K] {𝔪 : Modulus K} (hsupp : 𝔪.support = ∅)
    (χ : RayClassCharacter 𝔪) (n : ℕ) :
    ‖(normCoeff K χ.toUnitaryIdealWeight.toIdealArithmeticFunction) n‖ ≤
      (dedekindZetaCoeff K n : ℝ) := by
  by_cases hn : n = 0
  · subst hn
    have hzero : normFiber K 0 = ∅ := by
      ext I
      simp only [mem_normFiber, (Ideal.absNorm_pos_of_nonZeroDivisors I).ne', false_iff]
      simp
    rw [normCoeff_eq_sum_normFiber, hzero, Finset.sum_empty, norm_zero]
    exact Nat.cast_nonneg _
  · rw [normCoeff_eq_sum_normFiber]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ I ∈ normFiber K n,
        ‖χ.toUnitaryIdealWeight.toIdealArithmeticFunction I‖ ≤ (1 : ℝ) := fun I _ ↦ by
      rw [UnitaryIdealWeight.toIdealArithmeticFunction_apply]
      have hI : (I : Ideal (𝓞 K)).IsPrimeTo ↑𝔪.support :=
        Ideal.isPrimeTo_iff.mpr ⟨mem_nonZeroDivisors_iff_ne_zero.mp I.2,
          fun v hv ↦ by simp [hsupp] at hv⟩
      rw [RayClassCharacter.val_toUnitaryIdealWeight,
        RayClassCharacter.toMultiplicativeIdealWeight_apply_of_isPrimeTo χ hI,
        RayClassCharacter.onIdeals_apply]
      let _ : Fintype (RayClassGroup 𝔪) := Fintype.ofFinite _
      let J : integralIdealsPrimeTo 𝔪 := ⟨I, Modulus.mem_integralIdealsPrimeTo.mpr
        (Modulus.isCoprimeTo_iff.mpr ⟨mem_nonZeroDivisors_iff_ne_zero.mp I.2,
          fun v hv ↦ by simp [hsupp] at hv⟩)⟩
      have hpow : (χ (idealClass 𝔪 J) : ℂ) ^ Fintype.card (RayClassGroup 𝔪) = 1 := by
        rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one, map_one, Units.val_one]
      have hnorm_pow : ‖(χ (idealClass 𝔪 J) : ℂ)‖ ^ Fintype.card (RayClassGroup 𝔪) = 1 := by
        rw [← norm_pow, hpow, norm_one]
      by_contra hgt
      push Not at hgt
      have h1 : (1 : ℝ) < ‖(χ (idealClass 𝔪 J) : ℂ)‖ ^ Fintype.card (RayClassGroup 𝔪) :=
        one_lt_pow₀ hgt Fintype.card_pos.ne'
      linarith only [hnorm_pow, h1]
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_normFiber_eq_dedekindZetaCoeff K hn]

/-- The $0$-th Dirichlet coefficient of any ray-class character vanishes. -/
theorem normCoeff_char_zero {K : Type*} [Field K] [NumberField K]
    {𝔪 : Modulus K} (χ : RayClassCharacter 𝔪) :
    (normCoeff K χ.toUnitaryIdealWeight.toIdealArithmeticFunction) 0 = 0 := by
  have hzero : normFiber K 0 = ∅ := by
    ext I
    simp only [mem_normFiber, (Ideal.absNorm_pos_of_nonZeroDivisors I).ne', false_iff]
    simp
  rw [normCoeff_eq_sum_normFiber, hzero, Finset.sum_empty]

/-- Linear upper bound on partial sums of `dedekindZetaCoeff K n`. -/
theorem exists_sum_dedekindZetaCoeff_Icc_le (K : Type*) [Field K] [NumberField K] :
    ∃ C_K : ℝ, 0 < C_K ∧ ∀ M : ℕ,
      ∑ n ∈ Finset.Icc 1 M, (dedekindZetaCoeff K n : ℝ) ≤ C_K * (M : ℝ) := by
  obtain ⟨b⟩ := TauCeti.idealCount_linearBounds K
  refine ⟨b.upper, b.upper_pos, fun M ↦ ?_⟩
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · have hM1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM
    have hcard := b.card_le (M : ℝ) hM1
    have hsum_eq : (∑ n ∈ Finset.Icc 1 M, (dedekindZetaCoeff K n : ℝ)) =
        (Nat.card {I : (Ideal (𝓞 K))⁰ // (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ M} : ℝ) := by
      rw [← Nat.cast_sum]
      congr 1
      have hdisj : (Finset.Icc 1 M : Set ℕ).PairwiseDisjoint (normFiber K) := by
        intro n₁ _ n₂ _ hne
        change Disjoint (normFiber K n₁) (normFiber K n₂)
        rw [Finset.disjoint_left]
        intro I h1 h2
        rw [mem_normFiber] at h1 h2
        exact hne (h1.symm.trans h2)
      have hcard_eq : ∀ n ∈ Finset.Icc 1 M, dedekindZetaCoeff K n = (normFiber K n).card :=
        fun n hn ↦ (card_normFiber_eq_dedekindZetaCoeff K
          (by have := (Finset.mem_Icc.mp hn).1; omega : n ≠ 0)).symm
      rw [Finset.sum_congr rfl hcard_eq, ← Finset.card_biUnion hdisj]
      let e : {I : (Ideal (𝓞 K))⁰ // (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ M} ≃
          ↥((Finset.Icc 1 M).biUnion (normFiber K)) :=
        { toFun := fun I ↦ ⟨I.1, Finset.mem_biUnion.mpr ⟨Ideal.absNorm (I.1 : Ideal (𝓞 K)),
              Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt (Ideal.absNorm_pos_of_nonZeroDivisors _),
                by exact_mod_cast I.2⟩,
              (mem_normFiber K).mpr rfl⟩⟩
          invFun := fun I ↦ ⟨I.1, by
            have hm := Finset.mem_biUnion.mp I.2
            have hnorm := (mem_normFiber K).mp hm.choose_spec.2
            exact_mod_cast (by rw [hnorm]; exact (Finset.mem_Icc.mp hm.choose_spec.1).2)⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
      exact (Nat.card_congr e).symm
    exact hsum_eq ▸ hcard

/-- General Abel partial-summation upper bound on `Finset.Ioc A B` against a nonincreasing,
nonnegative weight `f`. -/
theorem abel_sum_Ioc_le {a : ℕ → ℝ} {C : ℝ}
    (ha_nn : ∀ n, 0 ≤ a n) (hS_bd : ∀ M : ℕ, ∑ n ∈ Finset.Icc 1 M, a n ≤ C * (M : ℝ))
    {f : ℝ → ℝ} (hf_nn : ∀ t : ℝ, 1 ≤ t → 0 ≤ f t) (hf_anti : AntitoneOn f (Set.Ici 1))
    {A B : ℕ} (hAB : A < B) :
    ∑ n ∈ Finset.Ioc A B, a n * f n ≤
      C * (((A + 1 : ℕ) : ℝ) * f (A + 1 : ℕ) + ∑ n ∈ Finset.Ioc (A + 1) B, f n) := by
  let S (k : ℕ) : ℝ := ∑ j ∈ Finset.Icc 1 k, a j
  have hS_step (k : ℕ) (hk : 1 ≤ k) : a k = S k - S (k - 1) := by
    dsimp only [S]
    have hIcc : Finset.Icc 1 k = Finset.Icc 1 ((k - 1) + 1) := by congr 1; omega
    rw [hIcc, Finset.sum_Icc_succ_top (by omega : 1 ≤ (k - 1) + 1)]
    have h1 : (k - 1) + 1 = k := by omega
    rw [h1]
    ring
  have hS_nn (k : ℕ) : 0 ≤ S k := Finset.sum_nonneg fun j _ ↦ ha_nn j
  have htele : ∑ n ∈ Finset.Ioc A B, a n * f n =
      S B * f B - S A * f ((A + 1 : ℕ) : ℝ) +
        ∑ n ∈ Finset.Ico (A + 1) B, S n * (f n - f ((n + 1 : ℕ) : ℝ)) := by
    have hsplit : ∀ k : ℕ, A + 1 ≤ k →
        ∑ n ∈ Finset.Ioc A k, a n * f n =
          S k * f k - S A * f ((A + 1 : ℕ) : ℝ) +
            ∑ n ∈ Finset.Ico (A + 1) k, S n * (f n - f ((n + 1 : ℕ) : ℝ)) := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base =>
          rw [show Finset.Ioc A (A + 1) = {A + 1} by ext m; simp, Finset.sum_singleton,
            Finset.Ico_self, Finset.sum_empty, add_zero, hS_step (A + 1) (by omega),
            Nat.add_sub_cancel]
          ring
      | succ k hk ih =>
          have hIoc1 : Finset.Ioc A (k + 1) = Finset.Icc (A + 1) (k + 1) := by
            ext m; simp
          have hIoc0 : Finset.Ioc A k = Finset.Icc (A + 1) k := by
            ext m; simp
          rw [hIoc1, Finset.sum_Icc_succ_top (by omega : A + 1 ≤ k + 1), ← hIoc0, ih,
            Finset.sum_Ico_succ_top hk, hS_step (k + 1) (by omega), Nat.add_sub_cancel]
          push_cast; ring
    exact hsplit B hAB
  have hbound1 : ∑ n ∈ Finset.Ioc A B, a n * f n ≤
      C * (B : ℝ) * f B +
        ∑ n ∈ Finset.Ico (A + 1) B, C * (n : ℝ) * (f n - f ((n + 1 : ℕ) : ℝ)) := by
    rw [htele]
    have hB1 : (1 : ℝ) ≤ (B : ℝ) := Nat.one_le_cast.mpr (by omega)
    have hA1 : (1 : ℝ) ≤ ((A + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
    have hSA_nn : 0 ≤ S A * f ((A + 1 : ℕ) : ℝ) := mul_nonneg (hS_nn A) (hf_nn _ hA1)
    have hterm_B : S B * f B ≤ C * (B : ℝ) * f B :=
      mul_le_mul_of_nonneg_right (hS_bd B) (hf_nn _ hB1)
    have hsum_le : ∑ n ∈ Finset.Ico (A + 1) B, S n * (f n - f ((n + 1 : ℕ) : ℝ)) ≤
        ∑ n ∈ Finset.Ico (A + 1) B, C * (n : ℝ) * (f n - f ((n + 1 : ℕ) : ℝ)) := by
      refine Finset.sum_le_sum fun n hn ↦ ?_
      have hn1 : 1 ≤ n := by have := (Finset.mem_Ico.mp hn).1; omega
      have hdiff_nn : 0 ≤ f n - f ((n + 1 : ℕ) : ℝ) :=
        sub_nonneg.mpr (hf_anti (Nat.one_le_cast.mpr hn1) (Nat.one_le_cast.mpr (by omega))
          (by exact_mod_cast Nat.le_succ n))
      exact mul_le_mul_of_nonneg_right (hS_bd n) hdiff_nn
    linarith only [hSA_nn, hterm_B, hsum_le]
  have hrhs_eq : C * (B : ℝ) * f B +
      ∑ n ∈ Finset.Ico (A + 1) B, C * (n : ℝ) * (f n - f ((n + 1 : ℕ) : ℝ)) =
      C * (((A + 1 : ℕ) : ℝ) * f (A + 1 : ℕ) + ∑ n ∈ Finset.Ioc (A + 1) B, f n) := by
    have hsum_id : ∀ k : ℕ, A + 1 ≤ k →
        (k : ℝ) * f k + ∑ n ∈ Finset.Ico (A + 1) k, (n : ℝ) * (f n - f ((n + 1 : ℕ) : ℝ)) =
          ((A + 1 : ℕ) : ℝ) * f (A + 1 : ℕ) + ∑ n ∈ Finset.Ioc (A + 1) k, f n := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
          have hIoc1 : Finset.Ioc (A + 1) (k + 1) = Finset.Icc (A + 2) (k + 1) := by
            ext m; simp; omega
          have hIoc0 : Finset.Ioc (A + 1) k = Finset.Icc (A + 2) k := by
            ext m; simp; omega
          rw [Finset.sum_Ico_succ_top hk, hIoc1,
            Finset.sum_Icc_succ_top (by omega : A + 2 ≤ k + 1), ← hIoc0]
          push_cast at ih ⊢
          linear_combination ih
    have hmul : C * (B : ℝ) * f B +
        ∑ n ∈ Finset.Ico (A + 1) B, C * (n : ℝ) * (f n - f ((n + 1 : ℕ) : ℝ)) =
        C * ((B : ℝ) * f B +
          ∑ n ∈ Finset.Ico (A + 1) B, (n : ℝ) * (f n - f ((n + 1 : ℕ) : ℝ))) := by
      rw [mul_add, Finset.mul_sum, mul_assoc]
      congr 1
      refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hmul, hsum_id B hAB]
  exact hbound1.trans_eq hrhs_eq

private lemma sum_Ioc_rpow_neg_le_integral {γ : ℝ} (hγ : 0 ≤ γ) {A B : ℕ} (hA : 1 ≤ A)
    (hAB : A ≤ B) :
    ∑ n ∈ Finset.Ioc A B, (n : ℝ) ^ (-γ) ≤ ∫ t in (A : ℝ)..(B : ℝ), t ^ (-γ) := by
  induction B, hAB using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
      have hk1 : 1 ≤ k := hA.trans hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
      have hterm : ((k + 1 : ℕ) : ℝ) ^ (-γ) ≤ ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), t ^ (-γ) := by
        have hint : IntervalIntegrable (fun t : ℝ ↦ t ^ (-γ)) volume k ((k + 1 : ℕ) : ℝ) := by
          refine ContinuousOn.intervalIntegrable ?_
          rw [Set.uIcc_of_le (by exact_mod_cast Nat.le_succ k)]
          exact ContinuousOn.rpow continuousOn_id continuousOn_const fun t ht ↦
            Or.inl (lt_of_lt_of_le hk_pos ht.1).ne'
        have hconst : ∫ _t in (k : ℝ)..((k + 1 : ℕ) : ℝ), ((k + 1 : ℕ) : ℝ) ^ (-γ) =
            ((k + 1 : ℕ) : ℝ) ^ (-γ) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          push_cast; ring
        rw [← hconst]
        refine intervalIntegral.integral_mono_on (by exact_mod_cast Nat.le_succ k)
          intervalIntegrable_const hint fun t ht ↦ ?_
        exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hk_pos ht.1) ht.2 (by linarith)
      have hint_Ak : IntervalIntegrable (fun t : ℝ ↦ t ^ (-γ)) volume A k := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le (by exact_mod_cast hk)]
        exact ContinuousOn.rpow continuousOn_id continuousOn_const fun t ht ↦
          Or.inl (lt_of_lt_of_le (Nat.cast_pos.mpr hA) ht.1).ne'
      have hint_kk1 : IntervalIntegrable (fun t : ℝ ↦ t ^ (-γ)) volume k ((k + 1 : ℕ) : ℝ) := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le (by exact_mod_cast Nat.le_succ k)]
        exact ContinuousOn.rpow continuousOn_id continuousOn_const fun t ht ↦
          Or.inl (lt_of_lt_of_le hk_pos ht.1).ne'
      have hIoc1 : Finset.Ioc A (k + 1) = Finset.Icc (A + 1) (k + 1) := by ext m; simp
      have hIoc0 : Finset.Ioc A k = Finset.Icc (A + 1) k := by ext m; simp
      rw [hIoc1, Finset.sum_Icc_succ_top (by omega : A + 1 ≤ k + 1), ← hIoc0,
        ← intervalIntegral.integral_add_adjacent_intervals hint_Ak hint_kk1]
      linarith only [ih, hterm]

private lemma nonneg_of_sum_Icc_le {a : ℕ → ℝ} {C : ℝ}
    (ha_nn : ∀ n, 0 ≤ a n) (hS_bd : ∀ M : ℕ, ∑ n ∈ Finset.Icc 1 M, a n ≤ C * (M : ℝ)) :
    0 ≤ C := by
  have h1 := hS_bd 1
  have h2 : 0 ≤ ∑ n ∈ Finset.Icc 1 1, a n := Finset.sum_nonneg fun n _ ↦ ha_nn n
  simp only [Nat.cast_one, mul_one] at h1
  exact h2.trans h1

/-- Abel summation bound for $\sum_{1 \le n \le N} a_n n^{-\gamma}$ with $0 \le \gamma < 1$. -/
theorem abel_sum_Icc_rpow_neg_lt_one {a : ℕ → ℝ} {C : ℝ}
    (ha_nn : ∀ n, 0 ≤ a n) (hS_bd : ∀ M : ℕ, ∑ n ∈ Finset.Icc 1 M, a n ≤ C * (M : ℝ))
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, a n * (n : ℝ) ^ (-γ) ≤
      C * (1 + 1 / (1 - γ)) * (N : ℝ) ^ (1 - γ) := by
  have hC : 0 ≤ C := nonneg_of_sum_Icc_le ha_nn hS_bd
  have hIoc : Finset.Ioc 0 N = Finset.Icc 1 N := by ext n; simp; omega
  have hf_anti : AntitoneOn (fun t : ℝ ↦ t ^ (-γ)) (Set.Ici 1) := fun s hs t ht hst ↦
    Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le zero_lt_one hs) hst (by linarith)
  have hab := abel_sum_Ioc_le ha_nn hS_bd (fun t ht ↦ Real.rpow_nonneg (by linarith) _) hf_anti
    (by omega : 0 < N)
  rw [hIoc, Nat.zero_add] at hab
  simp only [Nat.cast_one, Real.one_rpow, one_mul] at hab
  have hint_le : ∑ n ∈ Finset.Ioc 1 N, (n : ℝ) ^ (-γ) ≤ (N : ℝ) ^ (1 - γ) / (1 - γ) := by
    refine (sum_Ioc_rpow_neg_le_integral hγ0 le_rfl hN).trans ?_
    rw [integral_rpow (Or.inr ⟨by linarith, fun h0 ↦ by
      rw [Nat.cast_one, Set.uIcc_of_le (Nat.one_le_cast.mpr hN)] at h0; linarith [h0.1]⟩)]
    have hsub : -γ + 1 = 1 - γ := by ring
    rw [hsub, Nat.cast_one, Real.one_rpow]
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  have h1_le : (1 : ℝ) ≤ (N : ℝ) ^ (1 - γ) :=
    Real.one_le_rpow (Nat.one_le_cast.mpr hN) (by linarith)
  refine hab.trans ?_
  calc C * (1 + ∑ n ∈ Finset.Ioc 1 N, (n : ℝ) ^ (-γ))
      ≤ C * ((N : ℝ) ^ (1 - γ) + (N : ℝ) ^ (1 - γ) / (1 - γ)) := by gcongr
    _ = C * (1 + 1 / (1 - γ)) * (N : ℝ) ^ (1 - γ) := by ring

/-- Abel summation bound for $\sum_{1 \le n \le N} a_n / n$. -/
theorem abel_sum_Icc_inv_le {a : ℕ → ℝ} {C : ℝ}
    (ha_nn : ∀ n, 0 ≤ a n) (hS_bd : ∀ M : ℕ, ∑ n ∈ Finset.Icc 1 M, a n ≤ C * (M : ℝ))
    {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, a n * (n : ℝ)⁻¹ ≤ C * (1 + Real.log N) := by
  have hC : 0 ≤ C := nonneg_of_sum_Icc_le ha_nn hS_bd
  have hIoc : Finset.Ioc 0 N = Finset.Icc 1 N := by ext n; simp; omega
  have hf_anti : AntitoneOn (fun t : ℝ ↦ t ^ (-1 : ℝ)) (Set.Ici 1) := fun s hs t ht hst ↦
    Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le zero_lt_one hs) hst (by norm_num)
  have hab := abel_sum_Ioc_le ha_nn hS_bd (fun t ht ↦ Real.rpow_nonneg (by linarith) _) hf_anti
    (by omega : 0 < N)
  rw [hIoc, Nat.zero_add] at hab
  simp only [Nat.cast_one, Real.one_rpow, one_mul] at hab
  have heq : ∑ n ∈ Finset.Icc 1 N, a n * (n : ℝ)⁻¹ =
      ∑ n ∈ Finset.Icc 1 N, a n * (n : ℝ) ^ (-1 : ℝ) :=
    Finset.sum_congr rfl fun n _ ↦ by rw [Real.rpow_neg_one]
  rw [heq]
  have hint_le : ∑ n ∈ Finset.Ioc 1 N, (n : ℝ) ^ (-1 : ℝ) ≤ Real.log N := by
    refine (sum_Ioc_rpow_neg_le_integral zero_le_one le_rfl hN).trans ?_
    have hint_inv : ∫ t in (1 : ℝ)..(N : ℝ), t ^ (-1 : ℝ) = Real.log ((N : ℝ) / 1) := by
      simpa [Real.rpow_neg_one] using integral_inv_of_pos zero_lt_one (Nat.cast_pos.mpr hN)
    rw [Nat.cast_one, hint_inv, div_one]
  exact hab.trans (mul_le_mul_of_nonneg_left (by linarith only [hint_le]) hC)

/-- Abel summation tail bound and summability for $\sum_{n > N} a_n n^{-\gamma}$ with $\gamma > 1$.
-/
theorem abel_tsum_tail_rpow_neg_le {a : ℕ → ℝ} {C : ℝ}
    (ha_nn : ∀ n, 0 ≤ a n) (hS_bd : ∀ M : ℕ, ∑ n ∈ Finset.Icc 1 M, a n ≤ C * (M : ℝ))
    {γ : ℝ} (hγ : 1 < γ) {N : ℕ} (hN : 1 ≤ N) :
    Summable (fun n : ℕ ↦ if N < n then a n * (n : ℝ) ^ (-γ) else 0) ∧
      ∑' n : ℕ, (if N < n then a n * (n : ℝ) ^ (-γ) else 0) ≤
        C * (2 + 1 / (γ - 1)) * (N : ℝ) ^ (1 - γ) := by
  have hC : 0 ≤ C := nonneg_of_sum_Icc_le ha_nn hS_bd
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hf_anti : AntitoneOn (fun t : ℝ ↦ t ^ (-γ)) (Set.Ici 1) := fun s hs t ht hst ↦
    Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le zero_lt_one hs) hst (by linarith)
  have hpartial : ∀ M : ℕ, N < M →
      ∑ n ∈ Finset.Ioc N M, a n * (n : ℝ) ^ (-γ) ≤
        C * (2 + 1 / (γ - 1)) * (N : ℝ) ^ (1 - γ) := fun M hNM ↦ by
    have hab := abel_sum_Ioc_le ha_nn hS_bd (fun t ht ↦ Real.rpow_nonneg (by linarith) _) hf_anti
      hNM
    have hint_le : ∑ n ∈ Finset.Ioc (N + 1) M, (n : ℝ) ^ (-γ) ≤
        (N : ℝ) ^ (1 - γ) / (γ - 1) := by
      refine (sum_Ioc_rpow_neg_le_integral (by linarith) (by omega : 1 ≤ N + 1) hNM).trans ?_
      rw [integral_rpow (Or.inr ⟨by linarith, fun h0 ↦ by
        rw [Set.uIcc_of_le (Nat.cast_le.mpr (by omega : N + 1 ≤ M))] at h0
        linarith [h0.1, show (0 : ℝ) < ((N + 1 : ℕ) : ℝ) by positivity]⟩)]
      rw [show (-γ + 1 : ℝ) = -(γ - 1) by ring, show (1 - γ : ℝ) = -(γ - 1) by ring]
      have hM_nn : 0 ≤ (M : ℝ) ^ (-(γ - 1)) := Real.rpow_nonneg (Nat.cast_nonneg M) _
      have hdiv_le : ((M : ℝ) ^ (-(γ - 1)) - ((N + 1 : ℕ) : ℝ) ^ (-(γ - 1))) / (-(γ - 1)) ≤
          ((N + 1 : ℕ) : ℝ) ^ (-(γ - 1)) / (γ - 1) := by
        rw [div_neg, ← neg_div, neg_sub]
        refine div_le_div_of_nonneg_right ?_ (by linarith)
        linarith only [hM_nn]
      have hN1_le : ((N + 1 : ℕ) : ℝ) ^ (-(γ - 1)) ≤ (N : ℝ) ^ (-(γ - 1)) :=
        Real.rpow_le_rpow_of_nonpos hN_pos (by exact_mod_cast Nat.le_succ N) (by linarith)
      exact hdiv_le.trans (div_le_div_of_nonneg_right hN1_le (by linarith))
    have hN1_term : ((N + 1 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ) ^ (-γ) ≤ 2 * (N : ℝ) ^ (1 - γ) := by
      have hpow_eq : ((N + 1 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ) ^ (-γ) =
          ((N + 1 : ℕ) : ℝ) ^ (1 - γ) := by
        nth_rw 1 [← Real.rpow_one ((N + 1 : ℕ) : ℝ)]
        rw [← Real.rpow_add (by positivity), sub_eq_add_neg]
      rw [hpow_eq]
      have hle : ((N + 1 : ℕ) : ℝ) ^ (1 - γ) ≤ (N : ℝ) ^ (1 - γ) :=
        Real.rpow_le_rpow_of_nonpos hN_pos (by exact_mod_cast Nat.le_succ N) (by linarith)
      linarith only [hle, Real.rpow_nonneg hN_pos.le (1 - γ)]
    calc ∑ n ∈ Finset.Ioc N M, a n * (n : ℝ) ^ (-γ)
        ≤ C * (((N + 1 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ) ^ (-γ) +
            ∑ n ∈ Finset.Ioc (N + 1) M, (n : ℝ) ^ (-γ)) := hab
      _ ≤ C * (2 * (N : ℝ) ^ (1 - γ) + (N : ℝ) ^ (1 - γ) / (γ - 1)) := by gcongr
      _ = C * (2 + 1 / (γ - 1)) * (N : ℝ) ^ (1 - γ) := by ring
  let g (n : ℕ) : ℝ := if N < n then a n * (n : ℝ) ^ (-γ) else 0
  have hg_nn (n : ℕ) : 0 ≤ g n := by
    dsimp only [g]; split_ifs
    · exact mul_nonneg (ha_nn n) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    · exact le_rfl
  have hfin_le : ∀ s : Finset ℕ, ∑ n ∈ s, g n ≤ C * (2 + 1 / (γ - 1)) * (N : ℝ) ^ (1 - γ) := by
    intro s
    let M := max (N + 1) (s.sup id)
    have hNM : N < M := lt_of_lt_of_le (Nat.lt_succ_self N) (le_max_left _ _)
    have hs_sub : s.filter (fun n ↦ N < n) ⊆ Finset.Ioc N M := fun n hn ↦ by
      rw [Finset.mem_filter] at hn
      exact Finset.mem_Ioc.mpr ⟨hn.2, le_trans (Finset.le_sup (f := id) hn.1) (le_max_right _ _)⟩
    calc ∑ n ∈ s, g n = ∑ n ∈ s.filter (fun n ↦ N < n), a n * (n : ℝ) ^ (-γ) := by
          dsimp only [g]
          rw [← Finset.sum_filter]
      _ ≤ ∑ n ∈ Finset.Ioc N M, a n * (n : ℝ) ^ (-γ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hs_sub fun n _ _ ↦
            mul_nonneg (ha_nn n) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      _ ≤ C * (2 + 1 / (γ - 1)) * (N : ℝ) ^ (1 - γ) := hpartial M hNM
  have hsum : Summable g := summable_of_sum_le hg_nn hfin_le
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfin_le⟩

end IdealCountAndAbel

end PaperLib.NumberField
