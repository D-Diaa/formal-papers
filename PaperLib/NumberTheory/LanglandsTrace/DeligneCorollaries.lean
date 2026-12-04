module

public import PaperLib.NumberTheory.LanglandsTrace.DeligneHyperKloosterman
public import Mathlib.FieldTheory.SplittingField.Construction

import Mathlib.FieldTheory.Finite.Extension
import TauCeti.GroupTheory.FiniteAbelian.CharacterOrthogonality
import TauCeti.NumberTheory.LegendreSymbol.AddCharacter

/-!
# Deligne Hyper-Kloosterman Corollaries, Mellin Uniqueness, and Sharpness Bridges

Under standard Lean axioms, foundational bridges, canonical finite-field splitting extensions,
suboptimal-exponent
refutations, and concrete composite/incomplete-inverse witnesses for hyper-Kloosterman sums,
together with standard consequences of `AddChar.deligne_hyperKloosterman_bound`.

## Main declarations

- Under standard Lean axioms, torus parameterization and Mellin–Gauss uniqueness:
  `Units.hyperbolaFinsetEquiv`, `Units.hyperbolaFinsetEquiv_apply`,
  `Units.hyperbolaFinsetEquiv_symm_apply`,
  `AddChar.eq_hyperKloostermanSum_of_sum_mul_mulChar_eq_gaussSum_pow`.
- Under standard Lean axioms, canonical degree-$m$ finite-field splitting extensions and
  suboptimal-exponent
  refutations:
  `AddChar.FqSplittingField`, `AddChar.algEquivFqSplittingField`,
  `AddChar.card_fqSplittingField`, `AddChar.finrank_fqSplittingField`,
  `AddChar.not_exists_suboptimal_exponent_bound_extensions`,
  `AddChar.not_exists_suboptimal_exponent_bound_primes`.
- Under standard Lean axioms, composite Weil and incomplete modular inverse witnesses:
  `Int.norm_kloostermanSum_le_card_divisors_mul_sqrt`, `Int.norm_kloostermanSum_six_le`,
  `Int.norm_kloostermanSum_fifteen_le`,
  `AddChar.norm_hyperKloostermanSum_two_zmod_squarefree_le_card_divisors`, `ZMod.modInvRep`,
  `ZMod.modInvRep_def`, `ZMod.modInvRep_cast_zmod`, `ZMod.modInvRep_mem_Ico`,
  `ZMod.mul_modInvRep_modEq_one`, `ZMod.incompleteInverseSum_eq_sum_exp_modInvRep`,
  `ZMod.norm_sum_Icc_exp_modInvRep_le_deligne`, `ZMod.norm_incompleteInverseSum_five_le`.
- Standard consequences of `AddChar.deligne_hyperKloosterman_bound`:
  `AddChar.norm_hyperKloostermanSum_inv_le_deligne`,
  `AddChar.norm_hyperKloostermanSum_mulShift_le_deligne`,
  `AddChar.norm_hyperKloostermanSum_ringEquiv_le_deligne`,
  `AddChar.norm_weightedHyperKloostermanSum_zmod_prime_le_deligne`,
  `AddChar.norm_weightedHyperKloostermanSum_comp_trace_le_deligne`,
  `AddChar.norm_weightedHyperKloostermanSum_comp_trace_le_finrank_rpow`,
  `AddChar.norm_hyperKloostermanSum_fqSplittingField_le_deligne`,
  `AddChar.sum_norm_hyperKloostermanSum_rpow_le_deligne`,
  `AddChar.exists_two_sided_deligne_witness`,
  `AddChar.norm_weightedHyperKloostermanSum_le_deligne_iff_ne_zero`.

## References

- P. Deligne, *Cohomologie étale (SGA 4½)*, Sommes trigonométriques, Lecture Notes in Math. 569,
  Springer, 1977, Théorème 7.1.3 & Corollaire 7.1.4, pp. 168–232.
- N. M. Katz, *Gauss Sums, Kloosterman Sums, and Monodromy Groups*, Ann. of Math. Stud. 116,
  Princeton Univ. Press, 1988.
-/

public section

open Finset

/-! ### 1. Under standard Lean axioms, torus parameterization and Mellin–Gauss convolution
uniqueness -/

section HyperbolaEquiv

variable {R : Type*} [CommRing R] [Fintype Rˣ] [DecidableEq Rˣ]

/-- Explicit torus parameterization `Units.hyperbolaFinset (n + 1) c ≃ (Fin n → Rˣ)` projecting a
constrained unit tuple $(u_0, \dots, u_n)$ with $\prod_{i=0}^n u_i = c$ onto its first $n$
coordinates $(u_0, \dots, u_{n-1})$, with inverse appending $c \cdot (\prod_{i=0}^{n-1} y_i)^{-1}$.
-/
def Units.hyperbolaFinsetEquiv (n : ℕ) (c : Rˣ) :
    Units.hyperbolaFinset (n + 1) c ≃ (Fin n → Rˣ) where
  toFun u i := u.1 i.castSucc
  invFun y :=
    ⟨Fin.snoc y (c * (∏ i : Fin n, y i)⁻¹), by
      rw [Units.mem_hyperbolaFinset, Fin.prod_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rw [mul_comm c, _root_.mul_inv_cancel_left]⟩
  left_inv u := by
    refine Subtype.ext (funext fun i ↦ ?_)
    dsimp only
    refine Fin.lastCases ?_ (fun j ↦ Fin.snoc_castSucc (α := fun _ ↦ Rˣ) _ _ j) i
    have hu : ∏ j : Fin (n + 1), u.1 j = c := (Units.mem_hyperbolaFinset).mp u.2
    rw [Fin.prod_univ_castSucc, mul_comm] at hu
    rw [Fin.snoc_last]
    exact (eq_mul_inv_of_mul_eq hu).symm
  right_inv y := funext fun i ↦ Fin.snoc_castSucc (α := fun _ ↦ Rˣ) _ _ i

/-- Coordinate projection evaluation of `Units.hyperbolaFinsetEquiv`. -/
@[simp, grind =]
theorem Units.hyperbolaFinsetEquiv_apply (n : ℕ) (c : Rˣ) (u : Units.hyperbolaFinset (n + 1) c)
    (i : Fin n) :
    Units.hyperbolaFinsetEquiv n c u i = u.1 i.castSucc := by
  rfl

/-- Inverse evaluation of `Units.hyperbolaFinsetEquiv` via `Fin.snoc`. -/
@[simp, grind =]
theorem Units.hyperbolaFinsetEquiv_symm_apply (n : ℕ) (c : Rˣ) (y : Fin n → Rˣ) :
    ((Units.hyperbolaFinsetEquiv n c).symm y : Fin (n + 1) → Rˣ) =
      Fin.snoc y (c * (∏ i : Fin n, y i)⁻¹) := by
  rfl

end HyperbolaEquiv

namespace AddChar

section MellinUniqueness

/-- **Mellin–Gauss convolution uniqueness (under standard Lean axioms)**: over any finite field
$F$, if
$f : F^\times \to \mathbb{C}$ satisfies
$\sum_{x \in F^\times} \chi(x) f(x) = g(\chi, \psi)^k$ for every multiplicative character
$\chi : F \to \mathbb{C}$, then $f = \mathrm{Kl}_k(\psi; \cdot)$. -/
theorem eq_hyperKloostermanSum_of_sum_mul_mulChar_eq_gaussSum_pow
    {F : Type*} [Field F] [Fintype F] [Fintype Fˣ]
    {ψ : AddChar F ℂ} {k : ℕ} {f : Fˣ → ℂ}
    (hmellin : ∀ χ : MulChar F ℂ, ∑ x : Fˣ, χ (x : F) * f x = gaussSum χ ψ ^ k) :
    f = hyperKloostermanSum ψ k := by
  classical
  have hexp : NeZero (Monoid.exponent Fˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have hexpC : NeZero ((Monoid.exponent Fˣ : ℕ) : ℂ) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne _)⟩
  have hQne : ((Fintype.card F : ℂ) - 1) ≠ 0 := by
    have hcard : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card (α := F)
    intro h0
    have hre := congrArg Complex.re h0
    simp at hre
    linarith
  funext c
  have hinv :
      ((Fintype.card F : ℂ) - 1) * f c =
        ∑ χ : MulChar F ℂ, χ⁻¹ (c : F) * ∑ x : Fˣ, χ (x : F) * f x := by
    simp_rw [mul_sum]
    rw [sum_comm]
    have horth (x : Fˣ) :
        ∑ χ : MulChar F ℂ, χ⁻¹ (c : F) * (χ (x : F) * f x) =
          if x = c then ((Fintype.card F : ℂ) - 1) * f x else 0 := by
      have hterm (χ : MulChar F ℂ) :
          χ⁻¹ (c : F) * (χ (x : F) * f x) =
            ((((MulChar.mulEquivToUnitHom χ c)⁻¹ : ℂˣ) : ℂ) *
              (((MulChar.mulEquivToUnitHom χ x : ℂˣ) : ℂ))) * f x := by
        rw [MulChar.inv_apply_eq_inv']
        simp [MulChar.mulEquivToUnitHom_apply, MulChar.coe_equivToUnitHom, mul_assoc]
      simp_rw [hterm, ← sum_mul]
      have hsum_char :
          (∑ χ : MulChar F ℂ, ((((MulChar.mulEquivToUnitHom χ c)⁻¹ : ℂˣ) : ℂ) *
              (((MulChar.mulEquivToUnitHom χ x : ℂˣ) : ℂ)))) =
            ∑ φ : Fˣ →* ℂˣ, (((φ c)⁻¹ : ℂˣ) : ℂ) * ((φ x : ℂˣ) : ℂ) :=
        Fintype.sum_equiv MulChar.mulEquivToUnitHom.toEquiv _ _ fun _ ↦ rfl
      rw [hsum_char, CommGroup.sum_inv_mul_monoidHom_apply_eq_ite]
      split_ifs with hxc
      · rw [Nat.card_units, Nat.card_eq_fintype_card]
        have hge : 1 ≤ Fintype.card F := Fintype.card_pos
        push_cast [hge]
        rfl
      · exact zero_mul _
    simp_rw [horth]
    simp only [sum_ite_eq', mem_univ, ↓reduceIte]
  have hcmul :
      ((Fintype.card F : ℂ) - 1) * f c =
        ((Fintype.card F : ℂ) - 1) * hyperKloostermanSum ψ k c := by
    rw [hinv]
    simp_rw [hmellin]
    exact (card_sub_one_mul_hyperKloostermanSum_eq_sum_gaussSum_pow ψ k c).symm
  exact mul_left_cancel₀ hQne hcmul

end MellinUniqueness

/-! ### 2. Canonical finite-field splitting extensions and suboptimal-exponent refutations -/

section FqSplittingExtensions

/-- Canonical degree-$m$ extension of a finite field $F$, defined as the splitting field
`Polynomial.SplittingField (Polynomial.X ^ (Fintype.card F ^ m) - Polynomial.X : Polynomial F)`. -/
noncomputable def FqSplittingField (F : Type*) [Field F] [Fintype F] (m : ℕ) : Type _ :=
  Polynomial.SplittingField (Polynomial.X ^ (Fintype.card F ^ m) - Polynomial.X : Polynomial F)

/-- Canonical `Field` structure on `AddChar.FqSplittingField F m`. -/
noncomputable instance instFieldFqSplittingField (F : Type*) [Field F] [Fintype F] (m : ℕ) :
    Field (FqSplittingField F m) :=
  inferInstanceAs
    (Field (Polynomial.SplittingField
      (Polynomial.X ^ (Fintype.card F ^ m) - Polynomial.X : Polynomial F)))

/-- Canonical `Algebra F` structure on `AddChar.FqSplittingField F m`. -/
noncomputable instance instAlgebraFqSplittingField (F : Type*) [Field F] [Fintype F] (m : ℕ) :
    Algebra F (FqSplittingField F m) :=
  inferInstanceAs
    (Algebra F (Polynomial.SplittingField
      (Polynomial.X ^ (Fintype.card F ^ m) - Polynomial.X : Polynomial F)))

/-- Finite-dimensionality of `AddChar.FqSplittingField F m` over $F$. -/
instance instModuleFiniteFqSplittingField (F : Type*) [Field F] [Fintype F] (m : ℕ) :
    Module.Finite F (FqSplittingField F m) :=
  inferInstanceAs
    (Module.Finite F (Polynomial.SplittingField
      (Polynomial.X ^ (Fintype.card F ^ m) - Polynomial.X : Polynomial F)))

/-- Splitting-field property of `AddChar.FqSplittingField F m` for $X^{|F|^m} - X$ over $F$. -/
instance instIsSplittingFieldFqSplittingField (F : Type*) [Field F] [Fintype F] (m : ℕ) :
    Polynomial.IsSplittingField F (FqSplittingField F m)
      (Polynomial.X ^ (Fintype.card F ^ m) - Polynomial.X : Polynomial F) :=
  inferInstanceAs
    (Polynomial.IsSplittingField F (Polynomial.SplittingField
      (Polynomial.X ^ (Fintype.card F ^ m) - Polynomial.X : Polynomial F)) _)

/-- Canonical `Fintype` instance on `AddChar.FqSplittingField F m`. -/
noncomputable instance instFintypeFqSplittingField (F : Type*) [Field F] [Fintype F] (m : ℕ) :
    Fintype (FqSplittingField F m) := by
  have : Finite (FqSplittingField F m) := Module.finite_of_finite F
  exact Fintype.ofFinite (FqSplittingField F m)

/-- Canonical `Fintype` instance on the unit group `(AddChar.FqSplittingField F m)ˣ`. -/
noncomputable instance instFintypeUnitsFqSplittingField (F : Type*) [Field F] [Fintype F]
    (m : ℕ) :
    Fintype (FqSplittingField F m)ˣ :=
  Fintype.ofFinite (FqSplittingField F m)ˣ

/-- Every finite extension $E / F$ of finite fields is $F$-algebra isomorphic to
`AddChar.FqSplittingField F (Module.finrank F E)`. -/
noncomputable def algEquivFqSplittingField (F E : Type*) [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E] :
    E ≃ₐ[F] FqSplittingField F (Module.finrank F E) := by
  have hcard : Fintype.card E = Fintype.card F ^ Module.finrank F E :=
    Module.card_eq_pow_finrank
  have hsplit : Polynomial.IsSplittingField F E
      (Polynomial.X ^ (Fintype.card F ^ Module.finrank F E) - Polynomial.X : Polynomial F) := by
    rw [← hcard]
    exact FiniteField.isSplittingField_sub E F
  exact Polynomial.IsSplittingField.algEquiv E
    (Polynomial.X ^ (Fintype.card F ^ Module.finrank F E) - Polynomial.X : Polynomial F)

/-- For every finite field $F$ and $m \ge 1$, `AddChar.FqSplittingField F m` has cardinality
$|F|^m$ (under standard Lean axioms). -/
theorem card_fqSplittingField (F : Type*) [Field F] [Fintype F] {m : ℕ} (hm : 1 ≤ m) :
    Fintype.card (FqSplittingField F m) = Fintype.card F ^ m := by
  let ⟨p, hp⟩ := CharP.exists F
  have hp_prime : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  have hm_ne : NeZero m := ⟨by omega⟩
  have hsplit : Polynomial.IsSplittingField F (FiniteField.Extension F p m)
      (Polynomial.X ^ (Fintype.card F ^ m) - Polynomial.X : Polynomial F) := by
    rw [← Nat.card_eq_fintype_card]
    exact inferInstance
  let e : FiniteField.Extension F p m ≃ₐ[F] FqSplittingField F m :=
    Polynomial.IsSplittingField.algEquiv (FiniteField.Extension F p m)
      (Polynomial.X ^ (Fintype.card F ^ m) - Polynomial.X : Polynomial F)
  rw [← Nat.card_eq_fintype_card, ← Nat.card_congr e.toEquiv,
    FiniteField.natCard_extension F p m, Nat.card_eq_fintype_card]

/-- For every finite field $F$ and $m \ge 1$, `AddChar.FqSplittingField F m` has $F$-degree $m$
(under standard Lean axioms). -/
theorem finrank_fqSplittingField (F : Type*) [Field F] [Fintype F] {m : ℕ} (hm : 1 ≤ m) :
    Module.finrank F (FqSplittingField F m) = m := by
  have hpow : Fintype.card F ^ Module.finrank F (FqSplittingField F m) = Fintype.card F ^ m := by
    rw [← Module.card_eq_pow_finrank (K := F) (V := FqSplittingField F m),
      card_fqSplittingField F hm]
  exact Nat.pow_right_injective Fintype.one_lt_card hpow

/-- **Suboptimal-exponent refutation across finite-field extensions (in Lean with standard
axioms)**: for every finite
field $F$, nontrivial $\psi : F \to \mathbb{C}^\times$, dimension $k \ge 1$, and exponent
$\theta < (k - 1)/2$, no constant $C \in \mathbb{R}$ satisfies
$\|\mathrm{Kl}_k(\psi \circ \mathrm{Tr}_{\mathbb{F}_{q^m}/\mathbb{F}_q}; a)\| \le
C (|F|^m)^\theta$ uniformly across all $m \ge 1$ and $a \in \mathbb{F}_{q^m}^\times$. -/
theorem not_exists_suboptimal_exponent_bound_extensions
    {F : Type*} [Field F] [Fintype F] {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    {k : ℕ} (hk : 1 ≤ k) {θ : ℝ} (hθ : θ < ((k : ℝ) - 1) / 2) :
    ¬ ∃ C : ℝ, ∀ m : ℕ, 1 ≤ m → ∀ a : (FqSplittingField F m)ˣ,
      ‖hyperKloostermanSum
          (ψ.compAddMonoidHom (Algebra.trace F (FqSplittingField F m)).toAddMonoidHom) k a‖ ≤
        C * ((Fintype.card F : ℝ) ^ m) ^ θ := by
  rintro ⟨C, hC⟩
  let δ : ℝ := ((k : ℝ) - 1) / 2 - θ
  have hδ : 0 < δ := sub_pos.mpr hθ
  let B : ℝ := max 1 (C / (Real.sqrt 3 / 2))
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨m, hm⟩ := exists_nat_gt (max 3 (B ^ (1 / δ)))
  have hm3 : 3 ≤ m := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hm).le
  have hm1 : 1 ≤ m := by omega
  have hcardF : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hm_le_pow : m ≤ Fintype.card F ^ m :=
    (Nat.lt_two_pow_self (n := m)).le.trans (Nat.pow_le_pow_left hcardF m)
  have hcardE : Fintype.card (FqSplittingField F m) = Fintype.card F ^ m :=
    card_fqSplittingField F hm1
  have hcard3 : 3 ≤ Fintype.card (FqSplittingField F m) := by omega
  let ψm : AddChar (FqSplittingField F m) ℂ :=
    ψ.compAddMonoidHom (Algebra.trace F (FqSplittingField F m)).toAddMonoidHom
  have hψm : ψm ≠ 1 := compAddMonoidHom_trace_ne_one hψ
  have hpl := sqrt_three_div_two_mul_rpow_lt_maxHyperKloostermanNorm hcard3 hk hψm
  obtain ⟨a, ha⟩ := exists_norm_hyperKloostermanSum_eq_maxHyperKloostermanNorm k ψm
  rw [← ha, hcardE, Nat.cast_pow] at hpl
  have hs3 : (0 : ℝ) < Real.sqrt 3 / 2 := by positivity
  have hQ_pos : (0 : ℝ) < (Fintype.card F : ℝ) ^ m := by positivity
  have hlt_m : B ^ (1 / δ) < (m : ℝ) := lt_of_le_of_lt (le_max_right _ _) hm
  have hQm : (m : ℝ) ≤ (Fintype.card F : ℝ) ^ m := by exact_mod_cast hm_le_pow
  have hQ_rpow : C / (Real.sqrt 3 / 2) < ((Fintype.card F : ℝ) ^ m) ^ δ := by
    calc C / (Real.sqrt 3 / 2)
        ≤ B := le_max_right _ _
      _ = (B ^ (1 / δ)) ^ δ := by
          rw [← Real.rpow_mul hB_pos.le, one_div_mul_cancel hδ.ne', Real.rpow_one]
      _ < (m : ℝ) ^ δ := Real.rpow_lt_rpow (by positivity) hlt_m hδ
      _ ≤ ((Fintype.card F : ℝ) ^ m) ^ δ := Real.rpow_le_rpow (by positivity) hQm hδ.le
  have hdom :
      C * ((Fintype.card F : ℝ) ^ m) ^ θ <
        Real.sqrt 3 / 2 * ((Fintype.card F : ℝ) ^ m) ^ (((k : ℝ) - 1) / 2) := by
    calc C * ((Fintype.card F : ℝ) ^ m) ^ θ
        < (Real.sqrt 3 / 2 * ((Fintype.card F : ℝ) ^ m) ^ δ) *
            ((Fintype.card F : ℝ) ^ m) ^ θ :=
          mul_lt_mul_of_pos_right (by linarith [(div_lt_iff₀ hs3).mp hQ_rpow])
            (Real.rpow_pos_of_pos hQ_pos θ)
      _ = Real.sqrt 3 / 2 * ((Fintype.card F : ℝ) ^ m) ^ (((k : ℝ) - 1) / 2) := by
          rw [mul_assoc, ← Real.rpow_add hQ_pos,
            show δ + θ = ((k : ℝ) - 1) / 2 by dsimp only [δ]; ring]
  exact not_le_of_gt (hdom.trans hpl) (hC m hm1 a)

/-- **Suboptimal-exponent refutation across prime fields (under standard Lean axioms)**: for every
dimension
$k \ge 1$ and exponent $\theta < (k - 1)/2$, no constant $C \in \mathbb{R}$ satisfies
$\|\mathrm{Kl}_k(\psi_p; a)\| \le C p^\theta$ uniformly for all primes $p$ and
$a \in (\mathbb{Z}/p\mathbb{Z})^\times$. -/
theorem not_exists_suboptimal_exponent_bound_primes
    {k : ℕ} (hk : 1 ≤ k) {θ : ℝ} (hθ : θ < ((k : ℝ) - 1) / 2) :
    ¬ ∃ C : ℝ, ∀ (p : ℕ) [Fact p.Prime] (a : (ZMod p)ˣ),
      ‖hyperKloostermanSum (ZMod.stdAddChar (N := p)) k a‖ ≤ C * (p : ℝ) ^ θ := by
  rintro ⟨C, hC⟩
  obtain ⟨p, hp, hlt⟩ := exists_prime_gt_mul_rpow_maxHyperKloostermanNorm hk hθ C
  obtain ⟨a, ha⟩ :=
    exists_norm_hyperKloostermanSum_eq_maxHyperKloostermanNorm k (ZMod.stdAddChar (N := p))
  rw [← ha] at hlt
  exact not_le_of_gt hlt (hC p a)

end FqSplittingExtensions

end AddChar

/-! ### 3. Under standard Lean axioms, composite Weil and incomplete modular inverse witnesses -/

namespace Int

/-- **Unconditional squarefree composite Weil bound (under standard Lean axioms)**: for every
squarefree integer
$c \ge 1$ and all $u, v \in \mathbb{Z}$,
$\|S(u, v; c)\| \le \tau(c)\,\sqrt{c}\,\sqrt{\gcd(|u|, |v|, c)}$. -/
theorem norm_kloostermanSum_le_card_divisors_mul_sqrt {c : ℕ} (hc : Squarefree c) (u v : ℤ) :
    ‖kloostermanSum u v c‖ ≤
      (c.divisors.card : ℝ) * Real.sqrt (c : ℝ) *
        Real.sqrt (Nat.gcd u.natAbs (Nat.gcd v.natAbs c) : ℝ) :=
  norm_kloostermanSum_le_card_divisors_mul_sqrt_of_squarefree hc
    (fun p _ _ ↦
      AddChar.satisfiesDeligneHyperKloostermanBound_two
        (AddChar.IsPrimitive.ne_one (ZMod.isPrimitive_stdAddChar p)))
    u v

private lemma squarefree_of_forall_sq_dvd {c b : ℕ}
    (h : ∀ y ∈ Finset.range b, y * y ∣ c → y = 1) (hb : ∀ x : ℕ, x * x ∣ c → x < b) :
    Squarefree c :=
  fun x hx ↦ Nat.isUnit_iff.mpr (h x (Finset.mem_range.mpr (hb x hx)) hx)

/-- Concrete composite squarefree Weil witness at modulus $c = 6 = 2 \cdot 3$ (in Lean with standard
axioms):
$\|S(u, v; 6)\| \le 4\sqrt{6}\sqrt{\gcd(|u|, |v|, 6)}$ for all $u, v \in \mathbb{Z}$. -/
theorem norm_kloostermanSum_six_le (u v : ℤ) :
    ‖kloostermanSum u v 6‖ ≤
      4 * Real.sqrt 6 * Real.sqrt (Nat.gcd u.natAbs (Nat.gcd v.natAbs 6) : ℝ) := by
  have hsf : Squarefree (6 : ℕ) :=
    squarefree_of_forall_sq_dvd (b := 4) (by decide) fun x hx ↦ by
      nlinarith [Nat.le_of_dvd (by decide : 0 < 6) hx]
  have h := norm_kloostermanSum_le_card_divisors_mul_sqrt hsf u v
  have hdiv : (6 : ℕ).divisors.card = 4 := by decide
  simpa [hdiv] using h

/-- Concrete composite squarefree Weil witness at modulus $c = 15 = 3 \cdot 5$ (in Lean with
standard axioms):
$\|S(u, v; 15)\| \le 4\sqrt{15}\sqrt{\gcd(|u|, |v|, 15)}$ for all $u, v \in \mathbb{Z}$. -/
theorem norm_kloostermanSum_fifteen_le (u v : ℤ) :
    ‖kloostermanSum u v 15‖ ≤
      4 * Real.sqrt 15 * Real.sqrt (Nat.gcd u.natAbs (Nat.gcd v.natAbs 15) : ℝ) := by
  have hsf : Squarefree (15 : ℕ) :=
    squarefree_of_forall_sq_dvd (b := 5) (by decide) fun x hx ↦ by
      nlinarith [Nat.le_of_dvd (by decide : 0 < 15) hx]
  have h := norm_kloostermanSum_le_card_divisors_mul_sqrt hsf u v
  have hdiv : (15 : ℕ).divisors.card = 4 := by decide
  simpa [hdiv] using h

end Int

namespace AddChar

/-- **Squarefree divisor-count specialization at $n = 2$ (under standard Lean axioms)**: for every
squarefree modulus
$q \ge 1$ and $c \in (\mathbb{Z}/q\mathbb{Z})^\times$,
$\|\mathrm{Kl}_2(\psi_q; c)\| \le \tau(q)\sqrt{q}$. -/
theorem norm_hyperKloostermanSum_two_zmod_squarefree_le_card_divisors
    {q : ℕ} [NeZero q] (hq : Squarefree q) (c : (ZMod q)ˣ) :
    ‖hyperKloostermanSum (ZMod.stdAddChar (N := q)) 2 c‖ ≤
      (q.divisors.card : ℝ) * Real.sqrt (q : ℝ) := by
  have heq : hyperKloostermanSum (ZMod.stdAddChar (N := q)) 2 c =
      Int.kloostermanSum 1 ((c : ZMod q).val : ℤ) q := by
    rw [hyperKloostermanSum_two, ← ZMod.kloostermanSum_stdAddChar_eq_intKloostermanSum q 1
      ((c : ZMod q).val : ℤ)]
    simp only [Int.cast_one, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [heq]
  simpa using Int.norm_kloostermanSum_le_card_divisors_mul_sqrt hq 1 ((c : ZMod q).val : ℤ)

end AddChar

namespace ZMod

/-- Canonical integer representative $\overline{x} \in [0, p)$ of the modular inverse of
$x \bmod p$, given by `(((x : ZMod p)⁻¹).val : ℤ)`. -/
def modInvRep (p : ℕ) (x : ℤ) : ℤ :=
  (((x : ZMod p)⁻¹).val : ℤ)

/-- Defining formula for `ZMod.modInvRep`. -/
theorem modInvRep_def (p : ℕ) (x : ℤ) :
    modInvRep p x = (((x : ZMod p)⁻¹).val : ℤ) := by
  rfl

/-- Casting `ZMod.modInvRep p x` back to `ZMod p` recovers `(x : ZMod p)⁻¹` for `p ≠ 0`. -/
@[simp, grind =]
theorem modInvRep_cast_zmod (p : ℕ) [NeZero p] (x : ℤ) :
    (modInvRep p x : ZMod p) = (x : ZMod p)⁻¹ := by
  rw [modInvRep_def, Int.cast_natCast, ZMod.natCast_zmod_val]

/-- Range membership $0 \le \mathrm{modInvRep}(p, x) < p$ for every positive modulus $p > 0$. -/
theorem modInvRep_mem_Ico {p : ℕ} (hp : 0 < p) (x : ℤ) :
    modInvRep p x ∈ Set.Ico (0 : ℤ) (p : ℤ) := by
  have : NeZero p := ⟨hp.ne'⟩
  rw [modInvRep_def, Set.mem_Ico]
  exact ⟨Nat.cast_nonneg _, Int.ofNat_lt.mpr (ZMod.val_lt _)⟩

/-- Congruence identity $x \cdot \mathrm{modInvRep}(p, x) \equiv 1 \pmod{p}$ for every prime $p$
and integer $x$ with $p \nmid x$. -/
theorem mul_modInvRep_modEq_one {p : ℕ} (hp : p.Prime) {x : ℤ} (hx : ¬ (p : ℤ) ∣ x) :
    x * modInvRep p x ≡ 1 [ZMOD (p : ℤ)] := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.intCast_eq_intCast_iff, Int.cast_mul, modInvRep_cast_zmod, Int.cast_one]
  exact mul_inv_cancel₀ fun h0 ↦ hx ((ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp h0)

/-- Identification of `ZMod.incompleteInverseSum` with the explicit complex exponential sum
$\sum_{M + 1 \le x \le M + H,\, p \nmid x} e^{2\pi i a \cdot \mathrm{modInvRep}(p, x) / p}$. -/
theorem incompleteInverseSum_eq_sum_exp_modInvRep (p : ℕ) [NeZero p] (a M : ℤ) (H : ℕ) :
    incompleteInverseSum p a M H =
      ∑ x ∈ (Icc (M + 1) (M + (H : ℤ))).filter (fun x : ℤ ↦ ¬ (p : ℤ) ∣ x),
        Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (modInvRep p x : ℂ) / (p : ℂ)) := by
  rw [incompleteInverseSum_def]
  refine sum_congr rfl fun x _ ↦ ?_
  have hcast : (a : ZMod p) * (x : ZMod p)⁻¹ = ((a * modInvRep p x : ℤ) : ZMod p) := by
    rw [Int.cast_mul, modInvRep_cast_zmod]
  rw [hcast, ZMod.stdAddChar_coe]
  exact congrArg Complex.exp (by push_cast; ring)

/-- **Unconditional Pólya–Vinogradov bound for explicit modular-inverse exponential sums**
(under standard Lean axioms): for every prime $p$, $a \in \mathbb{Z}$ with $p \nmid a$, $M \in
\mathbb{Z}$, and
$H \in \mathbb{N}$,
$\|\sum_{M + 1 \le x \le M + H,\, p \nmid x} e^{2\pi i a \cdot \mathrm{modInvRep}(p, x) / p}\|
\le H / p + 2\sqrt{p}(1 + \log p)$. -/
theorem norm_sum_Icc_exp_modInvRep_le_deligne (p : ℕ) [Fact p.Prime] {a : ℤ}
    (ha : ¬ (p : ℤ) ∣ a) (M : ℤ) (H : ℕ) :
    ‖∑ x ∈ (Icc (M + 1) (M + (H : ℤ))).filter (fun x : ℤ ↦ ¬ (p : ℤ) ∣ x),
        Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (modInvRep p x : ℂ) / (p : ℂ))‖ ≤
      (H : ℝ) / (p : ℝ) + 2 * Real.sqrt (p : ℝ) * (1 + Real.log (p : ℝ)) := by
  rw [← incompleteInverseSum_eq_sum_exp_modInvRep]
  exact norm_incompleteInverseSum_le_deligne p ha M H

/-- Concrete Pólya–Vinogradov incomplete inverse witness at $p = 5$ (under standard Lean axioms):
for all $a, M \in
\mathbb{Z}$ with $5 \nmid a$ and $H \in \mathbb{N}$,
$\|S_{\mathrm{inv}}(5; a, M, H)\| \le H / 5 + 2\sqrt{5}(1 + \log 5)$. -/
theorem norm_incompleteInverseSum_five_le {a : ℤ} (ha : ¬ (5 : ℤ) ∣ a) (M : ℤ) (H : ℕ) :
    ‖incompleteInverseSum 5 a M H‖ ≤
      (H : ℝ) / 5 + 2 * Real.sqrt 5 * (1 + Real.log 5) := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  simpa using norm_incompleteInverseSum_le_deligne 5 ha M H

end ZMod

/-! ### 4. Standard `@[megatheorem_corollary]` consequences of Deligne's bound -/

namespace AddChar

section DeligneCorollaries

/-- **Conjugate-character Deligne bound**: for every finite field $E$, nontrivial $\psi \ne 1$,
$n \ge 1$, and $a \in E^\times$, $\|\mathrm{Kl}_n(\psi^{-1}; a)\| \le n |E|^{(n - 1)/2}$. -/
theorem norm_hyperKloostermanSum_inv_le_deligne
    {E : Type*} [Field E] [Fintype E] [Fintype Eˣ]
    {ψ : AddChar E ℂ} (hψ : ψ ≠ 1) {n : ℕ} (hn : 1 ≤ n) (a : Eˣ) :
    ‖hyperKloostermanSum ψ⁻¹ n a‖ ≤ (n : ℝ) * (Fintype.card E : ℝ) ^ (((n : ℝ) - 1) / 2) := by
  rw [← star_hyperKloostermanSum, norm_star]
  exact deligne_hyperKloosterman_bound hψ hn a

/-- **Multiplicative-shift Deligne bound**: for every finite field $E$, nontrivial $\psi \ne 1$,
nonzero shift $v \ne 0$, $n \ge 1$, and $a \in E^\times$,
$\|\mathrm{Kl}_n(\psi(v \cdot -); a)\| \le n |E|^{(n - 1)/2}$. -/
theorem norm_hyperKloostermanSum_mulShift_le_deligne
    {E : Type*} [Field E] [Fintype E] [Fintype Eˣ]
    {ψ : AddChar E ℂ} (hψ : ψ ≠ 1) {v : E} (hv : v ≠ 0) {n : ℕ} (hn : 1 ≤ n) (a : Eˣ) :
    ‖hyperKloostermanSum (ψ.mulShift v) n a‖ ≤
      (n : ℝ) * (Fintype.card E : ℝ) ^ (((n : ℝ) - 1) / 2) :=
  deligne_hyperKloosterman_bound ((IsPrimitive.of_ne_one hψ) hv) hn a

/-- **Ring-isomorphism transport of Deligne's bound**: for any field isomorphism
$e : E_1 \simeq+* E_2$ between finite fields, nontrivial $\psi : E_2 \to \mathbb{C}^\times$,
$n \ge 1$, and $a \in E_1^\times$,
$\|\mathrm{Kl}_n(\psi \circ e; a)\| \le n |E_1|^{(n - 1)/2}$. -/
theorem norm_hyperKloostermanSum_ringEquiv_le_deligne
    {E₁ E₂ : Type*} [Field E₁] [Fintype E₁] [Fintype E₁ˣ] [Field E₂]
    (e : E₁ ≃+* E₂) {ψ : AddChar E₂ ℂ} (hψ : ψ ≠ 1) {n : ℕ} (hn : 1 ≤ n) (a : E₁ˣ) :
    ‖hyperKloostermanSum (ψ.compAddMonoidHom e.toAddMonoidHom) n a‖ ≤
      (n : ℝ) * (Fintype.card E₁ : ℝ) ^ (((n : ℝ) - 1) / 2) := by
  let _ : Fintype E₂ := Fintype.ofEquiv E₁ e.toEquiv
  let _ : Fintype E₂ˣ := Fintype.ofEquiv E₁ˣ (Units.mapEquiv e.toMulEquiv).toEquiv
  rw [hyperKloostermanSum_ringEquiv e ψ n a, Fintype.card_congr e.toEquiv]
  exact deligne_hyperKloosterman_bound hψ hn (Units.mapEquiv e.toMulEquiv a)

/-- **Prime-modulus weighted Deligne bound**: for every prime $p$, $n \ge 1$, and nonzero
$a \in \mathbb{Z}/p\mathbb{Z}$, $\|\mathrm{Kl}_n^{\mathrm{wt}}(\psi_p; a)\| \le
n p^{(n - 1)/2}$. -/
theorem norm_weightedHyperKloostermanSum_zmod_prime_le_deligne
    (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n) {a : ZMod p} (ha : a ≠ 0) :
    ‖weightedHyperKloostermanSum (ZMod.stdAddChar (N := p)) n a‖ ≤
      (n : ℝ) * (p : ℝ) ^ (((n : ℝ) - 1) / 2) := by
  have hψ : (ZMod.stdAddChar (N := p) : AddChar (ZMod p) ℂ) ≠ 1 :=
    IsPrimitive.ne_one (ZMod.isPrimitive_stdAddChar p)
  simpa [ZMod.card p] using norm_weightedHyperKloostermanSum_le_deligne hψ hn ha

/-- **Trace-lift weighted Deligne bound**: for any finite extension $E / F$ of finite fields,
nontrivial $\psi : F \to \mathbb{C}^\times$, $n \ge 1$, and nonzero $a \in E$,
$\|\mathrm{Kl}_n^{\mathrm{wt}}(\psi \circ \mathrm{Tr}_{E/F}; a)\| \le n |E|^{(n - 1)/2}$. -/
theorem norm_weightedHyperKloostermanSum_comp_trace_le_deligne
    {F E : Type*} [Field F] [Finite F] [Field E] [Fintype E] [Fintype Eˣ] [Algebra F E]
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {n : ℕ} (hn : 1 ≤ n) {a : E} (ha : a ≠ 0) :
    ‖weightedHyperKloostermanSum (ψ.compAddMonoidHom (Algebra.trace F E).toAddMonoidHom) n a‖ ≤
      (n : ℝ) * (Fintype.card E : ℝ) ^ (((n : ℝ) - 1) / 2) :=
  norm_weightedHyperKloostermanSum_le_deligne (compAddMonoidHom_trace_ne_one hψ) hn ha

/-- **Degree-form trace-lift weighted Deligne bound**: for any finite extension $E / F$ of finite
fields, nontrivial $\psi : F \to \mathbb{C}^\times$, $n \ge 1$, and nonzero $a \in E$,
$\|\mathrm{Kl}_n^{\mathrm{wt}}(\psi \circ \mathrm{Tr}_{E/F}; a)\| \le
n |F|^{[E:F](n - 1)/2}$. -/
theorem norm_weightedHyperKloostermanSum_comp_trace_le_finrank_rpow
    {F E : Type*} [Field F] [Fintype F] [Field E] [Finite E] [Fintype Eˣ] [Algebra F E]
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {n : ℕ} (hn : 1 ≤ n) {a : E} (ha : a ≠ 0) :
    ‖weightedHyperKloostermanSum (ψ.compAddMonoidHom (Algebra.trace F E).toAddMonoidHom) n a‖ ≤
      (n : ℝ) * (Fintype.card F : ℝ) ^ ((Module.finrank F E : ℝ) * (((n : ℝ) - 1) / 2)) := by
  let _ : Fintype E := Fintype.ofFinite E
  have hcard : Fintype.card E = Fintype.card F ^ Module.finrank F E := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact Module.natCard_eq_pow_finrank
  have hrpow :
      (Fintype.card E : ℝ) ^ (((n : ℝ) - 1) / 2) =
        (Fintype.card F : ℝ) ^ ((Module.finrank F E : ℝ) * (((n : ℝ) - 1) / 2)) := by
    rw [hcard, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
  rw [← hrpow]
  exact norm_weightedHyperKloostermanSum_comp_trace_le_deligne hψ hn ha

/-- **Degree-$m$ splitting-field Deligne bound**: for every finite field $F$, nontrivial
$\psi : F \to \mathbb{C}^\times$, integers $m \ge 1$ and $n \ge 1$, and
$a \in (\mathrm{FqSplittingField}\,F\,m)^\times$,
$\|\mathrm{Kl}_n(\psi \circ \mathrm{Tr}_{\mathbb{F}_{q^m}/F}; a)\| \le n (|F|^m)^{(n - 1)/2}$. -/
theorem norm_hyperKloostermanSum_fqSplittingField_le_deligne
    {F : Type*} [Field F] [Fintype F] {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (a : (FqSplittingField F m)ˣ) :
    ‖hyperKloostermanSum
        (ψ.compAddMonoidHom (Algebra.trace F (FqSplittingField F m)).toAddMonoidHom) n a‖ ≤
      (n : ℝ) * ((Fintype.card F : ℝ) ^ m) ^ (((n : ℝ) - 1) / 2) := by
  have hcard : (Fintype.card (FqSplittingField F m) : ℝ) = (Fintype.card F : ℝ) ^ m := by
    exact_mod_cast card_fqSplittingField F hm
  rw [← hcard]
  exact norm_hyperKloostermanSum_comp_trace_le_deligne hψ hn a

/-- **$r$-th moment upper bound from Deligne's bound**: for every finite field $E$, nontrivial
$\psi \ne 1$, $n \ge 1$, and real exponent $r \ge 0$,
$\sum_{a \in E^\times} \|\mathrm{Kl}_n(\psi; a)\|^r \le
(|E| - 1)\,(n |E|^{(n - 1)/2})^r$. -/
theorem sum_norm_hyperKloostermanSum_rpow_le_deligne
    {E : Type*} [Field E] [Fintype E] [Fintype Eˣ]
    {ψ : AddChar E ℂ} (hψ : ψ ≠ 1) {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 ≤ r) :
    ∑ a : Eˣ, ‖hyperKloostermanSum ψ n a‖ ^ r ≤
      ((Fintype.card E : ℝ) - 1) *
        ((n : ℝ) * (Fintype.card E : ℝ) ^ (((n : ℝ) - 1) / 2)) ^ r := by
  have hcard_u : Fintype.card Eˣ = Fintype.card E - 1 := by
    classical convert Fintype.card_units (α := E)
  calc ∑ a : Eˣ, ‖hyperKloostermanSum ψ n a‖ ^ r
      ≤ ∑ _a : Eˣ, ((n : ℝ) * (Fintype.card E : ℝ) ^ (((n : ℝ) - 1) / 2)) ^ r :=
        sum_le_sum fun a _ ↦
          Real.rpow_le_rpow (norm_nonneg _) (deligne_hyperKloosterman_bound hψ hn a) hr
    _ = ((Fintype.card E : ℝ) - 1) *
          ((n : ℝ) * (Fintype.card E : ℝ) ^ (((n : ℝ) - 1) / 2)) ^ r := by
        rw [sum_const, card_univ, nsmul_eq_mul, hcard_u, Nat.cast_sub Fintype.card_pos,
          Nat.cast_one]

/-- **Two-sided Plancherel–Deligne witness**: for every finite field $E$ with $|E| \ge 3$,
nontrivial $\psi \ne 1$, and $n \ge 1$, there exists a unit $a \in E^\times$ satisfying
$\frac{\sqrt{3}}{2}|E|^{(n - 1)/2} < \|\mathrm{Kl}_n(\psi; a)\| \le n |E|^{(n - 1)/2}$. -/
theorem exists_two_sided_deligne_witness
    {E : Type*} [Field E] [Fintype E] [Fintype Eˣ]
    (hcard : 3 ≤ Fintype.card E) {ψ : AddChar E ℂ} (hψ : ψ ≠ 1) {n : ℕ} (hn : 1 ≤ n) :
    ∃ a : Eˣ,
      Real.sqrt 3 / 2 * (Fintype.card E : ℝ) ^ (((n : ℝ) - 1) / 2) <
          ‖hyperKloostermanSum ψ n a‖ ∧
        ‖hyperKloostermanSum ψ n a‖ ≤
          (n : ℝ) * (Fintype.card E : ℝ) ^ (((n : ℝ) - 1) / 2) := by
  obtain ⟨a, ha⟩ := exists_norm_hyperKloostermanSum_eq_maxHyperKloostermanNorm n ψ
  obtain ⟨hlt, hle⟩ := maxHyperKloostermanNorm_two_sided_deligne hcard hψ hn
  exact ⟨a, ha.symm ▸ hlt, ha.symm ▸ hle⟩

/-- **Exact nondegeneracy equivalence for weighted hyper-Kloosterman sums**: over a finite field $E$
with nontrivial $\psi \ne 1$ and $n \ge 1$ in the non-trivial regime
$n |E|^{(n - 1)/2} < (|E| - 1)^{n - 1}$, a parameter $a \in E$ satisfies Deligne's bound
$\|\mathrm{Kl}_n^{\mathrm{wt}}(\psi; a)\| \le n |E|^{(n - 1)/2}$ if and only if $a \ne 0$. -/
theorem norm_weightedHyperKloostermanSum_le_deligne_iff_ne_zero
    {E : Type*} [Field E] [Fintype E] [Fintype Eˣ]
    {ψ : AddChar E ℂ} (hψ : ψ ≠ 1) {n : ℕ} (hn : 1 ≤ n)
    (hgap : (n : ℝ) * (Fintype.card E : ℝ) ^ (((n : ℝ) - 1) / 2) <
      ((Fintype.card E : ℝ) - 1) ^ (n - 1))
    (a : E) :
    ‖weightedHyperKloostermanSum ψ n a‖ ≤
        (n : ℝ) * (Fintype.card E : ℝ) ^ (((n : ℝ) - 1) / 2) ↔
      a ≠ 0 := by
  refine ⟨fun hle ha0 ↦ ?_, fun ha ↦ norm_weightedHyperKloostermanSum_le_deligne hψ hn ha⟩
  subst ha0
  have hcard_u : Fintype.card Eˣ = Fintype.card E - 1 := by
    classical convert Fintype.card_units (α := E)
  rw [weightedHyperKloostermanSum_zero_right ψ hn, norm_pow, Complex.norm_natCast, hcard_u,
    Nat.cast_sub Fintype.card_pos, Nat.cast_one] at hle
  exact not_le_of_gt hgap hle

end DeligneCorollaries

end AddChar
