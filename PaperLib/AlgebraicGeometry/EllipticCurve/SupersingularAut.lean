module

public import Mathlib.FieldTheory.Finite.GaloisField
public import TauCeti.AlgebraicGeometry.EllipticCurve.Aut
public import TauCeti.AlgebraicGeometry.EllipticCurve.CurveX3SubX
public import TauCeti.AlgebraicGeometry.EllipticCurve.DeuringNormalForm

import PaperLib.AlgebraicGeometry.EllipticCurve.SpecialAut

/-!
# Supersingular Automorphism Groups in Characteristics $3$ and $2$ and the Universal $24$-Bound

This module formalizes the non-abelian pointed automorphism groups of supersingular elliptic curves
at $j = 0$ in characteristics $3$ ($E_3 : y^2 = x^3 - x$, attaining order $12$) and $2$
($E_2 : y^2 + y = x^3$, attaining order $24$), and establishes the universal divisibility bounds
$2 \mid \lvert\mathrm{Aut}_A(E)\rvert$ and $\lvert\mathrm{Aut}_A(E)\rvert \mid 24$ valid for
every elliptic Weierstrass curve over any integral domain $A$.

## Main declarations

- `WeierstrassCurve.j_curveX3SubX_of_char_three`,
  `WeierstrassCurve.mem_autGroup_curveX3SubX_iff`,
  `WeierstrassCurve.natCard_autGroup_curveX3SubX_zmod_three`,
  `WeierstrassCurve.natCard_autGroup_curveX3SubX_of_sq_eq_neg_one`,
  `WeierstrassCurve.exists_mul_ne_autGroup_curveX3SubX_of_sq_eq_neg_one`,
  `WeierstrassCurve.natCard_autGroup_curveX3SubX_galoisField_three_two`: supersingular
  characteristic-$3$ automorphism group of $y^2 = x^3 - x$ of orders $6$ and $12$ (non-abelian).
- `WeierstrassCurve.isElliptic_deuringNormalForm_zero_of_char_two`,
  `WeierstrassCurve.j_deuringNormalForm_zero_of_char_two`,
  `WeierstrassCurve.mem_autGroup_deuringNormalForm_zero_iff`,
  `WeierstrassCurve.natCard_autGroup_deuringNormalForm_zero_zmod_two`,
  `WeierstrassCurve.natCard_autGroup_deuringNormalForm_zero_of_sq_add_self_add_one`,
  `WeierstrassCurve.exists_mul_ne_autGroup_deuringNormalForm_zero_of_sq_add_self_add_one`,
  `WeierstrassCurve.natCard_autGroup_deuringNormalForm_zero_galoisField_two_two`: supersingular
  characteristic-$2$ automorphism group of $y^2 + y = x^3$ of orders $2$ and $24$ (non-abelian).
- `WeierstrassCurve.two_dvd_natCard_autGroup`,
  `WeierstrassCurve.natCard_autGroup_dvd_twenty_four`: universal divisibility bounds
  $2 \mid \lvert\mathrm{Aut}_A(E)\rvert$ and $\lvert\mathrm{Aut}_A(E)\rvert \mid 24$ over any
  integral domain $A$.
-/

public section

open Polynomial

namespace WeierstrassCurve

/-! ### Supersingular automorphism groups in characteristic $3$ -/

section SupersingularCharThree

/-- Over any field of characteristic $3$, $2 \ne 0$. -/
scoped instance instNeZeroTwoOfCharThree {K : Type*} [Field K] [CharP K 3] : NeZero (2 : K) :=
  ⟨fun h2 ↦ one_ne_zero (α := K) (by linear_combination CharP.cast_eq_zero K 3 - h2)⟩

/-- The curve $y^2 = x^3 - x$ is in short Weierstrass normal form over any commutative ring. -/
instance instIsShortNFCurveX3SubX {R : Type*} [CommRing R] :
    (TauCeti.CurveX3SubX.curve R).IsShortNF :=
  ⟨TauCeti.CurveX3SubX.curve_a₁ R, TauCeti.CurveX3SubX.curve_a₂ R,
    TauCeti.CurveX3SubX.curve_a₃ R⟩

variable {K : Type*} [Field K] [CharP K 3]

/-- Over a field $K$ of characteristic $3$, the elliptic curve $E_3 : y^2 = x^3 - x$ has modular
invariant $j(E_3) = 0$. -/
theorem j_curveX3SubX_of_char_three : (TauCeti.CurveX3SubX.curve K).j = 0 :=
  j_of_isShortNF_of_char_three (TauCeti.CurveX3SubX.curve K)

/-- Over a field $K$ of characteristic $3$, an admissible change of variables $C = (u, r, s, t)$
fixes $E_3 : y^2 = x^3 - x$ if and only if $s = 0$, $t = 0$, $u^4 = 1$, and $r^3 = r$. -/
theorem mem_autGroup_curveX3SubX_iff (C : VariableChange K) :
    C ∈ (TauCeti.CurveX3SubX.curve K).autGroup ↔
      C.s = 0 ∧ C.t = 0 ∧ (C.u : K) ^ 4 = 1 ∧ C.r ^ 3 = C.r := by
  rw [MulAction.mem_stabilizer_iff, WeierstrassCurve.ext_iff]
  simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, TauCeti.CurveX3SubX.curve_a₁, TauCeti.CurveX3SubX.curve_a₂,
    TauCeti.CurveX3SubX.curve_a₃, TauCeti.CurveX3SubX.curve_a₄, TauCeti.CurveX3SubX.curve_a₆,
    zero_add, mul_zero, sub_zero]
  have h3 : (3 : K) = 0 := CharP.cast_eq_zero K 3
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  have hu0 : (↑C.u⁻¹ : K) ≠ 0 := C.u⁻¹.ne_zero
  constructor
  · rintro ⟨e1, _, e3, e4, e6⟩
    have hs : C.s = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp e1).resolve_left hu0)).resolve_left h2
    have ht : C.t = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp e3).resolve_left (pow_ne_zero 3 hu0))).resolve_left h2
    have hmul : (C.u : K) ^ 4 * (↑C.u⁻¹ : K) ^ 4 = 1 := by
      rw [← mul_pow, Units.mul_inv, one_pow]
    rw [hs, ht] at e4
    rw [ht] at e6
    exact ⟨hs, ht, by linear_combination hmul + (C.u : K) ^ 4 * e4
      - (C.u : K) ^ 4 * (↑C.u⁻¹ : K) ^ 4 * C.r ^ 2 * h3,
      by linear_combination (mul_eq_zero.mp e6).resolve_left (pow_ne_zero 6 hu0)⟩
  · rintro ⟨hs, ht, hu4, hr3⟩
    have hmul : (C.u : K) ^ 4 * (↑C.u⁻¹ : K) ^ 4 = 1 := by
      rw [← mul_pow, Units.mul_inv, one_pow]
    have hu_inv : (↑C.u⁻¹ : K) ^ 4 = 1 := by
      linear_combination hmul - (↑C.u⁻¹ : K) ^ 4 * hu4
    refine ⟨by simp [hs], ?_, by simp [ht], ?_, ?_⟩
    · simp only [hs]; linear_combination (↑C.u⁻¹ : K) ^ 2 * C.r * h3
    · simp only [hs, ht]; linear_combination -hu_inv + (↑C.u⁻¹ : K) ^ 4 * C.r ^ 2 * h3
    · simp only [ht]; linear_combination (↑C.u⁻¹ : K) ^ 6 * hr3

private def autGroupCurveX3SubXEquiv :
    (TauCeti.CurveX3SubX.curve K).autGroup ≃ rootsOfUnity 4 K × {r : K // r ^ 3 = r} where
  toFun C :=
    ⟨⟨C.1.u,
      (mem_rootsOfUnity' 4 C.1.u).mpr ((mem_autGroup_curveX3SubX_iff C.1).mp C.2).2.2.1⟩,
     ⟨C.1.r, ((mem_autGroup_curveX3SubX_iff C.1).mp C.2).2.2.2⟩⟩
  invFun p :=
    ⟨⟨p.1.1, p.2.1, 0, 0⟩,
     (mem_autGroup_curveX3SubX_iff _).mpr
       ⟨rfl, rfl, (mem_rootsOfUnity' 4 p.1.1).mp p.1.2, p.2.2⟩⟩
  left_inv C := by
    obtain ⟨hs, ht, _, _⟩ := (mem_autGroup_curveX3SubX_iff C.1).mp C.2
    exact Subtype.ext (VariableChange.ext rfl rfl hs.symm ht.symm)
  right_inv _ := rfl

private lemma card_subtype_r_cubed_char_three : Nat.card {r : K // r ^ 3 = r} = 3 := by
  classical
  have h0m1 : (0 : K) ≠ -1 := fun h ↦ one_ne_zero (α := K) (neg_eq_zero.mp h.symm)
  have h1m1 : (1 : K) ≠ -1 := fun h ↦ NeZero.ne (2 : K) (by linear_combination h)
  let S : Finset K := {0, 1, -1}
  have hcard : S.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [zero_ne_one, h0m1]),
      Finset.card_insert_of_notMem (by simp [h1m1]), Finset.card_singleton]
  have heq : {r : K | r ^ 3 = r} = (S : Set K) := by
    ext r
    simp only [Set.mem_ofPred_eq, S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    refine ⟨fun hr ↦ ?_, by rintro (rfl | rfl | rfl) <;> ring⟩
    have hfac : r * ((r - 1) * (r + 1)) = 0 := by linear_combination hr
    rcases mul_eq_zero.mp hfac with rfl | hrest
    · exact Or.inl rfl
    exact Or.inr ((mul_eq_zero.mp hrest).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left)
  rw [← Set.coe_ofPred, heq, Nat.card_coe_set_eq, Set.ncard_coe_finset, hcard]

/-- Over $\mathbb{F}_3$, the supersingular curve $E_3 : y^2 = x^3 - x$ has pointed automorphism
group of order $6$. -/
theorem natCard_autGroup_curveX3SubX_zmod_three :
    Nat.card (TauCeti.CurveX3SubX.curve (ZMod 3)).autGroup = 6 := by
  classical
  rw [Nat.card_congr autGroupCurveX3SubXEquiv, Nat.card_prod, card_subtype_r_cubed_char_three]
  let S : Finset (ZMod 3)ˣ := {1, -1}
  have hcard : S.card = 2 := Finset.card_pair (by decide)
  have heq : (rootsOfUnity 4 (ZMod 3) : Set (ZMod 3)ˣ) = (S : Set (ZMod 3)ˣ) := by
    ext u
    simp only [SetLike.mem_coe, mem_rootsOfUnity, S, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun _ ↦ ?_, by rintro (rfl | rfl) <;> decide⟩
    have h0 := u.ne_zero
    have hpm : (u : ZMod 3) = 1 ∨ (u : ZMod 3) = -1 := by
      revert h0; generalize (u : ZMod 3) = z; intro h0; fin_cases z
      · exact absurd rfl h0
      · exact Or.inl rfl
      · exact Or.inr rfl
    exact hpm.imp Units.ext Units.ext
  have hmu : Nat.card (rootsOfUnity 4 (ZMod 3)) = 2 := by
    change Nat.card (rootsOfUnity 4 (ZMod 3) : Set (ZMod 3)ˣ) = 2
    rw [heq, Nat.card_coe_set_eq, Set.ncard_coe_finset, hcard]
  rw [hmu]

/-- Over any field $K$ of characteristic $3$ containing an element $i$ with $i^2 = -1$, the
pointed automorphism group of $E_3 : y^2 = x^3 - x$ has order $12$. -/
theorem natCard_autGroup_curveX3SubX_of_sq_eq_neg_one {i : K} (hi : i ^ 2 = -1) :
    Nat.card (TauCeti.CurveX3SubX.curve K).autGroup = 12 := by
  rw [Nat.card_congr autGroupCurveX3SubXEquiv, Nat.card_prod, card_subtype_r_cubed_char_three,
    Nat.card_congr (rootsOfUnityFourZModFourEquiv (NeZero.ne (2 : K)) hi).toEquiv,
    Nat.card_eq_fintype_card]; decide

/-- Over any field $K$ of characteristic $3$ containing an element $i$ with $i^2 = -1$, the
pointed automorphism group of $E_3 : y^2 = x^3 - x$ is non-commutative. -/
theorem exists_mul_ne_autGroup_curveX3SubX_of_sq_eq_neg_one {i : K} (hi : i ^ 2 = -1) :
    ∃ g h : (TauCeti.CurveX3SubX.curve K).autGroup, g * h ≠ h * g := by
  let g : (TauCeti.CurveX3SubX.curve K).autGroup :=
    ⟨⟨unitOfSqEqNegOne hi, 0, 0, 0⟩, (mem_autGroup_curveX3SubX_iff _).mpr
      ⟨rfl, rfl, by rw [coe_unitOfSqEqNegOne]; linear_combination (i ^ 2 - 1) * hi,
        by norm_num⟩⟩
  let h : (TauCeti.CurveX3SubX.curve K).autGroup :=
    ⟨⟨1, 1, 0, 0⟩,
      (mem_autGroup_curveX3SubX_iff _).mpr ⟨rfl, rfl, by simp, by norm_num⟩⟩
  refine ⟨g, h, fun heq ↦ ?_⟩
  have hr : ((g * h : (TauCeti.CurveX3SubX.curve K).autGroup).1).r = ((h * g).1).r :=
    congrArg (fun x ↦ x.1.r) heq
  simp only [g, h, Subgroup.coe_mul, VariableChange.mul_def, Units.val_one,
    coe_unitOfSqEqNegOne] at hr
  exact NeZero.ne (2 : K) (by linear_combination hr + hi)

private lemma exists_sq_eq_neg_one_galoisField_three_two :
    ∃ i : GaloisField 3 2, i ^ 2 = -1 := by
  classical
  let _ : Fintype (GaloisField 3 2) := Fintype.ofFinite (GaloisField 3 2)
  have hcard : Fintype.card (GaloisField 3 2) = 9 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 3 2 (by decide)]; norm_num
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (GaloisField 3 2)ˣ)
  have hord : orderOf g = 8 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units,
      hcard]
  refine ⟨((g ^ 2 : (GaloisField 3 2)ˣ) : GaloisField 3 2), ?_⟩
  have hg8 : (g ^ 4 : (GaloisField 3 2)ˣ) ^ 2 = 1 := by
    rw [← pow_mul, show 4 * 2 = 8 from rfl, ← hord, pow_orderOf_eq_one]
  have hg4_sq : ((g ^ 4 : (GaloisField 3 2)ˣ) : GaloisField 3 2) ^ 2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, hg8, Units.val_one]
  have hg4_ne : (g ^ 4 : (GaloisField 3 2)ˣ) ≠ 1 := fun h1 ↦ by
    have hdvd := orderOf_dvd_iff_pow_eq_one.mpr h1; rw [hord] at hdvd; omega
  have hg4_val : ((g ^ 4 : (GaloisField 3 2)ˣ) : GaloisField 3 2) = -1 :=
    (sq_eq_one_iff.mp hg4_sq).resolve_left (fun h ↦ hg4_ne (Units.ext h))
  calc ((g ^ 2 : (GaloisField 3 2)ˣ) : GaloisField 3 2) ^ 2
      = ((g ^ 4 : (GaloisField 3 2)ˣ) : GaloisField 3 2) := by
        rw [← Units.val_pow_eq_pow_val, ← pow_mul]
    _ = -1 := hg4_val

/-- Concrete witness over $\mathbb{F}_9 = \mathrm{GF}(3^2)$: the supersingular curve
$E_3 : y^2 = x^3 - x$ has $12$ pointed automorphisms. -/
theorem natCard_autGroup_curveX3SubX_galoisField_three_two :
    Nat.card (TauCeti.CurveX3SubX.curve (GaloisField 3 2)).autGroup = 12 := by
  obtain ⟨i, hi⟩ := exists_sq_eq_neg_one_galoisField_three_two
  exact natCard_autGroup_curveX3SubX_of_sq_eq_neg_one hi

/-- Concrete non-commutativity witness over $\mathbb{F}_9 = \mathrm{GF}(3^2)$:
$\mathrm{Aut}_{\mathbb{F}_9}(E_3)$ is non-abelian. -/
theorem exists_mul_ne_autGroup_curveX3SubX_galoisField_three_two :
    ∃ g h : (TauCeti.CurveX3SubX.curve (GaloisField 3 2)).autGroup, g * h ≠ h * g := by
  obtain ⟨i, hi⟩ := exists_sq_eq_neg_one_galoisField_three_two
  exact exists_mul_ne_autGroup_curveX3SubX_of_sq_eq_neg_one hi

end SupersingularCharThree

/-! ### Supersingular automorphism groups in characteristic $2$ -/

section SupersingularCharTwo

variable {K : Type*} [Field K] [CharP K 2]

/-- Over a field $K$ of characteristic $2$, the Deuring curve $E_2 : y^2 + y = x^3$ at parameter
$0$ is elliptic ($\Delta(E_2) = -27 = 1$). -/
instance isElliptic_deuringNormalForm_zero_of_char_two :
    (deuringNormalForm (0 : K)).IsElliptic := by
  rw [isElliptic_deuringNormalForm_iff]
  have h1 : (0 : K) ^ 3 - 27 = 1 := by linear_combination -14 * CharP.cast_eq_zero K 2
  rw [h1]
  exact isUnit_one

/-- Over a field $K$ of characteristic $2$, the elliptic curve $E_2 : y^2 + y = x^3$ has modular
invariant $j(E_2) = 0$. -/
theorem j_deuringNormalForm_zero_of_char_two : (deuringNormalForm (0 : K)).j = 0 := by
  simp [deuringNormalForm_j]

/-- Over a field $K$ of characteristic $2$, an admissible change of variables $C = (u, r, s, t)$
fixes $E_2 : y^2 + y = x^3$ if and only if $u^3 = 1$, $r = s^2$, $s^4 = s$, and $t^2 + t = s^6$. -/
theorem mem_autGroup_deuringNormalForm_zero_iff (C : VariableChange K) :
    C ∈ (deuringNormalForm (0 : K)).autGroup ↔
      (C.u : K) ^ 3 = 1 ∧ C.r = C.s ^ 2 ∧ C.s ^ 4 = C.s ∧ C.t ^ 2 + C.t = C.s ^ 6 := by
  rw [MulAction.mem_stabilizer_iff, WeierstrassCurve.ext_iff]
  simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, deuringNormalForm_a₁, deuringNormalForm_a₂, deuringNormalForm_a₃,
    deuringNormalForm_a₄, deuringNormalForm_a₆, zero_add, mul_zero, sub_zero, add_zero]
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have hu0 : (↑C.u⁻¹ : K) ≠ 0 := C.u⁻¹.ne_zero
  constructor
  · rintro ⟨_, e2, e3, e4, e6⟩
    have hmul : (C.u : K) ^ 3 * (↑C.u⁻¹ : K) ^ 3 = 1 := by
      rw [← mul_pow, Units.mul_inv, one_pow]
    have hr0 := (mul_eq_zero.mp e2).resolve_left (pow_ne_zero 2 hu0)
    have hr : C.r = C.s ^ 2 := by linear_combination hr0 - C.r * h2
    have hs0 := (mul_eq_zero.mp e4).resolve_left (pow_ne_zero 4 hu0)
    have ht0 := (mul_eq_zero.mp e6).resolve_left (pow_ne_zero 6 hu0)
    rw [hr] at hs0 ht0
    exact ⟨by linear_combination hmul - (C.u : K) ^ 3 * e3 +
      (C.u : K) ^ 3 * (↑C.u⁻¹ : K) ^ 3 * C.t * h2, hr,
      by linear_combination hs0 + (-C.s ^ 4 + C.s * C.t) * h2,
      by linear_combination -ht0⟩
  · rintro ⟨hu3, hr, hs4, ht⟩
    have hmul : (C.u : K) ^ 3 * (↑C.u⁻¹ : K) ^ 3 = 1 := by
      rw [← mul_pow, Units.mul_inv, one_pow]
    have hu_inv : (↑C.u⁻¹ : K) ^ 3 = 1 := by
      linear_combination hmul - (↑C.u⁻¹ : K) ^ 3 * hu3
    refine ⟨by linear_combination (↑C.u⁻¹ : K) * C.s * h2,
      by rw [hr]; linear_combination (↑C.u⁻¹ : K) ^ 2 * C.s ^ 2 * h2,
      by linear_combination hu_inv + (↑C.u⁻¹ : K) ^ 3 * C.t * h2,
      by rw [hr]; linear_combination (↑C.u⁻¹ : K) ^ 4 * hs4 +
        (↑C.u⁻¹ : K) ^ 4 * (C.s ^ 4 - C.s * C.t) * h2,
      by rw [hr]; linear_combination -(↑C.u⁻¹ : K) ^ 6 * ht⟩

private def autGroupDeuringZeroEquiv :
    (deuringNormalForm (0 : K)).autGroup ≃
      rootsOfUnity 3 K × {st : K × K // st.1 ^ 4 = st.1 ∧ st.2 ^ 2 + st.2 = st.1 ^ 6} where
  toFun C :=
    let hC := (mem_autGroup_deuringNormalForm_zero_iff C.1).mp C.2
    (⟨C.1.u, (mem_rootsOfUnity' 3 C.1.u).mpr hC.1⟩,
      ⟨(C.1.s, C.1.t), ⟨hC.2.2.1, hC.2.2.2⟩⟩)
  invFun p :=
    ⟨⟨p.1.1, p.2.1.1 ^ 2, p.2.1.1, p.2.1.2⟩,
      (mem_autGroup_deuringNormalForm_zero_iff _).mpr
        ⟨(mem_rootsOfUnity' 3 p.1.1).mp p.1.2, rfl, p.2.2.1, p.2.2.2⟩⟩
  left_inv C := by
    obtain ⟨_, hr, _, _⟩ := (mem_autGroup_deuringNormalForm_zero_iff C.1).mp C.2
    exact Subtype.ext (VariableChange.ext rfl hr.symm rfl rfl)
  right_inv _ := rfl

/-- Over $\mathbb{F}_2$, the supersingular curve $E_2 : y^2 + y = x^3$ has pointed automorphism
group of order $2$. -/
theorem natCard_autGroup_deuringNormalForm_zero_zmod_two :
    Nat.card (deuringNormalForm (0 : ZMod 2)).autGroup = 2 := by
  classical
  rw [Nat.card_congr autGroupDeuringZeroEquiv, Nat.card_prod]
  have hmu : Nat.card (rootsOfUnity 3 (ZMod 2)) = 1 := by
    have : Subsingleton (rootsOfUnity 3 (ZMod 2)) := ⟨fun u v ↦ by
      have hu : ∀ w : (ZMod 2)ˣ, (w : ZMod 2) = 1 := fun w ↦ by
        have h0 := w.ne_zero
        revert h0; generalize (w : ZMod 2) = z; intro h0; fin_cases z
        · exact absurd rfl h0
        · rfl
      exact Subtype.ext (Units.ext ((hu u.1).trans (hu v.1).symm))⟩
    exact Nat.card_unique
  have hst :
      Nat.card {st : ZMod 2 × ZMod 2 // st.1 ^ 4 = st.1 ∧ st.2 ^ 2 + st.2 = st.1 ^ 6} = 2 := by
    rw [Nat.card_eq_fintype_card]; decide
  rw [hmu, hst, one_mul]

/-- Over any field $K$ of characteristic $2$ containing an element $\omega$ with
$\omega^2 + \omega + 1 = 0$, the pointed automorphism group of $E_2 : y^2 + y = x^3$ has order
$24$. -/
theorem natCard_autGroup_deuringNormalForm_zero_of_sq_add_self_add_one
    {ω : K} (hω : ω ^ 2 + ω + 1 = 0) :
    Nat.card (deuringNormalForm (0 : K)).autGroup = 24 := by
  classical
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have hω0 : ω ≠ 0 := fun h ↦ one_ne_zero (α := K) (by rw [h] at hω; linear_combination hω)
  have hω1 : ω ≠ 1 := fun h ↦
    one_ne_zero (α := K) (by rw [h] at hω; linear_combination hω - h2)
  have hω20 : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω0
  have hω21 : ω ^ 2 ≠ 1 := fun h ↦ hω0 (by linear_combination hω - h - h2)
  have hω_ne_ω2 : ω ≠ ω ^ 2 := fun h ↦
    hω1 (mul_right_cancel₀ hω0 (by linear_combination -h))
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  let uω : Kˣ := cubeRootUnityUnit hω
  let uω2 : Kˣ := uω ^ 2
  rw [Nat.card_congr autGroupDeuringZeroEquiv, Nat.card_prod]
  have hmu : Nat.card (rootsOfUnity 3 K) = 3 := by
    let S : Finset Kˣ := {1, uω, uω2}
    have h1uω : (1 : Kˣ) ≠ uω :=
      fun h ↦ hω1 (by simpa [uω] using congrArg Units.val h.symm)
    have h1uω2 : (1 : Kˣ) ≠ uω2 :=
      fun h ↦ hω21 (by simpa [uω2, uω] using congrArg Units.val h.symm)
    have huω_uω2 : uω ≠ uω2 :=
      fun h ↦ hω_ne_ω2 (by simpa [uω2, uω] using congrArg Units.val h)
    have hcard : S.card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h1uω, h1uω2]),
        Finset.card_insert_of_notMem (by simp [huω_uω2]), Finset.card_singleton]
    have heq : (rootsOfUnity 3 K : Set Kˣ) = (S : Set Kˣ) := by
      ext u
      simp only [SetLike.mem_coe, mem_rootsOfUnity', S, Finset.coe_insert, Finset.coe_singleton,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun hu3 ↦ ?_, ?_⟩
      · have hfac : ((u : K) - 1) * ((u : K) ^ 2 + (u : K) + 1) = 0 := by linear_combination hu3
        rcases mul_eq_zero.mp hfac with hu1 | hquad
        · exact Or.inl (Units.ext (sub_eq_zero.mp hu1))
        rcases quad_roots_of_sq_add_self_add_one hω hquad with hu_ω | hu_ω2
        · exact Or.inr (Or.inl (Units.ext (by simpa [uω] using hu_ω)))
        · exact Or.inr (Or.inr (Units.ext (by simpa [uω2, uω] using hu_ω2)))
      · rintro (rfl | rfl | rfl)
        · simp
        · simpa [uω] using hω3
        · simp only [uω2, uω, Units.val_pow_eq_pow_val, coe_cubeRootUnityUnit]
          calc (ω ^ 2) ^ 3 = (ω ^ 3) ^ 2 := by ring
            _ = 1 := by rw [hω3, one_pow]
    change Nat.card (rootsOfUnity 3 K : Set Kˣ) = 3
    rw [heq, Nat.card_coe_set_eq, Set.ncard_coe_finset, hcard]
  have hst : Nat.card {st : K × K // st.1 ^ 4 = st.1 ∧ st.2 ^ 2 + st.2 = st.1 ^ 6} = 8 := by
    let S : Finset (K × K) :=
      {(0, 0), (0, 1), (1, ω), (1, ω ^ 2), (ω, ω), (ω, ω ^ 2), (ω ^ 2, ω), (ω ^ 2, ω ^ 2)}
    have hcard : S.card = 8 := by
      simp [S, zero_ne_one, hω0.symm, hω1.symm, hω20.symm, hω21.symm,
        hω_ne_ω2, hω_ne_ω2.symm]
    have heq :
        {st : K × K | st.1 ^ 4 = st.1 ∧ st.2 ^ 2 + st.2 = st.1 ^ 6} = (S : Set (K × K)) := by
      ext ⟨s, t⟩
      simp only [Set.mem_ofPred_eq, S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, Prod.mk.injEq]
      constructor
      · rintro ⟨hs4, ht⟩
        have hsfac : s * ((s - 1) * (s ^ 2 + s + 1)) = 0 := by linear_combination hs4
        rcases mul_eq_zero.mp hsfac with rfl | hs_nz
        · have htfac : t * (t - 1) = 0 := by linear_combination ht - t * h2
          exact (mul_eq_zero.mp htfac).imp (fun h ↦ ⟨rfl, h⟩)
            (fun h ↦ Or.inl ⟨rfl, sub_eq_zero.mp h⟩)
        · have hs3 : s ^ 3 = 1 :=
            sub_eq_zero.mp ((show (s - 1) * (s ^ 2 + s + 1) = s ^ 3 - 1 by ring) ▸ hs_nz)
          have hs6 : s ^ 6 = 1 := by
            calc s ^ 6 = (s ^ 3) ^ 2 := by ring
              _ = 1 := by rw [hs3, one_pow]
          have ht_quad : t ^ 2 + t + 1 = 0 := by rw [hs6] at ht; linear_combination ht + h2
          have ht_roots := quad_roots_of_sq_add_self_add_one hω ht_quad
          rcases mul_eq_zero.mp hs_nz with hs1 | hs_quad
          · rcases ht_roots with ht1 | ht2
            · exact Or.inr (Or.inr (Or.inl ⟨sub_eq_zero.mp hs1, ht1⟩))
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨sub_eq_zero.mp hs1, ht2⟩)))
          · rcases quad_roots_of_sq_add_self_add_one hω hs_quad with hs_ω | hs_ω2
            · rcases ht_roots with ht1 | ht2
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hs_ω, ht1⟩))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hs_ω, ht2⟩)))))
            · rcases ht_roots with ht1 | ht2
              · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <|
                  Or.inr <| Or.inr <| Or.inl ⟨hs_ω2, ht1⟩
              · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <|
                  Or.inr <| Or.inr <| Or.inr ⟨hs_ω2, ht2⟩
      · have hω2_quad : (ω ^ 2) ^ 2 + ω ^ 2 + 1 = 0 := by
          linear_combination (ω ^ 2 - ω + 1) * hω
        have ht_ω : ω ^ 2 + ω = 1 := by linear_combination hω - h2
        have ht_ω2 : (ω ^ 2) ^ 2 + ω ^ 2 = 1 := by linear_combination hω2_quad - h2
        have hs4_ω : ω ^ 4 = ω := by linear_combination ω * hω3
        have hs4_ω2 : (ω ^ 2) ^ 4 = ω ^ 2 := by linear_combination ω ^ 2 * (ω ^ 3 + 1) * hω3
        have hs6_ω : ω ^ 6 = 1 := by linear_combination (ω ^ 3 + 1) * hω3
        have hs6_ω2 : (ω ^ 2) ^ 6 = 1 := by
          linear_combination (ω ^ 9 + ω ^ 6 + ω ^ 3 + 1) * hω3
        rintro (⟨hs, ht⟩ | ⟨hs, ht⟩ | ⟨hs, ht⟩ | ⟨hs, ht⟩ | ⟨hs, ht⟩ |
          ⟨hs, ht⟩ | ⟨hs, ht⟩ | ⟨hs, ht⟩) <;> rw [hs, ht]
        · norm_num
        · exact ⟨by norm_num, by linear_combination h2⟩
        · exact ⟨by norm_num, by rw [ht_ω]; norm_num⟩
        · exact ⟨by norm_num, by rw [ht_ω2]; norm_num⟩
        · exact ⟨hs4_ω, ht_ω.trans hs6_ω.symm⟩
        · exact ⟨hs4_ω, ht_ω2.trans hs6_ω.symm⟩
        · exact ⟨hs4_ω2, ht_ω.trans hs6_ω2.symm⟩
        · exact ⟨hs4_ω2, ht_ω2.trans hs6_ω2.symm⟩
    rw [← Set.coe_ofPred, heq, Nat.card_coe_set_eq, Set.ncard_coe_finset, hcard]
  rw [hmu, hst]

/-- Over any field $K$ of characteristic $2$ containing an element $\omega$ with
$\omega^2 + \omega + 1 = 0$, the pointed automorphism group of $E_2 : y^2 + y = x^3$ is
non-commutative. -/
theorem exists_mul_ne_autGroup_deuringNormalForm_zero_of_sq_add_self_add_one
    {ω : K} (hω : ω ^ 2 + ω + 1 = 0) :
    ∃ g h : (deuringNormalForm (0 : K)).autGroup, g * h ≠ h * g := by
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  let g : (deuringNormalForm (0 : K)).autGroup :=
    ⟨⟨cubeRootUnityUnit hω, 0, 0, 0⟩,
      (mem_autGroup_deuringNormalForm_zero_iff _).mpr
        ⟨by rw [coe_cubeRootUnityUnit]; exact hω3, by norm_num, by norm_num, by norm_num⟩⟩
  let h : (deuringNormalForm (0 : K)).autGroup :=
    ⟨⟨1, 1, 1, ω⟩, (mem_autGroup_deuringNormalForm_zero_iff _).mpr
      ⟨by simp, by norm_num, by norm_num, by linear_combination hω - h2⟩⟩
  refine ⟨g, h, fun heq ↦ ?_⟩
  have hs : ((g * h : (deuringNormalForm (0 : K)).autGroup).1).s = ((h * g).1).s :=
    congrArg (fun x ↦ x.1.s) heq
  simp only [g, h, Subgroup.coe_mul, VariableChange.mul_def, Units.val_one,
    coe_cubeRootUnityUnit] at hs
  have hω1 : ω = 1 := by linear_combination -hs
  exact one_ne_zero (α := K) (by rw [hω1] at hω; linear_combination hω - h2)

private lemma exists_sq_add_self_add_one_galoisField_two_two :
    ∃ ω : GaloisField 2 2, ω ^ 2 + ω + 1 = 0 := by
  classical
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  have hcard : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by decide)]; norm_num
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (GaloisField 2 2)ˣ)
  have hord : orderOf g = 3 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units,
      hcard]
  refine ⟨(g : GaloisField 2 2), ?_⟩
  have hg3 : (g : GaloisField 2 2) ^ 3 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← hord, pow_orderOf_eq_one, Units.val_one]
  have hg1 : (g : GaloisField 2 2) ≠ 1 := fun h1 ↦ by
    have hdvd : orderOf g ∣ 1 := orderOf_dvd_iff_pow_eq_one.mpr (by simpa using Units.ext h1)
    rw [hord] at hdvd; omega
  have hfac : ((g : GaloisField 2 2) - 1) * ((g : GaloisField 2 2) ^ 2 + g + 1) = 0 := by
    linear_combination hg3
  exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hg1)

/-- Concrete witness over $\mathbb{F}_4 = \mathrm{GF}(2^2)$: the supersingular curve
$E_2 : y^2 + y = x^3$ has $24$ pointed automorphisms, attaining the universal $24$-bound. -/
theorem natCard_autGroup_deuringNormalForm_zero_galoisField_two_two :
    Nat.card (deuringNormalForm (0 : GaloisField 2 2)).autGroup = 24 := by
  obtain ⟨ω, hω⟩ := exists_sq_add_self_add_one_galoisField_two_two
  exact natCard_autGroup_deuringNormalForm_zero_of_sq_add_self_add_one hω

/-- Concrete non-commutativity witness over $\mathbb{F}_4 = \mathrm{GF}(2^2)$:
$\mathrm{Aut}_{\mathbb{F}_4}(E_2)$ is non-abelian. -/
theorem exists_mul_ne_autGroup_deuringNormalForm_zero_galoisField_two_two :
    ∃ g h : (deuringNormalForm (0 : GaloisField 2 2)).autGroup, g * h ≠ h * g := by
  obtain ⟨ω, hω⟩ := exists_sq_add_self_add_one_galoisField_two_two
  exact exists_mul_ne_autGroup_deuringNormalForm_zero_of_sq_add_self_add_one hω

end SupersingularCharTwo

/-! ### Universal automorphism divisibility over arbitrary integral domains -/

section UniversalBound

private def autGroupMapHom {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (W : WeierstrassCurve R) : W.autGroup →* (W.map φ).autGroup where
  toFun g := ⟨g.1.map φ, by
    rw [MulAction.mem_stabilizer_iff, map_variableChange, MulAction.mem_stabilizer_iff.mp g.2]⟩
  map_one' := Subtype.ext (VariableChange.map_one φ)
  map_mul' g1 g2 := Subtype.ext (VariableChange.map_mul φ g1.1 g2.1)

private lemma autGroupMapHom_injective {R S : Type*} [CommRing R] [CommRing S] {φ : R →+* S}
    (hφ : Function.Injective φ) (W : WeierstrassCurve R) :
    Function.Injective (autGroupMapHom φ W) :=
  fun _ _ h ↦ Subtype.ext (VariableChange.map_injective hφ (congrArg Subtype.val h))

private lemma exists_sq_add_self_add_one_algClosed {Ω : Type*} [Field Ω] [IsAlgClosed Ω] :
    ∃ ζ : Ω, ζ ^ 2 + ζ + 1 = 0 := by
  set p : Polynomial Ω := X ^ 2 + (X + 1)
  have hdeg : p.degree ≠ 0 := by
    have hlt : (X + 1 : Polynomial Ω).degree < (X ^ 2 : Polynomial Ω).degree :=
      (degree_add_le _ _).trans_lt (by
        rw [degree_X_pow, max_lt_iff, degree_X, degree_one]; exact ⟨by norm_num, by norm_num⟩)
    rw [degree_add_eq_left_of_degree_lt hlt, degree_X_pow]; norm_num
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root p hdeg
  have h0 : ζ ^ 2 + (ζ + 1) = 0 := by simpa [p] using hζ
  exact ⟨ζ, by linear_combination h0⟩

private lemma exists_smul_eq_curveX3SubX_of_char_three {Ω : Type*} [Field Ω] [IsAlgClosed Ω]
    [CharP Ω 3] (E : WeierstrassCurve Ω) [E.IsElliptic] (hj : E.j = 0) :
    ∃ C : VariableChange Ω, C • E = TauCeti.CurveX3SubX.curve Ω := by
  have hc4 : E.c₄ = 0 := E.j_eq_zero_iff.mp hj
  have hb2 : E.b₂ = 0 := sq_eq_zero_iff.mp (by
    rw [c₄] at hc4; linear_combination hc4 + 8 * E.b₄ * CharP.cast_eq_zero Ω 3)
  set E₁ := E.toShortNFOfCharThree • E with hE₁
  have hS : E₁.IsShortNF := E.toShortNFOfCharThree_spec hb2
  have hΔ : E₁.Δ ≠ 0 := E₁.isUnit_Δ.ne_zero
  rw [Δ_of_isShortNF_of_char_three] at hΔ
  have ha4 : E₁.a₄ ≠ 0 := fun h ↦ hΔ (by rw [h]; norm_num)
  set p : Polynomial Ω := X ^ 3 + (C E₁.a₄ * X + C E₁.a₆)
  have hp_deg : p.degree ≠ 0 := by
    have hlt1 : (C E₁.a₄ * X + C E₁.a₆).degree < (X ^ 3 : Polynomial Ω).degree :=
      (degree_add_le _ _).trans_lt (by
        rw [degree_X_pow, max_lt_iff]
        exact ⟨(degree_C_mul_X_le _).trans_lt (by norm_num),
          degree_C_le.trans_lt (by norm_num)⟩)
    rw [degree_add_eq_left_of_degree_lt hlt1, degree_X_pow]; norm_num
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root p hp_deg
  have hr_eq : r ^ 3 + E₁.a₄ * r + E₁.a₆ = 0 := by
    have hr0 : r ^ 3 + (E₁.a₄ * r + E₁.a₆) = 0 := by simpa [p] using hr
    linear_combination hr0
  obtain ⟨u0, hu0⟩ := IsAlgClosed.exists_pow_nat_eq (-E₁.a₄) (n := 4) (by norm_num)
  have hu0_ne : u0 ≠ 0 := fun h ↦ ha4 (neg_eq_zero.mp (by rw [← hu0, h]; norm_num))
  let C₂ : VariableChange Ω := ⟨Units.mk0 u0 hu0_ne, r, 0, 0⟩
  refine ⟨C₂ * E.toShortNFOfCharThree, ?_⟩
  rw [mul_smul, ← hE₁]
  set v : Ω := (((Units.mk0 u0 hu0_ne)⁻¹ : Ωˣ) : Ω)
  have hv4 : v ^ 4 * E₁.a₄ = -1 := by
    have hmul : u0 ^ 4 * v ^ 4 = 1 := by
      change ((Units.mk0 u0 hu0_ne : Ωˣ) : Ω) ^ 4 * v ^ 4 = 1
      rw [← mul_pow, Units.mul_inv, one_pow]
    linear_combination -hmul + v ^ 4 * hu0
  ext
  · simp [C₂, variableChange_a₁]
  · simp only [C₂, variableChange_a₂, E₁.a₁_of_isShortNF, E₁.a₂_of_isShortNF,
      TauCeti.CurveX3SubX.curve_a₂]
    linear_combination v ^ 2 * r * CharP.cast_eq_zero Ω 3
  · simp [C₂, variableChange_a₃]
  · simp only [C₂, variableChange_a₄, E₁.a₁_of_isShortNF, E₁.a₂_of_isShortNF,
      E₁.a₃_of_isShortNF, TauCeti.CurveX3SubX.curve_a₄]
    linear_combination hv4 + v ^ 4 * r ^ 2 * CharP.cast_eq_zero Ω 3
  · simp only [C₂, variableChange_a₆, E₁.a₁_of_isShortNF, E₁.a₂_of_isShortNF,
      E₁.a₃_of_isShortNF, TauCeti.CurveX3SubX.curve_a₆]
    linear_combination v ^ 6 * hr_eq

private lemma exists_smul_eq_deuringZero_of_char_two {Ω : Type*} [Field Ω] [IsAlgClosed Ω]
    [CharP Ω 2] (E : WeierstrassCurve Ω) [E.IsElliptic] (hj : E.j = 0) :
    ∃ C : VariableChange Ω, C • E = deuringNormalForm 0 := by
  have h2 : (2 : Ω) = 0 := CharP.cast_eq_zero Ω 2
  have h3 : (3 : Ω) ≠ 0 := fun h3 ↦ one_ne_zero (α := Ω) (by linear_combination h3 - h2)
  obtain ⟨L, _, _, _, _, C₁, a, hC₁⟩ :=
    exists_variableChange_smul_baseChange_eq_deuringNormalForm E h3
  have : Algebra.IsAlgebraic Ω L := Algebra.IsAlgebraic.of_finite Ω L
  let σ : L →ₐ[Ω] Ω := IsAlgClosed.lift
  have hsmul : C₁.map σ.toRingHom • E = deuringNormalForm (σ a) := by
    have hE : (E.baseChange L).map σ.toRingHom = E := by ext <;> simp [baseChange]
    rw [← hE, map_variableChange, hC₁, map_deuringNormalForm]; rfl
  have hc4 : (deuringNormalForm (σ a)).c₄ = 0 := by
    rw [← hsmul, variableChange_c₄, E.j_eq_zero_iff.mp hj, mul_zero]
  rw [deuringNormalForm_c₄] at hc4
  have ha0 : σ a = 0 := (pow_eq_zero_iff (n := 4) (by norm_num)).mp
    (by linear_combination hc4 + 12 * σ a * h2)
  exact ⟨C₁.map σ.toRingHom, by rwa [ha0] at hsmul⟩

private lemma natCard_autGroup_algClosed_dvd_twenty_four {Ω : Type*} [Field Ω] [IsAlgClosed Ω]
    (E : WeierstrassCurve Ω) [E.IsElliptic] : Nat.card E.autGroup ∣ 24 := by
  by_cases hj : E.j ≠ 0 ∧ E.j ≠ 1728
  · rw [Nat.card_congr (E.autGroupMulEquiv hj.1 hj.2).toEquiv, Nat.card_eq_fintype_card]; decide
  rcases eq_or_ne (2 : Ω) 0 with h2 | h2
  · have : CharP Ω 2 := ringChar.of_eq <|
      ((Nat.dvd_prime Nat.prime_two).mp (ringChar.dvd h2)).resolve_left
        (CharP.char_ne_one Ω (ringChar Ω))
    have hj0 : E.j = 0 := by
      have h1728 : (1728 : Ω) = 0 := by linear_combination 864 * h2
      by_contra hne; exact hj ⟨hne, by rwa [h1728]⟩
    obtain ⟨C, hC⟩ := exists_smul_eq_deuringZero_of_char_two E hj0
    rw [Nat.card_congr (MulAction.stabilizerEquivStabilizer hC.symm).toEquiv]
    obtain ⟨ω, hω⟩ := exists_sq_add_self_add_one_algClosed (Ω := Ω)
    rw [natCard_autGroup_deuringNormalForm_zero_of_sq_add_self_add_one hω]
  rcases eq_or_ne (3 : Ω) 0 with h3 | h3
  · have : CharP Ω 3 := ringChar.of_eq <|
      ((Nat.dvd_prime Nat.prime_three).mp (ringChar.dvd h3)).resolve_left
        (CharP.char_ne_one Ω (ringChar Ω))
    have hj0 : E.j = 0 := by
      have h1728 : (1728 : Ω) = 0 := by linear_combination 576 * h3
      by_contra hne; exact hj ⟨hne, by rwa [h1728]⟩
    obtain ⟨C, hC⟩ := exists_smul_eq_curveX3SubX_of_char_three E hj0
    rw [Nat.card_congr (MulAction.stabilizerEquivStabilizer hC.symm).toEquiv]
    obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : Ω) (n := 2) (by decide)
    rw [natCard_autGroup_curveX3SubX_of_sq_eq_neg_one hi]; decide
  · let _ : Invertible (2 : Ω) := invertibleOfNonzero h2
    let _ : Invertible (3 : Ω) := invertibleOfNonzero h3
    set E' := E.toShortNF • E with hE'
    rw [Nat.card_congr (MulAction.stabilizerEquivStabilizer hE').toEquiv]
    rw [← shortCurve_a₄_a₆ E']
    have hΔ : E'.Δ ≠ 0 := E'.isUnit_Δ.ne_zero
    rw [Δ_of_isShortNF] at hΔ
    by_cases hj0 : E'.j = 0
    · have hc4 : E'.c₄ = 0 := E'.j_eq_zero_iff.mp hj0
      rw [c₄_of_isShortNF] at hc4
      have h48 : (-48 : Ω) ≠ 0 := fun h48 ↦ mul_ne_zero (pow_ne_zero 4 h2) h3 (by
        have h16 : (2 : Ω) ^ 4 * 3 = 48 := by norm_num
        linear_combination h16 - h48)
      have ha4 : E'.a₄ = 0 := (mul_eq_zero.mp hc4).resolve_left h48
      have ha6 : E'.a₆ ≠ 0 := fun h ↦ hΔ (by rw [ha4, h]; norm_num)
      rw [ha4]
      obtain ⟨ζ, hζ⟩ := exists_sq_add_self_add_one_algClosed (Ω := Ω)
      rw [(natCard_autGroup_shortCurve_zero_left_of_sq_add_self_add_one h2 h3 ha6 hζ).1]; decide
    · have hj1728 : E'.j = 1728 := by
        rw [E.variableChange_j] at hj0 ⊢
        by_contra hne; exact hj ⟨hj0, hne⟩
      have hc6 : E'.c₆ = 0 := E'.j_eq_1728_iff.mp hj1728
      rw [c₆_of_isShortNF] at hc6
      have h864 : (-864 : Ω) ≠ 0 := fun h864 ↦
        mul_ne_zero (pow_ne_zero 5 h2) (pow_ne_zero 3 h3) (by
          have hprod : (2 : Ω) ^ 5 * 3 ^ 3 = 864 := by norm_num
          linear_combination hprod - h864)
      have ha6 : E'.a₆ = 0 := (mul_eq_zero.mp hc6).resolve_left h864
      have ha4 : E'.a₄ ≠ 0 := fun h ↦ hΔ (by rw [h, ha6]; norm_num)
      rw [ha6]
      obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : Ω) (n := 2) (by decide)
      rw [(natCard_autGroup_shortCurve_zero_right_of_sq_eq_neg_one h2 h3 ha4 hi).1]; decide

/-- For every integral domain $A$ and every elliptic Weierstrass curve $E$ over $A$, the negation
automorphism $[-1]_E$ has order $2$ in $\mathrm{Aut}_A(E)$, so
$2 \mid \lvert\mathrm{Aut}_A(E)\rvert$. -/
theorem two_dvd_natCard_autGroup {A : Type*} [CommRing A] [IsDomain A]
    (E : WeierstrassCurve A) [E.IsElliptic] : 2 ∣ Nat.card E.autGroup := by
  let g : E.autGroup := ⟨E.negVariableChange, E.negVariableChange_smul_self⟩
  have hg1 : g ≠ 1 := fun h ↦ E.negVariableChange_ne_one (congrArg Subtype.val h)
  have hg2 : g ^ 2 = 1 :=
    Subtype.ext (by rw [sq, Subgroup.coe_mul, E.negVariableChange_mul_self]; rfl)
  rw [← orderOf_eq_prime hg2 hg1]
  exact orderOf_dvd_natCard g

/-- For every integral domain $A$ and every elliptic Weierstrass curve $E$ over $A$, the
cardinality of the pointed automorphism group $\mathrm{Aut}_A(E)$ divides $24$. -/
theorem natCard_autGroup_dvd_twenty_four {A : Type*} [CommRing A] [IsDomain A]
    (E : WeierstrassCurve A) [E.IsElliptic] : Nat.card E.autGroup ∣ 24 := by
  let K := FractionRing A
  let Ω := AlgebraicClosure K
  let φ : A →+* Ω := (algebraMap K Ω).comp (algebraMap A K)
  have hφ : Function.Injective φ :=
    (algebraMap K Ω).injective.comp (IsFractionRing.injective A K)
  have hdvd : Nat.card E.autGroup ∣ Nat.card (E.map φ).autGroup :=
    Subgroup.card_dvd_of_injective (autGroupMapHom φ E) (autGroupMapHom_injective hφ E)
  exact hdvd.trans (natCard_autGroup_algClosed_dvd_twenty_four (E.map φ))

end UniversalBound

end WeierstrassCurve

end
