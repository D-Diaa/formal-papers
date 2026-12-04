/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.HodgeStructure.Level
public import Mathlib.Algebra.Polynomial.Laurent
public import TauCeti.Geometry.Hodge.Mixed.Decomposition

import all TauCeti.Geometry.Hodge.Mixed.Basic

/-!
# Mixed Hodge Numbers, Bivariate Hodge–Deligne Laurent Polynomials, and Deligne Bigrading

This module develops the foundational numerical and bivariate Laurent polynomial invariants of
mixed Hodge structures (`TauCeti.Hodge.MixedHodgeStructure`):

1. **Mixed Hodge numbers, finite support, and bivariate Hodge–Deligne Laurent polynomials**:
   for each bidegree `(p, q) : ℤ × ℤ`, `mhs.hodgeNumber p q` is the `p`-th Hodge number of the
   weight-`(p + q)` graded pure Hodge structure `mhs.gradedHodgeStructure (p + q)`. Boundedness of
   the weight and Hodge filtrations confines `{pq | mhs.hodgeNumber pq.1 pq.2 ≠ 0}` to a finite set
   `mhs.hodgeSupport : Finset (ℤ × ℤ)`. Summing over `mhs.hodgeSupport` inside the group algebra
   `AddMonoidAlgebra ℤ (ℤ × ℤ)` ($\mathbb{Z}[u^{\pm 1}, v^{\pm 1}]$) defines `mhs.hodgePolynomial`
   and `mhs.ePolynomial`, interrelated by the sign-scaling ring equivalence `hodgeSignRingEquiv`
   sending $(u, v) \mapsto (-u, -v)$, together with canonical ring-homomorphism specializations to
   the weight Laurent polynomial `mhs.weightPolynomial`, the Hodge $\chi_y$-Laurent polynomial
   `mhs.chiYPolynomial`, the signed Euler evaluation `mhs.eulerChar`, and the total Hodge rank
   `mhs.totalHodgeRank`.
2. **Deligne-piece identification, conjugation symmetry, pure/Tate specializations, and dimension
   partition**: restricting the quotient map $W_{p+q, \mathbb{C}} \twoheadrightarrow
   W_{p+q, \mathbb{C}} / W_{p+q-1, \mathbb{C}}$ to Deligne's canonical bigrading piece $I^{p, q}$
   produces $\mathbb{C}$-linear equivalences `mhs.deligneSplittingComplexGradedEquiv p q` and
   `mhs.deligneSplittingGradedEquiv p q`, identifying `Module.finrank ℂ (mhs.deligneSplitting p q)`
   with `mhs.hodgeNumber p q` unconditionally. Pure Hodge symmetry on `gr^W_{p+q}` yields
   `mhs.hodgeNumber p q = mhs.hodgeNumber q p` and swap invariance of both `hodgePolynomial` and
   `ePolynomial`. Pure structures `MixedHodgeStructure.ofPure` and Tate structures `tateMixed m`
   specialize cleanly, and on `[FiniteDimensional ℚ Vℚ]` the mixed Hodge numbers partition
   `Module.finrank ℚ Vℚ = Module.finrank ℂ Vℂ`.

## Main declarations

- `TauCeti.Hodge.hodgeSignRingEquiv`, `TauCeti.Hodge.hodgeSwapAlgEquiv`,
  `TauCeti.Hodge.weightEvalRingHom`, `TauCeti.Hodge.chiYEvalRingHom`,
  `TauCeti.Hodge.totalEvalRingHom`, `TauCeti.Hodge.laurentEvalRingHom`: canonical ring homomorphisms
  and involutive equivalences on `AddMonoidAlgebra ℤ (ℤ × ℤ)` and `LaurentPolynomial ℤ`.
- `TauCeti.Hodge.MixedHodgeStructure.hodgeNumber`,
  `TauCeti.Hodge.MixedHodgeStructure.hodgeSupport`,
  `TauCeti.Hodge.MixedHodgeStructure.hodgePolynomial`,
  `TauCeti.Hodge.MixedHodgeStructure.ePolynomial`: mixed Hodge numbers, finite support, and
  bivariate Hodge and Hodge–Deligne $E$-polynomials in `AddMonoidAlgebra ℤ (ℤ × ℤ)`.
- `TauCeti.Hodge.MixedHodgeStructure.weightPolynomial`,
  `TauCeti.Hodge.MixedHodgeStructure.chiYPolynomial`,
  `TauCeti.Hodge.MixedHodgeStructure.eulerChar`,
  `TauCeti.Hodge.MixedHodgeStructure.totalHodgeRank`: univariate Laurent and integer evaluations.
- `TauCeti.Hodge.MixedHodgeStructure.deligneSplittingComplexGradedEquiv`,
  `TauCeti.Hodge.MixedHodgeStructure.deligneSplittingGradedEquiv`,
  `TauCeti.Hodge.MixedHodgeStructure.finrank_deligneSplitting`: canonical $\mathbb{C}$-linear
  isomorphisms $I^{p, q}(H) \simeq \mathrm{gr}^W_{p+q}(H)^{p, q}$ and unconditional dimension
  identification.
- `TauCeti.Hodge.MixedHodgeStructure.hodgeNumber_symm`,
  `TauCeti.Hodge.MixedHodgeStructure.hodgeSwapAlgEquiv_hodgePolynomial`,
  `TauCeti.Hodge.MixedHodgeStructure.hodgeSwapAlgEquiv_ePolynomial`,
  `TauCeti.Hodge.MixedHodgeStructure.sum_hodgeSupport_hodgeNumber_eq_finrank_rat`: conjugation
  symmetry and rational/complex dimension partition.
-/

public section

open scoped TensorProduct DirectSum

namespace TauCeti.Hodge

universe u v w

/-! ### 1. Bivariate Laurent evaluation and symmetry homomorphisms -/

section LaurentAlgebra

private noncomputable def signSingleMonoidHom :
    Multiplicative (ℤ × ℤ) →* AddMonoidAlgebra ℤ (ℤ × ℤ) where
  toFun x := AddMonoidAlgebra.single (Multiplicative.toAdd x)
    ((Multiplicative.toAdd x).1 + (Multiplicative.toAdd x).2).negOnePow
  map_one' := by
    change AddMonoidAlgebra.single (0 : ℤ × ℤ) ((0 : ℤ).negOnePow : ℤ) = 1
    rw [Int.negOnePow_zero, Units.val_one, AddMonoidAlgebra.one_def]
  map_mul' x y := by
    change AddMonoidAlgebra.single (Multiplicative.toAdd x + Multiplicative.toAdd y)
        (((Multiplicative.toAdd x + Multiplicative.toAdd y).1 +
          (Multiplicative.toAdd x + Multiplicative.toAdd y).2).negOnePow : ℤ) =
      AddMonoidAlgebra.single (Multiplicative.toAdd x)
        (((Multiplicative.toAdd x).1 + (Multiplicative.toAdd x).2).negOnePow : ℤ) *
      AddMonoidAlgebra.single (Multiplicative.toAdd y)
        (((Multiplicative.toAdd y).1 + (Multiplicative.toAdd y).2).negOnePow : ℤ)
    rw [AddMonoidAlgebra.single_mul_single]
    congr 1
    have hadd : (Multiplicative.toAdd x + Multiplicative.toAdd y).1 +
        (Multiplicative.toAdd x + Multiplicative.toAdd y).2 =
        ((Multiplicative.toAdd x).1 + (Multiplicative.toAdd x).2) +
          ((Multiplicative.toAdd y).1 + (Multiplicative.toAdd y).2) := by
      simp only [Prod.fst_add, Prod.snd_add]; ring
    rw [hadd, Int.negOnePow_add, Units.val_mul]

/-- Involutive ring homomorphism on $\mathbb{Z}[\mathbb{Z}^2]$ scaling $(u, v) \mapsto (-u, -v)$,
sending $u^p v^q$ to $(-1)^{p+q} u^p v^q$. -/
noncomputable def hodgeSignRingHom :
    AddMonoidAlgebra ℤ (ℤ × ℤ) →+* AddMonoidAlgebra ℤ (ℤ × ℤ) :=
  AddMonoidAlgebra.liftNCRingHom (AddMonoidAlgebra.singleZeroRingHom (R := ℤ) (M := ℤ × ℤ))
    signSingleMonoidHom fun _ _ ↦ Commute.all _ _

@[simp, grind =]
theorem hodgeSignRingHom_single (pq : ℤ × ℤ) (c : ℤ) :
    hodgeSignRingHom (AddMonoidAlgebra.single pq c) =
      AddMonoidAlgebra.single pq ((pq.1 + pq.2).negOnePow * c) := by
  rw [hodgeSignRingHom, AddMonoidAlgebra.liftNCRingHom_single]
  change AddMonoidAlgebra.single 0 c *
      AddMonoidAlgebra.single pq ((pq.1 + pq.2).negOnePow : ℤ) = _
  rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_comm]

@[simp]
theorem hodgeSignRingHom_comp_self :
    hodgeSignRingHom.comp hodgeSignRingHom = RingHom.id (AddMonoidAlgebra ℤ (ℤ × ℤ)) := by
  refine AddMonoidAlgebra.ringHom_ext (fun r ↦ ?_) (fun pq ↦ ?_)
  · simp
  · simp [← Units.val_mul]

/-- Involutive ring equivalence on $\mathbb{Z}[\mathbb{Z}^2]$ scaling $(u, v) \mapsto (-u, -v)$. -/
noncomputable def hodgeSignRingEquiv :
    AddMonoidAlgebra ℤ (ℤ × ℤ) ≃+* AddMonoidAlgebra ℤ (ℤ × ℤ) :=
  RingEquiv.ofRingHom hodgeSignRingHom hodgeSignRingHom hodgeSignRingHom_comp_self
    hodgeSignRingHom_comp_self

theorem hodgeSignRingEquiv_def :
    hodgeSignRingEquiv.toRingHom = hodgeSignRingHom := by
  rfl

@[simp, grind =]
theorem hodgeSignRingEquiv_single (pq : ℤ × ℤ) (c : ℤ) :
    hodgeSignRingEquiv (AddMonoidAlgebra.single pq c) =
      AddMonoidAlgebra.single pq ((pq.1 + pq.2).negOnePow * c) := by
  change hodgeSignRingHom _ = _
  exact hodgeSignRingHom_single pq c

@[simp]
theorem hodgeSignRingEquiv_symm : hodgeSignRingEquiv.symm = hodgeSignRingEquiv := by
  rfl

@[simp, grind =]
theorem coeff_hodgeSignRingEquiv (f : AddMonoidAlgebra ℤ (ℤ × ℤ)) (pq : ℤ × ℤ) :
    (hodgeSignRingEquiv f).coeff pq = (pq.1 + pq.2).negOnePow * f.coeff pq := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add g h hg hh => simp [hg, hh, mul_add]
  | single rs c =>
    rw [hodgeSignRingEquiv_single]
    simp only [AddMonoidAlgebra.coeff_single]
    by_cases hrs : rs = pq
    · subst hrs; simp
    · simp [Finsupp.single_eq_of_ne (Ne.symm hrs)]

/-- Coordinate-swap `ℤ`-algebra automorphism $(u, v) \mapsto (v, u)$ of
`AddMonoidAlgebra ℤ (ℤ × ℤ)`. -/
noncomputable def hodgeSwapAlgEquiv :
    AddMonoidAlgebra ℤ (ℤ × ℤ) ≃ₐ[ℤ] AddMonoidAlgebra ℤ (ℤ × ℤ) :=
  AddMonoidAlgebra.domCongr ℤ ℤ AddEquiv.prodComm

theorem hodgeSwapAlgEquiv_def :
    hodgeSwapAlgEquiv = AddMonoidAlgebra.domCongr ℤ ℤ AddEquiv.prodComm := by
  rfl

@[simp, grind =]
theorem hodgeSwapAlgEquiv_single (pq : ℤ × ℤ) (c : ℤ) :
    hodgeSwapAlgEquiv (AddMonoidAlgebra.single pq c) =
      AddMonoidAlgebra.single pq.swap c := by
  rw [hodgeSwapAlgEquiv_def, AddMonoidAlgebra.domCongr_single, AddEquiv.coe_prodComm]

@[simp, grind =]
theorem coeff_hodgeSwapAlgEquiv (f : AddMonoidAlgebra ℤ (ℤ × ℤ)) (pq : ℤ × ℤ) :
    (hodgeSwapAlgEquiv f).coeff pq = f.coeff pq.swap := by
  rw [hodgeSwapAlgEquiv_def, AddMonoidAlgebra.coeff_domCongr, AddEquiv.coe_prodComm_symm]

/-- Diagonal specialization homomorphism $\mathbb{Z}[u^{\pm 1}, v^{\pm 1}] \to
\mathbb{Z}[t^{\pm 1}]$ sending $(u, v) \mapsto (t, t)$, i.e., $u^p v^q \mapsto t^{p+q}$. -/
noncomputable def weightEvalRingHom :
    AddMonoidAlgebra ℤ (ℤ × ℤ) →+* LaurentPolynomial ℤ :=
  AddMonoidAlgebra.mapDomainRingHom ℤ
    (AddMonoidHom.coprod (AddMonoidHom.id ℤ) (AddMonoidHom.id ℤ))

theorem weightEvalRingHom_def :
    weightEvalRingHom = AddMonoidAlgebra.mapDomainRingHom ℤ
      (AddMonoidHom.coprod (AddMonoidHom.id ℤ) (AddMonoidHom.id ℤ)) := by
  rfl

@[simp, grind =]
theorem weightEvalRingHom_single (pq : ℤ × ℤ) (c : ℤ) :
    weightEvalRingHom (AddMonoidAlgebra.single pq c) =
      AddMonoidAlgebra.single (pq.1 + pq.2) c := by
  rw [weightEvalRingHom_def]
  change AddMonoidAlgebra.mapDomain
    (AddMonoidHom.coprod (AddMonoidHom.id ℤ) (AddMonoidHom.id ℤ))
    (AddMonoidAlgebra.single pq c) = _
  rw [AddMonoidAlgebra.mapDomain_single]
  rfl

private noncomputable def chiYSingleMonoidHom :
    Multiplicative (ℤ × ℤ) →* LaurentPolynomial ℤ where
  toFun x := AddMonoidAlgebra.single (Multiplicative.toAdd x).1
    ((Multiplicative.toAdd x).1.negOnePow : ℤ)
  map_one' := by
    change AddMonoidAlgebra.single (0 : ℤ) ((0 : ℤ).negOnePow : ℤ) = 1
    rw [Int.negOnePow_zero, Units.val_one, AddMonoidAlgebra.one_def]
  map_mul' x y := by
    change AddMonoidAlgebra.single (Multiplicative.toAdd x + Multiplicative.toAdd y).1
        ((Multiplicative.toAdd x + Multiplicative.toAdd y).1.negOnePow : ℤ) =
      AddMonoidAlgebra.single (Multiplicative.toAdd x).1
        ((Multiplicative.toAdd x).1.negOnePow : ℤ) *
      AddMonoidAlgebra.single (Multiplicative.toAdd y).1
        ((Multiplicative.toAdd y).1.negOnePow : ℤ)
    rw [AddMonoidAlgebra.single_mul_single, Prod.fst_add, Int.negOnePow_add, Units.val_mul]

/-- Specialization ring homomorphism $\mathbb{Z}[u^{\pm 1}, v^{\pm 1}] \to \mathbb{Z}[y^{\pm 1}]$
evaluating $(u, v) \mapsto (-y, 1)$, i.e., $u^p v^q \mapsto (-1)^p y^p$. -/
noncomputable def chiYEvalRingHom :
    AddMonoidAlgebra ℤ (ℤ × ℤ) →+* LaurentPolynomial ℤ :=
  AddMonoidAlgebra.liftNCRingHom (AddMonoidAlgebra.singleZeroRingHom (R := ℤ) (M := ℤ))
    chiYSingleMonoidHom fun _ _ ↦ Commute.all _ _

@[simp, grind =]
theorem chiYEvalRingHom_single (pq : ℤ × ℤ) (c : ℤ) :
    chiYEvalRingHom (AddMonoidAlgebra.single pq c) =
      AddMonoidAlgebra.single pq.1 (pq.1.negOnePow * c) := by
  rw [chiYEvalRingHom, AddMonoidAlgebra.liftNCRingHom_single]
  change AddMonoidAlgebra.single (0 : ℤ) c *
      AddMonoidAlgebra.single pq.1 (pq.1.negOnePow : ℤ) = _
  rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_comm]

/-- Total augmentation ring homomorphism $\mathbb{Z}[u^{\pm 1}, v^{\pm 1}] \to \mathbb{Z}$
evaluating $(u, v) \mapsto (1, 1)$. -/
noncomputable def totalEvalRingHom : AddMonoidAlgebra ℤ (ℤ × ℤ) →+* ℤ :=
  AddMonoidAlgebra.liftNCRingHom (RingHom.id ℤ) 1 fun _ _ ↦ Commute.all _ _

@[simp, grind =]
theorem totalEvalRingHom_single (pq : ℤ × ℤ) (c : ℤ) :
    totalEvalRingHom (AddMonoidAlgebra.single pq c) = c := by
  rw [totalEvalRingHom, AddMonoidAlgebra.liftNCRingHom_single]
  simp

/-- Univariate Laurent evaluation homomorphism $\mathbb{Z}[t^{\pm 1}] \to \mathbb{Z}$ sending
$t \mapsto u$ for a unit $u \in \mathbb{Z}^\times$. -/
noncomputable def laurentEvalRingHom (u : ℤˣ) : LaurentPolynomial ℤ →+* ℤ :=
  LaurentPolynomial.eval₂ (RingHom.id ℤ) u

theorem laurentEvalRingHom_def (u : ℤˣ) :
    laurentEvalRingHom u = LaurentPolynomial.eval₂ (RingHom.id ℤ) u := by
  rfl

/-- Evaluating `laurentEvalRingHom u` on a monomial `c t^n` gives `c * u^n`. -/
theorem laurentEvalRingHom_single (u : ℤˣ) (n c : ℤ) :
    laurentEvalRingHom u (AddMonoidAlgebra.single n c) = c * ((u ^ n : ℤˣ) : ℤ) := by
  rw [laurentEvalRingHom_def, LaurentPolynomial.single_eq_C_mul_T,
    LaurentPolynomial.eval₂_C_mul_T, RingHom.id_apply]

@[simp]
theorem laurentEvalRingHom_one_comp_weightEvalRingHom :
    (laurentEvalRingHom 1).comp weightEvalRingHom = totalEvalRingHom := by
  refine AddMonoidAlgebra.ringHom_ext (fun r ↦ ?_) (fun pq ↦ ?_)
  · simp [laurentEvalRingHom_def]
  · rw [RingHom.comp_apply, weightEvalRingHom_single, laurentEvalRingHom_single,
      totalEvalRingHom_single, one_zpow, Units.val_one, mul_one]

@[simp]
theorem laurentEvalRingHom_neg_one_comp_chiYEvalRingHom :
    (laurentEvalRingHom (-1)).comp chiYEvalRingHom = totalEvalRingHom := by
  refine AddMonoidAlgebra.ringHom_ext (fun r ↦ ?_) (fun pq ↦ ?_)
  · simp
  · rw [RingHom.comp_apply, chiYEvalRingHom_single, laurentEvalRingHom_single,
      totalEvalRingHom_single, mul_one, ← Int.negOnePow_def, ← Units.val_mul,
      Int.units_mul_self, Units.val_one]

end LaurentAlgebra

/-! ### 2. Mixed Hodge numbers, finite support, and Hodge–Deligne polynomials -/

namespace MixedHodgeStructure

section Definitions

variable {Vℤ : Type u} {Vℚ : Type v} {Vℂ : Type w}
variable [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ] [AddCommGroup Vℂ] [Module ℂ Vℂ]
variable {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ}
variable {hℚ : IsBaseChange ℚ ιℚ} {hℂ : IsBaseChange ℂ ιℂ}
variable (mhs : MixedHodgeStructure hℚ hℂ)

/-- The `(p, q)`-**mixed Hodge number** $h^{p, q}(H)$ of a mixed Hodge structure: the `p`-th Hodge
number of the weight-`(p + q)` pure graded Hodge structure `mhs.gradedHodgeStructure (p + q)`. -/
noncomputable def hodgeNumber (p q : ℤ) : ℕ :=
  (mhs.gradedHodgeStructure (p + q)).hodgeNumber p

theorem hodgeNumber_def (p q : ℤ) :
    mhs.hodgeNumber p q = (mhs.gradedHodgeStructure (p + q)).hodgeNumber p := by
  rfl

private theorem subsingleton_weightGradedRat_of_WQ_eq_bot {k₀ k : ℤ} (hk₀ : mhs.WQ k₀ = ⊥)
    (hk : k ≤ k₀) : Subsingleton (weightGradedRat mhs.WQ k) := by
  refine Submodule.Quotient.subsingleton_iff.mpr (Submodule.submoduleOf_eq_top.mpr ?_)
  rw [eq_bot_mono (mhs.WQ_monotone hk) hk₀]
  exact bot_le

private theorem subsingleton_weightGradedRat_of_WQ_eq_top {k₁ k : ℤ} (hk₁ : mhs.WQ k₁ = ⊤)
    (hk : k₁ < k) : Subsingleton (weightGradedRat mhs.WQ k) := by
  refine Submodule.Quotient.subsingleton_iff.mpr (Submodule.submoduleOf_eq_top.mpr ?_)
  rw [eq_top_mono (mhs.WQ_monotone (by omega : k₁ ≤ k - 1)) hk₁]
  exact le_top

private theorem hodgeNumber_eq_zero_of_subsingleton_graded {p q : ℤ}
    (hsub : Subsingleton (weightGradedRat mhs.WQ (p + q))) :
    mhs.hodgeNumber p q = 0 := by
  have hten : Subsingleton (ℂ ⊗[ℚ] weightGradedRat mhs.WQ (p + q)) :=
    ⟨fun x y ↦ by
      have h0 : ∀ t : ℂ ⊗[ℚ] weightGradedRat mhs.WQ (p + q), t = 0 := fun t ↦ by
        induction t using TensorProduct.inductionOn with
        | tmul z u => rw [hsub.elim u 0, TensorProduct.tmul_zero]
        | add a b ha hb => rw [ha, hb, add_zero]
      exact (h0 x).trans (h0 y).symm⟩
  rw [hodgeNumber_def, HodgeStructureOn.hodgeNumber_def]
  exact Module.finrank_zero_of_subsingleton

/-- Only finitely many bidegrees `(p, q) : ℤ × ℤ` have nonzero mixed Hodge number. -/
theorem finite_setOf_hodgeNumber_ne_zero :
    {pq : ℤ × ℤ | mhs.hodgeNumber pq.1 pq.2 ≠ 0}.Finite := by
  obtain ⟨k₀, hk₀⟩ := mhs.WQ_bot
  obtain ⟨k₁, hk₁⟩ := mhs.WQ_top
  obtain ⟨a, ha⟩ := mhs.F_top
  obtain ⟨b, hb⟩ := mhs.F_bot
  refine ((Set.finite_Icc a b).prod (Set.finite_Icc (k₀ - b) (k₁ - a))).subset ?_
  rintro ⟨p, q⟩ hpq
  simp only [Set.mem_ofPred_eq, ne_eq] at hpq
  have hk_gt : k₀ < p + q := by
    by_contra hle
    exact hpq (mhs.hodgeNumber_eq_zero_of_subsingleton_graded
      (mhs.subsingleton_weightGradedRat_of_WQ_eq_bot hk₀ (not_lt.mp hle)))
  have hk_le : p + q ≤ k₁ := by
    by_contra hgt
    exact hpq (mhs.hodgeNumber_eq_zero_of_subsingleton_graded
      (mhs.subsingleton_weightGradedRat_of_WQ_eq_top hk₁ (not_le.mp hgt)))
  have hp_ge : a ≤ p := by
    by_contra hlt
    have hFtop : (mhs.gradedHodgeStructure (p + q)).F a = ⊤ := by
      rw [gradedHodgeStructure_F, gradedF_of_eq_top hℚ hℂ mhs.WQ mhs.WQ_monotone mhs.F ha]
    have hbot := (mhs.gradedHodgeStructure (p + q)).piece_eq_bot_of_F_eq_top hFtop (not_le.mp hlt)
    rw [hodgeNumber_def, HodgeStructureOn.hodgeNumber_def, hbot, finrank_bot] at hpq
    exact hpq rfl
  have hp_le : p ≤ b := by
    by_contra hgt
    have hFbot : (mhs.gradedHodgeStructure (p + q)).F b = ⊥ := by
      rw [gradedHodgeStructure_F, gradedF_of_eq_bot hℚ hℂ mhs.WQ mhs.WQ_monotone mhs.F hb]
    have hb_le : b ≤ p := (not_le.mp hgt).le
    have hbot := (mhs.gradedHodgeStructure (p + q)).piece_eq_bot_of_F_eq_bot hFbot hb_le
    rw [hodgeNumber_def, HodgeStructureOn.hodgeNumber_def, hbot, finrank_bot] at hpq
    exact hpq rfl
  exact ⟨⟨hp_ge, hp_le⟩, ⟨by omega, by omega⟩⟩

/-- Finite active bidegree support $\mathrm{Supp}_{\mathrm{MHS}}(H) = \{(p, q) \in \mathbb{Z}^2
\mid h^{p, q}(H) \neq 0\}$ of a mixed Hodge structure. -/
noncomputable def hodgeSupport : Finset (ℤ × ℤ) :=
  mhs.finite_setOf_hodgeNumber_ne_zero.toFinset

theorem hodgeSupport_def :
    mhs.hodgeSupport = mhs.finite_setOf_hodgeNumber_ne_zero.toFinset := by
  rfl

@[simp, grind =]
theorem mem_hodgeSupport_iff {pq : ℤ × ℤ} :
    pq ∈ mhs.hodgeSupport ↔ mhs.hodgeNumber pq.1 pq.2 ≠ 0 := by
  simp [hodgeSupport_def]

theorem notMem_hodgeSupport_iff {pq : ℤ × ℤ} :
    pq ∉ mhs.hodgeSupport ↔ mhs.hodgeNumber pq.1 pq.2 = 0 := by
  rw [mem_hodgeSupport_iff, not_ne_iff]

/-- The **mixed Hodge Laurent polynomial**
$P_{\mathrm{Hodge}}(H; u, v) = \sum_{(p, q)} h^{p, q}(H)\, u^p v^q \in \mathbb{Z}[\mathbb{Z}^2]$. -/
noncomputable def hodgePolynomial : AddMonoidAlgebra ℤ (ℤ × ℤ) :=
  ∑ pq ∈ mhs.hodgeSupport, AddMonoidAlgebra.single pq (mhs.hodgeNumber pq.1 pq.2 : ℤ)

theorem hodgePolynomial_def :
    mhs.hodgePolynomial =
      ∑ pq ∈ mhs.hodgeSupport, AddMonoidAlgebra.single pq (mhs.hodgeNumber pq.1 pq.2 : ℤ) := by
  rfl

@[simp, grind =]
theorem hodgePolynomial_apply (p q : ℤ) :
    mhs.hodgePolynomial.coeff (p, q) = (mhs.hodgeNumber p q : ℤ) := by
  rw [hodgePolynomial_def, AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  by_cases hpq : (p, q) ∈ mhs.hodgeSupport
  · rw [Finset.sum_eq_single (p, q)]
    · simp
    · intro b _ hb
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne (Ne.symm hb)]
    · intro hnot
      exact absurd hpq hnot
  · rw [Finset.sum_eq_zero]
    · rw [mhs.notMem_hodgeSupport_iff.mp hpq, Nat.cast_zero]
    · intro b hb
      have hbne : (p, q) ≠ b := fun heq ↦ hpq (heq ▸ hb)
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hbne]

@[simp]
theorem support_coeff_hodgePolynomial :
    mhs.hodgePolynomial.coeff.support = mhs.hodgeSupport := by
  ext ⟨p, q⟩
  simp [Finsupp.mem_support_iff]

/-- The **Hodge–Deligne $E$-polynomial**
$E(H; u, v) = \sum_{(p, q)} (-1)^{p+q} h^{p, q}(H)\, u^p v^q \in \mathbb{Z}[\mathbb{Z}^2]$. -/
noncomputable def ePolynomial : AddMonoidAlgebra ℤ (ℤ × ℤ) :=
  ∑ pq ∈ mhs.hodgeSupport,
    AddMonoidAlgebra.single pq ((pq.1 + pq.2).negOnePow * (mhs.hodgeNumber pq.1 pq.2 : ℤ))

theorem ePolynomial_def :
    mhs.ePolynomial =
      ∑ pq ∈ mhs.hodgeSupport,
        AddMonoidAlgebra.single pq ((pq.1 + pq.2).negOnePow * (mhs.hodgeNumber pq.1 pq.2 : ℤ)) := by
  rfl

@[simp, grind =]
theorem ePolynomial_apply (p q : ℤ) :
    mhs.ePolynomial.coeff (p, q) = (p + q).negOnePow * (mhs.hodgeNumber p q : ℤ) := by
  rw [ePolynomial_def, AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  by_cases hpq : (p, q) ∈ mhs.hodgeSupport
  · rw [Finset.sum_eq_single (p, q)]
    · simp
    · intro b _ hb
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne (Ne.symm hb)]
    · intro hnot
      exact absurd hpq hnot
  · rw [Finset.sum_eq_zero]
    · rw [mhs.notMem_hodgeSupport_iff.mp hpq, Nat.cast_zero, mul_zero]
    · intro b hb
      have hbne : (p, q) ≠ b := fun heq ↦ hpq (heq ▸ hb)
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hbne]

@[simp]
theorem support_coeff_ePolynomial :
    mhs.ePolynomial.coeff.support = mhs.hodgeSupport := by
  ext ⟨p, q⟩
  simp only [Finsupp.mem_support_iff, ePolynomial_apply, mem_hodgeSupport_iff, ne_eq,
    mul_eq_zero, Units.ne_zero, false_or, Nat.cast_eq_zero]

/-- Sign-scaling bridge $E(H; u, v) = P_{\mathrm{Hodge}}(H; -u, -v)$. -/
theorem hodgeSignRingEquiv_hodgePolynomial :
    hodgeSignRingEquiv mhs.hodgePolynomial = mhs.ePolynomial := by
  ext ⟨p, q⟩
  simp

/-- Inverse sign-scaling bridge $P_{\mathrm{Hodge}}(H; u, v) = E(H; -u, -v)$. -/
theorem hodgeSignRingEquiv_ePolynomial :
    hodgeSignRingEquiv mhs.ePolynomial = mhs.hodgePolynomial := by
  rw [← mhs.hodgeSignRingEquiv_hodgePolynomial]
  exact hodgeSignRingEquiv.symm_apply_apply mhs.hodgePolynomial

/-- The **weight Laurent polynomial** $W_E(H; t) = E(H; t, t) \in \mathbb{Z}[t^{\pm 1}]$. -/
noncomputable def weightPolynomial : LaurentPolynomial ℤ :=
  weightEvalRingHom mhs.ePolynomial

theorem weightPolynomial_def :
    mhs.weightPolynomial = weightEvalRingHom mhs.ePolynomial := by
  rfl

/-- Sum expansion of `weightPolynomial` over `mhs.hodgeSupport`. -/
theorem weightPolynomial_eq_sum :
    mhs.weightPolynomial =
      ∑ pq ∈ mhs.hodgeSupport,
        AddMonoidAlgebra.single (pq.1 + pq.2)
          ((pq.1 + pq.2).negOnePow * (mhs.hodgeNumber pq.1 pq.2 : ℤ)) := by
  rw [weightPolynomial_def, ePolynomial_def, map_sum]
  exact Finset.sum_congr rfl fun pq _ ↦ weightEvalRingHom_single pq _

/-- Coefficient of $t^k$ in $W_E(H; t)$. -/
@[simp, grind =]
theorem weightPolynomial_coeff (k : ℤ) :
    mhs.weightPolynomial.coeff k =
      ∑ pq ∈ mhs.hodgeSupport with pq.1 + pq.2 = k,
        (k.negOnePow : ℤ) * (mhs.hodgeNumber pq.1 pq.2 : ℤ) := by
  rw [mhs.weightPolynomial_eq_sum, AddMonoidAlgebra.coeff_sum, Finset.sum_apply', Finset.sum_filter]
  refine Finset.sum_congr rfl fun pq _ ↦ ?_
  rw [AddMonoidAlgebra.coeff_single]
  by_cases h : pq.1 + pq.2 = k
  · subst h; simp
  · simp [Finsupp.single_eq_of_ne (Ne.symm h), h]

/-- The **Hodge $\chi_y$-Laurent polynomial** $\chi_y(H) = E(H; -y, 1) \in
\mathbb{Z}[y^{\pm 1}]$. -/
noncomputable def chiYPolynomial : LaurentPolynomial ℤ :=
  chiYEvalRingHom mhs.ePolynomial

theorem chiYPolynomial_def :
    mhs.chiYPolynomial = chiYEvalRingHom mhs.ePolynomial := by
  rfl

/-- Sum expansion of `chiYPolynomial` over `mhs.hodgeSupport`. -/
theorem chiYPolynomial_eq_sum :
    mhs.chiYPolynomial =
      ∑ pq ∈ mhs.hodgeSupport,
        AddMonoidAlgebra.single pq.1 (pq.2.negOnePow * (mhs.hodgeNumber pq.1 pq.2 : ℤ)) := by
  rw [chiYPolynomial_def, ePolynomial_def, map_sum]
  refine Finset.sum_congr rfl fun pq _ ↦ ?_
  rw [chiYEvalRingHom_single, Int.negOnePow_add, Units.val_mul, ← mul_assoc, ← mul_assoc,
    ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]

/-- Coefficient of $y^p$ in $\chi_y(H) = E(H; -y, 1)$. -/
@[simp, grind =]
theorem chiYPolynomial_coeff (p : ℤ) :
    mhs.chiYPolynomial.coeff p =
      ∑ pq ∈ mhs.hodgeSupport with pq.1 = p,
        (pq.2.negOnePow : ℤ) * (mhs.hodgeNumber pq.1 pq.2 : ℤ) := by
  rw [mhs.chiYPolynomial_eq_sum, AddMonoidAlgebra.coeff_sum, Finset.sum_apply', Finset.sum_filter]
  refine Finset.sum_congr rfl fun pq _ ↦ ?_
  rw [AddMonoidAlgebra.coeff_single]
  by_cases h : pq.1 = p
  · simp [h]
  · simp [Finsupp.single_eq_of_ne (Ne.symm h), h]

/-- The **signed Euler evaluation** $\chi(H) = E(H; 1, 1) \in \mathbb{Z}$. -/
noncomputable def eulerChar : ℤ :=
  totalEvalRingHom mhs.ePolynomial

theorem eulerChar_def :
    mhs.eulerChar = totalEvalRingHom mhs.ePolynomial := by
  rfl

/-- Explicit finite-sum formula for `mhs.eulerChar`. -/
theorem eulerChar_eq_sum :
    mhs.eulerChar =
      ∑ pq ∈ mhs.hodgeSupport, (pq.1 + pq.2).negOnePow * (mhs.hodgeNumber pq.1 pq.2 : ℤ) := by
  rw [eulerChar_def, ePolynomial_def, map_sum]
  exact Finset.sum_congr rfl fun pq _ ↦ totalEvalRingHom_single pq _

/-- The **total Hodge rank** $P_{\mathrm{Hodge}}(H; 1, 1) = \sum_{(p, q)} h^{p, q}(H) \in
\mathbb{N}$. -/
noncomputable def totalHodgeRank : ℕ :=
  ∑ pq ∈ mhs.hodgeSupport, mhs.hodgeNumber pq.1 pq.2

theorem totalHodgeRank_def :
    mhs.totalHodgeRank = ∑ pq ∈ mhs.hodgeSupport, mhs.hodgeNumber pq.1 pq.2 := by
  rfl

/-- Evaluating $P_{\mathrm{Hodge}}(H; 1, 1)$ in $\mathbb{Z}$ recovers `(mhs.totalHodgeRank : ℤ)`. -/
@[simp]
theorem totalEvalRingHom_hodgePolynomial :
    totalEvalRingHom mhs.hodgePolynomial = (mhs.totalHodgeRank : ℤ) := by
  rw [hodgePolynomial_def, totalHodgeRank_def, map_sum, Nat.cast_sum]
  exact Finset.sum_congr rfl fun pq _ ↦ totalEvalRingHom_single pq _

/-- Evaluating $E(H; -1, -1)$ recovers `(mhs.totalHodgeRank : ℤ)`. -/
@[simp]
theorem totalEvalRingHom_hodgeSignRingEquiv_ePolynomial :
    totalEvalRingHom (hodgeSignRingEquiv mhs.ePolynomial) = (mhs.totalHodgeRank : ℤ) := by
  rw [mhs.hodgeSignRingEquiv_ePolynomial, mhs.totalEvalRingHom_hodgePolynomial]

/-- Evaluating $W_E(H; t)$ at $t = 1$ yields $\chi(H) = E(H; 1, 1)$. -/
@[simp]
theorem laurentEvalRingHom_one_weightPolynomial :
    laurentEvalRingHom 1 mhs.weightPolynomial = mhs.eulerChar := by
  rw [weightPolynomial_def, eulerChar_def, ← RingHom.comp_apply,
    laurentEvalRingHom_one_comp_weightEvalRingHom]

/-- Evaluating $W_E(H; t)$ at $t = -1$ yields $P_{\mathrm{Hodge}}(H; 1, 1)$. -/
@[simp]
theorem laurentEvalRingHom_neg_one_weightPolynomial :
    laurentEvalRingHom (-1) mhs.weightPolynomial = (mhs.totalHodgeRank : ℤ) := by
  rw [mhs.weightPolynomial_eq_sum, totalHodgeRank_def, map_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun pq _ ↦ ?_
  rw [laurentEvalRingHom_single, mul_comm, ← Int.negOnePow_def, ← mul_assoc,
    ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]

/-- Evaluating $\chi_y(H) = E(H; -y, 1)$ at $y = -1$ yields $\chi(H) = E(H; 1, 1)$. -/
@[simp]
theorem laurentEvalRingHom_neg_one_chiYPolynomial :
    laurentEvalRingHom (-1) mhs.chiYPolynomial = mhs.eulerChar := by
  rw [chiYPolynomial_def, eulerChar_def, ← RingHom.comp_apply,
    laurentEvalRingHom_neg_one_comp_chiYEvalRingHom]

/-! ### 3. Deligne-piece identification, conjugation symmetry, and dimension partition -/

/-- Canonical $\mathbb{C}$-linear isomorphism $I^{p, q}(H) \xrightarrow{\sim}
\mathrm{gr}^{W_{\mathbb{C}}}_{p+q}(H)^{p, q}$ obtained by restricting the complex weight-graded
quotient projection to Deligne's bigrading piece. -/
noncomputable def deligneSplittingComplexGradedEquiv (p q : ℤ) :
    mhs.deligneSplitting p q ≃ₗ[ℂ] (mhs.complexGradedHodgeStructure (p + q)).piece p := by
  let S : Submodule ℂ (mhs.WC (p + q)) :=
    (mhs.deligneSplitting p q).submoduleOf (mhs.WC (p + q))
  let incl : mhs.deligneSplitting p q ≃ₗ[ℂ] S :=
    (Submodule.comapSubtypeEquivOfLe (mhs.deligneSplitting_le_WC p q)).symm
  let qmap := ((mhs.WC (p + q - 1)).submoduleOf (mhs.WC (p + q))).mkQ
  have hdisj : Disjoint S (LinearMap.ker qmap) := by
    rw [Submodule.ker_mkQ, Submodule.disjoint_def]
    intro x hxI hxW
    exact Subtype.ext ((mhs.deligneSplitting_disjoint_WC p q).le_bot ⟨hxI, hxW⟩)
  have hker_sub : LinearMap.ker (qmap.domRestrict S) = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro x y hxy
    have hdiff : (x - y).1 ∈ LinearMap.ker qmap := by
      rw [LinearMap.mem_ker, Submodule.coe_sub, map_sub, sub_eq_zero]
      exact hxy
    have h0 : (x - y).1 = 0 := Submodule.disjoint_def.mp hdisj (x - y).1 (x - y).2 hdiff
    exact sub_eq_zero.mp (Subtype.ext h0)
  have hrange : LinearMap.range (qmap.domRestrict S) = S.map qmap := by
    ext y
    simp only [LinearMap.mem_range, LinearMap.domRestrict_apply, Submodule.mem_map]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨x.1, x.2, hx⟩, fun ⟨x, hx, hy⟩ ↦ ⟨⟨x, hx⟩, hy⟩⟩
  exact incl.trans
    (LinearEquiv.ofInjective (qmap.domRestrict S) (LinearMap.ker_eq_bot.mp hker_sub) ≪≫ₗ
      LinearEquiv.ofEq _ _ (hrange.trans (mhs.map_deligneSplitting_eq_piece p q)))

@[simp, grind =]
theorem coe_deligneSplittingComplexGradedEquiv_apply (p q : ℤ)
    (x : mhs.deligneSplitting p q) :
    ((mhs.deligneSplittingComplexGradedEquiv p q x :
        (mhs.complexGradedHodgeStructure (p + q)).piece p) :
      weightGradedComplex mhs.WC (p + q)) =
      Submodule.Quotient.mk ⟨x.1, mhs.deligneSplitting_le_WC p q x.2⟩ := by
  rw [deligneSplittingComplexGradedEquiv]
  rfl

/-- Canonical $\mathbb{C}$-linear isomorphism $I^{p, q}(H) \xrightarrow{\sim}
\mathrm{gr}^W_{p+q}(H)^{p, q}$ onto the `p`-th Hodge component of the complexified rational
weight-graded piece. -/
noncomputable def deligneSplittingGradedEquiv (p q : ℤ) :
    mhs.deligneSplitting p q ≃ₗ[ℂ] (mhs.gradedHodgeStructure (p + q)).piece p :=
  (mhs.deligneSplittingComplexGradedEquiv p q).trans
    ((gradedComplexEquiv hℚ hℂ mhs.WQ mhs.WQ_monotone (p + q)).ofSubmodules
      ((mhs.gradedHodgeStructure (p + q)).piece p)
      ((mhs.complexGradedHodgeStructure (p + q)).piece p)
      (mhs.map_gradedHodgeStructure_piece (p + q) p)).symm

theorem deligneSplittingGradedEquiv_def (p q : ℤ) :
    mhs.deligneSplittingGradedEquiv p q =
      (mhs.deligneSplittingComplexGradedEquiv p q).trans
        ((gradedComplexEquiv hℚ hℂ mhs.WQ mhs.WQ_monotone (p + q)).ofSubmodules
          ((mhs.gradedHodgeStructure (p + q)).piece p)
          ((mhs.complexGradedHodgeStructure (p + q)).piece p)
          (mhs.map_gradedHodgeStructure_piece (p + q) p)).symm := by
  rfl

@[simp, grind =]
theorem coe_deligneSplittingGradedEquiv_apply (p q : ℤ) (x : mhs.deligneSplitting p q) :
    ((mhs.deligneSplittingGradedEquiv p q x : (mhs.gradedHodgeStructure (p + q)).piece p) :
        ℂ ⊗[ℚ] weightGradedRat mhs.WQ (p + q)) =
      (gradedComplexEquiv hℚ hℂ mhs.WQ mhs.WQ_monotone (p + q)).symm
        (Submodule.Quotient.mk ⟨x.1, mhs.deligneSplitting_le_WC p q x.2⟩) := by
  let e := gradedComplexEquiv hℚ hℂ mhs.WQ mhs.WQ_monotone (p + q)
  let eSub := e.ofSubmodules ((mhs.gradedHodgeStructure (p + q)).piece p)
    ((mhs.complexGradedHodgeStructure (p + q)).piece p)
    (mhs.map_gradedHodgeStructure_piece (p + q) p)
  apply e.injective
  rw [e.apply_symm_apply, deligneSplittingGradedEquiv_def, LinearEquiv.trans_apply]
  have hcoe : ∀ z : (mhs.complexGradedHodgeStructure (p + q)).piece p,
      e (eSub.symm z : ℂ ⊗[ℚ] weightGradedRat mhs.WQ (p + q)) = z.1 := fun z ↦ by
    have hz : eSub (eSub.symm z) = z := eSub.apply_symm_apply z
    exact congrArg Subtype.val hz
  rw [hcoe, coe_deligneSplittingComplexGradedEquiv_apply]

@[grind =]
theorem gradedComplexEquiv_deligneSplittingGradedEquiv_apply (p q : ℤ)
    (x : mhs.deligneSplitting p q) :
    gradedComplexEquiv hℚ hℂ mhs.WQ mhs.WQ_monotone (p + q)
        (mhs.deligneSplittingGradedEquiv p q x : ℂ ⊗[ℚ] weightGradedRat mhs.WQ (p + q)) =
      Submodule.Quotient.mk ⟨x.1, mhs.deligneSplitting_le_WC p q x.2⟩ := by
  simp

/-- **Unconditional Deligne-piece dimension identity**:
`Module.finrank ℂ (mhs.deligneSplitting p q) = mhs.hodgeNumber p q`. -/
theorem finrank_deligneSplitting (p q : ℤ) :
    Module.finrank ℂ (mhs.deligneSplitting p q) = mhs.hodgeNumber p q := by
  rw [hodgeNumber_def, HodgeStructureOn.hodgeNumber_def]
  exact (mhs.deligneSplittingGradedEquiv p q).finrank_eq

/-- **Mixed Hodge conjugation symmetry**: $h^{p, q}(H) = h^{q, p}(H)$ for all $(p, q) \in
\mathbb{Z}^2$. -/
theorem hodgeNumber_symm (p q : ℤ) :
    mhs.hodgeNumber p q = mhs.hodgeNumber q p := by
  rw [hodgeNumber_def, (mhs.gradedHodgeStructure (p + q)).hodgeNumber_symm p, add_sub_cancel_left,
    add_comm p q, ← hodgeNumber_def]

/-- Bidegree swap invariance of `mhs.hodgeSupport`. -/
theorem swap_mem_hodgeSupport_iff {pq : ℤ × ℤ} :
    pq.swap ∈ mhs.hodgeSupport ↔ pq ∈ mhs.hodgeSupport := by
  simp [mhs.hodgeNumber_symm pq.2 pq.1]

/-- Coordinate-swap symmetry $P_{\mathrm{Hodge}}(H; v, u) = P_{\mathrm{Hodge}}(H; u, v)$. -/
@[simp]
theorem hodgeSwapAlgEquiv_hodgePolynomial :
    hodgeSwapAlgEquiv mhs.hodgePolynomial = mhs.hodgePolynomial := by
  ext ⟨p, q⟩
  simp [mhs.hodgeNumber_symm q p]

/-- Coordinate-swap symmetry $E(H; v, u) = E(H; u, v)$. -/
@[simp]
theorem hodgeSwapAlgEquiv_ePolynomial :
    hodgeSwapAlgEquiv mhs.ePolynomial = mhs.ePolynomial := by
  ext ⟨p, q⟩
  simp [add_comm q p, mhs.hodgeNumber_symm q p]

private theorem finrank_complex_eq_finrank_rat (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ) :
    Module.finrank ℂ Vℂ = Module.finrank ℚ Vℚ := by
  rw [← (rationalToComplexLinearEquiv hℚ hℂ).finrank_eq, Module.finrank_baseChange]

private theorem finiteDimensional_complex_of_rat (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ)
    [FiniteDimensional ℚ Vℚ] :
    FiniteDimensional ℂ Vℂ :=
  Module.Finite.equiv (rationalToComplexLinearEquiv hℚ hℂ)

/-- On `[FiniteDimensional ℚ Vℚ]`, a mixed Hodge number vanishes if and only if the corresponding
Deligne bigrading piece $I^{p, q}(H)$ is trivial. -/
theorem hodgeNumber_eq_zero_iff [FiniteDimensional ℚ Vℚ] (p q : ℤ) :
    mhs.hodgeNumber p q = 0 ↔ mhs.deligneSplitting p q = ⊥ := by
  have := finiteDimensional_complex_of_rat hℚ hℂ
  rw [← mhs.finrank_deligneSplitting p q]
  exact Submodule.finrank_eq_zero

/-- On `[FiniteDimensional ℚ Vℚ]`, membership in `mhs.hodgeSupport` is equivalent to nonvanishing
of `mhs.deligneSplitting pq.1 pq.2`. -/
theorem mem_hodgeSupport_iff_deligneSplitting_ne_bot [FiniteDimensional ℚ Vℚ] {pq : ℤ × ℤ} :
    pq ∈ mhs.hodgeSupport ↔ mhs.deligneSplitting pq.1 pq.2 ≠ ⊥ := by
  rw [mem_hodgeSupport_iff, ne_eq, mhs.hodgeNumber_eq_zero_iff]

/-- **Dimension partition (complex form)**: when `Vℚ` is finite-dimensional over `ℚ`, the mixed
Hodge numbers of `mhs` sum over `mhs.hodgeSupport` to `Module.finrank ℂ Vℂ`. -/
theorem sum_hodgeSupport_hodgeNumber_eq_finrank_complex [FiniteDimensional ℚ Vℚ] :
    ∑ pq ∈ mhs.hodgeSupport, mhs.hodgeNumber pq.1 pq.2 = Module.finrank ℂ Vℂ := by
  have := finiteDimensional_complex_of_rat hℚ hℂ
  have hfin_ne_bot : {pq : ℤ × ℤ | mhs.deligneSplittingFamily pq ≠ ⊥}.Finite := by
    refine mhs.finite_setOf_hodgeNumber_ne_zero.subset fun pq hpq ↦ ?_
    rw [Set.mem_ofPred_eq, deligneSplittingFamily_apply] at hpq
    rw [Set.mem_ofPred_eq, ne_eq, mhs.hodgeNumber_eq_zero_iff]
    exact hpq
  have hsum := TauCeti.finsum_finrank_eq_finrank_of_isInternal
    mhs.isInternal_deligneSplittingFamily hfin_ne_bot
  have hsupp : Function.support (fun pq : ℤ × ℤ ↦
      Module.finrank ℂ (mhs.deligneSplittingFamily pq)) ⊆ mhs.hodgeSupport := by
    intro pq hpq
    rw [Function.mem_support, deligneSplittingFamily_apply, mhs.finrank_deligneSplitting] at hpq
    exact mhs.mem_hodgeSupport_iff.mpr hpq
  rw [finsum_eq_sum_of_support_subset _ hsupp] at hsum
  refine (Finset.sum_congr rfl fun pq _ ↦ ?_).trans hsum
  rw [deligneSplittingFamily_apply, mhs.finrank_deligneSplitting]

/-- **Dimension partition (rational form)**: when `Vℚ` is finite-dimensional over `ℚ`, the mixed
Hodge numbers of `mhs` sum over `mhs.hodgeSupport` to `Module.finrank ℚ Vℚ`. -/
theorem sum_hodgeSupport_hodgeNumber_eq_finrank_rat [FiniteDimensional ℚ Vℚ] :
    ∑ pq ∈ mhs.hodgeSupport, mhs.hodgeNumber pq.1 pq.2 = Module.finrank ℚ Vℚ :=
  mhs.sum_hodgeSupport_hodgeNumber_eq_finrank_complex.trans
    (finrank_complex_eq_finrank_rat hℚ hℂ)

/-- On `[FiniteDimensional ℚ Vℚ]`, `mhs.totalHodgeRank` equals `Module.finrank ℚ Vℚ`. -/
@[simp]
theorem totalHodgeRank_eq_finrank_rat [FiniteDimensional ℚ Vℚ] :
    mhs.totalHodgeRank = Module.finrank ℚ Vℚ :=
  mhs.sum_hodgeSupport_hodgeNumber_eq_finrank_rat

end Definitions

/-! ### 4. Pure Hodge structures and Tate mixed Hodge structures -/

section PureAndTate

variable {Vℤ : Type u} {Vℚ : Type v} {Vℂ : Type w}
variable [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ] [AddCommGroup Vℂ] [Module ℂ Vℂ]
variable {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ}
variable (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ) {n : ℤ} (hs : HodgeStructure hℂ n)

/-- Mixed Hodge numbers of a pure weight-`n` Hodge structure viewed as mixed: `hs.hodgeNumber p`
on the antidiagonal `p + q = n` and `0` elsewhere. -/
@[simp]
theorem ofPure_hodgeNumber (p q : ℤ) :
    (MixedHodgeStructure.ofPure (Vℚ := Vℚ) hℚ hℂ hs).hodgeNumber p q =
      if p + q = n then hs.hodgeNumber p else 0 := by
  rw [← finrank_deligneSplitting]
  by_cases hpq : p + q = n
  · rw [ofPure_deligneSplitting_eq_piece_of_add_eq hℚ hℂ hs hpq, HodgeStructureOn.hodgeNumber_def]
    simp [hpq]
  · rw [ofPure_deligneSplitting_eq_bot_of_add_ne hℚ hℂ hs hpq, finrank_bot]
    simp [hpq]

/-- Mixed Hodge polynomial of a pure weight-`n` Hodge structure viewed as mixed. -/
theorem ofPure_hodgePolynomial :
    (MixedHodgeStructure.ofPure (Vℚ := Vℚ) hℚ hℂ hs).hodgePolynomial =
      ∑ p ∈ hs.hodgeSupport, AddMonoidAlgebra.single (p, n - p) (hs.hodgeNumber p : ℤ) := by
  ext ⟨p, q⟩
  rw [hodgePolynomial_apply, ofPure_hodgeNumber, AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  by_cases hpq : p + q = n
  · simp only [hpq, ↓reduceIte]
    have hq : q = n - p := by omega
    subst hq
    by_cases hp : p ∈ hs.hodgeSupport
    · rw [Finset.sum_eq_single p]
      · simp
      · intro r _ hr
        have hne : (p, n - p) ≠ (r, n - r) := fun h ↦ hr (Prod.mk.inj h).1.symm
        rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne]
      · intro hnot
        exact absurd hp hnot
    · rw [Finset.sum_eq_zero]
      · rw [HodgeStructureOn.hodgeNumber_def, hs.notMem_hodgeSupport_iff.mp hp, finrank_bot,
          Nat.cast_zero]
      · intro r hr
        have hne : (p, n - p) ≠ (r, n - r) := fun h ↦ hp ((Prod.mk.inj h).1 ▸ hr)
        rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne]
  · simp only [hpq, ↓reduceIte, Nat.cast_zero]
    symm
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hne : (p, q) ≠ (r, n - r) := fun h ↦ hpq (by have := Prod.mk.inj h; omega)
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne]

/-- Hodge–Deligne $E$-polynomial of a pure weight-`n` Hodge structure viewed as mixed. -/
theorem ofPure_ePolynomial :
    (MixedHodgeStructure.ofPure (Vℚ := Vℚ) hℚ hℂ hs).ePolynomial =
      ∑ p ∈ hs.hodgeSupport,
        AddMonoidAlgebra.single (p, n - p) ((n.negOnePow : ℤ) * (hs.hodgeNumber p : ℤ)) := by
  rw [← hodgeSignRingEquiv_hodgePolynomial, ofPure_hodgePolynomial, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [hodgeSignRingEquiv_single, add_sub_cancel]

end PureAndTate

end MixedHodgeStructure

section TateMixed

private theorem tateMixed_def (m : ℤ) :
    tateMixed m =
      MixedHodgeStructure.ofPure (IsBaseChange.linearMap ℤ ℚ) isBaseChange_tateLatticeMap
        (tate m) := by
  rfl

/-- Rational weight filtration of the Tate mixed Hodge structure $\mathbb{Z}(m)$. -/
@[simp, grind =]
theorem tateMixed_WQ (m k : ℤ) :
    (tateMixed m).WQ k = concentratedWeightFiltration ℚ (-2 * m) k := by
  rw [tateMixed_def, MixedHodgeStructure.ofPure_WQ]

/-- Hodge filtration of the Tate mixed Hodge structure $\mathbb{Z}(m)$. -/
@[simp, grind =]
theorem tateMixed_F (m p : ℤ) :
    (tateMixed m).F p = (tate m).F p := by
  rw [tateMixed_def, MixedHodgeStructure.ofPure_F]

private theorem tateMixed_deligneSplitting (m p q : ℤ) :
    (tateMixed m).deligneSplitting p q =
      if p = -m ∧ q = -m then (⊤ : Submodule ℂ ℂ) else ⊥ := by
  rw [tateMixed_def m]
  by_cases hpq : p + q = -2 * m
  · rw [MixedHodgeStructure.ofPure_deligneSplitting_eq_piece_of_add_eq _ _ (tate m) hpq,
      tate_piece]
    by_cases hp : p = -m
    · have hq : q = -m := by omega
      simp [hp, hq]
    · simp [hp]
  · rw [MixedHodgeStructure.ofPure_deligneSplitting_eq_bot_of_add_ne _ _ (tate m) hpq]
    have hnot : ¬ (p = -m ∧ q = -m) := fun ⟨hp, hq⟩ ↦ hpq (by omega)
    simp [hnot]

/-- Mixed Hodge numbers of the Tate mixed Hodge structure $\mathbb{Z}(m)$: `1` at `(-m, -m)` and
`0` elsewhere. -/
@[simp]
theorem tateMixed_hodgeNumber (m p q : ℤ) :
    (tateMixed m).hodgeNumber p q = if p = -m ∧ q = -m then 1 else 0 := by
  rw [← (tateMixed m).finrank_deligneSplitting p q, tateMixed_deligneSplitting]
  by_cases h : p = -m ∧ q = -m
  · have hite : (if p = -m ∧ q = -m then (⊤ : Submodule ℂ ℂ) else ⊥) = ⊤ := by simp [h]
    rw [hite, finrank_top, Module.finrank_self]
    simp [h]
  · have hite : (if p = -m ∧ q = -m then (⊤ : Submodule ℂ ℂ) else ⊥) = ⊥ := by simp [h]
    rw [hite, finrank_bot]
    simp [h]

/-- Support of the Tate mixed Hodge structure $\mathbb{Z}(m)$ is `{(-m, -m)}`. -/
@[simp]
theorem tateMixed_hodgeSupport (m : ℤ) :
    (tateMixed m).hodgeSupport = {(-m, -m)} := by
  ext ⟨p, q⟩
  simp only [MixedHodgeStructure.mem_hodgeSupport_iff, tateMixed_hodgeNumber, ne_eq,
    Finset.mem_singleton, Prod.mk.injEq]
  by_cases h : p = -m ∧ q = -m <;> simp [h]

/-- Mixed Hodge polynomial of $\mathbb{Z}(m)$ is $u^{-m} v^{-m}$. -/
@[simp]
theorem tateMixed_hodgePolynomial (m : ℤ) :
    (tateMixed m).hodgePolynomial = AddMonoidAlgebra.single (-m, -m) 1 := by
  rw [MixedHodgeStructure.hodgePolynomial_def, tateMixed_hodgeSupport, Finset.sum_singleton]
  simp

/-- Hodge–Deligne $E$-polynomial of $\mathbb{Z}(m)$ is $u^{-m} v^{-m}$. -/
@[simp]
theorem tateMixed_ePolynomial (m : ℤ) :
    (tateMixed m).ePolynomial = AddMonoidAlgebra.single (-m, -m) 1 := by
  rw [← (tateMixed m).hodgeSignRingEquiv_hodgePolynomial, tateMixed_hodgePolynomial,
    hodgeSignRingEquiv_single]
  have heven : Even (-m + -m) := ⟨-m, by ring⟩
  rw [Int.negOnePow_even _ heven, Units.val_one, one_mul]

/-- Weight Laurent polynomial of $\mathbb{Z}(m)$ is $t^{-2m}$. -/
@[simp]
theorem tateMixed_weightPolynomial (m : ℤ) :
    (tateMixed m).weightPolynomial = AddMonoidAlgebra.single (-2 * m) 1 := by
  rw [MixedHodgeStructure.weightPolynomial_def, tateMixed_ePolynomial, weightEvalRingHom_single]
  congr 1; ring

/-- Hodge $\chi_y$-polynomial of $\mathbb{Z}(m)$ is $(-1)^m y^{-m}$. -/
@[simp]
theorem tateMixed_chiYPolynomial (m : ℤ) :
    (tateMixed m).chiYPolynomial = AddMonoidAlgebra.single (-m) (m.negOnePow : ℤ) := by
  rw [MixedHodgeStructure.chiYPolynomial_def, tateMixed_ePolynomial, chiYEvalRingHom_single,
    Int.negOnePow_neg, mul_one]

/-- Signed Euler evaluation of $\mathbb{Z}(m)$ is `1`. -/
@[simp]
theorem tateMixed_eulerChar (m : ℤ) :
    (tateMixed m).eulerChar = 1 := by
  rw [MixedHodgeStructure.eulerChar_def, tateMixed_ePolynomial, totalEvalRingHom_single]

end TateMixed

end TauCeti.Hodge
