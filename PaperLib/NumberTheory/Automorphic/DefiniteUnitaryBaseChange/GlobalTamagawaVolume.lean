/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.ArthurParameterWeights
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.CompactTraceFormula
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.DefiniteClassNumber
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.KottwitzSignProduct
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.StableConjugacyUnitary
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.StabilizedTwistedTrace
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.TwistedWeylIntegration

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Rat.Cast.Order
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Global Tamagawa Numbers, Orbifold Mass Formulas, and Kottwitz–Labesse Stabilization Coefficients

Unconditional algebraic and arithmetic-measure theory of global Tamagawa numbers, finite
double-coset orbifold mass formulas, and Kottwitz–Labesse endoscopic stabilization coefficients
$\iota(G, H)$ for definite unitary groups (Ono 1965; Kottwitz 1984, 1988; Gross 1999; Labesse
2011, Astérisque 336 §§2–5) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Ono–Kottwitz Tamagawa formula**: $\tau_{\mathrm{OK}} = |\pi_0(Z(\widehat{G})^\Gamma)| /
   |\ker^1(F, Z(\widehat{G}))|$, product multiplicativity, $\tau(\mathrm{U}(n)) = 2$ ($n \ge 1$),
   $\tau(\mathrm{U}(0)) = \tau(\mathrm{SU}(n)) = \tau(\mathrm{GL}_n) = 1$,
   $\tau(\prod_a \mathrm{U}(m_a)) = 2^{\#\{a \mid m_a \ge 1\}}$, and bridges to `SignNormKernel`
   and `KottwitzSignProduct` (`tamagawa_prod_invariant_under_kottwitzRescale`).
2. **Weighted orbifold mass and Hecke preservation**: $M(X, \Gamma) = \sum_{x \in X}
   |\Gamma_x|^{-1} \in \mathbb{Q}_{>0}$, orbit–stabilizer fiber scaling, level invariance of
   $M(\Gamma, K_f) \cdot \mathrm{vol}(K_f)$, Haar-normalized orbifold-weighted diagonal pairing
   $P_{\mathrm{orb}}(1_{K_f}; \mathrm{vol}_{K_f}) = M(\Gamma, K_f) \cdot \mathrm{vol}(K_f)$
   (strictly level-invariant), identity/torsion trace splitting, class-equation mass, and
   Hecke-correspondence preservation.
3. **Kottwitz–Labesse stabilization coefficients $\iota(G, H)$**: positive-block symmetry group
   `multiBlockSymGroup m` with $|\Lambda(H_m)| = \prod_k (\mathrm{mult}_m(k))!$, exact formula
   $\iota(G, H) = \tau(G) \cdot (\tau(H) \cdot |\Lambda(H)|)^{-1}$, standard/twisted/multi-block
   specializations, and bridges to `TwistedTraceComparison`.
4. **Stabilized trace weights and Weyl volume ratios**: bridges to
   `StableConjugacyUnitary.global_stabilization_sum_ker_obs` and `StabilizedTwistedTrace`, ordered
   vs. unordered split grouping via $|\mathrm{Out}|$, Weyl-Jacobian / Adams–Johnson packet-size
   ratio (`weylVolume_normalization`, `adamsJohnsonPacketSize`), weight conservation $(n+3)/4$,
   and rational bounds.
5. **Low-rank computations ($n = 1, 2, 3, 4$) and sharpness counterexamples**: explicit Tamagawa
   numbers, stabilization coefficients, an $S_4$ double-coset realization with class number $2$,
   stabilizers of orders $6$ and $2$, and mass $2/3$, plus five sharpness counterexamples.
-/

public noncomputable section

open Complex ConjugateSelfDualBaseChange Matrix
open scoped BigOperators ComplexConjugate

namespace PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange

private lemma perm_inv_apply {α : Type*} (p : Equiv.Perm α) (x : α) : p⁻¹ (p x) = x := by
  change (p⁻¹ * p) x = x; rw [inv_mul_cancel, Equiv.Perm.one_apply]
private lemma perm_apply_inv {α : Type*} (p : Equiv.Perm α) (x : α) : p (p⁻¹ x) = x := by
  change (p * p⁻¹) x = x; rw [mul_inv_cancel, Equiv.Perm.one_apply]

/-! ### 1. Ono–Kottwitz Tamagawa Formula and Unitary Group Tamagawa Numbers -/

section OnoKottwitzTamagawa
/-- **Ono–Kottwitz Tamagawa Ratio** (Ono 1965; Kottwitz 1984, 1988):
$\tau_{\mathrm{OK}} = |\pi_0(Z(\widehat{G})^\Gamma)| / |\ker^1(F, Z(\widehat{G}))|$. -/
@[expose] def onoKottwitzRatio (Pi0 Ker1 : Type*) : ℚ := (Nat.card Pi0 : ℚ) / (Nat.card Ker1 : ℚ)
/-- Fixed-point subgroup $Z^\Gamma = \{z \in Z \mid \forall \gamma \in \Gamma,\ \rho(\gamma)(z)
= z\}$ of a group action $\rho : \Gamma \to \mathrm{Aut}(Z)$. -/
@[expose] def galoisFixedSubgroup {Γ Z : Type*} [Group Γ] [Group Z] (ρ : Γ →* MulAut Z) :
    Subgroup Z where
  carrier := {z | ∀ γ : Γ, ρ γ z = z}
  one_mem' γ := map_one (ρ γ)
  mul_mem' {a b} ha hb γ := by rw [map_mul, ha γ, hb γ]
  inv_mem' {a} ha γ := by rw [map_inv, ha γ]
theorem mem_galoisFixedSubgroup_iff {Γ Z : Type*} [Group Γ] [Group Z]
    (ρ : Γ →* MulAut Z) (z : Z) : z ∈ galoisFixedSubgroup ρ ↔ ∀ γ : Γ, ρ γ z = z := Iff.rfl
/-- **Galois-Fixed Ono–Kottwitz Tamagawa Number**: ratio $|Z^\Gamma| / |\ker(\mathrm{loc})|$
for a Galois action $\rho : \Gamma \to \mathrm{Aut}(Z)$ and localization $\mathrm{loc}$. -/
@[expose] def galoisFixedTamagawa {Γ Z H L : Type*} [Group Γ] [Group Z] [Group H] [Group L]
    (ρ : Γ →* MulAut Z) (loc : H →* L) : ℚ :=
  onoKottwitzRatio (galoisFixedSubgroup ρ) (MonoidHom.ker loc)
theorem onoKottwitzRatio_pos (Pi0 Ker1 : Type*) [Finite Pi0] [Nonempty Pi0]
    [Finite Ker1] [Nonempty Ker1] : 0 < onoKottwitzRatio Pi0 Ker1 :=
  div_pos (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_pos.mpr Nat.card_pos)
theorem onoKottwitzRatio_congr {Pi0 Pi0' Ker1 Ker1' : Type*}
    (e₁ : Pi0 ≃ Pi0') (e₂ : Ker1 ≃ Ker1') :
    onoKottwitzRatio Pi0 Ker1 = onoKottwitzRatio Pi0' Ker1' := by
  simp only [onoKottwitzRatio, Nat.card_congr e₁, Nat.card_congr e₂]
/-- Under the Hasse principle ($|\ker^1| = 1$), $\tau_{\mathrm{OK}} = |\pi_0(Z^\Gamma)|$. -/
theorem onoKottwitzRatio_of_subsingleton_ker (Pi0 Ker1 : Type*)
    [Subsingleton Ker1] [Nonempty Ker1] : onoKottwitzRatio Pi0 Ker1 = (Nat.card Pi0 : ℚ) := by
  simp [onoKottwitzRatio]
/-- **Product Multiplicativity of `onoKottwitzRatio`**:
$\tau_{\mathrm{OK}}(G_1 \times G_2) = \tau_{\mathrm{OK}}(G_1) \cdot \tau_{\mathrm{OK}}(G_2)$. -/
theorem onoKottwitzRatio_prod (A₁ A₂ B₁ B₂ : Type*) :
    onoKottwitzRatio (A₁ × A₂) (B₁ × B₂) = onoKottwitzRatio A₁ B₁ * onoKottwitzRatio A₂ B₂ := by
  simp only [onoKottwitzRatio, Nat.card_prod, Nat.cast_mul, mul_div_mul_comm]
/-- **Finite-Family Product Multiplicativity** of `onoKottwitzRatio`. -/
theorem onoKottwitzRatio_pi {ι : Type*} [Fintype ι] (A B : ι → Type*) :
    onoKottwitzRatio ((i : ι) → A i) ((i : ι) → B i) = ∏ i : ι, onoKottwitzRatio (A i) (B i) := by
  simp only [onoKottwitzRatio, Nat.card_pi, Nat.cast_prod, Finset.prod_div_distrib]
/-- **Short-Exact-Sequence / Isogeny Cardinality Law**: for surjective $\varphi : E \to Q$,
$|E| = |\ker \varphi| \cdot |Q|$ gives exact multiplicativity of `onoKottwitzRatio`. -/
theorem onoKottwitzRatio_of_surjective_hom {E Q K₁ K₂ : Type*} [Group E] [Group Q]
    (φ : E →* Q) (hφ : Function.Surjective φ) :
    onoKottwitzRatio E (K₁ × K₂) =
      onoKottwitzRatio (MonoidHom.ker φ) K₁ * onoKottwitzRatio Q K₂ := by
  have hcard : Nat.card E = Nat.card (MonoidHom.ker φ) * Nat.card Q := by
    rw [← Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hφ).toEquiv,
      ← Subgroup.index_eq_card]
    exact (Subgroup.card_mul_index (MonoidHom.ker φ)).symm
  simp only [onoKottwitzRatio, hcard, Nat.card_prod, Nat.cast_mul, mul_div_mul_comm]
/-- When `loc` is injective ($\ker^1 = 1$), `galoisFixedTamagawa` equals $|Z^\Gamma|$. -/
theorem galoisFixedTamagawa_of_injective_loc {Γ Z H L : Type*} [Group Γ] [Group Z]
    [Group H] [Group L] (ρ : Γ →* MulAut Z) {loc : H →* L} (hloc : Function.Injective loc) :
    galoisFixedTamagawa ρ loc = (Nat.card (galoisFixedSubgroup ρ) : ℚ) := by
  have _ : Subsingleton (MonoidHom.ker loc) := ⟨fun a b ↦ Subtype.ext <| hloc <| by
    rw [MonoidHom.mem_ker.mp a.2, MonoidHom.mem_ker.mp b.2]⟩
  exact onoKottwitzRatio_of_subsingleton_ker _ _
/-- Product action of $\Gamma$ on $Z_1 \times Z_2$. -/
def prodMulAutAction {Γ Z₁ Z₂ : Type*} [Group Γ] [Group Z₁] [Group Z₂]
    (ρ₁ : Γ →* MulAut Z₁) (ρ₂ : Γ →* MulAut Z₂) : Γ →* MulAut (Z₁ × Z₂) where
  toFun γ := MulEquiv.prodCongr (ρ₁ γ) (ρ₂ γ)
  map_one' := by ext p <;> simp [MulEquiv.prodCongr]
  map_mul' a b := by ext p <;> simp [MulEquiv.prodCongr]
/-- **Multiplicativity of `galoisFixedTamagawa` on Direct Products**. -/
theorem galoisFixedTamagawa_prod {Γ Z₁ Z₂ H₁ H₂ L₁ L₂ : Type*}
    [Group Γ] [Group Z₁] [Group Z₂] [Group H₁] [Group H₂] [Group L₁] [Group L₂]
    (ρ₁ : Γ →* MulAut Z₁) (ρ₂ : Γ →* MulAut Z₂) (loc₁ : H₁ →* L₁) (loc₂ : H₂ →* L₂) :
    galoisFixedTamagawa (prodMulAutAction ρ₁ ρ₂) (loc₁.prodMap loc₂) =
      galoisFixedTamagawa ρ₁ loc₁ * galoisFixedTamagawa ρ₂ loc₂ := by
  let eZ : galoisFixedSubgroup (prodMulAutAction ρ₁ ρ₂) ≃
      galoisFixedSubgroup ρ₁ × galoisFixedSubgroup ρ₂ :=
    ⟨fun z ↦ (⟨z.1.1, fun γ ↦ congrArg Prod.fst (z.2 γ)⟩,
        ⟨z.1.2, fun γ ↦ congrArg Prod.snd (z.2 γ)⟩),
     fun p ↦ ⟨(p.1.1, p.2.1), fun γ ↦ Prod.ext (p.1.2 γ) (p.2.2 γ)⟩,
     fun _ ↦ Subtype.ext rfl, fun _ ↦ rfl⟩
  let eK : MonoidHom.ker (loc₁.prodMap loc₂) ≃ MonoidHom.ker loc₁ × MonoidHom.ker loc₂ :=
    ⟨fun x ↦ (⟨x.1.1, congrArg Prod.fst (MonoidHom.mem_ker.mp x.2)⟩,
        ⟨x.1.2, congrArg Prod.snd (MonoidHom.mem_ker.mp x.2)⟩),
     fun p ↦ ⟨(p.1.1, p.2.1),
        MonoidHom.mem_ker.mpr (Prod.ext (MonoidHom.mem_ker.mp p.1.2) (MonoidHom.mem_ker.mp p.2.2))⟩,
     fun _ ↦ Subtype.ext rfl, fun _ ↦ rfl⟩
  rw [galoisFixedTamagawa, onoKottwitzRatio_congr eZ eK, onoKottwitzRatio_prod]; rfl
/-- Inversion automorphism $a \mapsto a^{-1}$ of a commutative group $A$. -/
def commGroupInvAut (A : Type*) [CommGroup A] : MulAut A :=
  ⟨⟨Inv.inv, Inv.inv, inv_inv, inv_inv⟩, mul_inv⟩
/-- Quadratic Galois action of $\Gamma_{E/F} \simeq \mathbb{Z}^\times$ on
$Z(\widehat{\mathrm{U}(n)}) = \mathbb{C}^\times$ via $z \mapsto z^{-1}$. -/
def unitaryDualCenterAction : ℤˣ →* MulAut ℂˣ where
  toFun s := if s = 1 then 1 else commGroupInvAut ℂˣ
  map_one' := by simp
  map_mul' a b := by
    rcases Int.units_eq_one_or a with rfl | rfl <;>
      rcases Int.units_eq_one_or b with rfl | rfl <;> (ext z; simp [commGroupInvAut])
private lemma unitaryDualCenterFixed_eq_pm_one (z : galoisFixedSubgroup unitaryDualCenterAction) :
    (z.1 : ℂ) = 1 ∨ (z.1 : ℂ) = -1 := by
  have hne : (-1 : ℤˣ) ≠ 1 := fun h ↦ by have := congrArg Units.val h; norm_num at this
  have hinv : z.1⁻¹ = z.1 := by simpa [unitaryDualCenterAction, hne, commGroupInvAut] using z.2 (-1)
  have hsq : (z.1 : ℂ) ^ 2 = 1 := by
    rw [sq, ← Units.val_mul]; nth_rw 1 [← hinv]; rw [inv_mul_cancel, Units.val_one]
  exact (mul_eq_zero.mp (show ((z.1 : ℂ) - 1) * ((z.1 : ℂ) + 1) = 0 by linear_combination hsq)).imp
    sub_eq_zero.mp eq_neg_of_add_eq_zero_left
/-- Isomorphism $Z(\widehat{\mathrm{U}(n)})^\Gamma = \{z \in \mathbb{C}^\times \mid z^{-1} = z\}
\simeq \mathbb{Z}^\times$. -/
def unitaryDualCenterFixedEquiv : galoisFixedSubgroup unitaryDualCenterAction ≃* ℤˣ where
  toFun z := if (z.1 : ℂ) = 1 then 1 else -1
  invFun s := ⟨Units.map (Int.castRingHom ℂ).toMonoidHom s, fun γ ↦ by
    rcases Int.units_eq_one_or γ with rfl | rfl
    · simp [unitaryDualCenterAction]
    · rcases Int.units_eq_one_or s with rfl | rfl <;>
        exact Units.ext (by simp [unitaryDualCenterAction, commGroupInvAut])⟩
  left_inv z := Subtype.ext <| Units.ext <| by
    rcases unitaryDualCenterFixed_eq_pm_one z with hz | hz <;>
      simp [hz, show (-1 : ℂ) ≠ 1 by norm_num]
  right_inv s := by
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp [show (-1 : ℂ) ≠ 1 by norm_num]
  map_mul' a b := by
    rcases unitaryDualCenterFixed_eq_pm_one a with ha | ha <;>
      rcases unitaryDualCenterFixed_eq_pm_one b with hb | hb <;>
      simp [Subgroup.coe_mul, ha, hb, show (-1 : ℂ) ≠ 1 by norm_num]
private def unitsIntEquivBool : ℤˣ ≃ Bool :=
  ⟨(· = 1), fun b ↦ if b then 1 else -1,
   fun s ↦ by rcases Int.units_eq_one_or s with rfl | rfl <;> simp,
   fun b ↦ by cases b <;> simp⟩
/-- Exact cardinality $|Z(\widehat{\mathrm{U}(n)})^\Gamma| = 2$ for $n \ge 1$. -/
theorem natCard_unitaryDualCenterFixed :
    Nat.card (galoisFixedSubgroup unitaryDualCenterAction) = 2 := by
  rw [Nat.card_congr (unitaryDualCenterFixedEquiv.toEquiv.trans unitsIntEquivBool),
    Nat.card_eq_fintype_card, Fintype.card_bool]
/-- **Canonical Tamagawa Number of $\mathrm{U}(n)$** (Ono 1965; Kottwitz 1988; Labesse 2011):
$\tau(\mathrm{U}(n)) = 2$ for $n \ge 1$ and $\tau(\mathrm{U}(0)) = 1$. -/
@[expose] def unitaryTamagawa (n : ℕ) : ℚ := if n = 0 then 1 else 2
/-- **Canonical Tamagawa Number of $\mathrm{SU}(n)$** (Weil–Kottwitz): $\tau(\mathrm{SU}(n))
= 1$. -/
@[expose] def specialUnitaryTamagawa (_n : ℕ) : ℚ := 1
/-- **Canonical Tamagawa Number of $\mathrm{GL}_n$**: $\tau(\mathrm{GL}_n) = 1$. -/
@[expose] def generalLinearTamagawa (_n : ℕ) : ℚ := 1
/-- **Multi-Block Unitary Product Tamagawa Number**:
$\tau(\prod_{a=0}^{r-1} \mathrm{U}(m_a)) = \prod_{a=0}^{r-1} \tau(\mathrm{U}(m_a))$. -/
@[expose] def multiUnitaryTamagawa {r : ℕ} (m : Fin r → ℕ) : ℚ := ∏ a : Fin r, unitaryTamagawa (m a)
@[simp] theorem unitaryTamagawa_zero : unitaryTamagawa 0 = 1 := by simp [unitaryTamagawa]
theorem unitaryTamagawa_of_pos {n : ℕ} (hn : 0 < n) : unitaryTamagawa n = 2 := by
  simp [unitaryTamagawa, hn.ne']
@[simp] theorem unitaryTamagawa_succ (n : ℕ) : unitaryTamagawa (n + 1) = 2 :=
  unitaryTamagawa_of_pos (Nat.succ_pos n)
theorem unitaryTamagawa_pos (n : ℕ) : 0 < unitaryTamagawa n := by
  by_cases h : n = 0 <;> simp [unitaryTamagawa, h]
theorem unitaryTamagawa_ne_zero (n : ℕ) : unitaryTamagawa n ≠ 0 := (unitaryTamagawa_pos n).ne'
/-- Identification of $\tau(\mathrm{U}(n)) = 2$ ($n \ge 1$) with the Ono–Kottwitz ratio of
$Z(\widehat{\mathrm{U}(n)})^\Gamma \simeq \mathbb{Z}^\times$ and trivial $\ker^1$. -/
theorem unitaryTamagawa_eq_galoisFixedTamagawa_of_pos {n : ℕ} (hn : 0 < n) :
    unitaryTamagawa n = galoisFixedTamagawa unitaryDualCenterAction (MonoidHom.id PUnit) := by
  rw [unitaryTamagawa_of_pos hn, galoisFixedTamagawa_of_injective_loc _ Function.injective_id,
    natCard_unitaryDualCenterFixed]; norm_num
/-- Ono–Kottwitz realization of $\tau(\mathrm{U}(0)) = \tau(\mathrm{SU}(n)) =
\tau(\mathrm{GL}_n) = 1$. -/
theorem unitaryTamagawa_zero_and_specialUnitary_eq_onoKottwitz (n : ℕ) :
    unitaryTamagawa 0 = onoKottwitzRatio PUnit.{1} PUnit.{1} ∧
      specialUnitaryTamagawa n = onoKottwitzRatio PUnit.{1} PUnit.{1} ∧
      generalLinearTamagawa n = onoKottwitzRatio PUnit.{1} PUnit.{1} := by
  have h1 : onoKottwitzRatio PUnit.{1} PUnit.{1} = 1 := by
    rw [onoKottwitzRatio_of_subsingleton_ker, Nat.card_unique]; norm_num
  rw [h1]; simp [unitaryTamagawa, specialUnitaryTamagawa, generalLinearTamagawa]
theorem unitaryTamagawa_prod_eq_four {n₁ n₂ : ℕ} (h₁ : 0 < n₁) (h₂ : 0 < n₂) :
    unitaryTamagawa n₁ * unitaryTamagawa n₂ = 4 := by
  rw [unitaryTamagawa_of_pos h₁, unitaryTamagawa_of_pos h₂]; norm_num
/-- **Multi-Block Product Tamagawa Formula**:
$\tau(\prod_{a=0}^{r-1} \mathrm{U}(m_a)) = 2^{\#\{a \mid m_a \ge 1\}}$. -/
theorem multiUnitaryTamagawa_eq_two_pow_card_pos {r : ℕ} (m : Fin r → ℕ) :
    multiUnitaryTamagawa m = (2 : ℚ) ^ (Finset.univ.filter (fun a : Fin r ↦ 0 < m a)).card := by
  unfold multiUnitaryTamagawa
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun a : Fin r ↦ 0 < m a),
    Finset.prod_congr rfl fun a ha ↦ unitaryTamagawa_of_pos (Finset.mem_filter.mp ha).2,
    Finset.prod_const, Finset.prod_eq_one fun a ha ↦ by
      rw [Nat.eq_zero_of_not_pos (Finset.mem_filter.mp ha).2, unitaryTamagawa_zero], mul_one]
theorem multiUnitaryTamagawa_of_forall_pos {r : ℕ} {m : Fin r → ℕ} (hm : ∀ a : Fin r, 0 < m a) :
    multiUnitaryTamagawa m = (2 : ℚ) ^ r := by rw [multiUnitaryTamagawa_eq_two_pow_card_pos,
    Finset.filter_true_of_mem fun a _ ↦ hm a, Finset.card_univ, Fintype.card_fin]
theorem multiUnitaryTamagawa_pos {r : ℕ} (m : Fin r → ℕ) : 0 < multiUnitaryTamagawa m := by
  rw [multiUnitaryTamagawa_eq_two_pow_card_pos]; positivity
theorem multiUnitaryTamagawa_ne_zero {r : ℕ} (m : Fin r → ℕ) : multiUnitaryTamagawa m ≠ 0 :=
  (multiUnitaryTamagawa_pos m).ne'
@[simp] theorem multiUnitaryTamagawa_fin1 (n : ℕ) :
    multiUnitaryTamagawa ![n] = unitaryTamagawa n := by simp [multiUnitaryTamagawa]
@[simp] theorem multiUnitaryTamagawa_fin2 (n₁ n₂ : ℕ) :
    multiUnitaryTamagawa ![n₁, n₂] = unitaryTamagawa n₁ * unitaryTamagawa n₂ := by
  rw [multiUnitaryTamagawa, Fin.prod_univ_two]; rfl
theorem multiUnitaryTamagawa_comp_perm {r : ℕ} (m : Fin r → ℕ) (π : Equiv.Perm (Fin r)) :
    multiUnitaryTamagawa (m ∘ π) = multiUnitaryTamagawa m :=
  Equiv.prod_comp π (fun a ↦ unitaryTamagawa (m a))
/-- **Bridge to `SignNormKernel`**: $|(\mathbb{Z}^\times)^{n+1}| / |\mathrm{SignNormKernel}(n+1)|
= 2^{n+1} / 2^n = 2 = \tau(\mathrm{U}(n + 1))$. -/
theorem onoKottwitzRatio_signNormKernel_eq_unitaryTamagawa (n : ℕ) :
    onoKottwitzRatio (Fin (n + 1) → ℤˣ) (SignNormKernel (n + 1)) = unitaryTamagawa (n + 1) := by
  have hnum : Nat.card (Fin (n + 1) → ℤˣ) = 2 ^ (n + 1) := by
    rw [Nat.card_congr (Equiv.arrowCongr (Equiv.refl _) unitsIntEquivBool),
      Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [onoKottwitzRatio, hnum, natCard_signNormKernel_succ, unitaryTamagawa_succ]
  push_cast; rw [pow_succ]; field_simp
/-- **Multi-Block `SignNormKernel` Tamagawa Bridge**: for $m_a > 0$,
$\tau(\prod_a \mathrm{U}(m_a)) = \prod_a |(\mathbb{Z}^\times)^{m_a}| /
|\mathrm{SignNormKernel}(m_a)|$. -/
theorem multiUnitaryTamagawa_eq_prod_signNormKernel_ratio {r : ℕ} {m : Fin r → ℕ}
    (hm : ∀ a : Fin r, 0 < m a) :
    multiUnitaryTamagawa m =
      ∏ a : Fin r, onoKottwitzRatio (Fin (m a) → ℤˣ) (SignNormKernel (m a)) := by
  unfold multiUnitaryTamagawa; refine Finset.prod_congr rfl fun a _ ↦ ?_
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (hm a).ne'
  rw [hk, onoKottwitzRatio_signNormKernel_eq_unitaryTamagawa]
/-- **Bridge to `KottwitzSignProduct`**: when $\prod_v e(G_v) = 1$, Kottwitz sign rescaling of
local Tamagawa volume factors across archimedean and finite places preserves the product. -/
theorem tamagawa_prod_invariant_under_kottwitzRescale {V W R : Type*}
    [Fintype V] [DecidableEq W] [CommRing R] (G : GlobalUnitaryInvariants V W) {T : Finset W}
    (hST : G.nonQuasiSplit ⊆ T) (heG : globalKottwitzSignProd G = 1) (cInf : V → R) (cFin : W → R) :
    (∏ v : V, kottwitzRescale (kottwitzSignArch (G.archPos v) (G.archNeg v)) (cInf v)) *
      (∏ w ∈ T, kottwitzRescale (finiteKottwitzSignAt G w) (cFin w)) =
        (∏ v : V, cInf v) * (∏ w ∈ T, cFin w) := by
  rw [adelic_kottwitzRescale_prod_eq G hST cInf cFin, heG, kottwitzRescale_one]
/-- **Definite Unitary Even-Degree Base-Change Tamagawa Sign Invariance**: after an even-degree
totally real extension (`|V'| = 2 r |V|`), archimedean Kottwitz sign rescaling preserves the
global Tamagawa product of definite $\mathrm{U}(n)$ for every rank $n$. -/
theorem tamagawa_prod_definite_even_baseChange {V V' W' R : Type*}
    [Fintype V] [Fintype V'] [CommRing R] (n r : ℕ)
    (hcard : Fintype.card V' = 2 * r * Fintype.card V) (cInf : V' → R) :
    let G := GlobalUnitaryInvariants.definite V' n (∅ : Finset W')
    (∏ v : V', kottwitzRescale (kottwitzSignArch (G.archPos v) (G.archNeg v)) (cInf v)) =
      ∏ v : V', cInf v := by
  classical
  intro G
  have h1 := tamagawa_prod_invariant_under_kottwitzRescale G (T := ∅) (by simp [G])
    (labesse_even_degree_baseChange_definite_unobstructed (V := V) (V' := V') (W' := W')
      n r hcard).2.1 cInf (fun _ ↦ 1)
  simpa using h1
end OnoKottwitzTamagawa

/-! ### 2. Weighted Orbifold Mass Formula, Level-Change Scaling, and Hecke Preservation -/

section WeightedOrbifoldMass
/-- **Rational Orbifold Mass** $M(X, w) = \sum_{x \in X} w(x)^{-1} \in \mathbb{Q}$. -/
@[expose] def orbifoldMass {X : Type*} [Fintype X] (stabCard : X → ℕ) : ℚ :=
  ∑ x : X, (stabCard x : ℚ)⁻¹
/-- **Rational Double-Coset Orbifold Mass** $M(\Gamma, K) = \sum_{x \in \Gamma \backslash G / K}
|\Gamma_x|^{-1} \in \mathbb{Q}$. -/
@[expose] def doubleCosetMassRat {G : Type*} [Group G] (Γ K : Subgroup G)
    [Fintype (DoubleCosetQuotient Γ K)] : ℚ := orbifoldMass (doubleCosetStabilizerCard Γ K)
/-- Exact real-cast bridge `(doubleCosetMassRat Γ K : ℝ) = doubleCosetMass Γ K`. -/
theorem coe_doubleCosetMassRat {G : Type*} [Group G] (Γ K : Subgroup G)
    [Fintype (DoubleCosetQuotient Γ K)] : (doubleCosetMassRat Γ K : ℝ) = doubleCosetMass Γ K := by
  change ((∑ x : DoubleCosetQuotient Γ K, (doubleCosetStabilizerCard Γ K x : ℚ)⁻¹ : ℚ) : ℝ) =
    ∑ x : DoubleCosetQuotient Γ K, (doubleCosetStabilizerCard Γ K x : ℝ)⁻¹
  push_cast; rfl
theorem orbifoldMass_nonneg {X : Type*} [Fintype X] (stabCard : X → ℕ) :
    0 ≤ orbifoldMass stabCard := Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)
theorem orbifoldMass_pos {X : Type*} [Fintype X] [Nonempty X] {stabCard : X → ℕ}
    (hpos : ∀ x : X, 0 < stabCard x) : 0 < orbifoldMass stabCard :=
  Finset.sum_pos (fun x _ ↦ inv_pos.mpr (Nat.cast_pos.mpr (hpos x)))
    ⟨Classical.arbitrary X, Finset.mem_univ _⟩
theorem orbifoldMass_le_card {X : Type*} [Fintype X] {stabCard : X → ℕ}
    (hpos : ∀ x : X, 0 < stabCard x) : orbifoldMass stabCard ≤ (Fintype.card X : ℚ) :=
  (Finset.sum_le_sum fun x _ ↦ inv_le_one_of_one_le₀ (by exact_mod_cast hpos x)).trans (by simp)
theorem orbifoldMass_of_const {X : Type*} [Fintype X] {stabCard : X → ℕ} {c : ℕ}
    (hconst : ∀ x : X, stabCard x = c) :
    orbifoldMass stabCard = (Fintype.card X : ℚ) / (c : ℚ) := by
  simp_rw [orbifoldMass, hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_eq_mul_inv]
theorem orbifoldMass_congr {X Y : Type*} [Fintype X] [Fintype Y] (e : X ≃ Y)
    {sX : X → ℕ} {sY : Y → ℕ} (hs : ∀ x : X, sY (e x) = sX x) :
    orbifoldMass sX = orbifoldMass sY := by
  rw [orbifoldMass, orbifoldMass, ← Equiv.sum_comp e]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [hs x]
/-- **Product Multiplicativity of Orbifold Mass**:
$M(X \times Y, w_X \cdot w_Y) = M(X, w_X) \cdot M(Y, w_Y)$. -/
theorem orbifoldMass_prod {X Y : Type*} [Fintype X] [Fintype Y] (sX : X → ℕ) (sY : Y → ℕ) :
    orbifoldMass (fun p : X × Y ↦ sX p.1 * sY p.2) = orbifoldMass sX * orbifoldMass sY := by
  simp_rw [orbifoldMass, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum, Nat.cast_mul,
    mul_inv]
/-- **Abstract Orbit–Stabilizer Fiber Scaling Theorem**: if $\pi : X' \to X$ has orbit
multiplicities $m(y) |\Gamma'_y| = |\Gamma_{\pi(y)}|$ and uniform fiber sum
$\sum_{\pi(y) = x} m(y) = d$, then $M(X', \Gamma') = d \cdot M(X, \Gamma)$. -/
theorem orbifoldMass_fiber_scaling {X X' : Type*} [Fintype X] [Fintype X'] [DecidableEq X]
    (π : X' → X) (stab : X → ℕ) (stab' : X' → ℕ) (m : X' → ℕ) (d : ℕ)
    (hpos : ∀ x : X, 0 < stab x) (hpos' : ∀ y : X', 0 < stab' y)
    (horbit : ∀ y : X', m y * stab' y = stab (π y))
    (hfib : ∀ x : X, ∑ y ∈ Finset.univ.filter (fun y : X' ↦ π y = x), m y = d) :
    orbifoldMass stab' = (d : ℚ) * orbifoldMass stab := by
  unfold orbifoldMass
  rw [Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to (g := π) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hsx : (stab x : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hpos x).ne'
  have hsum_m : (∑ y ∈ Finset.univ.filter (fun y : X' ↦ π y = x), (m y : ℚ)) = (d : ℚ) := by
    exact_mod_cast hfib x
  rw [← hsum_m, Finset.sum_mul]; refine Finset.sum_congr rfl fun y hy ↦ ?_
  have hsy : (stab' y : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hpos' y).ne'
  have hmul : (m y : ℚ) * (stab' y : ℚ) = (stab x : ℚ) := by
    exact_mod_cast (Finset.mem_filter.mp hy).2 ▸ horbit y
  field_simp [hsx, hsy]; linarith
theorem doubleCosetMassRat_pos {G : Type*} [Group G] (Γ K : Subgroup G)
    [Fintype (DoubleCosetQuotient Γ K)]
    (hstab : ∀ g : G, Finite (doubleCosetStabilizer Γ K g)) : 0 < doubleCosetMassRat Γ K := by
  have _ : Nonempty (DoubleCosetQuotient Γ K) := ⟨DoubleCosetQuotient.mk Γ K 1⟩
  exact orbifoldMass_pos (doubleCosetStabilizerCard_pos Γ K hstab)
private lemma doubleCoset_mk_surjective {G : Type*} [Group G] (Γ K : Subgroup G)
    (x : DoubleCosetQuotient Γ K) : ∃ g : G, DoubleCosetQuotient.mk Γ K g = x := by
  obtain ⟨z, rfl⟩ := DoubleCosetQuotient.ofRightCoset_surjective Γ K x
  obtain ⟨g, rfl⟩ := Quotient.exists_rep z
  exact ⟨g, (DoubleCosetQuotient.ofRightCoset_mk Γ K g).symm⟩
private lemma doubleCoset_mk_eq_iff {G : Type*} [Group G] (Γ K : Subgroup G) (g₁ g₂ : G) :
    DoubleCosetQuotient.mk Γ K g₁ = DoubleCosetQuotient.mk Γ K g₂ ↔
      ∃ γ ∈ Γ, ∃ k ∈ K, g₂ = γ * g₁ * k := by
  rw [← DoubleCosetQuotient.ofRightCoset_mk Γ K g₁, ← DoubleCosetQuotient.ofRightCoset_mk Γ K g₂,
    DoubleCosetQuotient.ofRightCoset_eq_iff]
  refine ⟨fun ⟨k, hk, h⟩ ↦ ?_, fun ⟨γ, hγ, k, hk, h⟩ ↦ ⟨k, hk, ?_⟩⟩
  · rw [AutomorphicForm.rightMulCoset_mk] at h
    have hγ : g₂ * (g₁ * k)⁻¹ ∈ Γ := QuotientGroup.rightRel_apply.mp (Quotient.exact h)
    exact ⟨g₂ * (g₁ * k)⁻¹, hγ, k, hk, by group⟩
  · rw [AutomorphicForm.rightMulCoset_mk]
    exact Quotient.sound (QuotientGroup.rightRel_apply.mpr
      ((show g₂ * (g₁ * k)⁻¹ = γ by rw [h]; group).symm ▸ hγ))
/-- **Exact Rational Finite-Index Level-Change Scaling**: for finite-index $K' \le K$,
$M(\Gamma, K') = [K : K'] \cdot M(\Gamma, K)$ in $\mathbb{Q}$. -/
theorem doubleCosetMassRat_level_index {G : Type*} [Group G] (Γ : Subgroup G)
    {K' K : Subgroup G} (hK : K' ≤ K) (hidx : K'.relIndex K ≠ 0)
    [Fintype (DoubleCosetQuotient Γ K)] [Fintype (DoubleCosetQuotient Γ K')]
    (hstab : ∀ g : G, Finite (doubleCosetStabilizer Γ K g)) :
    doubleCosetMassRat Γ K' = (K'.relIndex K : ℚ) * doubleCosetMassRat Γ K := by
  classical
  apply Rat.cast_injective (α := ℝ)
  unfold doubleCosetMassRat orbifoldMass
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to (g := doubleCosetLevelProj Γ hK)
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [doubleCosetMass_fiber_sum_eq Γ hK hidx hstab x, div_eq_mul_inv]
/-- **Level-Invariance of Global Adelic Quotient Volume**:
$M(\Gamma, K') \cdot (\mathrm{vol}(K) / [K : K']) = M(\Gamma, K) \cdot \mathrm{vol}(K)$. -/
theorem doubleCosetMassRat_mul_vol_level_invariant {G : Type*} [Group G] (Γ : Subgroup G)
    {K' K : Subgroup G} (hK : K' ≤ K) (hidx : K'.relIndex K ≠ 0)
    [Fintype (DoubleCosetQuotient Γ K)] [Fintype (DoubleCosetQuotient Γ K')]
    (hstab : ∀ g : G, Finite (doubleCosetStabilizer Γ K g)) (volK : ℚ) :
    doubleCosetMassRat Γ K' * (volK / (K'.relIndex K : ℚ)) = doubleCosetMassRat Γ K * volK := by
  have hne : (K'.relIndex K : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hidx
  rw [doubleCosetMassRat_level_index Γ hK hidx hstab]; field_simp [hne]
/-- **Abelian-Group Rational Mass Formula**: $M(\Gamma, K) = |\Gamma \backslash H / K| /
|\Gamma \cap K|$. -/
theorem doubleCosetMassRat_eq_card_div_of_commGroup {H : Type*} [CommGroup H]
    (Γ K : Subgroup H) [Fintype (DoubleCosetQuotient Γ K)] :
    doubleCosetMassRat Γ K =
      (Fintype.card (DoubleCosetQuotient Γ K) : ℚ) / (Nat.card (Γ ⊓ K : Subgroup H) : ℚ) := by
  refine orbifoldMass_of_const fun x ↦ ?_
  obtain ⟨g, rfl⟩ := doubleCoset_mk_surjective Γ K x
  rw [doubleCosetStabilizerCard_mk, show doubleCosetStabilizer Γ K g = Γ ⊓ K from by
    ext γ; simp [mem_doubleCosetStabilizer_iff, mul_comm g⁻¹ γ]]
/-- **Haar-Normalized Orbifold-Weighted Diagonal Pairing**:
$P_{\mathrm{orb}}(T; \mathrm{vol}_K) = \mathrm{vol}_K \sum_{x \in X_K}
\langle \mathbf{1}_x, T \mathbf{1}_x \rangle_{\Gamma, K}$. Since $\{\mathbf{1}_x\}$ is not
orthonormal under `weightedDoubleCosetInner`, this is a weighted diagonal pairing rather than an
operator trace (for the genuine cyclic trace see `heckeOperator_one_trace_eq_mass_add_torsion`). -/
@[expose] def orbifoldWeightedPairing {G : Type*} [Group G] (Γ K : Subgroup G)
    [Fintype (DoubleCosetQuotient Γ K)] [DecidableEq (DoubleCosetQuotient Γ K)]
    (volK : ℚ) (T : (DoubleCosetQuotient Γ K → ℂ) →ₗ[ℂ] (DoubleCosetQuotient Γ K → ℂ)) : ℂ :=
  (volK : ℂ) *
    ∑ x : DoubleCosetQuotient Γ K, weightedDoubleCosetInner Γ K (Pi.single x 1) (T (Pi.single x 1))
private lemma weightedDoubleCosetInner_single_left {G : Type*} [Group G] (Γ K : Subgroup G)
    [Fintype (DoubleCosetQuotient Γ K)] [DecidableEq (DoubleCosetQuotient Γ K)]
    (x : DoubleCosetQuotient Γ K) (f : DoubleCosetQuotient Γ K → ℂ) :
    weightedDoubleCosetInner Γ K (Pi.single x 1) f =
      (((doubleCosetStabilizerCard Γ K x : ℝ)⁻¹ : ℝ) : ℂ) * f x := by
  change ∑ y : DoubleCosetQuotient Γ K,
      (((doubleCosetStabilizerCard Γ K y : ℝ)⁻¹ : ℝ) : ℂ) *
        conj (Pi.single (M := fun _ ↦ ℂ) x 1 y) * f y = _
  rw [Finset.sum_eq_single x (fun y _ hy ↦ by simp [Pi.single_eq_of_ne hy])
    (fun h ↦ absurd (Finset.mem_univ x) h)]; simp
/-- **Orbifold-Weighted Diagonal Pairing of the Identity Hecke Operator**:
$P_{\mathrm{orb}}(1_{K_f}; \mathrm{vol}(K_f)) = M_{\mathbb{Q}}(\Gamma, K_f) \cdot
\mathrm{vol}(K_f)$, the level-invariant global quotient volume
$\mathrm{vol}(\Gamma \backslash G)$. -/
theorem orbifoldWeightedPairing_heckeOperator_one {G : Type*} [Group G] (Γ K : Subgroup G)
    [Fintype (DoubleCosetQuotient Γ K)] [DecidableEq (DoubleCosetQuotient Γ K)]
    (hfin : (heckeLeftCosets K 1).Finite) (volK : ℚ) :
    orbifoldWeightedPairing Γ K volK (heckeOperator Γ K 1 hfin) =
      ((doubleCosetMassRat Γ K : ℚ) : ℂ) * (volK : ℂ) := by
  rw [orbifoldWeightedPairing, heckeOperator_one]
  simp_rw [LinearMap.id_apply, weightedDoubleCosetInner_single_left, Pi.single_eq_same, mul_one]
  have hsum : (∑ x : DoubleCosetQuotient Γ K,
      (((doubleCosetStabilizerCard Γ K x : ℝ)⁻¹ : ℝ) : ℂ)) = (doubleCosetMassRat Γ K : ℂ) := by
    unfold doubleCosetMassRat orbifoldMass; push_cast; rfl
  rw [hsum, mul_comm]
/-- Refining $K$ to finite-index $K' \le K$ with $\mathrm{vol}(K') = \mathrm{vol}(K) / [K : K']$
leaves the identity orbifold-weighted diagonal pairing strictly level-invariant. -/
theorem orbifoldWeightedPairing_one_level_invariant {G : Type*} [Group G] (Γ : Subgroup G)
    {K' K : Subgroup G} (hK : K' ≤ K) (hidx : K'.relIndex K ≠ 0)
    [Fintype (DoubleCosetQuotient Γ K)] [DecidableEq (DoubleCosetQuotient Γ K)]
    [Fintype (DoubleCosetQuotient Γ K')] [DecidableEq (DoubleCosetQuotient Γ K')]
    (hstab : ∀ g : G, Finite (doubleCosetStabilizer Γ K g))
    (hfin : (heckeLeftCosets K 1).Finite) (hfin' : (heckeLeftCosets K' 1).Finite) (volK : ℚ) :
    orbifoldWeightedPairing Γ K' (volK / (K'.relIndex K : ℚ)) (heckeOperator Γ K' 1 hfin') =
      orbifoldWeightedPairing Γ K volK (heckeOperator Γ K 1 hfin) := by
  rw [orbifoldWeightedPairing_heckeOperator_one, orbifoldWeightedPairing_heckeOperator_one,
    ← Rat.cast_mul, ← Rat.cast_mul,
    doubleCosetMassRat_mul_vol_level_invariant Γ hK hidx hstab volK]
/-- **Gross–Selberg Identity-vs-Torsion Trace Splitting**:
$\mathrm{tr}(1_K) = M(\Gamma, K) + \sum_{x \in X_K} (|\Gamma_x| - 1)/|\Gamma_x|$. -/
theorem heckeOperator_one_trace_eq_mass_add_torsion {G : Type*} [Group G] (Γ K : Subgroup G)
    [Fintype (DoubleCosetQuotient Γ K)]
    (hstab : ∀ g : G, Finite (doubleCosetStabilizer Γ K g))
    (hfin : (heckeLeftCosets K 1).Finite) :
    LinearMap.trace ℂ (DoubleCosetQuotient Γ K → ℂ) (heckeOperator Γ K 1 hfin) =
      (doubleCosetMassRat Γ K : ℂ) +
        ∑ x : DoubleCosetQuotient Γ K,
          (((doubleCosetStabilizerCard Γ K x - 1 : ℕ) : ℚ) /
            (doubleCosetStabilizerCard Γ K x : ℚ) : ℂ) := by
  rw [heckeOperator_one, LinearMap.trace_id, Module.finrank_fintype_fun_eq_card]
  have hsplit : ((Fintype.card (DoubleCosetQuotient Γ K) : ℕ) : ℚ) =
      doubleCosetMassRat Γ K + ∑ x : DoubleCosetQuotient Γ K,
        ((doubleCosetStabilizerCard Γ K x - 1 : ℕ) : ℚ) /
          (doubleCosetStabilizerCard Γ K x : ℚ) := by
    rw [doubleCosetMassRat, orbifoldMass, ← Finset.sum_add_distrib,
      show ((Fintype.card (DoubleCosetQuotient Γ K) : ℕ) : ℚ) = ∑ _ : DoubleCosetQuotient Γ K, 1
        by simp]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hpos := doubleCosetStabilizerCard_pos Γ K hstab x
    rw [Nat.cast_sub hpos, Nat.cast_one]; field_simp [Nat.cast_ne_zero.mpr hpos.ne']; ring
  simpa [Rat.cast_add, Rat.cast_sum] using congrArg (Rat.cast : ℚ → ℂ) hsplit
/-- **Bridge to `CompactTraceFormula` — Conjugacy Class-Equation Mass**:
for every finite group $G$, $\sum_{[g]} |Z_G(g)|^{-1} = 1$. -/
theorem conjClasses_centralizer_mass_eq_one {G : Type*} [Group G] [Finite G]
    [Fintype (ConjClasses G)]
    [∀ c : ConjClasses G, Fintype (MulAction.stabilizer (ConjAct G) (Quotient.out c))] :
    (∑ c : ConjClasses G,
      (Fintype.card (MulAction.stabilizer (ConjAct G) (Quotient.out c)) : ℚ)⁻¹) = 1 := by
  have := Fintype.ofFinite G
  have h := selbergConjugacy_sum_eq_card_div_stabilizer (G := G) (f := fun _ ↦ (1 : ℂ))
    (fun _ _ ↦ rfl)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
  have hGne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsumC : (∑ c : ConjClasses G,
      ((Fintype.card (MulAction.stabilizer (ConjAct G) (Quotient.out c)) : ℂ)⁻¹)) = 1 :=
    mul_left_cancel₀ hGne (by
      rw [mul_one, Finset.mul_sum]; simpa only [div_eq_mul_inv] using h.symm)
  apply Rat.cast_injective (α := ℂ); simpa [Rat.cast_sum] using hsumC
/-- **Orbifold Integral** $\int_{X_K}^{\mathrm{orb}} f = \sum_{x \in X_K} |\Gamma_x|^{-1} f(x)$. -/
@[expose] def orbifoldIntegral {G : Type*} [Group G] (Γ K : Subgroup G)
    [Fintype (DoubleCosetQuotient Γ K)] (f : DoubleCosetQuotient Γ K → ℂ) : ℂ :=
  weightedDoubleCosetInner Γ K (fun _ ↦ 1) f
@[simp] theorem orbifoldIntegral_const_one {G : Type*} [Group G] (Γ K : Subgroup G)
    [Fintype (DoubleCosetQuotient Γ K)] :
    orbifoldIntegral Γ K (fun _ ↦ 1) = (doubleCosetMassRat Γ K : ℂ) := by
  rw [orbifoldIntegral, weightedDoubleCosetInner_const_one, ← Complex.ofReal_ratCast,
    coe_doubleCosetMassRat]
/-- $T_{K g K}$ acts on the constant function $1$ by the Hecke degree $|K g K / K|$. -/
theorem heckeOperator_const_one {G : Type*} [Group G] (Γ K : Subgroup G) (g : G)
    (hfin : (heckeLeftCosets K g).Finite) :
    heckeOperator Γ K g hfin (fun _ ↦ 1) = fun _ ↦ (hfin.toFinset.card : ℂ) := by
  funext x; obtain ⟨h, rfl⟩ := doubleCoset_mk_surjective Γ K x
  rw [heckeOperator_apply_mk]
  have h1 : ∀ c, heckeCosetEval Γ K (fun _ ↦ 1) h c = 1 := fun c ↦
    Quotient.inductionOn c fun _ ↦ by simp
  simp [h1]
/-- **Hecke-Correspondence Orbifold Integral Scaling**:
$\int_{X_K}^{\mathrm{orb}} T_{K g K} f = |K g^{-1} K / K| \cdot \int_{X_K}^{\mathrm{orb}} f$. -/
theorem orbifoldIntegral_heckeOperator {G : Type*} [Group G] (Γ K : Subgroup G)
    [Fintype (DoubleCosetQuotient Γ K)]
    (hstab : ∀ h : G, Finite (doubleCosetStabilizer Γ K h)) (g : G)
    (hfin : (heckeLeftCosets K g).Finite) (hfin_inv : (heckeLeftCosets K g⁻¹).Finite)
    (f : DoubleCosetQuotient Γ K → ℂ) :
    orbifoldIntegral Γ K (heckeOperator Γ K g hfin f) =
      (hfin_inv.toFinset.card : ℂ) * orbifoldIntegral Γ K f := by
  have hadj := congrArg conj
    (heckeOperator_weighted_adjoint Γ K hstab g hfin hfin_inv f (fun _ ↦ 1))
  rw [weightedDoubleCosetInner_conj_symm, weightedDoubleCosetInner_conj_symm,
    heckeOperator_const_one Γ K g⁻¹ hfin_inv,
    show (fun _ : DoubleCosetQuotient Γ K ↦ (hfin_inv.toFinset.card : ℂ)) =
      (hfin_inv.toFinset.card : ℂ) • (fun _ ↦ (1 : ℂ)) from funext fun _ ↦ by simp,
    (weightedDoubleCosetInner_sesquilinear Γ K).2.2.1, map_natCast] at hadj
  exact hadj
/-- **Unconditional Hecke-Degree Symmetry**: $|K g K / K| = |K g^{-1} K / K|$ on every finite
double-coset quotient with finite arithmetic stabilizers. -/
theorem heckeLeftCosets_card_eq_inv {G : Type*} [Group G] (Γ K : Subgroup G)
    [Finite (DoubleCosetQuotient Γ K)]
    (hstab : ∀ h : G, Finite (doubleCosetStabilizer Γ K h)) (g : G)
    (hfin : (heckeLeftCosets K g).Finite) (hfin_inv : (heckeLeftCosets K g⁻¹).Finite) :
    hfin.toFinset.card = hfin_inv.toFinset.card := by
  have := Fintype.ofFinite (DoubleCosetQuotient Γ K)
  have h1 := orbifoldIntegral_heckeOperator Γ K hstab g hfin hfin_inv (fun _ ↦ 1)
  rw [heckeOperator_const_one Γ K g hfin, orbifoldIntegral_const_one, orbifoldIntegral,
    show (fun _ : DoubleCosetQuotient Γ K ↦ (hfin.toFinset.card : ℂ)) =
      (hfin.toFinset.card : ℂ) • (fun _ ↦ (1 : ℂ)) from funext fun _ ↦ by simp,
    (weightedDoubleCosetInner_sesquilinear Γ K).2.2.2, ← orbifoldIntegral,
    orbifoldIntegral_const_one] at h1
  exact Nat.cast_injective (R := ℂ)
    (mul_right_cancel₀ (Rat.cast_ne_zero.mpr (doubleCosetMassRat_pos Γ K hstab).ne') h1)
/-- **Normalized Hecke-Correspondence Mass Preservation**: $|K g K / K|^{-1} T_{K g K}$
strictly preserves $\int_{X_K}^{\mathrm{orb}} f$ for every $f : X_K \to \mathbb{C}$. -/
theorem orbifoldIntegral_normalizedHeckeOperator {G : Type*} [Group G] (Γ K : Subgroup G)
    [Fintype (DoubleCosetQuotient Γ K)]
    (hstab : ∀ h : G, Finite (doubleCosetStabilizer Γ K h)) (g : G)
    (hfin : (heckeLeftCosets K g).Finite) (hfin_inv : (heckeLeftCosets K g⁻¹).Finite)
    (f : DoubleCosetQuotient Γ K → ℂ) :
    orbifoldIntegral Γ K (((hfin.toFinset.card : ℂ)⁻¹) • heckeOperator Γ K g hfin f) =
      orbifoldIntegral Γ K f := by
  have hpos : 0 < hfin.toFinset.card := Finset.card_pos.mpr <|
    let c := (heckeLeftCosetsEquiv K g).symm (QuotientGroup.mk 1)
    ⟨c.1, hfin.mem_toFinset.mpr c.2⟩
  rw [orbifoldIntegral, (weightedDoubleCosetInner_sesquilinear Γ K).2.2.2,
    ← orbifoldIntegral, orbifoldIntegral_heckeOperator Γ K hstab g hfin hfin_inv f,
    ← heckeLeftCosets_card_eq_inv Γ K hstab g hfin hfin_inv,
    ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hpos.ne'), one_mul]
end WeightedOrbifoldMass

/-! ### 3. Kottwitz–Labesse Endoscopic Stabilization Coefficients $\iota(G, H)$ -/

section KottwitzLabesseStabilization
/-- Order of $|\mathrm{Out}_{\mathrm{U}(n_1 + n_2)}(\mathrm{U}(n_1) \times \mathrm{U}(n_2))|$:
$2$ when $n_1 = n_2 \ge 1$ and $1$ otherwise (Kottwitz 1984, §8.3; Labesse 2011, §3). -/
@[expose] def unitaryEndoscopicOutCard (n₁ n₂ : ℕ) : ℕ := if n₁ = n₂ ∧ 0 < n₁ then 2 else 1
@[simp] theorem unitaryEndoscopicOutCard_zero_right (n : ℕ) :
    unitaryEndoscopicOutCard n 0 = 1 := by simp [unitaryEndoscopicOutCard]
@[simp] theorem unitaryEndoscopicOutCard_zero_left (n : ℕ) :
    unitaryEndoscopicOutCard 0 n = 1 := by simp [unitaryEndoscopicOutCard]
theorem unitaryEndoscopicOutCard_comm (n₁ n₂ : ℕ) :
    unitaryEndoscopicOutCard n₁ n₂ = unitaryEndoscopicOutCard n₂ n₁ := by
  unfold unitaryEndoscopicOutCard; by_cases h : n₁ = n₂
  · subst h; simp
  · simp [h, Ne.symm h]
theorem unitaryEndoscopicOutCard_of_ne {n₁ n₂ : ℕ} (hne : n₁ ≠ n₂) :
    unitaryEndoscopicOutCard n₁ n₂ = 1 := by simp [unitaryEndoscopicOutCard, hne]
theorem unitaryEndoscopicOutCard_of_eq_pos {m : ℕ} (hm : 0 < m) :
    unitaryEndoscopicOutCard m m = 2 := by simp [unitaryEndoscopicOutCard, hm]
theorem unitaryEndoscopicOutCard_pos (n₁ n₂ : ℕ) : 0 < unitaryEndoscopicOutCard n₁ n₂ := by
  unfold unitaryEndoscopicOutCard; split_ifs <;> norm_num
/-- **Multi-Block Endoscopic Outer-Automorphism Group** $\Lambda(H_m) \le S_r$: permutations
preserving block sizes and fixing every zero-size block. -/
@[expose] def multiBlockSymGroup {r : ℕ} (m : Fin r → ℕ) : Subgroup (Equiv.Perm (Fin r)) where
  carrier := {σ | (∀ a : Fin r, m (σ a) = m a) ∧ (∀ a : Fin r, m a = 0 → σ a = a)}
  one_mem' := ⟨fun _ ↦ rfl, fun _ _ ↦ rfl⟩
  mul_mem' {a b} ha hb := ⟨fun x ↦ (ha.1 (b x)).trans (hb.1 x),
    fun x hx ↦ by change a (b x) = x; rw [hb.2 x hx, ha.2 x hx]⟩
  inv_mem' {a} ha := ⟨fun x ↦ (ha.1 (a⁻¹ x)).symm.trans (by rw [perm_apply_inv]),
    fun x hx ↦ by
      have h0 : m (a⁻¹ x) = 0 := by
        rw [← hx]; exact (ha.1 (a⁻¹ x)).symm.trans (by rw [perm_apply_inv])
      have hfix := ha.2 (a⁻¹ x) h0; rw [perm_apply_inv] at hfix; exact hfix.symm⟩
theorem mem_multiBlockSymGroup_iff {r : ℕ} (m : Fin r → ℕ) (σ : Equiv.Perm (Fin r)) :
    σ ∈ multiBlockSymGroup m ↔
      (∀ a : Fin r, m (σ a) = m a) ∧ (∀ a : Fin r, m a = 0 → σ a = a) := Iff.rfl
/-- Distinct positive block sizes occurring in $m : \mathrm{Fin}\,r \to \mathbb{N}$. -/
@[expose] def positiveBlockSizes {r : ℕ} (m : Fin r → ℕ) : Finset ℕ :=
  (Finset.univ.filter (fun a : Fin r ↦ 0 < m a)).image m
/-- Multiplicity $\#\{a : \mathrm{Fin}\,r \mid m(a) = k\}$ of block size $k$. -/
@[expose] def blockSizeMult {r : ℕ} (m : Fin r → ℕ) (k : ℕ) : ℕ :=
  (Finset.univ.filter (fun a : Fin r ↦ m a = k)).card
private lemma fiberPerm_val_eq {r : ℕ} {m : Fin r → ℕ}
    (τ : (k : positiveBlockSizes m) → Equiv.Perm {a : Fin r // m a = k.1})
    {k₁ k₂ : positiveBlockSizes m} (hk : k₁ = k₂) {a : Fin r} (ha₁ : m a = k₁.1)
    (ha₂ : m a = k₂.1) : (τ k₁ ⟨a, ha₁⟩).1 = (τ k₂ ⟨a, ha₂⟩).1 := by subst hk; rfl
private lemma fiberPerm_inv_val_eq {r : ℕ} {m : Fin r → ℕ}
    (τ : (k : positiveBlockSizes m) → Equiv.Perm {a : Fin r // m a = k.1})
    {k₁ k₂ : positiveBlockSizes m} (hk : k₁ = k₂) {a : Fin r} (ha₁ : m a = k₁.1)
    (ha₂ : m a = k₂.1) : ((τ k₁)⁻¹ ⟨a, ha₁⟩).1 = ((τ k₂)⁻¹ ⟨a, ha₂⟩).1 := by subst hk; rfl
/-- **Canonical Fiber-Product Decomposition**:
$\Lambda(H_m) \simeq \prod_{k \in S^+(m)} \mathrm{Sym}(\{a \mid m_a = k\})$. -/
def multiBlockSymGroupEquiv {r : ℕ} (m : Fin r → ℕ) :
    multiBlockSymGroup m ≃
      ((k : positiveBlockSizes m) → Equiv.Perm {a : Fin r // m a = k.1}) where
  toFun σ k :=
    ⟨fun x ↦ ⟨σ.1 x.1, (σ.2.1 x.1).trans x.2⟩,
     fun x ↦ ⟨σ.1⁻¹ x.1,
       ((σ.2.1 (σ.1⁻¹ x.1)).symm.trans (by rw [perm_apply_inv])).trans x.2⟩,
     fun x ↦ Subtype.ext (perm_inv_apply σ.1 x.1), fun x ↦ Subtype.ext (perm_apply_inv σ.1 x.1)⟩
  invFun τ :=
    let memP (a : Fin r) (ha : 0 < m a) : m a ∈ positiveBlockSizes m :=
      Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩, rfl⟩
    let fwd (a : Fin r) : Fin r := if ha : 0 < m a then (τ ⟨m a, memP a ha⟩ ⟨a, rfl⟩).1 else a
    let bwd (a : Fin r) : Fin r := if ha : 0 < m a then ((τ ⟨m a, memP a ha⟩)⁻¹ ⟨a, rfl⟩).1 else a
    have hfm : ∀ a, m (fwd a) = m a := fun a ↦ by
      dsimp only [fwd]; split_ifs with ha; exacts [(τ _ _).2, rfl]
    have hbm : ∀ a, m (bwd a) = m a := fun a ↦ by
      dsimp only [bwd]; split_ifs with ha; exacts [((τ _)⁻¹ _).2, rfl]
    ⟨⟨fwd, bwd,
      fun a ↦ by
        dsimp only [bwd]; split_ifs with h1
        · have ha : 0 < m a := by rwa [hfm a] at h1
          rw [fiberPerm_inv_val_eq τ (Subtype.ext (hfm a) :
            (⟨m (fwd a), memP (fwd a) h1⟩ : positiveBlockSizes m) = ⟨m a, memP a ha⟩) rfl (hfm a)]
          rw [show (⟨fwd a, hfm a⟩ : {x : Fin r // m x = m a}) =
            τ ⟨m a, memP a ha⟩ ⟨a, rfl⟩ from Subtype.ext (dite_eq_left ha), perm_inv_apply]
        · exact dite_eq_right (by rwa [hfm a] at h1),
      fun a ↦ by
        dsimp only [fwd]; split_ifs with h1
        · have ha : 0 < m a := by rwa [hbm a] at h1
          rw [fiberPerm_val_eq τ (Subtype.ext (hbm a) :
            (⟨m (bwd a), memP (bwd a) h1⟩ : positiveBlockSizes m) = ⟨m a, memP a ha⟩) rfl (hbm a)]
          rw [show (⟨bwd a, hbm a⟩ : {x : Fin r // m x = m a}) =
            (τ ⟨m a, memP a ha⟩)⁻¹ ⟨a, rfl⟩ from Subtype.ext (dite_eq_left ha), perm_apply_inv]
        · exact dite_eq_right (by rwa [hbm a] at h1)⟩,
     ⟨hfm, fun a ha0 ↦ dite_eq_right (by omega)⟩⟩
  left_inv σ := Subtype.ext <| Equiv.ext fun a ↦ by
    change (if _ : 0 < m a then σ.1 a else a) = σ.1 a
    split_ifs with ha; exacts [rfl, (σ.2.2 a (Nat.eq_zero_of_not_pos ha)).symm]
  right_inv τ := funext fun k ↦ Equiv.ext fun ⟨a, ha⟩ ↦ Subtype.ext <| by
    obtain ⟨b, hb, hbk⟩ := Finset.mem_image.mp k.2
    have ha_pos : 0 < m a := ha.symm ▸ hbk ▸ (Finset.mem_filter.mp hb).2
    change (if h : 0 < m a then (τ ⟨m a, _⟩ ⟨a, rfl⟩).1 else a) = (τ k ⟨a, ha⟩).1
    rw [dite_eq_left ha_pos]; exact fiberPerm_val_eq τ (Subtype.ext ha) rfl ha
/-- **Multi-Block Outer-Automorphism Factorial Formula**:
$|\Lambda(H_m)| = \prod_{k \in S^+(m)} (\mathrm{mult}_m(k))!$. -/
theorem natCard_multiBlockSymGroup {r : ℕ} (m : Fin r → ℕ) :
    Nat.card (multiBlockSymGroup m) =
      ∏ k ∈ positiveBlockSizes m, (blockSizeMult m k).factorial := by
  rw [Nat.card_congr (multiBlockSymGroupEquiv m), Nat.card_eq_fintype_card, Fintype.card_pi]
  simp_rw [Fintype.card_perm, Fintype.card_subtype]
  exact Finset.prod_coe_sort (positiveBlockSizes m) fun k ↦ (blockSizeMult m k).factorial
theorem natCard_multiBlockSymGroup_pos {r : ℕ} (m : Fin r → ℕ) :
    0 < Nat.card (multiBlockSymGroup m) := by
  rw [natCard_multiBlockSymGroup]; exact Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _
/-- Permutation invariance of $|\Lambda(H_m)|$ under reindexing blocks by $\pi \in S_r$. -/
theorem natCard_multiBlockSymGroup_comp_perm {r : ℕ} (m : Fin r → ℕ) (π : Equiv.Perm (Fin r)) :
    Nat.card (multiBlockSymGroup (m ∘ π)) = Nat.card (multiBlockSymGroup m) := Nat.card_congr
    ⟨fun σ ↦ ⟨π * σ.1 * π⁻¹,
       ⟨fun a ↦ by simpa [Function.comp_apply, perm_apply_inv] using σ.2.1 (π⁻¹ a),
        fun a ha ↦ by
          change π (σ.1 (π⁻¹ a)) = a
          rw [σ.2.2 (π⁻¹ a) (by simp [Function.comp_apply, ha]), perm_apply_inv]⟩⟩,
     fun σ ↦ ⟨π⁻¹ * σ.1 * π,
       ⟨fun a ↦ by
          change m (π (π⁻¹ (σ.1 (π a)))) = m (π a); rw [perm_apply_inv]; exact σ.2.1 (π a),
        fun a ha ↦ by
          change π⁻¹ (σ.1 (π a)) = a; rw [σ.2.2 (π a) ha, perm_inv_apply]⟩⟩,
     fun _ ↦ Subtype.ext (by group), fun _ ↦ Subtype.ext (by group)⟩
/-- Distinct block sizes (`Function.Injective m`) force $|\Lambda(H_m)| = 1$. -/
theorem natCard_multiBlockSymGroup_of_injective {r : ℕ} {m : Fin r → ℕ}
    (hinj : Function.Injective m) : Nat.card (multiBlockSymGroup m) = 1 := by
  rw [natCard_multiBlockSymGroup]; refine Finset.prod_eq_one fun k hk ↦ ?_
  obtain ⟨a₀, _, rfl⟩ := Finset.mem_image.mp hk
  have hfilt : Finset.univ.filter (fun a : Fin r ↦ m a = m a₀) = {a₀} := by
    ext a; simp [hinj.eq_iff]
  simp [blockSizeMult, hfilt]
/-- Exact 2-block bridge: `Nat.card (multiBlockSymGroup ![n₁, n₂]) =
unitaryEndoscopicOutCard n₁ n₂`. -/
theorem natCard_multiBlockSymGroup_fin2 (n₁ n₂ : ℕ) :
    Nat.card (multiBlockSymGroup ![n₁, n₂]) = unitaryEndoscopicOutCard n₁ n₂ := by
  unfold unitaryEndoscopicOutCard; by_cases h : n₁ = n₂ ∧ 0 < n₁
  · obtain ⟨rfl, hpos⟩ := h
    rw [ite_eq_left ⟨rfl, hpos⟩, natCard_multiBlockSymGroup]
    have hps : positiveBlockSizes ![n₁, n₁] = {n₁} := by
      ext k; simp only [positiveBlockSizes, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_singleton]
      exact ⟨fun ⟨a, _, ha⟩ ↦ by fin_cases a <;> simpa using ha.symm,
        fun hk ↦ ⟨0, hpos, by simpa using hk.symm⟩⟩
    rw [hps, Finset.prod_singleton, blockSizeMult,
      Finset.filter_true_of_mem (fun a _ ↦ by fin_cases a <;> rfl), Finset.card_univ,
      Fintype.card_fin]; norm_num
  · rw [ite_eq_right h, natCard_multiBlockSymGroup]; refine Finset.prod_eq_one fun k hk ↦ ?_
    obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.mp hk
    have hne : n₁ ≠ n₂ := fun heq ↦ by
      subst heq; fin_cases a₀ <;> exact h ⟨rfl, (Finset.mem_filter.mp ha₀).2⟩
    have hfilt : Finset.univ.filter (fun a : Fin 2 ↦
        (![n₁, n₂] : Fin 2 → ℕ) a = (![n₁, n₂] : Fin 2 → ℕ) a₀) = {a₀} := by
      ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      fin_cases a <;> fin_cases a₀ <;> simp [hne, hne.symm]
    simp [blockSizeMult, hfilt]
/-- **Kottwitz–Labesse Endoscopic Stabilization Coefficient** (Kottwitz 1984, §8.3; Labesse 2011,
§§3–4): $\iota(G, H) = \tau(G) \cdot (\tau(H) \cdot |\Lambda(H)|)^{-1}$. -/
@[expose] def kottwitzLabesseIota (τG τH : ℚ) (outCard : ℕ) : ℚ := τG * (τH * (outCard : ℚ))⁻¹
/-- Standard unitary 2-block stabilization coefficient
$\iota(\mathrm{U}(n_1 + n_2), \mathrm{U}(n_1) \times \mathrm{U}(n_2))$. -/
@[expose] def unitaryEndoscopicIota (n₁ n₂ : ℕ) : ℚ :=
  kottwitzLabesseIota (unitaryTamagawa (n₁ + n₂))
    (unitaryTamagawa n₁ * unitaryTamagawa n₂) (unitaryEndoscopicOutCard n₁ n₂)
/-- Twisted stabilization coefficient $\iota((\mathrm{GL}_{n_1+n_2}, \theta), \mathrm{U}(n_1)
\times \mathrm{U}(n_2))$. -/
@[expose] def twistedEndoscopicIota (n₁ n₂ : ℕ) : ℚ :=
  kottwitzLabesseIota (generalLinearTamagawa (n₁ + n₂))
    (unitaryTamagawa n₁ * unitaryTamagawa n₂) 1
/-- Multi-block unitary stabilization coefficient $\iota(\mathrm{U}(\sum_a m_a),
\prod_a \mathrm{U}(m_a))$. -/
@[expose] def multiBlockEndoscopicIota {r : ℕ} (m : Fin r → ℕ) : ℚ :=
  kottwitzLabesseIota (unitaryTamagawa (∑ a : Fin r, m a))
    (multiUnitaryTamagawa m) (Nat.card (multiBlockSymGroup m))
theorem unitaryEndoscopicIota_comm (n₁ n₂ : ℕ) :
    unitaryEndoscopicIota n₁ n₂ = unitaryEndoscopicIota n₂ n₁ := by
  unfold unitaryEndoscopicIota
  rw [add_comm, mul_comm (unitaryTamagawa n₁), unitaryEndoscopicOutCard_comm]
@[simp] theorem unitaryEndoscopicIota_principal (n : ℕ) : unitaryEndoscopicIota n 0 = 1 := by
  unfold unitaryEndoscopicIota kottwitzLabesseIota
  rw [add_zero, unitaryTamagawa_zero, unitaryEndoscopicOutCard_zero_right, Nat.cast_one,
    mul_one, mul_one, mul_inv_cancel₀ (unitaryTamagawa_ne_zero n)]
@[simp] theorem unitaryEndoscopicIota_principal_left (n : ℕ) : unitaryEndoscopicIota 0 n = 1 := by
  rw [unitaryEndoscopicIota_comm, unitaryEndoscopicIota_principal]
theorem unitaryEndoscopicIota_ne {n₁ n₂ : ℕ} (h₁ : 0 < n₁) (h₂ : 0 < n₂) (hne : n₁ ≠ n₂) :
    unitaryEndoscopicIota n₁ n₂ = 1 / 2 := by
  unfold unitaryEndoscopicIota kottwitzLabesseIota
  rw [unitaryTamagawa_of_pos (by omega : 0 < n₁ + n₂), unitaryTamagawa_of_pos h₁,
    unitaryTamagawa_of_pos h₂, unitaryEndoscopicOutCard_of_ne hne]; norm_num
theorem unitaryEndoscopicIota_eq_self {m : ℕ} (hm : 0 < m) : unitaryEndoscopicIota m m = 1 / 4 := by
  unfold unitaryEndoscopicIota kottwitzLabesseIota
  rw [unitaryTamagawa_of_pos (by omega : 0 < m + m), unitaryTamagawa_of_pos hm,
    unitaryEndoscopicOutCard_of_eq_pos hm]; norm_num
theorem twistedEndoscopicIota_comm (n₁ n₂ : ℕ) :
    twistedEndoscopicIota n₁ n₂ = twistedEndoscopicIota n₂ n₁ := by
  unfold twistedEndoscopicIota; rw [add_comm, mul_comm (unitaryTamagawa n₁)]
theorem twistedEndoscopicIota_principal_right {n : ℕ} (hn : 0 < n) :
    twistedEndoscopicIota n 0 = 1 / 2 := by
  unfold twistedEndoscopicIota kottwitzLabesseIota generalLinearTamagawa
  rw [unitaryTamagawa_of_pos hn, unitaryTamagawa_zero]; norm_num
theorem twistedEndoscopicIota_principal_left {n : ℕ} (hn : 0 < n) :
    twistedEndoscopicIota 0 n = 1 / 2 := by
  rw [twistedEndoscopicIota_comm, twistedEndoscopicIota_principal_right hn]
theorem twistedEndoscopicIota_proper {n₁ n₂ : ℕ} (h₁ : 0 < n₁) (h₂ : 0 < n₂) :
    twistedEndoscopicIota n₁ n₂ = 1 / 4 := by
  unfold twistedEndoscopicIota kottwitzLabesseIota generalLinearTamagawa
  rw [unitaryTamagawa_of_pos h₁, unitaryTamagawa_of_pos h₂]; norm_num
/-- **Bridge to `TwistedTraceComparison.unitaryEndoscopicCoeff`**: for $n_2 \le n_1$,
`unitaryEndoscopicIota n₁ n₂ = unitaryEndoscopicCoeff (n₁ + n₂) n₁ n₂`. -/
theorem unitaryEndoscopicIota_eq_unitaryEndoscopicCoeff {n₁ n₂ : ℕ} (hle : n₂ ≤ n₁) :
    unitaryEndoscopicIota n₁ n₂ = unitaryEndoscopicCoeff (n₁ + n₂) n₁ n₂ := by
  rcases eq_or_ne n₂ 0 with rfl | h₂0
  · simp [unitaryEndoscopicCoeff_principal]
  · have h₂ : 0 < n₂ := Nat.pos_of_ne_zero h₂0
    rcases eq_or_lt_of_le hle with rfl | hlt
    · rw [unitaryEndoscopicIota_eq_self h₂, unitaryEndoscopicCoeff_eq rfl h₂ rfl]
    · rw [unitaryEndoscopicIota_ne (by omega) h₂ (by omega), unitaryEndoscopicCoeff_lt rfl h₂ hlt]
/-- **Bridge to `TwistedTraceComparison.twistedEndoscopicCoeff`**: for $n_1 + n_2 > 0$,
`twistedEndoscopicIota n₁ n₂ = twistedEndoscopicCoeff (n₁ + n_2) n₁ n₂`. -/
theorem twistedEndoscopicIota_eq_twistedEndoscopicCoeff {n₁ n₂ : ℕ} (hpos : 0 < n₁ + n₂) :
    twistedEndoscopicIota n₁ n₂ = twistedEndoscopicCoeff (n₁ + n₂) n₁ n₂ := by
  rcases eq_or_ne n₁ 0 with rfl | h₁0
  · rw [zero_add, twistedEndoscopicIota_principal_left (by omega), twistedEndoscopicCoeff_tw]
  · rcases eq_or_ne n₂ 0 with rfl | h₂0
    · rw [add_zero, twistedEndoscopicIota_principal_right (by omega), twistedEndoscopicCoeff_std]
    · rw [twistedEndoscopicIota_proper (Nat.pos_of_ne_zero h₁0) (Nat.pos_of_ne_zero h₂0),
        twistedEndoscopicCoeff_proper rfl (Nat.pos_of_ne_zero h₁0) (Nat.pos_of_ne_zero h₂0)]
@[simp] theorem multiBlockEndoscopicIota_fin1 (n : ℕ) : multiBlockEndoscopicIota ![n] = 1 := by
  unfold multiBlockEndoscopicIota kottwitzLabesseIota
  rw [Fin.sum_univ_one, multiUnitaryTamagawa_fin1,
    natCard_multiBlockSymGroup_of_injective (fun a b _ ↦ Subsingleton.elim a b),
    Nat.cast_one, mul_one]
  exact mul_inv_cancel₀ (unitaryTamagawa_ne_zero n)
@[simp] theorem multiBlockEndoscopicIota_fin2 (n₁ n₂ : ℕ) :
    multiBlockEndoscopicIota ![n₁, n₂] = unitaryEndoscopicIota n₁ n₂ := by
  unfold multiBlockEndoscopicIota unitaryEndoscopicIota
  rw [Fin.sum_univ_two, multiUnitaryTamagawa_fin2, natCard_multiBlockSymGroup_fin2]; rfl
theorem multiBlockEndoscopicIota_comp_perm {r : ℕ} (m : Fin r → ℕ) (π : Equiv.Perm (Fin r)) :
    multiBlockEndoscopicIota (m ∘ π) = multiBlockEndoscopicIota m := by
  unfold multiBlockEndoscopicIota
  change kottwitzLabesseIota (unitaryTamagawa (∑ a, m (π a))) _ _ = _
  rw [Equiv.sum_comp π m, multiUnitaryTamagawa_comp_perm, natCard_multiBlockSymGroup_comp_perm]
/-- **Closed-Form Multi-Block Stabilization Coefficient**: whenever $k_+ = \#\{a \mid m_a > 0\}
\ge 1$, $\iota(\mathrm{U}(\sum_a m_a), \prod_a \mathrm{U}(m_a)) =
(2^{k_+ - 1} \prod_{s \in S^+(m)} (\mathrm{mult}_m(s))!)^{-1}$. -/
theorem multiBlockEndoscopicIota_eq_closed_form {r : ℕ} (m : Fin r → ℕ)
    (hpos : 0 < (Finset.univ.filter (fun a : Fin r ↦ 0 < m a)).card) :
    multiBlockEndoscopicIota m =
      ((2 : ℚ) ^ ((Finset.univ.filter (fun a : Fin r ↦ 0 < m a)).card - 1) *
        ((∏ s ∈ positiveBlockSizes m, (blockSizeMult m s).factorial : ℕ) : ℚ))⁻¹ := by
  obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp hpos
  have hsum_pos : 0 < ∑ a : Fin r, m a :=
    lt_of_lt_of_le (Finset.mem_filter.mp ha₀).2
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a₀))
  set k := (Finset.univ.filter (fun a : Fin r ↦ 0 < m a)).card
  unfold multiBlockEndoscopicIota kottwitzLabesseIota
  rw [unitaryTamagawa_of_pos hsum_pos, multiUnitaryTamagawa_eq_two_pow_card_pos,
    natCard_multiBlockSymGroup]
  have hpow : (2 : ℚ) ^ k = (2 : ℚ) * (2 : ℚ) ^ (k - 1) := by
    conv_lhs => rw [(Nat.sub_add_cancel hpos).symm]
    rw [pow_succ, mul_comm]
  change (2 : ℚ) * ((2 : ℚ) ^ k * _)⁻¹ = _
  rw [hpow, mul_assoc, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by norm_num : (2 : ℚ) ≠ 0), one_mul]
/-- Distinct positive blocks ($m_a > 0$, $m$ injective) have
$\iota(\mathrm{U}(N), \prod_{a=0}^{r-1} \mathrm{U}(m_a)) = 2^{-(r - 1)}$ for $r \ge 1$. -/
theorem multiBlockEndoscopicIota_of_injective_pos {r : ℕ} (hr : 0 < r) {m : Fin r → ℕ}
    (hpos : ∀ a : Fin r, 0 < m a) (hinj : Function.Injective m) :
    multiBlockEndoscopicIota m = ((2 : ℚ) ^ (r - 1))⁻¹ := by
  have hf : Finset.univ.filter (fun a : Fin r ↦ 0 < m a) = Finset.univ :=
    Finset.filter_true_of_mem fun a _ ↦ hpos a
  have h1 := natCard_multiBlockSymGroup_of_injective hinj
  rw [natCard_multiBlockSymGroup] at h1
  rw [multiBlockEndoscopicIota_eq_closed_form m
    (by rw [hf, Finset.card_univ, Fintype.card_fin]; exact hr),
    hf, Finset.card_univ, Fintype.card_fin, h1, Nat.cast_one, mul_one]
/-- Equal positive blocks $m \equiv c > 0$ on $\mathrm{Fin}\,r$ ($r \ge 1$) have
$\iota(\mathrm{U}(r c), \mathrm{U}(c)^r) = (2^{r - 1} \cdot r!)^{-1}$. -/
theorem multiBlockEndoscopicIota_const_pos {r c : ℕ} (hr : 0 < r) (hc : 0 < c) :
    multiBlockEndoscopicIota (fun _ : Fin r ↦ c) = ((2 : ℚ) ^ (r - 1) * (r.factorial : ℚ))⁻¹ := by
  have hf : Finset.univ.filter (fun _ : Fin r ↦ 0 < c) = Finset.univ :=
    Finset.filter_true_of_mem fun _ _ ↦ hc
  have hps : positiveBlockSizes (fun _ : Fin r ↦ c) = {c} := by
    ext k; simp only [positiveBlockSizes, hf, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    exact ⟨fun ⟨_, ha⟩ ↦ ha.symm, fun hk ↦ ⟨⟨0, hr⟩, hk.symm⟩⟩
  have hm : blockSizeMult (fun _ : Fin r ↦ c) c = r := by
    rw [blockSizeMult, Finset.filter_true_of_mem (fun _ _ ↦ rfl), Finset.card_univ]
    exact Fintype.card_fin r
  rw [multiBlockEndoscopicIota_eq_closed_form _
    (by rw [hf, Finset.card_univ, Fintype.card_fin]; exact hr),
    hf, Finset.card_univ, Fintype.card_fin, hps, Finset.prod_singleton, hm]
end KottwitzLabesseStabilization

/-! ### 4. Stabilized Trace Weight Normalization and Weyl Volume Ratios -/

section StabilizedTraceWeightsAndWeylVolumes
/-- **Ordered-to-Unordered Fiber Symmetry Law**: for every unordered proper split $q$,
$|\mathrm{fiber}(q)| \cdot |\mathrm{Out}_{\mathrm{U}(n)}(H_q)| = 2$. -/
theorem card_fiber_toUnordered_mul_outCard (n : ℕ) (q : UnorderedProperSplit n) :
    (Finset.univ.filter (fun p : ProperEndoscopicSplit n ↦ p.toUnordered = q)).card *
        unitaryEndoscopicOutCard q.1.1 q.1.2 = 2 := by
  have hpair : Finset.univ.filter (fun p : ProperEndoscopicSplit n ↦ p.toUnordered = q) =
      {q.toProper, q.toProper.swap} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun hp ↦ ?_, fun hp ↦ hp.elim (fun h ↦ h ▸ q.toUnordered_toProper)
      (fun h ↦ h ▸ q.toUnordered_swap_toProper)⟩
    rcases le_or_gt p.1.2 p.1.1 with hle | hlt
    · rw [ProperEndoscopicSplit.toUnordered_of_le hle] at hp
      exact Or.inl (Subtype.ext ((congrArg Subtype.val hp).trans q.toProper_val.symm))
    · rw [ProperEndoscopicSplit.toUnordered_of_lt hlt] at hp
      have hval : (p.1.2, p.1.1) = q.1 := congrArg Subtype.val hp
      exact Or.inr (Subtype.ext (Prod.ext
        (by rw [ProperEndoscopicSplit.swap_fst, UnorderedProperSplit.toProper_val]
            exact congrArg Prod.snd hval)
        (by rw [ProperEndoscopicSplit.swap_snd, UnorderedProperSplit.toProper_val]
            exact congrArg Prod.fst hval)))
  rcases eq_or_lt_of_le q.2.2.1 with heq | hlt
  · have hsw : q.toProper.swap = q.toProper := Subtype.ext (Prod.ext
      (by simp [ProperEndoscopicSplit.swap_fst, UnorderedProperSplit.toProper_val, heq])
      (by simp [ProperEndoscopicSplit.swap_snd, UnorderedProperSplit.toProper_val, heq]))
    rw [hpair, hsw, Finset.pair_eq_singleton, Finset.card_singleton, one_mul, ← heq,
      unitaryEndoscopicOutCard_of_eq_pos q.2.1]
  · have hne : q.toProper ≠ q.toProper.swap := fun h ↦ by
      have hf := congrArg (fun p : ProperEndoscopicSplit n ↦ p.1.1) h
      simp only [ProperEndoscopicSplit.swap_fst, UnorderedProperSplit.toProper_val] at hf; omega
    rw [hpair, Finset.card_pair hne, unitaryEndoscopicOutCard_of_ne (by omega)]
/-- Fiber-multiplicity conversion:
$|\mathrm{fiber}(q)| \cdot \iota((\mathrm{GL}_n, \theta), H_q) = \iota(\mathrm{U}(n), H_q)$. -/
theorem card_fiber_toUnordered_mul_twistedIota (n : ℕ) (q : UnorderedProperSplit n) :
    ((Finset.univ.filter (fun p : ProperEndoscopicSplit n ↦ p.toUnordered = q)).card : ℚ) *
        twistedEndoscopicIota q.1.1 q.1.2 = unitaryEndoscopicIota q.1.1 q.1.2 := by
  have h1 : 0 < q.1.1 := by have := q.2; omega
  have hmul : ((Finset.univ.filter (fun p : ProperEndoscopicSplit n ↦
        p.toUnordered = q)).card : ℚ) * (unitaryEndoscopicOutCard q.1.1 q.1.2 : ℚ) = 2 := by
    exact_mod_cast card_fiber_toUnordered_mul_outCard n q
  have hout_ne : (unitaryEndoscopicOutCard q.1.1 q.1.2 : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (unitaryEndoscopicOutCard_pos q.1.1 q.1.2).ne'
  rw [twistedEndoscopicIota_proper h1 q.2.1]
  unfold unitaryEndoscopicIota kottwitzLabesseIota
  rw [unitaryTamagawa_of_pos (by omega : 0 < q.1.1 + q.1.2), unitaryTamagawa_of_pos h1,
    unitaryTamagawa_of_pos q.2.1]
  field_simp [hout_ne]; linarith
/-- **Kottwitz–Labesse Ordered-to-Unordered Stabilization Sum Identity**: grouping ordered splits
$(n_1, n_2)$ into unordered classes converts $\iota((\mathrm{GL}_n, \theta), H_p)$ into
$\iota(\mathrm{U}(n), H_q)$. -/
theorem sum_properEndoscopicSplit_twistedIota_eq_unordered {R : Type*}
    [AddCommMonoid R] [Module ℚ R] (n : ℕ) (F : ℕ → ℕ → R) (hF : ∀ a b, F a b = F b a) :
    ∑ p : ProperEndoscopicSplit n, twistedEndoscopicIota p.1.1 p.1.2 • F p.1.1 p.1.2 =
      ∑ q : UnorderedProperSplit n, unitaryEndoscopicIota q.1.1 q.1.2 • F q.1.1 q.1.2 := by
  have hL : ∀ p : ProperEndoscopicSplit n, twistedEndoscopicIota p.1.1 p.1.2 = 1 / 4 :=
    fun p ↦ twistedEndoscopicIota_proper p.2.1 p.2.2.1
  have hR : ∀ q : UnorderedProperSplit n,
      unitaryEndoscopicIota q.1.1 q.1.2 = unitaryEndoscopicCoeff n q.1.1 q.1.2 := fun q ↦ by
    have h1 := unitaryEndoscopicIota_eq_unitaryEndoscopicCoeff q.2.2.1; rwa [q.2.2.2] at h1
  simp_rw [hL, hR]; exact sum_properEndoscopicSplit_eq_sum_unorderedProperSplit n F hF
/-- **Bridge to `StabilizedTwistedTrace`**: Tamagawa normalization of the principal comparison. -/
theorem stabilizedTrace_principal_tamagawa_normalization {K : Type*} [CommRing K] [Algebra ℚ K]
    {TestU TestGL : ℕ → Type*} (T : StabilizedTraceComparison K TestU TestGL) {n : ℕ} (hn : 1 ≤ n)
    (lift : ∀ k, 1 ≤ k → k < n → TestU k → TestGL k)
    (hstd : ∀ k (hk : 1 ≤ k) (hkn : k < n) (g : TestU k), T.transferStd k (lift k hk hkn g) = g)
    (htw : ∀ k (hk : 1 ≤ k) (hkn : k < n) (g : TestU k),
      T.transferTw k (lift k hk hkn g) = T.zeroU k)
    (hvan : ∀ k (hk : 1 ≤ k) (hkn : k < n) (g : TestU k),
      T.HasVanishingProperTransferGL (lift k hk hkn g))
    {φ : TestGL n} {f : TestU n} (hpos : T.transferStd n φ = f)
    (hneg : T.transferTw n φ = T.zeroU n) (hzero_ell : T.ellipticU n (T.zeroU n) = 0)
    (hmatch : ∀ p : ProperEndoscopicSplit n,
      T.twistedGL p.1.1 (lift p.1.1 p.2.1 p.fst_lt (T.endoTransferGL p φ).1) *
          T.twistedGL p.1.2 (lift p.1.2 p.2.2.1 p.snd_lt (T.endoTransferGL p φ).2) =
        (1 / 2 : ℚ) •
          (T.twistedGL p.1.1 (lift p.1.1 p.2.1 p.fst_lt (T.endoTransferU p f).1) *
            T.twistedGL p.1.2 (lift p.1.2 p.2.2.1 p.snd_lt (T.endoTransferU p f).2)) +
        (1 / 2 : ℚ) •
          (T.twistedGL p.1.1 (lift p.1.1 p.2.1 p.fst_lt (T.endoTransferU p (T.zeroU n)).1) *
            T.twistedGL p.1.2 (lift p.1.2 p.2.2.1 p.snd_lt (T.endoTransferU p (T.zeroU n)).2))) :
    (unitaryTamagawa n / generalLinearTamagawa n) • T.twistedGL n φ = T.ellipticU n f ∧
      T.twistedGL n φ = (twistedEndoscopicIota n 0) • T.ellipticU n f := by
  have h2 := stabilizedTrace_principal_of_endoscopic_matching T hn lift hstd htw hvan hpos hneg
    hzero_ell hmatch
  have hτ : unitaryTamagawa n / generalLinearTamagawa n = 2 := by
    rw [unitaryTamagawa_of_pos hn, generalLinearTamagawa]; norm_num
  refine ⟨by rw [hτ, Algebra.smul_def, map_ofNat]; exact h2, ?_⟩
  rw [twistedEndoscopicIota_principal_right hn, ← h2, Algebra.smul_def, ← mul_assoc]
  have hhalf : algebraMap ℚ K (1 / 2) * (2 : K) = 1 := by
    rw [show (2 : K) = algebraMap ℚ K 2 from (map_ofNat (algebraMap ℚ K) 2).symm, ← map_mul]
    norm_num
  rw [hhalf, one_mul]
/-- **Bridge to `StableConjugacyUnitary` — Tamagawa-Weighted Global Stabilization over
$\ker(\mathrm{obs})$**. -/
theorem tamagawa_weighted_global_stabilization
    {V A : Type*} [Fintype V] [DecidableEq V] [CommGroup A] [Fintype A] [DecidableEq A]
    (n : ℕ) (O : V → A → ℂ) :
    ((unitaryTamagawa n : ℚ) : ℂ) *
        (∑ s ∈ Finset.univ.filter (fun s : V → A ↦ globalKottwitzObs Finset.univ s = 1),
          ∏ v : V, O v (s v)) =
      (((unitaryTamagawa n : ℚ) / (Fintype.card A : ℚ) : ℚ) : ℂ) *
        ∑ κ ∈ kottwitzDualFinset A, ∏ v : V, kappaOrbitSum id (O v) κ := by
  rw [global_stabilization_sum_ker_obs O, ← mul_assoc, Rat.cast_div, Rat.cast_natCast,
    div_eq_mul_inv]
/-- **Specialization to `SignNormKernel (n + 1)`**: for $n \ge 1$, the Tamagawa-weighted
stabilization prefactor $\tau(\mathrm{U}(n + 1)) / |\mathrm{SignNormKernel}(n + 1)|$ equals
$2^{-(n - 1)}$. -/
theorem tamagawa_weighted_signNormKernel_stabilization
    {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ} (hn : 1 ≤ n)
    [Fintype (SignNormKernel (n + 1))] [DecidableEq (SignNormKernel (n + 1))]
    (O : V → SignNormKernel (n + 1) → ℂ) :
    ((unitaryTamagawa (n + 1) : ℚ) : ℂ) *
        (∑ s ∈ Finset.univ.filter
            (fun s : V → SignNormKernel (n + 1) ↦ globalKottwitzObs Finset.univ s = 1),
          ∏ v : V, O v (s v)) =
      ((((2 : ℚ) ^ (n - 1))⁻¹ : ℚ) : ℂ) *
        ∑ κ ∈ kottwitzDualFinset (SignNormKernel (n + 1)),
          ∏ v : V, kappaOrbitSum id (O v) κ := by
  rw [tamagawa_weighted_global_stabilization]; congr 2
  have hcard : Fintype.card (SignNormKernel (n + 1)) = 2 ^ n := by
    rw [← Nat.card_eq_fintype_card, natCard_signNormKernel_succ]
  rw [unitaryTamagawa_succ, hcard, Nat.cast_pow, Nat.cast_ofNat]
  conv_lhs => rw [(Nat.sub_add_cancel hn).symm, pow_succ]
  have h2ne : (2 : ℚ) ≠ 0 := by norm_num
  field_simp [h2ne, pow_ne_zero (n - 1) h2ne]
/-- **Kottwitz-Sign Rescaling Invariance of Tamagawa-Weighted Global Stabilization**. -/
theorem tamagawa_weighted_global_stabilization_kottwitzRescale
    {V A : Type*} [Fintype V] [DecidableEq V] [CommGroup A] [Fintype A] [DecidableEq A]
    (n : ℕ) (e : V → ℤˣ) (he : ∏ v : V, e v = 1) (O : V → A → ℂ) :
    (((unitaryTamagawa n : ℚ) / (Fintype.card A : ℚ) : ℚ) : ℂ) *
        ∑ κ ∈ kottwitzDualFinset A,
          ∏ v : V, kappaOrbitSum id (fun a ↦ kottwitzRescale (e v) (O v a)) κ =
      ((unitaryTamagawa n : ℚ) : ℂ) *
        ∑ s ∈ Finset.univ.filter (fun s : V → A ↦ globalKottwitzObs Finset.univ s = 1),
          ∏ v : V, O v (s v) := by rw [Rat.cast_div, Rat.cast_natCast, div_eq_mul_inv, mul_assoc,
    global_stabilization_kottwitzRescale e he O]
/-- **Unnormalized Weyl–Harish-Chandra Jacobian Volume** $V_{\mathrm{Weyl}}(n) =
I_n(|D_n|^2)$ on the maximal torus of $\mathrm{U}(n)$. -/
@[expose] def weylJacobianVolume (n : ℕ) : ℂ :=
  torusIntegral (fun θ ↦ (weylIntegrationWeight n θ : ℂ))
/-- **Bridge to `weylVolume_normalization`**: $V_{\mathrm{Weyl}}(n) = n! = |W(\mathrm{U}(n))|$. -/
theorem weylJacobianVolume_eq_factorial (n : ℕ) :
    weylJacobianVolume n = (Nat.factorial n : ℂ) := by
  have hne : ((Nat.factorial n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  have hmul := congrArg (((Nat.factorial n : ℝ) : ℂ) * ·) (weylVolume_normalization n)
  rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul, mul_one, Complex.ofReal_natCast] at hmul
  exact hmul
/-- **Weyl Volume Ratio / Adams–Johnson Packet-Size Compatibility**:
$V_{\mathrm{Weyl}}(\sum_a m_a) / \prod_a V_{\mathrm{Weyl}}(m_a) = |\Pi_{\mathrm{AJ}}(m)|$. -/
theorem weylJacobianVolume_div_prod_eq_adamsJohnsonPacketSize {r : ℕ} (m : Fin r → ℕ) :
    weylJacobianVolume (∑ a : Fin r, m a) / (∏ a : Fin r, weylJacobianVolume (m a)) =
      (adamsJohnsonPacketSize m : ℂ) := by
  simp_rw [weylJacobianVolume_eq_factorial]
  have hden : (∏ a : Fin r, ((m a).factorial : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun a _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_pos (m a)).ne'
  rw [div_eq_iff hden, ← Nat.cast_prod, ← Nat.cast_mul, adamsJohnsonPacketSize_mul_prod_factorial]
/-- 2-block transfer $L^2$-norm, Weyl volume ratio, and Adams–Johnson packet-size bridge. -/
theorem weylProductInner_transfer_eq_weylVolume_and_packetSize (n₁ n₂ : ℕ)
    (d : TauCeti.DominantWeight (n₁ + n₂)) :
    weylProductInner (endoscopicCharacterTransfer d) (endoscopicCharacterTransfer d) =
        weylJacobianVolume (n₁ + n₂) / (weylJacobianVolume n₁ * weylJacobianVolume n₂) ∧
      weylProductInner (endoscopicCharacterTransfer d) (endoscopicCharacterTransfer d) =
        (adamsJohnsonPacketSize ![n₁, n₂] : ℂ) := by
  have hcard : adamsJohnsonPacketSize ![n₁, n₂] = (n₁ + n₂).choose n₁ := by
    have h1 := adamsJohnsonPacketSize_mul_prod_factorial ![n₁, n₂]
    rw [Fin.prod_univ_two, Fin.sum_univ_two] at h1; dsimp at h1
    have hch := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right n₁ n₂)
    rw [Nat.add_sub_cancel_left] at hch
    exact Nat.eq_of_mul_eq_mul_right (mul_pos (Nat.factorial_pos n₁) (Nat.factorial_pos n₂))
      (h1.trans (by linarith))
  have hvol := weylJacobianVolume_div_prod_eq_adamsJohnsonPacketSize ![n₁, n₂]
  rw [Fin.sum_univ_two, Fin.prod_univ_two] at hvol
  rw [weylProductInner_endoscopicCharacterTransfer_self, ← hcard]; exact ⟨hvol.symm, rfl⟩
/-- **Stabilized Packet Weight** $\iota(\mathrm{U}(N), H_m) \cdot |\Pi_{\mathrm{AJ}}(m)|$. -/
@[expose] def stabilizedPacketWeight {r : ℕ} (m : Fin r → ℕ) : ℚ :=
  multiBlockEndoscopicIota m * (adamsJohnsonPacketSize m : ℚ)
/-- Exact clearing-of-denominators identity for `stabilizedPacketWeight m`. -/
theorem stabilizedPacketWeight_mul_denom {r : ℕ} (m : Fin r → ℕ) :
    stabilizedPacketWeight m *
        (multiUnitaryTamagawa m * (Nat.card (multiBlockSymGroup m) : ℚ) *
          ∏ a : Fin r, ((m a).factorial : ℚ)) =
      unitaryTamagawa (∑ a : Fin r, m a) * (((∑ a : Fin r, m a).factorial : ℕ) : ℚ) := by
  unfold stabilizedPacketWeight multiBlockEndoscopicIota kottwitzLabesseIota
  have hne : multiUnitaryTamagawa m * (Nat.card (multiBlockSymGroup m) : ℚ) ≠ 0 :=
    mul_ne_zero (multiUnitaryTamagawa_ne_zero m)
      (Nat.cast_ne_zero.mpr (natCard_multiBlockSymGroup_pos m).ne')
  have hfac : ((adamsJohnsonPacketSize m : ℚ) * ∏ a : Fin r, ((m a).factorial : ℚ)) =
      (((∑ a : Fin r, m a).factorial : ℕ) : ℚ) := by
    exact_mod_cast adamsJohnsonPacketSize_mul_prod_factorial m
  rw [show unitaryTamagawa (∑ a, m a) *
      (multiUnitaryTamagawa m * (Nat.card (multiBlockSymGroup m) : ℚ))⁻¹ *
      (adamsJohnsonPacketSize m : ℚ) *
      (multiUnitaryTamagawa m * (Nat.card (multiBlockSymGroup m) : ℚ) *
        ∏ a : Fin r, ((m a).factorial : ℚ)) =
      unitaryTamagawa (∑ a, m a) *
        (((multiUnitaryTamagawa m * (Nat.card (multiBlockSymGroup m) : ℚ))⁻¹ *
          (multiUnitaryTamagawa m * (Nat.card (multiBlockSymGroup m) : ℚ))) *
        ((adamsJohnsonPacketSize m : ℚ) * ∏ a : Fin r, ((m a).factorial : ℚ))) by ring,
    inv_mul_cancel₀ hne, one_mul, hfac]
theorem unitaryEndoscopicIota_pos (n₁ n₂ : ℕ) : 0 < unitaryEndoscopicIota n₁ n₂ :=
  mul_pos (unitaryTamagawa_pos _) (inv_pos.mpr (mul_pos
    (mul_pos (unitaryTamagawa_pos _) (unitaryTamagawa_pos _))
    (Nat.cast_pos.mpr (unitaryEndoscopicOutCard_pos n₁ n₂))))
theorem twistedEndoscopicIota_pos (n₁ n₂ : ℕ) : 0 < twistedEndoscopicIota n₁ n₂ :=
  mul_pos zero_lt_one (inv_pos.mpr (mul_pos
    (mul_pos (unitaryTamagawa_pos _) (unitaryTamagawa_pos _)) (by norm_num)))
theorem multiBlockEndoscopicIota_pos {r : ℕ} (m : Fin r → ℕ) : 0 < multiBlockEndoscopicIota m :=
  mul_pos (unitaryTamagawa_pos _) (inv_pos.mpr (mul_pos (multiUnitaryTamagawa_pos m)
    (Nat.cast_pos.mpr (natCard_multiBlockSymGroup_pos m))))
theorem stabilizedPacketWeight_pos {r : ℕ} (m : Fin r → ℕ) : 0 < stabilizedPacketWeight m :=
  mul_pos (multiBlockEndoscopicIota_pos m) (Nat.cast_pos.mpr (adamsJohnsonPacketSize_pos m))
/-- **Sharp Rational Bounds on 2-Block Stabilization Coefficients**:
$1/4 \le \iota(\mathrm{U}(n_1 + n_2), \mathrm{U}(n_1) \times \mathrm{U}(n_2)) \le 1$, and
$\iota \le 1/2$ for every proper split ($n_1, n_2 \ge 1$). -/
theorem unitaryEndoscopicIota_bounds (n₁ n₂ : ℕ) :
    (1 / 4 : ℚ) ≤ unitaryEndoscopicIota n₁ n₂ ∧ unitaryEndoscopicIota n₁ n₂ ≤ 1 ∧
      (0 < n₁ → 0 < n₂ → unitaryEndoscopicIota n₁ n₂ ≤ 1 / 2) := by
  rcases eq_or_ne n₁ 0 with rfl | h₁0
  · rw [unitaryEndoscopicIota_principal_left]; exact ⟨by norm_num, le_rfl, fun h _ ↦ by omega⟩
  · rcases eq_or_ne n₂ 0 with rfl | h₂0
    · rw [unitaryEndoscopicIota_principal]; exact ⟨by norm_num, le_rfl, fun _ h ↦ by omega⟩
    · rcases eq_or_ne n₁ n₂ with rfl | hne
      · rw [unitaryEndoscopicIota_eq_self (Nat.pos_of_ne_zero h₁0)]
        exact ⟨le_rfl, by norm_num, fun _ _ ↦ by norm_num⟩
      · rw [unitaryEndoscopicIota_ne (Nat.pos_of_ne_zero h₁0) (Nat.pos_of_ne_zero h₂0) hne]
        exact ⟨by norm_num, by norm_num, fun _ _ ↦ le_rfl⟩
/-- **Sharp Upper Bound on Multi-Block Stabilization Coefficients**:
$\iota(\mathrm{U}(N), H_m) \le 2^{-(k_+ - 1)} \le 1$ when $k_+ \ge 1$, and $\iota \le 1$ always. -/
theorem multiBlockEndoscopicIota_le_bounds {r : ℕ} (m : Fin r → ℕ) :
    multiBlockEndoscopicIota m ≤ 1 ∧
      (0 < (Finset.univ.filter (fun a : Fin r ↦ 0 < m a)).card →
        multiBlockEndoscopicIota m ≤
          ((2 : ℚ) ^ ((Finset.univ.filter (fun a : Fin r ↦ 0 < m a)).card - 1))⁻¹) := by
  have hpos_bound : 0 < (Finset.univ.filter (fun a : Fin r ↦ 0 < m a)).card →
      multiBlockEndoscopicIota m ≤
        ((2 : ℚ) ^ ((Finset.univ.filter (fun a : Fin r ↦ 0 < m a)).card - 1))⁻¹ := fun hk ↦ by
    rw [multiBlockEndoscopicIota_eq_closed_form m hk]
    have hfac : (1 : ℚ) ≤
        ((∏ s ∈ positiveBlockSizes m, (blockSizeMult m s).factorial : ℕ) : ℚ) := by
      exact_mod_cast Finset.prod_pos fun s _ ↦ Nat.factorial_pos (blockSizeMult m s)
    exact inv_anti₀ (by positivity) (le_mul_of_one_le_right (by positivity) hfac)
  refine ⟨?_, hpos_bound⟩
  rcases Nat.eq_zero_or_pos (Finset.univ.filter (fun a : Fin r ↦ 0 < m a)).card with hk0 | hkpos
  · have hm0 : ∀ a : Fin r, m a = 0 := fun a ↦ by
      by_contra hne
      have hgt : 0 < (Finset.univ.filter (fun x : Fin r ↦ 0 < m x)).card :=
        Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, Nat.pos_of_ne_zero hne⟩⟩
      omega
    have hps : positiveBlockSizes m = ∅ := by
      ext s; simp only [positiveBlockSizes, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.notMem_empty, iff_false, not_exists, not_and]
      exact fun a ha ↦ absurd (hm0 a) ha.ne'
    unfold multiBlockEndoscopicIota kottwitzLabesseIota
    rw [Finset.sum_eq_zero (fun a _ ↦ hm0 a), unitaryTamagawa_zero,
      multiUnitaryTamagawa_eq_two_pow_card_pos, hk0, pow_zero, natCard_multiBlockSymGroup,
      hps, Finset.prod_empty]; norm_num
  · exact (hpos_bound hkpos).trans (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))
/-- **Sum of Unordered Proper Stabilization Coefficients**:
$\sum_{q \in \mathrm{UnorderedProperSplit}\,n} \iota(\mathrm{U}(n), H_q) = \max(n - 1, 0)/4$. -/
theorem sum_unitaryEndoscopicIota_unordered (n : ℕ) :
    ∑ q : UnorderedProperSplit n, unitaryEndoscopicIota q.1.1 q.1.2 = ((n - 1 : ℕ) : ℚ) / 4 := by
  have h1 := sum_properEndoscopicSplit_twistedIota_eq_unordered (R := ℚ) n (fun _ _ ↦ (1 : ℚ))
    (fun _ _ ↦ rfl)
  simp only [smul_eq_mul, mul_one] at h1; rw [← h1]
  have hval : ∀ p : ProperEndoscopicSplit n, twistedEndoscopicIota p.1.1 p.1.2 = 1 / 4 :=
    fun p ↦ twistedEndoscopicIota_proper p.2.1 p.2.2.1
  simp_rw [hval, Finset.sum_const, Finset.card_univ, card_properEndoscopicSplit, nsmul_eq_mul]; ring
/-- **Total Stabilization Weight Conservation**: for $n \ge 1$, both the standard unitary total
weight and the twisted $(\mathrm{GL}_n, \theta)$ total weight equal $(n + 3) / 4$. -/
theorem total_stabilization_weight_conservation {n : ℕ} (hn : 1 ≤ n) :
    (unitaryEndoscopicIota n 0 +
        ∑ q : UnorderedProperSplit n, unitaryEndoscopicIota q.1.1 q.1.2 =
          ((n + 3 : ℕ) : ℚ) / 4) ∧
      (∑ k ∈ Finset.range (n + 1), twistedEndoscopicIota k (n - k) = ((n + 3 : ℕ) : ℚ) / 4) := by
  have hstd : unitaryEndoscopicIota n 0 +
      ∑ q : UnorderedProperSplit n, unitaryEndoscopicIota q.1.1 q.1.2 = ((n + 3 : ℕ) : ℚ) / 4 := by
    rw [unitaryEndoscopicIota_principal, sum_unitaryEndoscopicIota_unordered,
      Nat.cast_sub hn, Nat.cast_one, Nat.cast_add]; push_cast; ring
  refine ⟨hstd, ?_⟩
  rw [Finset.sum_range_succ, Nat.sub_self, twistedEndoscopicIota_principal_right hn]
  conv_lhs => rw [show n = (n - 1) + 1 by omega]
  rw [Finset.sum_range_succ']; simp only [Nat.sub_zero]
  rw [twistedEndoscopicIota_principal_left (by omega : 0 < n - 1 + 1)]
  have hmid : ∑ k ∈ Finset.range (n - 1),
      twistedEndoscopicIota (k + 1) (n - 1 + 1 - (k + 1)) = ((n - 1 : ℕ) : ℚ) / 4 := by
    rw [Finset.sum_congr rfl (fun k hk ↦
        twistedEndoscopicIota_proper (Nat.succ_pos k) (by have := Finset.mem_range.mp hk; omega)),
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  rw [hmid, Nat.cast_sub hn]; push_cast; ring
end StabilizedTraceWeightsAndWeylVolumes

/-! ### 5. Low-Rank Explicit Computations ($n = 1, 2, 3, 4$) and Sharpness Counterexamples -/

section LowRankComputationsAndSharpness
/-- **Low-Rank Unitary Tamagawa Numbers ($n = 0, 1, 2, 3, 4$)**. -/
theorem lowRank_tamagawa_values :
    unitaryTamagawa 0 = 1 ∧ unitaryTamagawa 1 = 2 ∧ unitaryTamagawa 2 = 2 ∧
      unitaryTamagawa 3 = 2 ∧ unitaryTamagawa 4 = 2 ∧ specialUnitaryTamagawa 2 = 1 ∧
      multiUnitaryTamagawa ![1, 1] = 4 ∧ multiUnitaryTamagawa ![2, 1] = 4 ∧
      multiUnitaryTamagawa ![3, 1] = 4 ∧ multiUnitaryTamagawa ![2, 2] = 4 ∧
      multiUnitaryTamagawa ![2, 1, 1] = 8 := by
  refine ⟨by simp, by simp [unitaryTamagawa], by simp [unitaryTamagawa],
    by simp [unitaryTamagawa], by simp [unitaryTamagawa], rfl,
    by simp [unitaryTamagawa]; norm_num, by simp [unitaryTamagawa]; norm_num,
    by simp [unitaryTamagawa]; norm_num, by simp [unitaryTamagawa]; norm_num, ?_⟩
  rw [multiUnitaryTamagawa_of_forall_pos (fun a ↦ by fin_cases a <;> norm_num)]; norm_num
/-- Low-rank Kottwitz–Labesse stabilization coefficients ($n = 1, 2, 3, 4$). -/
theorem lowRank_unitaryEndoscopicIota_values :
    unitaryEndoscopicIota 1 0 = 1 ∧ unitaryEndoscopicIota 2 0 = 1 ∧
      unitaryEndoscopicIota 1 1 = 1 / 4 ∧ unitaryEndoscopicIota 2 1 = 1 / 2 ∧
      unitaryEndoscopicIota 3 1 = 1 / 2 ∧ unitaryEndoscopicIota 2 2 = 1 / 4 :=
  ⟨unitaryEndoscopicIota_principal 1, unitaryEndoscopicIota_principal 2,
    unitaryEndoscopicIota_eq_self (by norm_num),
    unitaryEndoscopicIota_ne (by norm_num) (by norm_num) (by norm_num),
    unitaryEndoscopicIota_ne (by norm_num) (by norm_num) (by norm_num),
    unitaryEndoscopicIota_eq_self (by norm_num)⟩
/-- **Low-Rank Multi-Block Stabilization Coefficients and Packet Weights** on $(1,1,1)$,
$(2,1,1)$, and $(1,1,1,1)$. -/
theorem lowRank_multiBlock_iota_and_packetWeight :
    (multiBlockEndoscopicIota ![1, 1, 1] = 1 / 24 ∧ adamsJohnsonPacketSize ![1, 1, 1] = 6 ∧
        stabilizedPacketWeight ![1, 1, 1] = 1 / 4) ∧
      (multiBlockEndoscopicIota ![2, 1, 1] = 1 / 8 ∧ adamsJohnsonPacketSize ![2, 1, 1] = 12 ∧
        stabilizedPacketWeight ![2, 1, 1] = 3 / 2) ∧
      (multiBlockEndoscopicIota ![1, 1, 1, 1] = 1 / 192 ∧
        adamsJohnsonPacketSize ![1, 1, 1, 1] = 24 ∧
        stabilizedPacketWeight ![1, 1, 1, 1] = 1 / 8) := by
  have h111_i : multiBlockEndoscopicIota ![1, 1, 1] = 1 / 24 := by
    rw [show (![1, 1, 1] : Fin 3 → ℕ) = fun _ ↦ 1 from funext fun a ↦ by fin_cases a <;> rfl,
      multiBlockEndoscopicIota_const_pos (by norm_num) (by norm_num)]; norm_num [Nat.factorial]
  have h1111_i : multiBlockEndoscopicIota ![1, 1, 1, 1] = 1 / 192 := by
    rw [show (![1, 1, 1, 1] : Fin 4 → ℕ) = fun _ ↦ 1 from funext fun a ↦ by fin_cases a <;> rfl,
      multiBlockEndoscopicIota_const_pos (by norm_num) (by norm_num)]; norm_num [Nat.factorial]
  have h111_p : adamsJohnsonPacketSize ![1, 1, 1] = 6 := by
    have h := adamsJohnsonPacketSize_mul_prod_factorial ![1, 1, 1]
    rw [Fin.sum_univ_three, Fin.prod_univ_three] at h; norm_num [Nat.factorial] at h; exact h
  have h1111_p : adamsJohnsonPacketSize ![1, 1, 1, 1] = 24 := by
    have h := adamsJohnsonPacketSize_mul_prod_factorial ![1, 1, 1, 1]
    rw [Fin.sum_univ_four, Fin.prod_univ_four] at h; norm_num [Nat.factorial] at h; exact h
  have h211_p : adamsJohnsonPacketSize ![2, 1, 1] = 12 := by
    have h := adamsJohnsonPacketSize_mul_prod_factorial ![2, 1, 1]
    rw [Fin.sum_univ_three, Fin.prod_univ_three] at h; norm_num [Nat.factorial] at h; omega
  have h211_i : multiBlockEndoscopicIota ![2, 1, 1] = 1 / 8 := by
    have hf : Finset.univ.filter (fun a : Fin 3 ↦ 0 < (![2, 1, 1] : Fin 3 → ℕ) a) = Finset.univ :=
      Finset.filter_true_of_mem fun a _ ↦ by fin_cases a <;> norm_num
    have hps : positiveBlockSizes ![2, 1, 1] = {2, 1} := by
      ext k; simp only [positiveBlockSizes, hf, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨a, ha⟩ ↦ by fin_cases a <;> simp [ha.symm],
        fun hk ↦ hk.elim (fun h ↦ ⟨0, h.symm⟩) (fun h ↦ ⟨1, h.symm⟩)⟩
    rw [multiBlockEndoscopicIota_eq_closed_form _ (by rw [hf]; simp), hf, hps,
      Finset.prod_pair (by norm_num : (2 : ℕ) ≠ 1), blockSizeMult, blockSizeMult,
      show Finset.univ.filter (fun a : Fin 3 ↦ (![2, 1, 1] : Fin 3 → ℕ) a = 2) = {0} by
        ext a; fin_cases a <;> simp,
      show Finset.univ.filter (fun a : Fin 3 ↦ (![2, 1, 1] : Fin 3 → ℕ) a = 1) = {1, 2} by
        ext a; fin_cases a <;> simp,
      Finset.card_singleton, Finset.card_pair (by omega : (1 : Fin 3) ≠ 2)]
    norm_num [Nat.factorial]
  exact ⟨⟨h111_i, h111_p, by rw [stabilizedPacketWeight, h111_i, h111_p]; norm_num⟩,
    ⟨h211_i, h211_p, by rw [stabilizedPacketWeight, h211_i, h211_p]; norm_num⟩,
    ⟨h1111_i, h1111_p, by rw [stabilizedPacketWeight, h1111_i, h1111_p]; norm_num⟩⟩
/-- Concrete class-number-$2$ orbifold mass with stabilizers of orders $2$ and $6$:
$M = 1/2 + 1/6 = 2/3$. -/
theorem orbifoldMass_classTwo_two_six : orbifoldMass ![2, 6] = 2 / 3 := by
  rw [orbifoldMass, Fin.sum_univ_two]; norm_num
/-- Point stabilizer $\mathrm{Stab}_{S_4}(3) \simeq S_3$ of order $6$ in $S_4$. -/
@[expose] def s4PointStab : Subgroup (Equiv.Perm (Fin 4)) where
  carrier := {σ | σ 3 = 3}
  one_mem' := rfl
  mul_mem' {a b} ha hb := by change a (b 3) = 3; rw [hb, ha]
  inv_mem' {a} ha := by
    have h := congrArg (fun x ↦ a⁻¹ x) ha; rw [perm_inv_apply] at h; exact h.symm
/-- Exact $S_4$ double-coset realization: class number $2$, stabilizers $6$ and $2$, mass $2/3$,
$[K : \{1\}] = 6$, and $M(\Gamma, \{1\}) = 4$. -/
theorem s4_classTwo_stabilizers_six_two_mass_two_thirds :
    ∃ (inst : Fintype (DoubleCosetQuotient s4PointStab s4PointStab))
      (instBot : Fintype (DoubleCosetQuotient s4PointStab ⊥)),
      @Fintype.card _ inst = 2 ∧
        DoubleCosetQuotient.mk s4PointStab s4PointStab 1 ≠
          DoubleCosetQuotient.mk s4PointStab s4PointStab (Equiv.swap 0 3) ∧
        doubleCosetStabilizerCard s4PointStab s4PointStab
          (DoubleCosetQuotient.mk s4PointStab s4PointStab 1) = 6 ∧
        doubleCosetStabilizerCard s4PointStab s4PointStab
          (DoubleCosetQuotient.mk s4PointStab s4PointStab (Equiv.swap 0 3)) = 2 ∧
        @doubleCosetMassRat _ _ s4PointStab s4PointStab inst = 2 / 3 ∧
        @doubleCosetMassRat _ _ s4PointStab ⊥ instBot = 4 ∧
        (⊥ : Subgroup (Equiv.Perm (Fin 4))).relIndex s4PointStab = 6 := by classical
  let inst : Fintype (DoubleCosetQuotient s4PointStab s4PointStab) := Fintype.ofFinite _
  let instBot : Fintype (DoubleCosetQuotient s4PointStab ⊥) := Fintype.ofFinite _
  let x₀ := DoubleCosetQuotient.mk s4PointStab s4PointStab (1 : Equiv.Perm (Fin 4))
  let x₁ := DoubleCosetQuotient.mk s4PointStab s4PointStab (Equiv.swap (0 : Fin 4) 3)
  have hx_ne : x₀ ≠ x₁ := fun h ↦ by
    obtain ⟨γ, hγ, k, hk, hrel⟩ := (doubleCoset_mk_eq_iff s4PointStab s4PointStab 1 _).mp h
    have h3 := congrArg (fun p : Equiv.Perm (Fin 4) ↦ p 3) hrel
    simp only [mul_one, Equiv.Perm.mul_apply, show k 3 = 3 from hk, show γ 3 = 3 from hγ,
      Equiv.swap_apply_right] at h3; exact absurd h3 (by omega)
  have hcases : ∀ x : DoubleCosetQuotient s4PointStab s4PointStab, x = x₀ ∨ x = x₁ := fun x ↦ by
    obtain ⟨σ, rfl⟩ := doubleCoset_mk_surjective s4PointStab s4PointStab x
    by_cases h3 : σ 3 = 3
    · exact Or.inl ((doubleCoset_mk_eq_iff _ _ _ _).mpr
        ⟨σ⁻¹, s4PointStab.inv_mem h3, 1, s4PointStab.one_mem, by simp⟩)
    · let γ : Equiv.Perm (Fin 4) := Equiv.swap (0 : Fin 4) (σ 3)
      have hγ : γ ∈ s4PointStab := Equiv.swap_apply_of_ne_of_ne (by omega) (Ne.symm h3)
      let k : Equiv.Perm (Fin 4) := (γ * σ)⁻¹ * Equiv.swap (0 : Fin 4) 3
      have hk : k ∈ s4PointStab := by
        change σ⁻¹ (γ⁻¹ (Equiv.swap (0 : Fin 4) 3 3)) = 3
        rw [Equiv.swap_apply_right, inv_eq_of_mul_eq_one_right (Equiv.swap_mul_self _ _),
          Equiv.swap_apply_left, perm_inv_apply]
      exact Or.inr ((doubleCoset_mk_eq_iff _ _ _ _).mpr ⟨γ, hγ, k, hk, by dsimp only [k]; group⟩)
  have huniv : @Finset.univ _ inst = {x₀, x₁} := by ext x; simp [hcases x]
  have hcard : @Fintype.card _ inst = 2 := by
    change (@Finset.univ _ inst).card = 2; rw [huniv, Finset.card_pair hx_ne]
  have hcardK : Nat.card s4PointStab = 6 := by
    have horb : MulAction.orbit (Equiv.Perm (Fin 4)) (3 : Fin 4) = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun i ↦ ⟨Equiv.swap i 3, Equiv.swap_apply_right i 3⟩
    have hst : s4PointStab = MulAction.stabilizer (Equiv.Perm (Fin 4)) (3 : Fin 4) := rfl
    have hmul :=
      MulAction.card_orbit_mul_card_stabilizer_eq_card_group (Equiv.Perm (Fin 4)) (3 : Fin 4)
    have hco : Fintype.card (MulAction.orbit (Equiv.Perm (Fin 4)) (3 : Fin 4)) = 4 := by
      rw [← Nat.card_eq_fintype_card, horb, Nat.card_congr (Equiv.Set.univ (Fin 4)),
        Nat.card_eq_fintype_card, Fintype.card_fin]
    rw [hco, Fintype.card_perm, Fintype.card_fin, show (4 : ℕ).factorial = 24 from rfl] at hmul
    rw [hst, Nat.card_eq_fintype_card]; omega
  have hstab0 : doubleCosetStabilizerCard s4PointStab s4PointStab x₀ = 6 := by
    rw [doubleCosetStabilizerCard_mk, doubleCosetStabilizer_one, inf_idem, hcardK]
  have hstab1 : doubleCosetStabilizerCard s4PointStab s4PointStab x₁ = 2 := by
    rw [doubleCosetStabilizerCard_mk]
    have hsw : (Equiv.swap (0 : Fin 4) 3)⁻¹ = Equiv.swap 0 3 :=
      inv_eq_of_mul_eq_one_right (Equiv.swap_mul_self _ _)
    let e2 : doubleCosetStabilizer s4PointStab s4PointStab (Equiv.swap (0 : Fin 4) 3) ≃ Bool :=
      { toFun := fun γ ↦ γ.1 1 = 1
        invFun := fun b ↦
          if b then 1
          else ⟨Equiv.swap (1 : Fin 4) 2, (mem_doubleCosetStabilizer_iff _ _ _ _).mpr
            ⟨Equiv.swap_apply_of_ne_of_ne (by omega) (by omega), by
              change (((Equiv.swap (0 : Fin 4) 3)⁻¹ * Equiv.swap 1 2 *
                Equiv.swap 0 3 : Equiv.Perm (Fin 4)) 3) = 3
              rw [hsw]; simp [Equiv.swap_apply_def]⟩⟩
        left_inv := fun γ ↦ Subtype.ext <| Equiv.ext fun i ↦ by
          obtain ⟨hγ3, hγ0⟩ := (mem_doubleCosetStabilizer_iff _ _ _ _).mp γ.2
          have hγ3' : γ.1 3 = 3 := hγ3
          have hγ0' : γ.1 0 = 0 := by
            change (((Equiv.swap (0 : Fin 4) 3)⁻¹ * γ.1 *
              Equiv.swap 0 3 : Equiv.Perm (Fin 4)) 3) = 3 at hγ0
            rw [hsw] at hγ0
            have hs : Equiv.swap (0 : Fin 4) 3 (γ.1 0) = 3 := by
              simpa [Equiv.swap_apply_right] using hγ0
            simpa [Equiv.swap_apply_right] using congrArg (Equiv.swap (0 : Fin 4) 3) hs
          have hmid : ∀ a : Fin 4, a ≠ 0 → a ≠ 3 → γ.1 a = 1 ∨ γ.1 a = 2 := fun a ha0 ha3 ↦ by
            have h0 : (γ.1 a).1 ≠ 0 := fun h ↦ ha0 (γ.1.injective ((Fin.ext h).trans hγ0'.symm))
            have h3 : (γ.1 a).1 ≠ 3 := fun h ↦ ha3 (γ.1.injective ((Fin.ext h).trans hγ3'.symm))
            have hlt := (γ.1 a).2
            exact (by omega : (γ.1 a).1 = 1 ∨ (γ.1 a).1 = 2).imp Fin.ext Fin.ext
          rcases hmid 1 (by omega) (by omega) with h1 | h1
          · have h2 : γ.1 2 = 2 := (hmid 2 (by omega) (by omega)).resolve_left fun h ↦ by
              have := γ.1.injective (h.trans h1.symm); omega
            simp only [h1, decide_true, ↓reduceIte, OneMemClass.coe_one, Equiv.Perm.one_apply]
            fin_cases i <;> simp [hγ0', h1, h2, hγ3']
          · have h2 : γ.1 2 = 1 := (hmid 2 (by omega) (by omega)).resolve_right fun h ↦ by
              have := γ.1.injective (h.trans h1.symm); omega
            simp only [show γ.1 1 ≠ 1 by rw [h1]; omega, decide_false, Bool.false_eq_true,
              ↓reduceIte]
            fin_cases i <;> simp [hγ0', h1, h2, hγ3', Equiv.swap_apply_def]
        right_inv := fun b ↦ by cases b <;> simp }
    rw [Nat.card_congr e2, Nat.card_eq_fintype_card, Fintype.card_bool]
  have hmass : @doubleCosetMassRat _ _ s4PointStab s4PointStab inst = 2 / 3 := by
    unfold doubleCosetMassRat orbifoldMass
    rw [huniv, Finset.sum_pair hx_ne, hstab0, hstab1]; norm_num
  have hidx : (⊥ : Subgroup (Equiv.Perm (Fin 4))).relIndex s4PointStab = 6 := by
    change ((⊥ : Subgroup (Equiv.Perm (Fin 4))).subgroupOf s4PointStab).index = 6
    rw [show (⊥ : Subgroup (Equiv.Perm (Fin 4))).subgroupOf s4PointStab = ⊥ from by ext k; simp,
      Subgroup.index_bot, hcardK]
  have hmass_bot : @doubleCosetMassRat _ _ s4PointStab ⊥ instBot = 4 := by
    rw [@doubleCosetMassRat_level_index _ _ s4PointStab ⊥ s4PointStab bot_le
      (by rw [hidx]; omega) inst instBot (fun _ ↦ inferInstance), hidx, hmass]; norm_num
  exact ⟨inst, instBot, hcard, hx_ne, hstab0, hstab1, hmass, hmass_bot, hidx⟩
/-- **Concrete Bridge to `DefiniteClassNumber`'s $S_3$ Quotient**:
$M(\Gamma_{S_3}, K_{S_3}) = 3/2$ and $M(\Gamma_{S_3}, \{1\}) = 3$. -/
theorem s3_doubleCosetMassRat_values :
    ∃ (inst : Fintype (DoubleCosetQuotient s3Gamma s3Level))
      (instBot : Fintype (DoubleCosetQuotient s3Gamma ⊥)),
      @doubleCosetMassRat _ _ s3Gamma s3Level inst = 3 / 2 ∧
        @doubleCosetMassRat _ _ s3Gamma ⊥ instBot = 3 := by
  classical
  obtain ⟨i, iB, hcard, hne, hs0, hs1, _, _, hidx⟩ := s3_doubleCoset_classNumber_stabilizers_mass
  have huniv : @Finset.univ _ i = {DoubleCosetQuotient.mk s3Gamma s3Level 1,
      DoubleCosetQuotient.mk s3Gamma s3Level (Equiv.swap 0 2)} :=
    (Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      (by rw [Finset.card_pair hne, Finset.card_univ, hcard])).symm
  have hm : @doubleCosetMassRat _ _ s3Gamma s3Level i = 3 / 2 := by
    unfold doubleCosetMassRat orbifoldMass
    rw [huniv, Finset.sum_pair hne, hs0, hs1]; norm_num
  refine ⟨i, iB, hm, ?_⟩
  rw [@doubleCosetMassRat_level_index _ _ s3Gamma ⊥ s3Level bot_le (by rw [hidx]; omega)
    i iB (fun _ ↦ inferInstance), hidx, hm]; norm_num
/-- **Sharpness 1**: dropping $n_1 \neq n_2$ breaks $\iota = 1/2$ at $n_1 = n_2 = 1$, where
$|\mathrm{Out}| = 2$ forces $\iota(\mathrm{U}(2), \mathrm{U}(1) \times \mathrm{U}(1)) = 1/4$. -/
theorem sharpness_equal_rank_breaks_half_iota :
    unitaryEndoscopicOutCard 1 1 = 2 ∧ unitaryEndoscopicIota 1 1 = 1 / 4 ∧
      unitaryEndoscopicIota 1 1 ≠ 1 / 2 := by
  have h1 := unitaryEndoscopicOutCard_of_eq_pos (m := 1) (by norm_num)
  have h2 := unitaryEndoscopicIota_eq_self (m := 1) (by norm_num)
  exact ⟨h1, h2, by rw [h2]; norm_num⟩
/-- **Sharpness 2**: dropping $n \ge 1$ breaks $\tau(\mathrm{U}(n)) = 2$ at $n = 0$, where
$\tau(\mathrm{U}(0)) = 1$ and $\tau(\mathrm{U}(2) \times \mathrm{U}(0)) = 2 \neq 4$. -/
theorem sharpness_rank_zero_breaks_tamagawa_two :
    unitaryTamagawa 0 = 1 ∧ unitaryTamagawa 0 ≠ 2 ∧
      multiUnitaryTamagawa ![2, 0] = 2 ∧ multiUnitaryTamagawa ![2, 0] ≠ 4 := by
  have h20 : multiUnitaryTamagawa ![2, 0] = 2 := by
    rw [multiUnitaryTamagawa_fin2, unitaryTamagawa_of_pos (by norm_num), unitaryTamagawa_zero]
    norm_num
  exact ⟨unitaryTamagawa_zero, by simp [unitaryTamagawa], h20, by rw [h20]; norm_num⟩
/-- **Sharpness 3**: dropping uniform fiber index $\sum_{y \mapsto x} m_y = d$ breaks
level-change scaling: non-uniform fiber indices $(2, 3)$ over stabilizers $(6, 6)$ give
$M(X) = 1/3$ and $M(X') = 5/6 \notin \{2 M(X), 3 M(X)\}$. -/
theorem sharpness_nonuniform_fiber_breaks_level_scaling :
    ∃ (stab stab' m : Fin 2 → ℕ),
      (∀ x, 0 < stab x) ∧ (∀ y, 0 < stab' y) ∧ (∀ y, m y * stab' y = stab y) ∧
      orbifoldMass stab = 1 / 3 ∧ orbifoldMass stab' = 5 / 6 ∧
      orbifoldMass stab' ≠ (m 0 : ℚ) * orbifoldMass stab ∧
      orbifoldMass stab' ≠ (m 1 : ℚ) * orbifoldMass stab := by
  refine ⟨![6, 6], ![3, 2], ![2, 3], fun x ↦ by fin_cases x <;> norm_num,
    fun y ↦ by fin_cases y <;> norm_num, fun y ↦ by fin_cases y <;> norm_num, ?_, ?_, ?_, ?_⟩ <;>
    (unfold orbifoldMass; rw [Fin.sum_univ_two]; norm_num)
/-- **Sharpness 4**: dropping $|\ker^1| = 1$ alters the Ono–Kottwitz Tamagawa number from $2$ to
$1$ under a non-injective localization $\mathbb{Z}^\times \to \{1\}$. -/
theorem sharpness_nontrivial_ker1_alters_tamagawa :
    let locTriv : ℤˣ →* PUnit.{1} := 1
    galoisFixedTamagawa unitaryDualCenterAction (MonoidHom.id PUnit.{1}) = 2 ∧
      galoisFixedTamagawa unitaryDualCenterAction locTriv = 1 ∧
      galoisFixedTamagawa unitaryDualCenterAction locTriv ≠
        galoisFixedTamagawa unitaryDualCenterAction (MonoidHom.id PUnit.{1}) := by
  intro locTriv
  have h2 : galoisFixedTamagawa unitaryDualCenterAction (MonoidHom.id PUnit.{1}) = 2 := by
    rw [← unitaryTamagawa_eq_galoisFixedTamagawa_of_pos (n := 1) (by norm_num)]
    simp [unitaryTamagawa]
  have hker : Nat.card (MonoidHom.ker locTriv) = 2 := by
    let e : MonoidHom.ker locTriv ≃ ℤˣ :=
      ⟨fun x ↦ x.1, fun s ↦ ⟨s, MonoidHom.mem_ker.mpr rfl⟩, fun _ ↦ Subtype.ext rfl, fun _ ↦ rfl⟩
    rw [Nat.card_congr e, ← Nat.card_congr unitaryDualCenterFixedEquiv.toEquiv,
      natCard_unitaryDualCenterFixed]
  have h1 : galoisFixedTamagawa unitaryDualCenterAction locTriv = 1 := by
    unfold galoisFixedTamagawa onoKottwitzRatio; rw [natCard_unitaryDualCenterFixed, hker]; norm_num
  exact ⟨h2, h1, by rw [h1, h2]; norm_num⟩
/-- **Sharpness 5**: omitting $|\Lambda(H_m)| = 3! = 6$ for $m = ![1, 1, 1]$ ($N = 3$) gives the
bare Tamagawa ratio $1/4$ instead of the true $\iota(\mathrm{U}(3), \mathrm{U}(1)^3) = 1/24$. -/
theorem sharpness_multiblock_equal_sizes_require_factorial :
    multiBlockEndoscopicIota ![1, 1, 1] = 1 / 24 ∧
      unitaryTamagawa (∑ a : Fin 3, ![1, 1, 1] a) / multiUnitaryTamagawa ![1, 1, 1] = 1 / 4 ∧
      multiBlockEndoscopicIota ![1, 1, 1] ≠
        unitaryTamagawa (∑ a : Fin 3, ![1, 1, 1] a) / multiUnitaryTamagawa ![1, 1, 1] := by
  have hi := lowRank_multiBlock_iota_and_packetWeight.1.1
  have hbare : unitaryTamagawa (∑ a : Fin 3, ![1, 1, 1] a) / multiUnitaryTamagawa ![1, 1, 1] =
      1 / 4 := by
    have hp : ∀ a : Fin 3, 0 < (![1, 1, 1] : Fin 3 → ℕ) a := fun a ↦ by fin_cases a <;> norm_num
    rw [Fin.sum_univ_three, multiUnitaryTamagawa_of_forall_pos hp]; simp [unitaryTamagawa]; norm_num
  exact ⟨hi, hbare, by rw [hi, hbare]; norm_num⟩
end LowRankComputationsAndSharpness

end PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange
