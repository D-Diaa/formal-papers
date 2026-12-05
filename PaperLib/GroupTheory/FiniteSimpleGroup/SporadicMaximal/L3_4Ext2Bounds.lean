module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Involution Centralizers in $\mathrm{L}_3(4){:}2_1$

This module constructs the concrete unitary graph-field extension
$\mathrm{L}_3(4){:}2_1 = \mathrm{PSL}_3(\mathbb{F}_4) \rtimes_{\bar{\tau}} C_2$,
where $\bar{\tau}$ is induced by $A \mapsto \sigma_2((A^{-1})^{\mathsf{T}})$ on
$\mathrm{SL}_3(\mathbb{F}_4)$, and proves unconditionally under standard Lean axioms that every
inner involution in $\mathrm{L}_3(4){:}2_1$ has centralizer order $128$ and every outer
involution has centralizer order $144$, so every involution has centralizer order at most $144$.

## Main definitions

- `PaperLib.SporadicMaximal.frob2`: the involutive Frobenius automorphism $x \mapsto x^2$ of
  `GaloisField 2 2`.
- `PaperLib.SporadicMaximal.graphFieldAutSL3Four`,
  `PaperLib.SporadicMaximal.graphFieldAutPSL3Four`,
  `PaperLib.SporadicMaximal.graphFieldHomPSL3Four`: the unitary graph-field involution on
  $\mathrm{SL}_3(\mathbb{F}_4)$ and $\mathrm{PSL}_3(\mathbb{F}_4)$ and the induced
  $C_2$-action.
- `PaperLib.SporadicMaximal.L3FourExt2`: concrete model of $\mathrm{L}_3(4){:}2_1$.

## Main results

- `PaperLib.SporadicMaximal.natCard_centralizer_eq_128_of_right_eq_one_L3FourExt2`: every inner
  involution in $\mathrm{L}_3(4){:}2_1$ has centralizer order $128$.
- `PaperLib.SporadicMaximal.natCard_centralizer_eq_144_of_right_ne_one_L3FourExt2`: every outer
  involution in $\mathrm{L}_3(4){:}2_1$ has centralizer order $144$.
- `PaperLib.SporadicMaximal.natCard_centralizer_le_144_L3FourExt2`: every involution in
  $\mathrm{L}_3(4){:}2_1$ has centralizer order at most $144$.

## References

- J. H. Conway, R. T. Curtis, S. P. Norton, R. A. Parker, and R. A. Wilson,
  *ATLAS of Finite Groups*, Oxford University Press, Oxford, 1985, ISBN 0-19-853199-0, p. 23.
- R. A. Wilson, *The Finite Simple Groups*, Graduate Texts in Mathematics **251**,
  Springer-Verlag London, 2009, ISBN 978-1-84800-987-5,
  DOI: `10.1007/978-1-84800-988-2`.
-/

public section

namespace PaperLib.SporadicMaximal

open Matrix

section L3FourExt2

private abbrev GF4 := GaloisField 2 2

private abbrev Mat3 := Matrix (Fin 3) (Fin 3) GF4

private abbrev Vec3 := Fin 3 → GF4

private abbrev SL3Four := Matrix.SpecialLinearGroup (Fin 3) GF4

private abbrev PSL3Four := Matrix.ProjectiveSpecialLinearGroup (Fin 3) GF4

private local instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private noncomputable local instance instFintypeGF4 : Fintype GF4 := Fintype.ofFinite _

private lemma galoisField_2_2_card : Fintype.card GF4 = 4 := by
  rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by decide)]; norm_num

private lemma galoisField_2_2_pow_4 (x : GF4) : x ^ 4 = x := by
  have h := FiniteField.pow_card x; rwa [galoisField_2_2_card] at h

private lemma galoisField_2_2_pow_3 {x : GF4} (hx : x ≠ 0) : x ^ 3 = 1 := by
  have h := galoisField_2_2_pow_4 x; rw [pow_succ] at h
  exact mul_right_cancel₀ hx (by simpa using h)

private lemma galoisField_2_2_char_two (x : GF4) : x + x = 0 := by
  have h2 : (2 : GF4) = 0 := CharP.cast_eq_zero GF4 2; rw [← two_mul, h2, zero_mul]

/-- The involutive Frobenius automorphism $x \mapsto x^2$ of `GaloisField 2 2`. -/
noncomputable def frob2 : GaloisField 2 2 ≃+* GaloisField 2 2 :=
  RingEquiv.ofBijective (frobenius (GaloisField 2 2) 2) <| by
    refine ⟨(frobenius (GaloisField 2 2) 2).injective, fun y ↦ ⟨y ^ 2, ?_⟩⟩
    change (y ^ 2) ^ 2 = y; rw [← pow_mul]; exact galoisField_2_2_pow_4 y

/-- Applying `PaperLib.SporadicMaximal.frob2` is squaring on `GaloisField 2 2`. -/
theorem frob2_apply (x : GaloisField 2 2) : frob2 x = x ^ 2 := by rfl

/-- Applying `PaperLib.SporadicMaximal.frob2` twice is the identity on `GaloisField 2 2`. -/
@[simp]
theorem frob2_frob2 (x : GaloisField 2 2) : frob2 (frob2 x) = x := by
  simp only [frob2_apply, ← pow_mul]; exact galoisField_2_2_pow_4 x

private lemma galoisField_2_2_frob2_fixed_iff (x : GF4) : frob2 x = x ↔ x = 0 ∨ x = 1 := by
  refine ⟨fun h ↦ ?_, by rintro (rfl | rfl) <;> simp⟩
  have hx : x * (x - 1) = 0 := by
    rw [mul_sub, mul_one, ← pow_two]; exact sub_eq_zero.mpr (frob2_apply x ▸ h)
  rcases mul_eq_zero.mp hx with rfl | h1; exacts [Or.inl rfl, Or.inr (sub_eq_zero.mp h1)]

private lemma exists_frob2_ne : ∃ ω : GF4, frob2 ω ≠ ω := by
  classical
  by_contra h; push Not at h
  have hle : Fintype.card GF4 ≤ ({0, 1} : Finset GF4).card := Finset.card_le_card fun x _ ↦ by
    rcases (galoisField_2_2_frob2_fixed_iff x).mp (h x) with rfl | rfl <;> simp
  have hle2 : ({0, 1} : Finset GF4).card ≤ 2 := Finset.card_le_two
  rw [galoisField_2_2_card] at hle; omega

private lemma map_frob2_one : ((1 : Mat3).map frob2) = 1 := by
  ext i j; by_cases h : i = j
  · subst h; simp
  · simp [h]

private lemma sl3Four_mul_inv_val (A : SL3Four) : A.1 * A⁻¹.1 = 1 :=
  congrArg Subtype.val (mul_inv_cancel A)

private lemma sl3Four_inv_mul_val (A : SL3Four) : A⁻¹.1 * A.1 = 1 :=
  congrArg Subtype.val (inv_mul_cancel A)

private noncomputable def graphFieldSL3FourFun (A : SL3Four) : SL3Four :=
  ⟨((A⁻¹ : SL3Four).1ᵀ).map frob2, by
    change (frob2.toRingHom.mapMatrix ((A⁻¹ : SL3Four).1ᵀ)).det = 1
    rw [← RingHom.map_det, Matrix.det_transpose, (A⁻¹).2, map_one]⟩

private lemma graphFieldSL3FourFun_mul (A B : SL3Four) :
    graphFieldSL3FourFun (A * B) = graphFieldSL3FourFun A * graphFieldSL3FourFun B := by
  apply Subtype.ext
  change (((A * B)⁻¹ : SL3Four).1ᵀ).map frob2 =
    ((A⁻¹ : SL3Four).1ᵀ).map frob2 * ((B⁻¹ : SL3Four).1ᵀ).map frob2
  rw [_root_.mul_inv_rev]; change ((B⁻¹.1 * A⁻¹.1)ᵀ).map frob2 = _
  rw [Matrix.transpose_mul, Matrix.map_mul]

private lemma graphFieldSL3FourFun_involutive (A : SL3Four) :
    graphFieldSL3FourFun (graphFieldSL3FourFun A) = A := by
  have hinv : (graphFieldSL3FourFun A)⁻¹ = ⟨(A.1ᵀ).map frob2, by
      change (frob2.toRingHom.mapMatrix (A.1ᵀ)).det = 1
      rw [← RingHom.map_det, Matrix.det_transpose, A.2, map_one]⟩ :=
    inv_eq_of_mul_eq_one_right <| Subtype.ext <| by
      change ((A⁻¹ : SL3Four).1ᵀ).map frob2 * (A.1ᵀ).map frob2 = 1
      rw [← Matrix.map_mul, ← Matrix.transpose_mul, sl3Four_mul_inv_val A, Matrix.transpose_one,
        map_frob2_one]
  apply Subtype.ext; change (((graphFieldSL3FourFun A)⁻¹).1ᵀ).map frob2 = A.1
  rw [hinv]; ext i j; simp

/-- The unitary graph-field involution $A \mapsto \sigma_2((A^{-1})^{\mathsf{T}})$ on
$\mathrm{SL}_3(\mathbb{F}_4)$. -/
noncomputable def graphFieldAutSL3Four :
    MulAut (Matrix.SpecialLinearGroup (Fin 3) (GaloisField 2 2)) where
  toFun := graphFieldSL3FourFun; invFun := graphFieldSL3FourFun
  left_inv := graphFieldSL3FourFun_involutive; right_inv := graphFieldSL3FourFun_involutive
  map_mul' := graphFieldSL3FourFun_mul

/-- Entrywise formula for `PaperLib.SporadicMaximal.graphFieldAutSL3Four`. -/
theorem graphFieldAutSL3Four_apply
    (A : Matrix.SpecialLinearGroup (Fin 3) (GaloisField 2 2)) :
    (graphFieldAutSL3Four A).1 =
      ((A⁻¹ : Matrix.SpecialLinearGroup (Fin 3) (GaloisField 2 2)).1ᵀ).map frob2 := by rfl

/-- The unitary graph-field automorphism `PaperLib.SporadicMaximal.graphFieldAutSL3Four` is
involutive. -/
@[simp]
theorem graphFieldAutSL3Four_apply_apply
    (A : Matrix.SpecialLinearGroup (Fin 3) (GaloisField 2 2)) :
    graphFieldAutSL3Four (graphFieldAutSL3Four A) = A :=
  graphFieldSL3FourFun_involutive A

private lemma graphFieldAutSL3Four_inv_val (B : SL3Four) :
    ((graphFieldAutSL3Four B)⁻¹).1 = B.1ᵀ.map frob2 := by
  have h1 : (graphFieldAutSL3Four B).1 * (B.1ᵀ.map frob2) = 1 := by
    rw [graphFieldAutSL3Four_apply, ← Matrix.map_mul, ← Matrix.transpose_mul,
      sl3Four_mul_inv_val B, Matrix.transpose_one, map_frob2_one]
  let g := graphFieldAutSL3Four B
  calc g⁻¹.1 = g⁻¹.1 * (g.1 * (B.1ᵀ.map frob2)) := by rw [h1, Matrix.mul_one]
    _ = (g⁻¹.1 * g.1) * (B.1ᵀ.map frob2) := (Matrix.mul_assoc g⁻¹.1 g.1 _).symm
    _ = B.1ᵀ.map frob2 := by rw [sl3Four_inv_mul_val g, Matrix.one_mul]

/-- The induced unitary graph-field involution on $\mathrm{PSL}_3(\mathbb{F}_4)$. -/
noncomputable def graphFieldAutPSL3Four :
    MulAut (Matrix.ProjectiveSpecialLinearGroup (Fin 3) (GaloisField 2 2)) :=
  QuotientGroup.congr (Subgroup.center _) (Subgroup.center _) graphFieldAutSL3Four
    ((Subgroup.map_equiv_eq_comap_symm graphFieldAutSL3Four _).trans
      (Subgroup.Characteristic.fixed Subgroup.centerCharacteristic graphFieldAutSL3Four.symm))

/-- Action of `PaperLib.SporadicMaximal.graphFieldAutPSL3Four` on quotient classes. -/
@[simp]
theorem graphFieldAutPSL3Four_mk
    (A : Matrix.SpecialLinearGroup (Fin 3) (GaloisField 2 2)) :
    graphFieldAutPSL3Four (QuotientGroup.mk A) = QuotientGroup.mk (graphFieldAutSL3Four A) :=
  QuotientGroup.congr_mk _ _ graphFieldAutSL3Four _ A

/-- The induced automorphism `PaperLib.SporadicMaximal.graphFieldAutPSL3Four` is involutive. -/
@[simp]
theorem graphFieldAutPSL3Four_apply_apply
    (g : Matrix.ProjectiveSpecialLinearGroup (Fin 3) (GaloisField 2 2)) :
    graphFieldAutPSL3Four (graphFieldAutPSL3Four g) = g := by
  induction g using QuotientGroup.induction_on with
  | _ A => rw [graphFieldAutPSL3Four_mk, graphFieldAutPSL3Four_mk, graphFieldAutSL3Four_apply_apply]

private lemma graphFieldAutPSL3Four_sq : graphFieldAutPSL3Four * graphFieldAutPSL3Four = 1 := by
  ext x; exact graphFieldAutPSL3Four_apply_apply x

/-- Group homomorphism $C_2 \to \mathrm{Aut}(\mathrm{PSL}_3(\mathbb{F}_4))$ sending the generator
to `PaperLib.SporadicMaximal.graphFieldAutPSL3Four`. -/
noncomputable def graphFieldHomPSL3Four :
    Multiplicative (ZMod 2) →*
      MulAut (Matrix.ProjectiveSpecialLinearGroup (Fin 3) (GaloisField 2 2)) where
  toFun z := if z = 1 then 1 else graphFieldAutPSL3Four
  map_one' := by simp
  map_mul' a b := by
    by_cases ha : a = 1; · subst ha; simp
    by_cases hb : b = 1; · subst hb; simp
    have h2 : ∀ x : Multiplicative (ZMod 2), x ≠ 1 → x = Multiplicative.ofAdd (1 : ZMod 2) := by
      intro x hx; obtain ⟨r, rfl⟩ := Multiplicative.ofAdd.surjective x
      fin_cases r; exacts [absurd rfl hx, rfl]
    have hab1 : a * b = 1 := by
      rw [h2 a ha, h2 b hb]; exact congrArg Multiplicative.ofAdd (by decide : (1 : ZMod 2) + 1 = 0)
    simp [ha, hb, hab1, graphFieldAutPSL3Four_sq]

/-- Formula for the $C_2$-action `PaperLib.SporadicMaximal.graphFieldHomPSL3Four`. -/
theorem graphFieldHomPSL3Four_apply (z : Multiplicative (ZMod 2)) :
    graphFieldHomPSL3Four z = if z = 1 then 1 else graphFieldAutPSL3Four := by rfl

/-- `PaperLib.SporadicMaximal.graphFieldHomPSL3Four` maps `1` to the identity automorphism. -/
@[simp]
theorem graphFieldHomPSL3Four_one : graphFieldHomPSL3Four 1 = 1 :=
  map_one graphFieldHomPSL3Four

/-- `PaperLib.SporadicMaximal.graphFieldHomPSL3Four` maps the nontrivial element of $C_2$ to
`PaperLib.SporadicMaximal.graphFieldAutPSL3Four`. -/
@[simp]
theorem graphFieldHomPSL3Four_ofAdd_one :
    graphFieldHomPSL3Four (Multiplicative.ofAdd (1 : ZMod 2)) = graphFieldAutPSL3Four := by
  rw [graphFieldHomPSL3Four_apply, ite_eq_right]
  exact fun h ↦ one_ne_zero (Multiplicative.ofAdd.injective (h.trans rfl))

/-- Concrete model of $\mathrm{L}_3(4){:}2_1$ as the semidirect product
$\mathrm{PSL}_3(\mathbb{F}_4) \rtimes_{\bar{\tau}} C_2$. -/
abbrev L3FourExt2 : Type :=
  Matrix.ProjectiveSpecialLinearGroup (Fin 3) (GaloisField 2 2) ⋊[graphFieldHomPSL3Four]
    Multiplicative (ZMod 2)

private lemma det_one_add_single_ne (i j : Fin 3) (hij : i ≠ j) :
    (1 + Matrix.single i j (1 : GF4)).det = 1 := by
  fin_cases i <;> fin_cases j <;> simp_all [Matrix.det_fin_three]

private lemma mem_center_SL3Four_iff (Z : SL3Four) :
    Z ∈ Subgroup.center SL3Four ↔ ∃ c : GF4, Z.1 = c • (1 : Mat3) ∧ c ≠ 0 := by
  constructor
  · intro hZ
    have hcs : ∀ i j : Fin 3, i ≠ j →
        (Matrix.single i j (1 : GF4)) * Z.1 = Z.1 * (Matrix.single i j (1 : GF4)) :=
      fun i j hij ↦ add_left_cancel <| by
        have h : (1 + Matrix.single i j (1 : GF4)) * Z.1 =
            Z.1 * (1 + Matrix.single i j (1 : GF4)) :=
          congrArg Subtype.val (Subgroup.mem_center_iff.mp hZ
            ⟨1 + Matrix.single i j (1 : GF4), det_one_add_single_ne i j hij⟩)
        rwa [add_mul, one_mul, mul_add, mul_one] at h
    have hoff : ∀ i j : Fin 3, i ≠ j → Z.1 i j = 0 := fun i j hij ↦ by
      have hjj := congrArg (fun M : Mat3 ↦ M j j) (hcs j i hij.symm)
      simp only [Matrix.mul_apply, Matrix.single_apply, ite_mul, one_mul, zero_mul, mul_ite,
        mul_one, mul_zero] at hjj; simpa [hij] using hjj
    have hdiag : ∀ i j : Fin 3, Z.1 i i = Z.1 j j := fun i j ↦ by
      by_cases hij : i = j; · rw [hij]
      have h := congrArg (fun M : Mat3 ↦ M i j) (hcs i j hij)
      simp only [Matrix.mul_apply, Matrix.single_apply, ite_mul, one_mul, zero_mul, mul_ite,
        mul_one, mul_zero] at h; exact (by simpa using h : Z.1 j j = Z.1 i i).symm
    refine ⟨Z.1 0 0, ?_, fun h0 ↦ ?_⟩
    · ext i j; by_cases hij : i = j
      · subst hij; simp [hdiag i 0]
      · simp [hij, hoff i j hij]
    · have hsc : Z.1 = 0 := by
        ext i j; by_cases hij : i = j
        · subst hij; rw [hdiag i 0, h0]; rfl
        · simp [hoff i j hij]
      have hdet := Z.2; rw [hsc, Matrix.det_zero] at hdet; exact zero_ne_one hdet
  · rintro ⟨c, hc, _⟩; rw [Subgroup.mem_center_iff]; intro Y; apply Subtype.ext
    change Y.1 * Z.1 = Z.1 * Y.1
    rw [hc, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]

private noncomputable def scalarSL3Four (c : GF4) (hc0 : c ≠ 0) : SL3Four :=
  ⟨c • (1 : Mat3), by
    rw [Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one, galoisField_2_2_pow_3 hc0]⟩

private lemma scalar_mul_mk_SL3Four (c : GF4) (hc0 : c ≠ 0) (A₀ : SL3Four) :
    (QuotientGroup.mk (scalarSL3Four c hc0 * A₀) : PSL3Four) = QuotientGroup.mk A₀ := by
  have h1 : (QuotientGroup.mk (scalarSL3Four c hc0) : PSL3Four) = 1 := by
    rw [QuotientGroup.eq_one_iff]; exact (mem_center_SL3Four_iff _).mpr ⟨c, rfl, hc0⟩
  rw [QuotientGroup.mk_mul, h1, one_mul]

private lemma card_center_SL3Four : Nat.card (Subgroup.center SL3Four) = 3 := by
  classical
  let φ : GF4ˣ → Subgroup.center SL3Four := fun c ↦
    ⟨scalarSL3Four c c.ne_zero, (mem_center_SL3Four_iff _).mpr ⟨c, rfl, c.ne_zero⟩⟩
  have hbij : Function.Bijective φ :=
    ⟨fun _ _ h ↦ Units.ext (by
      simpa [φ, scalarSL3Four] using congrArg (fun Z : Subgroup.center SL3Four ↦ Z.1.1 0 0) h),
     fun ⟨Z, hZ⟩ ↦
      let ⟨c, hc, hc0⟩ := (mem_center_SL3Four_iff Z).mp hZ
      ⟨Units.mk0 c hc0, Subtype.ext (Subtype.ext hc.symm)⟩⟩
  rw [← Nat.card_congr (Equiv.ofBijective φ hbij), Nat.card_eq_fintype_card, Fintype.card_units,
    galoisField_2_2_card]

private lemma card_preimage_eq_of_center_SL3Four (S : Set PSL3Four) :
    3 * Nat.card S = Nat.card {B : SL3Four // (QuotientGroup.mk B : PSL3Four) ∈ S} := by
  classical
  let Z := Subgroup.center SL3Four
  let rep : S → SL3Four := fun s ↦ Classical.choose (QuotientGroup.mk_surjective s.1)
  have hrep : ∀ s : S, (QuotientGroup.mk (rep s) : PSL3Four) = s.1 :=
    fun s ↦ Classical.choose_spec (QuotientGroup.mk_surjective s.1)
  have hmk : ∀ (s : S) (z : Z), (QuotientGroup.mk (rep s * z.1) : PSL3Four) = s.1 := fun s z ↦ by
    have hq : (QuotientGroup.mk (rep s * z.1) : PSL3Four) = QuotientGroup.mk (rep s) := by
      rw [QuotientGroup.eq]; simp [mul_assoc]
    rw [hq, hrep s]
  let ψ : Z × S → {B : SL3Four // (QuotientGroup.mk B : PSL3Four) ∈ S} :=
    fun ⟨z, s⟩ ↦ ⟨rep s * z.1, by rw [hmk s z]; exact s.2⟩
  have hψ_inj : Function.Injective ψ := by
    rintro ⟨z₁, s₁⟩ ⟨z₂, s₂⟩ heq
    have hmul : rep s₁ * z₁.1 = rep s₂ * z₂.1 := congrArg Subtype.val heq
    have hs : s₁ = s₂ := Subtype.ext <|
      (hmk s₁ z₁).symm.trans ((congrArg (QuotientGroup.mk : SL3Four → PSL3Four) hmul).trans
        (hmk s₂ z₂))
    subst hs; exact Prod.ext (Subtype.ext (mul_left_cancel hmul)) rfl
  have hψ_surj : Function.Surjective ψ := fun ⟨B, hB⟩ ↦
    let s : S := ⟨QuotientGroup.mk B, hB⟩
    ⟨⟨⟨(rep s)⁻¹ * B, by rw [← QuotientGroup.eq]; exact hrep s⟩, s⟩,
      Subtype.ext (by change rep s * ((rep s)⁻¹ * B) = B; simp)⟩
  have heq := Nat.card_congr (Equiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩)
  rwa [Nat.card_prod, card_center_SL3Four] at heq

private lemma basisChangeMatrices (Bas : Module.Basis (Fin 3) GF4 Vec3) :
    ∃ Q : Mat3, (Matrix.of fun i j ↦ Bas j i) * Q = 1 ∧ Q * (Matrix.of fun i j ↦ Bas j i) = 1 := by
  let P : Mat3 := Matrix.of fun i j ↦ Bas j i
  let Q : Mat3 := Matrix.of fun i j ↦ Bas.repr (Pi.single j (1 : GF4)) i
  have hPQ : P * Q = 1 := by
    ext i j; have hrep := congrFun (Bas.sum_repr (Pi.single j (1 : GF4))) i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply, P, Q,
      Matrix.of_apply, Matrix.one_apply] at hrep ⊢
    rw [Finset.sum_congr rfl (fun x _ ↦ mul_comm (Bas x i) _), hrep]
    by_cases hij : i = j <;> simp [hij]
  have hdetP : IsUnit P.det := isUnit_iff_ne_zero.mpr fun h ↦ by
    have h1 := congrArg Matrix.det hPQ; simp [Matrix.det_mul, h] at h1
  have hQ : Q = P⁻¹ := by
    calc Q = (P⁻¹ * P) * Q := by rw [Matrix.nonsing_inv_mul P hdetP, Matrix.one_mul]
      _ = P⁻¹ := by rw [Matrix.mul_assoc, hPQ, Matrix.mul_one]
  exact ⟨Q, hPQ, by rw [hQ, Matrix.nonsing_inv_mul P hdetP]⟩

private lemma basisMatrix_mulVec_single (Bas : Module.Basis (Fin 3) GF4 Vec3) (j : Fin 3) :
    (Matrix.of fun i k ↦ Bas k i) *ᵥ Pi.single j (1 : GF4) = Bas j := by simp [Matrix.mulVec_single]

private lemma invBasisMatrix_mulVec_basis (Bas : Module.Basis (Fin 3) GF4 Vec3) {Q : Mat3}
    (hQP : Q * (Matrix.of fun i k ↦ Bas k i) = 1) (j : Fin 3) :
    Q *ᵥ Bas j = Pi.single j (1 : GF4) := by
  rw [← basisMatrix_mulVec_single Bas j, Matrix.mulVec_mulVec, hQP, Matrix.one_mulVec]

private lemma exists_jordan_basis_of_sq_zero (N : Mat3) (hN_ne : N ≠ 0) (hN2 : N ^ 2 = 0) :
    ∃ P Q : Mat3, P * Q = 1 ∧ Q * P = 1 ∧ Q * N * P = Matrix.single 0 2 1 := by
  let fN : Vec3 →ₗ[GF4] Vec3 := Matrix.toLin' N
  have hle : LinearMap.range fN ≤ LinearMap.ker fN := fun _ ⟨x, hx⟩ ↦ by
    rw [← hx, LinearMap.mem_ker]; change N *ᵥ (N *ᵥ x) = 0
    rw [Matrix.mulVec_mulVec, ← pow_two, hN2, Matrix.zero_mulVec]
  have hsum := LinearMap.finrank_range_add_finrank_ker fN
  have hdim3 : Module.finrank GF4 Vec3 = 3 := by simp
  have hpos : 0 < Module.finrank GF4 (LinearMap.range fN) := by
    by_contra h0; push Not at h0
    exact hN_ne (Matrix.toLin'.injective (by
      rw [map_zero]; exact LinearMap.range_eq_bot.mp
        (Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero h0))))
  have hle_fr := Submodule.finrank_mono hle
  have hfk2 : Module.finrank GF4 (LinearMap.ker fN) = 2 := by omega
  obtain ⟨u, hu⟩ : ∃ u : Vec3, N *ᵥ u ≠ 0 := by
    by_contra h; push Not at h; apply hN_ne; ext i j
    simpa [Matrix.mulVec_single] using congrFun (h (Pi.single j 1)) i
  let v : Vec3 := N *ᵥ u
  have hv_ker : v ∈ LinearMap.ker fN := hle ⟨u, rfl⟩
  obtain ⟨w, hw_ker, hw_nspan⟩ : ∃ w ∈ LinearMap.ker fN, w ∉ Submodule.span GF4 {v} := by
    by_contra h; push Not at h; have hfr := Submodule.finrank_mono h
    rw [hfk2, finrank_span_singleton hu] at hfr; omega
  have hli : LinearIndependent GF4 ![v, w, u] := by
    rw [Fintype.linearIndependent_iff]; intro a ha
    have hsum' : a 0 • v + a 1 • w + a 2 • u = 0 := by
      simpa [Fin.sum_univ_three, add_assoc] using ha
    have ha2 : a 2 = 0 := by
      have h := congrArg (N *ᵥ ·) hsum'
      have hNv : N *ᵥ v = 0 := hv_ker; have hNw : N *ᵥ w = 0 := hw_ker
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_zero, hNv, hNw,
        smul_zero, zero_add] at h
      exact (smul_eq_zero.mp h).resolve_right hu
    have ha1 : a 1 = 0 := by
      simp only [ha2, zero_smul, add_zero] at hsum'
      by_contra ha1_ne; apply hw_nspan; rw [Submodule.mem_span_singleton]
      refine ⟨-(a 1)⁻¹ * a 0, ?_⟩
      have h : (-(a 1)⁻¹ * a 0) • v = (a 1)⁻¹ • (a 1 • w) := by
        rw [eq_neg_of_add_eq_zero_right hsum', smul_neg, ← mul_smul, neg_mul, neg_smul]
      rw [h, inv_smul_smul₀ ha1_ne]
    have ha0 : a 0 = 0 := by
      simp only [ha1, ha2, zero_smul, add_zero] at hsum'
      exact (smul_eq_zero.mp hsum').resolve_right hu
    intro i; fin_cases i <;> assumption
  let Bas : Module.Basis (Fin 3) GF4 Vec3 := basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  obtain ⟨Q, hPQ, hQP⟩ := basisChangeMatrices Bas
  let P : Mat3 := Matrix.of fun i j ↦ Bas j i; let MB : Mat3 := Matrix.single 0 2 1
  have hNP : N * P = P * MB := by
    have hB0 : Bas 0 = v := by simp [Bas]
    have hB1 : Bas 1 = w := by simp [Bas]
    have hB2 : Bas 2 = u := by simp [Bas]
    ext i j
    have hcol : (N * P) i j = (N *ᵥ Bas j) i := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, P]
    rw [hcol]; fin_cases j
    · have hNv : N *ᵥ v = 0 := hv_ker; simp [hB0, hNv, MB, Matrix.mul_apply]
    · have hNw : N *ᵥ w = 0 := hw_ker; simp [hB1, hNw, MB, Matrix.mul_apply]
    · simp [hB2, show N *ᵥ u = Bas 0 from hB0.symm, MB, P, Matrix.mul_apply, Matrix.single_apply]
  exact ⟨P, Q, hPQ, hQP, by rw [Matrix.mul_assoc, hNP, ← Matrix.mul_assoc, hQP, Matrix.one_mul]⟩

private lemma sq_sub_one_eq_zero_of_sq_eq_one {A : Mat3} (hA2 : A ^ 2 = 1) : (A - 1) ^ 2 = 0 := by
  have hchar2 : (2 : GF4) = 0 := CharP.cast_eq_zero GF4 2
  have h2m : (2 : Mat3) = 0 := by
    rw [show (2 : Mat3) = 1 + 1 from one_add_one_eq_two.symm]
    ext i j; by_cases h : i = j <;> simp [h, ← two_mul, hchar2]
  calc (A - 1) ^ 2 = A ^ 2 - (2 : Mat3) * A + 1 := by
        rw [pow_two, mul_sub, sub_mul, sub_mul, mul_one, one_mul, mul_one, two_mul, ← pow_two]; abel
    _ = 0 := by
        rw [hA2, h2m, zero_mul, sub_zero]
        ext i j; by_cases h : i = j <;> simp [h, ← two_mul, hchar2]

private noncomputable def upperMat (l₀ : GF4ˣ) (b₀ c₀ c₁ : GF4) : Mat3 :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => (l₀ : GF4) | 0, 1 => b₀ | 0, 2 => c₀
    | 1, 0 => 0 | 1, 1 => (l₀ : GF4) | 1, 2 => c₁
    | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => (l₀ : GF4)

private lemma upperMat_det (l₀ : GF4ˣ) (b₀ c₀ c₁ : GF4) : (upperMat l₀ b₀ c₀ c₁).det = 1 := by
  rw [Matrix.det_fin_three]
  simp only [upperMat, Matrix.of_apply, mul_zero, zero_mul, sub_zero, add_zero]
  rw [mul_assoc, ← pow_two, ← pow_succ']; exact galoisField_2_2_pow_3 l₀.ne_zero

private lemma exists_conj_graphFieldAutSL3Four (A : SL3Four) (hA2 : A.1 ^ 2 = 1)
    (hA_ne : A.1 ≠ 1) {P Q : Mat3} (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (hQNP : Q * (A.1 - 1) * P = Matrix.single 0 2 1) :
    ∃ B₀ : SL3Four, B₀ * A * B₀⁻¹ = graphFieldAutSL3Four A := by
  let N : Mat3 := A.1 - 1; let MB : Mat3 := Matrix.single 0 2 1
  have hN_eq : N = P * MB * Q := by
    calc N = (P * Q) * N * (P * Q) := by rw [hPQ, Matrix.one_mul, Matrix.mul_one]
      _ = P * (Q * N * P) * Q := by simp only [Matrix.mul_assoc]
      _ = P * MB * Q := by rw [hQNP]
  let A' := graphFieldAutSL3Four A
  have hA'2 : A'.1 ^ 2 = 1 := by
    have hAA : A * A = 1 := Subtype.ext (by simpa [pow_two] using hA2)
    simpa [pow_two] using congrArg (fun M : SL3Four ↦ M.1)
      (by rw [← map_mul graphFieldAutSL3Four A A, hAA, map_one] : A' * A' = 1)
  have hA'_ne : A'.1 ≠ 1 := fun h1 ↦ hA_ne <| congrArg Subtype.val (show A = 1 from by
    rw [← graphFieldAutSL3Four_apply_apply A]; change graphFieldAutSL3Four A' = 1
    rw [(Subtype.ext h1 : A' = 1), map_one])
  let N' : Mat3 := A'.1 - 1
  obtain ⟨P', Q', hP'Q', hQ'P', hQ'N'P'⟩ := exists_jordan_basis_of_sq_zero N'
    (sub_ne_zero.mpr hA'_ne) (sq_sub_one_eq_zero_of_sq_eq_one hA'2)
  have hN'_eq : N' = P' * MB * Q' := by
    calc N' = (P' * Q') * N' * (P' * Q') := by rw [hP'Q', Matrix.one_mul, Matrix.mul_one]
      _ = P' * (Q' * N' * P') * Q' := by simp only [Matrix.mul_assoc]
      _ = P' * MB * Q' := by rw [hQ'N'P']
  let C₀ := P' * Q
  have hC₀_det : C₀.det ≠ 0 := fun h0 ↦ zero_ne_one <| by
    have h1 : (C₀ * (P * Q')).det = 1 := by
      calc (C₀ * (P * Q')).det = (P' * (Q * P) * Q').det := by simp [C₀, Matrix.mul_assoc]
        _ = 1 := by rw [hQP, Matrix.mul_one, hP'Q', Matrix.det_one]
    rwa [Matrix.det_mul, h0, zero_mul] at h1
  let D : Mat3 := Matrix.diagonal ![1, (C₀.det)⁻¹, 1]
  let Dinv : Mat3 := Matrix.diagonal ![1, C₀.det, 1]
  have hDD : D * Dinv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [D, Dinv, inv_mul_cancel₀ hC₀_det]
  have hD_MB : D * MB = MB * D := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [D, MB, Matrix.mul_apply, Matrix.single_apply]
  let B₀Mat := P' * D * Q; let B₀InvMat := P * Dinv * Q'
  have hB₀_det : B₀Mat.det = 1 := by
    have hD_det : D.det = (C₀.det)⁻¹ := by simp [D, Matrix.det_diagonal, Fin.prod_univ_three]
    rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm P'.det, ← Matrix.det_mul,
      show P' * Q = C₀ from rfl, hD_det, mul_inv_cancel₀ hC₀_det]
  let B₀ : SL3Four := ⟨B₀Mat, hB₀_det⟩
  have hB₀_mul_inv : B₀Mat * B₀InvMat = 1 := by
    calc B₀Mat * B₀InvMat = P' * D * (Q * P) * Dinv * Q' := by
          simp only [B₀Mat, B₀InvMat, Matrix.mul_assoc]
      _ = P' * (D * Dinv) * Q' := by rw [hQP, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hDD, Matrix.mul_one, hP'Q']
  have hB₀_inv : B₀⁻¹.1 = B₀InvMat := by
    have h1 : B₀⁻¹.1 * (B₀Mat * B₀InvMat) = B₀⁻¹.1 := by rw [hB₀_mul_inv, Matrix.mul_one]
    rw [← Matrix.mul_assoc, show B₀⁻¹.1 * B₀Mat = B₀⁻¹.1 * B₀.1 from rfl, sl3Four_inv_mul_val B₀,
      Matrix.one_mul] at h1; exact h1.symm
  have hB₀_conjN : B₀Mat * N * B₀InvMat = N' := by
    have hmid : (Q * P) * MB * (Q * P) = MB := by rw [hQP, Matrix.one_mul, Matrix.mul_one]
    calc B₀Mat * N * B₀InvMat
        = P' * D * ((Q * P) * MB * (Q * P)) * Dinv * Q' := by
          rw [hN_eq]; simp only [B₀Mat, B₀InvMat, Matrix.mul_assoc]
      _ = P' * MB * (D * Dinv) * Q' := by
          rw [hmid, Matrix.mul_assoc P' D MB, hD_MB]; simp only [Matrix.mul_assoc]
      _ = N' := by rw [hDD, Matrix.mul_one, hN'_eq]
  refine ⟨B₀, Subtype.ext ?_⟩; change B₀Mat * A.1 * B₀⁻¹.1 = A'.1
  rw [hB₀_inv, show A.1 = N + 1 from by simp [N], show A'.1 = N' + 1 from by simp [N']]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hB₀_conjN, hB₀_mul_inv]

private lemma natCard_centralizer_PSL3Four_inner_eq (g : PSL3Four) (hg : orderOf g = 2) :
    Nat.card (Subgroup.centralizer ({g} : Set PSL3Four)) = 64 ∧
    ∃ b₀ : PSL3Four, g * b₀ = b₀ * graphFieldAutPSL3Four g := by
  classical
  obtain ⟨A₀, rfl⟩ := QuotientGroup.mk_surjective g
  have hA₀2_mem : A₀ ^ 2 ∈ Subgroup.center SL3Four := by
    rw [← QuotientGroup.eq_one_iff]; change (QuotientGroup.mk A₀ : PSL3Four) ^ 2 = 1
    have hpow := pow_orderOf_eq_one (QuotientGroup.mk A₀ : PSL3Four); rwa [hg] at hpow
  obtain ⟨c, hcMat, hc0⟩ := (mem_center_SL3Four_iff (A₀ ^ 2)).mp hA₀2_mem
  let A : SL3Four := scalarSL3Four c hc0 * A₀
  have hAq : (QuotientGroup.mk A : PSL3Four) = QuotientGroup.mk A₀ :=
    scalar_mul_mk_SL3Four c hc0 A₀
  have hA2 : A.1 ^ 2 = 1 := by
    have hcA : A.1 = c • A₀.1 := by
      change (c • (1 : Mat3)) * A₀.1 = c • A₀.1; rw [Matrix.smul_mul, Matrix.one_mul]
    have hA₀2 : A₀.1 ^ 2 = c • 1 := hcMat
    rw [hcA, pow_two, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_two c, ← pow_two A₀.1,
      hA₀2, smul_smul, ← pow_succ, galoisField_2_2_pow_3 hc0, one_smul]
  have hA_ne : A.1 ≠ 1 := fun h1 ↦ by
    have hA1 : A = 1 := Subtype.ext h1
    have hg1 : (QuotientGroup.mk A₀ : PSL3Four) = 1 := by rw [← hAq, hA1, QuotientGroup.mk_one]
    rw [hg1, orderOf_one] at hg; omega
  let N : Mat3 := A.1 - 1
  obtain ⟨P, Q, hPQ, hQP, hQNP⟩ := exists_jordan_basis_of_sq_zero N
    (sub_ne_zero.mpr hA_ne) (sq_sub_one_eq_zero_of_sq_eq_one hA2)
  let MB : Mat3 := Matrix.single 0 2 1
  have hN_eq : N = P * (MB * Q) := by
    calc N = (P * Q) * N * (P * Q) := by rw [hPQ, Matrix.one_mul, Matrix.mul_one]
      _ = P * ((Q * N * P) * Q) := by simp only [Matrix.mul_assoc]
      _ = P * (MB * Q) := by rw [hQNP]
  have htrA : Matrix.trace A.1 = 1 := by
    have htrN : Matrix.trace N = 0 := by
      rw [hN_eq, Matrix.trace_mul_comm, Matrix.mul_assoc, hQP, Matrix.mul_one]
      simp [MB, Matrix.trace]
    have htr1 : Matrix.trace (1 : Mat3) = 1 := by
      rw [Matrix.trace_fin_three]; simp [galoisField_2_2_char_two]
    rw [show A.1 = N + 1 from by simp [N], Matrix.trace_add, htrN, htr1, zero_add]
  let Cset : Set PSL3Four := Subgroup.centralizer ({QuotientGroup.mk A₀} : Set PSL3Four)
  let Pre := {B : SL3Four // (QuotientGroup.mk B : PSL3Four) ∈ Cset}
  have hcomm_lift : ∀ B : Pre, B.1.1 * A.1 = A.1 * B.1.1 := fun B ↦ by
    have hq : (QuotientGroup.mk (B.1 * A * B.1⁻¹ * A⁻¹) : PSL3Four) = 1 := by
      have hc := B.2 (QuotientGroup.mk A₀) (Set.mem_singleton _)
      have hc' : (QuotientGroup.mk A : PSL3Four) * QuotientGroup.mk B.1 =
          QuotientGroup.mk B.1 * QuotientGroup.mk A := by rw [hAq]; exact hc
      simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]; rw [← hc']; group
    rw [QuotientGroup.eq_one_iff] at hq
    obtain ⟨μ, hμMat, _⟩ := (mem_center_SL3Four_iff _).mp hq
    have hconj : B.1.1 * A.1 * B.1⁻¹.1 = μ • A.1 := by
      have h1 : (B.1.1 * A.1 * B.1⁻¹.1) * A⁻¹.1 = μ • 1 := hμMat
      have h2 := congrArg (· * A.1) h1
      rwa [Matrix.mul_assoc, sl3Four_inv_mul_val A, Matrix.mul_one, Matrix.smul_mul,
        Matrix.one_mul] at h2
    have htr := congrArg Matrix.trace hconj
    rw [Matrix.trace_mul_comm (B.1.1 * A.1) B.1⁻¹.1, ← Matrix.mul_assoc,
      sl3Four_inv_mul_val B.1, Matrix.one_mul, Matrix.trace_smul, htrA, smul_eq_mul, mul_one] at htr
    rw [← htr, one_smul] at hconj; have h3 := congrArg (· * B.1.1) hconj
    rwa [Matrix.mul_assoc, sl3Four_inv_mul_val B.1, Matrix.mul_one] at h3
  have hX_prop : ∀ B : Pre, let X := Q * B.1.1 * P
      X 1 0 = 0 ∧ X 2 0 = 0 ∧ X 2 1 = 0 ∧ X 2 2 = X 0 0 ∧ X 1 1 = X 0 0 ∧ X 0 0 ≠ 0 :=
    fun B ↦ by
      let BMat : Mat3 := B.1.1; let X := Q * BMat * P
      have hcommN : BMat * N = N * BMat := by simp [BMat, N, mul_sub, sub_mul, hcomm_lift B]
      have hXcomm : X * MB = MB * X := by
        have h1 : BMat * (P * Q) * N = N * (P * Q) * BMat := by
          rw [hPQ, Matrix.mul_one, Matrix.mul_one, hcommN]
        have hX : X * (Q * N * P) = (Q * N * P) * X := by
          calc X * (Q * N * P) = Q * (BMat * (P * Q) * N) * P := by simp only [X, Matrix.mul_assoc]
            _ = Q * (N * (P * Q) * BMat) * P := by rw [h1]
            _ = (Q * N * P) * X := by simp only [X, Matrix.mul_assoc]
        rwa [hQNP] at hX
      have h10 : X 1 0 = 0 := by
        simpa [MB, Matrix.mul_apply, Matrix.single_apply] using
          congrArg (fun M : Mat3 ↦ M 1 2) hXcomm
      have h20 : X 2 0 = 0 := by
        simpa [MB, Matrix.mul_apply, Matrix.single_apply] using
          congrArg (fun M : Mat3 ↦ M 2 2) hXcomm
      have h21 : X 2 1 = 0 := by
        simpa [MB, Matrix.mul_apply, Matrix.single_apply] using
          (congrArg (fun M : Mat3 ↦ M 0 1) hXcomm).symm
      have h22 : X 2 2 = X 0 0 := by
        simpa [MB, Matrix.mul_apply, Matrix.single_apply] using
          (congrArg (fun M : Mat3 ↦ M 0 2) hXcomm).symm
      have hdetX : X.det = 1 := by
        have hQP_det : Q.det * P.det = 1 := by rw [← Matrix.det_mul, hQP, Matrix.det_one]
        calc X.det = (Q.det * P.det) * BMat.det := by simp [X, Matrix.det_mul]; ring
          _ = 1 := by rw [hQP_det, B.1.2, one_mul]
      have hdet_eq : X 0 0 ^ 2 * X 1 1 = 1 := by
        have hd := Matrix.det_fin_three X; rw [h10, h20, h21, h22] at hd
        simp only [mul_zero, zero_mul, sub_zero, add_zero] at hd; rw [← hdetX, hd]; ring
      have h00_ne : X 0 0 ≠ 0 := fun h0 ↦ by
        rw [h0, zero_pow (by decide), zero_mul] at hdet_eq; exact zero_ne_one hdet_eq
      have h11 : X 1 1 = X 0 0 := by
        calc X 1 1 = (X 0 0 ^ 3) * X 1 1 := by rw [galoisField_2_2_pow_3 h00_ne, one_mul]
          _ = X 0 0 * (X 0 0 ^ 2 * X 1 1) := by ring
          _ = X 0 0 := by rw [hdet_eq, mul_one]
      exact ⟨h10, h20, h21, h22, h11, h00_ne⟩
  let Param := GF4ˣ × GF4 × GF4 × GF4
  let toParam : Pre → Param := fun B ↦
    let X := Q * B.1.1 * P; (Units.mk0 (X 0 0) (hX_prop B).2.2.2.2.2, X 0 1, X 0 2, X 1 2)
  let fromParam : Param → Pre := fun p ↦
    let X := upperMat p.1 p.2.1 p.2.2.1 p.2.2.2; let BMat := P * X * Q
    have hdetB : BMat.det = 1 := by
      have hPQ_det : P.det * Q.det = 1 := by rw [← Matrix.det_mul, hPQ, Matrix.det_one]
      calc BMat.det = (P.det * Q.det) * X.det := by simp [BMat, Matrix.det_mul]; ring
        _ = 1 := by rw [hPQ_det, upperMat_det, one_mul]
    let B : SL3Four := ⟨BMat, hdetB⟩
    have hXcomm : X * MB = MB * X := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [X, upperMat, MB, Matrix.mul_apply, Matrix.single_apply]
    have hcommN : BMat * N = N * BMat := by
      have h2 : X * (Q * P) * MB = MB * (Q * P) * X := by
        rw [hQP, Matrix.mul_one, Matrix.mul_one, hXcomm]
      calc BMat * N = P * (X * (Q * P) * MB) * Q := by
            rw [hN_eq]; simp only [BMat, Matrix.mul_assoc]
        _ = P * (MB * (Q * P) * X) * Q := by rw [h2]
        _ = N * BMat := by rw [hN_eq]; simp only [BMat, Matrix.mul_assoc]
    have hcommA : B * A = A * B := Subtype.ext <| by
      change BMat * A.1 = A.1 * BMat; rw [show A.1 = N + 1 from by simp [N]]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, hcommN]
    ⟨B, fun y hy ↦ by
      rw [Set.mem_singleton_iff.mp hy, ← hAq, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
        hcommA]⟩
  have hleft : ∀ B : Pre, fromParam (toParam B) = B := fun B ↦ by
    apply Subtype.ext; apply Subtype.ext; have hp := hX_prop B
    have hXeq : upperMat (Units.mk0 ((Q * B.1.1 * P) 0 0) hp.2.2.2.2.2)
        ((Q * B.1.1 * P) 0 1) ((Q * B.1.1 * P) 0 2) ((Q * B.1.1 * P) 1 2) = Q * B.1.1 * P := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [upperMat, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1]
    change P * _ * Q = B.1.1; rw [hXeq]
    calc P * (Q * B.1.1 * P) * Q = (P * Q) * B.1.1 * (P * Q) := by simp only [Matrix.mul_assoc]
      _ = B.1.1 := by rw [hPQ, Matrix.one_mul, Matrix.mul_one]
  have hright : ∀ p : Param, toParam (fromParam p) = p := fun ⟨l₀, b₀, c₀, c₁⟩ ↦ by
    have hQBP : Q * (P * upperMat l₀ b₀ c₀ c₁ * Q) * P = upperMat l₀ b₀ c₀ c₁ := by
      calc Q * (P * upperMat l₀ b₀ c₀ c₁ * Q) * P
          = (Q * P) * upperMat l₀ b₀ c₀ c₁ * (Q * P) := by simp only [Matrix.mul_assoc]
        _ = upperMat l₀ b₀ c₀ c₁ := by rw [hQP, Matrix.one_mul, Matrix.mul_one]
    simp only [toParam, fromParam, hQBP]; ext <;> simp [upperMat]
  have heq_card : Nat.card Pre = 192 := by
    rw [Nat.card_congr ⟨toParam, fromParam, hleft, hright⟩, Nat.card_prod, Nat.card_prod,
      Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_units,
      galoisField_2_2_card]
  have hCset_card : Nat.card Cset = 64 := by
    have h3 : 3 * Nat.card Cset = Nat.card Pre := card_preimage_eq_of_center_SL3Four Cset; omega
  obtain ⟨B₀, hB₀_conjA⟩ := exists_conj_graphFieldAutSL3Four A hA2 hA_ne hPQ hQP hQNP
  refine ⟨hCset_card, (QuotientGroup.mk B₀ : PSL3Four)⁻¹, ?_⟩
  have hq : (QuotientGroup.mk B₀ : PSL3Four) * QuotientGroup.mk A * (QuotientGroup.mk B₀)⁻¹ =
      graphFieldAutPSL3Four (QuotientGroup.mk A) := by
    calc (QuotientGroup.mk B₀ : PSL3Four) * QuotientGroup.mk A * (QuotientGroup.mk B₀)⁻¹
        = QuotientGroup.mk (B₀ * A * B₀⁻¹) := by
          rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
      _ = graphFieldAutPSL3Four (QuotientGroup.mk A) := by
          rw [hB₀_conjA, ← graphFieldAutPSL3Four_mk]
  rw [hAq] at hq
  calc QuotientGroup.mk A₀ * (QuotientGroup.mk B₀)⁻¹
      = (QuotientGroup.mk B₀)⁻¹ *
          (QuotientGroup.mk B₀ * QuotientGroup.mk A₀ * (QuotientGroup.mk B₀)⁻¹) := by group
    _ = (QuotientGroup.mk B₀)⁻¹ * graphFieldAutPSL3Four (QuotientGroup.mk A₀) := by rw [hq]

private lemma card_sum_frob2_mul_self_eq_one (n : ℕ) :
    Nat.card {c : Fin n → GF4 // (∑ i : Fin n, frob2 (c i) * c i) = 1} =
      ∑ p : Fin n → Bool,
        if (Finset.univ.filter fun i ↦ p i = true).card % 2 = 1 then
          3 ^ (Finset.univ.filter fun i ↦ p i = true).card
        else 0 := by
  classical
  have hterm : ∀ x : GF4, frob2 x * x = if x ≠ 0 then (1 : GF4) else 0 := fun x ↦ by
    by_cases hx : x = 0; · simp [hx]
    simp only [hx, ne_eq, not_false_eq_true, ↓reduceIte, frob2_apply]
    rw [← pow_succ]; exact galoisField_2_2_pow_3 hx
  have hcast_one : ∀ m : ℕ, (m : GF4) = 1 ↔ m % 2 = 1 := fun m ↦ by
    have hm : (m : GF4) = ((m % 2 : ℕ) : GF4) := by
      have hdiv := congrArg (Nat.cast : ℕ → GF4) (Nat.div_add_mod m 2).symm
      rw [hdiv, Nat.cast_add, Nat.cast_mul, CharP.cast_eq_zero GF4 2, zero_mul, zero_add]
    rw [hm]; rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
    · rw [h0, Nat.cast_zero]; exact ⟨fun h ↦ absurd h.symm one_ne_zero, by omega⟩
    · rw [h1, Nat.cast_one]; exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hsum_eq : ∀ c : Fin n → GF4, (∑ i : Fin n, frob2 (c i) * c i) = 1 ↔
      (Finset.univ.filter fun i : Fin n ↦ decide (c i ≠ 0) = true).card % 2 = 1 := fun c ↦ by
    simp only [hterm, decide_eq_true_eq]; rw [Finset.sum_boole, hcast_one]
  let P := {p : Fin n → Bool // (Finset.univ.filter fun i ↦ p i = true).card % 2 = 1}
  let T := Σ p : P, ({i : Fin n // p.1 i = true} → GF4ˣ)
  let fromT : T → {c : Fin n → GF4 // (∑ i : Fin n, frob2 (c i) * c i) = 1} :=
    fun ⟨p, u⟩ ↦ ⟨fun i ↦ if hi : p.1 i = true then (u ⟨i, hi⟩ : GF4) else 0, by
      rw [hsum_eq]
      have hfilt : (Finset.univ.filter fun i : Fin n ↦ decide ((if hi : p.1 i = true then
          (u ⟨i, hi⟩ : GF4) else 0) ≠ 0) = true) = Finset.univ.filter fun i ↦ p.1 i = true := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
        by_cases hi : p.1 i = true <;> simp [hi, Units.ne_zero]
      rw [hfilt]; exact p.2⟩
  have hbij : Function.Bijective fromT := by
    refine ⟨?_, fun c ↦ ?_⟩
    · rintro ⟨⟨p₁, hp₁⟩, u₁⟩ ⟨⟨p₂, hp₂⟩, u₂⟩ heq
      have hc : (fun i ↦ if hi : p₁ i = true then (u₁ ⟨i, hi⟩ : GF4) else 0) =
          (fun i ↦ if hi : p₂ i = true then (u₂ ⟨i, hi⟩ : GF4) else 0) :=
        congrArg Subtype.val heq
      have hp : p₁ = p₂ := by
        ext i; have hci := congrFun hc i
        rcases Bool.dichotomy (p₁ i) with h1 | h1 <;> rcases Bool.dichotomy (p₂ i) with h2 | h2
        · rw [h1, h2]
        · simp only [h1, h2, Bool.false_eq_true, ↓reduceDIte] at hci
          exact absurd hci.symm (Units.ne_zero _)
        · simp only [h1, h2, Bool.false_eq_true, ↓reduceDIte] at hci
          exact absurd hci (Units.ne_zero _)
        · rw [h1, h2]
      subst hp
      have hu : u₁ = u₂ := by
        funext i; apply Units.ext; have hci := congrFun hc i.1; have hi : p₁ i.1 = true := i.2
        simp only [hi, ↓reduceDIte] at hci; exact hci
      subst hu; rfl
    · let p : P := ⟨fun i ↦ decide (c.1 i ≠ 0), (hsum_eq c.1).mp c.2⟩
      refine ⟨⟨p, fun i ↦ Units.mk0 (c.1 i.1) (by simpa [p] using i.2)⟩,
        Subtype.ext (funext fun i ↦ ?_)⟩
      by_cases hc0 : c.1 i = 0 <;> simp [fromT, p, hc0]
  rw [← Nat.card_congr (Equiv.ofBijective fromT hbij), Nat.card_eq_fintype_card,
    Fintype.card_sigma]
  have hfib : ∀ p : P, Fintype.card ({i : Fin n // p.1 i = true} → GF4ˣ) =
      3 ^ (Finset.univ.filter fun i ↦ p.1 i = true).card := fun p ↦ by
    rw [Fintype.card_fun, Fintype.card_units, galoisField_2_2_card, Fintype.card_subtype]
  simp_rw [hfib]
  let S := Finset.univ.filter fun p : Fin n → Bool ↦
    (Finset.univ.filter fun i ↦ p i = true).card % 2 = 1
  let eqP : P ≃ ↥S := ⟨fun p ↦ ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩⟩,
    fun p ↦ ⟨p.1, (Finset.mem_filter.mp p.2).2⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  let g : (Fin n → Bool) → ℕ := fun p ↦ 3 ^ (Finset.univ.filter fun i ↦ p i = true).card
  change (∑ p : P, g p.1) = _
  rw [Fintype.sum_equiv eqP (fun p : P ↦ g p.1) (fun p : ↥S ↦ g p.1) (fun _ ↦ rfl),
    Finset.sum_coe_sort S, Finset.sum_filter]

private noncomputable def hermForm (M : Mat3) (u v : Vec3) : GF4 := (frob2 ∘ u) ⬝ᵥ (M *ᵥ v)

private lemma hermForm_add_right (M : Mat3) (u v w : Vec3) :
    hermForm M u (v + w) = hermForm M u v + hermForm M u w := by
  simp [hermForm, Matrix.mulVec_add, dotProduct_add]

private lemma hermForm_smul_right (M : Mat3) (a : GF4) (u v : Vec3) :
    hermForm M u (a • v) = a * hermForm M u v := by
  simp [hermForm, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]

private lemma hermForm_symm {M : Mat3} (hM : (Mᵀ).map frob2 = M) (u v : Vec3) :
    hermForm M v u = frob2 (hermForm M u v) := by
  have h1 : frob2 (hermForm M u v) = u ⬝ᵥ ((M.map frob2) *ᵥ (frob2 ∘ v)) := by
    simp only [hermForm, dotProduct, Matrix.mulVec, map_sum, map_mul, Function.comp_apply,
      frob2_frob2, Matrix.map_apply]
  have h2 : u ⬝ᵥ ((M.map frob2) *ᵥ (frob2 ∘ v)) = (frob2 ∘ v) ⬝ᵥ ((M.map frob2)ᵀ *ᵥ u) := by
    rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose]
  have hMt : (M.map frob2)ᵀ = M := by ext i j; simpa using congrArg (fun X : Mat3 ↦ X i j) hM
  rw [h1, h2, hMt]; rfl

private lemma hermForm_self_eq_one_iff {M : Mat3} (hM : (Mᵀ).map frob2 = M) (v : Vec3) :
    hermForm M v v = 1 ↔ hermForm M v v ≠ 0 := by
  rcases (galoisField_2_2_frob2_fixed_iff _).mp (hermForm_symm hM v v).symm with h | h <;> simp [h]

private lemma hermForm_nondeg {M A : Mat3} (hMA : M * A = 1) (u : Vec3)
    (hu : ∀ v, hermForm M u v = 0) : u = 0 := by
  have hMu : Mᵀ *ᵥ (frob2 ∘ u) = 0 := by
    ext j
    have hdot : (frob2 ∘ u) ⬝ᵥ (M *ᵥ Pi.single j 1) = (Mᵀ *ᵥ (frob2 ∘ u)) j := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_single, mul_one]
    exact hdot.symm.trans (hu (Pi.single j 1))
  have hATMT : Aᵀ * Mᵀ = 1 := by rw [← Matrix.transpose_mul, hMA, Matrix.transpose_one]
  have hfu : frob2 ∘ u = 0 := by
    calc frob2 ∘ u = (Aᵀ * Mᵀ) *ᵥ (frob2 ∘ u) := by rw [hATMT, Matrix.one_mulVec]
      _ = Aᵀ *ᵥ (Mᵀ *ᵥ (frob2 ∘ u)) := by rw [← Matrix.mulVec_mulVec]
      _ = 0 := by rw [hMu, Matrix.mulVec_zero]
  ext i; exact frob2.injective (by simpa using congrFun hfu i)

private noncomputable def hermDual (M : Mat3) (u : Vec3) : Vec3 →ₗ[GF4] GF4 where
  toFun := fun x ↦ hermForm M u x
  map_add' := hermForm_add_right M u
  map_smul' := fun a x ↦ hermForm_smul_right M a u x

private lemma exists_ne_zero_of_finrank_pos {U : Submodule GF4 Vec3}
    (hpos : 0 < Module.finrank GF4 U) : ∃ u ∈ U, u ≠ 0 := by
  by_contra h; push Not at h
  have hbot : U = ⊥ := eq_bot_iff.mpr fun u hu ↦ h u hu
  rw [hbot, finrank_bot] at hpos; omega

private lemma finrank_ker_hermDual {M A : Mat3} (hMA : M * A = 1) {u : Vec3} (hu : u ≠ 0) :
    Module.finrank GF4 (LinearMap.ker (hermDual M u)) = 2 := by
  have hne : LinearMap.range (hermDual M u) ≠ ⊥ := fun hbot ↦ hu <| hermForm_nondeg hMA u fun v ↦
    by have hv : hermForm M u v ∈ LinearMap.range (hermDual M u) := ⟨v, rfl⟩
       rw [hbot] at hv; exact (Submodule.mem_bot _).mp hv
  have hpos : 0 < Module.finrank GF4 (LinearMap.range (hermDual M u)) := by
    by_contra h0; push Not at h0
    exact hne (Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero h0))
  have hle1 : Module.finrank GF4 (LinearMap.range (hermDual M u)) ≤ 1 := by
    simpa using Submodule.finrank_le (LinearMap.range (hermDual M u))
  have hsum := LinearMap.finrank_range_add_finrank_ker (hermDual M u)
  have hdim3 : Module.finrank GF4 Vec3 = 3 := by simp
  omega

private lemma exists_aniso_of_nondeg {M : Mat3} (hM : (Mᵀ).map frob2 = M) (ω : GF4)
    (hω : frob2 ω ≠ ω) (U : Submodule GF4 Vec3) (hUnz : ∃ u ∈ U, u ≠ 0)
    (hUnondeg : ∀ u ∈ U, (∀ v ∈ U, hermForm M u v = 0) → u = 0) :
    ∃ e ∈ U, hermForm M e e = 1 := by
  obtain ⟨u₀, hu₀U, hu₀_ne⟩ := hUnz
  suffices hne : ∃ e ∈ U, hermForm M e e ≠ 0 from
    let ⟨e, heU, he⟩ := hne; ⟨e, heU, (hermForm_self_eq_one_iff hM e).mpr he⟩
  by_contra hall; push Not at hall; apply hu₀_ne; apply hUnondeg u₀ hu₀U; intro v hvU
  have hsym_uv : ∀ y ∈ U, hermForm M u₀ y = frob2 (hermForm M u₀ y) := fun y hyU ↦ by
    have h0 : hermForm M (u₀ + y) (u₀ + y) = 0 := hall (u₀ + y) (U.add_mem hu₀U hyU)
    have hadd_l : ∀ a b c, hermForm M (a + b) c = hermForm M a c + hermForm M b c := fun a b c ↦ by
        have hf : frob2 ∘ (a + b) = (frob2 ∘ a) + (frob2 ∘ b) := by ext i; simp [map_add]
        simp only [hermForm, hf, add_dotProduct]
    have hexp : hermForm M (u₀ + y) (u₀ + y) =
        hermForm M u₀ u₀ + hermForm M u₀ y + hermForm M y u₀ + hermForm M y y := by
      rw [hadd_l, hermForm_add_right, hermForm_add_right]; ring
    rw [hexp, hall u₀ hu₀U, hall y hyU, zero_add, add_zero, hermForm_symm hM u₀ y] at h0
    have h := congrArg (· + frob2 (hermForm M u₀ y)) h0
    rwa [add_assoc, galoisField_2_2_char_two, add_zero, zero_add] at h
  have h1 := hsym_uv v hvU; have h2 := hsym_uv (ω • v) (U.smul_mem ω hvU)
  rw [hermForm_smul_right, map_mul, ← h1] at h2
  exact (mul_eq_zero.mp (by rw [sub_mul, h2, sub_self] : (ω - frob2 ω) * hermForm M u₀ v = 0)
    ).resolve_left (sub_ne_zero.mpr hω.symm)

private lemma ker_hermDual_nondeg {M A : Mat3} (hM : (Mᵀ).map frob2 = M) (hMA : M * A = 1)
    {e₀ : Vec3} (he₀ : hermForm M e₀ e₀ = 1) :
    ∀ u ∈ LinearMap.ker (hermDual M e₀),
      (∀ v ∈ LinearMap.ker (hermDual M e₀), hermForm M u v = 0) → u = 0 := by
  intro u huW horth; apply hermForm_nondeg hMA u; intro x
  let c₀ : GF4 := hermForm M e₀ x; let x' := x - c₀ • e₀
  have hx'W : x' ∈ LinearMap.ker (hermDual M e₀) := by
    change hermForm M e₀ (x - c₀ • e₀) = 0
    simp only [sub_eq_add_neg, hermForm_add_right, ← neg_smul, hermForm_smul_right, he₀, mul_one,
      c₀, add_neg_cancel]
  have hu_e₀ : hermForm M u e₀ = 0 := by
    rw [hermForm_symm hM, show hermForm M e₀ u = 0 from huW, map_zero]
  rw [show x = x' + c₀ • e₀ by simp [x'], hermForm_add_right, hermForm_smul_right,
    horth x' hx'W, hu_e₀, mul_zero, add_zero]

private lemma finrank_inf_ker_hermDual_eq_one {M A : Mat3} (hMA : M * A = 1) {v₀ v₁ : Vec3}
    (hv₀ : v₀ ≠ 0) (hv₁_ker : hermForm M v₀ v₁ = 0) (hv₁ : hermForm M v₁ v₁ = 1) :
    Module.finrank GF4 ↥(LinearMap.ker (hermDual M v₀) ⊓ LinearMap.ker (hermDual M v₁)) = 1 := by
  have hv₁_ne : v₁ ≠ 0 := fun h0 ↦ by rw [h0] at hv₁; simp [hermForm, Function.comp_def] at hv₁
  let K₀ := LinearMap.ker (hermDual M v₀); let K₁ := LinearMap.ker (hermDual M v₁)
  have hker0 : Module.finrank GF4 K₀ = 2 := finrank_ker_hermDual hMA hv₀
  have hker1 : Module.finrank GF4 K₁ = 2 := finrank_ker_hermDual hMA hv₁_ne
  have hne : K₀ ≠ K₁ := fun heq ↦ by
    have hmem : v₁ ∈ K₁ := heq ▸ (hv₁_ker : v₁ ∈ K₀)
    change hermForm M v₁ v₁ = 0 at hmem; rw [hv₁] at hmem; exact one_ne_zero hmem
  have hdim3 : Module.finrank GF4 Vec3 = 3 := by simp
  have hsup : K₀ ⊔ K₁ = ⊤ := by
    have hgt : 2 < Module.finrank GF4 ↥(K₀ ⊔ K₁) := by
      by_contra hle; push Not at hle
      exact hne <| (Submodule.eq_of_le_of_finrank_eq (le_sup_left : K₀ ≤ K₀ ⊔ K₁)
        (by have := Submodule.finrank_mono (le_sup_left : K₀ ≤ K₀ ⊔ K₁); omega)).trans
        (Submodule.eq_of_le_of_finrank_eq (le_sup_right : K₁ ≤ K₀ ⊔ K₁)
        (by have := Submodule.finrank_mono (le_sup_right : K₁ ≤ K₀ ⊔ K₁); omega)).symm
    have hle3 : Module.finrank GF4 ↥(K₀ ⊔ K₁) ≤ 3 := by simpa using Submodule.finrank_le (K₀ ⊔ K₁)
    exact Submodule.eq_top_of_finrank_eq (by omega)
  have hsi := Submodule.finrank_sup_add_finrank_inf_eq K₀ K₁; rw [hsup, finrank_top] at hsi
  change Module.finrank GF4 ↥(K₀ ⊓ K₁) = 1; omega

private lemma hermForm_sum_orthonormal {n : ℕ} (M : Mat3) (b : Fin n → Vec3)
    (hb : ∀ i j : Fin n, hermForm M (b i) (b j) = if i = j then 1 else 0) (a d : Fin n → GF4) :
    hermForm M (∑ i : Fin n, a i • b i) (∑ i : Fin n, d i • b i) =
      ∑ i : Fin n, frob2 (a i) * d i := by
  have hf : frob2 ∘ (∑ i : Fin n, a i • b i) = ∑ i : Fin n, frob2 (a i) • (frob2 ∘ b i) := by
    ext k; simp [Finset.sum_apply, map_sum, map_mul]
  have hMsum : M *ᵥ (∑ j : Fin n, d j • b j) = ∑ j : Fin n, d j • (M *ᵥ b j) := by
    rw [Matrix.mulVec_sum]; exact Finset.sum_congr rfl fun j _ ↦ Matrix.mulVec_smul M (d j) (b j)
  change (frob2 ∘ (∑ i : Fin n, a i • b i)) ⬝ᵥ (M *ᵥ (∑ j : Fin n, d j • b j)) = _
  rw [hf, hMsum, sum_dotProduct]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_dotProduct, dotProduct_sum, smul_eq_mul]
  have hterm : ∑ j : Fin n, (frob2 ∘ b i) ⬝ᵥ (d j • (M *ᵥ b j)) = d i := by
    have h1 : ∀ j : Fin n, (frob2 ∘ b i) ⬝ᵥ (d j • (M *ᵥ b j)) =
        if i = j then d i else 0 := fun j ↦ by
      rw [dotProduct_smul, smul_eq_mul]; change d j * hermForm M (b i) (b j) = _
      rw [hb i j]; by_cases hij : i = j <;> simp [hij]
    simp_rw [h1]; simp
  rw [hterm]

private lemma linearIndependent_herm_orthonormal (M : Mat3) {e₀ e₁ e₂ : Vec3}
    (he₀ : hermForm M e₀ e₀ = 1) (he₁ : hermForm M e₁ e₁ = 1)
    (h01 : hermForm M e₀ e₁ = 0) (h10 : hermForm M e₁ e₀ = 0)
    (h02 : hermForm M e₀ e₂ = 0) (h12 : hermForm M e₁ e₂ = 0) (he₂_ne : e₂ ≠ 0) :
    LinearIndependent GF4 ![e₀, e₁, e₂] := by
  rw [Fintype.linearIndependent_iff]; intro a ha
  have hsum' : a 0 • e₀ + a 1 • e₁ + a 2 • e₂ = 0 := by
    simpa [Fin.sum_univ_three, add_assoc] using ha
  have ha0 : a 0 = 0 := by
    have h := congrArg (hermForm M e₀) hsum'; have h0z : hermForm M e₀ 0 = 0 := by simp [hermForm]
    rwa [hermForm_add_right, hermForm_add_right, hermForm_smul_right, hermForm_smul_right,
      hermForm_smul_right, he₀, h01, h02, mul_one, mul_zero, mul_zero, add_zero, add_zero, h0z] at h
  have ha1 : a 1 = 0 := by
    have h := congrArg (hermForm M e₁) hsum'; have h1z : hermForm M e₁ 0 = 0 := by simp [hermForm]
    rwa [hermForm_add_right, hermForm_add_right, hermForm_smul_right, hermForm_smul_right,
      hermForm_smul_right, h10, he₁, h12, mul_zero, mul_one, mul_zero, zero_add, add_zero, h1z] at h
  have ha2 : a 2 = 0 := by
    simp only [ha0, ha1, zero_smul, zero_add] at hsum'
    exact (smul_eq_zero.mp hsum').resolve_right he₂_ne
  intro i; fin_cases i <;> assumption

private lemma hermForm_third_eq_one_of_orth {M A : Mat3} (hM : (Mᵀ).map frob2 = M)
    (hMA : M * A = 1) {e₀ e₁ e₂ : Vec3} (he₀ : hermForm M e₀ e₀ = 1)
    (he₁ : hermForm M e₁ e₁ = 1) (h01 : hermForm M e₀ e₁ = 0)
    (h02 : hermForm M e₀ e₂ = 0) (h12 : hermForm M e₁ e₂ = 0) (he₂_ne : e₂ ≠ 0) :
    hermForm M e₂ e₂ = 1 := by
  have h10 : hermForm M e₁ e₀ = 0 := by rw [hermForm_symm hM, h01, map_zero]
  have h20 : hermForm M e₂ e₀ = 0 := by rw [hermForm_symm hM, h02, map_zero]
  have h21 : hermForm M e₂ e₁ = 0 := by rw [hermForm_symm hM, h12, map_zero]
  let Bas : Module.Basis (Fin 3) GF4 Vec3 := basisOfLinearIndependentOfCardEqFinrank
    (linearIndependent_herm_orthonormal M he₀ he₁ h01 h10 h02 h12 he₂_ne) (by simp)
  have hB0 : Bas 0 = e₀ := by simp [Bas]
  have hB1 : Bas 1 = e₁ := by simp [Bas]
  have hB2 : Bas 2 = e₂ := by simp [Bas]
  rw [hermForm_self_eq_one_iff hM]; intro h22; apply he₂_ne; apply hermForm_nondeg hMA e₂; intro x
  rw [← Bas.sum_repr x, Fin.sum_univ_three, hB0, hB1, hB2, hermForm_add_right,
    hermForm_add_right, hermForm_smul_right, hermForm_smul_right, hermForm_smul_right,
    h20, h21, h22]; ring

private lemma exists_orthonormal_basis_two_of_nondeg {M : Mat3} (hM : (Mᵀ).map frob2 = M)
    (W : Submodule GF4 Vec3) (hW_dim : Module.finrank GF4 W = 2)
    (hW_nondeg : ∀ u ∈ W, (∀ v ∈ W, hermForm M u v = 0) → u = 0) :
    ∃ BasW : Module.Basis (Fin 2) GF4 W,
      ∀ i j : Fin 2, hermForm M (BasW i).1 (BasW j).1 = if i = j then 1 else 0 := by
  obtain ⟨ω, hω⟩ := exists_frob2_ne
  obtain ⟨f₀, hf₀W, hf₀⟩ := exists_aniso_of_nondeg hM ω hω W
    (exists_ne_zero_of_finrank_pos (by omega)) hW_nondeg
  let φ : W →ₗ[GF4] GF4 := (hermDual M f₀).comp W.subtype
  have hφ_ne : LinearMap.range φ ≠ ⊥ := fun hbot ↦ by
    have hmem : hermForm M f₀ f₀ ∈ LinearMap.range φ := ⟨⟨f₀, hf₀W⟩, rfl⟩
    rw [hbot] at hmem; exact one_ne_zero (hf₀ ▸ (Submodule.mem_bot _).mp hmem)
  have hφ_pos : 0 < Module.finrank GF4 (LinearMap.range φ) := by
    by_contra h0; push Not at h0
    exact hφ_ne (Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero h0))
  have hφ_le1 : Module.finrank GF4 (LinearMap.range φ) ≤ 1 := by
    simpa using Submodule.finrank_le (LinearMap.range φ)
  have hker_dim : Module.finrank GF4 (LinearMap.ker φ) = 1 := by
    have hsum := LinearMap.finrank_range_add_finrank_ker φ; rw [hW_dim] at hsum; omega
  obtain ⟨f₁_sub, hf₁_ker, hf₁_sub_ne⟩ : ∃ u ∈ LinearMap.ker φ, u ≠ 0 := by
    by_contra h; push Not at h
    have hbot : LinearMap.ker φ = ⊥ := eq_bot_iff.mpr fun u hu ↦ h u hu
    rw [hbot, finrank_bot] at hker_dim; omega
  let f₁ := f₁_sub.1
  have hf₁_ne : f₁ ≠ 0 := fun h0 ↦ hf₁_sub_ne (Subtype.ext h0)
  have h01 : hermForm M f₀ f₁ = 0 := hf₁_ker
  have h10 : hermForm M f₁ f₀ = 0 := by rw [hermForm_symm hM, h01, map_zero]
  have hli : LinearIndependent GF4 ![⟨f₀, hf₀W⟩, f₁_sub] := by
    rw [Fintype.linearIndependent_iff]; intro a ha
    have hsum' : a 0 • f₀ + a 1 • f₁ = 0 := by
      have h := congrArg Subtype.val ha; rwa [Fin.sum_univ_two] at h
    have ha0 : a 0 = 0 := by
      have h := congrArg (hermForm M f₀) hsum'; have h0z : hermForm M f₀ 0 = 0 := by simp [hermForm]
      rwa [hermForm_add_right, hermForm_smul_right, hermForm_smul_right, hf₀, h01, mul_one,
        mul_zero, add_zero, h0z] at h
    have ha1 : a 1 = 0 := by
      simp only [ha0, zero_smul, zero_add] at hsum'
      exact (smul_eq_zero.mp hsum').resolve_right hf₁_ne
    intro i; fin_cases i <;> assumption
  let BasW : Module.Basis (Fin 2) GF4 W :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp [hW_dim])
  have hB0 : (BasW 0 : Vec3) = f₀ := by simp [BasW]
  have hB1 : (BasW 1 : Vec3) = f₁ := by simp [BasW]; rfl
  have hf₁ : hermForm M f₁ f₁ = 1 := by
    rw [hermForm_self_eq_one_iff hM]; intro h11; apply hf₁_ne; apply hW_nondeg f₁ f₁_sub.2
    intro u huW
    have hu := congrArg Subtype.val (BasW.sum_repr ⟨u, huW⟩); rw [Fin.sum_univ_two] at hu
    have hu_val : u = BasW.repr ⟨u, huW⟩ 0 • f₀ + BasW.repr ⟨u, huW⟩ 1 • f₁ := by
      simpa [hB0, hB1] using hu.symm
    rw [hu_val, hermForm_add_right, hermForm_smul_right, hermForm_smul_right, h10, h11]; ring
  exact ⟨BasW, fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [hB0, hB1, hf₀, hf₁, h01, h10]⟩

private lemma exists_orthonormal_basis_hermForm {M A : Mat3} (hM : (Mᵀ).map frob2 = M)
    (hMA : M * A = 1) :
    ∃ Bas : Module.Basis (Fin 3) GF4 Vec3,
      ∀ i j : Fin 3, hermForm M (Bas i) (Bas j) = if i = j then 1 else 0 := by
  obtain ⟨ω, hω⟩ := exists_frob2_ne
  obtain ⟨e₀, _, he₀⟩ := exists_aniso_of_nondeg hM ω hω ⊤
    ⟨Pi.single (0 : Fin 3) (1 : GF4), trivial, fun h0 ↦ by simpa using congrFun h0 (0 : Fin 3)⟩
    (fun u _ hu ↦ hermForm_nondeg hMA u fun v ↦ hu v trivial)
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by rw [h0] at he₀; simp [hermForm, Function.comp_def] at he₀
  obtain ⟨BasW, hBasW⟩ := exists_orthonormal_basis_two_of_nondeg hM (LinearMap.ker (hermDual M e₀))
    (finrank_ker_hermDual hMA he₀_ne) (ker_hermDual_nondeg hM hMA he₀)
  let e₁ := (BasW 0).1; let e₂ := (BasW 1).1
  have he₁ : hermForm M e₁ e₁ = 1 := by simpa using hBasW 0 0
  have he₂ : hermForm M e₂ e₂ = 1 := by simpa using hBasW 1 1
  have he₂_ne : e₂ ≠ 0 := fun h0 ↦ by have h := he₂; simp [e₂, h0, hermForm, Function.comp_def] at h
  have h01 : hermForm M e₀ e₁ = 0 := (BasW 0).2; have h02 : hermForm M e₀ e₂ = 0 := (BasW 1).2
  have h10 : hermForm M e₁ e₀ = 0 := by rw [hermForm_symm hM, h01, map_zero]
  have h20 : hermForm M e₂ e₀ = 0 := by rw [hermForm_symm hM, h02, map_zero]
  have h12 : hermForm M e₁ e₂ = 0 := by simpa using hBasW 0 1
  have h21 : hermForm M e₂ e₁ = 0 := by simpa using hBasW 1 0
  let Bas : Module.Basis (Fin 3) GF4 Vec3 := basisOfLinearIndependentOfCardEqFinrank
    (linearIndependent_herm_orthonormal M he₀ he₁ h01 h10 h02 h12 he₂_ne) (by simp)
  have hBas : ∀ i : Fin 3, Bas i = ![e₀, e₁, e₂] i := fun i ↦ by fin_cases i <;> simp [Bas]
  exact ⟨Bas, fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [hBas, he₀, he₁, he₂, h01, h10, h02, h20, h12, h21]⟩

private lemma card_orthonormal_in_ker_dual {M A : Mat3} (hM : (Mᵀ).map frob2 = M)
    (hMA : M * A = 1) {v₀ : Vec3} (hv₀ : hermForm M v₀ v₀ = 1) :
    Nat.card {v₁ : LinearMap.ker (hermDual M v₀) // hermForm M v₁.1 v₁.1 = 1} = 6 := by
  classical
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by rw [h0] at hv₀; simp [hermForm, Function.comp_def] at hv₀
  let W := LinearMap.ker (hermDual M v₀)
  obtain ⟨BasW, horthW⟩ := exists_orthonormal_basis_two_of_nondeg hM W
    (finrank_ker_hermDual hMA hv₀_ne) (ker_hermDual_nondeg hM hMA hv₀)
  have hrepr_norm : ∀ u : W, hermForm M u.1 u.1 =
      ∑ i : Fin 2, frob2 (BasW.equivFun u i) * BasW.equivFun u i := fun u ↦ by
    have h := congrArg Subtype.val (BasW.sum_repr u); rw [Fin.sum_univ_two] at h
    have hu_val : u.1 = ∑ i : Fin 2, BasW.equivFun u i • (BasW i).1 := by
      rw [Fin.sum_univ_two]; simpa [Module.Basis.equivFun_apply] using h.symm
    conv_lhs => rw [hu_val]
    exact hermForm_sum_orthonormal M (fun i ↦ (BasW i).1) horthW
      (BasW.equivFun u) (BasW.equivFun u)
  let eqv : {v₁ : W // hermForm M v₁.1 v₁.1 = 1} ≃
      {c : Fin 2 → GF4 // (∑ i : Fin 2, frob2 (c i) * c i) = 1} :=
    ⟨fun v₁ ↦ ⟨BasW.equivFun v₁.1, (hrepr_norm v₁.1).symm.trans v₁.2⟩,
     fun c ↦ ⟨BasW.equivFun.symm c.1, by rw [hrepr_norm, BasW.equivFun.apply_symm_apply, c.2]⟩,
     fun v₁ ↦ Subtype.ext (BasW.equivFun.symm_apply_apply v₁.1),
     fun c ↦ Subtype.ext (BasW.equivFun.apply_symm_apply c.1)⟩
  rw [Nat.card_congr eqv, card_sum_frob2_mul_self_eq_one 2]; decide

private lemma card_aniso_hermForm_eq_36 (M : Mat3) (Bas : Module.Basis (Fin 3) GF4 Vec3)
    (horth : ∀ i j : Fin 3, hermForm M (Bas i) (Bas j) = if i = j then 1 else 0) :
    Nat.card {v : Vec3 // hermForm M v v = 1} = 36 := by
  have hrepr_norm : ∀ v : Vec3, hermForm M v v =
      ∑ i : Fin 3, frob2 (Bas.equivFun v i) * Bas.equivFun v i := fun v ↦ by
    have hv : v = ∑ i : Fin 3, Bas.equivFun v i • Bas i :=
      (Bas.equivFun.symm_apply_apply v).symm.trans (Module.Basis.equivFun_symm_apply Bas _)
    conv_lhs => rw [hv]
    exact hermForm_sum_orthonormal M Bas horth (Bas.equivFun v) (Bas.equivFun v)
  let eqv : {v : Vec3 // hermForm M v v = 1} ≃
      {c : Fin 3 → GF4 // (∑ i : Fin 3, frob2 (c i) * c i) = 1} :=
    ⟨fun v ↦ ⟨Bas.equivFun v.1, (hrepr_norm v.1).symm.trans v.2⟩,
     fun c ↦ ⟨Bas.equivFun.symm c.1, by rw [hrepr_norm, Bas.equivFun.apply_symm_apply, c.2]⟩,
     fun v ↦ Subtype.ext (Bas.equivFun.symm_apply_apply v.1),
     fun c ↦ Subtype.ext (Bas.equivFun.apply_symm_apply c.1)⟩
  rw [Nat.card_congr eqv, card_sum_frob2_mul_self_eq_one 3]; decide

private lemma hermForm_pres_iff_matrix_eq (M B : Mat3) :
    (∀ u v : Vec3, hermForm M (B *ᵥ u) (B *ᵥ v) = hermForm M u v) ↔
      (Bᵀ.map frob2) * M * B = M := by
  have hform : ∀ u v : Vec3,
      hermForm M (B *ᵥ u) (B *ᵥ v) = (frob2 ∘ u) ⬝ᵥ (((Bᵀ.map frob2) * M * B) *ᵥ v) :=
    fun u v ↦ by
      have hf : frob2 ∘ (B *ᵥ u) = (B.map frob2) *ᵥ (frob2 ∘ u) := by
        ext i; simp [Function.comp, Matrix.mulVec, dotProduct, map_sum, map_mul]
      calc hermForm M (B *ᵥ u) (B *ᵥ v)
          = ((B.map frob2) *ᵥ (frob2 ∘ u)) ⬝ᵥ ((M * B) *ᵥ v) := by
            simp [hermForm, hf, Matrix.mulVec_mulVec]
        _ = (frob2 ∘ u) ⬝ᵥ (((B.map frob2)ᵀ * (M * B)) *ᵥ v) := by
            rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
        _ = (frob2 ∘ u) ⬝ᵥ (((Bᵀ.map frob2) * M * B) *ᵥ v) := by
            have h1 : (B.map frob2)ᵀ = Bᵀ.map frob2 := by ext i j; simp
            rw [h1, Matrix.mul_assoc]
  constructor
  · intro h; ext i j
    have hij := h (Pi.single i 1) (Pi.single j 1); rw [hform] at hij
    have hf_single : frob2 ∘ Pi.single i (1 : GF4) = Pi.single i 1 := by
      ext k; by_cases hk : k = i <;> simp [hk]
    simpa [hermForm, hf_single, Matrix.mulVec_single, dotProduct_single] using hij
  · intro h u v; rw [hform u v, h]; rfl

private lemma hermForm_pres_of_orthonormal_basis_map (M : Mat3)
    (Bas : Module.Basis (Fin 3) GF4 Vec3)
    (horth : ∀ i j : Fin 3, hermForm M (Bas i) (Bas j) = if i = j then 1 else 0)
    (BMat : Mat3) (t : Fin 3 → Vec3) (hvec : ∀ j : Fin 3, BMat *ᵥ Bas j = t j)
    (ht_orth : ∀ i j : Fin 3, hermForm M (t i) (t j) = if i = j then 1 else 0) (u v : Vec3) :
    hermForm M (BMat *ᵥ u) (BMat *ᵥ v) = hermForm M u v := by
  have hu : u = ∑ i : Fin 3, Bas.equivFun u i • Bas i :=
    (Bas.equivFun.symm_apply_apply u).symm.trans (Module.Basis.equivFun_symm_apply Bas _)
  have hv : v = ∑ j : Fin 3, Bas.equivFun v j • Bas j :=
    (Bas.equivFun.symm_apply_apply v).symm.trans (Module.Basis.equivFun_symm_apply Bas _)
  have hBu : BMat *ᵥ u = ∑ i : Fin 3, Bas.equivFun u i • t i := by
    conv_lhs => rw [hu, Matrix.mulVec_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.mulVec_smul, hvec i]
  have hBv : BMat *ᵥ v = ∑ j : Fin 3, Bas.equivFun v j • t j := by
    conv_lhs => rw [hv, Matrix.mulVec_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.mulVec_smul, hvec j]
  rw [hBu, hBv, hermForm_sum_orthonormal M t ht_orth (Bas.equivFun u) (Bas.equivFun v)]
  conv_rhs => rw [hu, hv, hermForm_sum_orthonormal M Bas horth (Bas.equivFun u) (Bas.equivFun v)]

private lemma card_hermitian_isom_SL3Four_eq_216 {M A : Mat3} (hM : (Mᵀ).map frob2 = M)
    (hMA : M * A = 1) :
    Nat.card {B : SL3Four // (B.1ᵀ.map frob2) * M * B.1 = M} = 216 := by
  classical
  obtain ⟨Bas, horth⟩ := exists_orthonormal_basis_hermForm hM hMA
  obtain ⟨Q, hPQ, hQP⟩ := basisChangeMatrices Bas
  let P : Mat3 := Matrix.of fun i j ↦ Bas j i
  let Pre := {B : SL3Four // (B.1ᵀ.map frob2) * M * B.1 = M}
  let T := Σ (v₀ : {v : Vec3 // hermForm M v v = 1}),
    {v₁ : LinearMap.ker (hermDual M v₀.1) // hermForm M v₁.1 v₁.1 = 1}
  have hB_pres : ∀ (B : Pre) (u v : Vec3), hermForm M (B.1.1 *ᵥ u) (B.1.1 *ᵥ v) = hermForm M u v :=
    fun B ↦ (hermForm_pres_iff_matrix_eq M B.1.1).mpr B.2
  let ψ : Pre → T := fun B ↦
    ⟨⟨B.1.1 *ᵥ Bas 0, by rw [hB_pres B, horth 0 0]; simp⟩,
     ⟨⟨B.1.1 *ᵥ Bas 1, by
        change hermForm M (B.1.1 *ᵥ Bas 0) (B.1.1 *ᵥ Bas 1) = 0
        rw [hB_pres B, horth 0 1]; simp⟩,
      by rw [hB_pres B, horth 1 1]; simp⟩⟩
  have hψ_inj : Function.Injective ψ := fun B₁ B₂ h ↦ by
    have h0 : B₁.1.1 *ᵥ Bas 0 = B₂.1.1 *ᵥ Bas 0 := congrArg (fun t : T ↦ t.1.1) h
    have h1 : B₁.1.1 *ᵥ Bas 1 = B₂.1.1 *ᵥ Bas 1 := congrArg (fun t : T ↦ t.2.1.1) h
    let C : SL3Four := B₁.1⁻¹ * B₂.1; let CMat : Mat3 := C.1
    have hC0 : CMat *ᵥ Bas 0 = Bas 0 := by
      change (B₁.1⁻¹.1 * B₂.1.1) *ᵥ Bas 0 = Bas 0
      rw [← Matrix.mulVec_mulVec, ← h0, Matrix.mulVec_mulVec, sl3Four_inv_mul_val B₁.1,
        Matrix.one_mulVec]
    have hC1 : CMat *ᵥ Bas 1 = Bas 1 := by
      change (B₁.1⁻¹.1 * B₂.1.1) *ᵥ Bas 1 = Bas 1
      rw [← Matrix.mulVec_mulVec, ← h1, Matrix.mulVec_mulVec, sl3Four_inv_mul_val B₁.1,
        Matrix.one_mulVec]
    have hC_pres : ∀ u v : Vec3, hermForm M (CMat *ᵥ u) (CMat *ᵥ v) = hermForm M u v :=
      fun u v ↦ by
        have hBC : ∀ w, B₁.1.1 *ᵥ (CMat *ᵥ w) = B₂.1.1 *ᵥ w := fun w ↦ by
          rw [Matrix.mulVec_mulVec]; change (B₁.1.1 * (B₁.1⁻¹.1 * B₂.1.1)) *ᵥ w = B₂.1.1 *ᵥ w
          rw [← Matrix.mul_assoc, sl3Four_mul_inv_val B₁.1, Matrix.one_mul]
        rw [← hB_pres B₁ (CMat *ᵥ u) (CMat *ᵥ v), hBC u, hBC v, hB_pres B₂ u v]
    have h0C2 : hermForm M (Bas 0) (CMat *ᵥ Bas 2) = 0 := by rw [← hC0, hC_pres, horth 0 2]; simp
    have h1C2 : hermForm M (Bas 1) (CMat *ᵥ Bas 2) = 0 := by rw [← hC1, hC_pres, horth 1 2]; simp
    let c := Bas.repr (CMat *ᵥ Bas 2)
    have hc_eq : CMat *ᵥ Bas 2 = c 0 • Bas 0 + c 1 • Bas 1 + c 2 • Bas 2 := by
      have hsr := (Bas.sum_repr (CMat *ᵥ Bas 2)).symm; rwa [Fin.sum_univ_three] at hsr
    have hc0 : c 0 = 0 := by
      have h := congrArg (hermForm M (Bas 0)) hc_eq
      rw [h0C2, hermForm_add_right, hermForm_add_right, hermForm_smul_right,
        hermForm_smul_right, hermForm_smul_right, horth 0 0, horth 0 1, horth 0 2] at h
      simpa using h.symm
    have hc1 : c 1 = 0 := by
      have h := congrArg (hermForm M (Bas 1)) hc_eq
      rw [h1C2, hermForm_add_right, hermForm_add_right, hermForm_smul_right,
        hermForm_smul_right, hermForm_smul_right, horth 1 0, horth 1 1, horth 1 2] at h
      simpa using h.symm
    have hC2 : CMat *ᵥ Bas 2 = c 2 • Bas 2 := by simpa [hc0, hc1] using hc_eq
    have hQCP : Q * CMat * P = Matrix.diagonal ![1, 1, c 2] := by
      have hcol : ∀ j : Fin 3,
          (Q * CMat * P) *ᵥ Pi.single j (1 : GF4) = Q *ᵥ (CMat *ᵥ Bas j) := fun j ↦ by
        rw [← Matrix.mulVec_mulVec, basisMatrix_mulVec_single Bas j, ← Matrix.mulVec_mulVec]
      ext i j; have hci := congrFun (hcol j) i
      rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul] at hci
      change (Q * CMat * P) i j = (Q *ᵥ (CMat *ᵥ Bas j)) i at hci; rw [hci]
      fin_cases j <;> dsimp
      · rw [hC0, invBasisMatrix_mulVec_basis Bas hQP 0]; fin_cases i <;> simp
      · rw [hC1, invBasisMatrix_mulVec_basis Bas hQP 1]; fin_cases i <;> simp
      · rw [hC2, Matrix.mulVec_smul, invBasisMatrix_mulVec_basis Bas hQP 2]
        fin_cases i <;> simp
    have hc2_eq : c 2 = 1 := by
      have hd := congrArg Matrix.det hQCP
      have hQP_det : Q.det * P.det = 1 := by rw [← Matrix.det_mul, hQP, Matrix.det_one]
      have h1 : (Q * CMat * P).det = 1 := by
        calc (Q * CMat * P).det = (Q.det * P.det) * CMat.det := by simp [Matrix.det_mul]; ring
          _ = 1 := by rw [hQP_det, C.2, one_mul]
      rw [h1, Matrix.det_diagonal, Fin.prod_univ_three] at hd; simpa using hd.symm
    have hC_one : CMat = 1 := by
      apply Matrix.toLin'.injective; apply Bas.ext; intro i
      fin_cases i <;> simp [Matrix.toLin'_apply, hC0, hC1, hC2, hc2_eq]
    exact Subtype.ext (inv_mul_eq_one.mp (Subtype.ext hC_one))
  have hψ_surj : Function.Surjective ψ := by
    rintro ⟨⟨v₀, hv₀⟩, ⟨⟨v₁, hv₁_ker⟩, hv₁⟩⟩
    have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by rw [h0] at hv₀; simp [hermForm, Function.comp_def] at hv₀
    obtain ⟨w₂, hw₂_mem, hw₂_ne⟩ := exists_ne_zero_of_finrank_pos
      (by rw [finrank_inf_ker_hermDual_eq_one hMA hv₀_ne hv₁_ker hv₁]; omega)
    have h01 : hermForm M v₀ v₁ = 0 := hv₁_ker; have h02 : hermForm M v₀ w₂ = 0 := hw₂_mem.1
    have h10 : hermForm M v₁ v₀ = 0 := by rw [hermForm_symm hM, h01, map_zero]
    have h20 : hermForm M w₂ v₀ = 0 := by rw [hermForm_symm hM, h02, map_zero]
    have h12 : hermForm M v₁ w₂ = 0 := hw₂_mem.2
    have h21 : hermForm M w₂ v₁ = 0 := by rw [hermForm_symm hM, h12, map_zero]
    have hw₂ : hermForm M w₂ w₂ = 1 :=
      hermForm_third_eq_one_of_orth hM hMA hv₀ hv₁ h01 h02 h12 hw₂_ne
    let V₀ : Mat3 := Matrix.of fun i j ↦ ![v₀, v₁, w₂] j i; let B₀Mat : Mat3 := V₀ * Q
    have hB₀_vec : ∀ j : Fin 3, B₀Mat *ᵥ Bas j = ![v₀, v₁, w₂] j := fun j ↦ by
      rw [← Matrix.mulVec_mulVec, invBasisMatrix_mulVec_basis Bas hQP j]
      ext i; simp [V₀, Matrix.mulVec_single]
    have horthV : ∀ i j : Fin 3,
        hermForm M (![v₀, v₁, w₂] i) (![v₀, v₁, w₂] j) = if i = j then 1 else 0 := fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [hv₀, hv₁, hw₂, h01, h10, h02, h20, h12, h21]
    have hB₀_mat := (hermForm_pres_iff_matrix_eq M B₀Mat).mp
      (hermForm_pres_of_orthonormal_basis_map M Bas horth B₀Mat ![v₀, v₁, w₂] hB₀_vec horthV)
    have hB₀_det : B₀Mat.det ≠ 0 := fun h0 ↦ by
      have hdetM : M.det ≠ 0 := fun hm0 ↦ zero_ne_one <| by
        have h1 := congrArg Matrix.det hMA
        rwa [Matrix.det_mul, Matrix.det_one, hm0, zero_mul] at h1
      have h1 := congrArg Matrix.det hB₀_mat; rw [Matrix.det_mul, Matrix.det_mul] at h1
      have hT0 : (B₀Matᵀ.map frob2).det = 0 := by
        change (frob2.toRingHom.mapMatrix (B₀Matᵀ)).det = 0
        rw [← RingHom.map_det, Matrix.det_transpose, h0, map_zero]
      rw [hT0, zero_mul, zero_mul] at h1; exact hdetM h1.symm
    let d : GF4 := (B₀Mat.det)⁻¹; let D : Mat3 := Matrix.diagonal ![1, 1, d]
    let BMat : Mat3 := V₀ * D * Q
    have hB_det : BMat.det = 1 := by
      have hB_eq : BMat = B₀Mat * (P * D * Q) := by
        calc BMat = V₀ * (Q * P) * D * Q := by rw [hQP, Matrix.mul_one]
          _ = B₀Mat * (P * D * Q) := by simp only [B₀Mat, Matrix.mul_assoc]
      have hPQ_det : P.det * Q.det = 1 := by rw [← Matrix.det_mul, hPQ, Matrix.det_one]
      have hD_det : D.det = d := by simp [D, Matrix.det_diagonal, Fin.prod_univ_three]
      simp only [hB_eq, Matrix.det_mul]
      calc B₀Mat.det * (P.det * D.det * Q.det) = B₀Mat.det * ((P.det * Q.det) * D.det) := by ring
        _ = 1 := by rw [hPQ_det, hD_det, one_mul, mul_inv_cancel₀ hB₀_det]
    have hB_vec : ∀ j : Fin 3, BMat *ᵥ Bas j = ![v₀, v₁, d • w₂] j := fun j ↦ by
      rw [← Matrix.mulVec_mulVec, invBasisMatrix_mulVec_basis Bas hQP j]
      ext i; fin_cases j <;> simp [V₀, D, Matrix.mulVec_single, mul_comm]
    have hd3 : frob2 d * d = 1 := by
      rw [frob2_apply, ← pow_succ]; exact galoisField_2_2_pow_3 (inv_ne_zero hB₀_det)
    have hdw2 : hermForm M (d • w₂) (d • w₂) = 1 := by
      have hf : frob2 ∘ (d • w₂) = frob2 d • (frob2 ∘ w₂) := by ext i; simp [map_mul]
      have hd_eq : hermForm M (d • w₂) (d • w₂) = (frob2 d * d) * hermForm M w₂ w₂ := by
        simp only [hermForm, hf, smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
        ring
      rw [hd_eq, hw₂, hd3, mul_one]
    have horthV' : ∀ i j : Fin 3,
        hermForm M (![v₀, v₁, d • w₂] i) (![v₀, v₁, d • w₂] j) = if i = j then 1 else 0 :=
      fun i j ↦ by
        have hdw20 : hermForm M (d • w₂) v₀ = 0 := by
          rw [hermForm_symm hM, hermForm_smul_right, h02, mul_zero, map_zero]
        have hdw21 : hermForm M (d • w₂) v₁ = 0 := by
          rw [hermForm_symm hM, hermForm_smul_right, h12, mul_zero, map_zero]
        fin_cases i <;> fin_cases j <;>
          simp [hv₀, hv₁, hdw2, h01, h10, hermForm_smul_right, h02, h12, hdw20, hdw21]
    let B : Pre := ⟨⟨BMat, hB_det⟩, (hermForm_pres_iff_matrix_eq M BMat).mp
      (hermForm_pres_of_orthonormal_basis_map M Bas horth BMat ![v₀, v₁, d • w₂] hB_vec horthV')⟩
    refine ⟨B, ?_⟩
    have hBe0 : B.1.1 *ᵥ Bas 0 = v₀ := by simpa using hB_vec 0
    have hBe1 : B.1.1 *ᵥ Bas 1 = v₁ := by simpa using hB_vec 1
    have hsnd : ∀ (u : Vec3) (hu : hermForm M u u = 1) (_ : u = v₀)
        (w : LinearMap.ker (hermDual M u)) (hw : hermForm M w.1 w.1 = 1) (_ : w.1 = v₁),
        (⟨w, hw⟩ : {v₁ : LinearMap.ker (hermDual M u) // hermForm M v₁.1 v₁.1 = 1}) ≍
          (⟨⟨v₁, hv₁_ker⟩, hv₁⟩ :
            {v₁ : LinearMap.ker (hermDual M v₀) // hermForm M v₁.1 v₁.1 = 1}) := by
      rintro _ _ rfl _ _ rfl; rfl
    exact Sigma.ext (Subtype.ext hBe0)
      (hsnd (B.1.1 *ᵥ Bas 0) (by rw [hB_pres B, horth 0 0]; simp) hBe0
        ⟨B.1.1 *ᵥ Bas 1, by
          change hermForm M (B.1.1 *ᵥ Bas 0) (B.1.1 *ᵥ Bas 1) = 0
          rw [hB_pres B, horth 0 1]; simp⟩
        (by rw [hB_pres B, horth 1 1]; simp) hBe1)
  have hT_card : Nat.card T = 216 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    have hfib : ∀ v₀ : {v : Vec3 // hermForm M v v = 1},
        Fintype.card {v₁ : LinearMap.ker (hermDual M v₀.1) // hermForm M v₁.1 v₁.1 = 1} = 6 :=
      fun v₀ ↦ by rw [← Nat.card_eq_fintype_card]; exact card_orthonormal_in_ker_dual hM hMA v₀.2
    simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
      card_aniso_hermForm_eq_36 M Bas horth]
  rw [Nat.card_congr (Equiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩), hT_card]

private lemma natCard_centralizer_PSL3Four_outer_eq (g : PSL3Four)
    (hg : g * graphFieldAutPSL3Four g = 1) :
    Nat.card {b : PSL3Four // b * g = g * graphFieldAutPSL3Four b} = 72 := by
  classical
  obtain ⟨A₀, rfl⟩ := QuotientGroup.mk_surjective g
  have hA₀_mem : A₀ * graphFieldAutSL3Four A₀ ∈ Subgroup.center SL3Four := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, ← graphFieldAutPSL3Four_mk]; exact hg
  obtain ⟨c, hcMat, hc0⟩ := (mem_center_SL3Four_iff _).mp hA₀_mem
  let cSL : SL3Four := scalarSL3Four c hc0
  let A : SL3Four := cSL * A₀
  have hAq : (QuotientGroup.mk A : PSL3Four) = QuotientGroup.mk A₀ :=
    scalar_mul_mk_SL3Four c hc0 A₀
  have hτ_cSL : (graphFieldAutSL3Four cSL).1 = c • (1 : Mat3) := by
    have hcSL_inv : cSL⁻¹.1 = c⁻¹ • (1 : Mat3) := by
      have h : cSL.1 * (c⁻¹ • (1 : Mat3)) = 1 := by
        change (c • (1 : Mat3)) * (c⁻¹ • 1) = 1
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hc0,
          one_smul]
      have h1 : cSL⁻¹.1 * (cSL.1 * (c⁻¹ • (1 : Mat3))) = cSL⁻¹.1 := by rw [h, Matrix.mul_one]
      rw [← Matrix.mul_assoc, sl3Four_inv_mul_val cSL, Matrix.one_mul] at h1; exact h1.symm
    rw [graphFieldAutSL3Four_apply, hcSL_inv]
    have hfc : frob2 c⁻¹ = c := by
      rw [frob2_apply, inv_pow]
      calc (c ^ 2)⁻¹ = c * (c ^ 3)⁻¹ := by field_simp [hc0]
        _ = c := by rw [galoisField_2_2_pow_3 hc0, inv_one, mul_one]
    ext i j; by_cases h : i = j <;> simp [h, hfc]
  have hA_herm : A.1 = (A.1ᵀ).map frob2 := by
    have hprod : A * graphFieldAutSL3Four A = 1 := Subtype.ext <| by
      rw [show A = cSL * A₀ from rfl, map_mul]
      change (cSL.1 * A₀.1) * ((graphFieldAutSL3Four cSL).1 * (graphFieldAutSL3Four A₀).1) = 1
      rw [hτ_cSL]
      change ((c • (1 : Mat3)) * A₀.1) * ((c • (1 : Mat3)) * (graphFieldAutSL3Four A₀).1) = 1
      simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, smul_smul]
      rw [show A₀.1 * (graphFieldAutSL3Four A₀).1 = c • 1 from hcMat, smul_smul, mul_assoc,
        ← pow_three, galoisField_2_2_pow_3 hc0, one_smul]
    have hA_eq : A = graphFieldAutSL3Four A⁻¹ := by
      rw [inv_eq_of_mul_eq_one_right hprod, graphFieldAutSL3Four_apply_apply A]
    have hval := congrArg Subtype.val hA_eq; rwa [graphFieldAutSL3Four_apply, inv_inv] at hval
  let M : Mat3 := A⁻¹.1
  have hAM : A.1 * M = 1 := sl3Four_mul_inv_val A; have hMA : M * A.1 = 1 := sl3Four_inv_mul_val A
  have hM_herm : (Mᵀ).map frob2 = M := by
    have h1 : ((A.1 * M)ᵀ).map frob2 = 1 := by rw [hAM, Matrix.transpose_one, map_frob2_one]
    rw [Matrix.transpose_mul, Matrix.map_mul, ← hA_herm] at h1
    have h2 : (Mᵀ.map frob2 * A.1) * M = M := by rw [h1, Matrix.one_mul]
    rwa [Matrix.mul_assoc, hAM, Matrix.mul_one] at h2
  let Sset : Set PSL3Four :=
    {b | b * QuotientGroup.mk A₀ = QuotientGroup.mk A₀ * graphFieldAutPSL3Four b}
  have hPre_iff : ∀ B : SL3Four, (QuotientGroup.mk B : PSL3Four) ∈ Sset ↔
      (B.1ᵀ.map frob2) * M * B.1 = M := fun B ↦ by
    have hBM_iff : B.1 * A.1 * (B.1ᵀ.map frob2) = A.1 ↔ (B.1ᵀ.map frob2) * M * B.1 = M := by
      refine ⟨fun heq ↦ ?_, fun hBM ↦ ?_⟩
      · have h2 : B.1ᵀ.map frob2 = M * (B⁻¹.1 * A.1) := by
          have h1 := congrArg (fun X ↦ M * (B⁻¹.1 * X)) heq
          rwa [← Matrix.mul_assoc B⁻¹.1, ← Matrix.mul_assoc B⁻¹.1, sl3Four_inv_mul_val B,
            Matrix.one_mul, ← Matrix.mul_assoc M, hMA, Matrix.one_mul] at h1
        calc (B.1ᵀ.map frob2) * M * B.1 = M * B⁻¹.1 * (A.1 * M) * B.1 := by
              rw [h2]; simp [Matrix.mul_assoc]
          _ = M := by
              rw [hAM, Matrix.mul_one, Matrix.mul_assoc, sl3Four_inv_mul_val B, Matrix.mul_one]
      · have h2 : B.1ᵀ.map frob2 = M * (B⁻¹.1 * A.1) := by
          have h1 := congrArg (fun X ↦ X * (B⁻¹.1 * A.1)) hBM
          calc B.1ᵀ.map frob2 = (B.1ᵀ.map frob2 * M) * (B.1 * B⁻¹.1) * A.1 := by
                rw [sl3Four_mul_inv_val B, Matrix.mul_one, Matrix.mul_assoc, hMA, Matrix.mul_one]
            _ = M * (B⁻¹.1 * A.1) := by simpa only [Matrix.mul_assoc] using h1
        calc B.1 * A.1 * (B.1ᵀ.map frob2) = B.1 * (A.1 * M) * B⁻¹.1 * A.1 := by
              rw [h2]; simp only [Matrix.mul_assoc]
          _ = A.1 := by rw [hAM, Matrix.mul_one, sl3Four_mul_inv_val B, Matrix.one_mul]
    rw [← hBM_iff]; refine ⟨fun hB ↦ ?_, fun heq ↦ ?_⟩
    · have hmem : (QuotientGroup.mk B : PSL3Four) * QuotientGroup.mk A =
          QuotientGroup.mk A * graphFieldAutPSL3Four (QuotientGroup.mk B) := by
        simpa [Sset, hAq] using hB
      have hq : (QuotientGroup.mk (B * A * (graphFieldAutSL3Four B)⁻¹ * A⁻¹) : PSL3Four) = 1 := by
        simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, ← graphFieldAutPSL3Four_mk]
        rw [hmem]; group
      rw [QuotientGroup.eq_one_iff] at hq
      obtain ⟨μ, hμMat, hμ0⟩ := (mem_center_SL3Four_iff _).mp hq
      have heq : B.1 * A.1 * (B.1ᵀ.map frob2) = μ • A.1 := by
        have h1 : (B.1 * A.1 * ((graphFieldAutSL3Four B)⁻¹).1) * A⁻¹.1 = μ • 1 := hμMat
        rw [graphFieldAutSL3Four_inv_val B] at h1
        have h2 := congrArg (· * A.1) h1
        rwa [Matrix.mul_assoc, hMA, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul] at h2
      have hμ1 : μ = 1 := by
        have hdag := congrArg (fun X : Mat3 ↦ (Xᵀ).map frob2) heq
        have hlhs : ((B.1 * A.1 * (B.1ᵀ.map frob2))ᵀ).map frob2 =
            B.1 * A.1 * (B.1ᵀ.map frob2) := by
          rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.map_mul, Matrix.map_mul, ← hA_herm,
            Matrix.mul_assoc, show ((B.1ᵀ.map frob2)ᵀ).map frob2 = B.1 by ext i j; simp]
        have hrhs : ((μ • A.1)ᵀ).map frob2 = frob2 μ • A.1 := by
          ext i j; simp only [Matrix.map_apply, Matrix.transpose_apply, Matrix.smul_apply,
            smul_eq_mul, map_mul]
          have hAij := congrArg (fun X : Mat3 ↦ X i j) hA_herm
          simp only [Matrix.map_apply, Matrix.transpose_apply] at hAij; rw [← hAij]
        rw [hlhs, hrhs, heq] at hdag
        have hA_ne0 : A.1 ≠ 0 := fun h0 ↦ by
          have hdet := A.2; rw [h0, Matrix.det_zero] at hdet; exact zero_ne_one hdet
        have hμ_frob : μ = frob2 μ := sub_eq_zero.mp
          ((smul_eq_zero.mp (by rw [sub_smul, hdag, sub_self])).resolve_right hA_ne0)
        rw [frob2_apply, pow_two] at hμ_frob
        exact mul_right_cancel₀ hμ0 (by simpa using hμ_frob.symm)
      rwa [hμ1, one_smul] at heq
    · have hSL : B * A = A * graphFieldAutSL3Four B := mul_inv_eq_iff_eq_mul.mp <| Subtype.ext <| by
        change B.1 * A.1 * ((graphFieldAutSL3Four B)⁻¹).1 = A.1
        rwa [graphFieldAutSL3Four_inv_val B]
      have hq : (QuotientGroup.mk B : PSL3Four) * QuotientGroup.mk A =
          QuotientGroup.mk A * graphFieldAutPSL3Four (QuotientGroup.mk B) := by
        calc (QuotientGroup.mk B : PSL3Four) * QuotientGroup.mk A
            = QuotientGroup.mk (B * A) := (QuotientGroup.mk_mul _ B A).symm
          _ = QuotientGroup.mk (A * graphFieldAutSL3Four B) := congrArg QuotientGroup.mk hSL
          _ = QuotientGroup.mk A * graphFieldAutPSL3Four (QuotientGroup.mk B) := by
              rw [QuotientGroup.mk_mul _ A (graphFieldAutSL3Four B), ← graphFieldAutPSL3Four_mk]
      rw [hAq] at hq; exact hq
  have heq_pre : Nat.card {B : SL3Four // (QuotientGroup.mk B : PSL3Four) ∈ Sset} = 216 := by
    have eqv : {B : SL3Four // (QuotientGroup.mk B : PSL3Four) ∈ Sset} ≃
        {B : SL3Four // (B.1ᵀ.map frob2) * M * B.1 = M} :=
      ⟨fun B ↦ ⟨B.1, (hPre_iff B.1).mp B.2⟩, fun B ↦ ⟨B.1, (hPre_iff B.1).mpr B.2⟩,
        fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
    rw [Nat.card_congr eqv, card_hermitian_isom_SL3Four_eq_216 hM_herm hMA]
  have h3 := card_preimage_eq_of_center_SL3Four Sset; rw [heq_pre] at h3
  change Nat.card Sset = 72; omega

private lemma natCard_centralizer_L3FourExt2_of_witness
    (x y₀ : L3FourExt2) (hy₀_mem : y₀ ∈ Subgroup.centralizer ({x} : Set L3FourExt2))
    (hy₀_right : y₀.right = Multiplicative.ofAdd (1 : ZMod 2))
    {k : ℕ} (hker_card : Nat.card (SemidirectProduct.rightHom.comp
      (Subgroup.centralizer ({x} : Set L3FourExt2)).subtype).ker = k) :
    Nat.card (Subgroup.centralizer ({x} : Set L3FourExt2)) = k * 2 := by
  let C := Subgroup.centralizer ({x} : Set L3FourExt2)
  let πC : C →* Multiplicative (ZMod 2) := SemidirectProduct.rightHom.comp C.subtype
  have hsurj : Function.Surjective πC := fun z ↦ by
    obtain ⟨r, rfl⟩ := Multiplicative.ofAdd.surjective z
    fin_cases r; exacts [⟨1, rfl⟩, ⟨⟨y₀, hy₀_mem⟩, hy₀_right⟩]
  have hidx : πC.ker.index = 2 := by
    rw [Subgroup.index_eq_card,
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective πC hsurj).toEquiv,
      Nat.card_eq_fintype_card]; decide
  have hmul := Subgroup.card_mul_index πC.ker
  change Nat.card πC.ker * πC.ker.index = Nat.card C at hmul
  rw [hker_card, hidx] at hmul; exact hmul.symm

/-- Under standard Lean axioms: every inner involution in `PaperLib.SporadicMaximal.L3FourExt2`
($\mathrm{L}_3(4){:}2_1$) has centralizer order $128$. -/
theorem natCard_centralizer_eq_128_of_right_eq_one_L3FourExt2
    (x : L3FourExt2) (hx : orderOf x = 2) (hinner : x.right = 1) :
    Nat.card (Subgroup.centralizer ({x} : Set L3FourExt2)) = 128 := by
  classical
  let C := Subgroup.centralizer ({x} : Set L3FourExt2)
  let πC : C →* Multiplicative (ZMod 2) := SemidirectProduct.rightHom.comp C.subtype
  have hx_inl : x = SemidirectProduct.inl x.left := by ext <;> simp [hinner]
  have hord_l : orderOf x.left = 2 := by
    rwa [hx_inl, orderOf_injective SemidirectProduct.inl SemidirectProduct.inl_injective] at hx
  obtain ⟨hC_PSL, ⟨b₀, hb₀⟩⟩ := natCard_centralizer_PSL3Four_inner_eq x.left hord_l
  have hker_equiv : πC.ker ≃ Subgroup.centralizer ({x.left} : Set PSL3Four) :=
    { toFun := fun y ↦ ⟨y.1.1.left, Subgroup.mem_centralizer_singleton_iff.mpr <| by
        have hyr : y.1.1.right = 1 := y.2
        have hl := congrArg SemidirectProduct.left (y.1.2 x (Set.mem_singleton x))
        exact (by simpa [SemidirectProduct.mul_left, hinner, hyr] using hl :
          x.left * y.1.1.left = y.1.1.left * x.left).symm⟩
      invFun := fun b ↦ ⟨⟨⟨b.1, 1⟩, Subgroup.mem_centralizer_singleton_iff.mpr <| by
        have hcomm : b.1 * x.left = x.left * b.1 :=
          (Subgroup.mem_centralizer_singleton_iff.mp b.2).eq
        ext <;> simp [SemidirectProduct.mul_left, hinner, hcomm]⟩, rfl⟩
      left_inv := fun y ↦ Subtype.ext <| Subtype.ext <| by
        ext; exacts [rfl, (y.2 : y.1.1.right = 1).symm]
      right_inv := fun _ ↦ Subtype.ext rfl }
  let y₀ : L3FourExt2 := ⟨b₀, Multiplicative.ofAdd (1 : ZMod 2)⟩
  have hy₀_mem : y₀ ∈ C := Subgroup.mem_centralizer_singleton_iff.mpr <| by
    ext; exacts [by simpa [y₀, SemidirectProduct.mul_left, hinner] using hb₀.symm,
      by simp [y₀, hinner]]
  exact natCard_centralizer_L3FourExt2_of_witness x y₀ hy₀_mem rfl
    ((Nat.card_congr hker_equiv).trans hC_PSL)

/-- Under standard Lean axioms: every outer involution in `PaperLib.SporadicMaximal.L3FourExt2`
($\mathrm{L}_3(4){:}2_1$) has centralizer order $144$. -/
theorem natCard_centralizer_eq_144_of_right_ne_one_L3FourExt2
    (x : L3FourExt2) (hx : orderOf x = 2) (houter : x.right ≠ 1) :
    Nat.card (Subgroup.centralizer ({x} : Set L3FourExt2)) = 144 := by
  classical
  let C := Subgroup.centralizer ({x} : Set L3FourExt2)
  let πC : C →* Multiplicative (ZMod 2) := SemidirectProduct.rightHom.comp C.subtype
  have hx2 : x * x = 1 := by have h := pow_orderOf_eq_one x; rwa [hx, pow_two] at h
  have hxr : x.right = Multiplicative.ofAdd (1 : ZMod 2) := by
    obtain ⟨r, hr⟩ := Multiplicative.ofAdd.surjective x.right
    fin_cases r; exacts [absurd hr.symm houter, hr.symm]
  have hx_outer : x.left * graphFieldAutPSL3Four x.left = 1 := by
    have hl := congrArg SemidirectProduct.left hx2
    simpa [SemidirectProduct.mul_left, hxr] using hl
  have hker_equiv : πC.ker ≃ {b : PSL3Four // b * x.left = x.left * graphFieldAutPSL3Four b} :=
    { toFun := fun y ↦ ⟨y.1.1.left, by
        have hyr : y.1.1.right = 1 := y.2
        have hl := congrArg SemidirectProduct.left (y.1.2 x (Set.mem_singleton x))
        exact (by simpa [SemidirectProduct.mul_left, hxr, hyr] using hl :
          x.left * graphFieldAutPSL3Four y.1.1.left = y.1.1.left * x.left).symm⟩
      invFun := fun b ↦ ⟨⟨⟨b.1, 1⟩, Subgroup.mem_centralizer_singleton_iff.mpr <| by
        ext <;> simp [SemidirectProduct.mul_left, hxr, b.2]⟩, rfl⟩
      left_inv := fun y ↦ Subtype.ext <| Subtype.ext <| by
        ext; exacts [rfl, (y.2 : y.1.1.right = 1).symm]
      right_inv := fun _ ↦ Subtype.ext rfl }
  exact natCard_centralizer_L3FourExt2_of_witness x x
    (Subgroup.mem_centralizer_singleton_iff.mpr rfl) hxr
    ((Nat.card_congr hker_equiv).trans (natCard_centralizer_PSL3Four_outer_eq x.left hx_outer))

/-- Under standard Lean axioms: every involution in `PaperLib.SporadicMaximal.L3FourExt2`
($\mathrm{L}_3(4){:}2_1$) has centralizer order at most $144$. -/
theorem natCard_centralizer_le_144_L3FourExt2 (x : L3FourExt2) (hx : orderOf x = 2) :
    Nat.card (Subgroup.centralizer ({x} : Set L3FourExt2)) ≤ 144 := by
  by_cases h : x.right = 1
  · rw [natCard_centralizer_eq_128_of_right_eq_one_L3FourExt2 x hx h]; omega
  · rw [natCard_centralizer_eq_144_of_right_ne_one_L3FourExt2 x hx h]

-- Non-vacuity witnesses under standard Lean axioms: inner (128) and outer (144) involutions.
example : ∃ x : L3FourExt2, x.right = 1 ∧ orderOf x = 2 ∧
    Nat.card (Subgroup.centralizer ({x} : Set L3FourExt2)) = 128 := by
  let A : SL3Four := ⟨1 + Matrix.single 0 2 (1 : GF4), det_one_add_single_ne 0 2 (by decide)⟩
  have hA2 : A ^ 2 = 1 := Subtype.ext <| by
    rw [pow_two]; change (1 + Matrix.single (0 : Fin 3) 2 (1 : GF4)) *
      (1 + Matrix.single (0 : Fin 3) 2 (1 : GF4)) = 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.single_apply,
      Fin.sum_univ_three, galoisField_2_2_char_two]
  have hAne : (QuotientGroup.mk A : PSL3Four) ≠ 1 := fun h1 ↦ by
    obtain ⟨c, hc, _⟩ := (mem_center_SL3Four_iff A).mp ((QuotientGroup.eq_one_iff A).mp h1)
    have h02 := congrArg (fun M : Mat3 ↦ M 0 2) hc; simp [A] at h02
  let g : PSL3Four := QuotientGroup.mk A
  have hg2 : g ^ 2 = 1 := by rw [← QuotientGroup.mk_pow, hA2, QuotientGroup.mk_one]
  let x : L3FourExt2 := SemidirectProduct.inl g
  have hord_x : orderOf x = 2 := by
    rw [orderOf_injective SemidirectProduct.inl SemidirectProduct.inl_injective]
    exact orderOf_eq_prime hg2 hAne
  exact ⟨x, rfl, hord_x, natCard_centralizer_eq_128_of_right_eq_one_L3FourExt2 x hord_x rfl⟩

example :
    orderOf (⟨1, Multiplicative.ofAdd (1 : ZMod 2)⟩ : L3FourExt2) = 2 ∧
      Nat.card (Subgroup.centralizer
        ({(⟨1, Multiplicative.ofAdd (1 : ZMod 2)⟩ : L3FourExt2)} : Set L3FourExt2)) = 144 := by
  let x : L3FourExt2 := ⟨1, Multiplicative.ofAdd (1 : ZMod 2)⟩
  have hne : x ≠ 1 := fun h ↦ one_ne_zero (Multiplicative.ofAdd.injective
    ((congrArg SemidirectProduct.right h).trans
      (show (1 : Multiplicative (ZMod 2)) = Multiplicative.ofAdd 0 from rfl)))
  have hx2 : x ^ 2 = 1 := by
    rw [pow_two]; ext; · simp [x, SemidirectProduct.mul_left]
    · exact congrArg Multiplicative.ofAdd (by decide : (1 : ZMod 2) + 1 = 0)
  have hord : orderOf x = 2 := orderOf_eq_prime hx2 hne
  have hxr : x.right ≠ 1 := fun h ↦ hne (SemidirectProduct.ext (by simp [x]) h)
  exact ⟨hord, natCard_centralizer_eq_144_of_right_ne_one_L3FourExt2 x hord hxr⟩

end L3FourExt2

end PaperLib.SporadicMaximal
