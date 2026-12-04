module

public import Mathlib.Algebra.Field.ZMod
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.Equivalence

import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.Coding.CharacterSum

/-!
# MacWilliams Extension Theorem

Any Hamming-weight-preserving linear map `f g : V →ₗ[F] (ι → F)` (or weight-preserving linear
equivalence `C₁ ≃ₗ[F] C₂` between linear codes) extends to an ambient monomial equivalence
`monomialEquiv u e` of `ι → F`. Over finite fields
(`exists_monomialEquiv_of_forall_hammingNorm_eq`), we prove this unconditionally via the Ward–Wood
character-sum method (`AddChar.FiniteField.primitiveChar` and `AddChar.sum_apply_dotProduct`) after
`LinearMap.ker f ⊓ LinearMap.ker g`. Over infinite and arbitrary fields
(`exists_monomialEquiv_of_forall_hammingNorm_eq_field`), we prove the Bogart–Goldberg–Gordon
hyperplane-avoidance theorem. We also give a concrete `[3, 2, 2]` witness over `ZMod 3` and
sharpness counterexamples over `ℤ`, `ℚ(√(-1))`, and `[4, 2, 3]` MDS codes over `ℚ`.

## References

* F. J. MacWilliams, *Combinatorial problems of elementary abelian groups*, Ph.D. thesis,
  Harvard University (1962).
* K. P. Bogart, D. Goldberg, and J. Gordon, *An elementary proof of the MacWilliams theorem on
  equivalence of codes*, Information and Control **37** (1978), 19–22.
* H. N. Ward and J. A. Wood, *Characters and the equivalence of codes*, Journal of Combinatorial
  Theory, Series A **73** (1996), 348–352.
-/

public section

open Finset Function TauCeti

namespace PaperLib.InformationTheory

/-! ### Reduction to finite-dimensional coordinate spaces -/

section Reduction

private lemma exists_monomialEquiv_of_fin_reduction
    {F V ι : Type*} [Field F] [DecidableEq F] [AddCommGroup V] [Module F V] [Fintype ι]
    (f g : V →ₗ[F] (ι → F))
    (hwt : ∀ v : V, hammingNorm (f v) = hammingNorm (g v))
    (hfin : ∀ (m : ℕ) (F₀ G₀ : (Fin m → F) →ₗ[F] (ι → F)),
      (∀ x : Fin m → F, hammingNorm (F₀ x) = hammingNorm (G₀ x)) →
      ∃ (u : ι → Fˣ) (e : Equiv.Perm ι), ∀ x : Fin m → F, G₀ x = monomialEquiv u e (F₀ x)) :
    ∃ (u : ι → Fˣ) (e : Equiv.Perm ι), ∀ v : V, g v = monomialEquiv u e (f v) := by
  let K : Submodule F V := LinearMap.ker f ⊓ LinearMap.ker g
  let f' : (V ⧸ K) →ₗ[F] (ι → F) := K.liftQ f inf_le_left
  let g' : (V ⧸ K) →ₗ[F] (ι → F) := K.liftQ g inf_le_right
  have hinj : Function.Injective (LinearMap.prod f' g') := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro q hq
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective K q
    rw [LinearMap.mem_ker, LinearMap.prod_apply, Prod.mk_eq_zero] at hq
    exact (Submodule.Quotient.mk_eq_zero K).mpr ⟨hq.1, hq.2⟩
  have hfd : FiniteDimensional F (V ⧸ K) := FiniteDimensional.of_injective _ hinj
  let m : ℕ := Module.finrank F (V ⧸ K)
  let eW : (Fin m → F) ≃ₗ[F] (V ⧸ K) := (Module.finBasis F (V ⧸ K)).equivFun.symm
  let F₀ : (Fin m → F) →ₗ[F] (ι → F) := f'.comp eW.toLinearMap
  let G₀ : (Fin m → F) →ₗ[F] (ι → F) := g'.comp eW.toLinearMap
  have hwt₀ : ∀ x : Fin m → F, hammingNorm (F₀ x) = hammingNorm (G₀ x) := by
    intro x
    obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective K (eW x)
    have h1 : F₀ x = f v := by simp [F₀, f', ← hv]
    have h2 : G₀ x = g v := by simp [G₀, g', ← hv]
    rw [h1, h2, hwt v]
  obtain ⟨u, e, hue⟩ := hfin m F₀ G₀ hwt₀
  refine ⟨u, e, fun v ↦ ?_⟩
  let x : Fin m → F := eW.symm (K.mkQ v)
  have hfx : F₀ x = f v := by simp [F₀, f', x]
  have hgx : G₀ x = g v := by simp [G₀, g', x]
  rw [← hfx, ← hgx, hue x]

private lemma linearMap_fin_apply_eq_dotProduct
    {F ι : Type*} [Field F] {m : ℕ} (F₀ : (Fin m → F) →ₗ[F] (ι → F)) (x : Fin m → F) (i : ι) :
    F₀ x i = (fun j ↦ F₀ (Pi.single j 1) i) ⬝ᵥ x := by
  have hx : x = ∑ j : Fin m, x j • Pi.single j (1 : F) := by ext k; simp [Pi.single_apply]
  calc
    F₀ x i = F₀ (∑ j : Fin m, x j • Pi.single j (1 : F)) i := by conv_lhs => rw [hx]
    _ = ∑ j : Fin m, x j * F₀ (Pi.single j (1 : F)) i := by
        simp [map_sum, map_smul, Finset.sum_apply, smul_eq_mul]
    _ = ∑ j : Fin m, F₀ (Pi.single j (1 : F)) i * x j :=
        Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    _ = (fun j ↦ F₀ (Pi.single j 1) i) ⬝ᵥ x := rfl

private lemma exists_monomialEquiv_of_fiber_card_eq
    {F ι Q : Type*} [Field F] [Fintype ι] [DecidableEq Q] {m : ℕ}
    (F₀ G₀ : (Fin m → F) →ₗ[F] (ι → F)) (π : (Fin m → F) → Q)
    (hsmul : ∀ w₁ w₂ : Fin m → F, π w₁ = π w₂ → ∃ u : Fˣ, (u : F) • w₁ = w₂)
    (hcard : ∀ c : Q,
      (Finset.univ.filter fun i : ι ↦ π (fun j ↦ F₀ (Pi.single j 1) i) = c).card =
        (Finset.univ.filter fun j : ι ↦ π (fun k ↦ G₀ (Pi.single k 1) j) = c).card) :
    ∃ (u : ι → Fˣ) (e : Equiv.Perm ι), ∀ x : Fin m → F, G₀ x = monomialEquiv u e (F₀ x) := by
  let a : ι → (Fin m → F) := fun i j ↦ F₀ (Pi.single j 1) i
  let b : ι → (Fin m → F) := fun i j ↦ G₀ (Pi.single j 1) i
  let φ : ∀ c : Q, {i : ι // π (a i) = c} ≃ {j : ι // π (b j) = c} := fun c ↦
    Fintype.equivOfCardEq (by simpa [Fintype.card_subtype] using hcard c)
  let sigmaFiber : ∀ (f : ι → Q), (Σ c : Q, {i : ι // f i = c}) ≃ ι := fun f ↦
    ⟨fun x ↦ x.2.1, fun i ↦ ⟨f i, ⟨i, rfl⟩⟩, fun ⟨_, _, rfl⟩ ↦ rfl, fun _ ↦ rfl⟩
  let e : Equiv.Perm ι :=
    (sigmaFiber (fun i ↦ π (a i))).symm.trans
      ((Equiv.sigmaCongrRight φ).trans (sigmaFiber (fun j ↦ π (b j))))
  have hex : ∀ i : ι, ∃ u : Fˣ, (u : F) • a i = b (e i) :=
    fun i ↦ hsmul (a i) (b (e i)) (φ (π (a i)) ⟨i, rfl⟩).2.symm
  let u : ι → Fˣ := fun i ↦ Classical.choose (hex i)
  have hu : ∀ i : ι, b (e i) = (u i : F) • a i := fun i ↦ (Classical.choose_spec (hex i)).symm
  refine ⟨u, e, fun x ↦ ?_⟩
  ext j
  rw [monomialEquiv_apply, linearMap_fin_apply_eq_dotProduct F₀,
    linearMap_fin_apply_eq_dotProduct G₀]
  change b j ⬝ᵥ x = (u (e.symm j) : F) * (a (e.symm j) ⬝ᵥ x)
  have hj := hu (e.symm j)
  rw [Equiv.apply_symm_apply] at hj
  rw [hj, smul_dotProduct, smul_eq_mul]

end Reduction

/-! ### Finite-field character-sum proof -/

section FiniteFieldProof

private lemma sum_units_primitiveChar
    {F S : Type*} [Field F] [Fintype F] [DecidableEq F] [CommRing S] [IsDomain S]
    {ψ : AddChar F S} (hψ : ψ.IsPrimitive) (t : F) :
    (∑ c : Fˣ, ψ ((c : F) * t)) =
      if t = 0 then (Fintype.card F : S) - 1 else (-1 : S) := by
  split_ifs with ht
  · simp only [ht, mul_zero, AddChar.map_zero_eq_one, sum_const, card_univ, nsmul_eq_mul, mul_one,
      Fintype.card_units]
    rw [Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  · have hsum0 : ∑ z : F, ψ z = 0 :=
      AddChar.sum_eq_zero_of_ne_one (by simpa [AddChar.mulShift_one] using hψ one_ne_zero)
    have hsplit : ∑ z : F, ψ z = ψ 0 + ∑ z ∈ Finset.univ.erase (0 : F), ψ z :=
      (Finset.add_sum_erase Finset.univ ψ (Finset.mem_univ (0 : F))).symm
    have hbij : ∑ c : Fˣ, ψ ((c : F) * t) = ∑ z ∈ Finset.univ.erase (0 : F), ψ z := by
      refine Finset.sum_bij (fun (c : Fˣ) _ ↦ (c : F) * t)
        (fun c _ ↦ Finset.mem_erase.mpr ⟨mul_ne_zero c.ne_zero ht, Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ Units.ext (mul_right_cancel₀ ht h))
        (fun z hz ↦ ⟨Units.mk0 (z * t⁻¹) (mul_ne_zero (Finset.mem_erase.mp hz).1
          (inv_ne_zero ht)), Finset.mem_univ _, by simp [inv_mul_cancel_right₀ ht z]⟩)
        (fun _ _ ↦ rfl)
    rw [hsum0, AddChar.map_zero_eq_one, ← hbij] at hsplit
    exact eq_neg_of_add_eq_zero_right hsplit.symm

private lemma dotProduct_neg_add_smul {F : Type*} [Field F] {m : ℕ}
    (c : F) (w y x : Fin m → F) :
    -(y ⬝ᵥ x) + c * (w ⬝ᵥ x) = (c • w - y) ⬝ᵥ x := by
  rw [sub_dotProduct, smul_dotProduct, smul_eq_mul]
  ring

private lemma fin_character_orbit_count_with_char
    {F S ι : Type*} [Field F] [Finite F] [DecidableEq F] [CommRing S] [IsDomain S] [CharZero S]
    [Fintype ι] {m : ℕ} {ψ : AddChar F S} (hψ : ψ.IsPrimitive)
    (F₀ G₀ : (Fin m → F) →ₗ[F] (ι → F))
    (hwt : ∀ x : Fin m → F, hammingNorm (F₀ x) = hammingNorm (G₀ x)) :
    ∃ (u : ι → Fˣ) (e : Equiv.Perm ι), ∀ x : Fin m → F, G₀ x = monomialEquiv u e (F₀ x) := by
  have hfinF : Fintype F := Fintype.ofFinite F
  let a : ι → (Fin m → F) := fun i j ↦ F₀ (Pi.single j 1) i
  let b : ι → (Fin m → F) := fun i j ↦ G₀ (Pi.single j 1) i
  let q : S := (Fintype.card F : S)
  have hinner : ∀ x : Fin m → F,
      (∑ i : ι, ∑ c : Fˣ, ψ ((c : F) * (a i ⬝ᵥ x))) =
        ∑ i : ι, ∑ c : Fˣ, ψ ((c : F) * (b i ⬝ᵥ x)) := by
    intro x
    have hsum_eq : ∀ (H : (Fin m → F) →ₗ[F] (ι → F)) (w : ι → Fin m → F),
        (∀ x i, H x i = w i ⬝ᵥ x) →
        (∑ i : ι, ∑ c : Fˣ, ψ ((c : F) * (w i ⬝ᵥ x))) =
          (Fintype.card ι : S) * (q - 1) - (hammingNorm (H x) : S) * q := by
      intro H w hw
      have hterm : ∀ i : ι,
          (∑ c : Fˣ, ψ ((c : F) * (w i ⬝ᵥ x))) =
            (q - 1) - (if w i ⬝ᵥ x ≠ 0 then q else 0) := by
        intro i
        rw [sum_units_primitiveChar hψ (w i ⬝ᵥ x)]
        by_cases h : w i ⬝ᵥ x = 0 <;> simp [h, q]
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← mul_sub]
      congr 1
      have hsupp : (Finset.univ.filter fun i : ι ↦ w i ⬝ᵥ x ≠ 0).card = hammingNorm (H x) := by
        classical
        rw [hammingNorm_eq_card_toFinset_support]
        congr 1; ext i; simp [hw x i]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hsupp]
    rw [hsum_eq F₀ a (linearMap_fin_apply_eq_dotProduct F₀),
      hsum_eq G₀ b (linearMap_fin_apply_eq_dotProduct G₀), hwt x]
  have hpoint : ∀ y : Fin m → F,
      (Finset.univ.filter fun p : ι × Fˣ ↦ (p.2 : F) • a p.1 = y).card =
        (Finset.univ.filter fun p : ι × Fˣ ↦ (p.2 : F) • b p.1 = y).card := by
    intro y
    have hfour : ∀ w : ι → (Fin m → F),
        (∑ x : Fin m → F, ψ (-(y ⬝ᵥ x)) * ∑ i : ι, ∑ c : Fˣ, ψ ((c : F) * (w i ⬝ᵥ x))) =
          ((Finset.univ.filter fun p : ι × Fˣ ↦ (p.2 : F) • w p.1 = y).card : S) * q ^ m := by
      intro w
      calc
        (∑ x : Fin m → F, ψ (-(y ⬝ᵥ x)) * ∑ i : ι, ∑ c : Fˣ, ψ ((c : F) * (w i ⬝ᵥ x)))
          = ∑ x : Fin m → F, ∑ i : ι, ∑ c : Fˣ, ψ (((c : F) • w i - y) ⬝ᵥ x) := by
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun c _ ↦ ?_
              rw [← AddChar.map_add_eq_mul ψ (-(y ⬝ᵥ x)) ((c : F) * (w i ⬝ᵥ x)),
                dotProduct_neg_add_smul]
        _ = ∑ i : ι, ∑ x : Fin m → F, ∑ c : Fˣ, ψ (((c : F) • w i - y) ⬝ᵥ x) :=
              Finset.sum_comm
        _ = ∑ i : ι, ∑ c : Fˣ, ∑ x : Fin m → F, ψ (((c : F) • w i - y) ⬝ᵥ x) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ i : ι, ∑ c : Fˣ, (if (c : F) • w i = y then q ^ m else 0) := by
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
              rw [AddChar.sum_apply_dotProduct hψ ((c : F) • w i - y)]
              simp [sub_eq_zero, q]
        _ = ∑ p : ι × Fˣ, (if (p.2 : F) • w p.1 = y then q ^ m else 0) :=
              (Fintype.sum_prod_type
                (fun p : ι × Fˣ ↦ if (p.2 : F) • w p.1 = y then q ^ m else 0)).symm
        _ = ((Finset.univ.filter fun p : ι × Fˣ ↦ (p.2 : F) • w p.1 = y).card : S) * q ^ m := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have heq := Finset.sum_congr rfl (fun x (_ : x ∈ Finset.univ) ↦
      congrArg (ψ (-(y ⬝ᵥ x)) * ·) (hinner x))
    rw [hfour a, hfour b] at heq
    exact Nat.cast_injective
      (mul_right_cancel₀ (pow_ne_zero m (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)) heq)
  classical
  let rel : Setoid (Fin m → F) := MulAction.orbitRel Fˣ (Fin m → F)
  let π : (Fin m → F) → Quotient rel := Quotient.mk rel
  refine exists_monomialEquiv_of_fiber_card_eq F₀ G₀ π
    (fun _ _ h ↦ by obtain ⟨u, rfl⟩ := Quotient.exact h.symm; exact ⟨u, rfl⟩) (fun c₀ ↦ ?_)
  induction c₀ using Quotient.inductionOn with
  | h y =>
    let O : Finset (Fin m → F) := Finset.univ.filter fun z ↦ π z = π y
    have hfiber : ∀ w : ι → (Fin m → F),
        (∑ z ∈ O, (Finset.univ.filter fun p : ι × Fˣ ↦ (p.2 : F) • w p.1 = z).card) =
          (Finset.univ.filter fun i : ι ↦ π (w i) = π y).card * Fintype.card Fˣ := by
      intro w
      let P : Finset (ι × Fˣ) := Finset.univ.filter fun p ↦ π ((p.2 : F) • w p.1) = π y
      have hsumP : P.card =
          ∑ z ∈ O, (Finset.univ.filter fun p : ι × Fˣ ↦ (p.2 : F) • w p.1 = z).card := by
        rw [Finset.card_eq_sum_card_fiberwise (f := fun p : ι × Fˣ ↦ (p.2 : F) • w p.1) (t := O)]
        · refine Finset.sum_congr rfl fun z hz ↦ ?_
          congr 1; ext p
          simp only [P, O, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hz, h⟩⟩
        · intro p hp; simpa [P, O] using hp
      have hPeq : P = (Finset.univ.filter fun i : ι ↦ π (w i) = π y) ×ˢ
          (Finset.univ : Finset Fˣ) := by
        ext ⟨i, c⟩
        have hsmul : π ((c : F) • w i) = π (w i) := Quotient.sound ⟨c, rfl⟩
        simp [P, hsmul]
      rw [← hsumP, hPeq, Finset.card_product, Finset.card_univ]
    have hsum_eq := Finset.sum_congr rfl (fun z (_ : z ∈ O) ↦ hpoint z)
    rw [hfiber a, hfiber b] at hsum_eq
    exact Nat.mul_right_cancel Fintype.card_pos hsum_eq

private lemma fin_character_orbit_count
    {F ι : Type*} [Field F] [Finite F] [DecidableEq F] [Fintype ι] {m : ℕ}
    (F₀ G₀ : (Fin m → F) →ₗ[F] (ι → F))
    (hwt : ∀ x : Fin m → F, hammingNorm (F₀ x) = hammingNorm (G₀ x)) :
    ∃ (u : ι → Fˣ) (e : Equiv.Perm ι), ∀ x : Fin m → F, G₀ x = monomialEquiv u e (F₀ x) := by
  have hchar : ringChar ℚ ≠ ringChar F := by
    rw [ringChar.eq_zero]
    intro h0
    have hcp : CharP F 0 := h0 ▸ ringChar.charP F
    have hcz : CharZero F := ⟨fun a b hab ↦ by
      wlog hle : a ≤ b generalizing a b
      · exact (this b a hab.symm (le_of_not_ge hle)).symm
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
      have hk : ((k : ℕ) : F) = 0 := by simpa [add_comm] using sub_eq_zero.mpr hab.symm
      rw [CharP.cast_eq_zero_iff F 0 k, zero_dvd_iff] at hk; simp [hk]⟩
    have hinf : Infinite F := Infinite.of_injective Nat.cast Nat.cast_injective
    exact not_finite F
  let χ := AddChar.FiniteField.primitiveChar F ℚ hchar
  have hczS : CharZero (CyclotomicField χ.n ℚ) := ⟨fun a b hab ↦
    Nat.cast_injective (R := ℚ) ((algebraMap ℚ (CyclotomicField χ.n ℚ)).injective
      (by simpa using hab))⟩
  exact fin_character_orbit_count_with_char χ.prim F₀ G₀ hwt

end FiniteFieldProof

/-! ### Infinite-field hyperplane-avoidance proof -/

section InfiniteFieldProof

private def dotKernelSubmodule {F : Type*} [Field F] {m : ℕ} (w : Fin m → F) :
    Submodule F (Fin m → F) where
  carrier := {x | w ⬝ᵥ x = 0}
  zero_mem' := by simp
  add_mem' hx hy := by simp_all [dotProduct_add]
  smul_mem' c x hx := by simp_all [dotProduct_smul]

private lemma mem_dotKernelSubmodule {F : Type*} [Field F] {m : ℕ} (w x : Fin m → F) :
    x ∈ dotKernelSubmodule w ↔ w ⬝ᵥ x = 0 :=
  Iff.rfl

private lemma exists_unit_smul_of_dotKernelSubmodule_eq
    {F : Type*} [Field F] {m : ℕ} {w₁ w₂ : Fin m → F}
    (h : dotKernelSubmodule w₁ = dotKernelSubmodule w₂) :
    ∃ u : Fˣ, (u : F) • w₁ = w₂ := by
  by_cases hw₁ : w₁ = 0
  · subst hw₁; refine ⟨1, ?_⟩; ext j
    have hj : Pi.single j (1 : F) ∈ dotKernelSubmodule (0 : Fin m → F) := by
      simp [mem_dotKernelSubmodule]
    rw [h, mem_dotKernelSubmodule] at hj
    simpa [dotProduct_single] using hj.symm
  · obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin m, w₁ j₀ ≠ 0 := by
      by_contra hcon; push Not at hcon; exact hw₁ (funext hcon)
    have hnot2 : Pi.single j₀ (1 : F) ∉ dotKernelSubmodule w₂ := by
      rw [← h]; simpa [mem_dotKernelSubmodule, dotProduct_single] using hj₀
    have hj₀' : w₂ j₀ ≠ 0 := by simpa [mem_dotKernelSubmodule, dotProduct_single] using hnot2
    refine ⟨Units.mk0 (w₂ j₀ / w₁ j₀) (div_ne_zero hj₀' hj₀), ?_⟩
    ext j
    have hx1 : (w₁ j₀ • Pi.single j (1 : F) - w₁ j • Pi.single j₀ (1 : F)) ∈
        dotKernelSubmodule w₁ := by
      simp [mem_dotKernelSubmodule, dotProduct_sub, dotProduct_smul, dotProduct_single, mul_comm]
    have hx2 := h ▸ hx1
    simp only [mem_dotKernelSubmodule, dotProduct_sub, dotProduct_smul, dotProduct_single,
      mul_one, smul_eq_mul, sub_eq_zero] at hx2
    simp only [Pi.smul_apply, smul_eq_mul, Units.val_mk0]
    rw [div_mul_eq_mul_div, div_eq_iff hj₀]
    exact (mul_comm (w₂ j₀) (w₁ j)).trans (hx2.symm.trans (mul_comm (w₁ j₀) (w₂ j)))

private lemma dotKernelSubmodule_le_iff
    {F : Type*} [Field F] {m : ℕ} {w₁ w₂ : Fin m → F}
    (hle : dotKernelSubmodule w₁ ≤ dotKernelSubmodule w₂) :
    w₂ = 0 ∨ dotKernelSubmodule w₁ = dotKernelSubmodule w₂ := by
  by_cases hw₂ : w₂ = 0
  · exact Or.inl hw₂
  · right
    refine le_antisymm hle ?_
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin m, w₂ j₀ ≠ 0 := by
      by_contra hcon; push Not at hcon; exact hw₂ (funext hcon)
    let e₀ : Fin m → F := Pi.single j₀ (1 : F)
    have he₀2 : w₂ ⬝ᵥ e₀ ≠ 0 := by simpa [e₀, dotProduct_single] using hj₀
    intro x hx2
    rw [mem_dotKernelSubmodule] at hx2 ⊢
    have hz1 : ((w₁ ⬝ᵥ e₀) • x - (w₁ ⬝ᵥ x) • e₀) ∈ dotKernelSubmodule w₁ := by
      simp [mem_dotKernelSubmodule, dotProduct_sub, dotProduct_smul, mul_comm]
    have hz2 := hle hz1
    simp only [mem_dotKernelSubmodule, dotProduct_sub, dotProduct_smul, smul_eq_mul, hx2,
      mul_zero, zero_sub, neg_eq_zero, mul_eq_zero] at hz2
    exact hz2.resolve_right he₀2

private lemma exists_mem_notMem_finset_of_infinite
    {F V : Type*} [Field F] [Infinite F] [AddCommGroup V] [Module F V]
    (K : Submodule F V) (T : Finset (Submodule F V)) (hnot : ∀ M ∈ T, ¬ (K ≤ M)) :
    ∃ x ∈ K, ∀ M ∈ T, x ∉ M := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨0, K.zero_mem, by simp⟩
  | @insert M T' hMT' ih =>
    obtain ⟨x, hxK, hxT'⟩ := ih (fun N hN ↦ hnot N (Finset.mem_insert_of_mem hN))
    by_cases hxM : x ∈ M
    · obtain ⟨y, hyK, hyM⟩ :=
        IsConcreteLE.not_le_iff_exists.mp (hnot M (Finset.mem_insert_self M T'))
      let bad : Finset F := insert 0 (T'.image fun N ↦
        if h : ∃ t : F, x + t • y ∈ N then Classical.choose h else 0)
      obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
      have ht0 : t ≠ 0 := fun h0 ↦ ht (h0 ▸ Finset.mem_insert_self (0 : F) _)
      refine ⟨x + t • y, K.add_mem hxK (K.smul_mem t hyK), fun N hN ↦ ?_⟩
      rcases Finset.mem_insert.mp hN with hNM | hNT'
      · rw [hNM]; intro hadd
        have hty : t • y ∈ M := by simpa using M.sub_mem hadd hxM
        exact hyM (by simpa [ht0] using M.smul_mem t⁻¹ hty)
      · intro hadd
        have hex : ∃ s : F, x + s • y ∈ N := ⟨t, hadd⟩
        let s : F := Classical.choose hex
        have hsN : x + s • y ∈ N := Classical.choose_spec hex
        have hts : t ≠ s := fun h0 ↦ ht (h0 ▸
          Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨N, hNT', by simp [hex, s]⟩))
        have hsub : (t - s) • y ∈ N := by
          have h1 : (t - s) • y = (x + t • y) - (x + s • y) := by rw [sub_smul]; abel
          exact h1 ▸ N.sub_mem hadd hsN
        have hyN : y ∈ N := by simpa [sub_ne_zero.mpr hts] using N.smul_mem (t - s)⁻¹ hsub
        have hxN : x ∈ N := by
          have h1 : x = (x + t • y) - t • y := by abel
          exact h1 ▸ N.sub_mem hadd (N.smul_mem t hyN)
        exact hxT' N hNT' hxN
    · refine ⟨x, hxK, fun N hN ↦ ?_⟩
      rcases Finset.mem_insert.mp hN with hNM | hNT'
      · exact hNM ▸ hxM
      · exact hxT' N hNT'

private lemma fin_infinite_field_orbit_count
    {F ι : Type*} [Field F] [Infinite F] [DecidableEq F] [Fintype ι] {m : ℕ}
    (F₀ G₀ : (Fin m → F) →ₗ[F] (ι → F))
    (hwt : ∀ x : Fin m → F, hammingNorm (F₀ x) = hammingNorm (G₀ x)) :
    ∃ (u : ι → Fˣ) (e : Equiv.Perm ι), ∀ x : Fin m → F, G₀ x = monomialEquiv u e (F₀ x) := by
  classical
  let a : ι → (Fin m → F) := fun i j ↦ F₀ (Pi.single j 1) i
  let b : ι → (Fin m → F) := fun i j ↦ G₀ (Pi.single j 1) i
  have hzero_card : ∀ x : Fin m → F,
      (Finset.univ.filter fun i : ι ↦ x ∈ dotKernelSubmodule (a i)).card =
        (Finset.univ.filter fun j : ι ↦ x ∈ dotKernelSubmodule (b j)).card := by
    intro x
    have hcard_eq : ∀ (H : (Fin m → F) →ₗ[F] (ι → F)) (w : ι → Fin m → F),
        (∀ x i, H x i = w i ⬝ᵥ x) →
        (Finset.univ.filter fun i : ι ↦ x ∈ dotKernelSubmodule (w i)).card +
          hammingNorm (H x) = Fintype.card ι := by
      intro H w hw
      have hsupp : (Finset.univ.filter fun i : ι ↦ ¬ (x ∈ dotKernelSubmodule (w i))) =
          (Function.support (H x)).toFinset := by ext i; simp [mem_dotKernelSubmodule, hw x i]
      rw [hammingNorm_eq_card_toFinset_support, ← hsupp,
        Finset.card_filter_add_card_filter_not, Finset.card_univ]
    have h1 := hcard_eq F₀ a (linearMap_fin_apply_eq_dotProduct F₀)
    have h2 := hcard_eq G₀ b (linearMap_fin_apply_eq_dotProduct G₀)
    rw [hwt x] at h1; omega
  let allH : Finset (Submodule F (Fin m → F)) :=
    Finset.univ.image (fun i ↦ dotKernelSubmodule (a i)) ∪
      Finset.univ.image (fun j ↦ dotKernelSubmodule (b j))
  have ha_mem : ∀ i, dotKernelSubmodule (a i) ∈ allH :=
    fun i ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hb_mem : ∀ j, dotKernelSubmodule (b j) ∈ allH :=
    fun j ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  have htop_card :
      (Finset.univ.filter fun i : ι ↦ dotKernelSubmodule (a i) = ⊤).card =
        (Finset.univ.filter fun j : ι ↦ dotKernelSubmodule (b j) = ⊤).card := by
    obtain ⟨x₀, _, hx₀⟩ := exists_mem_notMem_finset_of_infinite ⊤
      (allH.filter fun M ↦ ¬ ((⊤ : Submodule F (Fin m → F)) ≤ M))
      (fun M hM ↦ (Finset.mem_filter.mp hM).2)
    have hiff : ∀ w : ι → Fin m → F, (∀ i, dotKernelSubmodule (w i) ∈ allH) →
        (Finset.univ.filter fun i : ι ↦ x₀ ∈ dotKernelSubmodule (w i)) =
          Finset.univ.filter fun i : ι ↦ dotKernelSubmodule (w i) = ⊤ := by
      intro w hw; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun hx ↦ ?_, fun heq ↦ heq ▸ trivial⟩
      by_contra hne
      exact hx₀ _ (Finset.mem_filter.mpr ⟨hw i, fun hle ↦ hne (top_le_iff.mp hle)⟩) hx
    rw [← hiff a ha_mem, ← hiff b hb_mem]; exact hzero_card x₀
  refine exists_monomialEquiv_of_fiber_card_eq F₀ G₀ dotKernelSubmodule
    (fun _ _ h ↦ exists_unit_smul_of_dotKernelSubmodule_eq h) (fun M ↦ ?_)
  change (Finset.univ.filter fun i : ι ↦ dotKernelSubmodule (a i) = M).card =
    (Finset.univ.filter fun j : ι ↦ dotKernelSubmodule (b j) = M).card
  by_cases hM : (∃ i, dotKernelSubmodule (a i) = M) ∨ (∃ j, dotKernelSubmodule (b j) = M)
  · obtain ⟨w₀, rfl⟩ : ∃ w₀ : Fin m → F, dotKernelSubmodule w₀ = M := by
      rcases hM with ⟨i, rfl⟩ | ⟨j, rfl⟩ <;> exact ⟨_, rfl⟩
    by_cases htop : dotKernelSubmodule w₀ = ⊤
    · rw [htop]; exact htop_card
    · obtain ⟨x, hxM, hxTw⟩ := exists_mem_notMem_finset_of_infinite (dotKernelSubmodule w₀)
        (allH.filter fun N ↦ ¬ (dotKernelSubmodule w₀ ≤ N))
        (fun N hN ↦ (Finset.mem_filter.mp hN).2)
      have hmem_iff : ∀ u : Fin m → F, dotKernelSubmodule u ∈ allH →
          (x ∈ dotKernelSubmodule u ↔
            dotKernelSubmodule u = ⊤ ∨ dotKernelSubmodule u = dotKernelSubmodule w₀) := by
        intro u hu; refine ⟨fun hxu ↦ ?_, ?_⟩
        · have hle : dotKernelSubmodule w₀ ≤ dotKernelSubmodule u := by
            by_contra hnot; exact hxTw _ (Finset.mem_filter.mpr ⟨hu, hnot⟩) hxu
          rcases dotKernelSubmodule_le_iff hle with rfl | heq
          · exact Or.inl (by ext z; simp [mem_dotKernelSubmodule])
          · exact Or.inr heq.symm
        · rintro (heq | heq)
          · exact heq ▸ trivial
          · exact heq ▸ hxM
      have hsplit_card : ∀ w : ι → Fin m → F, (∀ i, dotKernelSubmodule (w i) ∈ allH) →
          (Finset.univ.filter fun i : ι ↦ x ∈ dotKernelSubmodule (w i)).card =
            (Finset.univ.filter fun i : ι ↦ dotKernelSubmodule (w i) = ⊤).card +
              (Finset.univ.filter fun i : ι ↦
                dotKernelSubmodule (w i) = dotKernelSubmodule w₀).card := by
        intro w hw
        let A := Finset.univ.filter fun i : ι ↦ dotKernelSubmodule (w i) = ⊤
        let B := Finset.univ.filter fun i : ι ↦ dotKernelSubmodule (w i) = dotKernelSubmodule w₀
        have hfilt : (Finset.univ.filter fun i : ι ↦ x ∈ dotKernelSubmodule (w i)) = A ∪ B := by
          ext i; simp only [A, B, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
          exact hmem_iff (w i) (hw i)
        have hdisj : Disjoint A B := by
          rw [Finset.disjoint_filter]; intro i _ h1 h2; exact htop (h2.symm.trans h1)
        rw [hfilt, Finset.card_union_of_disjoint hdisj]
      have h1 := hsplit_card a ha_mem; have h2 := hsplit_card b hb_mem; have h0 := hzero_card x
      omega
  · push Not at hM
    rw [Finset.filter_eq_empty_iff.mpr fun i _ ↦ hM.1 i,
      Finset.filter_eq_empty_iff.mpr fun j _ ↦ hM.2 j]

end InfiniteFieldProof

/-! ### Main MacWilliams Extension Theorems -/

section MainTheorems

/-- **MacWilliams Extension Theorem (finite fields)**: any two `F`-linear maps
`f g : V →ₗ[F] (ι → F)` over a finite field `F` that preserve Hamming weights on all vectors
are related by an ambient monomial equivalence `monomialEquiv u e`. -/
theorem exists_monomialEquiv_of_forall_hammingNorm_eq
    {F V ι : Type*} [Field F] [Finite F] [DecidableEq F] [AddCommGroup V] [Module F V]
    [Fintype ι] (f g : V →ₗ[F] (ι → F))
    (hwt : ∀ v : V, hammingNorm (f v) = hammingNorm (g v)) :
    ∃ (u : ι → Fˣ) (e : Equiv.Perm ι), ∀ v : V, g v = monomialEquiv u e (f v) :=
  exists_monomialEquiv_of_fin_reduction f g hwt (fun _ ↦ fin_character_orbit_count)

/-- **MacWilliams Extension Theorem (infinite fields)**: for `F`-linear maps
`f g : V →ₗ[F] (ι → F)` over an infinite field `F`, pointwise Hamming-weight preservation also
implies ambient monomial equivalence via hyperplane avoidance. -/
theorem exists_monomialEquiv_of_forall_hammingNorm_eq_of_infinite
    {F V ι : Type*} [Field F] [Infinite F] [DecidableEq F] [AddCommGroup V] [Module F V]
    [Fintype ι] (f g : V →ₗ[F] (ι → F))
    (hwt : ∀ v : V, hammingNorm (f v) = hammingNorm (g v)) :
    ∃ (u : ι → Fˣ) (e : Equiv.Perm ι), ∀ v : V, g v = monomialEquiv u e (f v) :=
  exists_monomialEquiv_of_fin_reduction f g hwt (fun _ ↦ fin_infinite_field_orbit_count)

/-- **MacWilliams Extension Theorem (arbitrary fields)**: for `F`-linear maps
`f g : V →ₗ[F] (ι → F)` over any field `F` (finite or infinite), pointwise Hamming-weight
preservation implies ambient monomial equivalence. -/
theorem exists_monomialEquiv_of_forall_hammingNorm_eq_field
    {F V ι : Type*} [Field F] [DecidableEq F] [AddCommGroup V] [Module F V]
    [Fintype ι] (f g : V →ₗ[F] (ι → F))
    (hwt : ∀ v : V, hammingNorm (f v) = hammingNorm (g v)) :
    ∃ (u : ι → Fˣ) (e : Equiv.Perm ι), ∀ v : V, g v = monomialEquiv u e (f v) := by
  rcases finite_or_infinite F with _ | _
  · exact exists_monomialEquiv_of_forall_hammingNorm_eq f g hwt
  · exact exists_monomialEquiv_of_forall_hammingNorm_eq_of_infinite f g hwt

/-- **MacWilliams Extension Theorem for linear codes**: any Hamming-weight-preserving linear
equivalence `φ : C₁ ≃ₗ[F] C₂` between linear codes over an arbitrary field `F` extends to an
ambient monomial equivalence `monomialEquiv u e` of `ι → F`. -/
theorem isMonomialEquivalent_of_linearEquiv_hammingNorm_eq
    {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]
    {C₁ C₂ : LinearCode F ι} (φ : C₁ ≃ₗ[F] C₂)
    (hwt : ∀ c : C₁, hammingNorm (φ c : ι → F) = hammingNorm (c : ι → F)) :
    ∃ (u : ι → Fˣ) (e : Equiv.Perm ι),
      ∀ c : C₁, (φ c : ι → F) = monomialEquiv u e (c : ι → F) :=
  exists_monomialEquiv_of_forall_hammingNorm_eq_field
    C₁.subtype (C₂.subtype.comp φ.toLinearMap) (fun c ↦ (hwt c).symm)

/-- Two linear codes over an arbitrary field `F` admitting a weight-preserving linear isomorphism
are monomially equivalent (`TauCeti.IsMonomialEquivalent`). -/
theorem isMonomialEquivalent_of_linearEquiv
    {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]
    {C₁ C₂ : LinearCode F ι} (φ : C₁ ≃ₗ[F] C₂)
    (hwt : ∀ c : C₁, hammingNorm (φ c : ι → F) = hammingNorm (c : ι → F)) :
    IsMonomialEquivalent C₁ C₂ := by
  obtain ⟨u, e, hue⟩ := isMonomialEquivalent_of_linearEquiv_hammingNorm_eq φ hwt
  rw [isMonomialEquivalent_iff]
  refine ⟨u, e, ?_⟩
  ext y
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    change monomialEquiv u e x ∈ C₂
    rw [← hue ⟨x, hx⟩]
    exact (φ ⟨x, hx⟩).2
  · intro hy
    refine ⟨(φ.symm ⟨y, hy⟩ : ι → F), (φ.symm ⟨y, hy⟩).2, ?_⟩
    change monomialEquiv u e (φ.symm ⟨y, hy⟩ : ι → F) = y
    rw [← hue (φ.symm ⟨y, hy⟩), LinearEquiv.apply_symm_apply]

end MainTheorems

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma hammingNorm_fin1_eq_one {α : Type*} [Zero α] [DecidableEq α]
    {x : Fin 1 → α} (hx : x 0 ≠ 0) : hammingNorm x = 1 :=
  le_antisymm (by simpa using hammingNorm_le_card_fintype (x := x))
    (hammingNorm_pos_iff.mpr fun h ↦ hx (congrFun h 0))

private def zmodThreeEncoderF : (Fin 2 → ZMod 3) →ₗ[ZMod 3] (Fin 3 → ZMod 3) where
  toFun v := ![v 0, v 1, v 0 + v 1]
  map_add' x y := by ext i; fin_cases i <;> simp [add_left_comm, add_assoc]
  map_smul' c x := by ext i; fin_cases i <;> simp [mul_add]

private def zmodThreeEncoderG : (Fin 2 → ZMod 3) →ₗ[ZMod 3] (Fin 3 → ZMod 3) where
  toFun v := ![v 1, 2 * (v 0 + v 1), v 0]
  map_add' x y := by ext i; fin_cases i <;> simp [mul_add, add_left_comm, add_assoc]
  map_smul' c x := by ext i; fin_cases i <;> simp [mul_add, mul_left_comm]

/-- Concrete non-vacuity witness over `ZMod 3`: two injective `[3, 2, 2]` ternary encoders with
distinct code images preserve Hamming weights everywhere and are related by a nontrivial monomial
equivalence (requiring unit scaling as well as coordinate permutation). -/
theorem macWilliamsExtension_witness_zmod_three :
    ∃ (f g : (Fin 2 → ZMod 3) →ₗ[ZMod 3] (Fin 3 → ZMod 3)),
      Function.Injective f ∧ Function.Injective g ∧
      LinearMap.range f ≠ LinearMap.range g ∧
      (∀ v : Fin 2 → ZMod 3, hammingNorm (f v) = hammingNorm (g v)) ∧
      ∃ (u : Fin 3 → (ZMod 3)ˣ) (e : Equiv.Perm (Fin 3)),
        ∀ v : Fin 2 → ZMod 3, g v = monomialEquiv u e (f v) := by
  have hinjf : Function.Injective zmodThreeEncoderF := by decide
  have hinjg : Function.Injective zmodThreeEncoderG := by decide
  have hwt : ∀ v : Fin 2 → ZMod 3,
      hammingNorm (zmodThreeEncoderF v) = hammingNorm (zmodThreeEncoderG v) := by decide
  have hne : LinearMap.range zmodThreeEncoderF ≠ LinearMap.range zmodThreeEncoderG := by
    intro h
    have hmem : (![1, 0, 1] : Fin 3 → ZMod 3) ∈ LinearMap.range zmodThreeEncoderF :=
      ⟨![1, 0], by decide⟩
    rw [h, LinearMap.mem_range] at hmem
    have hcontra : ¬ ∃ v : Fin 2 → ZMod 3, zmodThreeEncoderG v = ![1, 0, 1] := by decide
    exact hcontra hmem
  exact ⟨zmodThreeEncoderF, zmodThreeEncoderG, hinjf, hinjg, hne, hwt,
    exists_monomialEquiv_of_forall_hammingNorm_eq zmodThreeEncoderF zmodThreeEncoderG hwt⟩

/-- Sharpness of `[Field F]`: over the integral domain `ℤ`, the `ℤ`-linear maps `x ↦ ![x]` and
`x ↦ ![2 * x]` preserve Hamming weights on all integers, yet are not related by any monomial
equivalence over `ℤ` because `2` is not a unit in `ℤ`. -/
theorem exists_not_monomialEquiv_hammingNorm_eq_int :
    ∃ (f g : ℤ →ₗ[ℤ] (Fin 1 → ℤ)),
      (∀ x : ℤ, hammingNorm (f x) = hammingNorm (g x)) ∧
      ¬ ∃ (u : Fin 1 → ℤˣ) (e : Equiv.Perm (Fin 1)),
        ∀ x : ℤ, g x = monomialEquiv u e (f x) := by
  let f : ℤ →ₗ[ℤ] (Fin 1 → ℤ) :=
    { toFun := fun x ↦ ![x], map_add' := fun x y ↦ by ext i; fin_cases i; simp,
      map_smul' := fun c x ↦ by ext i; fin_cases i; simp }
  let g : ℤ →ₗ[ℤ] (Fin 1 → ℤ) :=
    { toFun := fun x ↦ ![2 * x], map_add' := fun x y ↦ by ext i; fin_cases i; simp [mul_add],
      map_smul' := fun c x ↦ by ext i; fin_cases i; simp [mul_left_comm] }
  refine ⟨f, g, fun x ↦ ?_, ?_⟩
  · by_cases hx : x = 0
    · simp [f, g, hx]
    · rw [hammingNorm_fin1_eq_one (x := f x) hx,
        hammingNorm_fin1_eq_one (x := g x) (mul_ne_zero two_ne_zero hx)]
  · rintro ⟨u, e, hue⟩
    have h1 := congrFun (hue 1) 0
    have he0 : e.symm 0 = 0 := Subsingleton.elim _ _
    simp only [g, f, monomialEquiv_apply, he0, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_zero, mul_one] at h1
    rcases Int.units_eq_one_or (u 0) with hu | hu <;> simp [hu] at h1

private instance : Fact (¬ IsSquare (-1 : ℚ)) :=
  ⟨fun ⟨r, hr⟩ ↦ by nlinarith⟩

/-- Sharpness of `F`-linearity over an infinite field: over `K = QuadraticAlgebra ℚ (-1) 0`
(`ℚ(i)`), the identity and conjugation maps `K →ₗ[ℚ] (Fin 1 → K)` are `ℚ`-linear and preserve
Hamming weights on all elements of `K`, yet admit no `K`-monomial equivalence. -/
theorem exists_not_monomialEquiv_hammingNorm_eq_ratLinear :
    ∃ (K : Type) (_ : Field K) (_ : Infinite K) (_ : DecidableEq K) (_ : Algebra ℚ K)
      (f g : K →ₗ[ℚ] (Fin 1 → K)),
      (∀ z : K, hammingNorm (f z) = hammingNorm (g z)) ∧
      ¬ ∃ (u : Fin 1 → Kˣ) (e : Equiv.Perm (Fin 1)),
        ∀ z : K, g z = monomialEquiv u e (f z) := by
  let K := QuadraticAlgebra ℚ (-1) 0
  have hcz : CharZero K := ⟨fun a b hab ↦
    Nat.cast_injective (R := ℚ) ((algebraMap ℚ K).injective (by simpa using hab))⟩
  have hinf : Infinite K := Infinite.of_injective Nat.cast Nat.cast_injective
  let f : K →ₗ[ℚ] (Fin 1 → K) :=
    { toFun := fun z ↦ ![z], map_add' := fun x y ↦ by funext i; fin_cases i; simp,
      map_smul' := fun c x ↦ by funext i; fin_cases i; simp }
  let g : K →ₗ[ℚ] (Fin 1 → K) :=
    { toFun := fun z ↦ ![(QuadraticAlgebra.starAlgEquiv (R := ℚ) (a := -1) (b := 0)) z],
      map_add' := fun x y ↦ by funext i; fin_cases i; simp,
      map_smul' := fun c x ↦ by funext i; fin_cases i; simp }
  refine ⟨K, inferInstance, hinf, inferInstance, inferInstance, f, g, fun z ↦ ?_, ?_⟩
  · by_cases hz : z = 0
    · subst hz; simp [f, g]
    · rw [hammingNorm_fin1_eq_one (x := f z) hz,
        hammingNorm_fin1_eq_one (x := g z) (by simpa [g] using star_ne_zero.mpr hz)]
  · rintro ⟨u, e, hue⟩
    have he0 : e.symm 0 = 0 := Subsingleton.elim _ _
    have h1 := congrFun (hue 1) 0
    simp only [g, f, monomialEquiv_apply, he0, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_zero, QuadraticAlgebra.starAlgEquiv_apply, star_one, mul_one] at h1
    have hω := congrFun (hue QuadraticAlgebra.omega) 0
    simp only [g, f, monomialEquiv_apply, he0, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_zero, QuadraticAlgebra.starAlgEquiv_apply, ← h1, one_mul] at hω
    have him := congrArg QuadraticAlgebra.im hω
    simp only [QuadraticAlgebra.im_star, QuadraticAlgebra.im_omega] at him
    norm_num at him

private def ratMdsF : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 4 → ℚ) where
  toFun v := ![v 0, v 1, v 0 + v 1, v 0 - v 1]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp <;> ring

private def ratMdsG : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 4 → ℚ) where
  toFun v := ![v 0, v 1, v 0 + v 1, v 0 + 3 * v 1]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp <;> ring

private lemma hammingNorm_fin4 {α : Type*} [Zero α] [DecidableEq α] (w : Fin 4 → α) :
    hammingNorm w =
      (if w 0 ≠ 0 then 1 else 0) + (if w 1 ≠ 0 then 1 else 0) +
        (if w 2 ≠ 0 then 1 else 0) + (if w 3 ≠ 0 then 1 else 0) := by
  classical
  have h : hammingNorm w = ∑ i : Fin 4, if w i ≠ 0 then 1 else 0 := by
    rw [hammingNorm_eq_card_toFinset_support, ← Finset.card_filter]; congr 1; ext i; simp
  rw [h, Fin.sum_univ_four]

private lemma rat_mds_weight_ge_three (v : Fin 2 → ℚ) (hv : v ≠ 0) :
    3 ≤ hammingNorm (ratMdsF v) ∧ 3 ≤ hammingNorm (ratMdsG v) := by
  classical
  have hbound : ∀ (w : Fin 4 → ℚ),
      (∀ i j : Fin 4, i ≠ j → w i = 0 → w j = 0 → False) → 3 ≤ hammingNorm w := by
    intro w hpair
    rw [hammingNorm_eq_card_toFinset_support]
    have hZle : (Finset.univ.filter fun i ↦ w i = 0).card ≤ 1 := by
      by_contra hgt; rw [not_le, Finset.one_lt_card] at hgt
      obtain ⟨i, hi, j, hj, hij⟩ := hgt
      exact hpair i j hij (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
    have hcomp : (Function.support w).toFinset = Finset.univ.filter fun i ↦ ¬ (w i = 0) := by
      ext i; simp
    have htot := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun i : Fin 4 ↦ w i = 0)
    simp only [Finset.card_univ, Fintype.card_fin] at htot
    rw [hcomp]; omega
  refine ⟨hbound (ratMdsF v) ?_, hbound (ratMdsG v) ?_⟩ <;>
  · intro i j hij hi hj; dsimp [ratMdsF, ratMdsG] at hi hj
    fin_cases i <;> fin_cases j <;> simp at hij hi hj <;>
    · apply hv; ext k; fin_cases k <;> simp <;> linarith

/-- Sharpness of pointwise weight preservation over `ℚ`: the two `[4, 2, 3]` MDS encoders
`(x, y) ↦ ![x, y, x + y, x - y]` and `(x, y) ↦ ![x, y, x + y, x + 3 * y]` over `ℚ` share the same
minimum nonzero Hamming weight (`3`), yet have different weights at `![1, 1]` (`3` vs `4`) and
have non-monomially-equivalent code images (distinguished by the cross-ratio of their four
weight-3 lines). -/
theorem exists_not_monomialEquiv_minWeight_rat :
    ∃ (f g : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 4 → ℚ)),
      (∀ v : Fin 2 → ℚ, v ≠ 0 → 3 ≤ hammingNorm (f v) ∧ 3 ≤ hammingNorm (g v)) ∧
      hammingNorm (f ![1, 0]) = 3 ∧ hammingNorm (g ![1, 0]) = 3 ∧
      hammingNorm (f ![1, 1]) = 3 ∧ hammingNorm (g ![1, 1]) = 4 ∧
      ¬ IsMonomialEquivalent (LinearMap.range f) (LinearMap.range g) := by
  refine ⟨ratMdsF, ratMdsG, rat_mds_weight_ge_three, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hammingNorm_fin4]; norm_num [ratMdsF]
  · rw [hammingNorm_fin4]; norm_num [ratMdsG]
  · rw [hammingNorm_fin4]; norm_num [ratMdsF]
  · rw [hammingNorm_fin4]; norm_num [ratMdsG]
  intro heq; rw [isMonomialEquivalent_iff] at heq; obtain ⟨u, e, heq⟩ := heq
  let vZ : Fin 2 → (Fin 4 → ℤ) := ![![0, 1, 1, -1], ![1, 0, 1, 1]]
  let wZ : Fin 4 → (Fin 4 → ℤ) := ![![0, 1, 1, 3], ![1, 0, 1, 1], ![1, -1, 0, -2], ![-3, 1, -2, 0]]
  let v : Fin 2 → (Fin 4 → ℚ) := fun k m ↦ (vZ k m : ℚ)
  let w : Fin 4 → (Fin 4 → ℚ) := fun k m ↦ (wZ k m : ℚ)
  have hv_mem : ∀ k : Fin 2, v k ∈ LinearMap.range ratMdsF := by
    intro k; fin_cases k
    · exact ⟨![0, 1], by funext m; fin_cases m <;> norm_num [ratMdsF, v, vZ]⟩
    · exact ⟨![1, 0], by funext m; fin_cases m <;> norm_num [ratMdsF, v, vZ]⟩
  have hw_char : ∀ k : Fin 2, ∃ c : ℚ, c ≠ 0 ∧
      ∀ m : Fin 4, (u m : ℚ) * v k m = c * w (e (Fin.castAdd 2 k)) (e m) := by
    intro k
    obtain ⟨xy, hxy⟩ : monomialEquiv u e (v k) ∈ LinearMap.range ratMdsG :=
      heq ▸ Submodule.mem_map_of_mem (hv_mem k)
    let x := xy 0; let y := xy 1
    have hxy_eq : xy = ![x, y] := by ext i; fin_cases i <;> rfl
    rw [hxy_eq] at hxy
    have hzero_k : v k (Fin.castAdd 2 k) = 0 := by fin_cases k <;> norm_num [v, vZ]
    have hzero_ek : ratMdsG ![x, y] (e (Fin.castAdd 2 k)) = 0 :=
      (congrFun hxy (e (Fin.castAdd 2 k))).trans (by simp [monomialEquiv_apply, hzero_k])
    have hne_xy : ![x, y] ≠ 0 := by
      intro h0; rw [h0, map_zero] at hxy
      have hne_vk : v k ≠ 0 := by fin_cases k <;> decide
      exact hne_vk (by ext m; simpa [monomialEquiv_apply] using congrFun hxy.symm (e m))
    have hc : ∃ c : ℚ, c ≠ 0 ∧ ratMdsG ![x, y] = c • w (e (Fin.castAdd 2 k)) := by
      generalize hek : e (Fin.castAdd 2 k) = idx
      rw [hek] at hzero_ek; dsimp [ratMdsG] at hzero_ek
      fin_cases idx
      · have hx0 : x = 0 := by simpa using hzero_ek
        exact ⟨y, fun hy ↦ hne_xy (by ext i; fin_cases i <;> simp [hx0, hy]),
          by funext m; fin_cases m <;> simp [ratMdsG, w, wZ, hx0]; ring⟩
      · have hy0 : y = 0 := by simpa using hzero_ek
        exact ⟨x, fun hx ↦ hne_xy (by ext i; fin_cases i <;> simp [hx, hy0]),
          by funext m; fin_cases m <;> simp [ratMdsG, w, wZ, hy0]⟩
      · have hyx : y = -x := eq_neg_of_add_eq_zero_right (by simpa using hzero_ek)
        exact ⟨x, fun hx ↦ hne_xy (by ext i; fin_cases i <;> simp [hx, hyx]),
          by funext m; fin_cases m <;> simp [ratMdsG, w, wZ, hyx]; ring⟩
      · have hxy' : x = -3 * y := by
          have h1 : x + 3 * y = 0 := by simpa using hzero_ek
          linarith
        exact ⟨y, fun hy ↦ hne_xy (by ext i; fin_cases i <;> simp [hxy', hy]),
          by funext m; fin_cases m <;> simp [ratMdsG, w, wZ, hxy'] <;> ring⟩
    obtain ⟨c, hc0, hcw⟩ := hc
    refine ⟨c, hc0, fun m ↦ ?_⟩
    have hm1 := congrFun hxy (e m); have hm2 := congrFun hcw (e m)
    simp only [monomialEquiv_apply, Equiv.symm_apply_apply, Pi.smul_apply, smul_eq_mul] at hm1 hm2
    exact hm1.symm.trans hm2
  choose c hc0 hcm using hw_char
  have h02 : c 0 * w (e 0) (e 2) = (u 2 : ℚ) * v 0 2 := (hcm 0 2).symm
  have h13 : c 1 * w (e 1) (e 3) = (u 3 : ℚ) * v 1 3 := (hcm 1 3).symm
  have h03 : c 0 * w (e 0) (e 3) = (u 3 : ℚ) * v 0 3 := (hcm 0 3).symm
  have h12 : c 1 * w (e 1) (e 2) = (u 2 : ℚ) * v 1 2 := (hcm 1 2).symm
  have hcross : (wZ (e 0) (e 2) * wZ (e 1) (e 3)) * (vZ 0 3 * vZ 1 2) =
      (wZ (e 0) (e 3) * wZ (e 1) (e 2)) * (vZ 0 2 * vZ 1 3) := by
    apply Int.cast_injective (α := ℚ); push_cast
    change (w (e 0) (e 2) * w (e 1) (e 3)) * (v 0 3 * v 1 2) =
      (w (e 0) (e 3) * w (e 1) (e 2)) * (v 0 2 * v 1 3)
    have hmul : (c 0 * c 1) * ((w (e 0) (e 2) * w (e 1) (e 3)) * (v 0 3 * v 1 2)) =
        (c 0 * c 1) * ((w (e 0) (e 3) * w (e 1) (e 2)) * (v 0 2 * v 1 3)) := by
      calc
        _ = ((c 0 * w (e 0) (e 2)) * (c 1 * w (e 1) (e 3))) * (v 0 3 * v 1 2) := by ring
        _ = ((u 2 : ℚ) * v 0 2) * ((u 3 : ℚ) * v 1 3) * (v 0 3 * v 1 2) := by rw [h02, h13]
        _ = (c 0 * w (e 0) (e 3)) * (c 1 * w (e 1) (e 2)) * (v 0 2 * v 1 3) := by
            rw [h03, h12]; ring
        _ = _ := by ring
    exact mul_left_cancel₀ (mul_ne_zero (hc0 0) (hc0 1)) hmul
  have himposs : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      (wZ a c * wZ b d) * (vZ 0 3 * vZ 1 2) ≠
        (wZ a d * wZ b c) * (vZ 0 2 * vZ 1 3) := by decide
  exact himposs (e 0) (e 1) (e 2) (e 3)
    (e.injective.ne (by decide)) (e.injective.ne (by decide)) (e.injective.ne (by decide))
    (e.injective.ne (by decide)) (e.injective.ne (by decide)) (e.injective.ne (by decide)) hcross

end Witnesses

end PaperLib.InformationTheory
