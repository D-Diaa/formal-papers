module

public import PaperLib.RepresentationTheory.HeckeAlgebra.GeneralizedTypeB
public import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.LinearCombination

/-!
# Bernstein–Lusztig Representation of Generalized Type-B Hecke Algebras

Let $R$ be a commutative ring and $u \in R^\times$. This module constructs the Demazure–Lusztig
divided-difference operators on Laurent polynomials and the faithful Bernstein–Lusztig regular
representation of the generalized type-$B$ Hecke algebra $\mathcal{H}_{1,n}(u)$ on
`BernsteinSpace R u n = (Fin n → ℤ) →₀ TypeAHeckeAlgebra R u n`.

## Main declarations

* `HeckeAlgebra.GeneralizedTypeB.BernsteinSpace`: the representation carrier
  `(Fin n → ℤ) →₀ TypeAHeckeAlgebra R u n`.
* `HeckeAlgebra.GeneralizedTypeB.bernsteinRep`: the $R$-algebra homomorphism
  `GeneralizedTypeB R u n →ₐ[R] Module.End R (BernsteinSpace R u n)`.
* `HeckeAlgebra.GeneralizedTypeB.bernsteinRep_t`,
  `HeckeAlgebra.GeneralizedTypeB.bernsteinRep_loop`,
  `HeckeAlgebra.GeneralizedTypeB.bernsteinRep_typeAHom_single_zero`: explicit action formulas on
  the loop generators and the type-$A$ Hecke subalgebra.
-/

public section

namespace HeckeAlgebra

/-! ### 1. Demazure–Lusztig Operators on Laurent Polynomials -/

section DemazureLusztig

private abbrev Laurent (R : Type*) (n : ℕ) [CommRing R] :=
  AddMonoidAlgebra R (Fin n →₀ ℤ)

variable {R : Type*} [CommRing R] {n : ℕ}

private noncomputable def laurentX (k : Fin n) : Laurent R n :=
  AddMonoidAlgebra.single (Finsupp.single k 1) (1 : R)

private noncomputable def laurentXInv (k : Fin n) : Laurent R n :=
  AddMonoidAlgebra.single (Finsupp.single k (-1)) (1 : R)

private lemma laurentX_mul_inv (k : Fin n) :
    laurentX (R := R) k * laurentXInv k = 1 := by
  simp [laurentX, laurentXInv, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def]

private lemma laurentX_inv_mul (k : Fin n) :
    laurentXInv (R := R) k * laurentX k = 1 := by
  rw [mul_comm, laurentX_mul_inv]

private lemma laurentX_mul_single (k : Fin n) (f : Fin n →₀ ℤ) (r : R) :
    laurentX (R := R) k * AddMonoidAlgebra.single f r =
      AddMonoidAlgebra.single (f + Finsupp.single k 1) r := by
  simp [laurentX, AddMonoidAlgebra.single_mul_single, add_comm]

private lemma mul_laurentX_apply (k : Fin n) (P : Laurent R n) (f : Fin n →₀ ℤ) :
    (laurentX (R := R) k * P).coeff f = P.coeff (f - Finsupp.single k 1) := by
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add P Q hP hQ => simp [mul_add, hP, hQ]
  | single g r =>
    rw [laurentX_mul_single, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, Finsupp.single_apply]
    have hiff : g + Finsupp.single k 1 = f ↔ g = f - Finsupp.single k 1 :=
      ⟨fun h ↦ eq_sub_of_add_eq h, fun h ↦ by rw [h, sub_add_cancel]⟩
    by_cases h : g = f - Finsupp.single k 1
    · simp [h]
    · have h' : g + Finsupp.single k 1 ≠ f := fun hh ↦ h (hiff.mp hh)
      simp [h, h']

private lemma mul_laurentX_sub_injective {a b : Fin n} (hab : a ≠ b) :
    Function.Injective fun P : Laurent R n ↦ (laurentX (R := R) a - laurentX b) * P := by
  intro P Q hPQ
  have hzero : (laurentX (R := R) a - laurentX b) * (P - Q) = 0 := by
    rw [mul_sub, sub_eq_zero]; exact hPQ
  suffices hD : P - Q = 0 from sub_eq_zero.mp hD
  by_contra hne
  set D := P - Q
  have hne' : D.coeff ≠ 0 := fun h0 ↦ hne (AddMonoidAlgebra.coeff_inj.mp h0)
  have hsupp : D.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr hne'
  obtain ⟨f, hf, hmax⟩ := D.coeff.support.exists_max_image (fun g ↦ g a) hsupp
  have heval : ((laurentX (R := R) a - laurentX b) * D).coeff (f + Finsupp.single a 1) = 0 := by
    rw [hzero]; rfl
  rw [sub_mul, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, mul_laurentX_apply,
    mul_laurentX_apply, add_sub_cancel_right] at heval
  set g := f + Finsupp.single a 1 - Finsupp.single b 1
  have hg_gt : f a < g a := by
    simp [g, hab]
  have hg_zero : D.coeff g = 0 := by
    by_contra hgne
    have hmem : g ∈ D.coeff.support := Finsupp.mem_support_iff.mpr hgne
    have := hmax g hmem
    omega
  rw [hg_zero, sub_zero] at heval
  exact Finsupp.mem_support_iff.mp hf heval

private noncomputable def laurentSwap (a b : Fin n) : Laurent R n ≃ₐ[R] Laurent R n :=
  AddMonoidAlgebra.domCongr R R (Finsupp.domCongr (Equiv.swap a b))

private lemma laurentSwap_single (a b : Fin n) (f : Fin n →₀ ℤ) (r : R) :
    laurentSwap (R := R) a b (AddMonoidAlgebra.single f r) =
      AddMonoidAlgebra.single (Finsupp.domCongr (Equiv.swap a b) f) r := by
  simp [laurentSwap, AddMonoidAlgebra.domCongr_single]

private lemma laurentSwap_laurentX (a b k : Fin n) :
    laurentSwap (R := R) a b (laurentX k) = laurentX (Equiv.swap a b k) := by
  simp [laurentX, laurentSwap_single]

private lemma laurentSwap_involutive (a b : Fin n) (P : Laurent R n) :
    laurentSwap (R := R) a b (laurentSwap a b P) = P := by
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add P Q hP hQ => simp [map_add, hP, hQ]
  | single f r =>
    simp only [laurentSwap_single]
    congr 1
    ext x
    simp [Finsupp.domCongr_apply]

private noncomputable def laurentDemazureBasis (a b : Fin n) (f : Fin n →₀ ℤ) : Laurent R n :=
  if 0 ≤ f a - f b then
    -(∑ r ∈ Finset.range (f a - f b).toNat,
      AddMonoidAlgebra.single
        (f + Finsupp.single a (-(f a - f b) + (r : ℤ)) +
          Finsupp.single b ((f a - f b) - (r : ℤ))) (1 : R))
  else
    ∑ r ∈ Finset.range (f b - f a).toNat,
      AddMonoidAlgebra.single
        (f + Finsupp.single a ((f b - f a) - 1 - (r : ℤ)) +
          Finsupp.single b (-(f b - f a) + 1 + (r : ℤ))) (1 : R)

private noncomputable def laurentDemazure (a b : Fin n) : Laurent R n →ₗ[R] Laurent R n :=
  (Finsupp.lsum R fun f ↦
    LinearMap.toSpanSingleton R (Laurent R n) (laurentDemazureBasis a b f)).comp
    (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap

private lemma laurentDemazure_single (a b : Fin n) (f : Fin n →₀ ℤ) (r : R) :
    laurentDemazure (R := R) a b (AddMonoidAlgebra.single f r) =
      r • laurentDemazureBasis a b f := by
  simp [laurentDemazure]

private lemma finsupp_swap_eq_add {a b : Fin n} (hab : a ≠ b) (f : Fin n →₀ ℤ) :
    Finsupp.domCongr (Equiv.swap a b) f =
      f + Finsupp.single a (f b - f a) + Finsupp.single b (f a - f b) := by
  ext x
  simp only [Finsupp.domCongr_apply, Finsupp.add_apply, Finsupp.single_apply]
  by_cases hxa : x = a
  · subst hxa; simp [hab.symm]
  · by_cases hxb : x = b
    · subst hxb; simp [hab]
    · simp [Equiv.swap_apply_of_ne_of_ne hxa hxb, Ne.symm hxa, Ne.symm hxb]

private lemma mul_laurentX_sub_demazure_basis {a b : Fin n} (hab : a ≠ b) (f : Fin n →₀ ℤ) :
    (laurentX (R := R) a - laurentX b) * laurentDemazureBasis a b f =
      laurentX b *
        (laurentSwap a b (AddMonoidAlgebra.single f 1) - AddMonoidAlgebra.single f 1) := by
  rw [laurentSwap_single, mul_sub, laurentX_mul_single, laurentX_mul_single,
    finsupp_swap_eq_add hab f]
  unfold laurentDemazureBasis
  split_ifs with hle
  · set d : ℕ := (f a - f b).toNat
    have hd : (d : ℤ) = f a - f b := Int.toNat_of_nonneg hle
    have hterm : ∀ r : ℕ,
        (laurentX (R := R) a - laurentX b) *
          AddMonoidAlgebra.single
            (f + Finsupp.single a (-(f a - f b) + (r : ℤ)) +
              Finsupp.single b ((f a - f b) - (r : ℤ))) (1 : R) =
        AddMonoidAlgebra.single
          (f + Finsupp.single a (-(d : ℤ) + ((r + 1 : ℕ) : ℤ)) +
            Finsupp.single b ((d : ℤ) - ((r + 1 : ℕ) : ℤ) + 1)) (1 : R) -
        AddMonoidAlgebra.single
          (f + Finsupp.single a (-(d : ℤ) + (r : ℤ)) +
            Finsupp.single b ((d : ℤ) - (r : ℤ) + 1)) (1 : R) := fun r ↦ by
      rw [sub_mul, laurentX_mul_single, laurentX_mul_single]
      congr 2
      · ext x
        simp only [Finsupp.add_apply, Finsupp.single_apply, Nat.cast_add, Nat.cast_one, hd]
        split_ifs <;> omega
      · ext x
        simp only [Finsupp.add_apply, Finsupp.single_apply, hd]
        split_ifs <;> omega
    rw [mul_neg, Finset.mul_sum]
    have hsum : ∑ r ∈ Finset.range d,
        (laurentX (R := R) a - laurentX b) *
          AddMonoidAlgebra.single
            (f + Finsupp.single a (-(f a - f b) + (r : ℤ)) +
              Finsupp.single b ((f a - f b) - (r : ℤ))) (1 : R) =
        AddMonoidAlgebra.single
          (f + Finsupp.single a (-(d : ℤ) + (d : ℤ)) +
            Finsupp.single b ((d : ℤ) - (d : ℤ) + 1)) (1 : R) -
        AddMonoidAlgebra.single
          (f + Finsupp.single a (-(d : ℤ) + (0 : ℕ)) +
            Finsupp.single b ((d : ℤ) - (0 : ℕ) + 1)) (1 : R) := by
      simp_rw [hterm]
      exact Finset.sum_range_sub (fun r ↦ AddMonoidAlgebra.single
        (f + Finsupp.single a (-(d : ℤ) + (r : ℤ)) +
          Finsupp.single b ((d : ℤ) - (r : ℤ) + 1)) (1 : R)) d
    rw [hsum, neg_sub]
    congr 2
    · ext x
      simp only [Finsupp.add_apply, Finsupp.single_apply, Nat.cast_zero, hd]
      split_ifs <;> omega
    · ext x
      simp only [Finsupp.add_apply, Finsupp.single_apply, hd]
      split_ifs <;> omega
  · set m : ℕ := (f b - f a).toNat
    have hm : (m : ℤ) = f b - f a := Int.toNat_of_nonneg (by omega)
    have hterm : ∀ r : ℕ,
        (laurentX (R := R) a - laurentX b) *
          AddMonoidAlgebra.single
            (f + Finsupp.single a ((f b - f a) - 1 - (r : ℤ)) +
              Finsupp.single b (-(f b - f a) + 1 + (r : ℤ))) (1 : R) =
        AddMonoidAlgebra.single
          (f + Finsupp.single a ((m : ℤ) - (r : ℤ)) +
            Finsupp.single b (-(m : ℤ) + (r : ℤ) + 1)) (1 : R) -
        AddMonoidAlgebra.single
          (f + Finsupp.single a ((m : ℤ) - ((r + 1 : ℕ) : ℤ)) +
            Finsupp.single b (-(m : ℤ) + ((r + 1 : ℕ) : ℤ) + 1)) (1 : R) := fun r ↦ by
      rw [sub_mul, laurentX_mul_single, laurentX_mul_single]
      congr 2
      · ext x
        simp only [Finsupp.add_apply, Finsupp.single_apply, hm]
        split_ifs <;> omega
      · ext x
        simp only [Finsupp.add_apply, Finsupp.single_apply, Nat.cast_add, Nat.cast_one, hm]
        split_ifs <;> omega
    rw [Finset.mul_sum]
    have hsum : ∑ r ∈ Finset.range m,
        (laurentX (R := R) a - laurentX b) *
          AddMonoidAlgebra.single
            (f + Finsupp.single a ((f b - f a) - 1 - (r : ℤ)) +
              Finsupp.single b (-(f b - f a) + 1 + (r : ℤ))) (1 : R) =
        AddMonoidAlgebra.single
          (f + Finsupp.single a ((m : ℤ) - (0 : ℕ)) +
            Finsupp.single b (-(m : ℤ) + (0 : ℕ) + 1)) (1 : R) -
        AddMonoidAlgebra.single
          (f + Finsupp.single a ((m : ℤ) - (m : ℤ)) +
            Finsupp.single b (-(m : ℤ) + (m : ℤ) + 1)) (1 : R) := by
      simp_rw [hterm]
      exact Finset.sum_range_sub' (fun r ↦ AddMonoidAlgebra.single
        (f + Finsupp.single a ((m : ℤ) - (r : ℤ)) +
          Finsupp.single b (-(m : ℤ) + (r : ℤ) + 1)) (1 : R)) m
    rw [hsum]
    congr 2
    · ext x
      simp only [Finsupp.add_apply, Finsupp.single_apply, Nat.cast_zero, hm]
      split_ifs <;> omega
    · ext x
      simp only [Finsupp.add_apply, Finsupp.single_apply, hm]
      split_ifs <;> omega

private lemma mul_laurentX_sub_demazure {a b : Fin n} (hab : a ≠ b) (P : Laurent R n) :
    (laurentX (R := R) a - laurentX b) * laurentDemazure a b P =
      laurentX b * (laurentSwap a b P - P) := by
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add P Q hP hQ =>
    rw [map_add, mul_add, hP, hQ, map_add]
    ring
  | single f r =>
    have hs : AddMonoidAlgebra.single f r = r • AddMonoidAlgebra.single f (1 : R) := by
      rw [AddMonoidAlgebra.smul_single', mul_one]
    rw [hs, map_smul, map_smul, ← smul_sub, mul_smul_comm, mul_smul_comm,
      laurentDemazure_single, one_smul, mul_laurentX_sub_demazure_basis hab f]

private lemma laurentDemazure_one {a b : Fin n} (hab : a ≠ b) :
    laurentDemazure (R := R) a b 1 = 0 := by
  apply mul_laurentX_sub_injective hab
  dsimp only
  rw [mul_laurentX_sub_demazure hab, map_one, sub_self, mul_zero, mul_zero]

private lemma mul_laurentX_sub_swap_demazure {a b : Fin n} (hab : a ≠ b) (P : Laurent R n) :
    (laurentX (R := R) a - laurentX b) * laurentSwap a b (laurentDemazure a b P) =
      laurentX a * (laurentSwap a b P - P) := by
  have h1 : laurentSwap (R := R) a b ((laurentX a - laurentX b) * laurentDemazure a b P) =
      laurentSwap a b (laurentX b * (laurentSwap a b P - P)) :=
    congrArg (laurentSwap a b) (mul_laurentX_sub_demazure hab P)
  simp only [map_mul, map_sub, laurentSwap_laurentX, Equiv.swap_apply_left,
    Equiv.swap_apply_right, laurentSwap_involutive] at h1
  calc (laurentX (R := R) a - laurentX b) * laurentSwap a b (laurentDemazure a b P)
      = -((laurentX b - laurentX a) * laurentSwap a b (laurentDemazure a b P)) := by ring
    _ = -(laurentX a * (P - laurentSwap a b P)) := by rw [h1]
    _ = laurentX a * (laurentSwap a b P - P) := by ring

private lemma laurentDemazure_swap_add {a b : Fin n} (hab : a ≠ b) (P : Laurent R n) :
    laurentDemazure (R := R) a b (laurentSwap a b P) +
      laurentSwap a b (laurentDemazure a b P) = laurentSwap a b P - P := by
  apply mul_laurentX_sub_injective hab
  dsimp only
  rw [mul_add, mul_laurentX_sub_demazure hab, mul_laurentX_sub_swap_demazure hab,
    laurentSwap_involutive]
  ring

private lemma laurentDemazure_idem {a b : Fin n} (hab : a ≠ b) (P : Laurent R n) :
    laurentDemazure (R := R) a b (laurentDemazure a b P) = laurentDemazure a b P := by
  apply mul_laurentX_sub_injective hab
  apply mul_laurentX_sub_injective hab
  dsimp only
  have h1 := mul_laurentX_sub_demazure (R := R) hab (laurentDemazure a b P)
  have h2 := mul_laurentX_sub_swap_demazure (R := R) hab P
  have h3 := mul_laurentX_sub_demazure (R := R) hab P
  calc (laurentX (R := R) a - laurentX b) *
          ((laurentX a - laurentX b) * laurentDemazure a b (laurentDemazure a b P))
      = (laurentX a - laurentX b) * (laurentX b * (laurentSwap a b (laurentDemazure a b P) -
          laurentDemazure a b P)) := by rw [h1]
    _ = laurentX b * ((laurentX a - laurentX b) * laurentSwap a b (laurentDemazure a b P) -
          (laurentX a - laurentX b) * laurentDemazure a b P) := by ring
    _ = laurentX b * (laurentX a * (laurentSwap a b P - P) -
          laurentX b * (laurentSwap a b P - P)) := by rw [h2, h3]
    _ = (laurentX a - laurentX b) * (laurentX b * (laurentSwap a b P - P)) := by ring
    _ = (laurentX a - laurentX b) * ((laurentX a - laurentX b) * laurentDemazure a b P) := by
          rw [h3]

private lemma laurentDemazure_mul_X_left {a b : Fin n} (hab : a ≠ b) (P : Laurent R n) :
    laurentDemazure (R := R) a b (laurentX a * P) =
      laurentX b * laurentDemazure a b P - laurentX b * P := by
  apply mul_laurentX_sub_injective hab
  dsimp only
  rw [mul_laurentX_sub_demazure hab, map_mul, laurentSwap_laurentX, Equiv.swap_apply_left]
  have h := mul_laurentX_sub_demazure (R := R) hab P
  calc laurentX (R := R) b * (laurentX b * laurentSwap a b P - laurentX a * P)
      = laurentX b * (laurentX b * (laurentSwap a b P - P)) -
          (laurentX a - laurentX b) * (laurentX b * P) := by ring
    _ = laurentX b * ((laurentX a - laurentX b) * laurentDemazure a b P) -
          (laurentX a - laurentX b) * (laurentX b * P) := by rw [← h]
    _ = (laurentX a - laurentX b) * (laurentX b * laurentDemazure a b P - laurentX b * P) := by
          ring

private lemma laurentDemazure_mul_X_right {a b : Fin n} (hab : a ≠ b) (P : Laurent R n) :
    laurentDemazure (R := R) a b (laurentX b * P) =
      laurentX a * laurentDemazure a b P + laurentX b * P := by
  apply mul_laurentX_sub_injective hab
  dsimp only
  rw [mul_laurentX_sub_demazure hab, map_mul, laurentSwap_laurentX, Equiv.swap_apply_right]
  have h := mul_laurentX_sub_demazure (R := R) hab P
  calc laurentX (R := R) b * (laurentX a * laurentSwap a b P - laurentX b * P)
      = laurentX a * (laurentX b * (laurentSwap a b P - P)) +
          (laurentX a - laurentX b) * (laurentX b * P) := by ring
    _ = laurentX a * ((laurentX a - laurentX b) * laurentDemazure a b P) +
          (laurentX a - laurentX b) * (laurentX b * P) := by rw [← h]
    _ = (laurentX a - laurentX b) * (laurentX a * laurentDemazure a b P + laurentX b * P) := by
          ring

private lemma laurentDemazure_mul_X_other {a b c : Fin n} (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b)
    (P : Laurent R n) :
    laurentDemazure (R := R) a b (laurentX c * P) = laurentX c * laurentDemazure a b P := by
  apply mul_laurentX_sub_injective hab
  dsimp only
  rw [mul_laurentX_sub_demazure hab, map_mul, laurentSwap_laurentX,
    Equiv.swap_apply_of_ne_of_ne hca hcb]
  have h := mul_laurentX_sub_demazure (R := R) hab P
  calc laurentX (R := R) b * (laurentX c * laurentSwap a b P - laurentX c * P)
      = laurentX c * (laurentX b * (laurentSwap a b P - P)) := by ring
    _ = laurentX c * ((laurentX a - laurentX b) * laurentDemazure a b P) := by rw [← h]
    _ = (laurentX a - laurentX b) * (laurentX c * laurentDemazure a b P) := by ring

private lemma laurentSwap_comm_disjoint {a b c d : Fin n}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (P : Laurent R n) :
    laurentSwap (R := R) a b (laurentSwap c d P) = laurentSwap c d (laurentSwap a b P) := by
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add P Q hP hQ => simp [map_add, hP, hQ]
  | single f r =>
    simp only [laurentSwap_single]
    congr 1; ext x
    simp only [Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply, Equiv.symm_swap,
      Equiv.swap_apply_def]
    split_ifs <;> subst_vars <;> trivial

private lemma laurentSwap_demazure_disjoint {a b c d : Fin n}
    (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (P : Laurent R n) :
    laurentSwap (R := R) a b (laurentDemazure c d P) = laurentDemazure c d (laurentSwap a b P) := by
  apply mul_laurentX_sub_injective hcd
  dsimp only
  have h1 := congrArg (laurentSwap (R := R) a b) (mul_laurentX_sub_demazure hcd P)
  simp only [map_mul, map_sub, laurentSwap_laurentX,
    Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm,
    Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm] at h1
  rw [h1, mul_laurentX_sub_demazure hcd, laurentSwap_comm_disjoint hac had hbc hbd]

private lemma laurentDemazure_comm_disjoint {a b c d : Fin n}
    (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (P : Laurent R n) :
    laurentDemazure (R := R) a b (laurentDemazure c d P) =
      laurentDemazure c d (laurentDemazure a b P) := by
  apply mul_laurentX_sub_injective hab
  apply mul_laurentX_sub_injective hcd
  dsimp only
  have hswap1 := laurentSwap_demazure_disjoint (R := R) hcd hac had hbc hbd P
  have hswap2 := laurentSwap_demazure_disjoint (R := R) hab hac.symm hbc.symm had.symm hbd.symm P
  calc (laurentX (R := R) c - laurentX d) *
          ((laurentX a - laurentX b) * laurentDemazure a b (laurentDemazure c d P))
      = (laurentX c - laurentX d) * (laurentX b *
          (laurentSwap a b (laurentDemazure c d P) - laurentDemazure c d P)) := by
            rw [mul_laurentX_sub_demazure hab]
    _ = laurentX b * ((laurentX c - laurentX d) * laurentDemazure c d (laurentSwap a b P) -
          (laurentX c - laurentX d) * laurentDemazure c d P) := by rw [hswap1]; ring
    _ = laurentX b * (laurentX d * (laurentSwap c d (laurentSwap a b P) - laurentSwap a b P) -
          laurentX d * (laurentSwap c d P - P)) := by
            rw [mul_laurentX_sub_demazure hcd, mul_laurentX_sub_demazure hcd]
    _ = laurentX d * (laurentX b * (laurentSwap a b (laurentSwap c d P) - laurentSwap c d P) -
          laurentX b * (laurentSwap a b P - P)) := by
            rw [laurentSwap_comm_disjoint hac had hbc hbd]; ring
    _ = laurentX d * ((laurentX a - laurentX b) * laurentDemazure a b (laurentSwap c d P) -
          (laurentX a - laurentX b) * laurentDemazure a b P) := by
            rw [← mul_laurentX_sub_demazure hab, ← mul_laurentX_sub_demazure hab]
    _ = (laurentX a - laurentX b) * (laurentX d *
          (laurentSwap c d (laurentDemazure a b P) - laurentDemazure a b P)) := by
            rw [hswap2]; ring
    _ = (laurentX c - laurentX d) *
          ((laurentX a - laurentX b) * laurentDemazure c d (laurentDemazure a b P)) := by
            rw [← mul_laurentX_sub_demazure hcd]; ring

private lemma laurentSwap_braid {a b d : Fin n} (hab : a ≠ b) (hbd : b ≠ d) (had : a ≠ d)
    (P : Laurent R n) :
    laurentSwap (R := R) a b (laurentSwap b d (laurentSwap a b P)) =
      laurentSwap b d (laurentSwap a b (laurentSwap b d P)) := by
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add P Q hP hQ => simp [map_add, hP, hQ]
  | single f r =>
    simp only [laurentSwap_single]
    congr 1; ext x
    simp only [Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply, Equiv.symm_swap,
      Equiv.swap_apply_def]
    split_ifs <;> subst_vars <;> trivial

private lemma laurentSwap_swap_demazure {a b d : Fin n} (hab : a ≠ b) (hbd : b ≠ d) (had : a ≠ d)
    (P : Laurent R n) :
    laurentSwap (R := R) a b (laurentSwap b d (laurentDemazure a b P)) =
      laurentDemazure b d (laurentSwap a b (laurentSwap b d P)) := by
  apply mul_laurentX_sub_injective hbd
  dsimp only
  have h1 := congrArg (fun Q ↦ laurentSwap (R := R) a b (laurentSwap b d Q))
    (mul_laurentX_sub_demazure hab P)
  simp only [map_mul, map_sub, laurentSwap_laurentX, Equiv.swap_apply_of_ne_of_ne hab had,
    Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm] at h1
  rw [h1, mul_laurentX_sub_demazure hbd, laurentSwap_braid hab hbd had]

private lemma laurentDemazure_swap_swap {a b d : Fin n} (hab : a ≠ b) (hbd : b ≠ d) (had : a ≠ d)
    (P : Laurent R n) :
    laurentDemazure (R := R) a b (laurentSwap b d (laurentSwap a b P)) =
      laurentSwap b d (laurentSwap a b (laurentDemazure b d P)) := by
  apply mul_laurentX_sub_injective hab
  dsimp only
  have h1 := congrArg (fun Q ↦ laurentSwap (R := R) b d (laurentSwap a b Q))
    (mul_laurentX_sub_demazure hbd P)
  simp only [map_mul, map_sub, laurentSwap_laurentX, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm, Equiv.swap_apply_of_ne_of_ne hab had] at h1
  rw [h1, mul_laurentX_sub_demazure hab, laurentSwap_braid hab hbd had]

private lemma laurentSwap_demazure_swap {a b d : Fin n} (hab : a ≠ b) (hbd : b ≠ d) (had : a ≠ d)
    (P : Laurent R n) :
    laurentSwap (R := R) a b (laurentDemazure b d (laurentSwap a b P)) =
      laurentSwap b d (laurentDemazure a b (laurentSwap b d P)) := by
  apply mul_laurentX_sub_injective had
  dsimp only
  have h1 := congrArg (laurentSwap (R := R) a b)
    (mul_laurentX_sub_demazure hbd (laurentSwap a b P))
  have h2 := congrArg (laurentSwap (R := R) b d)
    (mul_laurentX_sub_demazure hab (laurentSwap b d P))
  simp only [map_mul, map_sub, laurentSwap_laurentX, Equiv.swap_apply_left, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm, Equiv.swap_apply_of_ne_of_ne hab had,
    laurentSwap_involutive] at h1 h2
  rw [h1, h2, laurentSwap_braid hab hbd had]

private lemma mul_X_sub_demazure_triple_aux {a b d : Fin n}
    (hbd : b ≠ d) (had : a ≠ d) (P : Laurent R n) :
    (laurentX (R := R) a - laurentX d) * laurentSwap a b (laurentDemazure b d (laurentSwap a b P)) =
      laurentX d * (laurentSwap a b (laurentSwap b d (laurentSwap a b P)) - P) := by
  have h1 := congrArg (laurentSwap (R := R) a b)
    (mul_laurentX_sub_demazure hbd (laurentSwap a b P))
  simp only [map_mul, map_sub, laurentSwap_laurentX, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm, laurentSwap_involutive] at h1
  exact h1

private lemma mul_laurentX_sub_triple_injective {a b d : Fin n}
    (hab : a ≠ b) (hbd : b ≠ d) (had : a ≠ d) {P Q : Laurent R n}
    (h : (laurentX (R := R) a - laurentX d) *
        ((laurentX b - laurentX d) * ((laurentX a - laurentX b) * P)) =
      (laurentX a - laurentX d) *
        ((laurentX b - laurentX d) * ((laurentX a - laurentX b) * Q))) :
    P = Q :=
  mul_laurentX_sub_injective hab <|
    mul_laurentX_sub_injective hbd <|
      mul_laurentX_sub_injective had h

private lemma laurentBraid_Ti {a b d : Fin n} (hab : a ≠ b) (hbd : b ≠ d) (had : a ≠ d)
    (P : Laurent R n) :
    laurentSwap (R := R) a b (laurentDemazure b d (laurentSwap a b P)) +
      laurentSwap a b (laurentDemazure b d (laurentDemazure a b P)) +
      laurentDemazure a b (laurentDemazure b d (laurentSwap a b P)) =
    laurentDemazure b d (laurentSwap a b (laurentDemazure b d P)) := by
  apply mul_laurentX_sub_triple_injective hab hbd had
  set xa := laurentX (R := R) a; set xb := laurentX (R := R) b; set xd := laurentX (R := R) d
  set si := laurentSwap (R := R) a b; set sj := laurentSwap (R := R) b d
  set Di := laurentDemazure (R := R) a b; set Dj := laurentDemazure (R := R) b d
  have h1 : (xa - xd) * si (Dj (si P)) = xd * (si (sj (si P)) - P) :=
    mul_X_sub_demazure_triple_aux hbd had P
  have h2a : (xa - xd) * si (Dj (Di P)) = xd * (si (sj (Di P)) - si (Di P)) := by
    have h := congrArg si (mul_laurentX_sub_demazure hbd (Di P))
    simp only [map_mul, map_sub, si, laurentSwap_laurentX, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm] at h
    exact h
  have h2b : (xb - xd) * si (sj (Di P)) = xd * (si (sj (si P)) - si (sj P)) := by
    rw [laurentSwap_swap_demazure hab hbd had, mul_laurentX_sub_demazure hbd,
      laurentSwap_braid hab hbd had]
  have h2c : (xa - xb) * si (Di P) = xa * (si P - P) := mul_laurentX_sub_swap_demazure hab P
  have h3a : (xa - xb) * Di (Dj (si P)) = xb * (si (Dj (si P)) - Dj (si P)) :=
    mul_laurentX_sub_demazure hab (Dj (si P))
  have h3b : (xb - xd) * Dj (si P) = xd * (sj (si P) - si P) :=
    mul_laurentX_sub_demazure hbd (si P)
  have h4a : (xb - xd) * Dj (si (Dj P)) = xd * (sj (si (Dj P)) - si (Dj P)) :=
    mul_laurentX_sub_demazure hbd (si (Dj P))
  have h4b : (xa - xb) * sj (si (Dj P)) = xb * (si (sj (si P)) - sj (si P)) := by
    rw [← laurentDemazure_swap_swap hab hbd had, mul_laurentX_sub_demazure hab,
      laurentSwap_braid hab hbd had]
  have h4c : (xa - xd) * si (Dj P) = xd * (si (sj P) - si P) := by
    have h := congrArg si (mul_laurentX_sub_demazure hbd P)
    simp only [map_mul, map_sub, si, laurentSwap_laurentX, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm] at h
    exact h
  have hL1 : (xa - xd) * ((xb - xd) * ((xa - xb) * si (Dj (si P)))) =
      (xb - xd) * (xa - xb) * (xd * (si (sj (si P)) - P)) := by
    rw [← h1]; ring
  have hL2 : (xa - xd) * ((xb - xd) * ((xa - xb) * si (Dj (Di P)))) =
      xd * ((xa - xb) * (xd * (si (sj (si P)) - si (sj P))) -
        (xb - xd) * (xa * (si P - P))) := by
    calc (xa - xd) * ((xb - xd) * ((xa - xb) * si (Dj (Di P))))
        = (xb - xd) * (xa - xb) * ((xa - xd) * si (Dj (Di P))) := by ring
      _ = (xb - xd) * (xa - xb) * (xd * (si (sj (Di P)) - si (Di P))) := by rw [h2a]
      _ = xd * ((xa - xb) * ((xb - xd) * si (sj (Di P))) -
            (xb - xd) * ((xa - xb) * si (Di P))) := by ring
      _ = xd * ((xa - xb) * (xd * (si (sj (si P)) - si (sj P))) -
            (xb - xd) * (xa * (si P - P))) := by rw [h2b, h2c]
  have hL3 : (xa - xd) * ((xb - xd) * ((xa - xb) * Di (Dj (si P)))) =
      xb * ((xb - xd) * (xd * (si (sj (si P)) - P)) -
        (xa - xd) * (xd * (sj (si P) - si P))) := by
    calc (xa - xd) * ((xb - xd) * ((xa - xb) * Di (Dj (si P))))
        = (xa - xd) * (xb - xd) * ((xa - xb) * Di (Dj (si P))) := by ring
      _ = (xa - xd) * (xb - xd) * (xb * (si (Dj (si P)) - Dj (si P))) := by rw [h3a]
      _ = xb * ((xb - xd) * ((xa - xd) * si (Dj (si P))) -
            (xa - xd) * ((xb - xd) * Dj (si P))) := by ring
      _ = xb * ((xb - xd) * (xd * (si (sj (si P)) - P)) -
            (xa - xd) * (xd * (sj (si P) - si P))) := by rw [h1, h3b]
  have hR : (xa - xd) * ((xb - xd) * ((xa - xb) * Dj (si (Dj P)))) =
      xd * ((xa - xd) * (xb * (si (sj (si P)) - sj (si P))) -
        (xa - xb) * (xd * (si (sj P) - si P))) := by
    calc (xa - xd) * ((xb - xd) * ((xa - xb) * Dj (si (Dj P))))
        = (xa - xd) * (xa - xb) * ((xb - xd) * Dj (si (Dj P))) := by ring
      _ = (xa - xd) * (xa - xb) * (xd * (sj (si (Dj P)) - si (Dj P))) := by rw [h4a]
      _ = xd * ((xa - xd) * ((xa - xb) * sj (si (Dj P))) -
            (xa - xb) * ((xa - xd) * si (Dj P))) := by ring
      _ = xd * ((xa - xd) * (xb * (si (sj (si P)) - sj (si P))) -
            (xa - xb) * (xd * (si (sj P) - si P))) := by rw [h4b, h4c]
  simp only [mul_add]
  rw [hL1, hL2, hL3, hR]
  ring

private lemma laurentBraid_Tj {a b d : Fin n} (hab : a ≠ b) (hbd : b ≠ d) (had : a ≠ d)
    (P : Laurent R n) :
    laurentDemazure (R := R) a b (laurentSwap b d (laurentDemazure a b P)) =
      laurentSwap b d (laurentDemazure a b (laurentSwap b d P)) +
      laurentSwap b d (laurentDemazure a b (laurentDemazure b d P)) +
      laurentDemazure b d (laurentDemazure a b (laurentSwap b d P)) := by
  apply mul_laurentX_sub_triple_injective hab hbd had
  set xa := laurentX (R := R) a; set xb := laurentX (R := R) b; set xd := laurentX (R := R) d
  set si := laurentSwap (R := R) a b; set sj := laurentSwap (R := R) b d
  set Di := laurentDemazure (R := R) a b; set Dj := laurentDemazure (R := R) b d
  have h1 : (xa - xd) * sj (Di (sj P)) = xd * (si (sj (si P)) - P) := by
    rw [← laurentSwap_demazure_swap hab hbd had]
    exact mul_X_sub_demazure_triple_aux hbd had P
  have h2a : (xa - xb) * Di (sj (Di P)) = xb * (si (sj (Di P)) - sj (Di P)) :=
    mul_laurentX_sub_demazure hab (sj (Di P))
  have h2b : (xb - xd) * si (sj (Di P)) = xd * (si (sj (si P)) - si (sj P)) := by
    rw [laurentSwap_swap_demazure hab hbd had, mul_laurentX_sub_demazure hbd,
      laurentSwap_braid hab hbd had]
  have h2c : (xa - xd) * sj (Di P) = xd * (sj (si P) - sj P) := by
    have h := congrArg sj (mul_laurentX_sub_demazure hab P)
    simp only [map_mul, map_sub, sj, laurentSwap_laurentX, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hab had] at h
    exact h
  have h3a : (xa - xd) * sj (Di (Dj P)) = xd * (sj (si (Dj P)) - sj (Dj P)) := by
    have h := congrArg sj (mul_laurentX_sub_demazure hab (Dj P))
    simp only [map_mul, map_sub, sj, laurentSwap_laurentX, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hab had] at h
    exact h
  have h3b : (xa - xb) * sj (si (Dj P)) = xb * (si (sj (si P)) - sj (si P)) := by
    rw [← laurentDemazure_swap_swap hab hbd had, mul_laurentX_sub_demazure hab,
      laurentSwap_braid hab hbd had]
  have h3c : (xb - xd) * sj (Dj P) = xb * (sj P - P) := mul_laurentX_sub_swap_demazure hbd P
  have h4a : (xb - xd) * Dj (Di (sj P)) = xd * (sj (Di (sj P)) - Di (sj P)) :=
    mul_laurentX_sub_demazure hbd (Di (sj P))
  have h4b : (xa - xb) * Di (sj P) = xb * (si (sj P) - sj P) :=
    mul_laurentX_sub_demazure hab (sj P)
  have hL : (xa - xd) * ((xb - xd) * ((xa - xb) * Di (sj (Di P)))) =
      xb * ((xa - xd) * (xd * (si (sj (si P)) - si (sj P))) -
        (xb - xd) * (xd * (sj (si P) - sj P))) := by
    calc (xa - xd) * ((xb - xd) * ((xa - xb) * Di (sj (Di P))))
        = (xa - xd) * (xb - xd) * ((xa - xb) * Di (sj (Di P))) := by ring
      _ = (xa - xd) * (xb - xd) * (xb * (si (sj (Di P)) - sj (Di P))) := by rw [h2a]
      _ = xb * ((xa - xd) * ((xb - xd) * si (sj (Di P))) -
            (xb - xd) * ((xa - xd) * sj (Di P))) := by ring
      _ = xb * ((xa - xd) * (xd * (si (sj (si P)) - si (sj P))) -
            (xb - xd) * (xd * (sj (si P) - sj P))) := by rw [h2b, h2c]
  have hR1 : (xa - xd) * ((xb - xd) * ((xa - xb) * sj (Di (sj P)))) =
      (xb - xd) * (xa - xb) * (xd * (si (sj (si P)) - P)) := by
    rw [← h1]; ring
  have hR2 : (xa - xd) * ((xb - xd) * ((xa - xb) * sj (Di (Dj P)))) =
      xd * ((xb - xd) * (xb * (si (sj (si P)) - sj (si P))) -
        (xa - xb) * (xb * (sj P - P))) := by
    calc (xa - xd) * ((xb - xd) * ((xa - xb) * sj (Di (Dj P))))
        = (xb - xd) * (xa - xb) * ((xa - xd) * sj (Di (Dj P))) := by ring
      _ = (xb - xd) * (xa - xb) * (xd * (sj (si (Dj P)) - sj (Dj P))) := by rw [h3a]
      _ = xd * ((xb - xd) * ((xa - xb) * sj (si (Dj P))) -
            (xa - xb) * ((xb - xd) * sj (Dj P))) := by ring
      _ = xd * ((xb - xd) * (xb * (si (sj (si P)) - sj (si P))) -
            (xa - xb) * (xb * (sj P - P))) := by rw [h3b, h3c]
  have hR3 : (xa - xd) * ((xb - xd) * ((xa - xb) * Dj (Di (sj P)))) =
      xd * ((xa - xb) * (xd * (si (sj (si P)) - P)) -
        (xa - xd) * (xb * (si (sj P) - sj P))) := by
    calc (xa - xd) * ((xb - xd) * ((xa - xb) * Dj (Di (sj P))))
        = (xa - xd) * (xa - xb) * ((xb - xd) * Dj (Di (sj P))) := by ring
      _ = (xa - xd) * (xa - xb) * (xd * (sj (Di (sj P)) - Di (sj P))) := by rw [h4a]
      _ = xd * ((xa - xb) * ((xa - xd) * sj (Di (sj P))) -
            (xa - xd) * ((xa - xb) * Di (sj P))) := by ring
      _ = xd * ((xa - xb) * (xd * (si (sj (si P)) - P)) -
            (xa - xd) * (xb * (si (sj P) - sj P))) := by rw [h1, h4b]
  simp only [mul_add]
  rw [hL, hR1, hR2, hR3]
  ring

private lemma laurentDemazure_braid {a b d : Fin n} (hab : a ≠ b) (hbd : b ≠ d) (had : a ≠ d)
    (P : Laurent R n) :
    laurentDemazure (R := R) a b (laurentDemazure b d (laurentDemazure a b P)) =
      laurentDemazure b d (laurentDemazure a b (laurentDemazure b d P)) := by
  apply mul_laurentX_sub_injective hab
  apply mul_laurentX_sub_injective hab
  apply mul_laurentX_sub_injective hbd
  apply mul_laurentX_sub_injective hbd
  apply mul_laurentX_sub_injective had
  dsimp only
  set xa := laurentX (R := R) a; set xb := laurentX (R := R) b; set xd := laurentX (R := R) d
  set si := laurentSwap (R := R) a b; set sj := laurentSwap (R := R) b d
  set Di := laurentDemazure (R := R) a b; set Dj := laurentDemazure (R := R) b d
  have h_siDjDi : (xa - xd) * si (Dj (Di P)) = xd * (si (sj (Di P)) - si (Di P)) := by
    have h := congrArg si (mul_laurentX_sub_demazure hbd (Di P))
    simp only [map_mul, map_sub, si, laurentSwap_laurentX, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm] at h
    exact h
  have h_sisjDi : (xb - xd) * si (sj (Di P)) = xd * (si (sj (si P)) - si (sj P)) := by
    rw [laurentSwap_swap_demazure hab hbd had, mul_laurentX_sub_demazure hbd,
      laurentSwap_braid hab hbd had]
  have h_siDi : (xa - xb) * si (Di P) = xa * (si P - P) := mul_laurentX_sub_swap_demazure hab P
  have h_DjDi : (xb - xd) * Dj (Di P) = xd * (sj (Di P) - Di P) :=
    mul_laurentX_sub_demazure hbd (Di P)
  have h_sjDi : (xa - xd) * sj (Di P) = xd * (sj (si P) - sj P) := by
    have h := congrArg sj (mul_laurentX_sub_demazure hab P)
    simp only [map_mul, map_sub, sj, laurentSwap_laurentX, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hab had] at h
    exact h
  have h_Di : (xa - xb) * Di P = xb * (si P - P) := mul_laurentX_sub_demazure hab P
  have h_sjDiDj : (xa - xd) * sj (Di (Dj P)) = xd * (sj (si (Dj P)) - sj (Dj P)) := by
    have h := congrArg sj (mul_laurentX_sub_demazure hab (Dj P))
    simp only [map_mul, map_sub, sj, laurentSwap_laurentX, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hab had] at h
    exact h
  have h_sjsiDj : (xa - xb) * sj (si (Dj P)) = xb * (si (sj (si P)) - sj (si P)) := by
    rw [← laurentDemazure_swap_swap hab hbd had, mul_laurentX_sub_demazure hab,
      laurentSwap_braid hab hbd had]
  have h_sjDj : (xb - xd) * sj (Dj P) = xb * (sj P - P) := mul_laurentX_sub_swap_demazure hbd P
  have h_DiDj : (xa - xb) * Di (Dj P) = xb * (si (Dj P) - Dj P) :=
    mul_laurentX_sub_demazure hab (Dj P)
  have h_siDj : (xa - xd) * si (Dj P) = xd * (si (sj P) - si P) := by
    have h := congrArg si (mul_laurentX_sub_demazure hbd P)
    simp only [map_mul, map_sub, si, laurentSwap_laurentX, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm] at h
    exact h
  have h_Dj : (xb - xd) * Dj P = xd * (sj P - P) := mul_laurentX_sub_demazure hbd P
  have hL : (xa - xd) * ((xb - xd) * ((xb - xd) * ((xa - xb) *
      ((xa - xb) * Di (Dj (Di P)))))) =
      xb * ((xb - xd) * (xd * ((xa - xb) * (xd * (si (sj (si P)) - si (sj P))) -
          (xb - xd) * (xa * (si P - P)))) -
        (xb - xd) * (xd * ((xa - xb) * (xd * (sj (si P) - sj P)) -
          (xa - xd) * (xb * (si P - P))))) := by
    calc (xa - xd) * ((xb - xd) * ((xb - xd) * ((xa - xb) * ((xa - xb) * Di (Dj (Di P))))))
        = (xa - xd) * (xb - xd) * (xb - xd) * (xa - xb) * ((xa - xb) * Di (Dj (Di P))) := by ring
      _ = (xa - xd) * (xb - xd) * (xb - xd) * (xa - xb) *
            (xb * (si (Dj (Di P)) - Dj (Di P))) := by rw [mul_laurentX_sub_demazure hab]
      _ = xb * ((xb - xd) * (xb - xd) * (xa - xb) * ((xa - xd) * si (Dj (Di P))) -
            (xa - xd) * (xb - xd) * (xa - xb) * ((xb - xd) * Dj (Di P))) := by ring
      _ = xb * ((xb - xd) * (xb - xd) * (xa - xb) * (xd * (si (sj (Di P)) - si (Di P))) -
            (xa - xd) * (xb - xd) * (xa - xb) * (xd * (sj (Di P) - Di P))) := by
              rw [h_siDjDi, h_DjDi]
      _ = xb * ((xb - xd) * (xd * ((xa - xb) * ((xb - xd) * si (sj (Di P))) -
              (xb - xd) * ((xa - xb) * si (Di P)))) -
            (xb - xd) * (xd * ((xa - xb) * ((xa - xd) * sj (Di P)) -
              (xa - xd) * ((xa - xb) * Di P)))) := by ring
      _ = _ := by rw [h_sisjDi, h_siDi, h_sjDi, h_Di]
  have hR : (xa - xd) * ((xb - xd) * ((xb - xd) * ((xa - xb) *
      ((xa - xb) * Dj (Di (Dj P)))))) =
      xd * ((xa - xb) * (xd * ((xb - xd) * (xb * (si (sj (si P)) - sj (si P))) -
          (xa - xb) * (xb * (sj P - P)))) -
        (xa - xb) * (xb * ((xb - xd) * (xd * (si (sj P) - si P)) -
          (xa - xd) * (xd * (sj P - P))))) := by
    calc (xa - xd) * ((xb - xd) * ((xb - xd) * ((xa - xb) * ((xa - xb) * Dj (Di (Dj P))))))
        = (xa - xd) * (xb - xd) * (xa - xb) * (xa - xb) * ((xb - xd) * Dj (Di (Dj P))) := by ring
      _ = (xa - xd) * (xb - xd) * (xa - xb) * (xa - xb) *
            (xd * (sj (Di (Dj P)) - Di (Dj P))) := by rw [mul_laurentX_sub_demazure hbd]
      _ = xd * ((xb - xd) * (xa - xb) * (xa - xb) * ((xa - xd) * sj (Di (Dj P))) -
            (xa - xd) * (xb - xd) * (xa - xb) * ((xa - xb) * Di (Dj P))) := by ring
      _ = xd * ((xb - xd) * (xa - xb) * (xa - xb) * (xd * (sj (si (Dj P)) - sj (Dj P))) -
            (xa - xd) * (xb - xd) * (xa - xb) * (xb * (si (Dj P) - Dj P))) := by
              rw [h_sjDiDj, h_DiDj]
      _ = xd * ((xa - xb) * (xd * ((xb - xd) * ((xa - xb) * sj (si (Dj P))) -
              (xa - xb) * ((xb - xd) * sj (Dj P)))) -
            (xa - xb) * (xb * ((xb - xd) * ((xa - xd) * si (Dj P)) -
              (xa - xd) * ((xb - xd) * Dj P)))) := by ring
      _ = _ := by rw [h_sjsiDj, h_sjDj, h_siDj, h_Dj]
  rw [hL, hR]
  ring

end DemazureLusztig

/-! ### 2. Generic Bernstein–Lusztig Operator Builder -/

section GenericBernstein

variable {R : Type*} [CommRing R] {n : ℕ}
variable {H : Type*} [Ring H] [Algebra R H]

private noncomputable def liftLaurent (h : H) : Laurent R n →ₗ[R] ((Fin n →₀ ℤ) →₀ H) where
  toFun P := P.coeff.mapRange (fun r ↦ r • h) (zero_smul R h)
  map_add' P Q := by
    ext f
    simp [Finsupp.mapRange_apply, add_smul]
  map_smul' c P := by
    ext f
    simp [Finsupp.mapRange_apply, mul_smul]

private lemma liftLaurent_zero_left (P : Laurent R n) :
    liftLaurent (R := R) (n := n) (0 : H) P = 0 := by
  ext g
  simp [liftLaurent]

private lemma liftLaurent_single (h : H) (f : Fin n →₀ ℤ) (r : R) :
    liftLaurent (R := R) (n := n) h (AddMonoidAlgebra.single f r) =
      Finsupp.single f (r • h) := by
  ext g
  rw [liftLaurent, LinearMap.coe_mk, AddHom.coe_mk, AddMonoidAlgebra.coeff_single,
    Finsupp.mapRange_single]

private lemma liftLaurent_add_right (h₁ h₂ : H) (P : Laurent R n) :
    liftLaurent (R := R) (n := n) (h₁ + h₂) P = liftLaurent h₁ P + liftLaurent h₂ P := by
  ext f; simp [liftLaurent, Finsupp.mapRange_apply, smul_add]

private lemma liftLaurent_smul_right (c : R) (h : H) (P : Laurent R n) :
    liftLaurent (R := R) (n := n) (c • h) P = c • liftLaurent h P := by
  ext f
  change P.coeff f • (c • h) = c • (P.coeff f • h)
  exact smul_comm _ _ _

private noncomputable def bernsteinOp (φ : Laurent R n →ₗ[R] Laurent R n) (a : H) :
    Module.End R ((Fin n →₀ ℤ) →₀ H) :=
  Finsupp.lsum R fun f ↦
    { toFun := fun h ↦ liftLaurent (a * h) (φ (AddMonoidAlgebra.single f (1 : R)))
      map_add' := fun h₁ h₂ ↦ by rw [mul_add, liftLaurent_add_right]
      map_smul' := fun c h ↦ by
        simp only [RingHom.id_apply, mul_smul_comm, liftLaurent_smul_right] }

private lemma bernsteinOp_single (φ : Laurent R n →ₗ[R] Laurent R n) (a : H)
    (f : Fin n →₀ ℤ) (h : H) :
    bernsteinOp (R := R) φ a (Finsupp.single f h) =
      liftLaurent (a * h) (φ (AddMonoidAlgebra.single f (1 : R))) := by
  simp [bernsteinOp, liftLaurent_zero_left]

private lemma bernsteinOp_liftLaurent (φ : Laurent R n →ₗ[R] Laurent R n) (a : H)
    (P : Laurent R n) (h : H) :
    bernsteinOp (R := R) φ a (liftLaurent h P) = liftLaurent (a * h) (φ P) := by
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add P Q hP hQ => simp [map_add, hP, hQ]
  | single f r =>
    rw [liftLaurent_single, bernsteinOp_single,
      show AddMonoidAlgebra.single f r = r • AddMonoidAlgebra.single f (1 : R) by
        rw [AddMonoidAlgebra.smul_single', mul_one],
      map_smul, map_smul, mul_smul_comm, liftLaurent_smul_right]

private lemma bernsteinOp_comp (φ₁ φ₂ : Laurent R n →ₗ[R] Laurent R n) (a₁ a₂ : H) :
    bernsteinOp (R := R) φ₁ a₁ * bernsteinOp φ₂ a₂ =
      bernsteinOp (φ₁.comp φ₂) (a₁ * a₂) := by
  refine Finsupp.lhom_ext' fun f ↦ LinearMap.ext fun h ↦ ?_
  change bernsteinOp φ₁ a₁ (bernsteinOp φ₂ a₂ (Finsupp.single f h)) =
    bernsteinOp (φ₁.comp φ₂) (a₁ * a₂) (Finsupp.single f h)
  rw [bernsteinOp_single, bernsteinOp_liftLaurent, bernsteinOp_single, LinearMap.comp_apply,
    mul_assoc]

private lemma bernsteinOp_add_left (φ₁ φ₂ : Laurent R n →ₗ[R] Laurent R n) (a : H) :
    bernsteinOp (R := R) (φ₁ + φ₂) a = bernsteinOp φ₁ a + bernsteinOp φ₂ a := by
  refine Finsupp.lhom_ext' fun f ↦ LinearMap.ext fun h ↦ ?_
  simp [bernsteinOp_single, map_add]

private lemma bernsteinOp_add_right (φ : Laurent R n →ₗ[R] Laurent R n) (a₁ a₂ : H) :
    bernsteinOp (R := R) φ (a₁ + a₂) = bernsteinOp φ a₁ + bernsteinOp φ a₂ := by
  refine Finsupp.lhom_ext' fun f ↦ LinearMap.ext fun h ↦ ?_
  simp [bernsteinOp_single, add_mul, liftLaurent_add_right]

private lemma bernsteinOp_smul_left (c : R) (φ : Laurent R n →ₗ[R] Laurent R n) (a : H) :
    bernsteinOp (R := R) (c • φ) a = c • bernsteinOp φ a := by
  refine Finsupp.lhom_ext' fun f ↦ LinearMap.ext fun h ↦ ?_
  simp [bernsteinOp_single, map_smul]

private lemma bernsteinOp_smul_right (c : R) (φ : Laurent R n →ₗ[R] Laurent R n) (a : H) :
    bernsteinOp (R := R) φ (c • a) = c • bernsteinOp φ a := by
  refine Finsupp.lhom_ext' fun f ↦ LinearMap.ext fun h ↦ ?_
  simp [bernsteinOp_single, liftLaurent_smul_right]

private lemma bernsteinOp_id_one :
    bernsteinOp (R := R) (n := n) (H := H) LinearMap.id 1 = 1 := by
  refine Finsupp.lhom_ext' fun f ↦ LinearMap.ext fun h ↦ ?_
  simp [bernsteinOp_single, liftLaurent_single]

private noncomputable def bernsteinX (k : Fin n) : Module.End R ((Fin n →₀ ℤ) →₀ H) :=
  bernsteinOp (LinearMap.mulLeft R (laurentX k)) 1

private noncomputable def bernsteinXInv (k : Fin n) : Module.End R ((Fin n →₀ ℤ) →₀ H) :=
  bernsteinOp (LinearMap.mulLeft R (laurentXInv k)) 1

private lemma bernsteinX_single (k : Fin n) (f : Fin n →₀ ℤ) (h : H) :
    bernsteinX (R := R) (H := H) k (Finsupp.single f h) =
      Finsupp.single (f + Finsupp.single k 1) h := by
  simp [bernsteinX, bernsteinOp_single, laurentX_mul_single, liftLaurent_single]

private lemma bernsteinX_mul_inv (k : Fin n) :
    bernsteinX (R := R) (H := H) k * bernsteinXInv k = 1 := by
  rw [bernsteinX, bernsteinXInv, bernsteinOp_comp, mul_one]
  have h : (LinearMap.mulLeft R (laurentX (R := R) k)).comp
      (LinearMap.mulLeft R (laurentXInv k)) = LinearMap.id := by
    refine LinearMap.ext fun P ↦ ?_
    simp [← mul_assoc, laurentX_mul_inv]
  rw [h, bernsteinOp_id_one]

private lemma bernsteinX_inv_mul (k : Fin n) :
    bernsteinXInv (R := R) (H := H) k * bernsteinX k = 1 := by
  rw [bernsteinX, bernsteinXInv, bernsteinOp_comp, mul_one]
  have h : (LinearMap.mulLeft R (laurentXInv (R := R) k)).comp
      (LinearMap.mulLeft R (laurentX k)) = LinearMap.id := by
    refine LinearMap.ext fun P ↦ ?_
    simp [← mul_assoc, laurentX_inv_mul]
  rw [h, bernsteinOp_id_one]

private noncomputable def bernsteinUnitX (k : Fin n) : (Module.End R ((Fin n →₀ ℤ) →₀ H))ˣ where
  val := bernsteinX k
  inv := bernsteinXInv k
  val_inv := bernsteinX_mul_inv k
  inv_val := bernsteinX_inv_mul k

private noncomputable def bernsteinG (c : R) (a b : Fin n) (T : H) :
    Module.End R ((Fin n →₀ ℤ) →₀ H) :=
  bernsteinOp (laurentSwap a b).toLinearMap T + c • bernsteinOp (laurentDemazure a b) 1

private lemma bernsteinG_mul_self {c : R} {a b : Fin n} (hab : a ≠ b) {T : H}
    (hT : T * T = c • T + 1) :
    bernsteinG (R := R) c a b T * bernsteinG c a b T = c • bernsteinG c a b T + 1 := by
  unfold bernsteinG
  simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, bernsteinOp_comp, mul_one, one_mul,
    hT, bernsteinOp_add_right, bernsteinOp_smul_right]
  have hss : (laurentSwap (R := R) a b).toLinearMap.comp (laurentSwap a b).toLinearMap =
      LinearMap.id := LinearMap.ext fun P ↦ laurentSwap_involutive a b P
  have hDD : (laurentDemazure (R := R) a b).comp (laurentDemazure a b) = laurentDemazure a b := by
    refine LinearMap.ext fun P ↦ ?_
    exact laurentDemazure_idem hab P
  have hDs : (laurentDemazure (R := R) a b).comp (laurentSwap a b).toLinearMap +
      (laurentSwap a b).toLinearMap.comp (laurentDemazure a b) + LinearMap.id =
      (laurentSwap a b).toLinearMap := by
    refine LinearMap.ext fun P ↦ ?_
    have h := laurentDemazure_swap_add (R := R) hab P
    simp only [LinearMap.add_apply, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
      LinearMap.id_apply]
    linear_combination h
  rw [hss, hDD, bernsteinOp_id_one]
  have hTterm : bernsteinOp (R := R) LinearMap.id T +
      bernsteinOp ((laurentSwap a b).toLinearMap.comp (laurentDemazure a b)) T +
      bernsteinOp ((laurentDemazure a b).comp (laurentSwap a b).toLinearMap) T =
      bernsteinOp (laurentSwap a b).toLinearMap T := by
    rw [← bernsteinOp_add_left, ← bernsteinOp_add_left]
    have heq : LinearMap.id + (laurentSwap (R := R) a b).toLinearMap.comp (laurentDemazure a b) +
        (laurentDemazure a b).comp (laurentSwap a b).toLinearMap =
        (laurentSwap a b).toLinearMap := by
      refine LinearMap.ext fun P ↦ ?_
      have h := laurentDemazure_swap_add (R := R) hab P
      simp only [LinearMap.add_apply, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
        LinearMap.id_apply]
      linear_combination h
    rw [heq]
  rw [← hTterm]
  simp only [smul_add]
  abel

private lemma bernsteinG_mul_X_left {c : R} {a b : Fin n} (hab : a ≠ b) (T : H) :
    bernsteinG (R := R) c a b T * bernsteinX a =
      bernsteinX b * bernsteinG c a b T - c • bernsteinX b := by
  unfold bernsteinG bernsteinX
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, bernsteinOp_comp, mul_one, one_mul]
  have hs : (laurentSwap (R := R) a b).toLinearMap.comp (LinearMap.mulLeft R (laurentX a)) =
      (LinearMap.mulLeft R (laurentX b)).comp (laurentSwap a b).toLinearMap := by
    refine LinearMap.ext fun P ↦ ?_
    simp [map_mul, laurentSwap_laurentX]
  have hD : (laurentDemazure (R := R) a b).comp (LinearMap.mulLeft R (laurentX a)) =
      (LinearMap.mulLeft R (laurentX b)).comp (laurentDemazure a b) -
        LinearMap.mulLeft R (laurentX b) := by
    refine LinearMap.ext fun P ↦ ?_
    exact laurentDemazure_mul_X_left hab P
  rw [hs, hD]
  have hsub : bernsteinOp (R := R)
      ((LinearMap.mulLeft R (laurentX b)).comp (laurentDemazure a b) -
        LinearMap.mulLeft R (laurentX b)) (1 : H) =
      bernsteinOp ((LinearMap.mulLeft R (laurentX b)).comp (laurentDemazure a b)) 1 -
        bernsteinOp (LinearMap.mulLeft R (laurentX b)) 1 := by
    apply eq_sub_of_add_eq
    rw [← bernsteinOp_add_left, sub_add_cancel]
  rw [hsub, smul_sub]
  abel

private lemma bernsteinG_mul_X_mul_G {c : R} {a b : Fin n} (hab : a ≠ b) {T : H}
    (hT : T * T = c • T + 1) :
    bernsteinG (R := R) c a b T * bernsteinX a * bernsteinG c a b T = bernsteinX b := by
  rw [bernsteinG_mul_X_left hab T, sub_mul, smul_mul_assoc, mul_assoc,
    bernsteinG_mul_self hab hT, mul_add, mul_smul_comm, mul_one]
  abel

private lemma bernsteinX_comm (a b : Fin n) :
    bernsteinX (R := R) (H := H) a * bernsteinX b = bernsteinX b * bernsteinX a := by
  simp only [bernsteinX, bernsteinOp_comp, mul_one]
  have heq : (LinearMap.mulLeft R (laurentX (R := R) a)).comp (LinearMap.mulLeft R (laurentX b)) =
      (LinearMap.mulLeft R (laurentX b)).comp (LinearMap.mulLeft R (laurentX a)) :=
    LinearMap.ext fun P ↦ by simp [mul_left_comm]
  rw [heq]

private lemma bernsteinG_braid0 {c : R} {a b : Fin n} (hab : a ≠ b) {T : H}
    (hT : T * T = c • T + 1) :
    bernsteinG (R := R) c a b T * bernsteinX a * bernsteinG c a b T * bernsteinX a =
      bernsteinX a * bernsteinG c a b T * bernsteinX a * bernsteinG c a b T := by
  have h1 := bernsteinG_mul_X_mul_G (R := R) hab hT
  calc bernsteinG c a b T * bernsteinX a * bernsteinG c a b T * bernsteinX a
      = bernsteinX b * bernsteinX a := by rw [h1]
    _ = bernsteinX a * bernsteinX b := bernsteinX_comm b a
    _ = bernsteinX a * (bernsteinG c a b T * bernsteinX a * bernsteinG c a b T) := by rw [← h1]
    _ = bernsteinX a * bernsteinG c a b T * bernsteinX a * bernsteinG c a b T := by
          simp only [mul_assoc]

private lemma bernsteinX_comm_G {c : R} {a b k : Fin n} (hab : a ≠ b) (hka : k ≠ a) (hkb : k ≠ b)
    (T : H) :
    bernsteinX (R := R) k * bernsteinG c a b T = bernsteinG c a b T * bernsteinX k := by
  unfold bernsteinG bernsteinX
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, bernsteinOp_comp, one_mul, mul_one]
  have hs : (LinearMap.mulLeft R (laurentX (R := R) k)).comp (laurentSwap a b).toLinearMap =
      (laurentSwap a b).toLinearMap.comp (LinearMap.mulLeft R (laurentX k)) := by
    refine LinearMap.ext fun P ↦ ?_
    simp [map_mul, laurentSwap_laurentX, Equiv.swap_apply_of_ne_of_ne hka hkb]
  have hD : (LinearMap.mulLeft R (laurentX (R := R) k)).comp (laurentDemazure a b) =
      (laurentDemazure a b).comp (LinearMap.mulLeft R (laurentX k)) := by
    refine LinearMap.ext fun P ↦ ?_
    exact (laurentDemazure_mul_X_other hab hka hkb P).symm
  rw [hs, hD]

private lemma bernsteinG_comm_disjoint {c : R} {a b d e : Fin n}
    (hab : a ≠ b) (hde : d ≠ e) (had : a ≠ d) (hae : a ≠ e) (hbd : b ≠ d) (hbe : b ≠ e)
    {T₁ T₂ : H} (hT : T₁ * T₂ = T₂ * T₁) :
    bernsteinG (R := R) c a b T₁ * bernsteinG c d e T₂ =
      bernsteinG c d e T₂ * bernsteinG c a b T₁ := by
  unfold bernsteinG
  simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, bernsteinOp_comp, one_mul, mul_one]
  have h1 : (laurentSwap (R := R) a b).toLinearMap.comp (laurentSwap d e).toLinearMap =
      (laurentSwap d e).toLinearMap.comp (laurentSwap a b).toLinearMap := by
    refine LinearMap.ext fun P ↦ ?_
    exact laurentSwap_comm_disjoint had hae hbd hbe P
  have h2 : (laurentSwap (R := R) a b).toLinearMap.comp (laurentDemazure d e) =
      (laurentDemazure d e).comp (laurentSwap a b).toLinearMap := by
    refine LinearMap.ext fun P ↦ ?_
    exact laurentSwap_demazure_disjoint hde had hae hbd hbe P
  have h3 : (laurentDemazure (R := R) a b).comp (laurentSwap d e).toLinearMap =
      (laurentSwap d e).toLinearMap.comp (laurentDemazure a b) := by
    refine LinearMap.ext fun P ↦ ?_
    exact (laurentSwap_demazure_disjoint hab had.symm hbd.symm hae.symm hbe.symm P).symm
  have h4 : (laurentDemazure (R := R) a b).comp (laurentDemazure d e) =
      (laurentDemazure d e).comp (laurentDemazure a b) := by
    refine LinearMap.ext fun P ↦ ?_
    exact laurentDemazure_comm_disjoint hab hde had hae hbd hbe P
  rw [h1, h2, h3, h4, hT]
  simp only [smul_add]
  abel

private lemma bernsteinG_braid {c : R} {a b d : Fin n} (hab : a ≠ b) (hbd : b ≠ d) (had : a ≠ d)
    {T₁ T₂ : H} (hT₁ : T₁ * T₁ = c • T₁ + 1) (hT₂ : T₂ * T₂ = c • T₂ + 1)
    (hbr : T₁ * T₂ * T₁ = T₂ * T₁ * T₂) :
    bernsteinG (R := R) c a b T₁ * bernsteinG c b d T₂ * bernsteinG c a b T₁ =
      bernsteinG c b d T₂ * bernsteinG c a b T₁ * bernsteinG c b d T₂ := by
  set si := (laurentSwap (R := R) a b).toLinearMap
  set sj := (laurentSwap (R := R) b d).toLinearMap
  set Di := laurentDemazure (R := R) a b
  set Dj := laurentDemazure (R := R) b d
  unfold bernsteinG
  simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, bernsteinOp_comp, one_mul, mul_one,
    hT₁, hT₂, bernsteinOp_add_right, bernsteinOp_smul_right]
  have hsss : si.comp (sj.comp si) = sj.comp (si.comp sj) := by
    refine LinearMap.ext fun P ↦ ?_
    exact laurentSwap_braid hab hbd had P
  have hssD : si.comp (sj.comp Di) = Dj.comp (si.comp sj) := by
    refine LinearMap.ext fun P ↦ ?_
    exact laurentSwap_swap_demazure hab hbd had P
  have hDss : Di.comp (sj.comp si) = sj.comp (si.comp Dj) := by
    refine LinearMap.ext fun P ↦ ?_
    exact laurentDemazure_swap_swap hab hbd had P
  have hsDs : si.comp (Dj.comp si) = sj.comp (Di.comp sj) := by
    refine LinearMap.ext fun P ↦ ?_
    exact laurentSwap_demazure_swap hab hbd had P
  have hDDD : Di.comp (Dj.comp Di) = Dj.comp (Di.comp Dj) := by
    refine LinearMap.ext fun P ↦ ?_
    exact laurentDemazure_braid hab hbd had P
  have hTi : bernsteinOp (R := R) (si.comp (Dj.comp si)) T₁ +
      bernsteinOp (si.comp (Dj.comp Di)) T₁ + bernsteinOp (Di.comp (Dj.comp si)) T₁ =
      bernsteinOp (Dj.comp (si.comp Dj)) T₁ := by
    rw [← bernsteinOp_add_left, ← bernsteinOp_add_left]
    have heq : si.comp (Dj.comp si) + si.comp (Dj.comp Di) + Di.comp (Dj.comp si) =
        Dj.comp (si.comp Dj) := LinearMap.ext fun P ↦ laurentBraid_Ti hab hbd had P
    rw [heq]
  have hTj : bernsteinOp (R := R) (Di.comp (sj.comp Di)) T₂ =
      bernsteinOp (sj.comp (Di.comp sj)) T₂ + bernsteinOp (sj.comp (Di.comp Dj)) T₂ +
      bernsteinOp (Dj.comp (Di.comp sj)) T₂ := by
    rw [← bernsteinOp_add_left, ← bernsteinOp_add_left]
    have heq : Di.comp (sj.comp Di) =
        sj.comp (Di.comp sj) + sj.comp (Di.comp Dj) + Dj.comp (Di.comp sj) :=
      LinearMap.ext fun P ↦ laurentBraid_Tj hab hbd had P
    rw [heq]
  simp only [LinearMap.comp_assoc, mul_assoc] at hsss hssD hDss hsDs hDDD hTi hTj ⊢
  dsimp only [si, sj, Di, Dj] at hsss hssD hDss hsDs hDDD hTi hTj ⊢
  rw [show T₁ * (T₂ * T₁) = T₂ * (T₁ * T₂) by simpa [mul_assoc] using hbr]
  rw [hsss, hssD, hDss, hDDD, ← hTi, hTj, hsDs]
  simp only [smul_add]
  abel

end GenericBernstein

/-! ### 3. Bernstein Representation and Lambropoulou Basis $\Sigma_n$ -/

namespace GeneralizedTypeB

section BernsteinRep

variable (R : Type*) [CommRing R] (u : Rˣ)

/-- Carrier $R$-module for the Bernstein regular representation of `GeneralizedTypeB R u n`:
finitely supported functions from exponent vectors `Fin n → ℤ` to `TypeAHeckeAlgebra R u n`. -/
abbrev BernsteinSpace (n : ℕ) := (Fin n → ℤ) →₀ TauCeti.TypeAHeckeAlgebra R u n

private noncomputable def finFinsuppEquiv (n : ℕ) :
    ((Fin n →₀ ℤ) →₀ TauCeti.TypeAHeckeAlgebra R u n) ≃ₗ[R] BernsteinSpace R u n :=
  Finsupp.domLCongr (R := R) (M := TauCeti.TypeAHeckeAlgebra R u n) Finsupp.equivFunOnFinite

private noncomputable def finBernsteinRepAux : (n : ℕ) →
    GeneralizedTypeB R u n →ₐ[R]
      Module.End R ((Fin n →₀ ℤ) →₀ TauCeti.TypeAHeckeAlgebra R u n)
  | 0 =>
    (Algebra.lsmul R R ((Fin 0 →₀ ℤ) →₀ TauCeti.TypeAHeckeAlgebra R u 0)).comp
      (algEquivZero R u).symm.toAlgHom
  | n + 1 =>
    lift (u := u) (n := n + 1)
      (bernsteinUnitX (R := R) (n := n + 1) (H := TauCeti.TypeAHeckeAlgebra R u (n + 1)) 0)
      (fun i : Fin n ↦
        bernsteinG ((u : R) - ↑u⁻¹) i.castSucc i.succ
          (TauCeti.TypeAHeckeAlgebra.T (n := n + 1) u i))
      (fun i ↦ bernsteinG_mul_self (by simp [Fin.ext_iff])
        (TauCeti.TypeAHeckeAlgebra.T_mul_self (n := n + 1) i))
      (fun h0 ↦ by
        have hcast : (⟨0, h0⟩ : Fin n).castSucc = 0 := rfl
        rw [hcast]
        exact bernsteinG_braid0 (by simp [Fin.ext_iff])
          (TauCeti.TypeAHeckeAlgebra.T_mul_self (n := n + 1) _))
      (fun i hi ↦ bernsteinX_comm_G (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]) _)
      (fun {i j} hij ↦ by
        have hjeq : i.succ = j.castSucc := Fin.ext hij
        rw [hjeq]
        exact bernsteinG_braid (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]; omega)
          (TauCeti.TypeAHeckeAlgebra.T_mul_self (n := n + 1) i)
          (TauCeti.TypeAHeckeAlgebra.T_mul_self (n := n + 1) j)
          (TauCeti.TypeAHeckeAlgebra.T_braid (n := n + 1) (Or.inl hij)))
      (fun {i j} hij ↦ bernsteinG_comm_disjoint (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)
        (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)
        (TauCeti.TypeAHeckeAlgebra.commute_T (n := n + 1) (Or.inl hij)).eq)

/-- The faithful Bernstein–Lusztig regular representation of `GeneralizedTypeB R u n` on
`BernsteinSpace R u n = (Fin n → ℤ) →₀ TypeAHeckeAlgebra R u n`. -/
noncomputable def bernsteinRep (n : ℕ) :
    GeneralizedTypeB R u n →ₐ[R] Module.End R (BernsteinSpace R u n) :=
  (LinearEquiv.conjAlgEquiv R (finFinsuppEquiv R u n)).toAlgHom.comp (finBernsteinRepAux R u n)

private lemma finBernsteinRepAux_t {n : ℕ} :
    finBernsteinRepAux R u (n + 1) (t u) = bernsteinX (0 : Fin (n + 1)) := by
  dsimp only [finBernsteinRepAux]
  exact lift_t _ _ _ _ _ _ _

private lemma finBernsteinRepAux_g {n : ℕ} (i : Fin n) :
    finBernsteinRepAux R u (n + 1) (g u i) =
      bernsteinG ((u : R) - ↑u⁻¹) i.castSucc i.succ
        (TauCeti.TypeAHeckeAlgebra.T (n := n + 1) u i) := by
  dsimp only [finBernsteinRepAux]
  exact lift_g (n := n + 1) _ _ _ _ _ _ _ i

private lemma finBernsteinRepAux_loop {n : ℕ} (k : Fin n) :
    finBernsteinRepAux R u n (loop u k) = bernsteinX k := by
  obtain ⟨k, hk⟩ := k
  induction k with
  | zero =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    change finBernsteinRepAux R u (m + 1) (loop u (0 : Fin (m + 1))) = bernsteinX 0
    rw [loop_zero, finBernsteinRepAux_t]
  | succ k ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hstep : loop (R := R) u (⟨k, by omega⟩ : Fin m).succ =
        g (n := m + 1) u ⟨k, by omega⟩ * loop u (⟨k, by omega⟩ : Fin m).castSucc *
          g (n := m + 1) u ⟨k, by omega⟩ :=
      loop_succ u ⟨k, by omega⟩
    change finBernsteinRepAux R u (m + 1) (loop u (⟨k, by omega⟩ : Fin m).succ) =
      bernsteinX (⟨k, by omega⟩ : Fin m).succ
    rw [hstep, map_mul, map_mul, finBernsteinRepAux_g,
      show (⟨k, by omega⟩ : Fin m).castSucc = ⟨k, by omega⟩ from rfl, ih (by omega)]
    exact bernsteinG_mul_X_mul_G (by simp [Fin.ext_iff])
      (TauCeti.TypeAHeckeAlgebra.T_mul_self (n := m + 1) _)

private lemma finBernsteinRepAux_typeAHom_single_zero {n : ℕ}
    (x h : TauCeti.TypeAHeckeAlgebra R u n) :
    finBernsteinRepAux R u n (typeAHom R u n x) (Finsupp.single 0 h) =
      Finsupp.single 0 (x * h) := by
  revert h
  obtain ⟨p, rfl⟩ := TauCeti.TypeAHeckeAlgebra.mkAlgHom_surjective (R := R) (q := u) (n := n) x
  induction p using FreeAlgebra.induction with
  | grade0 r =>
    intro h
    simp [AlgHom.commutes, Algebra.smul_def, Finsupp.smul_single]
  | grade1 i =>
    intro h
    rw [TauCeti.TypeAHeckeAlgebra.mkAlgHom_ι]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by have := i.2; omega : n ≠ 0)
    rw [typeAHom_T, finBernsteinRepAux_g]
    simp only [bernsteinG, LinearMap.add_apply, LinearMap.smul_apply, bernsteinOp_single,
      AlgEquiv.toLinearMap_apply]
    have h1 : AddMonoidAlgebra.single (0 : Fin (m + 1) →₀ ℤ) (1 : R) = 1 :=
      (AddMonoidAlgebra.one_def).symm
    rw [h1, map_one, laurentDemazure_one (by simp [Fin.ext_iff]), map_zero, smul_zero, add_zero,
      ← h1, liftLaurent_single, one_smul]
  | add x y hx hy =>
    intro h
    simp [map_add, add_mul, Finsupp.single_add, hx h, hy h]
  | mul x y hx hy =>
    intro h
    simp [map_mul, hx, hy, mul_assoc]

/-- Evaluation of `bernsteinRep` on the loop generator `t`. -/
theorem bernsteinRep_t {n : ℕ} (f : Fin (n + 1) → ℤ)
    (h : TauCeti.TypeAHeckeAlgebra R u (n + 1)) :
    bernsteinRep R u (n + 1) (t u) (Finsupp.single f h) =
      Finsupp.single (f + Pi.single 0 1) h := by
  change finFinsuppEquiv R u (n + 1)
    (finBernsteinRepAux R u (n + 1) (t u)
      ((finFinsuppEquiv R u (n + 1)).symm (Finsupp.single f h))) = _
  have hsymm : (finFinsuppEquiv R u (n + 1)).symm (Finsupp.single f h) =
      Finsupp.single (Finsupp.equivFunOnFinite.symm f) h := by
    simp [finFinsuppEquiv]
  rw [finBernsteinRepAux_t, hsymm, bernsteinX_single]
  simp only [finFinsuppEquiv, Finsupp.domLCongr_single]
  congr 1
  ext k
  simp [Pi.single_apply, Finsupp.single_apply, eq_comm]

/-- Evaluation of `bernsteinRep` on the Bernstein looping element `loop u k`. -/
theorem bernsteinRep_loop {n : ℕ} (k : Fin n) (f : Fin n → ℤ)
    (h : TauCeti.TypeAHeckeAlgebra R u n) :
    bernsteinRep R u n (loop u k) (Finsupp.single f h) =
      Finsupp.single (f + Pi.single k 1) h := by
  change finFinsuppEquiv R u n
    (finBernsteinRepAux R u n (loop u k)
      ((finFinsuppEquiv R u n).symm (Finsupp.single f h))) = _
  have hsymm : (finFinsuppEquiv R u n).symm (Finsupp.single f h) =
      Finsupp.single (Finsupp.equivFunOnFinite.symm f) h := by
    simp [finFinsuppEquiv]
  rw [finBernsteinRepAux_loop, hsymm, bernsteinX_single]
  simp only [finFinsuppEquiv, Finsupp.domLCongr_single]
  congr 1
  ext j
  simp [Pi.single_apply, Finsupp.single_apply, eq_comm]

/-- Evaluation of `bernsteinRep` on `typeAHom R u n x` applied to `Finsupp.single 0 h`. -/
theorem bernsteinRep_typeAHom_single_zero {n : ℕ} (x h : TauCeti.TypeAHeckeAlgebra R u n) :
    bernsteinRep R u n (typeAHom R u n x) (Finsupp.single 0 h) = Finsupp.single 0 (x * h) := by
  revert h
  obtain ⟨p, rfl⟩ := TauCeti.TypeAHeckeAlgebra.mkAlgHom_surjective (R := R) (q := u) (n := n) x
  induction p using FreeAlgebra.induction with
  | grade0 r =>
    intro h
    simp [AlgHom.commutes, Algebra.smul_def, Finsupp.smul_single]
  | grade1 i =>
    intro h
    rw [TauCeti.TypeAHeckeAlgebra.mkAlgHom_ι]
    change finFinsuppEquiv R u n
      (finBernsteinRepAux R u n (typeAHom R u n (TauCeti.TypeAHeckeAlgebra.T u i))
        ((finFinsuppEquiv R u n).symm (Finsupp.single 0 h))) = _
    have h0 : (Finsupp.equivFunOnFinite.symm (0 : Fin n → ℤ) : Fin n →₀ ℤ) = 0 := by ext; rfl
    have hsymm : (finFinsuppEquiv R u n).symm (Finsupp.single 0 h) = Finsupp.single 0 h := by
      simp [finFinsuppEquiv, h0]
    rw [hsymm, finBernsteinRepAux_typeAHom_single_zero]
    have h0' : (Finsupp.equivFunOnFinite (0 : Fin n →₀ ℤ) : Fin n → ℤ) = 0 := rfl
    simp [finFinsuppEquiv, h0']
  | add a b ha hb =>
    intro h
    simp [map_add, add_mul, Finsupp.single_add, ha h, hb h]
  | mul a b ha hb =>
    intro h
    simp [map_mul, ha, hb, mul_assoc]

end BernsteinRep

end GeneralizedTypeB

end HeckeAlgebra
