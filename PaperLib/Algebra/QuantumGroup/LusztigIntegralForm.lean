/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Defs
public import PaperLib.Algebra.QuantumGroup.LusztigDividedPowers

import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import PaperLib.Algebra.OreExtension.QuantumBorelTowerInterop.UqSl2OreBorelDrinfeldJimboBridge

/-!
# Lusztig Integral Form, General-Rank Triangular Surjectivity, and Rank-One Integral Basis

Building on the generic Laurent ground ring $\mathcal{A} = \mathbb{Z}[v, v^{-1}]$ and general-rank
divided-power calculus in `PaperLib.Algebra.QuantumGroup.LusztigDividedPowers`, this module defines
Lusztig's divided-power integral form $U_{\mathcal{A}}(D) \subseteq U_{\mathbb{Q}(v)}(D)$ together
with its triangular subalgebras $U_{\mathcal{A}}^+(D)$, $U_{\mathcal{A}}^-(D)$, and
$U_{\mathcal{A}}^0(D)$, proves Cartan binomial closure, commutativity of $U_{\mathcal{A}}^0(D)$,
stability under the Chevalley involution, Cartan involution, and Hopf antipode, and general-rank
surjectivity of the integral triangular multiplication map $\mu_{\mathcal{A}}$. In rank one
($D = \mathrm{sl}_2$), it establishes PBW linear independence over an arbitrary field `K` whenever
$q - q^{-1} \neq 0$, constructs explicit free $\mathcal{A}$-bases for
$U_{\mathcal{A}}^+(\mathfrak{sl}_2)$, $U_{\mathcal{A}}^-(\mathfrak{sl}_2)$,
$U_{\mathcal{A}}^0(\mathfrak{sl}_2)$, and $U_{\mathcal{A}}(\mathfrak{sl}_2)$, and proves the exact
integral triangular decomposition isomorphism
$U_{\mathcal{A}}^-(\mathfrak{sl}_2) \otimes_{\mathcal{A}} U_{\mathcal{A}}^0(\mathfrak{sl}_2)
\otimes_{\mathcal{A}} U_{\mathcal{A}}^+(\mathfrak{sl}_2) \simeq_{\mathcal{A}}
U_{\mathcal{A}}(\mathfrak{sl}_2)$. All results are proved unconditionally under standard Lean
axioms.

## Main declarations

* `lusztigForm`, `lusztigPosForm`, `lusztigNegForm`, `lusztigCartanForm`,
  `lusztigPosForm_le_lusztigForm`, `lusztigNegForm_le_lusztigForm`,
  `cartanBinomial_mem_lusztigForm`, `lusztigCartanForm_le_lusztigForm`,
  `lusztigCartanForm_commute`, `chevalley_mem_lusztigForm`, `cartanInvolution_mem_lusztigForm`,
  `antipode_mem_lusztigForm`, `triangularMul`, `triangularMul_tmul`, `triangularMul_surjective`.
* `sl2PbwMonomial`, `sl2PbwLinearIndependent`, `sl2IntegralBasisElem`, `sl2IntegralPosBasis`,
  `sl2IntegralNegBasis`, `sl2IntegralCartanBasis`, `sl2IntegralBasis`, `sl2TriangularEquiv`,
  `sl2TriangularEquiv_toLinearMap`.

## References

* G. Lusztig, *Quantum groups at roots of 1*, Geom. Dedicata 35 (1990), 89–113,
  doi:10.1007/BF00147341.
* G. Lusztig, *Introduction to Quantum Groups*, Modern Birkhäuser Classics, Birkhäuser Boston,
  2010, doi:10.1007/978-0-8176-4717-9.
* J. C. Jantzen, *Lectures on Quantum Groups*, Graduate Studies in Mathematics 6, AMS, 1995,
  doi:10.1090/gsm/006.
* V. Chari and A. Pressley, *A Guide to Quantum Groups*, Cambridge University Press, 1994.
* C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics 155, Springer-Verlag, 1995,
  ISBN 0-387-94370-6, doi:10.1007/978-1-4612-0783-2.

## Tags

quantum group, Drinfeld-Jimbo, Lusztig integral form, triangular decomposition, PBW basis
-/

public noncomputable section

open scoped BigOperators TensorProduct

namespace PaperLib.DrinfeldJimbo.Lusztig

open PaperLib.DrinfeldJimbo

universe u v w

/-! ### 1. Lusztig integral form and general-rank triangular surjectivity -/

section IntegralForm

open RestrictScalars (ringEquiv)

variable {I : Type u} (D : TauCeti.SymmetrizableDatum I)

private abbrev lT (m : ℤ) : LaurentRing := LaurentPolynomial.T m

private abbrev toGen (D : TauCeti.SymmetrizableDatum I) :
    QuantizedEnveloping D genericV ≃+* GenericEnveloping D :=
  (ringEquiv LaurentRing GenericField (QuantizedEnveloping D genericV)).symm

private lemma pow_comm_scalar {K : Type v} [Field K] {A : Type w} [Semiring A] [Algebra K A]
    {c : K} {x u : A} (h : x * u = c • (u * x)) (r : ℕ) : x ^ r * u = c ^ r • (u * x ^ r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, mul_assoc, h, mul_smul_comm, ← mul_assoc, ih, smul_mul_assoc, mul_assoc,
      smul_smul, pow_succ']

private lemma scalar_comm_pow {K : Type v} [Field K] {A : Type w} [Semiring A] [Algebra K A]
    {c : K} {u x : A} (h : u * x = c • (x * u)) (r : ℕ) : u * x ^ r = c ^ r • (x ^ r * u) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', ← mul_assoc, h, smul_mul_assoc, mul_assoc, ih, mul_smul_comm, smul_smul,
      ← mul_assoc, ← pow_succ', pow_succ']

/-- Lusztig's divided-power integral form $U_{\mathcal{A}}(D) \subseteq U_{\mathbb{Q}(v)}(D)$. -/
def lusztigForm : Subalgebra LaurentRing (GenericEnveloping D) :=
  Algebra.adjoin LaurentRing
    ({x | ∃ i n, x = (ringEquiv LaurentRing GenericField _).symm (eDiv D genericV i n)} ∪
     {x | ∃ i n, x = (ringEquiv LaurentRing GenericField _).symm (fDiv D genericV i n)} ∪
     {x | ∃ i, x = (ringEquiv LaurentRing GenericField _).symm (k D genericV i)} ∪
     {x | ∃ i, x = (ringEquiv LaurentRing GenericField _).symm (kInv D genericV i)})

/-- The positive divided-power integral subalgebra $U_{\mathcal{A}}^+(D)$. -/
def lusztigPosForm : Subalgebra LaurentRing (GenericEnveloping D) :=
  Algebra.adjoin LaurentRing
    {x | ∃ i n, x = (ringEquiv LaurentRing GenericField _).symm (eDiv D genericV i n)}

/-- The negative divided-power integral subalgebra $U_{\mathcal{A}}^-(D)$. -/
def lusztigNegForm : Subalgebra LaurentRing (GenericEnveloping D) :=
  Algebra.adjoin LaurentRing
    {x | ∃ i n, x = (ringEquiv LaurentRing GenericField _).symm (fDiv D genericV i n)}

/-- The integral Cartan subalgebra $U_{\mathcal{A}}^0(D)$. -/
def lusztigCartanForm : Subalgebra LaurentRing (GenericEnveloping D) :=
  Algebra.adjoin LaurentRing
    ({x | ∃ i, x = (ringEquiv LaurentRing GenericField _).symm (k D genericV i)} ∪
     {x | ∃ i, x = (ringEquiv LaurentRing GenericField _).symm (kInv D genericV i)} ∪
     {x | ∃ i c t, x = (ringEquiv LaurentRing GenericField _).symm
        (cartanBinomial D genericV i c t)})

/-- $U_{\mathcal{A}}^+(D) \le U_{\mathcal{A}}(D)$. -/
theorem lusztigPosForm_le_lusztigForm : lusztigPosForm D ≤ lusztigForm D :=
  Algebra.adjoin_mono fun _ h ↦ Or.inl (Or.inl (Or.inl h))

/-- $U_{\mathcal{A}}^-(D) \le U_{\mathcal{A}}(D)$. -/
theorem lusztigNegForm_le_lusztigForm : lusztigNegForm D ≤ lusztigForm D :=
  Algebra.adjoin_mono fun _ h ↦ Or.inl (Or.inl (Or.inr h))

/-- Definitional `Algebra.adjoin` characterization of `lusztigForm D`. -/
theorem lusztigForm_eq_adjoin :
    lusztigForm D = Algebra.adjoin LaurentRing
      ({x | ∃ i n, x = (ringEquiv LaurentRing GenericField _).symm (eDiv D genericV i n)} ∪
       {x | ∃ i n, x = (ringEquiv LaurentRing GenericField _).symm (fDiv D genericV i n)} ∪
       {x | ∃ i, x = (ringEquiv LaurentRing GenericField _).symm (k D genericV i)} ∪
       {x | ∃ i, x = (ringEquiv LaurentRing GenericField _).symm (kInv D genericV i)}) := by
  rfl

/-- Definitional `Algebra.adjoin` characterization of `lusztigPosForm D`. -/
theorem lusztigPosForm_eq_adjoin :
    lusztigPosForm D = Algebra.adjoin LaurentRing
      {x | ∃ i n, x = (ringEquiv LaurentRing GenericField _).symm (eDiv D genericV i n)} := by
  rfl

/-- Definitional `Algebra.adjoin` characterization of `lusztigNegForm D`. -/
theorem lusztigNegForm_eq_adjoin :
    lusztigNegForm D = Algebra.adjoin LaurentRing
      {x | ∃ i n, x = (ringEquiv LaurentRing GenericField _).symm (fDiv D genericV i n)} := by
  rfl

/-- Definitional `Algebra.adjoin` characterization of `lusztigCartanForm D`. -/
theorem lusztigCartanForm_eq_adjoin :
    lusztigCartanForm D = Algebra.adjoin LaurentRing
      ({x | ∃ i, x = (ringEquiv LaurentRing GenericField _).symm (k D genericV i)} ∪
       {x | ∃ i, x = (ringEquiv LaurentRing GenericField _).symm (kInv D genericV i)} ∪
       {x | ∃ i c t, x = (ringEquiv LaurentRing GenericField _).symm
          (cartanBinomial D genericV i c t)}) := by
  rfl

/-- Every raising divided power $E_i^{(n)}$ belongs to $U_{\mathcal{A}}^+(D)$. -/
theorem eDiv_mem_lusztigPosForm (i : I) (n : ℕ) :
    (eDiv D genericV i n : GenericEnveloping D) ∈ lusztigPosForm D :=
  Algebra.subset_adjoin ⟨i, n, rfl⟩

/-- Every lowering divided power $F_i^{(n)}$ belongs to $U_{\mathcal{A}}^-(D)$. -/
theorem fDiv_mem_lusztigNegForm (i : I) (n : ℕ) :
    (fDiv D genericV i n : GenericEnveloping D) ∈ lusztigNegForm D :=
  Algebra.subset_adjoin ⟨i, n, rfl⟩

/-- Every Cartan generator $K_i$ belongs to $U_{\mathcal{A}}^0(D)$. -/
theorem k_mem_lusztigCartanForm (i : I) :
    (k D genericV i : GenericEnveloping D) ∈ lusztigCartanForm D :=
  Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, rfl⟩))

/-- Every inverse Cartan generator $K_i^{-1}$ belongs to $U_{\mathcal{A}}^0(D)$. -/
theorem kInv_mem_lusztigCartanForm (i : I) :
    (kInv D genericV i : GenericEnveloping D) ∈ lusztigCartanForm D :=
  Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))

/-- Every Cartan binomial element $\binom{K_i; c}{t}_{v_i}$ belongs to $U_{\mathcal{A}}^0(D)$. -/
theorem cartanBinomial_mem_lusztigCartanForm (i : I) (c : ℤ) (t : ℕ) :
    (cartanBinomial D genericV i c t : GenericEnveloping D) ∈ lusztigCartanForm D :=
  Algebra.subset_adjoin (Or.inr ⟨i, c, t, rfl⟩)

/-- Every raising divided power $E_i^{(n)}$ belongs to $U_{\mathcal{A}}(D)$. -/
theorem eDiv_mem_lusztigForm (i : I) (n : ℕ) :
    (eDiv D genericV i n : GenericEnveloping D) ∈ lusztigForm D :=
  Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨i, n, rfl⟩)))

/-- Every lowering divided power $F_i^{(n)}$ belongs to $U_{\mathcal{A}}(D)$. -/
theorem fDiv_mem_lusztigForm (i : I) (n : ℕ) :
    (fDiv D genericV i n : GenericEnveloping D) ∈ lusztigForm D :=
  Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨i, n, rfl⟩)))

/-- Every Cartan generator $K_i$ belongs to $U_{\mathcal{A}}(D)$. -/
theorem k_mem_lusztigForm (i : I) :
    (k D genericV i : GenericEnveloping D) ∈ lusztigForm D :=
  Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))

/-- Every inverse Cartan generator $K_i^{-1}$ belongs to $U_{\mathcal{A}}(D)$. -/
theorem kInv_mem_lusztigForm (i : I) :
    (kInv D genericV i : GenericEnveloping D) ∈ lusztigForm D :=
  Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)

/-- Structural induction principle on elements of Lusztig's integral form $U_{\mathcal{A}}(D)$. -/
theorem lusztigForm_induction {p : GenericEnveloping D → Prop}
    (he : ∀ i n, p (eDiv D genericV i n : GenericEnveloping D))
    (hf : ∀ i n, p (fDiv D genericV i n : GenericEnveloping D))
    (hk : ∀ i, p (k D genericV i : GenericEnveloping D))
    (hkInv : ∀ i, p (kInv D genericV i : GenericEnveloping D))
    (halg : ∀ r : LaurentRing, p (algebraMap LaurentRing (GenericEnveloping D) r))
    (hadd : ∀ x y, x ∈ lusztigForm D → y ∈ lusztigForm D → p x → p y → p (x + y))
    (hmul : ∀ x y, x ∈ lusztigForm D → y ∈ lusztigForm D → p x → p y → p (x * y))
    {x : GenericEnveloping D} (hx : x ∈ lusztigForm D) : p x := by
  refine Algebra.adjoin_induction (p := fun y _ ↦ p y) ?_ halg (fun x y hx' hy' ↦ hadd x y hx' hy')
    (fun x y hx' hy' ↦ hmul x y hx' hy') hx
  rintro _ (((⟨i, n, rfl⟩ | ⟨i, n, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩)
  · exact he i n
  · exact hf i n
  · exact hk i
  · exact hkInv i

private lemma toGen_algebraMap_smul (a : LaurentRing) (x : QuantizedEnveloping D genericV) :
    toGen D (algebraMap LaurentRing GenericField a • x) = a • toGen D x := rfl

private lemma toGen_genericV_zpow_smul (m : ℤ) (x : QuantizedEnveloping D genericV) :
    toGen D (genericV ^ m • x) = lT m • toGen D x := by
  rw [← algebraMap_T m, toGen_algebraMap_smul]

private lemma toGen_qRoot_zpow_smul (i : I) (m : ℤ) (x : QuantizedEnveloping D genericV) :
    toGen D ((qRoot D genericV i) ^ m • x) = lT ((D.symmetrizer i : ℤ) * m) • toGen D x := by
  rw [qRoot_def, ← zpow_natCast, ← zpow_mul, toGen_genericV_zpow_smul]

private lemma leftMul_mem_of_adjoin {s : Set (GenericEnveloping D)}
    {M : Submodule LaurentRing (GenericEnveloping D)}
    (h : ∀ g ∈ s, ∀ y ∈ M, g * y ∈ M) {x y : GenericEnveloping D}
    (hx : x ∈ Algebra.adjoin LaurentRing s) (hy : y ∈ M) : x * y ∈ M :=
  (Algebra.adjoin_le (S :=
    { carrier := {a | ∀ w ∈ M, a * w ∈ M}
      mul_mem' := fun ha hb w hw ↦ by rw [mul_assoc]; exact ha _ (hb w hw)
      one_mem' := fun w hw ↦ by rwa [one_mul]
      add_mem' := fun ha hb w hw ↦ by rw [add_mul]; exact M.add_mem (ha w hw) (hb w hw)
      zero_mem' := fun w _ ↦ by rw [zero_mul]; exact M.zero_mem
      algebraMap_mem' := fun r w hw ↦ by
        rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]; exact M.smul_mem r hw })
    h hx) y hy

private lemma rightMul_mem_of_adjoin {s : Set (GenericEnveloping D)}
    {M : Submodule LaurentRing (GenericEnveloping D)}
    (h : ∀ g ∈ s, ∀ y ∈ M, y * g ∈ M) {x y : GenericEnveloping D}
    (hx : x ∈ Algebra.adjoin LaurentRing s) (hy : y ∈ M) : y * x ∈ M :=
  (Algebra.adjoin_le (S :=
    { carrier := {a | ∀ w ∈ M, w * a ∈ M}
      mul_mem' := fun ha hb w hw ↦ by rw [← mul_assoc]; exact hb _ (ha w hw)
      one_mem' := fun w hw ↦ by rwa [mul_one]
      add_mem' := fun ha hb w hw ↦ by rw [mul_add]; exact M.add_mem (ha w hw) (hb w hw)
      zero_mem' := fun w _ ↦ by rw [mul_zero]; exact M.zero_mem
      algebraMap_mem' := fun r w hw ↦ by
        rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]; exact M.smul_mem r hw })
    h hx) y hy

private lemma span_mul_mem {s : Set (GenericEnveloping D)}
    {M : Submodule LaurentRing (GenericEnveloping D)} {x a b : GenericEnveloping D}
    (hx : x ∈ Submodule.span LaurentRing s) (h : ∀ u ∈ s, a * u * b ∈ M) : a * x * b ∈ M :=
  Submodule.span_induction h (by simp)
    (fun _ _ _ _ hu hv ↦ by simp only [mul_add, add_mul]; exact M.add_mem hu hv)
    (fun r _ _ hu ↦ by simp only [mul_smul_comm, smul_mul_assoc]; exact M.smul_mem r hu) hx

/-- Every Cartan binomial element $\binom{K_i; c}{t}_{v_i}$ belongs to $U_{\mathcal{A}}(D)$. -/
theorem cartanBinomial_mem_lusztigForm (i : I) (c : ℤ) (t : ℕ) :
    (cartanBinomial D genericV i c t : GenericEnveloping D) ∈ lusztigForm D := by
  change toGen D (cartanBinomial D genericV i c t) ∈ lusztigForm D
  have he (n) : toGen D (eDiv D genericV i n) ∈ lusztigForm D :=
    Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨i, n, rfl⟩)))
  have hf (n) : toGen D (fDiv D genericV i n) ∈ lusztigForm D :=
    Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨i, n, rfl⟩)))
  have hkI : toGen D (kInv D genericV i) ∈ lusztigForm D :=
    Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)
  induction t using Nat.strong_induction_on generalizing c with
  | ind t ih =>
    rcases t with _ | t
    · rw [cartanBinomial_zero, map_one]; exact (lusztigForm D).one_mem
    · have h0 : toGen D (cartanBinomial D genericV i 0 (t + 1)) ∈ lusztigForm D := by
        have hcomm := eDiv_mul_fDiv_same D genericV (qRoot_genericV_sub_inv_ne_zero D i)
          (quantumFactorial_qRoot_genericV_ne_zero D i (t + 1))
          (quantumFactorial_qRoot_genericV_ne_zero D i (t + 1))
        rw [min_self, Finset.sum_range_succ, Nat.sub_self, fDiv_zero, eDiv_zero, one_mul, mul_one,
          show 2 * ((t + 1 : ℕ) : ℤ) - (t + 1 : ℕ) - (t + 1 : ℕ) = 0 by ring] at hcomm
        rw [congrArg (toGen D) (eq_sub_of_add_eq' hcomm.symm), map_sub, map_mul, map_sum]
        refine (lusztigForm D).sub_mem ((lusztigForm D).mul_mem (he _) (hf _))
          (Subalgebra.sum_mem _ fun r hr ↦ by
            rw [map_mul, map_mul]
            exact (lusztigForm D).mul_mem
              ((lusztigForm D).mul_mem (hf _) (ih r (Finset.mem_range.mp hr) _)) (he _))
      induction c using Int.induction_on with
      | zero => exact h0
      | succ k ihk =>
        rw [cartanBinomial_shift_up D genericV (qRoot_genericV_sub_inv_ne_zero D i)
          (quantumFactorial_qRoot_genericV_ne_zero D i (t + 1)) (k : ℤ),
          map_add, ← zpow_natCast (qRoot D genericV i), toGen_qRoot_zpow_smul,
          toGen_qRoot_zpow_smul, map_mul]
        exact (lusztigForm D).add_mem ((lusztigForm D).smul_mem ihk _)
          ((lusztigForm D).smul_mem ((lusztigForm D).mul_mem hkI (ih t (Nat.lt_succ_self t) _)) _)
      | pred k ihk =>
        rw [cartanBinomial_shift_down D genericV (qRoot_genericV_sub_inv_ne_zero D i)
          (quantumFactorial_qRoot_genericV_ne_zero D i (t + 1)) (-(k : ℤ)),
          map_sub, toGen_qRoot_zpow_smul, toGen_qRoot_zpow_smul, map_mul]
        exact (lusztigForm D).sub_mem ((lusztigForm D).smul_mem ihk _)
          ((lusztigForm D).smul_mem ((lusztigForm D).mul_mem hkI (ih t (Nat.lt_succ_self t) _)) _)

/-- $U_{\mathcal{A}}^0(D) \le U_{\mathcal{A}}(D)$. -/
theorem lusztigCartanForm_le_lusztigForm : lusztigCartanForm D ≤ lusztigForm D := by
  refine Algebra.adjoin_le ?_
  rintro x ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, c, t, rfl⟩)
  · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))
  · exact Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)
  · exact cartanBinomial_mem_lusztigForm D i c t

/-- The integral Cartan subalgebra $U_{\mathcal{A}}^0(D)$ is commutative. -/
theorem lusztigCartanForm_commute {x y : GenericEnveloping D}
    (hx : x ∈ lusztigCartanForm D) (hy : y ∈ lusztigCartanForm D) : Commute x y := by
  have hcb {z : QuantizedEnveloping D genericV} {j : I}
      (hk : Commute z (k D genericV j)) (hkI : Commute z (kInv D genericV j)) (c : ℤ) (t : ℕ) :
      Commute z (cartanBinomial D genericV j c t) := by
    have hfall : Commute z (cartanFalling D genericV j c t) := by
      induction t with
      | zero => simp
      | succ t ih =>
        rw [cartanFalling_succ, cartanBrace_def]
        exact ih.mul_right (((hk.smul_right _).sub_right (hkI.smul_right _)).smul_right _)
    rw [cartanBinomial_def]
    exact hfall.smul_right _
  refine Algebra.adjoin_induction ?_ (fun r ↦ Algebra.commute_algebraMap_left r y)
    (fun _ _ _ _ h1 h2 ↦ h1.add_left h2) (fun _ _ _ _ h1 h2 ↦ h1.mul_left h2) hx
  intro a ha
  refine Algebra.adjoin_induction ?_ (fun r ↦ Algebra.commute_algebraMap_right r a)
    (fun _ _ _ _ h1 h2 ↦ h1.add_right h2) (fun _ _ _ _ h1 h2 ↦ h1.mul_right h2) hy
  intro b hb
  rcases ha with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, c, s, rfl⟩ <;>
    rcases hb with (⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨j, d, t, rfl⟩
  · exact k_mul_k D genericV i j
  · exact k_mul_kInv_comm D genericV i j
  · exact hcb (k_mul_k D genericV i j) (k_mul_kInv_comm D genericV i j) d t
  · exact (k_mul_kInv_comm D genericV j i).symm
  · exact kInv_mul_kInv D genericV i j
  · exact hcb (k_mul_kInv_comm D genericV j i).symm (kInv_mul_kInv D genericV i j) d t
  · exact (hcb (k_mul_k D genericV j i) (k_mul_kInv_comm D genericV j i) c s).symm
  · exact (hcb (k_mul_kInv_comm D genericV i j).symm (kInv_mul_kInv D genericV j i) c s).symm
  · exact commute_cartanBinomial D genericV i j c d s t

private lemma algEquiv_mem_lusztigForm (φ : QuantizedEnveloping D genericV ≃ₐ[GenericField]
    QuantizedEnveloping D genericV)
    (he : ∀ i n, toGen D (φ (eDiv D genericV i n)) ∈ lusztigForm D)
    (hf : ∀ i n, toGen D (φ (fDiv D genericV i n)) ∈ lusztigForm D)
    (hk : ∀ i, toGen D (φ (k D genericV i)) ∈ lusztigForm D)
    (hkI : ∀ i, toGen D (φ (kInv D genericV i)) ∈ lusztigForm D)
    {x : QuantizedEnveloping D genericV} (hx : toGen D x ∈ lusztigForm D) :
    toGen D (φ x) ∈ lusztigForm D := by
  change toGen D (φ ((toGen D).symm (toGen D x))) ∈ lusztigForm D
  refine Algebra.adjoin_induction
    (p := fun y _ ↦ toGen D (φ ((toGen D).symm y)) ∈ lusztigForm D) ?_ ?_
    (fun a b _ _ ha hb ↦ by rw [map_add, map_add, map_add]; exact (lusztigForm D).add_mem ha hb)
    (fun a b _ _ ha hb ↦ by rw [map_mul, map_mul, map_mul]; exact (lusztigForm D).mul_mem ha hb) hx
  · rintro _ (((⟨i, n, rfl⟩ | ⟨i, n, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · simpa using he i n
    · simpa using hf i n
    · simpa using hk i
    · simpa using hkI i
  · intro r
    change toGen D (φ (algebraMap GenericField _ (algebraMap LaurentRing GenericField r))) ∈ _
    rw [AlgEquiv.commutes]; exact (lusztigForm D).algebraMap_mem r

/-- The signed Chevalley involution maps $U_{\mathcal{A}}(D)$ into itself. -/
theorem chevalley_mem_lusztigForm {x : QuantizedEnveloping D genericV}
    (hx : (x : GenericEnveloping D) ∈ lusztigForm D) :
    ((chevalley D genericV x : QuantizedEnveloping D genericV) : GenericEnveloping D) ∈
      lusztigForm D :=
  algEquiv_mem_lusztigForm D (chevalley D genericV)
    (fun i n ↦ by
      rw [chevalley_eDiv, show (-1 : GenericField) ^ n =
        algebraMap LaurentRing GenericField ((-1 : LaurentRing) ^ n) by simp, toGen_algebraMap_smul]
      exact (lusztigForm D).smul_mem
        (Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨i, n, rfl⟩)))) _)
    (fun i n ↦ by
      rw [chevalley_fDiv, show (-1 : GenericField) ^ n =
        algebraMap LaurentRing GenericField ((-1 : LaurentRing) ^ n) by simp, toGen_algebraMap_smul]
      exact (lusztigForm D).smul_mem
        (Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨i, n, rfl⟩)))) _)
    (fun i ↦ by rw [chevalley_k]; exact Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩))
    (fun i ↦ by rw [chevalley_kInv]; exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))) hx

/-- The Cartan involution maps $U_{\mathcal{A}}(D)$ into itself. -/
theorem cartanInvolution_mem_lusztigForm {x : QuantizedEnveloping D genericV}
    (hx : (x : GenericEnveloping D) ∈ lusztigForm D) :
    ((cartanInvolution D genericV x : QuantizedEnveloping D genericV) : GenericEnveloping D) ∈
      lusztigForm D :=
  algEquiv_mem_lusztigForm D (cartanInvolution D genericV)
    (fun i n ↦ by
      rw [cartanInvolution_eDiv]
      exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨i, n, rfl⟩))))
    (fun i n ↦ by
      rw [cartanInvolution_fDiv]
      exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨i, n, rfl⟩))))
    (fun i ↦ by rw [cartanInvolution_k]; exact Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩))
    (fun i ↦ by rw [cartanInvolution_kInv]; exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩)))
    hx

/-- The Hopf antipode maps $U_{\mathcal{A}}(D)$ into itself. -/
theorem antipode_mem_lusztigForm {x : QuantizedEnveloping D genericV}
    (hx : (x : GenericEnveloping D) ∈ lusztigForm D) :
    ((HopfAlgebra.antipode GenericField x : QuantizedEnveloping D genericV) : GenericEnveloping D) ∈
      lusztigForm D := by
  have hx' : toGen D x ∈ lusztigForm D := hx
  change toGen D (HopfAlgebra.antipode GenericField ((toGen D).symm (toGen D x))) ∈ lusztigForm D
  refine Algebra.adjoin_induction
    (p := fun y _ ↦ toGen D (HopfAlgebra.antipode GenericField ((toGen D).symm y)) ∈
      lusztigForm D) ?_ ?_
    (fun a b _ _ ha hb ↦ by rw [map_add, map_add, map_add]; exact (lusztigForm D).add_mem ha hb)
    (fun a b _ _ ha hb ↦ by
      rw [map_mul, HopfAlgebra.antipode_mul_antidistrib, map_mul]
      exact (lusztigForm D).mul_mem hb ha) hx'
  · rintro _ (((⟨i, n, rfl⟩ | ⟨i, n, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · rw [RingEquiv.symm_apply_apply, antipode_eDiv, ← smul_smul,
        ← zpow_natCast (qRoot D genericV i), show (-1 : GenericField) ^ n =
          algebraMap LaurentRing GenericField ((-1 : LaurentRing) ^ n) by simp,
        toGen_algebraMap_smul, toGen_qRoot_zpow_smul, map_mul, map_pow]
      exact (lusztigForm D).smul_mem ((lusztigForm D).smul_mem ((lusztigForm D).mul_mem
        ((lusztigForm D).pow_mem (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)) n)
        (Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨i, n, rfl⟩))))) _) _
    · rw [RingEquiv.symm_apply_apply, antipode_fDiv, ← smul_smul,
        show (-1 : GenericField) ^ n =
          algebraMap LaurentRing GenericField ((-1 : LaurentRing) ^ n) by simp,
        toGen_algebraMap_smul, toGen_qRoot_zpow_smul, map_mul, map_pow]
      exact (lusztigForm D).smul_mem ((lusztigForm D).smul_mem ((lusztigForm D).mul_mem
        (Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨i, n, rfl⟩))))
        ((lusztigForm D).pow_mem (Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))) n)) _) _
    · rw [RingEquiv.symm_apply_apply, antipode_k]; exact Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)
    · rw [RingEquiv.symm_apply_apply, antipode_kInv]
      exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))
  · intro r
    change toGen D (HopfAlgebra.antipode GenericField
      (algebraMap GenericField _ (algebraMap LaurentRing GenericField r))) ∈ _
    rw [Algebra.algebraMap_eq_smul_one, LinearMap.map_smul, HopfAlgebra.antipode_one,
      ← Algebra.algebraMap_eq_smul_one]
    exact (lusztigForm D).algebraMap_mem r

/-- The $\mathcal{A}$-linear triangular multiplication map
$U_{\mathcal{A}}^-(D) \otimes_{\mathcal{A}} U_{\mathcal{A}}^0(D) \otimes_{\mathcal{A}}
U_{\mathcal{A}}^+(D) \to U_{\mathcal{A}}(D)$. -/
def triangularMul :
    lusztigNegForm D ⊗[LaurentRing] lusztigCartanForm D ⊗[LaurentRing] lusztigPosForm D →ₗ[
      LaurentRing] lusztigForm D :=
  let iNeg := (Subalgebra.inclusion (lusztigNegForm_le_lusztigForm D)).toLinearMap
  let iCar := (Subalgebra.inclusion (lusztigCartanForm_le_lusztigForm D)).toLinearMap
  let iPos := (Subalgebra.inclusion (lusztigPosForm_le_lusztigForm D)).toLinearMap
  (LinearMap.mul' LaurentRing (lusztigForm D)).comp
    (TensorProduct.map
      ((LinearMap.mul' LaurentRing (lusztigForm D)).comp (TensorProduct.map iNeg iCar)) iPos)

/-- Evaluation of `triangularMul D` on a pure tensor $(x^- \otimes x^0) \otimes x^+$. -/
@[simp] theorem triangularMul_tmul (x : lusztigNegForm D) (y : lusztigCartanForm D)
    (z : lusztigPosForm D) :
    ((triangularMul D ((x ⊗ₜ[LaurentRing] y) ⊗ₜ[LaurentRing] z) : lusztigForm D) :
      GenericEnveloping D) = (x : GenericEnveloping D) * (y : GenericEnveloping D) *
        (z : GenericEnveloping D) := by simp [triangularMul]

private lemma cartan_mul_neg_mem {y x : GenericEnveloping D}
    (hy : y ∈ lusztigCartanForm D) (hx : x ∈ lusztigNegForm D) :
    y * x ∈ Submodule.span LaurentRing
      {w : GenericEnveloping D | ∃ a ∈ lusztigNegForm D, ∃ b ∈ lusztigCartanForm D, w = a * b} := by
  set P := Submodule.span LaurentRing
    {w : GenericEnveloping D | ∃ a ∈ lusztigNegForm D, ∃ b ∈ lusztigCartanForm D, w = a * b}
  have huf {u : QuantizedEnveloping D genericV} {j : I} {δ : ℤ}
      (h : u * f D genericV j = genericV ^ δ • (f D genericV j * u)) (n : ℕ) :
      toGen D u * toGen D (fDiv D genericV j n) =
        lT ((n : ℤ) * δ) • (toGen D (fDiv D genericV j n) * toGen D u) := by
    have h' : u * fDiv D genericV j n = genericV ^ ((n : ℤ) * δ) • (fDiv D genericV j n * u) := by
      rw [fDiv_def, mul_smul_comm, scalar_comm_pow h, smul_mul_assoc, smul_comm,
        ← zpow_natCast (genericV ^ _), ← zpow_mul, mul_comm]
    rw [← map_mul, h', toGen_genericV_zpow_smul, map_mul]
  have hpush (S : Set (GenericEnveloping D)) (hS : S ⊆ ↑(lusztigCartanForm D))
      (hcomm : ∀ g ∈ S, ∀ j n, ∃ r : LaurentRing, ∃ g' ∈ S,
        g * toGen D (fDiv D genericV j n) = r • (toGen D (fDiv D genericV j n) * g'))
      {g : GenericEnveloping D} (hg : g ∈ S) {a : GenericEnveloping D}
      (ha : a ∈ lusztigNegForm D) : g * a ∈ P := by
    set Q := Submodule.span LaurentRing
      {w : GenericEnveloping D | ∃ u ∈ lusztigNegForm D, ∃ g' ∈ S, w = u * g'}
    refine Submodule.span_mono (by rintro _ ⟨u, hu, g', hg', rfl⟩; exact ⟨u, hu, g', hS hg', rfl⟩)
      (rightMul_mem_of_adjoin D (M := Q) (fun f hf w hw ↦ ?_) ha
        (Submodule.subset_span ⟨1, (lusztigNegForm D).one_mem, g, hg, by simp⟩))
    rcases hf with ⟨j, n, rfl⟩
    simpa only [one_mul] using span_mul_mem D hw (a := 1) (b := toGen D (fDiv D genericV j n))
      fun _ ⟨u, hu, g', hg', hwu⟩ ↦ by
        rcases hcomm g' hg' j n with ⟨r, g'', hg'', hrel⟩
        rw [one_mul, hwu, mul_assoc, hrel, mul_smul_comm, ← mul_assoc]
        exact Q.smul_mem r (Submodule.subset_span
          ⟨u * toGen D (fDiv D genericV j n),
           (lusztigNegForm D).mul_mem hu (Algebra.subset_adjoin ⟨j, n, rfl⟩), g'', hg'', rfl⟩)
  have hact : ∀ g ∈ ({x | ∃ i, x = toGen D (k D genericV i)} ∪
      {x | ∃ i, x = toGen D (kInv D genericV i)} ∪
      {x | ∃ i c t, x = toGen D (cartanBinomial D genericV i c t)}),
      ∀ w ∈ P, g * w ∈ P := fun g hg w hw ↦ by
    simpa only [mul_one] using span_mul_mem D hw (a := g) (b := 1) fun _ ⟨a, ha, b, hb, hwu⟩ ↦ by
      rw [hwu, mul_one, ← mul_assoc]
      have hga : g * a ∈ P := by
        rcases hg with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, c, t, rfl⟩
        · exact hpush {toGen D (k D genericV i)}
            (by rintro _ rfl; exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, rfl⟩)))
            (fun _ h j n ↦ by rcases h with rfl; exact ⟨_, _, rfl, huf (k_mul_f D genericV i j) n⟩)
            rfl ha
        · exact hpush {toGen D (kInv D genericV i)}
            (by rintro _ rfl; exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩)))
            (fun _ h j n ↦ by
              rcases h with rfl; exact ⟨_, _, rfl, huf (kInv_mul_f D genericV i j) n⟩) rfl ha
        · exact hpush {z | ∃ c' : ℤ, z = toGen D (cartanBinomial D genericV i c' t)}
            (by rintro _ ⟨c', rfl⟩; exact Algebra.subset_adjoin (Or.inr ⟨i, c', t, rfl⟩))
            (fun _ ⟨c', hc'⟩ j n ↦ ⟨1, _, ⟨c' - (n : ℤ) * D.cartan i j, rfl⟩, by
              rw [hc', one_smul, ← map_mul, ← map_mul,
                cartanBinomial_mul_fDiv D genericV_ne_zero]⟩) ⟨c, rfl⟩ ha
      simpa only [one_mul] using span_mul_mem D hga (a := 1) (b := b)
        fun _ ⟨a', ha', b', hb', h⟩ ↦ by
          rw [one_mul, h, mul_assoc]
          exact Submodule.subset_span ⟨a', ha', b' * b, (lusztigCartanForm D).mul_mem hb' hb, rfl⟩
  simpa using leftMul_mem_of_adjoin D hact hy
    (Submodule.subset_span ⟨x, hx, 1, (lusztigCartanForm D).one_mem, by simp⟩)

/-- General-rank integral triangular multiplication surjectivity:
$\mu_{\mathcal{A}} : U_{\mathcal{A}}^-(D) \otimes_{\mathcal{A}} U_{\mathcal{A}}^0(D)
\otimes_{\mathcal{A}} U_{\mathcal{A}}^+(D) \to U_{\mathcal{A}}(D)$ is surjective. -/
theorem triangularMul_surjective : Function.Surjective (triangularMul D) := by
  set M := Submodule.span LaurentRing
    {w : GenericEnveloping D | ∃ a ∈ lusztigNegForm D, ∃ b ∈ lusztigCartanForm D,
      ∃ c ∈ lusztigPosForm D, w = a * b * c}
  have heu {u : QuantizedEnveloping D genericV} {i : I} {δ : ℤ}
      (h : e D genericV i * u = genericV ^ δ • (u * e D genericV i)) (m : ℕ) :
      toGen D (eDiv D genericV i m) * toGen D u =
        lT ((m : ℤ) * δ) • (toGen D u * toGen D (eDiv D genericV i m)) := by
    have h' : eDiv D genericV i m * u = genericV ^ ((m : ℤ) * δ) • (u * eDiv D genericV i m) := by
      rw [eDiv_def, smul_mul_assoc, pow_comm_scalar h, mul_smul_comm, smul_comm,
        ← zpow_natCast (genericV ^ _), ← zpow_mul, mul_comm]
    rw [← map_mul, h', toGen_genericV_zpow_smul, map_mul]
  have he_cartan (i : I) (m : ℕ) {y : GenericEnveloping D} (hy : y ∈ lusztigCartanForm D) :
      toGen D (eDiv D genericV i m) * y ∈ Submodule.span LaurentRing
        {w : GenericEnveloping D | ∃ b ∈ lusztigCartanForm D,
          w = b * toGen D (eDiv D genericV i m)} := by
    set Q := Submodule.span LaurentRing
      {w : GenericEnveloping D | ∃ b ∈ lusztigCartanForm D, w = b * toGen D (eDiv D genericV i m)}
    refine rightMul_mem_of_adjoin D (M := Q) (fun g hg w hw ↦ ?_) hy
      (Submodule.subset_span ⟨1, (lusztigCartanForm D).one_mem, by simp⟩)
    simpa only [one_mul] using span_mul_mem D hw (a := 1) (b := g) fun _ ⟨b, hb, hwu⟩ ↦ by
      rw [one_mul, hwu, mul_assoc]
      rcases hg with (⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨j, c, t, rfl⟩
      · have hek : e D genericV i * k D genericV j =
            genericV ^ (-D.symmetrizedMatrix j i) • (k D genericV j * e D genericV i) := by
          rw [k_mul_e, smul_smul, ← zpow_add₀ genericV_ne_zero, neg_add_cancel, zpow_zero, one_smul]
        rw [heu hek m, mul_smul_comm, ← mul_assoc]
        exact Q.smul_mem _ (Submodule.subset_span ⟨b * toGen D (k D genericV j),
          (lusztigCartanForm D).mul_mem hb (Algebra.subset_adjoin (Or.inl (Or.inl ⟨j, rfl⟩))), rfl⟩)
      · rw [heu (e_mul_kInv D genericV j i) m, mul_smul_comm, ← mul_assoc]
        exact Q.smul_mem _ (Submodule.subset_span ⟨b * toGen D (kInv D genericV j),
          (lusztigCartanForm D).mul_mem hb (Algebra.subset_adjoin (Or.inl (Or.inr ⟨j, rfl⟩))), rfl⟩)
      · have hsh : toGen D (eDiv D genericV i m) * toGen D (cartanBinomial D genericV j c t) =
            toGen D (cartanBinomial D genericV j (c - (m : ℤ) * D.cartan j i) t) *
              toGen D (eDiv D genericV i m) := by
          rw [← map_mul, ← map_mul]
          have h := cartanBinomial_mul_eDiv D genericV_ne_zero j i (c - (m : ℤ) * D.cartan j i) t m
          rw [sub_add_cancel] at h; exact congrArg (toGen D) h.symm
        rw [hsh, ← mul_assoc]
        exact Submodule.subset_span ⟨b * toGen D (cartanBinomial D genericV j _ t),
          (lusztigCartanForm D).mul_mem hb (Algebra.subset_adjoin (Or.inr ⟨j, _, t, rfl⟩)), rfl⟩
  have he_neg (i : I) (m : ℕ) {x : GenericEnveloping D} (hx : x ∈ lusztigNegForm D) :
      toGen D (eDiv D genericV i m) * x ∈ Submodule.span LaurentRing
        {w : GenericEnveloping D | ∃ a ∈ lusztigNegForm D, ∃ b ∈ lusztigCartanForm D, ∃ m' : ℕ,
          w = a * b * toGen D (eDiv D genericV i m')} := by
    set R := Submodule.span LaurentRing
      {w : GenericEnveloping D | ∃ a ∈ lusztigNegForm D, ∃ b ∈ lusztigCartanForm D, ∃ m' : ℕ,
        w = a * b * toGen D (eDiv D genericV i m')}
    refine rightMul_mem_of_adjoin D (M := R) (fun f hf w hw ↦ ?_) hx
      (Submodule.subset_span ⟨1, (lusztigNegForm D).one_mem, 1, (lusztigCartanForm D).one_mem,
        m, by simp⟩)
    rcases hf with ⟨j, n, rfl⟩
    simpa only [one_mul] using span_mul_mem D hw (a := 1) (b := toGen D (fDiv D genericV j n))
      fun _ ⟨a, ha, b, hb, m', hwu⟩ ↦ by
        rw [one_mul, hwu, mul_assoc (a * b)]
        by_cases hij : i = j
        · subst hij
          rw [← map_mul, eDiv_mul_fDiv_same D genericV (qRoot_genericV_sub_inv_ne_zero D i)
            (quantumFactorial_qRoot_genericV_ne_zero D i m')
            (quantumFactorial_qRoot_genericV_ne_zero D i n),
            ← (toGen D).apply_symm_apply (a * b), ← map_mul, Finset.mul_sum, map_sum]
          refine Submodule.sum_mem _ fun r _ ↦ ?_
          rw [map_mul, (toGen D).apply_symm_apply, map_mul, map_mul,
            show a * b * (toGen D (fDiv D genericV i (n - r)) *
              toGen D (cartanBinomial D genericV i (2 * (r : ℤ) - m' - n) r) *
              toGen D (eDiv D genericV i (m' - r))) =
            a * (b * toGen D (fDiv D genericV i (n - r))) *
              (toGen D (cartanBinomial D genericV i (2 * (r : ℤ) - m' - n) r) *
                toGen D (eDiv D genericV i (m' - r))) by simp only [mul_assoc]]
          exact span_mul_mem D (cartan_mul_neg_mem D hb (Algebra.subset_adjoin ⟨i, n - r, rfl⟩))
            fun _ ⟨a', ha', b', hb', h⟩ ↦ by
              rw [h]; exact Submodule.subset_span ⟨a * a', (lusztigNegForm D).mul_mem ha ha',
                b' * toGen D (cartanBinomial D genericV i (2 * (r : ℤ) - m' - n) r),
                (lusztigCartanForm D).mul_mem hb' (Algebra.subset_adjoin (Or.inr ⟨i, _, r, rfl⟩)),
                m' - r, by simp only [mul_assoc]⟩
        · rw [← map_mul, eDiv_mul_fDiv_of_ne D genericV hij, map_mul,
            show a * b * (toGen D (fDiv D genericV j n) * toGen D (eDiv D genericV i m')) =
              a * (b * toGen D (fDiv D genericV j n)) * toGen D (eDiv D genericV i m') by
              simp only [mul_assoc]]
          exact span_mul_mem D (cartan_mul_neg_mem D hb (Algebra.subset_adjoin ⟨j, n, rfl⟩))
            fun _ ⟨a', ha', b', hb', h⟩ ↦ by
              rw [h]; exact Submodule.subset_span
                ⟨a * a', (lusztigNegForm D).mul_mem ha ha', b', hb', m', by simp only [mul_assoc]⟩
  have hgen : ∀ g ∈ ({x | ∃ i n, x = toGen D (eDiv D genericV i n)} ∪
      {x | ∃ i n, x = toGen D (fDiv D genericV i n)} ∪
      {x | ∃ i, x = toGen D (k D genericV i)} ∪
      {x | ∃ i, x = toGen D (kInv D genericV i)}), ∀ y ∈ M, g * y ∈ M := fun g hg y hyM ↦ by
    have hcar {z : GenericEnveloping D} (hz : z ∈ lusztigCartanForm D) {a b c : GenericEnveloping D}
        (ha : a ∈ lusztigNegForm D) (hb : b ∈ lusztigCartanForm D) (hc : c ∈ lusztigPosForm D) :
        z * (a * b * c) ∈ M := by
      rw [show z * (a * b * c) = 1 * (z * a) * (b * c) by simp only [one_mul, mul_assoc]]
      exact span_mul_mem D (cartan_mul_neg_mem D hz ha) fun _ ⟨a', ha', b', hb', h⟩ ↦ by
        rw [one_mul, h]
        exact Submodule.subset_span
          ⟨a', ha', b' * b, (lusztigCartanForm D).mul_mem hb' hb, c, hc, by simp only [mul_assoc]⟩
    simpa only [mul_one] using span_mul_mem D hyM (a := g) (b := 1)
      fun _ ⟨a, ha, b, hb, c, hc, hwu⟩ ↦ by
        rw [hwu, mul_one]
        rcases hg with ((⟨i, m, rfl⟩ | ⟨i, n, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩
        · rw [show toGen D (eDiv D genericV i m) * (a * b * c) =
            1 * (toGen D (eDiv D genericV i m) * a) * (b * c) by simp only [one_mul, mul_assoc]]
          exact span_mul_mem D (he_neg i m ha) fun _ ⟨a', ha', b', hb', m', h⟩ ↦ by
            rw [one_mul, h, show a' * b' * toGen D (eDiv D genericV i m') * (b * c) =
              (a' * b') * (toGen D (eDiv D genericV i m') * b) * c by simp only [mul_assoc]]
            exact span_mul_mem D (he_cartan i m' hb) fun _ ⟨b'', hb'', h'⟩ ↦ by
              rw [h']; exact Submodule.subset_span
                ⟨a', ha', b' * b'', (lusztigCartanForm D).mul_mem hb' hb'',
                 toGen D (eDiv D genericV i m') * c,
                 (lusztigPosForm D).mul_mem (Algebra.subset_adjoin ⟨i, m', rfl⟩) hc,
                 by simp only [mul_assoc]⟩
        · exact Submodule.subset_span ⟨toGen D (fDiv D genericV i n) * a,
            (lusztigNegForm D).mul_mem (Algebra.subset_adjoin ⟨i, n, rfl⟩) ha, b, hb, c, hc,
            by simp only [mul_assoc]⟩
        · exact hcar (Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, rfl⟩))) ha hb hc
        · exact hcar (Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))) ha hb hc
  intro x
  have h1M : (1 : GenericEnveloping D) ∈ M := Submodule.subset_span
    ⟨1, (lusztigNegForm D).one_mem, 1, (lusztigCartanForm D).one_mem,
     1, (lusztigPosForm D).one_mem, by simp⟩
  have hxM : (x : GenericEnveloping D) ∈ M := by
    simpa only [mul_one] using leftMul_mem_of_adjoin D hgen x.property h1M
  have hreach : ∀ w ∈ M, ∃ t, ((triangularMul D t : lusztigForm D) : GenericEnveloping D) = w :=
    fun _ hw ↦ Submodule.span_induction
      (fun _ ⟨a, ha, b, hb, c, hc, h⟩ ↦
        ⟨(⟨a, ha⟩ ⊗ₜ[LaurentRing] ⟨b, hb⟩) ⊗ₜ[LaurentRing] ⟨c, hc⟩, by simp [h]⟩)
      ⟨0, by simp⟩
      (fun _ _ _ _ ⟨t₁, h1⟩ ⟨t₂, h2⟩ ↦ ⟨t₁ + t₂, by rw [map_add, Subalgebra.coe_add, h1, h2]⟩)
      (fun r _ _ ⟨t, h⟩ ↦ ⟨r • t, by rw [map_smul, SetLike.val_smul, h]⟩) hw
  rcases hreach x hxM with ⟨t, ht⟩; exact ⟨t, Subtype.ext ht⟩

end IntegralForm

/-! ### 2. Rank-one PBW basis and exact integral triangular isomorphism -/

section RankOnePBWAndTriangular

private lemma sl2_symmetrizer : sl2Datum.symmetrizer () = 1 := by
  have h := Algebra.UqSl2CarrierInterop.qRoot_sl2Datum (2 : ℚ) ()
  rw [qRoot_def] at h
  have hlt : ∀ n : ℕ, (2 : ℚ) ^ n = 2 → n = 1 := fun n hn ↦ by
    rcases n with _ | _ | n
    · norm_num at hn
    · rfl
    · have : (2 : ℚ) ^ (n + 2) ≥ 4 := by
        calc (2 : ℚ) ^ (n + 2) = 4 * 2 ^ n := by ring
          _ ≥ 4 * 1 := by gcongr; exact one_le_pow₀ (by norm_num)
          _ = 4 := by ring
      linarith
  exact hlt _ h

private lemma sl2_symmetrizedMatrix : sl2Datum.symmetrizedMatrix () () = 2 := by
  rw [sl2Datum.symmetrizedMatrix_apply, sl2_symmetrizer, sl2Datum.diag ()]; norm_num

private lemma sl2_qRoot {K : Type v} [Field K] (q : K) : qRoot sl2Datum q () = q :=
  Algebra.UqSl2CarrierInterop.qRoot_sl2Datum q ()

/-- Ordered PBW monomial $F^a K^m E^c \in U_q(\mathfrak{sl}_2)$ for `idx = (a, m, c)`. -/
def sl2PbwMonomial {K : Type v} [Field K] (q : K) (idx : ℕ × ℤ × ℕ) :
    QuantizedEnveloping sl2Datum q :=
  let (a, m, c) := idx
  f sl2Datum q () ^ a * ((kUnit sl2Datum q () ^ m : (QuantizedEnveloping sl2Datum q)ˣ) :
    QuantizedEnveloping sl2Datum q) * e sl2Datum q () ^ c

/-- Defining formula for `sl2PbwMonomial`. -/
@[simp] theorem sl2PbwMonomial_apply {K : Type v} [Field K] (q : K) (a : ℕ) (m : ℤ) (c : ℕ) :
    sl2PbwMonomial q (a, m, c) =
      f sl2Datum q () ^ a * ((kUnit sl2Datum q () ^ m : (QuantizedEnveloping sl2Datum q)ˣ) :
        QuantizedEnveloping sl2Datum q) * e sl2Datum q () ^ c := by
  rfl

/-- Rank-one PBW linear independence over an arbitrary field `K` whenever $q - q^{-1} \neq 0$. -/
theorem sl2PbwLinearIndependent {K : Type v} [Field K] {q : K} (hq : q - q⁻¹ ≠ 0) :
    LinearIndependent K (sl2PbwMonomial q) := by
  have hq0 : q ≠ 0 := by rintro rfl; simp at hq
  let V := (ℕ × ℤ × ℕ) →₀ K
  let opOf (g : ℕ × ℤ × ℕ → V) : Module.End K V := Finsupp.linearCombination K g
  have hop (g : ℕ × ℤ × ℕ → V) (p : ℕ × ℤ × ℕ) : opOf g (Finsupp.single p 1) = g p := by
    dsimp only [opOf]; rw [Finsupp.linearCombination_single, one_smul]
  let fOp : Module.End K V := opOf fun (a, m, c) ↦ Finsupp.single (a + 1, m, c) 1
  let kOp : Module.End K V :=
    opOf fun (a, m, c) ↦ q ^ (-2 * (a : ℤ)) • Finsupp.single (a, m + 1, c) 1
  let kInvOp : Module.End K V :=
    opOf fun (a, m, c) ↦ q ^ (2 * (a : ℤ)) • Finsupp.single (a, m - 1, c) 1
  let eOp : Module.End K V := opOf fun (a, m, c) ↦
    q ^ (-2 * m) • Finsupp.single (a, m, c + 1) 1 +
      match a with
      | 0 => 0
      | a' + 1 => (TauCeti.quantumInteger q ((a' : ℤ) + 1) * (q - q⁻¹)⁻¹) •
          (q ^ (-(a' : ℤ)) • Finsupp.single (a', m + 1, c) 1 -
            q ^ (a' : ℤ) • Finsupp.single (a', m - 1, c) 1)
  have extOp {T₁ T₂ : Module.End K V}
      (h : ∀ a m c, T₁ (Finsupp.single (a, m, c) 1) = T₂ (Finsupp.single (a, m, c) 1)) :
      T₁ = T₂ := Finsupp.lhom_ext' fun ⟨a, m, c⟩ ↦ LinearMap.ext fun r ↦ by
    change T₁ (Finsupp.single (a, m, c) r) = T₂ (Finsupp.single (a, m, c) r)
    rw [← mul_one r, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul, h]
  have hfam : IsDrinfeldJimboFamily sl2Datum q (fun _ ↦ eOp) (fun _ ↦ fOp) (fun _ ↦ kOp)
      (fun _ ↦ kInvOp) := by
    refine ⟨?_, ?_, fun _ _ ↦ rfl, ?_, ?_, ?_, fun hij ↦ absurd (Subsingleton.elim _ _) hij,
      fun hij ↦ absurd (Subsingleton.elim _ _) hij, fun hij ↦ absurd (Subsingleton.elim _ _) hij⟩
    · intro _; apply extOp; intro a m c
      simp only [mul_apply_eq_comp, one_apply_eq_self, kOp, kInvOp, hop, map_smul, smul_smul,
        sub_add_cancel, ← zpow_add₀ hq0]
      simp
    · intro _; apply extOp; intro a m c
      simp only [mul_apply_eq_comp, one_apply_eq_self, kOp, kInvOp, hop, map_smul, smul_smul,
        add_sub_cancel_right, ← zpow_add₀ hq0]
      simp
    · intro _ _; apply extOp; intro a m c
      rw [sl2_symmetrizedMatrix]
      simp only [mul_apply_eq_comp, LinearMap.smul_apply, kOp, eOp, hop, map_add, map_smul,
        smul_add, smul_smul]
      congr 1
      · rw [← zpow_add₀ hq0, ← zpow_add₀ hq0, ← zpow_add₀ hq0]; congr 2; ring
      · cases a with
        | zero => simp
        | succ a' =>
          simp only [map_sub, map_smul, hop, smul_sub, smul_smul]
          have hc : q ^ (-2 * (a' : ℤ)) = q ^ (2 : ℤ) * q ^ (-2 * ((a' + 1 : ℕ) : ℤ)) := by
            rw [← zpow_add₀ hq0]; congr 1; push_cast; ring
          rw [hc, show m - 1 + 1 = m + 1 - 1 by ring]; congr 1 <;> (congr 1; ring)
    · intro _ _; apply extOp; intro a m c
      rw [sl2_symmetrizedMatrix]
      simp only [mul_apply_eq_comp, LinearMap.smul_apply, kOp, fOp, hop, map_smul, smul_smul,
        ← zpow_add₀ hq0]
      congr 2; push_cast; ring
    · intro _; apply extOp; intro a m c
      rw [sl2_qRoot]
      simp only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply, eOp, fOp, kOp,
        kInvOp, hop, map_add, map_smul, smul_sub, smul_smul]
      cases a with
      | zero => simp [TauCeti.quantumInteger_one hq]
      | succ a' =>
        simp only [map_sub, map_smul, hop, add_sub_add_left_eq_sub]
        have hstep (s : ℤ) (hs : s = 1 ∨ s = -1) :
            TauCeti.quantumInteger q (((a' + 1 : ℕ) : ℤ) + 1) * (q - q⁻¹)⁻¹ *
              q ^ (s * ((a' + 1 : ℕ) : ℤ)) -
            TauCeti.quantumInteger q ((a' : ℤ) + 1) * (q - q⁻¹)⁻¹ * q ^ (s * (a' : ℤ)) =
            (q - q⁻¹)⁻¹ * q ^ (2 * s * ((a' + 1 : ℕ) : ℤ)) := by
          rw [TauCeti.quantumInteger_def, TauCeti.quantumInteger_def, div_eq_mul_inv,
            div_eq_mul_inv]
          have hnum : (q ^ (((a' + 1 : ℕ) : ℤ) + 1) - q ^ (-(((a' + 1 : ℕ) : ℤ) + 1))) *
                q ^ (s * ((a' + 1 : ℕ) : ℤ)) -
              (q ^ ((a' : ℤ) + 1) - q ^ (-((a' : ℤ) + 1))) * q ^ (s * (a' : ℤ)) =
              q ^ (2 * s * ((a' + 1 : ℕ) : ℤ)) * (q - q⁻¹) := by
            rcases hs with rfl | rfl <;>
            · simp only [sub_mul, mul_sub, ← zpow_add₀ hq0]
              have h1 : q ^ (2 * (1 : ℤ) * ((a' + 1 : ℕ) : ℤ)) * q =
                  q ^ ((((a' + 1 : ℕ) : ℤ) + 1) + (1 : ℤ) * ((a' + 1 : ℕ) : ℤ)) := by
                rw [← zpow_add_one₀ hq0]; congr 1; push_cast; ring
              have h2 : q ^ (2 * (1 : ℤ) * ((a' + 1 : ℕ) : ℤ)) * q⁻¹ =
                  q ^ (((a' : ℤ) + 1) + (1 : ℤ) * (a' : ℤ)) := by
                rw [← zpow_sub_one₀ hq0]; congr 1; push_cast; ring
              have h3 : q ^ (2 * (-1 : ℤ) * ((a' + 1 : ℕ) : ℤ)) * q =
                  q ^ (-((a' : ℤ) + 1) + (-1 : ℤ) * (a' : ℤ)) := by
                rw [← zpow_add_one₀ hq0]; congr 1; push_cast; ring
              have h4 : q ^ (2 * (-1 : ℤ) * ((a' + 1 : ℕ) : ℤ)) * q⁻¹ =
                  q ^ (-(((a' + 1 : ℕ) : ℤ) + 1) + (-1 : ℤ) * ((a' + 1 : ℕ) : ℤ)) := by
                rw [← zpow_sub_one₀ hq0]; congr 1; push_cast; ring
              have h5 : -(((a' + 1 : ℕ) : ℤ) + 1) + (1 : ℤ) * ((a' + 1 : ℕ) : ℤ) =
                  -((a' : ℤ) + 1) + (1 : ℤ) * (a' : ℤ) := by push_cast; ring
              have h6 : (((a' + 1 : ℕ) : ℤ) + 1) + (-1 : ℤ) * ((a' + 1 : ℕ) : ℤ) =
                  ((a' : ℤ) + 1) + (-1 : ℤ) * (a' : ℤ) := by push_cast; ring
              first | (rw [h5, ← h1, ← h2]; ring) | (rw [h6, ← h3, ← h4]; ring)
          calc _ = ((q ^ (((a' + 1 : ℕ) : ℤ) + 1) - q ^ (-(((a' + 1 : ℕ) : ℤ) + 1))) *
                  q ^ (s * ((a' + 1 : ℕ) : ℤ)) -
                (q ^ ((a' : ℤ) + 1) - q ^ (-((a' : ℤ) + 1))) * q ^ (s * (a' : ℤ))) *
                ((q - q⁻¹)⁻¹ * (q - q⁻¹)⁻¹) := by ring
            _ = (q ^ (2 * s * ((a' + 1 : ℕ) : ℤ)) * (q - q⁻¹)) *
                ((q - q⁻¹)⁻¹ * (q - q⁻¹)⁻¹) := by rw [hnum]
            _ = (q - q⁻¹)⁻¹ * q ^ (2 * s * ((a' + 1 : ℕ) : ℤ)) := by field_simp [hq]
        have h1 := hstep (-1) (Or.inr rfl); have h2 := hstep 1 (Or.inl rfl)
        simp only [neg_one_mul, one_mul, mul_neg, mul_one] at h1 h2
        linear_combination (norm := module)
          h1 • Finsupp.single (a' + 1, m + 1, c) (1 : K) -
          h2 • Finsupp.single (a' + 1, m - 1, c) (1 : K)
  let ρ : QuantizedEnveloping sl2Datum q →ₐ[K] Module.End K V :=
    DrinfeldJimbo.lift sl2Datum q (fun _ ↦ eOp) (fun _ ↦ fOp) (fun _ ↦ kOp) (fun _ ↦ kInvOp) hfam
  let ev : QuantizedEnveloping sl2Datum q →ₗ[K] V :=
    (LinearMap.applyₗ (Finsupp.single ((0 : ℕ), (0 : ℤ), (0 : ℕ)) (1 : K))).comp ρ.toLinearMap
  have hev : ∀ idx, ev (sl2PbwMonomial q idx) = Finsupp.single idx 1 := by
    rintro ⟨a, m, c⟩
    have he_pow (n : ℕ) : ρ (e sl2Datum q () ^ n) (Finsupp.single (0, 0, 0) 1) =
        Finsupp.single (0, 0, n) 1 := by
      induction n with | zero => simp | succ n ih =>
        rw [pow_succ', map_mul, mul_apply_eq_comp, ih]; simp [ρ, eOp, hop]
    have hk_zpow (n : ℤ) : ρ ((kUnit sl2Datum q () ^ n : (QuantizedEnveloping sl2Datum q)ˣ) :
        QuantizedEnveloping sl2Datum q) (Finsupp.single (0, 0, c) 1) =
        Finsupp.single (0, n, c) 1 := by
      induction n using Int.induction_on with
      | zero => simp
      | succ n ih =>
        rw [add_comm (n : ℤ) 1, zpow_one_add, Units.val_mul, val_kUnit, map_mul, mul_apply_eq_comp,
          ih]; simp [ρ, kOp, hop, add_comm]
      | pred n ih =>
        rw [sub_eq_add_neg, add_comm (-(n : ℤ)) (-1), zpow_add, zpow_neg_one, Units.val_mul,
          val_inv_kUnit, map_mul, mul_apply_eq_comp, ih]
        simp [ρ, kInvOp, hop, sub_eq_add_neg, add_comm]
    have hf_pow (n : ℕ) : ρ (f sl2Datum q () ^ n) (Finsupp.single (0, m, c) 1) =
        Finsupp.single (n, m, c) 1 := by
      induction n with | zero => simp | succ n ih =>
        rw [pow_succ', map_mul, mul_apply_eq_comp, ih]; simp [ρ, fOp, hop]
    change ρ (f sl2Datum q () ^ a * ((kUnit sl2Datum q () ^ m : (QuantizedEnveloping sl2Datum q)ˣ) :
      QuantizedEnveloping sl2Datum q) * e sl2Datum q () ^ c) (Finsupp.single (0, 0, 0) 1) = _
    rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, he_pow, hk_zpow, hf_pow]
  refine LinearIndependent.of_comp ev ?_
  have hfn : (⇑ev ∘ sl2PbwMonomial q) = fun idx ↦ Finsupp.single idx (1 : K) := funext hev
  rw [hfn]; exact Finsupp.linearIndependent_single_one K (ℕ × ℤ × ℕ)

private def cartanLaurent : ℕ → (ℤ →₀ GenericField)
  | 0 => Finsupp.single 0 1
  | b + 1 => (genericV - genericV⁻¹)⁻¹ •
      (genericV ^ (-(b : ℤ)) • Finsupp.equivMapDomain (Equiv.addRight (1 : ℤ)) (cartanLaurent b) -
       genericV ^ (b : ℤ) • Finsupp.equivMapDomain (Equiv.addRight (-1 : ℤ)) (cartanLaurent b))

private lemma finsupp_sum_smul {α : Type*} (a : GenericField) (f : α →₀ GenericField)
    (g : α → QuantizedEnveloping sl2Datum genericV) :
    (a • f).sum (fun m c ↦ c • g m) = a • f.sum (fun m c ↦ c • g m) := by
  simpa only [Finsupp.linearCombination_apply] using
    map_smul (Finsupp.linearCombination GenericField g) a f

private lemma cartanLaurent_eval (b : ℕ) :
    (cartanLaurent b).sum (fun m c ↦ c • ((kUnit sl2Datum genericV () ^ m :
      (QuantizedEnveloping sl2Datum genericV)ˣ) : QuantizedEnveloping sl2Datum genericV)) =
    cartanFalling sl2Datum genericV () 0 b := by
  induction b with
  | zero => simp [cartanLaurent]
  | succ b ih =>
    rw [cartanFalling_succ, ← ih, cartanBrace_def, sl2_qRoot, zero_sub, mul_smul_comm, mul_sub,
      mul_smul_comm, mul_smul_comm, neg_neg, cartanLaurent, finsupp_sum_smul]
    congr 1
    rw [Finsupp.sum_sub_index (fun _ _ _ ↦ sub_smul _ _ _), finsupp_sum_smul, finsupp_sum_smul,
      Finsupp.sum_equivMapDomain, Finsupp.sum_equivMapDomain, Finsupp.sum_mul, Finsupp.sum_mul]
    congr 1
    · congr 1; refine Finsupp.sum_congr fun m _ ↦ ?_
      rw [Equiv.coe_addRight, smul_mul_assoc, ← val_kUnit sl2Datum genericV (),
        ← Units.val_mul, ← zpow_add_one]
    · congr 1; refine Finsupp.sum_congr fun m _ ↦ ?_
      rw [Equiv.coe_addRight, smul_mul_assoc, ← val_inv_kUnit sl2Datum genericV (),
        ← Units.val_mul, ← zpow_sub_one, sub_eq_add_neg]

private lemma cartanLaurent_bounds (b : ℕ) :
    (∀ m, cartanLaurent b m ≠ 0 → -(b : ℤ) ≤ m ∧ m ≤ b) ∧
      cartanLaurent b (-(b : ℤ)) ≠ 0 ∧ cartanLaurent b (b : ℤ) ≠ 0 := by
  have hsub : genericV - genericV⁻¹ ≠ 0 := by
    simpa [sl2_qRoot] using qRoot_genericV_sub_inv_ne_zero sl2Datum ()
  induction b with
  | zero => simp [cartanLaurent, Finsupp.single_apply]
  | succ b ih =>
    rcases ih with ⟨hbnd, hlo, hhi⟩
    have hap (m : ℤ) : cartanLaurent (b + 1) m = (genericV - genericV⁻¹)⁻¹ *
        (genericV ^ (-(b : ℤ)) * cartanLaurent b (m - 1) -
          genericV ^ (b : ℤ) * cartanLaurent b (m + 1)) := by
      simp [cartanLaurent, Finsupp.equivMapDomain_apply, sub_eq_add_neg]; ring
    refine ⟨fun m hm ↦ ?_, ?_, ?_⟩
    · rw [hap] at hm
      by_cases h1 : cartanLaurent b (m - 1) ≠ 0
      · have := hbnd (m - 1) h1; omega
      · by_cases h2 : cartanLaurent b (m + 1) ≠ 0
        · have := hbnd (m + 1) h2; omega
        · push Not at h1 h2; simp [h1, h2] at hm
    · rw [hap]
      have hz : cartanLaurent b (-((b + 1 : ℕ) : ℤ) - 1) = 0 := by
        by_contra h; have := hbnd _ h; push_cast at this; omega
      rw [hz, mul_zero, zero_sub, show -((b + 1 : ℕ) : ℤ) + 1 = -(b : ℤ) by push_cast; ring]
      exact mul_ne_zero (inv_ne_zero hsub)
        (neg_ne_zero.mpr (mul_ne_zero (zpow_ne_zero _ genericV_ne_zero) hlo))
    · rw [hap]
      have hz : cartanLaurent b (((b + 1 : ℕ) : ℤ) + 1) = 0 := by
        by_contra h; have := hbnd _ h; push_cast at this; omega
      rw [hz, mul_zero, sub_zero, show ((b + 1 : ℕ) : ℤ) - 1 = (b : ℤ) by push_cast; ring]
      exact mul_ne_zero (inv_ne_zero hsub) (mul_ne_zero (zpow_ne_zero _ genericV_ne_zero) hhi)

private def cartanBasisVec (p : Bool × ℕ) : ℤ →₀ GenericField :=
  let (δ, b) := p
  (TauCeti.quantumFactorial genericV b)⁻¹ •
    if δ then Finsupp.equivMapDomain (Equiv.addRight (1 : ℤ)) (cartanLaurent b)
    else cartanLaurent b

private lemma cartanBasisVec_linearIndependent : LinearIndependent GenericField cartanBasisVec := by
  rw [linearIndependent_iff']
  intro s g hg p hp
  by_contra hne
  let rk : Bool × ℕ → ℕ := fun (δ, b) ↦ 2 * b + if δ then 1 else 0
  let s' := s.filter fun q ↦ g q ≠ 0
  obtain ⟨⟨δ₀, b₀⟩, hm₀, hmax⟩ := Finset.exists_max_image s' rk ⟨p, Finset.mem_filter.mpr ⟨hp, hne⟩⟩
  have hfac_ne (b : ℕ) : (TauCeti.quantumFactorial genericV b)⁻¹ ≠ 0 :=
    inv_ne_zero (by simpa [sl2_qRoot] using quantumFactorial_qRoot_genericV_ne_zero sl2Datum () b)
  let m₀ : ℤ := if δ₀ then (b₀ : ℤ) + 1 else -(b₀ : ℤ)
  have heval := congrArg (Finsupp.applyAddHom m₀) hg
  rw [map_sum, map_zero] at heval
  have hsingle : ∑ q ∈ s, (Finsupp.applyAddHom m₀) (g q • cartanBasisVec q) =
      g (δ₀, b₀) * cartanBasisVec (δ₀, b₀) m₀ := by
    rw [Finset.sum_eq_single (δ₀, b₀)]
    · simp
    · rintro ⟨δ, b⟩ hqs hneq
      by_cases hg0 : g (δ, b) = 0
      · simp [hg0]
      · have hle := hmax (δ, b) (Finset.mem_filter.mpr ⟨hqs, hg0⟩)
        have hzero : cartanBasisVec (δ, b) m₀ = 0 := by
          simp only [cartanBasisVec, Finsupp.smul_apply, smul_eq_mul]
          refine mul_eq_zero_of_right _ ?_
          have hnb : δ = δ₀ → b ≠ b₀ := fun hδ hb ↦ hneq (by subst hδ hb; rfl)
          cases δ₀ <;> cases δ <;> simp only [m₀, rk, ↓reduceIte, Bool.false_eq_true, true_implies,
            Finsupp.equivMapDomain_apply, Equiv.addRight_symm_apply] at hle hnb ⊢ <;>
          · by_contra h; have := (cartanLaurent_bounds b).1 _ h; omega
        simp [hzero]
    · intro hnot; exact absurd (Finset.mem_filter.mp hm₀).1 hnot
  rw [hsingle] at heval
  have hlead : cartanBasisVec (δ₀, b₀) m₀ ≠ 0 := by
    cases δ₀ <;> simp [cartanBasisVec, m₀, Finsupp.equivMapDomain_apply, hfac_ne,
      (cartanLaurent_bounds b₀).2.1, (cartanLaurent_bounds b₀).2.2]
  exact (Finset.mem_filter.mp hm₀).2 ((mul_eq_zero.mp heval).resolve_right hlead)

/-- Lusztig integral basis element $F^{(a)} K^\delta \binom{K; 0}{b}_v E^{(c)} \in
U_{\mathcal{A}}(\mathfrak{sl}_2)$ indexed by `idx = (a, δ, b, c)`. -/
def sl2IntegralBasisElem (idx : ℕ × Bool × ℕ × ℕ) : lusztigForm sl2Datum :=
  let (a, δ, b, c) := idx
  ⟨(RestrictScalars.ringEquiv LaurentRing GenericField _).symm
      (fDiv sl2Datum genericV () a * (if δ then k sl2Datum genericV () else 1) *
        cartanBinomial sl2Datum genericV () 0 b * eDiv sl2Datum genericV () c), by
    rw [map_mul, map_mul, map_mul]
    refine (lusztigForm sl2Datum).mul_mem ((lusztigForm sl2Datum).mul_mem
      ((lusztigForm sl2Datum).mul_mem
        (Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨(), a, rfl⟩)))) ?_)
      (cartanBinomial_mem_lusztigForm sl2Datum () 0 b))
      (Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨(), c, rfl⟩))))
    cases δ
    · simp [(lusztigForm sl2Datum).one_mem]
    · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨(), rfl⟩))⟩

private lemma linearIndependent_subalgebra {ι : Type*}
    {S : Subalgebra LaurentRing (GenericEnveloping sl2Datum)} {v : ι → S}
    (h : LinearIndependent LaurentRing fun i ↦ (v i : GenericEnveloping sl2Datum)) :
    LinearIndependent LaurentRing v := by
  intro l₁ l₂ hl
  apply h
  have hval := congrArg S.val hl
  simpa only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum,
    Subalgebra.coe_val, SetLike.val_smul] using hval

private lemma sl2IntegralBasisElem_linearIndependent :
    LinearIndependent LaurentRing
      (fun idx ↦ (sl2IntegralBasisElem idx : GenericEnveloping sl2Datum)) := by
  have hsub : genericV - genericV⁻¹ ≠ 0 := by
    simpa [sl2_qRoot] using qRoot_genericV_sub_inv_ne_zero sl2Datum ()
  have hfac (n : ℕ) : TauCeti.quantumFactorial genericV n ≠ 0 := by
    simpa [sl2_qRoot] using quantumFactorial_qRoot_genericV_ne_zero sl2Datum () n
  let fv : ℕ × Bool × ℕ × ℕ → QuantizedEnveloping sl2Datum genericV := fun (a, δ, b, c) ↦
    fDiv sl2Datum genericV () a * (if δ then k sl2Datum genericV () else 1) *
      cartanBinomial sl2Datum genericV () 0 b * eDiv sl2Datum genericV () c
  have hfield : LinearIndependent GenericField fv := by
    rw [linearIndependent_iff']
    intro s g hg ⟨a₀, δ₀, b₀, c₀⟩ hidx
    have hexpand (a : ℕ) (δ : Bool) (b c : ℕ) : fv (a, δ, b, c) =
        (cartanBasisVec (δ, b)).sum fun m coeff ↦
          ((TauCeti.quantumFactorial genericV a)⁻¹ * (TauCeti.quantumFactorial genericV c)⁻¹ *
            coeff) • sl2PbwMonomial genericV (a, m, c) := by
      have hcb : (if δ then k sl2Datum genericV () else 1) *
          cartanBinomial sl2Datum genericV () 0 b =
          (cartanBasisVec (δ, b)).sum fun m coeff ↦
            coeff • ((kUnit sl2Datum genericV () ^ m : (QuantizedEnveloping sl2Datum genericV)ˣ) :
              QuantizedEnveloping sl2Datum genericV) := by
        rw [cartanBinomial_def, sl2_qRoot, ← cartanLaurent_eval b, mul_smul_comm]
        cases δ
        · simp only [cartanBasisVec, Bool.false_eq_true, ↓reduceIte, one_mul, finsupp_sum_smul]
        · simp only [cartanBasisVec, ↓reduceIte, finsupp_sum_smul, Finsupp.sum_equivMapDomain,
            Finsupp.mul_sum]
          congr 1; refine Finsupp.sum_congr fun m _ ↦ ?_
          rw [Equiv.coe_addRight, mul_smul_comm, ← val_kUnit sl2Datum genericV (),
            ← Units.val_mul, ← zpow_one_add, add_comm (1 : ℤ) m]
      change fDiv sl2Datum genericV () a * (if δ then k sl2Datum genericV () else 1) *
          cartanBinomial sl2Datum genericV () 0 b * eDiv sl2Datum genericV () c = _
      rw [mul_assoc (fDiv sl2Datum genericV () a), hcb, fDiv_def, eDiv_def, sl2_qRoot,
        smul_mul_assoc, mul_smul_comm, Finsupp.mul_sum, Finsupp.smul_sum, Finsupp.sum_mul,
        Finsupp.smul_sum]
      refine Finsupp.sum_congr fun m _ ↦ ?_
      simp only [sl2PbwMonomial, mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc]
      congr 1; ring
    let fsum : (ℕ × ℤ × ℕ) →₀ GenericField := ∑ p ∈ s,
      (g p * (TauCeti.quantumFactorial genericV p.1)⁻¹ *
        (TauCeti.quantumFactorial genericV p.2.2.2)⁻¹) •
        (cartanBasisVec (p.2.1, p.2.2.1)).mapDomain (fun m ↦ (p.1, m, p.2.2.2))
    have hcomb : Finsupp.linearCombination GenericField (sl2PbwMonomial genericV) fsum = 0 := by
      rw [map_sum, ← hg]
      refine Finset.sum_congr rfl fun ⟨a, δ, b, c⟩ _ ↦ ?_
      rw [hexpand, map_smul, Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_apply,
        Finsupp.smul_sum, Finsupp.smul_sum]
      refine Finsupp.sum_congr fun m _ ↦ ?_
      simp only [Function.comp_apply, smul_smul]; congr 1; ring
    have hfsum0 : fsum = 0 := (linearIndependent_iff.mp (sl2PbwLinearIndependent hsub)) fsum hcomb
    let s₀ := s.filter fun p ↦ p.1 = a₀ ∧ p.2.2.2 = c₀
    have hcar0 : ∑ q ∈ s₀.image (fun p ↦ (p.2.1, p.2.2.1)),
        g (a₀, q.1, q.2, c₀) • cartanBasisVec q = 0 := by
      ext m
      have hfm := congrArg (Finsupp.applyAddHom (a₀, m, c₀)) hfsum0
      rw [map_sum, map_zero] at hfm
      have hfac0 : (TauCeti.quantumFactorial genericV a₀)⁻¹ *
          (TauCeti.quantumFactorial genericV c₀)⁻¹ ≠ 0 :=
        mul_ne_zero (inv_ne_zero (hfac a₀)) (inv_ne_zero (hfac c₀))
      refine (mul_eq_zero.mp ?_).resolve_left hfac0
      have hsum_ev : (∑ q ∈ s₀.image (fun p ↦ (p.2.1, p.2.2.1)),
            g (a₀, q.1, q.2, c₀) • cartanBasisVec q) m =
          ∑ q ∈ s₀.image (fun p ↦ (p.2.1, p.2.2.1)),
            g (a₀, q.1, q.2, c₀) * cartanBasisVec q m := by
        simp
      rw [hsum_ev, Finset.mul_sum, ← hfm, Finset.sum_image (by
        rintro ⟨a₁, δ₁, b₁, c₁⟩ h₁ ⟨a₂, δ₂, b₂, c₂⟩ h₂ heq
        rcases Finset.mem_filter.mp h₁ with ⟨_, rfl, rfl⟩
        rcases Finset.mem_filter.mp h₂ with ⟨_, rfl, rfl⟩; cases heq; rfl)]
      rw [← Finset.sum_subset (Finset.filter_subset (fun p ↦ p.1 = a₀ ∧ p.2.2.2 = c₀) s)]
      · refine Finset.sum_congr rfl fun ⟨a, δ, b, c⟩ hp ↦ ?_
        rcases Finset.mem_filter.mp hp with ⟨_, rfl, rfl⟩
        simp only [Finsupp.applyAddHom_apply, Finsupp.smul_apply, smul_eq_mul]
        have hmd : (Finsupp.mapDomain (fun m' : ℤ ↦ (a, m', c)) (cartanBasisVec (δ, b)))
            (a, m, c) = cartanBasisVec (δ, b) m := by
          rw [Finsupp.mapDomain_apply, Finsupp.sum]
          by_cases hm : m ∈ (cartanBasisVec (δ, b)).support
          · rw [Finset.sum_eq_single m]
            · simp
            · intro m' _ hne; simp [hne]
            · intro hnot; exact absurd hm hnot
          · rw [Finsupp.notMem_support_iff.mp hm]
            exact Finset.sum_eq_zero fun m' hm' ↦ by
              have hne : m' ≠ m := fun h ↦ hm (h ▸ hm')
              simp [hne]
        rw [hmd]; ring
      · rintro ⟨a, δ, b, c⟩ hp hnot
        have hne : a ≠ a₀ ∨ c ≠ c₀ := by
          by_contra hc; push Not at hc; exact hnot (Finset.mem_filter.mpr ⟨hp, hc.1, hc.2⟩)
        have hz : ((cartanBasisVec (δ, b)).mapDomain (fun m' ↦ (a, m', c))) (a₀, m, c₀) = 0 := by
          rw [Finsupp.mapDomain_apply, Finsupp.sum]
          exact Finset.sum_eq_zero fun _ _ ↦ by
            rw [Finsupp.single_apply, ite_eq_right_iff]; intro h; cases h; simp at hne
        simp [hz]
    exact linearIndependent_iff'.mp cartanBasisVec_linearIndependent _ _ hcar0 (δ₀, b₀)
      (Finset.mem_image.mpr ⟨(a₀, δ₀, b₀, c₀), Finset.mem_filter.mpr ⟨hidx, rfl, rfl⟩, rfl⟩)
  rw [linearIndependent_iff'] at hfield
  intro l₁ l₂ hl
  have hsub0 : Finsupp.linearCombination LaurentRing
      (fun idx ↦ (sl2IntegralBasisElem idx : GenericEnveloping sl2Datum)) (l₁ - l₂) = 0 := by
    rw [map_sub, hl, sub_self]
  have heq0 : l₁ - l₂ = 0 := Finsupp.ext fun idx ↦ by
    by_cases hidx : idx ∈ (l₁ - l₂).support
    · have hmap : ∑ p ∈ (l₁ - l₂).support,
          algebraMap LaurentRing GenericField ((l₁ - l₂) p) • fv p = 0 := by
        apply (toGen sl2Datum).injective; rw [map_sum, map_zero]
        have hl' : ∑ p ∈ (l₁ - l₂).support,
            (l₁ - l₂) p • (sl2IntegralBasisElem p : GenericEnveloping sl2Datum) = 0 := by
          simpa [Finsupp.linearCombination_apply, Finsupp.sum] using hsub0
        simpa only [toGen_algebraMap_smul, sl2IntegralBasisElem, fv] using hl'
      exact IsFractionRing.injective LaurentRing GenericField
        (by
          rw [Finsupp.coe_zero, Pi.zero_apply, map_zero]
          exact hfield (l₁ - l₂).support _ hmap idx hidx)
    · exact Finsupp.notMem_support_iff.mp hidx
  exact sub_eq_zero.mp heq0

/-- Free $\mathcal{A}$-basis $\{E^{(c)} \mid c \in \mathbb{N}\}$ of
$U_{\mathcal{A}}^+(\mathfrak{sl}_2)$. -/
def sl2IntegralPosBasis : Module.Basis ℕ LaurentRing (lusztigPosForm sl2Datum) :=
  Module.Basis.mk
    (v := fun c ↦ ⟨toGen sl2Datum (eDiv sl2Datum genericV () c),
      Algebra.subset_adjoin ⟨(), c, rfl⟩⟩)
    (linearIndependent_subalgebra <| by
      convert sl2IntegralBasisElem_linearIndependent.comp (fun c : ℕ ↦ (0, false, 0, c))
        (fun _ _ h ↦ by cases h; rfl) using 1
      ext c; simp [sl2IntegralBasisElem])
    (by
      intro x _; rw [Finsupp.mem_span_range_iff_exists_finsupp]
      set S := Submodule.span LaurentRing
        (Set.range fun c : ℕ ↦ toGen sl2Datum (eDiv sl2Datum genericV () c))
      have hxS : (x : GenericEnveloping sl2Datum) ∈ S := by
        have hact : ∀ g ∈ {z | ∃ i n, z = toGen sl2Datum (eDiv sl2Datum genericV i n)},
            ∀ y ∈ S, g * y ∈ S := by
          rintro _ ⟨⟨⟩, m, rfl⟩ y hy
          simpa only [mul_one] using span_mul_mem sl2Datum hy (a := toGen sl2Datum
            (eDiv sl2Datum genericV () m)) (b := 1) fun _ ⟨n, h⟩ ↦ by
              rw [← h, mul_one, ← map_mul, eDiv_mul_eDiv sl2Datum genericV
                (quantumFactorial_qRoot_genericV_ne_zero sl2Datum () (m + n)),
                ← algebraMap_laurentPowerEnd_quantumBinomial sl2Datum () (m + n) m,
                toGen_algebraMap_smul]
              exact S.smul_mem _ (Submodule.subset_span ⟨m + n, rfl⟩)
        have h1S : (1 : GenericEnveloping sl2Datum) ∈ S := Submodule.subset_span ⟨0, by simp⟩
        simpa only [mul_one] using leftMul_mem_of_adjoin sl2Datum hact x.property h1S
      rcases Finsupp.mem_span_range_iff_exists_finsupp.mp hxS with ⟨c, hc⟩
      exact ⟨c, Subtype.ext (by simpa [Finsupp.sum] using hc)⟩)

/-- Free $\mathcal{A}$-basis $\{F^{(a)} \mid a \in \mathbb{N}\}$ of
$U_{\mathcal{A}}^-(\mathfrak{sl}_2)$. -/
def sl2IntegralNegBasis : Module.Basis ℕ LaurentRing (lusztigNegForm sl2Datum) :=
  Module.Basis.mk
    (v := fun a ↦ ⟨toGen sl2Datum (fDiv sl2Datum genericV () a),
      Algebra.subset_adjoin ⟨(), a, rfl⟩⟩)
    (linearIndependent_subalgebra <| by
      convert sl2IntegralBasisElem_linearIndependent.comp (fun a : ℕ ↦ (a, false, 0, 0))
        (fun _ _ h ↦ by cases h; rfl) using 1
      ext a; simp [sl2IntegralBasisElem])
    (by
      intro x _; rw [Finsupp.mem_span_range_iff_exists_finsupp]
      set S := Submodule.span LaurentRing
        (Set.range fun a : ℕ ↦ toGen sl2Datum (fDiv sl2Datum genericV () a))
      have hxS : (x : GenericEnveloping sl2Datum) ∈ S := by
        have hact : ∀ g ∈ {z | ∃ i n, z = toGen sl2Datum (fDiv sl2Datum genericV i n)},
            ∀ y ∈ S, g * y ∈ S := by
          rintro _ ⟨⟨⟩, m, rfl⟩ y hy
          simpa only [mul_one] using span_mul_mem sl2Datum hy (a := toGen sl2Datum
            (fDiv sl2Datum genericV () m)) (b := 1) fun _ ⟨n, h⟩ ↦ by
              rw [← h, mul_one, ← map_mul, fDiv_mul_fDiv sl2Datum genericV
                (quantumFactorial_qRoot_genericV_ne_zero sl2Datum () (m + n)),
                ← algebraMap_laurentPowerEnd_quantumBinomial sl2Datum () (m + n) m,
                toGen_algebraMap_smul]
              exact S.smul_mem _ (Submodule.subset_span ⟨m + n, rfl⟩)
        have h1S : (1 : GenericEnveloping sl2Datum) ∈ S := Submodule.subset_span ⟨0, by simp⟩
        simpa only [mul_one] using leftMul_mem_of_adjoin sl2Datum hact x.property h1S
      rcases Finsupp.mem_span_range_iff_exists_finsupp.mp hxS with ⟨c, hc⟩
      exact ⟨c, Subtype.ext (by simpa [Finsupp.sum] using hc)⟩)

/-- Free $\mathcal{A}$-basis $\{K^\delta \binom{K; 0}{b}_v \mid (\delta, b) \in \mathrm{Bool}
\times \mathbb{N}\}$ of $U_{\mathcal{A}}^0(\mathfrak{sl}_2)$. -/
def sl2IntegralCartanBasis : Module.Basis (Bool × ℕ) LaurentRing (lusztigCartanForm sl2Datum) :=
  Module.Basis.mk
    (v := fun p ↦ let (δ, b) := p
      ⟨toGen sl2Datum ((if δ then k sl2Datum genericV () else 1) *
          cartanBinomial sl2Datum genericV () 0 b), by
        rw [map_mul]
        refine (lusztigCartanForm sl2Datum).mul_mem ?_
          (Algebra.subset_adjoin (Or.inr ⟨(), 0, b, rfl⟩))
        cases δ
        · simp [(lusztigCartanForm sl2Datum).one_mem]
        · exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨(), rfl⟩))⟩)
    (linearIndependent_subalgebra <| by
      convert sl2IntegralBasisElem_linearIndependent.comp
        (fun p : Bool × ℕ ↦ (0, p.1, p.2, 0)) (fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by cases h; rfl) using 1
      ext ⟨δ, b⟩; simp [sl2IntegralBasisElem])
    (by
      intro x _; rw [Finsupp.mem_span_range_iff_exists_finsupp]
      have hsub : genericV - genericV⁻¹ ≠ 0 := by
        simpa [sl2_qRoot] using qRoot_genericV_sub_inv_ne_zero sl2Datum ()
      have hfac (n : ℕ) : TauCeti.quantumFactorial genericV n ≠ 0 := by
        simpa [sl2_qRoot] using quantumFactorial_qRoot_genericV_ne_zero sl2Datum () n
      have hsub_eq : genericV - genericV⁻¹ =
          algebraMap LaurentRing GenericField (lT 1 - lT (-1)) := by
        rw [map_sub, algebraMap_T, algebraMap_T, zpow_one, zpow_neg_one]
      let bv : Bool × ℕ → GenericEnveloping sl2Datum := fun (δ, b) ↦
        toGen sl2Datum ((if δ then k sl2Datum genericV () else 1) *
          cartanBinomial sl2Datum genericV () 0 b)
      set S := Submodule.span LaurentRing (Set.range bv)
      have hbv (δ : Bool) (b : ℕ) : bv (δ, b) ∈ S := Submodule.subset_span ⟨(δ, b), rfl⟩
      have hbin_step (b : ℕ) :
          cartanBrace sl2Datum genericV () (-(b : ℤ)) * cartanBinomial sl2Datum genericV () 0 b =
          TauCeti.quantumInteger genericV ((b : ℤ) + 1) •
            cartanBinomial sl2Datum genericV () 0 (b + 1) := by
        rw [cartanBinomial_def, cartanBinomial_def, mul_smul_comm,
          (commute_cartanBrace_cartanFalling sl2Datum genericV () () _ _ _).eq,
          ← zero_sub, ← cartanFalling_succ, sl2_qRoot, smul_smul]; congr 1
        have hint : TauCeti.quantumInteger genericV ((b : ℤ) + 1) ≠ 0 := fun h0 ↦
          hfac (b + 1) (by rw [TauCeti.quantumFactorial_succ, h0, mul_zero])
        rw [TauCeti.quantumFactorial_succ]; field_simp [hint]
      have hk2 (b : ℕ) : toGen sl2Datum (k sl2Datum genericV ()) * bv (true, b) ∈ S := by
        have hid : k sl2Datum genericV () * (k sl2Datum genericV () *
            cartanBinomial sl2Datum genericV () 0 b) =
            genericV ^ (2 * (b : ℤ)) • cartanBinomial sl2Datum genericV () 0 b +
            (genericV ^ (b : ℤ) * (genericV - genericV⁻¹) *
              TauCeti.quantumInteger genericV ((b : ℤ) + 1)) •
              (k sl2Datum genericV () * cartanBinomial sl2Datum genericV () 0 (b + 1)) := by
          have hrel : k sl2Datum genericV () * k sl2Datum genericV () =
              genericV ^ (2 * (b : ℤ)) • (1 : QuantizedEnveloping sl2Datum genericV) +
              (genericV ^ (b : ℤ) * (genericV - genericV⁻¹)) •
                (k sl2Datum genericV () * cartanBrace sl2Datum genericV () (-(b : ℤ))) := by
            rw [cartanBrace_def, sl2_qRoot, mul_smul_comm, smul_smul,
              mul_assoc (genericV ^ (b : ℤ)), mul_inv_cancel₀ hsub, mul_one, mul_sub,
              mul_smul_comm, mul_smul_comm, k_mul_kInv, smul_sub, smul_smul, smul_smul, neg_neg,
              ← zpow_add₀ genericV_ne_zero, ← zpow_add₀ genericV_ne_zero, add_neg_cancel, zpow_zero,
              one_smul, show (b : ℤ) + b = 2 * (b : ℤ) by ring]; abel
          rw [← mul_assoc, hrel, add_mul, smul_mul_assoc, one_mul, smul_mul_assoc, mul_assoc,
            hbin_step, mul_smul_comm, smul_smul]
        have hqi_eq : TauCeti.quantumInteger genericV ((b : ℤ) + 1) =
            algebraMap LaurentRing GenericField
              (laurentPowerEnd (sl2Datum.symmetrizer ())
                (TauCeti.laurentQuantumInteger ((b : ℤ) + 1))) := by
          rw [algebraMap_laurentPowerEnd_quantumInteger, sl2_qRoot]
        rw [show toGen sl2Datum (k sl2Datum genericV ()) * bv (true, b) =
          toGen sl2Datum (k sl2Datum genericV () * (k sl2Datum genericV () *
            cartanBinomial sl2Datum genericV () 0 b)) by simp [bv], hid, map_add,
          toGen_genericV_zpow_smul, ← algebraMap_T (b : ℤ), hsub_eq, hqi_eq,
          ← map_mul, ← map_mul, toGen_algebraMap_smul]
        exact S.add_mem (S.smul_mem _ (by simpa [bv] using hbv false b))
          (S.smul_mem _ (hbv true (b + 1)))
      have hkI1 (b : ℕ) : toGen sl2Datum (kInv sl2Datum genericV ()) * bv (false, b) ∈ S := by
        have hid : kInv sl2Datum genericV () * cartanBinomial sl2Datum genericV () 0 b =
            genericV ^ (-2 * (b : ℤ)) • (k sl2Datum genericV () *
              cartanBinomial sl2Datum genericV () 0 b) -
            (genericV ^ (-(b : ℤ)) * (genericV - genericV⁻¹) *
              TauCeti.quantumInteger genericV ((b : ℤ) + 1)) •
              cartanBinomial sl2Datum genericV () 0 (b + 1) := by
          have hrel : kInv sl2Datum genericV () =
              genericV ^ (-2 * (b : ℤ)) • k sl2Datum genericV () -
              (genericV ^ (-(b : ℤ)) * (genericV - genericV⁻¹)) •
                cartanBrace sl2Datum genericV () (-(b : ℤ)) := by
            rw [cartanBrace_def, sl2_qRoot, smul_smul, mul_assoc (genericV ^ (-(b : ℤ))),
              mul_inv_cancel₀ hsub, mul_one, smul_sub, smul_smul, smul_smul, neg_neg,
              ← zpow_add₀ genericV_ne_zero, ← zpow_add₀ genericV_ne_zero, neg_add_cancel, zpow_zero,
              one_smul, show -(b : ℤ) + -(b : ℤ) = -2 * (b : ℤ) by ring]; abel
          rw [hrel, sub_mul, smul_mul_assoc, smul_mul_assoc, hbin_step, smul_smul]
        have hqi_eq : TauCeti.quantumInteger genericV ((b : ℤ) + 1) =
            algebraMap LaurentRing GenericField
              (laurentPowerEnd (sl2Datum.symmetrizer ())
                (TauCeti.laurentQuantumInteger ((b : ℤ) + 1))) := by
          rw [algebraMap_laurentPowerEnd_quantumInteger, sl2_qRoot]
        rw [show toGen sl2Datum (kInv sl2Datum genericV ()) * bv (false, b) =
          toGen sl2Datum (kInv sl2Datum genericV () *
            cartanBinomial sl2Datum genericV () 0 b) by simp [bv], hid, map_sub,
          toGen_genericV_zpow_smul, ← algebraMap_T (-(b : ℤ)), hsub_eq, hqi_eq,
          ← map_mul, ← map_mul, toGen_algebraMap_smul]
        exact S.sub_mem (S.smul_mem _ (hbv true b))
          (S.smul_mem _ (by simpa [bv] using hbv false (b + 1)))
      have hk_cl (w : GenericEnveloping sl2Datum) (hw : w ∈ S) :
          toGen sl2Datum (k sl2Datum genericV ()) * w ∈ S := by
        simpa only [mul_one] using span_mul_mem sl2Datum hw (a := toGen sl2Datum
          (k sl2Datum genericV ())) (b := 1) fun _ ⟨⟨δ, b⟩, h⟩ ↦ by
            rw [← h, mul_one]; cases δ
            · simpa [bv] using hbv true b
            · exact hk2 b
      have hkI_cl (w : GenericEnveloping sl2Datum) (hw : w ∈ S) :
          toGen sl2Datum (kInv sl2Datum genericV ()) * w ∈ S := by
        simpa only [mul_one] using span_mul_mem sl2Datum hw (a := toGen sl2Datum
          (kInv sl2Datum genericV ())) (b := 1) fun _ ⟨⟨δ, b⟩, h⟩ ↦ by
            rw [← h, mul_one]; cases δ
            · exact hkI1 b
            · simpa [bv, ← map_mul, ← mul_assoc, kInv_mul_k] using hbv false b
      have hbin_cl : ∀ (t : ℕ) (c : ℤ) (w : GenericEnveloping sl2Datum), w ∈ S →
          toGen sl2Datum (cartanBinomial sl2Datum genericV () c t) * w ∈ S := by
        intro t; induction t with
        | zero => intro c w hw; simpa using hw
        | succ t ih =>
          intro c w hw
          simpa only [mul_one] using span_mul_mem sl2Datum hw
            (a := toGen sl2Datum (cartanBinomial sl2Datum genericV () c (t + 1))) (b := 1)
            fun _ ⟨⟨δ, b⟩, h⟩ ↦ by
              rw [← h, mul_one]
              have hbase : toGen sl2Datum (cartanBinomial sl2Datum genericV () (-(b : ℤ)) (t + 1)) *
                  bv (δ, b) ∈ S := by
                have hprod : cartanBinomial sl2Datum genericV () (-(b : ℤ)) (t + 1) *
                    ((if δ then k sl2Datum genericV () else 1) *
                      cartanBinomial sl2Datum genericV () 0 b) =
                    TauCeti.quantumBinomial (qRoot sl2Datum genericV ()) (b + (t + 1)) b •
                      ((if δ then k sl2Datum genericV () else 1) *
                        cartanBinomial sl2Datum genericV () 0 (b + (t + 1))) := by
                  have hcomm : Commute (cartanBinomial sl2Datum genericV () (-(b : ℤ)) (t + 1))
                      (if δ then k sl2Datum genericV () else 1) := by
                    cases δ
                    · exact Commute.one_right _
                    · exact (lusztigCartanForm_commute sl2Datum
                        (Algebra.subset_adjoin (Or.inl (Or.inl ⟨(), rfl⟩)))
                        (Algebra.subset_adjoin (Or.inr ⟨(), -(b : ℤ), t + 1, rfl⟩))).symm
                  rw [← mul_assoc, hcomm.eq, mul_assoc,
                    (commute_cartanBinomial sl2Datum genericV () () _ _ _ _).eq,
                    show -(b : ℤ) = (0 : ℤ) - (b : ℤ) by ring,
                    cartanBinomial_mul_cartanBinomial_shift sl2Datum genericV
                      (quantumFactorial_qRoot_genericV_ne_zero sl2Datum () _), mul_smul_comm]
                dsimp only [bv]
                rw [← map_mul, hprod,
                  ← algebraMap_laurentPowerEnd_quantumBinomial sl2Datum () (b + (t + 1)) b,
                  toGen_algebraMap_smul]
                exact S.smul_mem _ (hbv δ (b + (t + 1)))
              have hshift : ∀ d : ℤ,
                  toGen sl2Datum (cartanBinomial sl2Datum genericV () (-(b : ℤ) + d) (t + 1)) *
                    bv (δ, b) ∈ S := fun d ↦ by
                induction d using Int.induction_on with
                | zero => simpa using hbase
                | succ k ihk =>
                  rw [show -(b : ℤ) + ((k : ℤ) + 1) = (-(b : ℤ) + k) + 1 by ring,
                    cartanBinomial_shift_up sl2Datum genericV
                      (qRoot_genericV_sub_inv_ne_zero sl2Datum ())
                      (quantumFactorial_qRoot_genericV_ne_zero sl2Datum () (t + 1)),
                    map_add, ← zpow_natCast (qRoot sl2Datum genericV ()), toGen_qRoot_zpow_smul,
                    toGen_qRoot_zpow_smul, map_mul, add_mul, smul_mul_assoc, smul_mul_assoc,
                    mul_assoc]
                  exact S.add_mem (S.smul_mem _ ihk)
                    (S.smul_mem _ (hkI_cl _ (ih _ _ (hbv δ b))))
                | pred k ihk =>
                  rw [show -(b : ℤ) + (-(k : ℤ) - 1) = (-(b : ℤ) + -(k : ℤ)) - 1 by ring,
                    cartanBinomial_shift_down sl2Datum genericV
                      (qRoot_genericV_sub_inv_ne_zero sl2Datum ())
                      (quantumFactorial_qRoot_genericV_ne_zero sl2Datum () (t + 1)),
                    map_sub, toGen_qRoot_zpow_smul, toGen_qRoot_zpow_smul, map_mul, sub_mul,
                    smul_mul_assoc, smul_mul_assoc, mul_assoc]
                  exact S.sub_mem (S.smul_mem _ ihk)
                    (S.smul_mem _ (hkI_cl _ (ih _ _ (hbv δ b))))
              simpa [add_sub_cancel] using hshift (c + b)
      have hxS : (x : GenericEnveloping sl2Datum) ∈ S := by
        have hact : ∀ g ∈ ({z | ∃ i, z = toGen sl2Datum (k sl2Datum genericV i)} ∪
            {z | ∃ i, z = toGen sl2Datum (kInv sl2Datum genericV i)} ∪
            {z | ∃ i c t, z = toGen sl2Datum (cartanBinomial sl2Datum genericV i c t)}),
            ∀ w ∈ S, g * w ∈ S := by
          rintro _ ((⟨⟨⟩, rfl⟩ | ⟨⟨⟩, rfl⟩) | ⟨⟨⟩, c, t, rfl⟩) w hw
          · exact hk_cl w hw
          · exact hkI_cl w hw
          · exact hbin_cl t c w hw
        have h1S : (1 : GenericEnveloping sl2Datum) ∈ S := by simpa [bv] using hbv false 0
        simpa only [mul_one] using leftMul_mem_of_adjoin sl2Datum hact x.property h1S
      rcases Finsupp.mem_span_range_iff_exists_finsupp.mp hxS with ⟨c, hc⟩
      exact ⟨c, Subtype.ext (by simpa [Finsupp.sum, bv] using hc)⟩)

/-- Full free $\mathcal{A}$-basis $\{F^{(a)} K^\delta \binom{K; 0}{b}_v E^{(c)}\}$ of
$U_{\mathcal{A}}(\mathfrak{sl}_2)$. -/
def sl2IntegralBasis : Module.Basis (ℕ × Bool × ℕ × ℕ) LaurentRing (lusztigForm sl2Datum) :=
  Module.Basis.mk (v := sl2IntegralBasisElem)
    (linearIndependent_subalgebra sl2IntegralBasisElem_linearIndependent)
    (by
      intro x _
      rcases triangularMul_surjective sl2Datum x with ⟨t, rfl⟩
      refine TensorProduct.inductionOn t (fun ab c ↦ ?_)
        (fun u v hu hv ↦ by rw [map_add]; exact Submodule.add_mem _ hu hv)
      refine TensorProduct.inductionOn ab (fun a b ↦ ?_)
        (fun u v hu hv ↦ by
          rw [TensorProduct.add_tmul, map_add]; exact Submodule.add_mem _ hu hv)
      have ha := Finsupp.mem_span_range_iff_exists_finsupp.mp (sl2IntegralNegBasis.mem_span a)
      have hb := Finsupp.mem_span_range_iff_exists_finsupp.mp (sl2IntegralCartanBasis.mem_span b)
      have hc := Finsupp.mem_span_range_iff_exists_finsupp.mp (sl2IntegralPosBasis.mem_span c)
      rcases ha with ⟨fa, rfl⟩; rcases hb with ⟨fb, rfl⟩; rcases hc with ⟨fc, rfl⟩
      simp only [Finsupp.sum, TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum,
        TensorProduct.tmul_smul, map_smul]
      refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ ?_
      refine Submodule.sum_mem _ fun ⟨δ, j⟩ _ ↦ ?_
      rw [TensorProduct.smul_tmul, TensorProduct.tmul_smul, map_smul]
      refine Submodule.smul_mem _ _ ?_
      rw [TensorProduct.sum_tmul, map_sum]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      rw [TensorProduct.smul_tmul, TensorProduct.tmul_smul, TensorProduct.smul_tmul,
        TensorProduct.tmul_smul, map_smul]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, δ, j, k), Subtype.ext ?_⟩)
      simp [sl2IntegralBasisElem, sl2IntegralNegBasis, sl2IntegralCartanBasis,
        sl2IntegralPosBasis, mul_assoc]; cases δ <;> simp [toGen, mul_assoc])

/-- Exact integral triangular decomposition isomorphism
$U_{\mathcal{A}}^-(\mathfrak{sl}_2) \otimes_{\mathcal{A}} U_{\mathcal{A}}^0(\mathfrak{sl}_2)
\otimes_{\mathcal{A}} U_{\mathcal{A}}^+(\mathfrak{sl}_2) \simeq_{\mathcal{A}}
U_{\mathcal{A}}(\mathfrak{sl}_2)$. -/
def sl2TriangularEquiv :
    lusztigNegForm sl2Datum ⊗[LaurentRing] lusztigCartanForm sl2Datum ⊗[LaurentRing]
      lusztigPosForm sl2Datum ≃ₗ[LaurentRing] lusztigForm sl2Datum :=
  LinearEquiv.ofBijective (triangularMul sl2Datum) <| by
    let bT := (sl2IntegralNegBasis.tensorProduct sl2IntegralCartanBasis).tensorProduct
      sl2IntegralPosBasis
    let eIdx : (ℕ × Bool × ℕ) × ℕ ≃ ℕ × Bool × ℕ × ℕ :=
      { toFun := fun ((a, δ, b), c) ↦ (a, δ, b, c)
        invFun := fun (a, δ, b, c) ↦ ((a, δ, b), c)
        left_inv := fun ((_, _, _), _) ↦ rfl
        right_inv := fun (_, _, _, _) ↦ rfl }
    have heq : triangularMul sl2Datum = (bT.equiv sl2IntegralBasis eIdx).toLinearMap := by
      refine bT.ext fun ⟨⟨a, δ, b⟩, c⟩ ↦ Subtype.ext ?_
      rw [LinearEquiv.coe_toLinearMap, Module.Basis.equiv_apply]
      simp only [bT, Module.Basis.tensorProduct_apply, eIdx, Equiv.coe_fn_mk]
      simp [sl2IntegralBasis, sl2IntegralBasisElem, sl2IntegralNegBasis,
        sl2IntegralCartanBasis, sl2IntegralPosBasis]
      cases δ <;> simp [toGen, mul_assoc]
    rw [heq]; exact (bT.equiv sl2IntegralBasis eIdx).bijective

/-- Underlying element formula for `sl2IntegralBasisElem`. -/
@[simp] theorem sl2IntegralBasisElem_val (a : ℕ) (δ : Bool) (b c : ℕ) :
    ((sl2IntegralBasisElem (a, δ, b, c) : lusztigForm sl2Datum) : GenericEnveloping sl2Datum) =
      (fDiv sl2Datum genericV () a * (if δ then k sl2Datum genericV () else 1) *
        cartanBinomial sl2Datum genericV () 0 b * eDiv sl2Datum genericV () c :
          GenericEnveloping sl2Datum) := by
  rfl

/-- Evaluation of `sl2IntegralBasis` on a basis index. -/
@[simp] theorem sl2IntegralBasis_apply (idx : ℕ × Bool × ℕ × ℕ) :
    sl2IntegralBasis idx = sl2IntegralBasisElem idx := by
  simp [sl2IntegralBasis]

/-- Underlying element formula for `sl2IntegralPosBasis`. -/
@[simp] theorem sl2IntegralPosBasis_apply (c : ℕ) :
    ((sl2IntegralPosBasis c : lusztigPosForm sl2Datum) : GenericEnveloping sl2Datum) =
      (eDiv sl2Datum genericV () c : GenericEnveloping sl2Datum) := by
  simp [sl2IntegralPosBasis, toGen]; rfl

/-- Underlying element formula for `sl2IntegralNegBasis`. -/
@[simp] theorem sl2IntegralNegBasis_apply (a : ℕ) :
    ((sl2IntegralNegBasis a : lusztigNegForm sl2Datum) : GenericEnveloping sl2Datum) =
      (fDiv sl2Datum genericV () a : GenericEnveloping sl2Datum) := by
  simp [sl2IntegralNegBasis, toGen]; rfl

/-- Underlying element formula for `sl2IntegralCartanBasis`. -/
@[simp] theorem sl2IntegralCartanBasis_apply (δ : Bool) (b : ℕ) :
    ((sl2IntegralCartanBasis (δ, b) : lusztigCartanForm sl2Datum) :
        GenericEnveloping sl2Datum) =
      ((if δ then k sl2Datum genericV () else 1) *
        cartanBinomial sl2Datum genericV () 0 b : GenericEnveloping sl2Datum) := by
  simp [sl2IntegralCartanBasis, toGen]; rfl

/-- The underlying linear map of `sl2TriangularEquiv` is `triangularMul sl2Datum`. -/
@[simp] theorem sl2TriangularEquiv_toLinearMap :
    sl2TriangularEquiv.toLinearMap = triangularMul sl2Datum := by rfl

-- Non-vacuity and non-degeneracy witnesses
example : sl2IntegralBasis (1, true, 1, 1) ≠ 0 := sl2IntegralBasis.ne_zero _

example : eDiv sl2Datum genericV () 2 ≠ 0 := fun h ↦ by
  have h1 := sl2IntegralPosBasis.ne_zero 2
  exact h1 (Subtype.ext (by simp [sl2IntegralPosBasis, h]))

end RankOnePBWAndTriangular

end PaperLib.DrinfeldJimbo.Lusztig
