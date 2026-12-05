module

public import PaperLib.Algebra.Semiring.Continuous.Absorptive
public import PaperLib.Order.UpperLower.Antichain
public import Mathlib.Algebra.RingQuot

import Mathlib.Order.WellQuasiOrder

/-!
# Generalized Absorptive Polynomials and Dual-Indeterminate Quotients

Develops the free fully `ω`-continuous absorptive semirings of generalized absorptive polynomials
(`PaperLib.ContinuousSemiring.AbsorptivePolyInf`, i.e. `𝕊∞[X]`) and dual-indeterminate generalized
absorptive polynomials (`PaperLib.ContinuousSemiring.AbsorptivePolyInfDual`, i.e. `𝕊∞[X, X̄]`),
including downward-closed antichain normal forms, Dickson finiteness, chain positivity, and
universal `ω`-co-continuous evaluation homomorphisms. All proofs use only standard Lean axioms.

## Main definitions

* `PaperLib.ContinuousSemiring.ExpMonomial`, `PaperLib.ContinuousSemiring.AbsorptivePolyInf`,
  `PaperLib.ContinuousSemiring.AbsorptivePolyInf.monomial`,
  `PaperLib.ContinuousSemiring.AbsorptivePolyInf.singleExp`,
  `PaperLib.ContinuousSemiring.AbsorptivePolyInf.var`,
  `PaperLib.ContinuousSemiring.AbsorptivePolyInf.supportAntichain`,
  `PaperLib.ContinuousSemiring.AbsorptivePolyInf.antichainOrderIso`: downward-closed `ℕ∞`-exponent
  monomials, generalized absorptive polynomials, and antichain normal forms.
* `PaperLib.ContinuousSemiring.AbsorptivePolyInf.evalMonomial`,
  `PaperLib.ContinuousSemiring.AbsorptivePolyInf.eval`: universal evaluation homomorphism on
  `𝕊∞[X]`.
* `PaperLib.ContinuousSemiring.IsComplementFree`, `PaperLib.ContinuousSemiring.CFExpMonomial`,
  `PaperLib.ContinuousSemiring.ComplementFreePoly`, `PaperLib.ContinuousSemiring.dualRel`,
  `PaperLib.ContinuousSemiring.AbsorptivePolyInfDual`,
  `PaperLib.ContinuousSemiring.AbsorptivePolyInfDual.ringEquivComplementFree`,
  `PaperLib.ContinuousSemiring.AbsorptivePolyInfDual.liftEval`: complement-free normal forms,
  dual-indeterminate quotient semiring `𝕊∞[X, X̄]`, and lifted evaluation homomorphism.

## Main results

* `PaperLib.ContinuousSemiring.AbsorptivePolyInf.finite_antichain`,
  `PaperLib.ContinuousSemiring.AbsorptivePolyInf.eq_sum_supportAntichain`,
  `PaperLib.ContinuousSemiring.AbsorptivePolyInf.ascending_chain_stabilizes`,
  `PaperLib.ContinuousSemiring.AbsorptivePolyInf.instFullyOmegaContinuousSemiring`,
  `PaperLib.ContinuousSemiring.AbsorptivePolyInf.enatPow_var`: Dickson finiteness, antichain normal
  forms, ascending-chain stabilization, and full `ω`-continuity of `𝕊∞[X]`.
* `PaperLib.ContinuousSemiring.AbsorptivePolyInf.eval_isOmegaContinuousHom`,
  `PaperLib.ContinuousSemiring.AbsorptivePolyInf.eval_isOmegaCoContinuous`,
  `PaperLib.ContinuousSemiring.AbsorptivePolyInf.eval_unique`,
  `PaperLib.ContinuousSemiring.absorptivePolyInf_isChainPositive`: universal property and chain
  positivity of `𝕊∞[X]`.
* `PaperLib.ContinuousSemiring.ComplementFreePoly.instFullyOmegaContinuousSemiring`,
  `PaperLib.ContinuousSemiring.ComplementFreePoly.isChainPositive`,
  `PaperLib.ContinuousSemiring.AbsorptivePolyInfDual.instFullyOmegaContinuousSemiring`,
  `PaperLib.ContinuousSemiring.AbsorptivePolyInfDual.mk_isOmegaCoContinuousHom`,
  `PaperLib.ContinuousSemiring.AbsorptivePolyInfDual.liftEval_isOmegaContinuousHom`,
  `PaperLib.ContinuousSemiring.AbsorptivePolyInfDual.liftEval_isOmegaCoContinuous`,
  `PaperLib.ContinuousSemiring.AbsorptivePolyInfDual.liftEval_unique`,
  `PaperLib.ContinuousSemiring.absorptivePolyInfDual_isChainPositive`: complement-free isomorphism,
  universal property, and chain positivity of `𝕊∞[X, X̄]`.

## References

* A. K. Salomaa and M. Soittola, *Automata-Theoretic Aspects of Formal Power Series*,
  Springer-Verlag, New York, 1978, DOI `10.1007/978-1-4612-6264-0`.
* E. Grädel, N. Lücking, and M. Naaf, *Semiring Provenance for Büchi Games: Strategy Analysis with
  Absorptive Polynomials*, EPTCS 346, 2021, pp. 67–82, DOI `10.4204/eptcs.346.5`.
* M. Naaf, *Computing Least and Greatest Fixed Points in Absorptive Semirings*, LNCS 12989,
  Springer, 2021, pp. 344–361, DOI `10.1007/978-3-030-88701-8_21`.
-/

public section

namespace PaperLib.ContinuousSemiring

/-! ### Generalized Absorptive Polynomials `AbsorptivePolyInf X` (`𝕊∞[X]`) -/

/-- Exponent vectors `X → ℕ∞` under the dual absorption order `m₁ ≼ m₂ ↔ ∀ x, m₂ x ≤ m₁ x`. -/
abbrev ExpMonomial (X : Type*) := (X → ℕ∞)ᵒᵈ

/-- Generalized absorptive polynomials `𝕊∞[X]`, represented canonically as downward-closed subsets
of `ExpMonomial X = (X → ℕ∞)ᵒᵈ`. -/
@[ext]
structure AbsorptivePolyInf (X : Type*) where
  /-- Underlying lower set in `(X → ℕ∞)ᵒᵈ`. -/
  lowerSet : LowerSet (ExpMonomial X)

namespace AbsorptivePolyInf
section Basic
variable {X : Type*}
theorem ext_mem {a b : AbsorptivePolyInf X}
    (h : ∀ m : ExpMonomial X, m ∈ a.lowerSet ↔ m ∈ b.lowerSet) : a = b :=
  AbsorptivePolyInf.ext (SetLike.ext h)

/-- Underlying equivalence between `AbsorptivePolyInf X` and `LowerSet (ExpMonomial X)`. -/
@[expose] def lowerSetEquiv : AbsorptivePolyInf X ≃ LowerSet (ExpMonomial X) :=
  ⟨AbsorptivePolyInf.lowerSet, AbsorptivePolyInf.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Completely distributive lattice structure on `AbsorptivePolyInf X` lifted from `LowerSet`. -/
instance instCompletelyDistribLattice : CompletelyDistribLattice (AbsorptivePolyInf X) :=
  lowerSetEquiv.completelyDistribLattice

@[simp, grind =] theorem le_iff {a b : AbsorptivePolyInf X} : a ≤ b ↔ a.lowerSet ≤ b.lowerSet :=
  Iff.rfl

/-- Order isomorphism between `AbsorptivePolyInf X` and `LowerSet (ExpMonomial X)`. -/
@[expose] def lowerSetOrderIso : AbsorptivePolyInf X ≃o LowerSet (ExpMonomial X) :=
  ⟨lowerSetEquiv, Iff.rfl⟩

instance instZero : Zero (AbsorptivePolyInf X) := ⟨⊥⟩

instance instOne : One (AbsorptivePolyInf X) := ⟨⊤⟩

instance instAdd : Add (AbsorptivePolyInf X) := ⟨(· ⊔ ·)⟩

instance instMul : Mul (AbsorptivePolyInf X) :=
  ⟨fun a b ↦ ⟨⟨{m | ∃ m₁ ∈ a.lowerSet, ∃ m₂ ∈ b.lowerSet,
      OrderDual.ofDual m₁ + OrderDual.ofDual m₂ ≤ OrderDual.ofDual m},
    fun _ _ hmm' ⟨m₁, hm₁, m₂, hm₂, hle⟩ ↦ ⟨m₁, hm₁, m₂, hm₂, hle.trans hmm'⟩⟩⟩⟩

@[simp, grind =] theorem zero_lowerSet : (0 : AbsorptivePolyInf X).lowerSet = ⊥ := rfl

@[simp, grind =] theorem one_lowerSet : (1 : AbsorptivePolyInf X).lowerSet = ⊤ := rfl

@[simp, grind =] theorem add_lowerSet (a b : AbsorptivePolyInf X) :
    (a + b).lowerSet = a.lowerSet ⊔ b.lowerSet := rfl

@[simp, grind =] theorem sup_eq_add (a b : AbsorptivePolyInf X) : a ⊔ b = a + b := rfl

@[simp, grind =] theorem bot_eq_zero : (⊥ : AbsorptivePolyInf X) = 0 := rfl

@[simp, grind =] theorem top_eq_one : (⊤ : AbsorptivePolyInf X) = 1 := rfl

@[grind =] theorem mem_mul_iff {a b : AbsorptivePolyInf X} {m : ExpMonomial X} :
    m ∈ (a * b).lowerSet ↔ ∃ m₁ ∈ a.lowerSet, ∃ m₂ ∈ b.lowerSet,
      OrderDual.ofDual m₁ + OrderDual.ofDual m₂ ≤ OrderDual.ofDual m := Iff.rfl

theorem mem_mul_iff_exists_eq {a b : AbsorptivePolyInf X} {m : ExpMonomial X} :
    m ∈ (a * b).lowerSet ↔ ∃ m₁ ∈ a.lowerSet, ∃ m₂ ∈ b.lowerSet,
      OrderDual.ofDual m₁ + OrderDual.ofDual m₂ = OrderDual.ofDual m := by
  refine ⟨fun ⟨m₁, hm₁, m₂, hm₂, hle⟩ ↦ ?_, fun ⟨m₁, hm₁, m₂, hm₂, h⟩ ↦ ⟨m₁, hm₁, m₂, hm₂, h.le⟩⟩
  obtain ⟨d, hd⟩ := le_iff_exists_add.mp hle
  exact ⟨OrderDual.toDual (OrderDual.ofDual m₁ + d),
    a.lowerSet.lower (le_self_add : OrderDual.ofDual m₁ ≤ OrderDual.ofDual m₁ + d) hm₁,
    m₂, hm₂, by rw [OrderDual.ofDual_toDual, add_right_comm, ← hd]⟩

@[grind =] theorem mem_iSup_iff {ι : Type*} {f : ι → AbsorptivePolyInf X}
    {m : ExpMonomial X} : m ∈ (⨆ i, f i).lowerSet ↔ ∃ i, m ∈ (f i).lowerSet := by
  change m ∈ lowerSetOrderIso (⨆ i, f i) ↔ _
  rw [map_iSup lowerSetOrderIso f, LowerSet.mem_iSup_iff]; rfl

@[grind =] theorem mem_iInf_iff {ι : Type*} {f : ι → AbsorptivePolyInf X}
    {m : ExpMonomial X} : m ∈ (⨅ i, f i).lowerSet ↔ ∀ i, m ∈ (f i).lowerSet := by
  change m ∈ lowerSetOrderIso (⨅ i, f i) ↔ _
  rw [map_iInf lowerSetOrderIso f, LowerSet.mem_iInf_iff]; rfl

/-- Commutative semiring structure on `AbsorptivePolyInf X`. -/
instance instCommSemiring : CommSemiring (AbsorptivePolyInf X) where
  add_assoc := sup_assoc; zero_add := bot_sup_eq; add_zero := sup_bot_eq
  nsmul := nsmulRec; add_comm := sup_comm
  left_distrib a b c := ext_mem fun _ ↦ by
    simp only [mem_mul_iff, add_lowerSet, LowerSet.mem_sup_iff]; grind
  right_distrib a b c := ext_mem fun _ ↦ by
    simp only [mem_mul_iff, add_lowerSet, LowerSet.mem_sup_iff]; grind
  zero_mul _ := ext_mem fun _ ↦ by simp [mem_mul_iff]
  mul_zero _ := ext_mem fun _ ↦ by simp [mem_mul_iff]
  mul_assoc a b c := ext_mem fun _ ↦ by
    simp only [mem_mul_iff]
    refine ⟨fun ⟨_, ⟨m₁, hm₁, m₂, hm₂, hu⟩, m₃, hm₃, hm⟩ ↦
      ⟨m₁, hm₁, OrderDual.toDual (OrderDual.ofDual m₂ + OrderDual.ofDual m₃),
        ⟨m₂, hm₂, m₃, hm₃, le_rfl⟩,
        by simpa only [OrderDual.ofDual_toDual, ← add_assoc] using (add_le_add hu le_rfl).trans hm⟩,
      fun ⟨m₁, hm₁, _, ⟨m₂, hm₂, m₃, hm₃, hu⟩, hm⟩ ↦
      ⟨OrderDual.toDual (OrderDual.ofDual m₁ + OrderDual.ofDual m₂),
        ⟨m₁, hm₁, m₂, hm₂, le_rfl⟩, m₃, hm₃,
        by simpa only [OrderDual.ofDual_toDual, add_assoc] using (add_le_add le_rfl hu).trans hm⟩⟩
  one_mul a := ext_mem fun m ↦ by
    simp only [mem_mul_iff, one_lowerSet, LowerSet.mem_top, true_and]
    exact ⟨fun ⟨m₁, m₂, hm₂, hle⟩ ↦ a.lowerSet.lower
      ((le_add_of_nonneg_left (zero_le (a := OrderDual.ofDual m₁))).trans hle) hm₂,
      fun hm ↦ ⟨OrderDual.toDual 0, m, hm, by simp⟩⟩
  mul_one a := ext_mem fun m ↦ by
    simp only [mem_mul_iff, one_lowerSet, LowerSet.mem_top, true_and]
    exact ⟨fun ⟨m₁, hm₁, m₂, hle⟩ ↦ a.lowerSet.lower
      ((le_self_add (a := OrderDual.ofDual m₁) (b := OrderDual.ofDual m₂)).trans hle) hm₁,
      fun hm ↦ ⟨m, hm, OrderDual.toDual 0, by simp⟩⟩
  mul_comm a b := ext_mem fun _ ↦ by
    simp only [mem_mul_iff]
    exact ⟨fun ⟨m₁, hm₁, m₂, hm₂, hle⟩ ↦ ⟨m₂, hm₂, m₁, hm₁, by rwa [add_comm]⟩,
      fun ⟨m₂, hm₂, m₁, hm₁, hle⟩ ↦ ⟨m₁, hm₁, m₂, hm₂, by rwa [add_comm]⟩⟩

/-- `AbsorptivePolyInf X` is an absorptive semiring. -/
instance instIsAbsorptive : ProvenanceSemiring.IsAbsorptive (AbsorptivePolyInf X) :=
  isAbsorptive_of_one_add fun a ↦ top_sup_eq a

@[simp, grind =] theorem natLe_iff_le {a b : AbsorptivePolyInf X} : natLe a b ↔ a ≤ b := by
  rw [natLe_iff_add_eq_absorptive, ← sup_eq_add, sup_eq_right]

@[grind =] theorem mem_finset_sum_iff {ι : Type*} {s : Finset ι}
    {f : ι → AbsorptivePolyInf X} {m : ExpMonomial X} :
    m ∈ (∑ i ∈ s, f i).lowerSet ↔ ∃ i ∈ s, m ∈ (f i).lowerSet := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, add_lowerSet, LowerSet.mem_sup_iff, ih]; simp

/-- Principal generalized absorptive monomial `x^m` corresponding to `m : X → ℕ∞`. -/
@[expose] def monomial (m : X → ℕ∞) : AbsorptivePolyInf X := ⟨LowerSet.Iic (OrderDual.toDual m)⟩

theorem monomial_def (m : X → ℕ∞) : monomial m = ⟨LowerSet.Iic (OrderDual.toDual m)⟩ := rfl

@[simp, grind =] theorem mem_monomial_iff {m : X → ℕ∞} {k : ExpMonomial X} :
    k ∈ (monomial m).lowerSet ↔ m ≤ OrderDual.ofDual k := Iff.rfl

@[simp] theorem monomial_zero : monomial (0 : X → ℕ∞) = 1 := ext_mem fun _ ↦ by simp [zero_le]

theorem monomial_add (m₁ m₂ : X → ℕ∞) : monomial (m₁ + m₂) = monomial m₁ * monomial m₂ :=
  ext_mem fun _ ↦ by
    simp only [mem_monomial_iff, mem_mul_iff]
    exact ⟨fun h ↦ ⟨OrderDual.toDual m₁, le_rfl, OrderDual.toDual m₂, le_rfl, h⟩,
      fun ⟨_, h₁, _, h₂, h⟩ ↦ (add_le_add h₁ h₂).trans h⟩

theorem monomial_le_monomial_iff {m₁ m₂ : X → ℕ∞} :
    monomial m₁ ≤ monomial m₂ ↔ ∀ x : X, m₂ x ≤ m₁ x :=
  ⟨fun h x ↦ mem_monomial_iff.mp (h (mem_monomial_iff.mpr le_rfl)) x,
    fun h _ hk ↦ mem_monomial_iff.mpr (le_trans h (mem_monomial_iff.mp hk))⟩

/-- Single-coordinate exponent vector placing `e : ℕ∞` at `x : X` and `0` elsewhere. -/
@[expose] noncomputable def singleExp (x : X) (e : ℕ∞) : X → ℕ∞ :=
  fun y ↦ by classical exact if y = x then e else 0

theorem singleExp_def (x : X) (e : ℕ∞) :
    singleExp x e = fun y ↦ by classical exact if y = x then e else 0 := rfl

@[simp] theorem singleExp_self (x : X) (e : ℕ∞) : singleExp x e x = e := by
  classical simp [singleExp]

@[simp] theorem singleExp_of_ne {x y : X} (h : y ≠ x) (e : ℕ∞) : singleExp x e y = 0 := by
  classical simp [singleExp, h]

@[simp] theorem singleExp_zero (x : X) : singleExp x 0 = 0 := by
  ext y; classical by_cases h : y = x <;> simp [singleExp, h]

theorem singleExp_add (x : X) (e₁ e₂ : ℕ∞) :
    singleExp x (e₁ + e₂) = singleExp x e₁ + singleExp x e₂ := by
  ext y; classical by_cases h : y = x <;> simp [singleExp, h]

/-- Canonical indeterminate `var x` in `AbsorptivePolyInf X`. -/
@[expose] noncomputable def var (x : X) : AbsorptivePolyInf X := monomial (singleExp x 1)

theorem var_def (x : X) : var x = monomial (singleExp x 1) := rfl

theorem var_pow (x : X) (n : ℕ) : var x ^ n = monomial (singleExp x n) := by
  induction n with
  | zero => simp [pow_zero]
  | succ n ih => rw [pow_succ, ih, var_def, ← monomial_add, ← singleExp_add, Nat.cast_succ]

theorem mul_iSup (c : AbsorptivePolyInf X) (f : ℕ → AbsorptivePolyInf X) :
    c * (⨆ n : ℕ, f n) = ⨆ n : ℕ, c * f n := ext_mem fun _ ↦ by
  simp only [mem_mul_iff, mem_iSup_iff]; grind

theorem add_iInf (c : AbsorptivePolyInf X) (f : ℕ → AbsorptivePolyInf X) :
    c + (⨅ n : ℕ, f n) = ⨅ n : ℕ, (c + f n) := ext_mem fun m ↦ by
  simp only [add_lowerSet, LowerSet.mem_sup_iff, mem_iInf_iff]
  by_cases hm : m ∈ c.lowerSet <;> simp [hm]
end Basic

/-! #### Dickson Finiteness, Antichain Normal Form, and Full `ω`-Continuity -/

private lemma enat_add_iSup_le {a m : ℕ∞} {u : ℕ → ℕ∞} (h : ∀ n : ℕ, a + u n ≤ m) :
    a + ⨆ n : ℕ, u n ≤ m := by
  cases m with
  | top => exact le_top
  | coe M => cases a with
    | top => have h0 := h 0; simp at h0
    | coe A =>
      have hAM : A ≤ M := Nat.cast_le.mp (le_self_add.trans (h 0))
      have hu : ⨆ n : ℕ, u n ≤ ((M - A : ℕ) : ℕ∞) := iSup_le fun n ↦ by
        have hn := h n
        cases hun : u n with
        | top => rw [hun] at hn; simp at hn
        | coe U => rw [hun, ← Nat.cast_add, Nat.cast_le] at hn; exact Nat.cast_le.mpr (by omega)
      calc (A : ℕ∞) + ⨆ n : ℕ, u n ≤ (A : ℕ∞) + ((M - A : ℕ) : ℕ∞) := add_le_add le_rfl hu
        _ = (M : ℕ∞) := by rw [← Nat.cast_add]; congr 1; omega

section FiniteVar
variable {X : Type*} [Finite X]

/-- By Dickson's lemma, every antichain in `ExpMonomial X` is finite when `X` is finite. -/
theorem finite_antichain (A : Order.Antichain (ExpMonomial X)) :
    (A : Set (ExpMonomial X)).Finite := by
  have hanti : IsAntichain (· ≤ ·) (OrderDual.ofDual '' (A : Set (ExpMonomial X))) := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne hle
    exact A.isAntichain hb ha (fun h ↦ hne (congrArg OrderDual.ofDual h.symm)) hle
  exact (WellQuasiOrderedLE.finite_of_isAntichain hanti).of_finite_image
    fun _ _ _ _ h ↦ OrderDual.ofDual.injective h

/-- Under `[Finite X]`, `ExpMonomial X` satisfies the ascending chain condition. -/
theorem instWellFoundedGTExpMonomial : WellFoundedGT (ExpMonomial X) := by
  have _ : WellFoundedLT (X → ℕ∞) := WellQuasiOrderedLE.to_wellFoundedLT; infer_instance

scoped[PaperLib.ContinuousSemiring] attribute [instance]
  PaperLib.ContinuousSemiring.AbsorptivePolyInf.instWellFoundedGTExpMonomial

/-- Order isomorphism `Order.Antichain (ExpMonomial X) ≃o AbsorptivePolyInf X` for finite `X`. -/
@[expose] noncomputable def antichainOrderIso :
    Order.Antichain (ExpMonomial X) ≃o AbsorptivePolyInf X :=
  Order.Antichain.lowerClosureOrderIso.trans lowerSetOrderIso.symm

/-- Finite antichain of minimal exponents (maximal elements of `D.lowerSet`) generating `D`. -/
@[expose] noncomputable def supportAntichain (D : AbsorptivePolyInf X) : Finset (X → ℕ∞) :=
  let _ := Classical.decEq (X → ℕ∞)
  (finite_antichain D.lowerSet.maximalAntichain).toFinset.image OrderDual.ofDual

theorem mem_supportAntichain_iff {D : AbsorptivePolyInf X} {m : X → ℕ∞} :
    m ∈ D.supportAntichain ↔ OrderDual.toDual m ∈ D.lowerSet.maximalAntichain := by
  classical
  simp only [supportAntichain, Finset.mem_image, Set.Finite.mem_toFinset, SetLike.mem_coe]
  exact ⟨fun ⟨_, hk, hkm⟩ ↦ hkm ▸ hk, fun hm ↦ ⟨OrderDual.toDual m, hm, rfl⟩⟩

theorem isAntichain_supportAntichain (D : AbsorptivePolyInf X) :
    IsAntichain (fun m₁ m₂ : X → ℕ∞ ↦ m₂ ≤ m₁) (D.supportAntichain : Set (X → ℕ∞)) := by
  intro m₁ hm₁ m₂ hm₂ hne hle; rw [Finset.mem_coe, mem_supportAntichain_iff] at hm₁ hm₂
  exact D.lowerSet.maximalAntichain.isAntichain hm₁ hm₂
    (fun h ↦ hne (OrderDual.toDual.injective h)) hle

theorem eq_sum_supportAntichain (D : AbsorptivePolyInf X) :
    D = ∑ m ∈ D.supportAntichain, monomial m := ext_mem fun _ ↦ by
  rw [mem_finset_sum_iff]
  refine ⟨fun hk ↦ ?_, fun ⟨_, hm, hmk⟩ ↦
    D.lowerSet.lower hmk (mem_supportAntichain_iff.mp hm).prop⟩
  rw [← LowerSet.lowerClosure_maximalAntichain D.lowerSet] at hk; obtain ⟨a, ha, hka⟩ := hk
  exact ⟨OrderDual.ofDual a, mem_supportAntichain_iff.mpr ha, hka⟩

/-- Every ascending `ω`-chain in `AbsorptivePolyInf X` stabilizes when `X` is finite. -/
theorem ascending_chain_stabilizes {f : ℕ → AbsorptivePolyInf X} (hf : Monotone f) :
    ∃ N : ℕ, ∀ n ≥ N, f n = f N := by
  by_contra hnot; push Not at hnot
  have hstep : ∀ n : ℕ, ∃ m > n, f n ≠ f m := fun n ↦ by
    obtain ⟨m, hmn, hne⟩ := hnot n
    exact ⟨m, lt_of_le_of_ne hmn (fun h ↦ hne (h ▸ rfl)), hne.symm⟩
  let k : ℕ → ℕ := Nat.rec 0 (fun _ prev ↦ (hstep prev).choose)
  have hk_lt : ∀ n, k n < k (n + 1) := fun n ↦ (hstep (k n)).choose_spec.1
  have hex : ∀ n, ∃ x : X → ℕ∞,
      OrderDual.toDual x ∈ (f (k (n + 1))).lowerSet ∧ OrderDual.toDual x ∉ (f (k n)).lowerSet := by
    intro n; by_contra hall; push Not at hall
    exact (hstep (k n)).choose_spec.2 (AbsorptivePolyInf.ext (le_antisymm (hf (hk_lt n).le)
      fun m hm ↦ hall (OrderDual.ofDual m) hm))
  obtain ⟨i, j, hij, hxij⟩ := wellQuasiOrdered_le (fun n ↦ (hex n).choose)
  exact (hex j).choose_spec.2 ((f (k j)).lowerSet.lower hxij
    (hf ((monotone_nat_of_le_succ fun n ↦ (hk_lt n).le) (Nat.succ_le_of_lt hij))
      (hex i).choose_spec.1))

theorem mul_iInf (c : AbsorptivePolyInf X) {f : ℕ → AbsorptivePolyInf X} (hf : Antitone f) :
    c * (⨅ n : ℕ, f n) = ⨅ n : ℕ, (c * f n) := by
  refine le_antisymm (le_iInf fun n ↦ natLe_iff_le.mp (natLe.mul_left c (natLe_iff_le.mpr
    (iInf_le f n)))) (le_iff.mpr fun m hm ↦ ?_)
  rw [SetLike.mem_coe, mem_iInf_iff] at hm
  have hall : ∀ n : ℕ, ∃ a ∈ c.supportAntichain,
      ∃ b ∈ (f n).lowerSet, a + OrderDual.ofDual b ≤ OrderDual.ofDual m := fun n ↦ by
    have hmn := hm n; rw [eq_sum_supportAntichain c, Finset.sum_mul, mem_finset_sum_iff] at hmn
    obtain ⟨a, ha, ha'⟩ := hmn; rw [mem_mul_iff] at ha'
    obtain ⟨_, hm₁, b, hb, hle⟩ := ha'; exact ⟨a, ha, b, hb, (add_le_add hm₁ le_rfl).trans hle⟩
  have hex_a : ∃ a ∈ c.supportAntichain,
      ∀ n : ℕ, ∃ b ∈ (f n).lowerSet, a + OrderDual.ofDual b ≤ OrderDual.ofDual m := by
    classical
    by_contra hnot; push Not at hnot
    let g : (X → ℕ∞) → ℕ := fun a ↦ if ha : a ∈ c.supportAntichain then (hnot a ha).choose else 0
    obtain ⟨a, ha, b, hb, hle⟩ := hall (∑ a ∈ c.supportAntichain, g a)
    have hleN : (hnot a ha).choose ≤ ∑ a ∈ c.supportAntichain, g a := by
      simpa only [g, ha, ↓reduceDIte] using
        Finset.single_le_sum (f := g) (fun _ _ ↦ Nat.zero_le _) ha
    exact (hnot a ha).choose_spec b (hf hleN hb) hle
  obtain ⟨a, ha, hbn⟩ := hex_a
  refine ⟨OrderDual.toDual a, (mem_supportAntichain_iff.mp ha).prop,
    OrderDual.toDual (fun x ↦ ⨆ n : ℕ, OrderDual.ofDual (hbn n).choose x),
    mem_iInf_iff.mpr fun n ↦ (f n).lowerSet.lower (fun x ↦ le_iSup
      (fun k ↦ OrderDual.ofDual (hbn k).choose x) n) (hbn n).choose_spec.1,
    fun x ↦ enat_add_iSup_le fun n ↦ (hbn n).choose_spec.2 x⟩

/-- For finite `X`, `AbsorptivePolyInf X` is a fully `ω`-continuous absorptive semiring. -/
noncomputable instance instFullyOmegaContinuousSemiring :
    FullyOmegaContinuousSemiring (AbsorptivePolyInf X) :=
  FullyOmegaContinuousSemiring.ofCompleteLattice rfl (fun _ _ ↦ rfl) mul_iSup
    (fun c {_} _ ↦ add_iInf c _) (fun c {_} hf ↦ mul_iInf c hf)

@[simp, grind =] theorem omegaSup_eq_iSup (f : ℕ → AbsorptivePolyInf X) :
    OmegaContinuousSemiring.omegaSup f = iSup f := rfl

@[simp, grind =] theorem omegaInf_eq_iInf (f : ℕ → AbsorptivePolyInf X) :
    FullyOmegaContinuousSemiring.omegaInf f = iInf f := rfl

theorem infPow_var (x : X) : infPow (var x) = monomial (singleExp x ⊤) := ext_mem fun k ↦ by
  rw [infPow_def, omegaInf_eq_iInf, mem_iInf_iff, mem_monomial_iff]
  simp_rw [var_pow, mem_monomial_iff]
  refine ⟨fun hall y ↦ ?_, fun htop n y ↦ ?_⟩
  · classical by_cases hy : y = x
    · subst hy; simp only [singleExp_self, top_le_iff]
      exact top_unique (ENat.iSup_natCast ▸ iSup_le fun n ↦ by simpa using hall n y)
    · simp [singleExp_of_ne hy]
  · classical by_cases hy : y = x
    · subst hy; simp only [singleExp_self]
      rw [(top_unique (by simpa using htop y) : OrderDual.ofDual k y = ⊤)]; exact le_top
    · simp [singleExp_of_ne hy]

theorem enatPow_var (x : X) (e : ℕ∞) : enatPow (var x) e = monomial (singleExp x e) := by
  cases e with | top => exact infPow_var x | coe n => exact var_pow x n

/-- Every semiring homomorphism out of `AbsorptivePolyInf X` (`[Finite X]`) is `ω`-continuous. -/
theorem isOmegaContinuousHom_of_ringHom {K : Type*} [CommSemiring K] [OmegaContinuousSemiring K]
    (φ : AbsorptivePolyInf X →+* K) : IsOmegaContinuousHom φ := fun c hc ↦ by
  obtain ⟨N, hN⟩ :=
    ascending_chain_stabilizes (monotone_nat_of_le_succ fun n ↦ natLe_iff_le.mp (hc n))
  rw [omegaSup_eq_of_eventually_eq hc ⟨N, hN⟩]
  exact (omegaSup_eq_of_eventually_eq (PaperLib.RingHom.natMonotone_comp φ hc)
    ⟨N, fun n hn ↦ congrArg φ (hN n hn)⟩).symm
end FiniteVar

theorem prod_enatPow_var {X : Type*} [Fintype X] (m : X → ℕ∞) :
    ∏ x : X, enatPow (var x) (m x) = monomial m := by
  have hsum : ∀ s : Finset X,
      ∏ x ∈ s, enatPow (var x) (m x) = monomial (∑ x ∈ s, singleExp x (m x)) := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert x s hx ih =>
      rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, enatPow_var, monomial_add]
  rw [hsum Finset.univ]; congr 1; ext y; rw [Finset.sum_apply, Finset.sum_eq_single y]
  · simp
  · intro x _ hxy; simp [singleExp_of_ne (Ne.symm hxy)]
  · intro hy; exact (hy (Finset.mem_univ y)).elim

/-! #### Universal Evaluation Homomorphism on `AbsorptivePolyInf X` -/

/-- Evaluation of a single `ℕ∞`-exponent monomial `m : X → ℕ∞` at `α : X → K`. -/
@[expose] noncomputable def evalMonomial {X K : Type*} [Finite X] [CommSemiring K]
    [FullyOmegaContinuousSemiring K] (α : X → K) (m : X → ℕ∞) : K :=
  let _ : Fintype X := Fintype.ofFinite X; ∏ x : X, enatPow (α x) (m x)

theorem evalMonomial_eq_prod {X K : Type*} [Fintype X] [CommSemiring K]
    [FullyOmegaContinuousSemiring K] (α : X → K) (m : X → ℕ∞) :
    evalMonomial α m = ∏ x : X, enatPow (α x) (m x) := by
  unfold evalMonomial; exact Finset.prod_congr (by ext x; simp) fun _ _ ↦ rfl

theorem evalMonomial_zero {X K : Type*} [Finite X] [CommSemiring K]
    [FullyOmegaContinuousSemiring K] (α : X → K) : evalMonomial α 0 = 1 := by
  let _ : Fintype X := Fintype.ofFinite X; rw [evalMonomial_eq_prod]; simp

theorem evalMonomial_singleExp {X K : Type*} [Finite X] [CommSemiring K]
    [FullyOmegaContinuousSemiring K] (α : X → K) (x : X) (e : ℕ∞) :
    evalMonomial α (singleExp x e) = enatPow (α x) e := by
  let _ : Fintype X := Fintype.ofFinite X; rw [evalMonomial_eq_prod, Finset.prod_eq_single x]
  · simp
  · intro y _ hyx; simp [singleExp_of_ne hyx]
  · intro hx; exact (hx (Finset.mem_univ x)).elim

private lemma enatPow_clip_omegaInf {K : Type*} [CommSemiring K] [FullyOmegaContinuousSemiring K]
    [ProvenanceSemiring.IsAbsorptive K] (a : K) (e : ℕ∞) :
    FullyOmegaContinuousSemiring.omegaInf (fun k : ℕ ↦ enatPow a (min e k)) = enatPow a e := by
  cases e with
  | top => simp [infPow_def]
  | coe r =>
    refine omegaInf_eq_of_eventually_eq
      (fun k ↦ enatPow_antitone a (min_le_min_left _ (Nat.cast_le.mpr (Nat.le_succ k))))
      ⟨r, fun k hk ↦ by rw [min_eq_left (Nat.cast_le.mpr hk)]⟩

private lemma descending_finite_set_stabilizes {α : Type*} {S : Set α} (hS : S.Finite)
    {C : ℕ → Set α} (hsub : ∀ n, C n ⊆ S) (hanti : Antitone C) :
    ∃ N : ℕ, ∀ n ≥ N, C n = C N := by
  classical
  have hfin : ∀ n, (C n).Finite := fun n ↦ hS.subset (hsub n)
  let cs : ℕ → ℕ := fun n ↦ (hfin n).toFinset.card
  obtain ⟨N, hN⟩ := WellFounded.min_mem Nat.lt_wfRel.wf (Set.range cs) ⟨cs 0, 0, rfl⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  have hle : cs n ≤ cs N := Finset.card_le_card fun x hx ↦
    (Set.Finite.mem_toFinset _).mpr (hanti hn ((Set.Finite.mem_toFinset _).mp hx))
  have hge : cs N ≤ cs n := hN ▸ le_of_not_gt
    (WellFounded.not_lt_min Nat.lt_wfRel.wf (Set.range cs) (hx := ⟨n, rfl⟩))
  have heq := Finset.eq_of_subset_of_card_le (fun x hx ↦
    (Set.Finite.mem_toFinset _).mpr (hanti hn ((Set.Finite.mem_toFinset _).mp hx)))
    (le_of_eq (le_antisymm hle hge).symm)
  ext x; rw [← Set.Finite.mem_toFinset (hfin n), ← Set.Finite.mem_toFinset (hfin N), heq]

section EvalAbsorptive
variable {X K : Type*} [Finite X] [CommSemiring K] [FullyOmegaContinuousSemiring K]
  [ProvenanceSemiring.IsAbsorptive K]

theorem evalMonomial_add (α : X → K) (m₁ m₂ : X → ℕ∞) :
    evalMonomial α (m₁ + m₂) = evalMonomial α m₁ * evalMonomial α m₂ := by
  let _ : Fintype X := Fintype.ofFinite X
  simp_rw [evalMonomial_eq_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun x _ ↦ enatPow_add (α x) (m₁ x) (m₂ x)

theorem evalMonomial_antitone (α : X → K) {m₁ m₂ : X → ℕ∞} (h : m₁ ≤ m₂) :
    natLe (evalMonomial α m₂) (evalMonomial α m₁) := by
  let _ : Fintype X := Fintype.ofFinite X; simp_rw [evalMonomial_eq_prod]
  suffices ∀ s : Finset X, natLe (∏ x ∈ s, enatPow (α x) (m₂ x)) (∏ x ∈ s, enatPow (α x) (m₁ x))
    from this Finset.univ
  intro s; classical
  induction s using Finset.induction_on with
  | empty => simp [natLe_refl]
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    exact (enatPow_antitone (α x) (h x)).mul ih

private lemma eval_sum_eq_of_eq_sum (α : X → K) {D : AbsorptivePolyInf X} {s : Finset (X → ℕ∞)}
    (hD : D = ∑ m ∈ s, monomial m) :
    ∑ m ∈ D.supportAntichain, evalMonomial α m = ∑ m ∈ s, evalMonomial α m := by
  refine natLe_antisymm (sum_natLe_of_forall fun d hd ↦ ?_) (sum_natLe_of_forall fun m hm ↦ ?_)
  · have hmem : OrderDual.toDual d ∈ D.lowerSet := (mem_supportAntichain_iff.mp hd).prop
    rw [hD, mem_finset_sum_iff] at hmem; obtain ⟨m, hm, hmd⟩ := hmem
    exact natLe_trans (evalMonomial_antitone α hmd) (PaperLib.Finset.natLe_sum_of_mem _ hm)
  · have hmem : OrderDual.toDual m ∈ D.lowerSet := by
      rw [hD, mem_finset_sum_iff]; exact ⟨m, hm, mem_monomial_iff.mpr le_rfl⟩
    rw [eq_sum_supportAntichain D, mem_finset_sum_iff] at hmem; obtain ⟨d, hd, hdm⟩ := hmem
    exact natLe_trans (evalMonomial_antitone α hdm) (PaperLib.Finset.natLe_sum_of_mem _ hd)

/-- Universal evaluation homomorphism `AbsorptivePolyInf X →+* K` sending `var x ↦ α x`. -/
@[expose] noncomputable def eval (α : X → K) : AbsorptivePolyInf X →+* K where
  toFun D := ∑ m ∈ D.supportAntichain, evalMonomial α m
  map_zero' := by
    simpa using eval_sum_eq_of_eq_sum α (s := (∅ : Finset (X → ℕ∞))) (by simp)
  map_one' := by
    simpa [evalMonomial_zero] using eval_sum_eq_of_eq_sum α (s := ({0} : Finset (X → ℕ∞))) (by simp)
  map_add' D₁ D₂ := by
    classical
    have hadd : D₁ + D₂ = ∑ m ∈ D₁.supportAntichain ∪ D₂.supportAntichain, monomial m :=
      ext_mem fun _ ↦ by
        rw [add_lowerSet, LowerSet.mem_sup_iff, mem_finset_sum_iff]
        conv_lhs => rw [eq_sum_supportAntichain D₁, eq_sum_supportAntichain D₂]
        simp only [mem_finset_sum_iff, Finset.mem_union]; grind
    rw [eval_sum_eq_of_eq_sum α hadd]
    refine natLe_antisymm (sum_natLe_of_forall fun m hm ↦ (Finset.mem_union.mp hm).elim
      (fun h ↦ natLe_trans (PaperLib.Finset.natLe_sum_of_mem _ h) (natLe_add_right _ _))
      (fun h ↦ natLe_trans (PaperLib.Finset.natLe_sum_of_mem _ h) (natLe_add_left _ _))) ?_
    simpa [add_self_eq] using
      (sum_natLe_of_forall (s := D₁.supportAntichain) fun _ hm ↦
        PaperLib.Finset.natLe_sum_of_mem (evalMonomial α)
          (Finset.mem_union_left D₂.supportAntichain hm)).add
      (sum_natLe_of_forall (s := D₂.supportAntichain) fun _ hm ↦
        PaperLib.Finset.natLe_sum_of_mem (evalMonomial α)
          (Finset.mem_union_right D₁.supportAntichain hm))
  map_mul' D₁ D₂ := by
    classical
    let s := (D₁.supportAntichain ×ˢ D₂.supportAntichain).image fun p ↦ p.1 + p.2
    have hmul : D₁ * D₂ = ∑ m ∈ s, monomial m := ext_mem fun _ ↦ by
      rw [mem_finset_sum_iff]
      conv_lhs => rw [eq_sum_supportAntichain D₁, eq_sum_supportAntichain D₂]
      simp only [mem_mul_iff, mem_finset_sum_iff, mem_monomial_iff, s, Finset.mem_image,
        Finset.mem_product]
      exact ⟨fun ⟨_, ⟨m₁, hm₁, h₁⟩, _, ⟨m₂, hm₂, h₂⟩, hle⟩ ↦
          ⟨m₁ + m₂, ⟨(m₁, m₂), ⟨hm₁, hm₂⟩, rfl⟩, (add_le_add h₁ h₂).trans hle⟩,
        fun ⟨_, ⟨⟨m₁, m₂⟩, ⟨hm₁, hm₂⟩, rfl⟩, hle⟩ ↦
          ⟨OrderDual.toDual m₁, ⟨m₁, hm₁, le_rfl⟩, OrderDual.toDual m₂, ⟨m₂, hm₂, le_rfl⟩, hle⟩⟩
    rw [eval_sum_eq_of_eq_sum α hmul, Finset.sum_mul_sum]
    refine natLe_antisymm (sum_natLe_of_forall fun m hm ↦ ?_) (sum_natLe_of_forall fun m₁ hm₁ ↦
      sum_natLe_of_forall fun m₂ hm₂ ↦ by
        rw [← evalMonomial_add]
        exact PaperLib.Finset.natLe_sum_of_mem _ (Finset.mem_image.mpr
          ⟨(m₁, m₂), Finset.mem_product.mpr ⟨hm₁, hm₂⟩, rfl⟩))
    obtain ⟨⟨m₁, m₂⟩, hp, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨hm₁, hm₂⟩ := Finset.mem_product.mp hp; rw [evalMonomial_add]
    exact natLe_trans (PaperLib.Finset.natLe_sum_of_mem
        (fun x ↦ evalMonomial α m₁ * evalMonomial α x) hm₂)
      (PaperLib.Finset.natLe_sum_of_mem
        (fun i ↦ ∑ j ∈ D₂.supportAntichain, evalMonomial α i * evalMonomial α j) hm₁)

@[simp] theorem eval_monomial (α : X → K) (m : X → ℕ∞) :
    eval α (monomial m) = evalMonomial α m := by
  change ∑ m' ∈ (monomial m).supportAntichain, evalMonomial α m' = _
  simpa using eval_sum_eq_of_eq_sum α (s := ({m} : Finset (X → ℕ∞))) (by simp)

@[simp] theorem eval_var (α : X → K) (x : X) : eval α (var x) = α x := by
  rw [var_def, eval_monomial, evalMonomial_singleExp, enatPow_one]

/-- `eval α` is an `ω`-continuous semiring homomorphism. -/
theorem eval_isOmegaContinuousHom (α : X → K) : IsOmegaContinuousHom (eval α) :=
  isOmegaContinuousHom_of_ringHom (eval α)

/-- `eval α` is an `ω`-co-continuous semiring homomorphism. -/
theorem eval_isOmegaCoContinuous (α : X → K) : IsOmegaCoContinuousHom (eval α) := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  intro f hf
  have hanti : Antitone f := antitone_nat_of_succ_le fun n ↦ natLe_iff_le.mp (hf n)
  let D : AbsorptivePolyInf X := ⨅ n : ℕ, f n
  have hfeval : NatAntitone (eval α ∘ f) := fun n ↦ PaperLib.RingHom.map_natLe (eval α) (hf n)
  refine natLe_antisymm (FullyOmegaContinuousSemiring.le_omegaInf hfeval fun n ↦
    PaperLib.RingHom.map_natLe (eval α) (natLe_iff_le.mpr (iInf_le f n))) ?_
  let clip : ℕ → (X → ℕ∞) → (X → ℕ∞) := fun k m x ↦ min (m x) (k : ℕ∞)
  have hrange_fin : ∀ k : ℕ, (Set.range (clip k)).Finite := fun k ↦ by
    refine (Set.finite_range (fun g : X → Fin (k + 1) ↦ fun x ↦ ((g x : ℕ) : ℕ∞))).subset ?_
    rintro _ ⟨m, rfl⟩
    have hfin : ∀ x, ∃ r : ℕ, min (m x) (k : ℕ∞) = r ∧ r < k + 1 := fun x ↦ by
      have hle : min (m x) (k : ℕ∞) ≤ k := min_le_right _ _
      cases hm : min (m x) (k : ℕ∞) with
      | top => rw [hm] at hle; exact (ENat.natCast_ne_top k (top_unique hle)).elim
      | coe r => rw [hm, Nat.cast_le] at hle; exact ⟨r, rfl, Nat.lt_succ_of_le hle⟩
    exact ⟨fun x ↦ ⟨(hfin x).choose, (hfin x).choose_spec.2⟩,
      funext fun x ↦ (hfin x).choose_spec.1.symm⟩
  have hbound : ∀ k : ℕ, natLe (FullyOmegaContinuousSemiring.omegaInf (eval α ∘ f))
      (∑ d ∈ D.supportAntichain, evalMonomial α (clip k d)) := fun k ↦ by
    let C : ℕ → Set (X → ℕ∞) :=
      fun n ↦ clip k '' {m : X → ℕ∞ | OrderDual.toDual m ∈ (f n).lowerSet}
    have hCsub : ∀ n, C n ⊆ Set.range (clip k) := fun _ _ ⟨m, _, hm⟩ ↦ ⟨m, hm⟩
    have hCanti : Antitone C := antitone_nat_of_succ_le fun n _ ⟨m, hm, he⟩ ↦
      ⟨m, hanti (Nat.le_succ n) hm, he⟩
    obtain ⟨N, hN⟩ := descending_finite_set_stabilizes (hrange_fin k) hCsub hCanti
    refine natLe_trans (FullyOmegaContinuousSemiring.omegaInf_le hfeval N)
      (sum_natLe_of_forall fun m' hm' ↦ ?_)
    have hm'C : clip k m' ∈ C N := ⟨m', (mem_supportAntichain_iff.mp hm').prop, rfl⟩
    have hm'all : ∀ n, clip k m' ∈ C n := fun n ↦
      (le_total n N).elim (hCanti · hm'C) (hN n · ▸ hm'C)
    let mStar : X → ℕ∞ := fun x ↦ if clip k m' x < (k : ℕ∞) then clip k m' x else ⊤
    have hmStarD : OrderDual.toDual mStar ∈ D.lowerSet := mem_iInf_iff.mpr fun n ↦ by
      obtain ⟨mn, hmn, hclip_eq⟩ := hm'all n
      refine (f n).lowerSet.lower (fun x ↦ ?_) hmn
      change mn x ≤ mStar x; dsimp only [mStar]; split_ifs with hlt
      · have hx : min (mn x) (k : ℕ∞) = clip k m' x := congrFun hclip_eq x
        have hmn_lt : mn x < (k : ℕ∞) := by
          by_contra hge; push Not at hge; rw [min_eq_right hge] at hx; exact (hx ▸ hlt).false
        rw [min_eq_left hmn_lt.le] at hx; exact hx.le
      · exact le_top
    rw [eq_sum_supportAntichain D, mem_finset_sum_iff] at hmStarD
    obtain ⟨d, hd, hdm⟩ := hmStarD
    refine natLe_trans (evalMonomial_antitone α fun x ↦ ?_)
      (PaperLib.Finset.natLe_sum_of_mem (fun d' ↦ evalMonomial α (clip k d')) hd)
    have h2 : min (mStar x) (k : ℕ∞) = clip k m' x := by
      dsimp only [mStar]; split_ifs with hlt
      · exact min_eq_left hlt.le
      · rw [min_eq_right le_top]; exact le_antisymm (le_of_not_gt hlt) (min_le_right _ _)
    exact (min_le_min_right _ (hdm x)).trans (h2.le.trans (min_le_left _ _))
  have hclip_anti : ∀ d : X → ℕ∞, NatAntitone (fun k ↦ evalMonomial α (clip k d)) := fun d k ↦
    evalMonomial_antitone α fun x ↦ min_le_min_left _ (Nat.cast_le.mpr (Nat.le_succ k))
  have hinf := FullyOmegaContinuousSemiring.le_omegaInf
    (fun k ↦ PaperLib.Finset.sum_natLe_sum fun d _ ↦ hclip_anti d k) hbound
  have heq : FullyOmegaContinuousSemiring.omegaInf
      (fun k ↦ ∑ d ∈ D.supportAntichain, evalMonomial α (clip k d)) = eval α D := by
    rw [← sum_omegaInf D.supportAntichain _ fun d _ ↦ hclip_anti d]
    refine Finset.sum_congr rfl fun d _ ↦ ?_; simp_rw [evalMonomial_eq_prod]
    rw [← prod_omegaInf Finset.univ (fun x k ↦ enatPow (α x) (clip k d x))
      (fun x _ k ↦ enatPow_antitone (α x) (min_le_min_left _ (Nat.cast_le.mpr (Nat.le_succ k))))]
    exact Finset.prod_congr rfl fun x _ ↦ enatPow_clip_omegaInf (α x) (d x)
  rwa [heq] at hinf

/-- Uniqueness of `eval α` among `ω`-co-continuous semiring homomorphisms. -/
theorem eval_unique {α : X → K} {φ : AbsorptivePolyInf X →+* K}
    (hφ : IsOmegaCoContinuousHom φ) (hvar : ∀ x : X, φ (var x) = α x) : φ = eval α := by
  let _ : Fintype X := Fintype.ofFinite X
  ext D; conv_lhs => rw [eq_sum_supportAntichain D]
  rw [map_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← prod_enatPow_var m, map_prod, evalMonomial_eq_prod]
  exact Finset.prod_congr rfl fun x _ ↦ by rw [hφ.map_enatPow, hvar]
end EvalAbsorptive
end AbsorptivePolyInf

/-- `AbsorptivePolyInf X` is chain-positive for every type `X`. -/
theorem absorptivePolyInf_isChainPositive (X : Type*) :
    IsChainPositive (AbsorptivePolyInf X) := fun C _ _ hCnz b _ hglb hb0 ↦ by
  let botMon : AbsorptivePolyInf X := AbsorptivePolyInf.monomial (fun _ ↦ ⊤)
  have hmem : OrderDual.toDual (fun _ : X ↦ (⊤ : ℕ∞)) ∈ b.lowerSet :=
    (AbsorptivePolyInf.natLe_iff_le.mp (hglb botMon fun D hD ↦ AbsorptivePolyInf.natLe_iff_le.mpr
      (by
        have hne : (D.lowerSet : Set (ExpMonomial X)).Nonempty := by
          by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
          exact hCnz D hD (AbsorptivePolyInf.ext_mem fun _ ↦ by simp [← SetLike.mem_coe, h])
        obtain ⟨k, hk⟩ := hne
        exact fun m hm ↦ D.lowerSet.lower (fun x ↦ le_trans le_top (hm x)) hk)))
      (AbsorptivePolyInf.mem_monomial_iff.mpr le_rfl)
  rw [hb0] at hmem; simp at hmem

/-! #### Dual-Indeterminate Absorptive Polynomials `𝕊∞[X, X̄]` -/

/-- An exponent vector on `X ⊕ X` is *complement-free* if at every `p : X` at least one of
`.inl p` and `.inr p` has exponent `0`. -/
@[expose] def IsComplementFree {X : Type*} (m : (X ⊕ X) → ℕ∞) : Prop :=
  ∀ p : X, m (.inl p) = 0 ∨ m (.inr p) = 0

theorem isComplementFree_def {X : Type*} (m : (X ⊕ X) → ℕ∞) :
    IsComplementFree m ↔ ∀ p : X, m (.inl p) = 0 ∨ m (.inr p) = 0 := Iff.rfl

private lemma isComplementFree_of_le {X : Type*} {m₁ m₂ : (X ⊕ X) → ℕ∞} (h : m₁ ≤ m₂)
    (h₂ : IsComplementFree m₂) : IsComplementFree m₁ := fun p ↦
  (h₂ p).elim (fun h0 ↦ Or.inl (le_antisymm (h0 ▸ h (.inl p)) (zero_le (a := _))))
    (fun h0 ↦ Or.inr (le_antisymm (h0 ▸ h (.inr p)) (zero_le (a := _))))

/-- Complement-free exponent vectors under the dual absorption order. -/
abbrev CFExpMonomial (X : Type*) :=
  {m : ExpMonomial (X ⊕ X) // IsComplementFree (OrderDual.ofDual m)}

/-- Downward-closed subsets of complement-free monomials, giving the canonical normal form of
dual-indeterminate generalized absorptive polynomials `𝕊∞[X, X̄]`. -/
@[ext]
structure ComplementFreePoly (X : Type*) where
  /-- Underlying lower set of complement-free monomials. -/
  lowerSet : LowerSet (CFExpMonomial X)

namespace ComplementFreePoly
section Basic
variable {X : Type*}
theorem ext_mem {a b : ComplementFreePoly X}
    (h : ∀ m : CFExpMonomial X, m ∈ a.lowerSet ↔ m ∈ b.lowerSet) : a = b :=
  ComplementFreePoly.ext (SetLike.ext h)

/-- Underlying equivalence between `ComplementFreePoly X` and `LowerSet (CFExpMonomial X)`. -/
@[expose] def lowerSetEquiv : ComplementFreePoly X ≃ LowerSet (CFExpMonomial X) :=
  ⟨ComplementFreePoly.lowerSet, ComplementFreePoly.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Completely distributive lattice structure on `ComplementFreePoly X`. -/
instance instCompletelyDistribLattice : CompletelyDistribLattice (ComplementFreePoly X) :=
  lowerSetEquiv.completelyDistribLattice

@[simp, grind =] theorem le_iff {a b : ComplementFreePoly X} : a ≤ b ↔ a.lowerSet ≤ b.lowerSet :=
  Iff.rfl

instance instZero : Zero (ComplementFreePoly X) := ⟨⊥⟩

instance instOne : One (ComplementFreePoly X) := ⟨⊤⟩

instance instAdd : Add (ComplementFreePoly X) := ⟨(· ⊔ ·)⟩

instance instMul : Mul (ComplementFreePoly X) :=
  ⟨fun a b ↦ ⟨⟨{m | ∃ m₁ ∈ a.lowerSet, ∃ m₂ ∈ b.lowerSet,
      OrderDual.ofDual m₁.1 + OrderDual.ofDual m₂.1 ≤ OrderDual.ofDual m.1},
    fun _ _ hmm' ⟨m₁, hm₁, m₂, hm₂, hle⟩ ↦ ⟨m₁, hm₁, m₂, hm₂, hle.trans hmm'⟩⟩⟩⟩

/-- Projection from `AbsorptivePolyInf (X ⊕ X)` onto its complement-free normal form. -/
@[expose] def toCF (D : AbsorptivePolyInf (X ⊕ X)) : ComplementFreePoly X :=
  ⟨⟨{m | m.1 ∈ D.lowerSet}, fun _ _ hle hm ↦ D.lowerSet.lower hle hm⟩⟩

/-- Downward-closed embedding of a complement-free polynomial back into `AbsorptivePolyInf`. -/
@[expose] def ofCF (E : ComplementFreePoly X) : AbsorptivePolyInf (X ⊕ X) :=
  ⟨⟨{m | ∃ k ∈ E.lowerSet, OrderDual.ofDual k.1 ≤ OrderDual.ofDual m},
    fun _ _ hle ⟨k, hk, hkm⟩ ↦ ⟨k, hk, hkm.trans hle⟩⟩⟩

@[simp] theorem toCF_ofCF (E : ComplementFreePoly X) : toCF (ofCF E) = E :=
  ext_mem fun m ↦ ⟨fun ⟨_, hk, hkm⟩ ↦ E.lowerSet.lower hkm hk, fun hm ↦ ⟨m, hm, le_rfl⟩⟩

theorem ofCF_mono : Monotone (ofCF (X := X)) := fun _ _ hle _ ⟨k, hk, hkm⟩ ↦ ⟨k, hle hk, hkm⟩

theorem toCF_zero : toCF (0 : AbsorptivePolyInf (X ⊕ X)) = 0 := ext_mem fun _ ↦ Iff.rfl

theorem toCF_one : toCF (1 : AbsorptivePolyInf (X ⊕ X)) = 1 := ext_mem fun _ ↦ Iff.rfl

theorem toCF_add (a b : AbsorptivePolyInf (X ⊕ X)) : toCF (a + b) = toCF a + toCF b :=
  ext_mem fun _ ↦ Iff.rfl

theorem toCF_mul (a b : AbsorptivePolyInf (X ⊕ X)) : toCF (a * b) = toCF a * toCF b :=
  ext_mem fun m ↦ ⟨fun ⟨m₁, h₁, m₂, h₂, hle⟩ ↦
    ⟨⟨m₁, isComplementFree_of_le (le_self_add.trans hle) m.2⟩, h₁,
      ⟨m₂, isComplementFree_of_le ((le_add_of_nonneg_left (zero_le (a := _))).trans hle) m.2⟩,
      h₂, hle⟩, fun ⟨m₁, h₁, m₂, h₂, hle⟩ ↦ ⟨m₁.1, h₁, m₂.1, h₂, hle⟩⟩

theorem toCF_iSup {ι : Type*} (f : ι → AbsorptivePolyInf (X ⊕ X)) :
    toCF (⨆ i, f i) = ⨆ i, toCF (f i) := ext_mem fun m ↦ by
  let iso : ComplementFreePoly X ≃o LowerSet (CFExpMonomial X) := ⟨lowerSetEquiv, Iff.rfl⟩
  change m.1 ∈ (⨆ i, f i).lowerSet ↔ m ∈ iso (⨆ i, toCF (f i))
  rw [AbsorptivePolyInf.mem_iSup_iff, map_iSup iso, LowerSet.mem_iSup_iff]; rfl

theorem toCF_iInf {ι : Type*} (f : ι → AbsorptivePolyInf (X ⊕ X)) :
    toCF (⨅ i, f i) = ⨅ i, toCF (f i) := ext_mem fun m ↦ by
  let iso : ComplementFreePoly X ≃o LowerSet (CFExpMonomial X) := ⟨lowerSetEquiv, Iff.rfl⟩
  change m.1 ∈ (⨅ i, f i).lowerSet ↔ m ∈ iso (⨅ i, toCF (f i))
  rw [AbsorptivePolyInf.mem_iInf_iff, map_iInf iso, LowerSet.mem_iInf_iff]; rfl

/-- Commutative semiring structure on `ComplementFreePoly X`. -/
instance instCommSemiring : CommSemiring (ComplementFreePoly X) where
  add_assoc := sup_assoc; zero_add := bot_sup_eq; add_zero := sup_bot_eq
  nsmul := nsmulRec; add_comm := sup_comm
  left_distrib a b c := by
    rw [← toCF_ofCF a, ← toCF_ofCF b, ← toCF_ofCF c, ← toCF_add, ← toCF_mul, left_distrib,
      toCF_add, toCF_mul, toCF_mul]
  right_distrib a b c := by
    rw [← toCF_ofCF a, ← toCF_ofCF b, ← toCF_ofCF c, ← toCF_add, ← toCF_mul, right_distrib,
      toCF_add, toCF_mul, toCF_mul]
  zero_mul a := by rw [← toCF_ofCF a, ← toCF_zero, ← toCF_mul, zero_mul]
  mul_zero a := by rw [← toCF_ofCF a, ← toCF_zero, ← toCF_mul, mul_zero]
  mul_assoc a b c := by
    rw [← toCF_ofCF a, ← toCF_ofCF b, ← toCF_ofCF c, ← toCF_mul, ← toCF_mul, mul_assoc,
      toCF_mul, toCF_mul]
  one_mul a := by rw [← toCF_ofCF a, ← toCF_one, ← toCF_mul, one_mul]
  mul_one a := by rw [← toCF_ofCF a, ← toCF_one, ← toCF_mul, mul_one]
  mul_comm a b := by rw [← toCF_ofCF a, ← toCF_ofCF b, ← toCF_mul, mul_comm, toCF_mul]

/-- The complement-free projection as a semiring homomorphism. -/
@[expose] def toCFHom : AbsorptivePolyInf (X ⊕ X) →+* ComplementFreePoly X :=
  ⟨⟨⟨toCF, toCF_one⟩, toCF_mul⟩, toCF_zero, toCF_add⟩

/-- `ComplementFreePoly X` is an absorptive semiring. -/
instance instIsAbsorptive : ProvenanceSemiring.IsAbsorptive (ComplementFreePoly X) :=
  isAbsorptive_of_one_add fun a ↦ top_sup_eq a

@[simp, grind =] theorem natLe_iff_le {a b : ComplementFreePoly X} : natLe a b ↔ a ≤ b := by
  rw [natLe_iff_add_eq_absorptive]; exact sup_eq_right
end Basic

private def topOfSign {X : Type*} (σ : X → Bool) : CFExpMonomial X :=
  ⟨OrderDual.toDual (Sum.elim (fun p ↦ if σ p then ⊤ else 0) (fun p ↦ if σ p then 0 else ⊤)),
    fun p ↦ by cases h : σ p <;> simp [h]⟩

private lemma exists_sign_le_topOfSign {X : Type*} (m : CFExpMonomial X) :
    ∃ σ : X → Bool, topOfSign σ ≤ m := by
  classical
  refine ⟨fun p ↦ decide (OrderDual.ofDual m.1 (.inr p) = 0), fun s ↦ ?_⟩
  cases s with
  | inl p =>
    change OrderDual.ofDual m.1 (.inl p) ≤
      if decide (OrderDual.ofDual m.1 (.inr p) = 0) then ⊤ else 0
    by_cases hr : OrderDual.ofDual m.1 (.inr p) = 0 <;> simp [hr, (m.2 p).resolve_right]
  | inr p =>
    change OrderDual.ofDual m.1 (.inr p) ≤
      if decide (OrderDual.ofDual m.1 (.inr p) = 0) then 0 else ⊤
    by_cases hr : OrderDual.ofDual m.1 (.inr p) = 0 <;> simp [hr]

section FiniteVar
variable {X : Type*} [Finite X]
/-- For finite `X`, `ComplementFreePoly X` is a fully `ω`-continuous absorptive semiring. -/
noncomputable instance instFullyOmegaContinuousSemiring :
    FullyOmegaContinuousSemiring (ComplementFreePoly X) :=
  FullyOmegaContinuousSemiring.ofCompleteLattice rfl (fun _ _ ↦ rfl)
    (fun c f ↦ by
      simpa only [toCF_mul, toCF_iSup, toCF_ofCF] using
        congrArg toCF (AbsorptivePolyInf.mul_iSup (ofCF c) (fun n ↦ ofCF (f n))))
    (fun c {f} _ ↦ by
      simpa only [toCF_add, toCF_iInf, toCF_ofCF] using
        congrArg toCF (AbsorptivePolyInf.add_iInf (ofCF c) (fun n ↦ ofCF (f n))))
    (fun c {f} hf ↦ by
      simpa only [toCF_mul, toCF_iInf, Function.comp_apply, toCF_ofCF] using
        congrArg toCF (AbsorptivePolyInf.mul_iInf (ofCF c) (ofCF_mono.comp_antitone hf)))

@[simp, grind =] theorem omegaSup_eq_iSup (f : ℕ → ComplementFreePoly X) :
    OmegaContinuousSemiring.omegaSup f = iSup f := rfl

@[simp, grind =] theorem omegaInf_eq_iInf (f : ℕ → ComplementFreePoly X) :
    FullyOmegaContinuousSemiring.omegaInf f = iInf f := rfl

/-- For finite `X`, `ComplementFreePoly X` is chain-positive. -/
theorem isChainPositive : IsChainPositive (ComplementFreePoly X) := by
  classical
  let _ : Fintype (X → Bool) := Fintype.ofFinite (X → Bool)
  intro C _ hCch hCnz b _ hglb hb0
  have hex_sig : ∃ σ : X → Bool, ∀ E ∈ C, topOfSign σ ∈ E.lowerSet := by
    by_contra hnot; push Not at hnot
    let g : (X → Bool) → ComplementFreePoly X := fun σ ↦ (hnot σ).choose
    have hgC : ∀ σ, g σ ∈ C := fun σ ↦ (hnot σ).choose_spec.1
    have hmin : ∀ s : Finset (X → Bool), s.Nonempty → ∃ σ₀ ∈ s, ∀ σ ∈ s, g σ₀ ≤ g σ := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => rintro ⟨_, h⟩; simp at h
      | insert a s _ ih =>
        intro _; by_cases hs : s.Nonempty
        · obtain ⟨σ₀, hσ₀, hle⟩ := ih hs
          have htot : g a ≤ g σ₀ ∨ g σ₀ ≤ g a := if he : g a = g σ₀ then Or.inl he.le else
            (hCch (hgC a) (hgC σ₀) he).imp natLe_iff_le.mp natLe_iff_le.mp
          rcases htot with h | h
          · exact ⟨a, Finset.mem_insert_self a s, fun σ hσ ↦ (Finset.mem_insert.mp hσ).elim
              (· ▸ le_rfl) fun hσs ↦ h.trans (hle σ hσs)⟩
          · exact ⟨σ₀, Finset.mem_insert_of_mem hσ₀, fun σ hσ ↦ (Finset.mem_insert.mp hσ).elim
              (· ▸ h) (hle σ)⟩
        · rw [Finset.not_nonempty_iff_eq_empty] at hs; subst hs
          exact ⟨a, Finset.mem_singleton_self a, fun σ hσ ↦ Finset.mem_singleton.mp hσ ▸ le_rfl⟩
    obtain ⟨σ₀, _, hle₀⟩ := hmin Finset.univ ⟨fun _ ↦ false, Finset.mem_univ _⟩
    refine hCnz (g σ₀) (hgC σ₀) (ext_mem fun m ↦ ⟨fun hm ↦ ?_, False.elim⟩)
    obtain ⟨σ, hσm⟩ := exists_sign_le_topOfSign m
    exact False.elim ((hnot σ).choose_spec.2 (hle₀ σ (Finset.mem_univ σ)
      ((g σ₀).lowerSet.lower hσm hm)))
  obtain ⟨σ, hσ⟩ := hex_sig
  have hmem : topOfSign σ ∈ b.lowerSet :=
    (le_iff.mp (natLe_iff_le.mp (hglb ⟨LowerSet.Iic (topOfSign σ)⟩ fun E hE ↦
      natLe_iff_le.mpr fun _ hm ↦ E.lowerSet.lower hm (hσ E hE))))
      (le_rfl : topOfSign σ ≤ topOfSign σ)
  rw [hb0] at hmem; exact hmem
end FiniteVar
end ComplementFreePoly

/-- Defining relation `var (.inl p) * var (.inr p) = 0` for dual-indeterminate absorptive
polynomials `𝕊∞[X, X̄]`. -/
@[expose] def dualRel (X : Type*) (a b : AbsorptivePolyInf (X ⊕ X)) : Prop :=
  ∃ p : X, a = AbsorptivePolyInf.var (.inl p) * AbsorptivePolyInf.var (.inr p) ∧ b = 0

/-- Dual-indeterminate generalized absorptive polynomials `𝕊∞[X, X̄]`, defined as the quotient of
`AbsorptivePolyInf (X ⊕ X)` by the relations `var (.inl p) * var (.inr p) = 0`. -/
@[expose] def AbsorptivePolyInfDual (X : Type*) : Type _ := RingQuot (dualRel X)

namespace AbsorptivePolyInfDual
section Basic
variable {X : Type*}
/-- Commutative semiring structure on `AbsorptivePolyInfDual X`. -/
instance instCommSemiring : CommSemiring (AbsorptivePolyInfDual X) :=
  RingQuot.instCommSemiring (dualRel X)

/-- Canonical quotient homomorphism `AbsorptivePolyInf (X ⊕ X) →+* AbsorptivePolyInfDual X`. -/
@[expose] noncomputable def mk : AbsorptivePolyInf (X ⊕ X) →+* AbsorptivePolyInfDual X :=
  RingQuot.mkRingHom (dualRel X)

theorem mk_surjective : Function.Surjective (mk (X := X)) :=
  RingQuot.mkRingHom_surjective (dualRel X)

/-- Indeterminate `var x` (`x : X ⊕ X`) in `AbsorptivePolyInfDual X`. -/
@[expose] noncomputable def var (x : X ⊕ X) : AbsorptivePolyInfDual X :=
  mk (AbsorptivePolyInf.var x)

theorem var_def (x : X ⊕ X) : var x = mk (AbsorptivePolyInf.var x) := rfl

@[simp] theorem var_inl_mul_var_inr (p : X) : var (.inl p) * var (.inr p) = 0 := by
  rw [var_def, var_def, ← map_mul, ← map_zero (mk (X := X))]
  exact RingQuot.mkRingHom_rel (r := dualRel X) ⟨p, rfl, rfl⟩

/-- `AbsorptivePolyInfDual X` is an absorptive semiring. -/
instance instIsAbsorptive : ProvenanceSemiring.IsAbsorptive (AbsorptivePolyInfDual X) :=
  isAbsorptive_of_one_add fun a ↦ by
    obtain ⟨D, rfl⟩ := mk_surjective a; rw [← map_one mk, ← map_add, one_add_eq_one]

/-- Semiring homomorphism from `AbsorptivePolyInfDual X` to the complement-free normal form. -/
@[expose] noncomputable def toComplementFree :
    AbsorptivePolyInfDual X →+* ComplementFreePoly X :=
  RingQuot.lift ⟨ComplementFreePoly.toCFHom, by
    rintro _ _ ⟨p, rfl, rfl⟩
    refine ComplementFreePoly.ext_mem fun m ↦ ⟨fun hm ↦ ?_, False.elim⟩
    change m.1 ∈ (AbsorptivePolyInf.var (Sum.inl p) * AbsorptivePolyInf.var (Sum.inr p)).lowerSet
      at hm
    rw [AbsorptivePolyInf.var_def, AbsorptivePolyInf.var_def, ← AbsorptivePolyInf.monomial_add,
      AbsorptivePolyInf.mem_monomial_iff] at hm
    rcases m.2 p with h0 | h0
    · exact absurd (show (1 : ℕ∞) ≤ 0 by simpa [h0] using hm (.inl p)) (by simp)
    · exact absurd (show (1 : ℕ∞) ≤ 0 by simpa [h0] using hm (.inr p)) (by simp)⟩

@[simp] theorem toComplementFree_mk (D : AbsorptivePolyInf (X ⊕ X)) :
    toComplementFree (mk D) = ComplementFreePoly.toCF D :=
  RingQuot.lift_mkRingHom_apply _ _ D
end Basic

section FiniteVar
variable {X : Type*} [Finite X]

/-- For finite `X`, `AbsorptivePolyInfDual X` is isomorphic to `ComplementFreePoly X`. -/
@[expose] noncomputable def ringEquivComplementFree :
    AbsorptivePolyInfDual X ≃+* ComplementFreePoly X where
  toFun := toComplementFree
  invFun E := mk (ComplementFreePoly.ofCF E)
  left_inv a := by
    let _ : Fintype X := Fintype.ofFinite X
    let B : AbsorptivePolyInf (X ⊕ X) :=
      ∑ p : X, AbsorptivePolyInf.var (.inl p) * AbsorptivePolyInf.var (.inr p)
    have hB : mk B = 0 := by
      simp only [B, map_sum, map_mul]; exact Finset.sum_eq_zero fun p _ ↦ var_inl_mul_var_inr p
    obtain ⟨D, rfl⟩ := mk_surjective a; rw [toComplementFree_mk]
    have heq : ComplementFreePoly.ofCF (ComplementFreePoly.toCF D) + B = D + B :=
      AbsorptivePolyInf.ext_mem fun m ↦ by
        simp only [AbsorptivePolyInf.add_lowerSet, LowerSet.mem_sup_iff]
        by_cases hcf : IsComplementFree (OrderDual.ofDual m)
        · exact or_congr_left ⟨fun ⟨_, hk, hkm⟩ ↦ D.lowerSet.lower hkm hk,
            fun hm ↦ ⟨⟨m, hcf⟩, hm, le_rfl⟩⟩
        · have hmB : m ∈ B.lowerSet := by
            rw [AbsorptivePolyInf.mem_finset_sum_iff]
            simp only [IsComplementFree, not_forall, not_or] at hcf
            obtain ⟨p, h1, h2⟩ := hcf; refine ⟨p, Finset.mem_univ p, ?_⟩
            rw [AbsorptivePolyInf.var_def, AbsorptivePolyInf.var_def,
              ← AbsorptivePolyInf.monomial_add, AbsorptivePolyInf.mem_monomial_iff]
            intro s; classical
            rcases s with q | q <;> by_cases hqp : q = p
            · subst hqp; simpa [AbsorptivePolyInf.singleExp] using
                Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr h1)
            · simp [AbsorptivePolyInf.singleExp, hqp]
            · subst hqp; simpa [AbsorptivePolyInf.singleExp] using
                Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr h2)
            · simp [AbsorptivePolyInf.singleExp, hqp]
          simp [hmB]
    simpa only [map_add, hB, add_zero] using congrArg mk heq
  right_inv E := by rw [toComplementFree_mk, ComplementFreePoly.toCF_ofCF]
  map_mul' := toComplementFree.map_mul
  map_add' := toComplementFree.map_add

@[simp] theorem ringEquivComplementFree_apply (a : AbsorptivePolyInfDual X) :
    ringEquivComplementFree a = toComplementFree a := rfl

@[simp] theorem ringEquivComplementFree_symm_apply (E : ComplementFreePoly X) :
    ringEquivComplementFree.symm E = mk (ComplementFreePoly.ofCF E) := rfl

/-- For finite `X`, `AbsorptivePolyInfDual X` is a fully `ω`-continuous absorptive semiring. -/
noncomputable instance instFullyOmegaContinuousSemiring :
    FullyOmegaContinuousSemiring (AbsorptivePolyInfDual X) :=
  FullyOmegaContinuousSemiring.ofRingEquiv ringEquivComplementFree

theorem ringEquivComplementFree_map_omegaSup (f : ℕ → AbsorptivePolyInfDual X) :
    ringEquivComplementFree (OmegaContinuousSemiring.omegaSup f) =
      ⨆ n : ℕ, ringEquivComplementFree (f n) :=
  ringEquivComplementFree.apply_symm_apply _

theorem ringEquivComplementFree_map_omegaInf (f : ℕ → AbsorptivePolyInfDual X) :
    ringEquivComplementFree (FullyOmegaContinuousSemiring.omegaInf f) =
      ⨅ n : ℕ, ringEquivComplementFree (f n) :=
  ringEquivComplementFree.apply_symm_apply _

theorem mk_isOmegaCoContinuousHom : IsOmegaCoContinuousHom (mk (X := X)) := fun f _ ↦ by
  apply ringEquivComplementFree.injective
  rw [ringEquivComplementFree_map_omegaInf, AbsorptivePolyInf.omegaInf_eq_iInf]
  simp only [ringEquivComplementFree_apply, toComplementFree_mk, Function.comp_apply,
    ComplementFreePoly.toCF_iInf]
end FiniteVar

section LiftEval
variable {X K : Type*} [Finite X] [CommSemiring K] [FullyOmegaContinuousSemiring K]
  [ProvenanceSemiring.IsAbsorptive K]

/-- Universal evaluation homomorphism `AbsorptivePolyInfDual X →+* K` for any assignment `α`
satisfying the complementarity relations `α (.inl p) * α (.inr p) = 0`. -/
@[expose] noncomputable def liftEval (α : X ⊕ X → K)
    (hdual : ∀ p : X, α (.inl p) * α (.inr p) = 0) :
    AbsorptivePolyInfDual X →+* K :=
  RingQuot.lift ⟨AbsorptivePolyInf.eval α, by
    rintro _ _ ⟨p, rfl, rfl⟩
    rw [map_mul, AbsorptivePolyInf.eval_var, AbsorptivePolyInf.eval_var, map_zero, hdual p]⟩

@[simp] theorem liftEval_mk (α : X ⊕ X → K) (hdual : ∀ p : X, α (.inl p) * α (.inr p) = 0)
    (D : AbsorptivePolyInf (X ⊕ X)) :
    liftEval α hdual (mk D) = AbsorptivePolyInf.eval α D :=
  RingQuot.lift_mkRingHom_apply _ _ D

@[simp] theorem liftEval_var (α : X ⊕ X → K) (hdual : ∀ p : X, α (.inl p) * α (.inr p) = 0)
    (x : X ⊕ X) : liftEval α hdual (var x) = α x := by
  rw [var_def, liftEval_mk, AbsorptivePolyInf.eval_var]

/-- `liftEval α hdual` is an `ω`-continuous semiring homomorphism. -/
theorem liftEval_isOmegaContinuousHom (α : X ⊕ X → K)
    (hdual : ∀ p : X, α (.inl p) * α (.inr p) = 0) :
    IsOmegaContinuousHom (liftEval α hdual) := fun c hc ↦ by
  let c' : ℕ → AbsorptivePolyInf (X ⊕ X) :=
    fun n ↦ ComplementFreePoly.ofCF (ringEquivComplementFree (c n))
  have hc' : NatMonotone c' := fun n ↦ AbsorptivePolyInf.natLe_iff_le.mpr
    (ComplementFreePoly.ofCF_mono (ComplementFreePoly.natLe_iff_le.mp
      (PaperLib.RingHom.map_natLe ringEquivComplementFree.toRingHom (hc n))))
  have hmk : ∀ n, mk (c' n) = c n := fun n ↦ ringEquivComplementFree.symm_apply_apply (c n)
  have hsup : OmegaContinuousSemiring.omegaSup c = mk (⨆ n, c' n) :=
    ringEquivComplementFree.injective (by
      rw [ringEquivComplementFree_map_omegaSup, ringEquivComplementFree_apply, toComplementFree_mk,
        ComplementFreePoly.toCF_iSup]; simp only [c', ComplementFreePoly.toCF_ofCF])
  rw [hsup, liftEval_mk, ← AbsorptivePolyInf.omegaSup_eq_iSup,
    AbsorptivePolyInf.eval_isOmegaContinuousHom α c' hc']
  congr 1; ext n; simp only [Function.comp_apply, ← hmk n, liftEval_mk]

/-- `liftEval α hdual` is an `ω`-co-continuous semiring homomorphism. -/
theorem liftEval_isOmegaCoContinuous (α : X ⊕ X → K)
    (hdual : ∀ p : X, α (.inl p) * α (.inr p) = 0) :
    IsOmegaCoContinuousHom (liftEval α hdual) := fun f hf ↦ by
  let f' : ℕ → AbsorptivePolyInf (X ⊕ X) :=
    fun n ↦ ComplementFreePoly.ofCF (ringEquivComplementFree (f n))
  have hf' : NatAntitone f' := fun n ↦ AbsorptivePolyInf.natLe_iff_le.mpr
    (ComplementFreePoly.ofCF_mono (ComplementFreePoly.natLe_iff_le.mp
      (PaperLib.RingHom.map_natLe ringEquivComplementFree.toRingHom (hf n))))
  have hmk : ∀ n, mk (f' n) = f n := fun n ↦ ringEquivComplementFree.symm_apply_apply (f n)
  have hinf : FullyOmegaContinuousSemiring.omegaInf f = mk (⨅ n, f' n) :=
    ringEquivComplementFree.injective (by
      rw [ringEquivComplementFree_map_omegaInf, ringEquivComplementFree_apply, toComplementFree_mk,
        ComplementFreePoly.toCF_iInf]; simp only [f', ComplementFreePoly.toCF_ofCF])
  rw [hinf, liftEval_mk, ← AbsorptivePolyInf.omegaInf_eq_iInf,
    AbsorptivePolyInf.eval_isOmegaCoContinuous α f' hf']
  congr 1; ext n; simp only [Function.comp_apply, ← hmk n, liftEval_mk]

/-- Uniqueness of `liftEval α hdual` among `ω`-co-continuous semiring homomorphisms. -/
theorem liftEval_unique {α : X ⊕ X → K} (hdual : ∀ p : X, α (.inl p) * α (.inr p) = 0)
    {φ : AbsorptivePolyInfDual X →+* K} (hφ : IsOmegaCoContinuousHom φ)
    (hvar : ∀ x : X ⊕ X, φ (var x) = α x) : φ = liftEval α hdual := by
  have hcomp : φ.comp mk = AbsorptivePolyInf.eval α :=
    AbsorptivePolyInf.eval_unique (hφ.comp mk_isOmegaCoContinuousHom) hvar
  ext a; obtain ⟨D, rfl⟩ := mk_surjective a; rw [liftEval_mk, ← hcomp]; rfl
end LiftEval
end AbsorptivePolyInfDual

/-- For finite `X`, `AbsorptivePolyInfDual X` is chain-positive. -/
theorem absorptivePolyInfDual_isChainPositive (X : Type*) [Finite X] :
    IsChainPositive (AbsorptivePolyInfDual X) :=
  (isChainPositive_iff_of_ringEquiv AbsorptivePolyInfDual.ringEquivComplementFree).mpr
    ComplementFreePoly.isChainPositive

end PaperLib.ContinuousSemiring
