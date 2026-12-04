module

import Mathlib.Algebra.Group.Submonoid.Operations
import Mathlib.Algebra.Group.Subsemigroup.Operations
import Mathlib.Basic.Rel
import Mathlib.Order.BoundedOrder.Basic

public import PaperLib.GroupTheory.Semigroup.LeftAmple
public import Mathlib.Algebra.Group.Submonoid.Basic
public import Mathlib.Algebra.Group.Submonoid.MulAction
public import Mathlib.Data.PFun
public import Mathlib.GroupTheory.Congruence.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Order.Lattice

/-!
# Left Ehresmann Monoids, Projection Semilattices, Congruences, and $T$-Normal Forms

Foundational theory of left, right, and two-sided Ehresmann semigroups and monoids, left
restriction monoids, the minimal projection-identifying congruence $\sigma_E$, semilattices of
projections with their order-preserving monoid actions, canonical relational and inverse-monoid
models, and $T$-normal forms via the Branco–Gomes–Gould reduction algorithm:

1. **Minimal congruence (`PaperLib.Monoid.sigmaCon`)**: $\sigma_E$ as `conGen` of $E \times E$
   with its reflexive-transitive elementary-transition and finite-chain characterizations.
2. **Ehresmann and restriction typeclasses**: diamond-free hierarchy built on `LeftProj` (`lproj`)
   and `RightProj` (`rproj`), with `Semigroup`/`Monoid` classes and injective pullbacks.
3. **Folklore identities, projection semilattice, natural actions, and reducedness**:
   `LeftEhresmannMonoid.projections`, `LeftEhresmannMonoid.Projection` ($e \le f \iff ef = e$),
   `MulAction M (Projection M)` and order preservation, dual right Ehresmann and two-sided
   Ehresmann APIs, and `LeftEhresmannMonoid.sigmaCon` / `IsReduced`.
4. **Canonical models**: `RelMonoid X` (Ehresmann, not left restriction for `Nontrivial X`),
   `PFunMonoid X` (Ehresmann and left restriction, not right restriction for `Nontrivial X`), and
   `InverseMonoid` instances (restriction and Ehresmann with $x^+ = x x^*$, $x^* = x^* x$).
5. **$T$-normal forms and BGG reduction**: `TNormalForm`, equivalence of suffix and adjacent
   conditions (`isSuffixNormal_iff_isAdjNormal`), constructive reduction `TNormalForm.reduce`
   preserving evaluation, $T$-product, length, and final projection bound, `E ∩ T = {1}` under
   `IsUniqueTNormalForm`, `cT : M →* T`, `(sigmaCon M).Quotient ≃* T`, and `[Nontrivial]` witnesses.

## Main declarations

- `PaperLib.Monoid.sigmaCon`, `PaperLib.Monoid.sigmaCon_iff_reflTransGen`,
  `PaperLib.Monoid.sigmaCon_iff_exists_chain`.
- `PaperLib.Semigroup.LeftProj`, `PaperLib.Semigroup.RightProj`,
  `PaperLib.Semigroup.LeftEhresmannSemigroup`, `PaperLib.Semigroup.LeftEhresmannMonoid`,
  `PaperLib.Semigroup.RightEhresmannSemigroup`, `PaperLib.Semigroup.RightEhresmannMonoid`,
  `PaperLib.Semigroup.EhresmannSemigroup`, `PaperLib.Semigroup.EhresmannMonoid`,
  `PaperLib.Semigroup.LeftRestrictionSemigroup`, `PaperLib.Semigroup.LeftRestrictionMonoid`,
  `PaperLib.Semigroup.RightRestrictionSemigroup`, `PaperLib.Semigroup.RightRestrictionMonoid`,
  `PaperLib.Semigroup.RestrictionMonoid`.
- `PaperLib.Semigroup.LeftEhresmannMonoid.projections`,
  `PaperLib.Semigroup.LeftEhresmannMonoid.Projection`,
  `PaperLib.Semigroup.LeftEhresmannMonoid.proj`,
  `PaperLib.Semigroup.LeftEhresmannMonoid.mul_eq_self_iff_proj_le`,
  `PaperLib.Semigroup.LeftEhresmannMonoid.Projection.smul_mono_right`,
  `PaperLib.Semigroup.LeftEhresmannMonoid.sigmaCon`,
  `PaperLib.Semigroup.LeftEhresmannMonoid.IsReduced`,
  `PaperLib.Semigroup.LeftEhresmannMonoid.isReduced_sigmaQuotient`.
- `PaperLib.Semigroup.RelMonoid`, `PaperLib.Semigroup.PFunMonoid`,
  `PaperLib.InverseMonoid.instEhresmannMonoid`, `PaperLib.InverseMonoid.instRestrictionMonoid`.
- `PaperLib.Semigroup.LeftEhresmannMonoid.TNormalForm`,
  `PaperLib.Semigroup.LeftEhresmannMonoid.isSuffixNormal_iff_isAdjNormal`,
  `PaperLib.Semigroup.LeftEhresmannMonoid.TNormalForm.reduce`,
  `PaperLib.Semigroup.LeftEhresmannMonoid.TNormalForm.exists_tnormalForm_of_closure_eq_top`,
  `PaperLib.Semigroup.LeftEhresmannMonoid.IsUniqueTNormalForm`,
  `PaperLib.Semigroup.LeftEhresmannMonoid.IsUniqueTNormalForm.cT`,
  `PaperLib.Semigroup.LeftEhresmannMonoid.IsUniqueTNormalForm.quotientSigmaEquiv`.

## References

- M. J. J. Branco, G. M. S. Gomes, and V. A. R. Gould, *Ehresmann monoids*, J. Algebra (2015).
- G. M. S. Gomes and V. Gould, *Fundamental Ehresmann semigroups*, Semigroup Forum (2001).
- V. Gould, *Restriction and Ehresmann Semigroups*, Proc. Int. Conf. Algebra 2010 (2011).
- M. V. Lawson, *Semigroups and ordered categories. I. The reduced case*, J. Algebra (1991).
- J. R. B. Cockett and S. Lack, *Restriction categories I*, Theoret. Comput. Sci. (2002).
- J. M. Howie, *Fundamentals of Semigroup Theory*, Oxford University Press (1995).
- M. V. Lawson, *Inverse Semigroups: The Theory of Partial Symmetries*, World Scientific (1998).
-/

public section

namespace PaperLib

/-! ### 1. Least Congruence Identifying a Subset `PaperLib.Monoid.sigmaCon` -/

namespace Monoid
section SigmaCon
variable {M : Type*} [Monoid M]

/-- The least congruence on a monoid $M$ containing $E \times E$. -/
@[expose] def sigmaCon (E : Set M) : Con M := conGen fun a b ↦ a ∈ E ∧ b ∈ E
lemma sigmaCon_def (E : Set M) : sigmaCon E = conGen fun a b ↦ a ∈ E ∧ b ∈ E := rfl

theorem mem_sigmaCon_of_mem {E : Set M} {a b : M} (ha : a ∈ E) (hb : b ∈ E) : sigmaCon E a b :=
  ConGen.Rel.of a b ⟨ha, hb⟩

theorem sigmaCon_le_iff {E : Set M} {c : Con M} :
    sigmaCon E ≤ c ↔ ∀ ⦃a b : M⦄, a ∈ E → b ∈ E → c a b := by
  rw [sigmaCon_def, Con.conGen_le]
  exact ⟨fun h a b ha hb ↦ h a b ⟨ha, hb⟩, fun h a b ⟨ha, hb⟩ ↦ h ha hb⟩

/-- An elementary $E$-transition $c e d \to c f d$ with $e, f \in E$ in a monoid $M$. -/
@[expose] def SigmaStep (E : Set M) (a b : M) : Prop :=
  ∃ c d e f : M, e ∈ E ∧ f ∈ E ∧ a = c * e * d ∧ b = c * f * d
lemma sigmaStep_def (E : Set M) (a b : M) :
    SigmaStep E a b = ∃ c d e f : M, e ∈ E ∧ f ∈ E ∧ a = c * e * d ∧ b = c * f * d := rfl
@[grind =] theorem sigmaStep_iff {E : Set M} {a b : M} :
    SigmaStep E a b ↔ ∃ c d e f : M, e ∈ E ∧ f ∈ E ∧ a = c * e * d ∧ b = c * f * d := Iff.rfl

private lemma sigmaStep_symm {E : Set M} {a b : M} : SigmaStep E a b → SigmaStep E b a
  | ⟨c, d, e, f, he, hf, ha, hb⟩ => ⟨c, d, f, e, hf, he, hb, ha⟩

private lemma sigmaStep_mul_left {E : Set M} {u a b : M} :
    SigmaStep E a b → SigmaStep E (u * a) (u * b)
  | ⟨c, d, e, f, he, hf, ha, hb⟩ => ⟨u * c, d, e, f, he, hf,
      by rw [ha]; simp only [mul_assoc], by rw [hb]; simp only [mul_assoc]⟩

private lemma sigmaStep_mul_right {E : Set M} {v a b : M} :
    SigmaStep E a b → SigmaStep E (a * v) (b * v)
  | ⟨c, d, e, f, he, hf, ha, hb⟩ => ⟨c, d * v, e, f, he, hf,
      by rw [ha]; simp only [mul_assoc], by rw [hb]; simp only [mul_assoc]⟩

private lemma rtg_mul_left {E : Set M} {u a b : M} (h : Relation.ReflTransGen (SigmaStep E) a b) :
    Relation.ReflTransGen (SigmaStep E) (u * a) (u * b) :=
  h.rec .refl fun _ hs ih ↦ ih.tail (sigmaStep_mul_left hs)

private lemma rtg_mul_right {E : Set M} {v a b : M} (h : Relation.ReflTransGen (SigmaStep E) a b) :
    Relation.ReflTransGen (SigmaStep E) (a * v) (b * v) :=
  h.rec .refl fun _ hs ih ↦ ih.tail (sigmaStep_mul_right hs)

private lemma rtg_symm {E : Set M} {a b : M} (h : Relation.ReflTransGen (SigmaStep E) a b) :
    Relation.ReflTransGen (SigmaStep E) b a :=
  h.rec .refl fun _ hs ih ↦ (Relation.ReflTransGen.single (sigmaStep_symm hs)).trans ih

private def reflTransGenSigmaCon (E : Set M) : Con M where
  r := Relation.ReflTransGen (SigmaStep E)
  iseqv := ⟨fun _ ↦ .refl, rtg_symm, Relation.ReflTransGen.trans⟩
  mul' h₁ h₂ := (rtg_mul_right h₁).trans (rtg_mul_left h₂)

/-- Characterization of `PaperLib.Monoid.sigmaCon E` via reflexive-transitive `SigmaStep` chains. -/
theorem sigmaCon_iff_reflTransGen {E : Set M} {a b : M} :
    sigmaCon E a b ↔ Relation.ReflTransGen (SigmaStep E) a b := by
  refine ⟨fun h ↦ ((@sigmaCon_le_iff M _ E (reflTransGenSigmaCon E)).mpr fun x y hx hy ↦
    Relation.ReflTransGen.single ⟨1, 1, x, y, hx, hy, by simp, by simp⟩) h, fun h ↦ ?_⟩
  induction h with
  | refl => exact (sigmaCon E).refl a
  | tail _ hs ih =>
    obtain ⟨c, d, e, f, he, hf, rfl, rfl⟩ := hs
    exact (sigmaCon E).trans ih <| (sigmaCon E).mul
      ((sigmaCon E).mul ((sigmaCon E).refl c) (mem_sigmaCon_of_mem he hf)) ((sigmaCon E).refl d)

private lemma exists_chain_of_reflTransGen_sigmaStep {E : Set M} {a b : M}
    (h : Relation.ReflTransGen (SigmaStep E) a b) :
    a = b ∨ ∃ (n : ℕ) (c d e f : Fin (n + 1) → M), (∀ i : Fin (n + 1), e i ∈ E ∧ f i ∈ E) ∧
      a = c 0 * e 0 * d 0 ∧ (∀ i : Fin n, c i.castSucc * f i.castSucc * d i.castSucc =
        c i.succ * e i.succ * d i.succ) ∧ c ⟨n, Nat.lt_succ_self n⟩ *
        f ⟨n, Nat.lt_succ_self n⟩ * d ⟨n, Nat.lt_succ_self n⟩ = b := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact Or.inl rfl
  | @head _ _ hxy _ ih =>
    obtain ⟨c₀, d₀, e₀, f₀, he₀, hf₀, hx, hy⟩ := hxy
    rcases ih with rfl | ⟨n, c, d, e, f, hEF, hyc, hlink, hlast⟩
    · exact Or.inr ⟨0, fun _ ↦ c₀, fun _ ↦ d₀, fun _ ↦ e₀, fun _ ↦ f₀,
        fun _ ↦ ⟨he₀, hf₀⟩, hx, fun i ↦ Fin.elim0 i, hy.symm⟩
    · exact Or.inr ⟨n + 1, Fin.cons c₀ c, Fin.cons d₀ d, Fin.cons e₀ e, Fin.cons f₀ f,
        Fin.cases ⟨he₀, hf₀⟩ hEF, hx, Fin.cases (by simpa using hy.symm.trans hyc) hlink, hlast⟩

private lemma reflTransGen_sigmaStep_of_chain {E : Set M} {n : ℕ} {c d e f : Fin (n + 1) → M}
    (hEF : ∀ i : Fin (n + 1), e i ∈ E ∧ f i ∈ E) (hlink : ∀ i : Fin n,
      c i.castSucc * f i.castSucc * d i.castSucc = c i.succ * e i.succ * d i.succ) :
    Relation.ReflTransGen (SigmaStep E) (c 0 * e 0 * d 0)
      (c ⟨n, Nat.lt_succ_self n⟩ * f ⟨n, Nat.lt_succ_self n⟩ * d ⟨n, Nat.lt_succ_self n⟩) := by
  have hpref : ∀ k : ℕ, (hk : k ≤ n) → Relation.ReflTransGen (SigmaStep E) (c 0 * e 0 * d 0)
      (c ⟨k, Nat.lt_succ_of_le hk⟩ * f ⟨k, Nat.lt_succ_of_le hk⟩ *
        d ⟨k, Nat.lt_succ_of_le hk⟩) := by
    intro k; induction k with
    | zero => exact fun _ ↦ .single ⟨c 0, d 0, e 0, f 0, (hEF 0).1, (hEF 0).2, rfl, rfl⟩
    | succ k ih =>
      intro hk
      exact (ih (Nat.le_of_succ_le hk)).tail ⟨c ⟨k + 1, Nat.lt_succ_of_le hk⟩,
        d ⟨k + 1, Nat.lt_succ_of_le hk⟩, e ⟨k + 1, Nat.lt_succ_of_le hk⟩,
        f ⟨k + 1, Nat.lt_succ_of_le hk⟩, (hEF ⟨k + 1, Nat.lt_succ_of_le hk⟩).1,
        (hEF ⟨k + 1, Nat.lt_succ_of_le hk⟩).2, hlink ⟨k, hk⟩, rfl⟩
  exact hpref n (Nat.le_refl n)

/-- Explicit finite-chain characterization of `PaperLib.Monoid.sigmaCon E`. -/
theorem sigmaCon_iff_exists_chain {E : Set M} {a b : M} :
    sigmaCon E a b ↔
      a = b ∨ ∃ (n : ℕ) (c d e f : Fin (n + 1) → M),
        (∀ i : Fin (n + 1), e i ∈ E ∧ f i ∈ E) ∧ a = c 0 * e 0 * d 0 ∧
          (∀ i : Fin n, c i.castSucc * f i.castSucc * d i.castSucc =
            c i.succ * e i.succ * d i.succ) ∧
          c ⟨n, Nat.lt_succ_self n⟩ * f ⟨n, Nat.lt_succ_self n⟩ *
            d ⟨n, Nat.lt_succ_self n⟩ = b := by
  rw [sigmaCon_iff_reflTransGen]
  exact ⟨exists_chain_of_reflTransGen_sigmaStep, fun h ↦ by
    rcases h with rfl | ⟨n, c, d, e, f, hEF, rfl, hlink, rfl⟩
    · exact .refl
    · exact reflTransGen_sigmaStep_of_chain hEF hlink⟩

end SigmaCon
end Monoid

/-! ### 2. Left/Right Ehresmann and Restriction Typeclasses -/

namespace Semigroup

/-- Typeclass providing the left projection unary operation `lproj` ($x \mapsto x^+$). -/
class LeftProj (M : Type*) where
  /-- The left projection unary operation $x \mapsto x^+$. -/
  lproj : M → M
/-- Typeclass providing the right projection unary operation `rproj` ($x \mapsto x^*$). -/
class RightProj (M : Type*) where
  /-- The right projection unary operation $x \mapsto x^*$. -/
  rproj : M → M
export LeftProj (lproj)
export RightProj (rproj)

/-- A *left Ehresmann semigroup* $(S, \cdot, +)$. -/
class LeftEhresmannSemigroup (S : Type*) [Semigroup S] extends LeftProj S where
  lproj_mul_self (x : S) : lproj x * x = x
  lproj_mul_lproj (x y : S) : lproj (lproj x * lproj y) = lproj x * lproj y
  lproj_comm (x y : S) : lproj x * lproj y = lproj y * lproj x
  lproj_mul (x y : S) : lproj (x * y) = lproj (x * lproj y)

/-- A *left Ehresmann monoid* $(M, \cdot, 1, +)$. -/
class LeftEhresmannMonoid (M : Type*) [Monoid M] extends LeftEhresmannSemigroup M

/-- A *right Ehresmann semigroup* $(S, \cdot, *)$. -/
class RightEhresmannSemigroup (S : Type*) [Semigroup S] extends RightProj S where
  mul_rproj_self (x : S) : x * rproj x = x
  rproj_mul_rproj (x y : S) : rproj (rproj x * rproj y) = rproj x * rproj y
  rproj_comm (x y : S) : rproj x * rproj y = rproj y * rproj x
  mul_rproj (x y : S) : rproj (x * y) = rproj (rproj x * y)

/-- A *right Ehresmann monoid* $(M, \cdot, 1, *)$. -/
class RightEhresmannMonoid (M : Type*) [Monoid M] extends RightEhresmannSemigroup M

/-- An *Ehresmann semigroup* $(S, \cdot, +, *)$ satisfying $(x^*)^+ = x^*$ and $(x^+)^* = x^+$. -/
class EhresmannSemigroup (S : Type*) [Semigroup S] extends
    LeftEhresmannSemigroup S, RightEhresmannSemigroup S where
  lproj_rproj (x : S) : lproj (rproj x) = rproj x
  rproj_lproj (x : S) : rproj (lproj x) = lproj x

/-- An *Ehresmann monoid* $(M, \cdot, 1, +, *)$. -/
class EhresmannMonoid (M : Type*) [Monoid M] extends
    LeftEhresmannMonoid M, RightEhresmannMonoid M, EhresmannSemigroup M

/-- A *left restriction semigroup* satisfying $x y^+ = (x y)^+ x$. -/
class LeftRestrictionSemigroup (S : Type*) [Semigroup S] extends LeftEhresmannSemigroup S where
  lproj_ample (x y : S) : x * lproj y = lproj (x * y) * x

/-- A *left restriction monoid*. -/
class LeftRestrictionMonoid (M : Type*) [Monoid M] extends
    LeftEhresmannMonoid M, LeftRestrictionSemigroup M

/-- A *right restriction semigroup* satisfying $y^* x = x (y x)^*$. -/
class RightRestrictionSemigroup (S : Type*) [Semigroup S] extends RightEhresmannSemigroup S where
  rproj_ample (x y : S) : rproj y * x = x * rproj (y * x)

/-- A *right restriction monoid*. -/
class RightRestrictionMonoid (M : Type*) [Monoid M] extends
    RightEhresmannMonoid M, RightRestrictionSemigroup M

/-- A *restriction monoid* (both left and right restriction). -/
class RestrictionMonoid (M : Type*) [Monoid M] extends
    EhresmannMonoid M, LeftRestrictionMonoid M, RightRestrictionMonoid M

/-- Pull back `LeftEhresmannSemigroup` along an injective homomorphism preserving `lproj`. -/
@[expose, instance_reducible]
def LeftEhresmannSemigroup.ofInjective {S T : Type*} [Semigroup S] [LeftProj S]
    [Semigroup T] [LeftEhresmannSemigroup T] (f : S →ₙ* T) (hf : Function.Injective f)
    (hl : ∀ x : S, f (lproj x) = lproj (f x)) : LeftEhresmannSemigroup S where
  lproj_mul_self x := hf <| by rw [map_mul, hl, LeftEhresmannSemigroup.lproj_mul_self]
  lproj_mul_lproj x y := hf <| by
    rw [hl, map_mul, hl, hl, LeftEhresmannSemigroup.lproj_mul_lproj]
  lproj_comm x y := hf <| by rw [map_mul, map_mul, hl, hl, LeftEhresmannSemigroup.lproj_comm]
  lproj_mul x y := hf <| by
    rw [hl, map_mul, LeftEhresmannSemigroup.lproj_mul, ← hl, ← map_mul, ← hl]

/-- Pull back `LeftEhresmannMonoid` along an injective monoid hom preserving `lproj`. -/
@[expose, instance_reducible]
def LeftEhresmannMonoid.ofInjective {M N : Type*} [Monoid M] [LeftProj M]
    [Monoid N] [LeftEhresmannMonoid N] (f : M →* N) (hf : Function.Injective f)
    (hl : ∀ x : M, f (lproj x) = lproj (f x)) : LeftEhresmannMonoid M :=
  let h := LeftEhresmannSemigroup.ofInjective f.toMulHom hf hl
  { lproj_mul_self := h.lproj_mul_self, lproj_mul_lproj := h.lproj_mul_lproj,
    lproj_comm := h.lproj_comm, lproj_mul := h.lproj_mul }

/-- Pull back `RightEhresmannSemigroup` along an injective homomorphism preserving `rproj`. -/
@[expose, instance_reducible]
def RightEhresmannSemigroup.ofInjective {S T : Type*} [Semigroup S] [RightProj S]
    [Semigroup T] [RightEhresmannSemigroup T] (f : S →ₙ* T) (hf : Function.Injective f)
    (hr : ∀ x : S, f (rproj x) = rproj (f x)) : RightEhresmannSemigroup S where
  mul_rproj_self x := hf <| by rw [map_mul, hr, RightEhresmannSemigroup.mul_rproj_self]
  rproj_mul_rproj x y := hf <| by
    rw [hr, map_mul, hr, hr, RightEhresmannSemigroup.rproj_mul_rproj]
  rproj_comm x y := hf <| by rw [map_mul, map_mul, hr, hr, RightEhresmannSemigroup.rproj_comm]
  mul_rproj x y := hf <| by
    rw [hr, map_mul, RightEhresmannSemigroup.mul_rproj, ← hr, ← map_mul, ← hr]

/-- Pull back `RightEhresmannMonoid` along an injective monoid hom preserving `rproj`. -/
@[expose, instance_reducible]
def RightEhresmannMonoid.ofInjective {M N : Type*} [Monoid M] [RightProj M]
    [Monoid N] [RightEhresmannMonoid N] (f : M →* N) (hf : Function.Injective f)
    (hr : ∀ x : M, f (rproj x) = rproj (f x)) : RightEhresmannMonoid M :=
  let h := RightEhresmannSemigroup.ofInjective f.toMulHom hf hr
  { mul_rproj_self := h.mul_rproj_self, rproj_mul_rproj := h.rproj_mul_rproj,
    rproj_comm := h.rproj_comm, mul_rproj := h.mul_rproj }

/-! ### 3. Folklore Identities, Projections Semilattice, Natural Action, and Reducedness -/

section SemigroupLemmas
section Left
variable {S : Type*} [Semigroup S] [LeftEhresmannSemigroup S]

@[simp, grind =] theorem lproj_mul_self (x : S) : lproj x * x = x :=
  LeftEhresmannSemigroup.lproj_mul_self x
@[grind =] theorem lproj_mul_lproj (x y : S) :
    lproj (lproj x * lproj y) = lproj x * lproj y := LeftEhresmannSemigroup.lproj_mul_lproj x y
theorem lproj_comm (x y : S) : lproj x * lproj y = lproj y * lproj x :=
  LeftEhresmannSemigroup.lproj_comm x y
theorem lproj_mul (x y : S) : lproj (x * y) = lproj (x * lproj y) :=
  LeftEhresmannSemigroup.lproj_mul x y
@[simp, grind =] theorem lproj_lproj (x : S) : lproj (lproj x) = lproj x := by
  have h1 := lproj_mul_self (lproj x); have h2 := lproj_mul_lproj (lproj x) x; rwa [h1] at h2
@[simp, grind =] theorem lproj_mul_lproj_self (x : S) : lproj x * lproj x = lproj x := by
  conv_lhs => arg 1; rw [← lproj_lproj x]
  exact lproj_mul_self (lproj x)
theorem lproj_isIdempotentElem (x : S) : IsIdempotentElem (lproj x) := lproj_mul_lproj_self x
theorem lproj_mul_left_congr {a b : S} (h : lproj a = lproj b) (c : S) :
    lproj (c * a) = lproj (c * b) := by rw [lproj_mul, h, ← lproj_mul]
@[simp, grind =] theorem lproj_lproj_mul (x y : S) : lproj (lproj x * y) = lproj x * lproj y := by
  rw [lproj_mul, lproj_mul_lproj]
theorem lproj_mul_lproj_eq_of_mul_eq {a b : S} (h : lproj b * a = a) :
    lproj a * lproj b = lproj a := by
  rw [lproj_comm]; calc lproj b * lproj a = lproj (lproj b * a) := (lproj_lproj_mul b a).symm
    _ = lproj a := by rw [h]
end Left

section Right
variable {S : Type*} [Semigroup S] [RightEhresmannSemigroup S]

@[simp, grind =] theorem mul_rproj_self (x : S) : x * rproj x = x :=
  RightEhresmannSemigroup.mul_rproj_self x
@[grind =] theorem rproj_mul_rproj (x y : S) :
    rproj (rproj x * rproj y) = rproj x * rproj y := RightEhresmannSemigroup.rproj_mul_rproj x y
theorem rproj_comm (x y : S) : rproj x * rproj y = rproj y * rproj x :=
  RightEhresmannSemigroup.rproj_comm x y
theorem mul_rproj (x y : S) : rproj (x * y) = rproj (rproj x * y) :=
  RightEhresmannSemigroup.mul_rproj x y
@[simp, grind =] theorem rproj_rproj (x : S) : rproj (rproj x) = rproj x := by
  have h1 := mul_rproj_self (rproj x); have h2 := rproj_mul_rproj x (rproj x); rwa [h1] at h2
@[simp, grind =] theorem rproj_mul_rproj_self (x : S) : rproj x * rproj x = rproj x := by
  conv_lhs => arg 2; rw [← rproj_rproj x]
  exact mul_rproj_self (rproj x)
theorem rproj_isIdempotentElem (x : S) : IsIdempotentElem (rproj x) := rproj_mul_rproj_self x
theorem rproj_mul_right_congr {a b : S} (h : rproj a = rproj b) (c : S) :
    rproj (a * c) = rproj (b * c) := by rw [mul_rproj, h, ← mul_rproj]
@[simp, grind =] theorem rproj_mul_rproj_right (x y : S) :
    rproj (x * rproj y) = rproj x * rproj y := by rw [mul_rproj, rproj_mul_rproj]
end Right
end SemigroupLemmas

namespace LeftEhresmannMonoid
@[grind =] theorem lproj_one {M : Type*} [Monoid M] [LeftEhresmannMonoid M] :
    lproj (1 : M) = 1 := by
  simpa only [mul_one] using lproj_mul_self (1 : M)

/-- The submonoid of projections $E = \{a^+ \mid a \in M\}$ of a left Ehresmann monoid $M$. -/
@[expose] def projections (M : Type*) [Monoid M] [LeftEhresmannMonoid M] : Submonoid M where
  carrier := Set.range lproj; one_mem' := ⟨1, lproj_one⟩
  mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨lproj a * lproj b, lproj_mul_lproj a b⟩

lemma projections_def (M : Type*) [Monoid M] [LeftEhresmannMonoid M] :
    (projections M : Set M) = Set.range lproj := rfl
section Projections
variable {M : Type*} [Monoid M] [LeftEhresmannMonoid M]
@[grind =] theorem mem_projections_iff {e : M} : e ∈ projections M ↔ ∃ a : M, lproj a = e :=
  Iff.rfl
theorem mem_projections_iff_lproj_eq {e : M} : e ∈ projections M ↔ lproj e = e :=
  ⟨fun ⟨a, ha⟩ ↦ by rw [← ha, lproj_lproj], fun h ↦ ⟨e, h⟩⟩
theorem lproj_mem_projections (a : M) : lproj a ∈ projections M := ⟨a, rfl⟩
@[simp] theorem lproj_eq_self {e : M} (he : e ∈ projections M) : lproj e = e :=
  mem_projections_iff_lproj_eq.mp he
theorem isIdempotentElem_of_mem_projections {e : M} (he : e ∈ projections M) :
    IsIdempotentElem e := by obtain ⟨a, rfl⟩ := he; exact lproj_isIdempotentElem a
theorem mul_comm_of_mem_projections {e f : M} (he : e ∈ projections M) (hf : f ∈ projections M) :
    e * f = f * e := by obtain ⟨a, rfl⟩ := he; obtain ⟨b, rfl⟩ := hf; exact lproj_comm a b
instance instCommMonoidProjections : CommMonoid (projections M) where
  mul_comm e f := Subtype.ext (mul_comm_of_mem_projections e.2 f.2)
end Projections

/-- Dedicated wrapper type for the meet-semilattice $E = \{a^+ \mid a \in M\}$ ordered by
$e \le f \iff e f = e$. -/
@[ext]
structure Projection (M : Type*) [Monoid M] [LeftEhresmannMonoid M] where
  /-- The underlying element of `M`. -/
  val : M
  mem : val ∈ projections M

namespace Projection
variable {M : Type*} [Monoid M] [LeftEhresmannMonoid M]
/-- Coercion from `Projection M` to the ambient monoid `M`. -/
@[expose, coe] def coe (e : Projection M) : M := e.val
instance instCoeOut : CoeOut (Projection M) M := ⟨coe⟩
@[simp] lemma coe_mk (x : M) (hx : x ∈ projections M) : ((⟨x, hx⟩ : Projection M) : M) = x := rfl
theorem coe_mem (e : Projection M) : (e : M) ∈ projections M := e.mem
theorem coe_injective : Function.Injective (coe (M := M)) := fun _ _ h ↦ Projection.ext h
@[simp] theorem coe_inj {e f : Projection M} : (e : M) = (f : M) ↔ e = f := coe_injective.eq_iff

instance instMul : Mul (Projection M) :=
  ⟨fun e f ↦ ⟨(e : M) * (f : M), (projections M).mul_mem e.mem f.mem⟩⟩
instance instOne : One (Projection M) := ⟨⟨1, (projections M).one_mem⟩⟩
@[simp, norm_cast] theorem coe_mul (e f : Projection M) :
    ((e * f : Projection M) : M) = (e : M) * (f : M) := rfl
@[simp, norm_cast] theorem coe_one : ((1 : Projection M) : M) = 1 := rfl

instance instCommMonoid : CommMonoid (Projection M) where
  mul_assoc e f g := Projection.ext (mul_assoc (e : M) (f : M) (g : M))
  one_mul e := Projection.ext (one_mul (e : M))
  mul_one e := Projection.ext (mul_one (e : M))
  mul_comm e f := Projection.ext (mul_comm_of_mem_projections e.mem f.mem)

@[simp] theorem mul_self (e : Projection M) : e * e = e :=
  Projection.ext (isIdempotentElem_of_mem_projections e.mem).eq
@[simp] theorem coe_mul_self (e : Projection M) : (e : M) * (e : M) = (e : M) :=
  (isIdempotentElem_of_mem_projections e.mem).eq
@[simp] theorem lproj_coe (e : Projection M) : lproj (e : M) = (e : M) := lproj_eq_self e.mem

instance instSemilatticeInf : SemilatticeInf (Projection M) where
  le e f := e * f = e; le_refl := mul_self
  le_trans _ _ _ hef hfg := by rw [← hef, mul_assoc, hfg]
  le_antisymm _ _ hef hfe := by rw [← hef, mul_comm, hfe]
  inf e f := e * f
  inf_le_left e f := by rw [mul_assoc, mul_comm f e, ← mul_assoc, mul_self]
  inf_le_right e f := by rw [mul_assoc, mul_self]
  le_inf _ _ _ hef hfg := by rw [← mul_assoc]; change _ = _ at hef hfg; rw [hef, hfg]

instance instOrderTop : OrderTop (Projection M) where top := 1; le_top e := mul_one e

lemma le_def (e f : Projection M) : (e ≤ f) = (e * f = e) := rfl
@[simp, grind =] theorem le_iff_coe_mul_eq {e f : Projection M} :
    e ≤ f ↔ (e : M) * (f : M) = (e : M) := coe_inj.symm
@[simp, grind =] theorem inf_eq_mul (e f : Projection M) : e ⊓ f = e * f := rfl
@[simp, norm_cast] theorem coe_inf (e f : Projection M) :
    ((e ⊓ f : Projection M) : M) = (e : M) * (f : M) := rfl
@[simp, grind =] theorem top_eq_one : (⊤ : Projection M) = 1 := rfl
@[simp, norm_cast] theorem coe_top : ((⊤ : Projection M) : M) = 1 := rfl
theorem le_one (e : Projection M) : e ≤ 1 := le_top

/-- Canonical monoid isomorphism between `Projection M` and `projections M`. -/
@[expose] def equivProjections : Projection M ≃* projections M where
  toFun e := ⟨e.coe, e.mem⟩; invFun e := ⟨e.1, e.2⟩
  left_inv _ := rfl; right_inv _ := rfl; map_mul' _ _ := rfl

theorem mul_lt_right_of_not_le {e f : Projection M} (h : ¬ f ≤ e) : e * f < f := by
  refine lt_of_le_of_ne (inf_le_right (a := e) (b := f)) fun heq ↦ h ?_
  change f * e = f; rw [mul_comm]; exact heq
end Projection
section ProjApi
variable {M : Type*} [Monoid M] [LeftEhresmannMonoid M]
/-- The canonical map $a \mapsto a^+$ landing in `Projection M`. -/
@[expose] def proj (a : M) : Projection M := ⟨lproj a, lproj_mem_projections a⟩
lemma proj_def (a : M) : proj a = ⟨lproj a, lproj_mem_projections a⟩ := rfl
@[simp, norm_cast, grind =] theorem coe_proj (a : M) :
    ((proj a : Projection M) : M) = lproj a := rfl
@[simp] theorem proj_one : proj (1 : M) = 1 := Projection.ext lproj_one
@[simp] theorem proj_coe (e : Projection M) : proj (e : M) = e := Projection.ext e.lproj_coe
theorem proj_mul (a b : M) : proj (a * b) = proj (a * (proj b : M)) :=
  Projection.ext (lproj_mul a b)
@[simp] theorem proj_coe_mul (e : Projection M) (a : M) : proj ((e : M) * a) = e * proj a :=
  Projection.coe_injective <| by
    rw [coe_proj, Projection.coe_mul, coe_proj, lproj_mul, ← e.lproj_coe, lproj_mul_lproj,
      e.lproj_coe]
/-- Characterization of projection left identities: $e a = a \iff a^+ \le e$. -/
theorem mul_eq_self_iff_proj_le {a : M} {e : Projection M} : (e : M) * a = a ↔ proj a ≤ e := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [Projection.le_iff_coe_mul_eq, coe_proj,
      mul_comm_of_mem_projections (lproj_mem_projections a) e.coe_mem]
    have hmul : lproj ((e : M) * a) = (e : M) * lproj a := by
      rw [← coe_proj, proj_coe_mul, Projection.coe_mul, coe_proj]
    rw [← hmul, h]
  · rw [Projection.le_iff_coe_mul_eq, coe_proj,
      mul_comm_of_mem_projections (lproj_mem_projections a) e.coe_mem] at h
    calc (e : M) * a = ((e : M) * lproj a) * a := by rw [mul_assoc, lproj_mul_self]
      _ = lproj a * a := by rw [h]
      _ = a := lproj_mul_self a
theorem coe_mul_eq_of_proj_le {e : Projection M} {a : M} (h : proj a ≤ e) : (e : M) * a = a :=
  mul_eq_self_iff_proj_le.mpr h
theorem proj_le_proj_of_mul_eq {a b : M} (h : lproj b * a = a) : proj a ≤ proj b :=
  mul_eq_self_iff_proj_le.mp h
theorem proj_mul_le_left (a b : M) : proj (a * b) ≤ proj a :=
  mul_eq_self_iff_proj_le.mp (by rw [← mul_assoc, coe_proj, lproj_mul_self])
theorem proj_mul_eq_of_le_proj {e : Projection M} {x : M} (h : e ≤ proj x) :
    proj ((e : M) * x) = e := by rw [proj_coe_mul]; exact inf_eq_left.mpr h
/-- Natural left action $(a, e) \mapsto (a e)^+$ of $M$ on `Projection M`. -/
instance Projection.instMulAction : MulAction M (Projection M) where
  smul a e := proj (a * (e : M))
  one_smul e := Projection.ext (by change lproj (1 * (e : M)) = (e : M); rw [one_mul, e.lproj_coe])
  mul_smul a b e := Projection.ext (by
    change lproj (a * b * (e : M)) = lproj (a * lproj (b * (e : M))); rw [mul_assoc, lproj_mul])
@[grind =] theorem Projection.smul_def (a : M) (e : Projection M) :
    a • e = proj (a * (e : M)) := rfl
@[simp, norm_cast] theorem Projection.coe_smul (a : M) (e : Projection M) :
    ((a • e : Projection M) : M) = lproj (a * (e : M)) := rfl
/-- The natural left action of $M$ on `Projection M` is order-preserving. -/
theorem Projection.smul_mono_right (a : M) : Monotone fun e : Projection M ↦ a • e := by
  intro e f hef
  rw [Projection.le_iff_coe_mul_eq, mul_comm_of_mem_projections e.coe_mem f.coe_mem] at hef
  have hact : (a • f : Projection M).coe * (a * (e : M)) = a * (e : M) := by
    calc lproj (a * (f : M)) * (a * (e : M))
        = lproj (a * (f : M)) * (a * ((f : M) * (e : M))) := by rw [hef]
      _ = (lproj (a * (f : M)) * (a * (f : M))) * (e : M) := by simp only [mul_assoc]
      _ = (a * (f : M)) * (e : M) := by rw [lproj_mul_self]
      _ = a * (e : M) := by rw [mul_assoc, hef]
  exact mul_eq_self_iff_proj_le.mp hact
theorem Projection.submonoid_smul_mono_right (T : Submonoid M) (t : T) :
    Monotone fun e : Projection M ↦ t • e := Projection.smul_mono_right (t : M)
end ProjApi

/-- Congruence $\sigma = \sigma_E$ of a left Ehresmann monoid $M$. -/
@[expose] def sigmaCon (M : Type*) [Monoid M] [LeftEhresmannMonoid M] : Con M :=
  Monoid.sigmaCon (projections M : Set M)
lemma sigmaCon_def (M : Type*) [Monoid M] [LeftEhresmannMonoid M] :
    sigmaCon M = Monoid.sigmaCon (projections M : Set M) := rfl
section Sigma
variable {M : Type*} [Monoid M] [LeftEhresmannMonoid M]
theorem sigmaCon_le_iff {c : Con M} :
    sigmaCon M ≤ c ↔ ∀ ⦃e f : M⦄, e ∈ projections M → f ∈ projections M → c e f :=
  Monoid.sigmaCon_le_iff
theorem sigmaCon_le_iff_rel_one {c : Con M} :
    sigmaCon M ≤ c ↔ ∀ ⦃e : M⦄, e ∈ projections M → c e 1 :=
  ⟨fun h _ he ↦ h (Monoid.mem_sigmaCon_of_mem he (projections M).one_mem),
    fun h ↦ sigmaCon_le_iff.mpr fun _ _ he hf ↦ c.trans (h he) (c.symm (h hf))⟩
theorem sigmaCon_lproj_lproj (a b : M) : sigmaCon M (lproj a) (lproj b) :=
  Monoid.mem_sigmaCon_of_mem (lproj_mem_projections a) (lproj_mem_projections b)
theorem sigmaCon_mem_projections_one {e : M} (he : e ∈ projections M) : sigmaCon M e 1 :=
  Monoid.mem_sigmaCon_of_mem he (projections M).one_mem
theorem sigmaCon_lproj {a b : M} : sigmaCon M a b → sigmaCon M (lproj a) (lproj b) :=
  fun _ ↦ sigmaCon_lproj_lproj a b
instance instLeftProjSigmaQuotient : LeftProj (sigmaCon M).Quotient where
  lproj q := Quotient.liftOn' q (fun a ↦ ((lproj a : M) : (sigmaCon M).Quotient))
    fun a b _ ↦ (Con.eq (sigmaCon M)).mpr (sigmaCon_lproj_lproj a b)
@[simp, grind =] theorem lproj_quotient_mk (a : M) :
    lproj (a : (sigmaCon M).Quotient) = ((lproj a : M) : (sigmaCon M).Quotient) := rfl
instance instLeftEhresmannMonoidSigmaQuotient : LeftEhresmannMonoid (sigmaCon M).Quotient where
  lproj_mul_self q := Con.induction_on q fun a ↦ by simp [← Con.coe_mul]
  lproj_mul_lproj q₁ q₂ := Con.induction_on₂ q₁ q₂ fun a b ↦ by simp [← Con.coe_mul]
  lproj_comm q₁ q₂ := Con.induction_on₂ q₁ q₂ fun a b ↦ by simp [← Con.coe_mul, lproj_comm]
  lproj_mul q₁ q₂ := Con.induction_on₂ q₁ q₂ fun a b ↦ by simp [← Con.coe_mul, lproj_mul]
@[simp] theorem lproj_quotient_eq_one (q : (sigmaCon M).Quotient) : lproj q = 1 :=
  Con.induction_on q fun a ↦ (Con.eq _).mpr (sigmaCon_mem_projections_one (lproj_mem_projections a))
end Sigma

/-- A left Ehresmann monoid is *reduced* if its only projection is $1$. -/
@[expose] def IsReduced (M : Type*) [Monoid M] [LeftEhresmannMonoid M] : Prop :=
  ∀ e ∈ projections M, e = 1
lemma isReduced_def (M : Type*) [Monoid M] [LeftEhresmannMonoid M] :
    IsReduced M = ∀ e ∈ projections M, e = 1 := rfl
@[grind =] theorem isReduced_iff {M : Type*} [Monoid M] [LeftEhresmannMonoid M] :
    IsReduced M ↔ ∀ e ∈ projections M, e = 1 := Iff.rfl
theorem isReduced_iff_forall_lproj_eq_one {M : Type*} [Monoid M] [LeftEhresmannMonoid M] :
    IsReduced M ↔ ∀ a : M, lproj a = 1 :=
  ⟨fun h a ↦ h (lproj a) (lproj_mem_projections a), fun h _ ⟨a, ha⟩ ↦ ha ▸ h a⟩
theorem isReduced_sigmaQuotient {M : Type*} [Monoid M] [LeftEhresmannMonoid M] :
    IsReduced (sigmaCon M).Quotient :=
  isReduced_iff_forall_lproj_eq_one.mpr lproj_quotient_eq_one
end LeftEhresmannMonoid

namespace RightEhresmannMonoid
@[grind =] theorem rproj_one {M : Type*} [Monoid M] [RightEhresmannMonoid M] :
    rproj (1 : M) = 1 := by
  simpa only [one_mul] using mul_rproj_self (1 : M)
/-- The submonoid of projections $E = \{a^* \mid a \in M\}$ of a right Ehresmann monoid $M$. -/
@[expose] def projections (M : Type*) [Monoid M] [RightEhresmannMonoid M] : Submonoid M where
  carrier := Set.range rproj; one_mem' := ⟨1, rproj_one⟩
  mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨rproj a * rproj b, rproj_mul_rproj a b⟩
@[grind =] theorem mem_projections_iff {M : Type*} [Monoid M] [RightEhresmannMonoid M] {e : M} :
    e ∈ projections M ↔ ∃ a : M, rproj a = e := Iff.rfl
@[simp] theorem rproj_eq_self {M : Type*} [Monoid M] [RightEhresmannMonoid M] {e : M}
    (he : e ∈ projections M) : rproj e = e := by obtain ⟨a, rfl⟩ := he; exact rproj_rproj a
/-- Congruence $\sigma = \sigma_E$ of a right Ehresmann monoid $M$. -/
@[expose] def sigmaCon (M : Type*) [Monoid M] [RightEhresmannMonoid M] : Con M :=
  Monoid.sigmaCon (projections M : Set M)
/-- A right Ehresmann monoid is *reduced* if its only projection is $1$. -/
@[expose] def IsReduced (M : Type*) [Monoid M] [RightEhresmannMonoid M] : Prop :=
  ∀ e ∈ projections M, e = 1
end RightEhresmannMonoid

namespace EhresmannMonoid
section Basic
variable {M : Type*} [Monoid M] [EhresmannMonoid M]

theorem leftProjections_eq_rightProjections :
    LeftEhresmannMonoid.projections M = RightEhresmannMonoid.projections M := by
  ext e; exact ⟨fun ⟨a, ha⟩ ↦ ⟨lproj a, ha ▸ EhresmannSemigroup.rproj_lproj a⟩,
    fun ⟨a, ha⟩ ↦ ⟨rproj a, ha ▸ EhresmannSemigroup.lproj_rproj a⟩⟩

theorem leftSigmaCon_eq_rightSigmaCon :
    LeftEhresmannMonoid.sigmaCon M = RightEhresmannMonoid.sigmaCon M := by
  simp only [LeftEhresmannMonoid.sigmaCon, RightEhresmannMonoid.sigmaCon,
    leftProjections_eq_rightProjections]

theorem isReduced_iff_rightIsReduced :
    LeftEhresmannMonoid.IsReduced M ↔ RightEhresmannMonoid.IsReduced M := by
  simp only [LeftEhresmannMonoid.IsReduced, RightEhresmannMonoid.IsReduced,
    leftProjections_eq_rightProjections]

instance instRightProjSigmaQuotient : RightProj (LeftEhresmannMonoid.sigmaCon M).Quotient where
  rproj q := Quotient.liftOn' q
    (fun a ↦ ((rproj a : M) : (LeftEhresmannMonoid.sigmaCon M).Quotient))
    fun a b _ ↦ (Con.eq (LeftEhresmannMonoid.sigmaCon M)).mpr <| by
      rw [leftSigmaCon_eq_rightSigmaCon]; exact Monoid.mem_sigmaCon_of_mem ⟨a, rfl⟩ ⟨b, rfl⟩

private lemma rproj_qmk (a : M) :
    rproj (a : (LeftEhresmannMonoid.sigmaCon M).Quotient) = ((rproj a : M) : _) := rfl

instance instRightEhresmannMonoidSigmaQuotient :
    RightEhresmannMonoid (LeftEhresmannMonoid.sigmaCon M).Quotient where
  mul_rproj_self q := Con.induction_on q fun a ↦ by simp [rproj_qmk, ← Con.coe_mul]
  rproj_mul_rproj q₁ q₂ := Con.induction_on₂ q₁ q₂ fun a b ↦ by simp [rproj_qmk, ← Con.coe_mul]
  rproj_comm q₁ q₂ := Con.induction_on₂ q₁ q₂ fun a b ↦ by
    simp [rproj_qmk, ← Con.coe_mul, rproj_comm]
  mul_rproj q₁ q₂ := Con.induction_on₂ q₁ q₂ fun a b ↦ by simp [rproj_qmk, ← Con.coe_mul, mul_rproj]

instance instEhresmannMonoidSigmaQuotient :
    EhresmannMonoid (LeftEhresmannMonoid.sigmaCon M).Quotient where
  lproj_rproj q := Con.induction_on q fun a ↦ by
    rw [rproj_qmk, LeftEhresmannMonoid.lproj_quotient_mk, EhresmannSemigroup.lproj_rproj]
  rproj_lproj q := Con.induction_on q fun a ↦ by
    rw [LeftEhresmannMonoid.lproj_quotient_mk, rproj_qmk, EhresmannSemigroup.rproj_lproj]

end Basic
end EhresmannMonoid

/-! ### 4. Canonical Models: Binary Relations, Partial Functions, and Inverse Monoids -/

section Models
open scoped SetRel

/-- Monoid of binary relations on `X` under left-to-right relational composition `○`. -/
@[ext] structure RelMonoid (X : Type*) where
  /-- The underlying binary relation on `X`. -/
  toRel : SetRel X X

namespace RelMonoid
variable {X : Type*}

instance instMul : Mul (RelMonoid X) := ⟨fun R S ↦ ⟨R.toRel ○ S.toRel⟩⟩

instance instOne : One (RelMonoid X) := ⟨⟨SetRel.id⟩⟩

@[simp, grind =] theorem toRel_mul (R S : RelMonoid X) : (R * S).toRel = R.toRel ○ S.toRel := rfl

@[simp, grind =] theorem toRel_one : (1 : RelMonoid X).toRel = SetRel.id := rfl

instance instMonoid : Monoid (RelMonoid X) where
  mul_assoc _ _ _ := RelMonoid.ext (SetRel.comp_assoc _ _ _)
  one_mul _ := RelMonoid.ext (SetRel.id_comp _); mul_one _ := RelMonoid.ext (SetRel.comp_id _)

instance instLeftProj : LeftProj (RelMonoid X) := ⟨fun R ↦ ⟨{(a, b) | a = b ∧ a ∈ R.toRel.dom}⟩⟩

instance instRightProj : RightProj (RelMonoid X) := ⟨fun R ↦ ⟨{(a, b) | a = b ∧ a ∈ R.toRel.cod}⟩⟩

@[simp, grind =] theorem mem_toRel_lproj {R : RelMonoid X} {a b : X} :
    (a, b) ∈ (lproj R).toRel ↔ a = b ∧ a ∈ R.toRel.dom := Iff.rfl

@[simp, grind =] theorem mem_toRel_rproj {R : RelMonoid X} {a b : X} :
    (a, b) ∈ (rproj R).toRel ↔ a = b ∧ a ∈ R.toRel.cod := Iff.rfl

instance instLeftEhresmannMonoid : LeftEhresmannMonoid (RelMonoid X) where
  lproj_mul_self R := RelMonoid.ext <| by
    ext ⟨a, b⟩; simp only [toRel_mul, SetRel.mem_comp, mem_toRel_lproj]
    exact ⟨fun ⟨_, ⟨hac, _⟩, hcb⟩ ↦ hac ▸ hcb, fun hab ↦ ⟨a, ⟨rfl, ⟨b, hab⟩⟩, hab⟩⟩
  lproj_mul_lproj R S := RelMonoid.ext <| by
    ext ⟨a, b⟩; simp only [mem_toRel_lproj, toRel_mul, SetRel.mem_dom, SetRel.mem_comp]
    refine ⟨?_, ?_⟩
    · rintro ⟨hab, _, c, ⟨hac, hR⟩, hcx, hS⟩; cases hab; cases hac; cases hcx
      exact ⟨_, ⟨rfl, hR⟩, rfl, hS⟩
    · rintro ⟨_, ⟨hac, hR⟩, hcb, hS⟩; cases hac; cases hcb; exact ⟨rfl, _, _, ⟨rfl, hR⟩, rfl, hS⟩
  lproj_comm R S := RelMonoid.ext <| by
    ext ⟨a, b⟩; simp only [toRel_mul, SetRel.mem_comp, mem_toRel_lproj]
    exact ⟨fun ⟨_, ⟨hac, hR⟩, hcb, hS⟩ ↦ by cases hac; cases hcb; exact ⟨_, ⟨rfl, hS⟩, rfl, hR⟩,
      fun ⟨_, ⟨hac, hS⟩, hcb, hR⟩ ↦ by cases hac; cases hcb; exact ⟨_, ⟨rfl, hR⟩, rfl, hS⟩⟩
  lproj_mul R S := RelMonoid.ext <| by
    ext ⟨a, b⟩; simp only [mem_toRel_lproj, toRel_mul, SetRel.mem_dom, SetRel.mem_comp]
    exact ⟨fun ⟨hab, c, d, hR, hS⟩ ↦ ⟨hab, d, d, hR, rfl, ⟨c, hS⟩⟩,
      fun ⟨hab, _, _, hR, hcd, c, hS⟩ ↦ by cases hcd; exact ⟨hab, c, _, hR, hS⟩⟩

instance instRightEhresmannMonoid : RightEhresmannMonoid (RelMonoid X) where
  mul_rproj_self R := RelMonoid.ext <| by
    ext ⟨a, b⟩; simp only [toRel_mul, SetRel.mem_comp, mem_toRel_rproj]
    exact ⟨fun ⟨_, hac, hcb, _⟩ ↦ hcb ▸ hac, fun hab ↦ ⟨b, hab, rfl, ⟨a, hab⟩⟩⟩
  rproj_mul_rproj R S := RelMonoid.ext <| by
    ext ⟨a, b⟩; simp only [mem_toRel_rproj, toRel_mul, SetRel.mem_cod, SetRel.mem_comp]
    refine ⟨?_, ?_⟩
    · rintro ⟨hab, _, c, ⟨hxc, hR⟩, hca, hS⟩; cases hab; cases hxc; cases hca
      exact ⟨_, ⟨rfl, hR⟩, rfl, hS⟩
    · rintro ⟨_, ⟨hac, hR⟩, hcb, hS⟩; cases hac; cases hcb; exact ⟨rfl, _, _, ⟨rfl, hR⟩, rfl, hS⟩
  rproj_comm R S := RelMonoid.ext <| by
    ext ⟨a, b⟩; simp only [toRel_mul, SetRel.mem_comp, mem_toRel_rproj]
    exact ⟨fun ⟨_, ⟨hac, hR⟩, hcb, hS⟩ ↦ by cases hac; cases hcb; exact ⟨_, ⟨rfl, hS⟩, rfl, hR⟩,
      fun ⟨_, ⟨hac, hS⟩, hcb, hR⟩ ↦ by cases hac; cases hcb; exact ⟨_, ⟨rfl, hR⟩, rfl, hS⟩⟩
  mul_rproj R S := RelMonoid.ext <| by
    ext ⟨a, b⟩; simp only [mem_toRel_rproj, toRel_mul, SetRel.mem_cod, SetRel.mem_comp]
    exact ⟨fun ⟨hab, c, d, hR, hS⟩ ↦ ⟨hab, d, d, ⟨rfl, c, hR⟩, hS⟩,
      fun ⟨hab, c, _, ⟨hdc, e, hR⟩, hS⟩ ↦ by cases hdc; exact ⟨hab, e, _, hR, hS⟩⟩

instance instEhresmannMonoid : EhresmannMonoid (RelMonoid X) where
  lproj_rproj R := RelMonoid.ext <| by
    ext ⟨a, b⟩; simp only [mem_toRel_lproj, SetRel.mem_dom, mem_toRel_rproj]
    exact ⟨fun ⟨hab, _, h, hcod⟩ ↦ ⟨hab, h ▸ hcod⟩, fun ⟨hab, hcod⟩ ↦ ⟨hab, a, rfl, hcod⟩⟩
  rproj_lproj R := RelMonoid.ext <| by
    ext ⟨a, b⟩; simp only [mem_toRel_rproj, SetRel.mem_cod, mem_toRel_lproj]
    exact ⟨fun ⟨hab, _, h, hdom⟩ ↦ ⟨hab, h.symm ▸ hdom⟩, fun ⟨hab, hdom⟩ ↦ ⟨hab, a, rfl, hdom⟩⟩

theorem not_leftAmple [Nontrivial X] :
    ¬ ∀ R S : RelMonoid X, R * lproj S = lproj (R * S) * R := by
  intro h; obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne X
  let R : RelMonoid X := ⟨{(x₀, x₀), (x₀, x₁)}⟩; let S : RelMonoid X := ⟨{(x₁, x₁)}⟩
  have h1 := congrArg (fun T : RelMonoid X ↦ (x₀, x₀) ∈ T.toRel) (h R S)
  have hlhs : (x₀, x₀) ∉ (R * lproj S).toRel := by
    rintro ⟨y, -, hy, hyS⟩; exact hne (hy.symm ▸ (by simpa [S] using hyS))
  exact hlhs (h1.mpr ⟨x₀, ⟨rfl, x₁, x₁, by simp [R], by simp [S]⟩, by simp [R]⟩)

theorem not_isReduced [Nonempty X] : ¬ LeftEhresmannMonoid.IsReduced (RelMonoid X) := by
  intro hred; have h1 := hred ⟨∅⟩ ⟨⟨∅⟩, RelMonoid.ext <| by ext ⟨a, b⟩; simp⟩
  obtain ⟨x⟩ := ‹Nonempty X›
  have hx : (x, x) ∈ (1 : RelMonoid X).toRel := rfl; rw [← h1] at hx; exact hx

end RelMonoid

/-- Monoid of partial functions on `X` under left-to-right composition `g.comp f`. -/
@[ext] structure PFunMonoid (X : Type*) where
  /-- The underlying partial function on `X`. -/
  toPFun : PFun X X

namespace PFunMonoid
variable {X : Type*}

instance instMul : Mul (PFunMonoid X) := ⟨fun f g ↦ ⟨g.toPFun.comp f.toPFun⟩⟩

instance instOne : One (PFunMonoid X) := ⟨⟨PFun.id X⟩⟩

@[simp, grind =] theorem toPFun_mul (f g : PFunMonoid X) :
    (f * g).toPFun = g.toPFun.comp f.toPFun := rfl

@[simp, grind =] theorem toPFun_one : (1 : PFunMonoid X).toPFun = PFun.id X := rfl

instance instMonoid : Monoid (PFunMonoid X) where
  mul_assoc _ _ _ := PFunMonoid.ext (PFun.comp_assoc _ _ _).symm
  one_mul _ := PFunMonoid.ext (PFun.comp_id _); mul_one _ := PFunMonoid.ext (PFun.id_comp _)

instance instLeftProj : LeftProj (PFunMonoid X) := ⟨fun f ↦ ⟨PFun.res id f.toPFun.Dom⟩⟩

instance instRightProj : RightProj (PFunMonoid X) := ⟨fun f ↦ ⟨PFun.res id f.toPFun.ran⟩⟩

@[simp, grind =] theorem toPFun_lproj (f : PFunMonoid X) :
    (lproj f).toPFun = PFun.res id f.toPFun.Dom := rfl

@[simp, grind =] theorem toPFun_rproj (f : PFunMonoid X) :
    (rproj f).toPFun = PFun.res id f.toPFun.ran := rfl

private lemma mem_toPFun_mul {f g : PFunMonoid X} {a c : X} :
    c ∈ (f * g).toPFun a ↔ ∃ b, b ∈ f.toPFun a ∧ c ∈ g.toPFun b := Part.mem_bind_iff

private lemma mem_toPFun_lproj {f : PFunMonoid X} {a b : X} :
    b ∈ (lproj f).toPFun a ↔ (∃ y, y ∈ f.toPFun a) ∧ a = b := by
  change b ∈ PFun.res id f.toPFun.Dom a ↔ _; rw [PFun.mem_res, id_eq, PFun.mem_dom]

private lemma mem_toPFun_rproj {f : PFunMonoid X} {a b : X} :
    b ∈ (rproj f).toPFun a ↔ (∃ x, a ∈ f.toPFun x) ∧ a = b := by
  change b ∈ PFun.res id f.toPFun.ran a ↔ _; rw [PFun.mem_res, id_eq, PFun.ran, Set.mem_ofPred_eq]

/-- Canonical faithful graph embedding `PFunMonoid X →* RelMonoid X`. -/
@[expose] def toRelMonoidHom : PFunMonoid X →* RelMonoid X where
  toFun f := ⟨f.toPFun.graph'⟩
  map_one' := RelMonoid.ext <| by ext ⟨a, b⟩; change b ∈ PFun.id X a ↔ a = b; simp [eq_comm]
  map_mul' _ _ := RelMonoid.ext <| by ext ⟨_, _⟩; exact mem_toPFun_mul

theorem toRelMonoidHom_injective : Function.Injective (toRelMonoidHom (X := X)) := by
  intro f g h; ext a b
  simpa [toRelMonoidHom, PFun.graph'] using congrArg (fun R : RelMonoid X ↦ (a, b) ∈ R.toRel) h

theorem toRelMonoidHom_lproj (f : PFunMonoid X) :
    toRelMonoidHom (lproj f) = lproj (toRelMonoidHom f) := RelMonoid.ext <| by
  ext ⟨a, b⟩; change b ∈ (lproj f).toPFun a ↔ a = b ∧ a ∈ f.toPFun.graph'.dom
  rw [mem_toPFun_lproj]; simp [PFun.graph', and_comm]

theorem toRelMonoidHom_rproj (f : PFunMonoid X) :
    toRelMonoidHom (rproj f) = rproj (toRelMonoidHom f) := RelMonoid.ext <| by
  ext ⟨a, b⟩; change b ∈ (rproj f).toPFun a ↔ a = b ∧ a ∈ f.toPFun.graph'.cod
  rw [mem_toPFun_rproj]; simp [PFun.graph', and_comm]

instance instLeftEhresmannMonoid : LeftEhresmannMonoid (PFunMonoid X) :=
  LeftEhresmannMonoid.ofInjective toRelMonoidHom toRelMonoidHom_injective toRelMonoidHom_lproj

instance instRightEhresmannMonoid : RightEhresmannMonoid (PFunMonoid X) :=
  RightEhresmannMonoid.ofInjective toRelMonoidHom toRelMonoidHom_injective toRelMonoidHom_rproj

instance instEhresmannMonoid : EhresmannMonoid (PFunMonoid X) where
  lproj_rproj _ := toRelMonoidHom_injective <| by
    rw [toRelMonoidHom_lproj, toRelMonoidHom_rproj, EhresmannSemigroup.lproj_rproj]
  rproj_lproj _ := toRelMonoidHom_injective <| by
    rw [toRelMonoidHom_rproj, toRelMonoidHom_lproj, EhresmannSemigroup.rproj_lproj]

instance instLeftRestrictionMonoid : LeftRestrictionMonoid (PFunMonoid X) where
  lproj_ample f g := PFunMonoid.ext <| PFun.ext fun a c ↦ by
    rw [mem_toPFun_mul, mem_toPFun_mul]; refine ⟨?_, ?_⟩
    · rintro ⟨b, hfab, hbc⟩; rw [mem_toPFun_lproj] at hbc; obtain ⟨⟨d, hgd⟩, hbc'⟩ := hbc
      subst hbc'; exact ⟨a, mem_toPFun_lproj.mpr ⟨⟨_, mem_toPFun_mul.mpr ⟨_, hfab, hgd⟩⟩, rfl⟩,
        hfab⟩
    · rintro ⟨b, hba, hfac⟩; rw [mem_toPFun_lproj] at hba; obtain ⟨⟨z, hz⟩, hba'⟩ := hba
      subst hba'; rw [mem_toPFun_mul] at hz; obtain ⟨d, hfad, hgd⟩ := hz
      exact ⟨c, hfac, mem_toPFun_lproj.mpr ⟨⟨z, (Part.mem_unique hfad hfac) ▸ hgd⟩, rfl⟩⟩

theorem not_rightAmple [Nontrivial X] :
    ¬ ∀ f g : PFunMonoid X, rproj g * f = f * rproj (g * f) := by
  classical
  intro h; obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne X
  let f : PFunMonoid X := ⟨fun _ ↦ Part.some x₀⟩
  let g : PFunMonoid X := ⟨fun x ↦ if x = x₀ then Part.some x₁ else Part.none⟩
  have h1 := congrArg (fun p : PFunMonoid X ↦ x₀ ∈ p.toPFun x₀) (h f g)
  have hlhs : x₀ ∉ (rproj g * f).toPFun x₀ := by
    rw [mem_toPFun_mul]; rintro ⟨y, hy, -⟩; rw [mem_toPFun_rproj] at hy
    obtain ⟨⟨a, hga⟩, _⟩ := hy
    by_cases hax : a = x₀
    · subst hax; simp only [g, ↓reduceIte, Part.mem_some_iff] at hga; exact hne hga
    · simp only [g, hax, ↓reduceIte, Part.notMem_none] at hga
  have hrhs : x₀ ∈ (f * rproj (g * f)).toPFun x₀ := by
    rw [mem_toPFun_mul]; refine ⟨x₀, by simp [f], mem_toPFun_rproj.mpr ⟨⟨x₀, ?_⟩, rfl⟩⟩
    exact mem_toPFun_mul.mpr ⟨x₁, by simp [g], by simp [f]⟩
  exact hlhs (h1.mpr hrhs)

end PFunMonoid
end Models
end Semigroup

namespace InverseMonoid
variable {M : Type*} [_root_.InverseMonoid M]
open PaperLib.Semigroup

instance instLeftProj : LeftProj M := ⟨fun a ↦ a * star a⟩

instance instRightProj : RightProj M := ⟨fun a ↦ star a * a⟩

@[simp, grind =] theorem lproj_eq (a : M) : (lproj a : M) = a * star a := rfl

@[simp, grind =] theorem rproj_eq (a : M) : (rproj a : M) = star a * a := rfl

private theorem inv_idem_star {e : M} (he : e ∈ InverseSemigroup.idempotents M) : e * star e = e :=
  by rw [InverseSemigroup.star_eq_self_of_mem_idempotents he,
    InverseSemigroup.mem_idempotents_iff.mp he]

private theorem inv_star_idem {e : M} (he : e ∈ InverseSemigroup.idempotents M) : star e * e = e :=
  by rw [InverseSemigroup.star_eq_self_of_mem_idempotents he,
    InverseSemigroup.mem_idempotents_iff.mp he]

private theorem inv_lproj_mul (a b : M) :
    (a * b) * star (a * b) = (a * (b * star b)) * star (a * (b * star b)) := by
  have hb := InverseSemigroup.mul_star_self_mem_idempotents b
  rw [star_mul, star_mul, InverseSemigroup.star_eq_self_of_mem_idempotents hb]
  calc a * b * (star b * star a) = a * (b * star b) * star a := by simp only [mul_assoc]
    _ = a * ((b * star b) * (b * star b)) * star a := by
      rw [InverseSemigroup.mem_idempotents_iff.mp hb]
    _ = a * (b * star b) * (b * star b * star a) := by simp only [mul_assoc]

private theorem inv_mul_rproj (a b : M) :
    star (a * b) * (a * b) = star ((star a * a) * b) * ((star a * a) * b) := by
  have ha := InverseSemigroup.star_mul_self_mem_idempotents a
  rw [star_mul, star_mul, InverseSemigroup.star_eq_self_of_mem_idempotents ha]
  calc star b * star a * (a * b) = star b * (star a * a) * b := by simp only [mul_assoc]
    _ = star b * ((star a * a) * (star a * a)) * b := by
      rw [InverseSemigroup.mem_idempotents_iff.mp ha]
    _ = star b * (star a * a) * ((star a * a) * b) := by simp only [mul_assoc]

private theorem inv_lproj_ample (a b : M) : a * (b * star b) = (a * b) * star (a * b) * a := by
  calc a * (b * star b) = (a * star a * a) * (b * star b) := by
        rw [InverseSemigroup.mul_star_mul_self a]
    _ = a * ((star a * a) * (b * star b)) := by simp only [mul_assoc]
    _ = a * ((b * star b) * (star a * a)) := by
        rw [InverseSemigroup.comm_of_idempotent (InverseSemigroup.star_mul_self_mem_idempotents a)
          (InverseSemigroup.mul_star_self_mem_idempotents b)]
    _ = (a * b) * star (a * b) * a := by rw [star_mul]; simp only [mul_assoc]

private theorem inv_rproj_ample (a b : M) : (star b * b) * a = a * (star (b * a) * (b * a)) := by
  calc (star b * b) * a = ((star b * b) * (a * star a)) * a := by
        simp only [mul_assoc, InverseSemigroup.mul_star_mul_self a]
    _ = ((a * star a) * (star b * b)) * a := by
        rw [InverseSemigroup.comm_of_idempotent (InverseSemigroup.star_mul_self_mem_idempotents b)
          (InverseSemigroup.mul_star_self_mem_idempotents a)]
    _ = a * (star (b * a) * (b * a)) := by rw [star_mul]; simp only [mul_assoc]

instance instLeftEhresmannMonoid : LeftEhresmannMonoid M where
  lproj_mul_self := InverseSemigroup.mul_star_mul_self
  lproj_mul_lproj a b := by
    exact inv_idem_star (InverseSemigroup.mul_mem_idempotents
      (InverseSemigroup.mul_star_self_mem_idempotents a)
      (InverseSemigroup.mul_star_self_mem_idempotents b))
  lproj_comm a b := InverseSemigroup.comm_of_idempotent
    (InverseSemigroup.mul_star_self_mem_idempotents a)
    (InverseSemigroup.mul_star_self_mem_idempotents b)
  lproj_mul a b := by exact inv_lproj_mul a b

instance instRightEhresmannMonoid : RightEhresmannMonoid M where
  mul_rproj_self a := by rw [rproj_eq, ← mul_assoc, InverseSemigroup.mul_star_mul_self a]
  rproj_mul_rproj a b := by
    exact inv_star_idem (InverseSemigroup.mul_mem_idempotents
      (InverseSemigroup.star_mul_self_mem_idempotents a)
      (InverseSemigroup.star_mul_self_mem_idempotents b))
  rproj_comm a b := InverseSemigroup.comm_of_idempotent
    (InverseSemigroup.star_mul_self_mem_idempotents a)
    (InverseSemigroup.star_mul_self_mem_idempotents b)
  mul_rproj a b := by exact inv_mul_rproj a b

instance instEhresmannMonoid : EhresmannMonoid M where
  lproj_rproj a := by exact inv_idem_star (InverseSemigroup.star_mul_self_mem_idempotents a)
  rproj_lproj a := by exact inv_star_idem (InverseSemigroup.mul_star_self_mem_idempotents a)

instance instLeftRestrictionMonoid : LeftRestrictionMonoid M where
  lproj_ample a b := by exact inv_lproj_ample a b

instance instRightRestrictionMonoid : RightRestrictionMonoid M where
  rproj_ample a b := by exact inv_rproj_ample a b

instance instRestrictionMonoid : RestrictionMonoid M where

theorem mem_projections_iff_isIdempotentElem {e : M} :
    e ∈ LeftEhresmannMonoid.projections M ↔ IsIdempotentElem e := by
  refine ⟨LeftEhresmannMonoid.isIdempotentElem_of_mem_projections, fun he ↦ ⟨e, ?_⟩⟩
  rw [lproj_eq, InverseSemigroup.star_eq_self_of_mem_idempotents he, he.eq]

end InverseMonoid

namespace Semigroup

theorem BicyclicMonoid.not_isReduced :
    ¬ LeftEhresmannMonoid.IsReduced _root_.Semigroup.BicyclicMonoid := by
  intro hred
  have he : _root_.Semigroup.BicyclicMonoid.idem 1 ∈
      LeftEhresmannMonoid.projections _root_.Semigroup.BicyclicMonoid :=
    InverseMonoid.mem_projections_iff_isIdempotentElem.mpr
      (InverseSemigroup.mem_idempotents_iff_isIdempotentElem.mp
        (_root_.Semigroup.BicyclicMonoid.idem_mem_idempotents 1))
  have h0 : (_root_.Semigroup.BicyclicMonoid.idem 1).left =
      (1 : _root_.Semigroup.BicyclicMonoid).left :=
    congrArg _root_.Semigroup.BicyclicMonoid.left (hred _ he)
  change (1 : ℕ) = 0 at h0; omega

/-! ### 5. $T$-Normal Forms, BGG Reduction, and $M / \sigma \simeq^* T$ -/

namespace LeftEhresmannMonoid
section TNormal
variable {M : Type*} [Monoid M] [LeftEhresmannMonoid M]

theorem subsemigroupClosure_projections_union_eq_top_iff_submonoidClosure (T : Submonoid M) :
    Subsemigroup.closure ((projections M : Set M) ∪ (T : Set M)) = ⊤ ↔
      Submonoid.closure ((projections M : Set M) ∪ (T : Set M)) = ⊤ := by
  let S : Submonoid M :=
    { toSubsemigroup := Subsemigroup.closure ((projections M : Set M) ∪ (T : Set M))
      one_mem' := Subsemigroup.subset_closure (Or.inl (projections M).one_mem) }
  have hle : Submonoid.closure ((projections M : Set M) ∪ (T : Set M)) = S :=
    le_antisymm (Submonoid.closure_le.mpr Subsemigroup.subset_closure)
      fun _ hx ↦ Subsemigroup.closure_le.mpr (Submonoid.subset_closure (M := M)) hx
  refine ⟨fun h ↦ Submonoid.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ by
      rw [hle]; change x ∈ Subsemigroup.closure _; rw [h]; trivial⟩,
    fun h ↦ Subsemigroup.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ by
      change x ∈ S; rw [← hle, h]; trivial⟩⟩

section EvalAndNormal
variable {T : Submonoid M}

/-- Evaluation of a tail list `[(e₁, t₁), ..., (eₙ, tₙ)]` as $e_1 t_1 \cdots e_n t_n$ in $M$. -/
@[expose] def evalTail : List (Projection M × T) → M
  | [] => 1
  | (e, t) :: rest => (e : M) * (t : M) * evalTail rest

@[simp, grind =] theorem evalTail_nil : evalTail ([] : List (Projection M × T)) = 1 := rfl
@[simp, grind =] theorem evalTail_cons (e : Projection M) (t : T)
    (rest : List (Projection M × T)) :
    evalTail ((e, t) :: rest) = (e : M) * (t : M) * evalTail rest := rfl

@[simp] theorem evalTail_append : ∀ l₁ l₂ : List (Projection M × T),
    evalTail (l₁ ++ l₂) = evalTail l₁ * evalTail l₂
  | [], _ => by simp
  | (e, t) :: rest, l₂ => by rw [List.cons_append, evalTail_cons, evalTail_cons,
    evalTail_append rest, ← mul_assoc]

/-- Product of the $T$-components of a tail list `[(e₁, t₁), ..., (eₙ, tₙ)]` in $T$. -/
@[expose] def prodTail : List (Projection M × T) → T
  | [] => 1
  | (_, t) :: rest => t * prodTail rest

@[simp, grind =] theorem prodTail_nil : prodTail ([] : List (Projection M × T)) = 1 := rfl
@[simp, grind =] theorem prodTail_cons (e : Projection M) (t : T)
    (rest : List (Projection M × T)) : prodTail ((e, t) :: rest) = t * prodTail rest := rfl

@[simp] theorem prodTail_append : ∀ l₁ l₂ : List (Projection M × T),
    prodTail (l₁ ++ l₂) = prodTail l₁ * prodTail l₂
  | [], _ => by simp
  | (e, t) :: rest, l₂ => by rw [List.cons_append, prodTail_cons, prodTail_cons,
    prodTail_append rest, mul_assoc]

/-- Full suffix inequality condition: $e_i < (t_i e_{i+1} \cdots e_n t_n)^+$. -/
@[expose] def IsSuffixNormal : List (Projection M × T) → Prop
  | [] => True
  | (e, t) :: rest => e < proj ((t : M) * evalTail rest) ∧ IsSuffixNormal rest

@[simp] theorem isSuffixNormal_nil : IsSuffixNormal ([] : List (Projection M × T)) ↔ True := Iff.rfl
@[simp] theorem isSuffixNormal_cons (e : Projection M) (t : T) (rest : List (Projection M × T)) :
    IsSuffixNormal ((e, t) :: rest) ↔
      e < proj ((t : M) * evalTail rest) ∧ IsSuffixNormal rest := Iff.rfl

/-- Local adjacent inequality condition: $e_i < (t_i e_{i+1})^+$ for $i < n$ and $e_n < t_n^+$. -/
@[expose] def IsAdjNormal : List (Projection M × T) → Prop
  | [] => True
  | [(e, t)] => e < proj (t : M)
  | (e₁, t₁) :: (e₂, t₂) :: rest =>
      e₁ < proj ((t₁ : M) * (e₂ : M)) ∧ IsAdjNormal ((e₂, t₂) :: rest)

@[simp] theorem isAdjNormal_nil : IsAdjNormal ([] : List (Projection M × T)) ↔ True := Iff.rfl
@[simp] theorem isAdjNormal_singleton (e : Projection M) (t : T) :
    IsAdjNormal [(e, t)] ↔ e < proj (t : M) := Iff.rfl
@[simp] theorem isAdjNormal_cons_cons (e₁ e₂ : Projection M) (t₁ t₂ : T)
    (rest : List (Projection M × T)) :
    IsAdjNormal ((e₁, t₁) :: (e₂, t₂) :: rest) ↔
      e₁ < proj ((t₁ : M) * (e₂ : M)) ∧ IsAdjNormal ((e₂, t₂) :: rest) := Iff.rfl

theorem proj_evalTail_of_isSuffixNormal {e : Projection M} {t : T}
    {rest : List (Projection M × T)} (h : IsSuffixNormal ((e, t) :: rest)) :
    proj (evalTail ((e, t) :: rest)) = e := by
  rw [evalTail_cons, mul_assoc]; exact proj_mul_eq_of_le_proj h.1.le

/-- Equivalence between the full suffix normal-form condition and the adjacent local condition. -/
theorem isSuffixNormal_iff_isAdjNormal :
    ∀ tail : List (Projection M × T), IsSuffixNormal tail ↔ IsAdjNormal tail
  | [] => by simp
  | [(e, t)] => by simp
  | (e₁, t₁) :: (e₂, t₂) :: rest => by
    have ih := isSuffixNormal_iff_isAdjNormal ((e₂, t₂) :: rest)
    simp only [isSuffixNormal_cons, isAdjNormal_cons_cons]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, ih.mp h2⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, ih.mpr h2⟩⟩
    · rw [proj_mul, proj_evalTail_of_isSuffixNormal h2] at h1; exact h1
    · rw [proj_mul, proj_evalTail_of_isSuffixNormal (ih.mpr h2)]; exact h1

theorem proj_ne_one_of_isSuffixNormal : ∀ {tail : List (Projection M × T)}, IsSuffixNormal tail →
    ∀ p ∈ tail, p.1 ≠ 1
  | [], _, _, hp => by simp at hp
  | (_, _) :: rest, h, q, hq => by
    rcases List.mem_cons.mp hq with rfl | hqrest
    · exact ne_of_lt (lt_of_lt_of_le h.1 le_top)
    · exact proj_ne_one_of_isSuffixNormal h.2 q hqrest

end EvalAndNormal
end TNormal

/-- A *$T$-normal form* in a left Ehresmann monoid $M$ with submonoid $T \le M$. -/
@[ext]
structure TNormalForm (M : Type*) [Monoid M] [LeftEhresmannMonoid M] (T : Submonoid M) where
  /-- Leading element $t_0 \in T$. -/
  head : T
  /-- Alternating suffix pairs $(e_1, t_1), \dots, (e_n, t_n) \in E \times T$. -/
  tail : List (Projection M × T)
  tail_proj_ne_one : ∀ p ∈ tail, p.1 ≠ 1
  dropLast_snd_ne_one : ∀ p ∈ tail.dropLast, p.2 ≠ 1
  suffix_lt : IsSuffixNormal tail

namespace TNormalForm
variable {M : Type*} [Monoid M] [LeftEhresmannMonoid M] {T : Submonoid M}

/-- Evaluate a $T$-normal form $t_0 e_1 t_1 \cdots e_n t_n$ as an element of $M$. -/
@[expose] def eval (nf : TNormalForm M T) : M := (nf.head : M) * evalTail nf.tail
lemma eval_def (nf : TNormalForm M T) : nf.eval = (nf.head : M) * evalTail nf.tail := rfl
/-- Product $t_0 t_1 \cdots t_n \in T$ of the $T$-components of a $T$-normal form. -/
@[expose] def prodT (nf : TNormalForm M T) : T := nf.head * prodTail nf.tail
lemma prodT_def (nf : TNormalForm M T) : nf.prodT = nf.head * prodTail nf.tail := rfl

/-- Construct a `TNormalForm` from `head`, `tail`, `dropLast_snd_ne_one`, and `suffix_lt`. -/
@[expose] def mkOfSuffix (head : T) (tail : List (Projection M × T))
    (dropLast_snd_ne_one : ∀ p ∈ tail.dropLast, p.2 ≠ 1) (suffix_lt : IsSuffixNormal tail) :
    TNormalForm M T where
  head := head; tail := tail; tail_proj_ne_one := proj_ne_one_of_isSuffixNormal suffix_lt
  dropLast_snd_ne_one := dropLast_snd_ne_one; suffix_lt := suffix_lt

/-- Embed an element `t : T` as a `TNormalForm` with empty tail. -/
@[expose] def ofSubmonoid (t : T) : TNormalForm M T := mkOfSuffix t [] (by simp) trivial
@[simp] theorem eval_ofSubmonoid (t : T) : (ofSubmonoid t).eval = (t : M) := by
  simp [eval, ofSubmonoid, mkOfSuffix]
@[simp] theorem prodT_ofSubmonoid (t : T) : (ofSubmonoid t).prodT = t := by
  simp [prodT, ofSubmonoid, mkOfSuffix]
@[simp] theorem tail_ofSubmonoid (t : T) : (ofSubmonoid t).tail = [] := rfl

/-- Construct a length-one `TNormalForm` representing $t_0 e_1 t_1$ with $e_1 < t_1^+$. -/
@[expose] def single (t₀ : T) (e₁ : Projection M) (t₁ : T) (h : e₁ < proj (t₁ : M)) :
    TNormalForm M T :=
  mkOfSuffix t₀ [(e₁, t₁)] (by simp) ⟨by simpa using h, trivial⟩
@[simp] theorem eval_single (t₀ : T) (e₁ : Projection M) (t₁ : T) (h : e₁ < proj (t₁ : M)) :
    (single t₀ e₁ t₁ h).eval = (t₀ : M) * (e₁ : M) * (t₁ : M) := by
      simp [eval, single, mkOfSuffix, mul_assoc]
@[simp] theorem prodT_single (t₀ : T) (e₁ : Projection M) (t₁ : T) (h : e₁ < proj (t₁ : M)) :
    (single t₀ e₁ t₁ h).prodT = t₀ * t₁ := by simp [prodT, single, mkOfSuffix]
@[simp] theorem tail_single (t₀ : T) (e₁ : Projection M) (t₁ : T) (h : e₁ < proj (t₁ : M)) :
    (single t₀ e₁ t₁ h).tail = [(e₁, t₁)] := rfl

/-- Left-multiply a `TNormalForm` by `t : T` on its `head`. -/
@[expose] def consT (t : T) (nf : TNormalForm M T) : TNormalForm M T where
  head := t * nf.head; tail := nf.tail; tail_proj_ne_one := nf.tail_proj_ne_one
  dropLast_snd_ne_one := nf.dropLast_snd_ne_one; suffix_lt := nf.suffix_lt
@[simp] theorem eval_consT (t : T) (nf : TNormalForm M T) :
    (consT t nf).eval = (t : M) * nf.eval := by simp [eval, consT, mul_assoc]
@[simp] theorem prodT_consT (t : T) (nf : TNormalForm M T) :
    (consT t nf).prodT = t * nf.prodT := by simp [prodT, consT, mul_assoc]
@[simp] theorem tail_consT (t : T) (nf : TNormalForm M T) : (consT t nf).tail = nf.tail := rfl

private lemma dropLast_cons_snd_ne_one {e₁ e₂ : Projection M} {u₁ : T}
    {rest : List (Projection M × T)} (h : ∀ p ∈ ((e₂, u₁) :: rest).dropLast, p.2 ≠ 1) :
    ∀ p ∈ ((e₁, u₁) :: rest).dropLast, p.2 ≠ 1 := by
  intro p hp; cases rest with
  | nil => simp at hp
  | cons q qs =>
    simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil q qs), List.mem_cons] at hp
    rcases hp with rfl | hp' <;> [exact h (e₂, u₁) (by simp); exact h p (by simp [hp'])]

/-- Prepending a projection $e \in E$ on the left of a $T$-normal form via BGG reduction. -/
noncomputable def consProj (e : Projection M) (nf : TNormalForm M T) : TNormalForm M T :=
  match nf with
  | ⟨u₀, [], _, _, _⟩ =>
    have := Classical.propDecidable (proj (u₀ : M) ≤ e)
    if hle : proj (u₀ : M) ≤ e then ofSubmonoid u₀
    else single 1 (e ⊓ proj (u₀ : M)) u₀ (Projection.mul_lt_right_of_not_le hle)
  | ⟨u₀, (f₁, u₁) :: rest, hne1, hdrop, hsuf⟩ =>
    have := Classical.propDecidable (proj ((u₀ : M) * (f₁ : M)) ≤ e)
    have := Classical.propDecidable (u₀ = 1)
    if hle : proj ((u₀ : M) * (f₁ : M)) ≤ e then ⟨u₀, (f₁, u₁) :: rest, hne1, hdrop, hsuf⟩
    else if hu₀ : u₀ = 1 then
      mkOfSuffix 1 ((e ⊓ f₁, u₁) :: rest) (dropLast_cons_snd_ne_one hdrop)
        ⟨lt_trans (Projection.mul_lt_right_of_not_le fun hfe ↦ hle
          (by simpa only [hu₀, Submonoid.coe_one, one_mul, proj_coe] using hfe)) hsuf.1, hsuf.2⟩
    else
      mkOfSuffix 1 ((e ⊓ proj ((u₀ : M) * (f₁ : M)), u₀) :: (f₁, u₁) :: rest)
        (fun p hp ↦ by
          simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil (f₁, u₁) rest),
            List.mem_cons] at hp
          rcases hp with rfl | hmem <;> [exact hu₀; exact hdrop p hmem])
        ⟨by conv_rhs => rw [proj_mul, proj_evalTail_of_isSuffixNormal hsuf]
            exact Projection.mul_lt_right_of_not_le hle, hsuf⟩

theorem eval_consProj (e : Projection M) (nf : TNormalForm M T) :
    (consProj e nf).eval = (e : M) * nf.eval := by
  rcases nf with ⟨u₀, tail, hne1, hdrop, hsuf⟩
  cases tail with
  | nil =>
    dsimp only [consProj]; split_ifs with hle
    · change (u₀ : M) * 1 = (e : M) * ((u₀ : M) * 1); rw [mul_one]
      exact (coe_mul_eq_of_proj_le hle).symm
    · rw [eval_single]; simp only [Submonoid.coe_one, one_mul, Projection.coe_inf, coe_proj,
        eval_def, evalTail_nil, mul_one, mul_assoc, lproj_mul_self]
  | cons p rest =>
    rcases p with ⟨f₁, u₁⟩; dsimp only [consProj]
    have hpf : proj (evalTail ((f₁, u₁) :: rest)) = f₁ := proj_evalTail_of_isSuffixNormal hsuf
    split_ifs with hle hu₀
    · rw [← hpf, ← proj_mul] at hle; exact (coe_mul_eq_of_proj_le hle).symm
    · dsimp only [eval, mkOfSuffix]; rw [evalTail_cons, evalTail_cons]
      simp only [Submonoid.coe_one, one_mul, Projection.coe_inf, hu₀, mul_assoc]
    · dsimp only [eval, mkOfSuffix]; rw [evalTail_cons, evalTail_cons]
      have hlproj : lproj ((u₀ : M) * (f₁ : M)) =
          lproj ((u₀ : M) * ((f₁ : M) * (u₁ : M) * evalTail rest)) := by
        have := congrArg Projection.coe (proj_mul (u₀ : M) (evalTail ((f₁, u₁) :: rest)))
        rw [coe_proj, coe_proj, hpf] at this; exact this.symm
      rw [Submonoid.coe_one, one_mul, Projection.coe_inf, coe_proj, mul_assoc, mul_assoc, hlproj,
        lproj_mul_self]

theorem prodT_consProj (e : Projection M) (nf : TNormalForm M T) :
    (consProj e nf).prodT = nf.prodT := by
  rcases nf with ⟨u₀, tail, hne1, hdrop, hsuf⟩
  cases tail with
  | nil => dsimp only [consProj]; split_ifs <;> simp [prodT_def, ofSubmonoid, single, mkOfSuffix]
  | cons p rest =>
    rcases p with ⟨f₁, u₁⟩; dsimp only [consProj]
    split_ifs with _ hu₀ <;> simp [prodT_def, mkOfSuffix, *]

theorem length_consProj_le (e : Projection M) (nf : TNormalForm M T) :
    (consProj e nf).tail.length ≤ nf.tail.length + 1 := by
  rcases nf with ⟨u₀, tail, hne1, hdrop, hsuf⟩
  cases tail with
  | nil => dsimp only [consProj]; split_ifs <;> simp [ofSubmonoid, single, mkOfSuffix]
  | cons p rest => rcases p with ⟨f₁, u₁⟩; dsimp only [consProj]; split_ifs <;> simp [mkOfSuffix]

theorem consProj_getLast_of_ne_nil (e : Projection M) {nf : TNormalForm M T} (hne : nf.tail ≠ []) :
    ∃ hne' : (consProj e nf).tail ≠ [],
      ((consProj e nf).tail.getLast hne').2 = (nf.tail.getLast hne).2 ∧
      ((consProj e nf).tail.getLast hne').1 ≤ (nf.tail.getLast hne).1 := by
  rcases nf with ⟨u₀, tail, hne1, hdrop, hsuf⟩
  cases tail with
  | nil => exact absurd rfl hne
  | cons p rest =>
    rcases p with ⟨f₁, u₁⟩; dsimp only [consProj]; split_ifs with hle hu₀
    · exact ⟨hne, rfl, le_rfl⟩
    · refine ⟨List.cons_ne_nil _ _, by cases rest <;> rfl, ?_⟩
      cases rest with | nil => exact inf_le_right | cons _ _ => exact le_rfl
    · exact ⟨List.cons_ne_nil _ _, rfl, le_rfl⟩

/-- Right-to-left BGG reduction of an alternating tail `List (Projection M × T)`. -/
noncomputable def reduceTail : List (Projection M × T) → TNormalForm M T
  | [] => ofSubmonoid 1
  | (e, t) :: rest => consProj e (consT t (reduceTail rest))

/-- Right-to-left BGG reduction of an alternating word `(t₀, tail)` to a $T$-normal form. -/
noncomputable def reduce (t₀ : T) (tail : List (Projection M × T)) : TNormalForm M T :=
  consT t₀ (reduceTail tail)

private theorem eval_reduceTail : ∀ l : List (Projection M × T), (reduceTail l).eval = evalTail l
  | [] => by simp [reduceTail]
  | (e, t) :: rest => by simp [reduceTail, eval_consProj, eval_reduceTail rest, mul_assoc]

theorem eval_reduce (t₀ : T) (tail : List (Projection M × T)) :
    (reduce t₀ tail).eval = (t₀ : M) * evalTail tail := by simp [reduce, eval_reduceTail]

private theorem prodT_reduceTail : ∀ l : List (Projection M × T), (reduceTail l).prodT = prodTail l
  | [] => by simp [reduceTail]
  | (e, t) :: rest => by simp [reduceTail, prodT_consProj, prodT_reduceTail rest]

theorem prodT_reduce (t₀ : T) (tail : List (Projection M × T)) :
    (reduce t₀ tail).prodT = t₀ * prodTail tail := by simp [reduce, prodT_reduceTail]

private theorem length_reduceTail_le :
    ∀ l : List (Projection M × T), (reduceTail l).tail.length ≤ l.length
  | [] => by simp [reduceTail]
  | (e, t) :: rest => (length_consProj_le e
      (consT t (reduceTail rest))).trans (Nat.succ_le_succ (length_reduceTail_le rest))

theorem length_reduce_le (t₀ : T) (tail : List (Projection M × T)) :
    (reduce t₀ tail).tail.length ≤ tail.length := length_reduceTail_le tail

private theorem reduceTail_getLast_of_lt : ∀ l : List (Projection M × T), ∀ h : l ≠ [],
    (l.getLast h).1 < proj ((l.getLast h).2 : M) →
    ∃ h' : (reduceTail l).tail ≠ [],
      ((reduceTail l).tail.getLast h').2 = (l.getLast h).2 ∧
      ((reduceTail l).tail.getLast h').1 ≤ (l.getLast h).1
  | [], h, _ => absurd rfl h
  | [(e, t)], _, hlt' => by
    have hcons : reduceTail [(e, t)] = single 1 e t hlt' := by
      dsimp only [reduceTail, consT, ofSubmonoid, mkOfSuffix, consProj]
      rw [mul_one]; split_ifs with hle
      · exact absurd hle (not_le_of_gt hlt')
      · exact TNormalForm.ext rfl (by
          simp only [single, mkOfSuffix, List.cons.injEq, Prod.mk.injEq, and_true]
          exact inf_eq_left.mpr hlt'.le)
    exact ⟨by rw [hcons]; exact List.cons_ne_nil _ _, by simp [hcons, single, mkOfSuffix],
      by simp [hcons, single, mkOfSuffix]⟩
  | (e, t) :: q :: qs, _, hlt' => by
    have hne : q :: qs ≠ [] := List.cons_ne_nil q qs
    obtain ⟨h', h2, h1⟩ :=
      reduceTail_getLast_of_lt (q :: qs) hne (by simpa only [List.getLast_cons hne] using hlt')
    obtain ⟨h'', h2', h1'⟩ :=
      consProj_getLast_of_ne_nil e (nf := consT t (reduceTail (q :: qs))) h'
    exact ⟨h'', h2'.trans h2, h1'.trans h1⟩

theorem reduce_getLast_of_lt (t₀ : T) {tail : List (Projection M × T)} (hne : tail ≠ [])
    (hlt : (tail.getLast hne).1 < proj ((tail.getLast hne).2 : M)) :
    ∃ hne' : (reduce t₀ tail).tail ≠ [],
      ((reduce t₀ tail).tail.getLast hne').2 = (tail.getLast hne).2 ∧
      ((reduce t₀ tail).tail.getLast hne').1 ≤ (tail.getLast hne).1 :=
  reduceTail_getLast_of_lt tail hne hlt

theorem exists_alternating_of_mem_closure {a : M}
    (ha : a ∈ Submonoid.closure ((projections M : Set M) ∪ (T : Set M))) :
    ∃ (t₀ : T) (tail : List (Projection M × T)), a = (t₀ : M) * evalTail tail := by
  induction ha using Submonoid.closure_induction with
  | mem x hx => rcases hx with hxE | hxT <;> [exact ⟨1, [(⟨x, hxE⟩, 1)], by simp⟩;
      exact ⟨⟨x, hxT⟩, [], by simp⟩]
  | one => exact ⟨1, [], by simp⟩
  | mul _ _ _ _ ihx ihy =>
    obtain ⟨t₀, l₁, rfl⟩ := ihx; obtain ⟨s₀, l₂, rfl⟩ := ihy
    exact ⟨t₀, l₁ ++ (1, s₀) :: l₂, by simp [mul_assoc]⟩

theorem exists_tnormalForm_of_mem_closure {a : M}
    (ha : a ∈ Submonoid.closure ((projections M : Set M) ∪ (T : Set M))) :
    ∃ nf : TNormalForm M T, nf.eval = a := by
  obtain ⟨t₀, tail, rfl⟩ := exists_alternating_of_mem_closure ha
  exact ⟨reduce t₀ tail, eval_reduce t₀ tail⟩

theorem exists_tnormalForm_of_closure_eq_top
    (hgen : Submonoid.closure ((projections M : Set M) ∪ (T : Set M)) = ⊤) (a : M) :
    ∃ nf : TNormalForm M T, nf.eval = a :=
  exists_tnormalForm_of_mem_closure (hgen ▸ Submonoid.mem_top a)

end TNormalForm

/-- A left Ehresmann monoid $M$ has *uniqueness of $T$-normal forms* if every $a \in M$ has a
unique $T$-normal form. -/
@[expose] def IsUniqueTNormalForm (M : Type*) [Monoid M] [LeftEhresmannMonoid M]
    (T : Submonoid M) : Prop :=
  ∀ a : M, ∃! nf : TNormalForm M T, nf.eval = a

lemma isUniqueTNormalForm_def (M : Type*) [Monoid M] [LeftEhresmannMonoid M] (T : Submonoid M) :
    IsUniqueTNormalForm M T = ∀ a : M, ∃! nf : TNormalForm M T, nf.eval = a := rfl

theorem isUniqueTNormalForm_iff {M : Type*} [Monoid M] [LeftEhresmannMonoid M] {T : Submonoid M} :
    IsUniqueTNormalForm M T ↔
      Submonoid.closure ((projections M : Set M) ∪ (T : Set M)) = ⊤ ∧
        Function.Injective (TNormalForm.eval (M := M) (T := T)) := by
  refine ⟨fun h ↦ ⟨?_, fun nf₁ nf₂ heq ↦ ?_⟩, fun ⟨hgen, hinj⟩ a ↦ ?_⟩
  · ext a; simp only [Submonoid.mem_top, iff_true]
    obtain ⟨nf, hnf, _⟩ := h a; rw [← hnf, TNormalForm.eval_def]
    refine Submonoid.mul_mem _ (Submonoid.subset_closure (Or.inr nf.head.2)) ?_
    induction nf.tail with
    | nil => exact Submonoid.one_mem _
    | cons p rest ih =>
      rcases p with ⟨e, t⟩; rw [evalTail_cons]
      exact Submonoid.mul_mem _ (Submonoid.mul_mem _
        (Submonoid.subset_closure (Or.inl e.mem)) (Submonoid.subset_closure (Or.inr t.2))) ih
  · obtain ⟨_, _, huniq⟩ := h nf₁.eval
    exact (huniq nf₁ rfl).trans (huniq nf₂ heq.symm).symm
  · obtain ⟨nf, hnf⟩ := TNormalForm.exists_tnormalForm_of_closure_eq_top hgen a
    exact ⟨nf, hnf, fun nf' hnf' ↦ hinj (hnf'.trans hnf.symm)⟩

namespace IsUniqueTNormalForm
variable {M : Type*} [Monoid M] [LeftEhresmannMonoid M] {T : Submonoid M}
  (hU : IsUniqueTNormalForm M T)
include hU

/-- The unique $T$-normal form of `a : M` given `hU : IsUniqueTNormalForm M T`. -/
noncomputable def normalForm (a : M) : TNormalForm M T := Classical.choose (hU a).exists
@[simp] theorem eval_normalForm (a : M) : (hU.normalForm a).eval = a :=
  Classical.choose_spec (hU a).exists
theorem eq_normalForm_of_eval_eq {nf : TNormalForm M T} {a : M} (h : nf.eval = a) :
    nf = hU.normalForm a := (hU a).unique h (hU.eval_normalForm a)

/-- Under uniqueness of $T$-normal forms, $E \cap T = \{1\}$. -/
theorem mem_projections_and_submonoid_eq_one {e : M} (heE : e ∈ projections M) (heT : e ∈ T) :
    e = 1 := by
  by_contra hne; let eP : Projection M := ⟨e, heE⟩
  have hlt : eP < 1 := lt_of_le_of_ne (Projection.le_one eP) fun h ↦ hne (congrArg Projection.coe h)
  let nf₁ : TNormalForm M T := TNormalForm.ofSubmonoid ⟨e, heT⟩
  let nf₂ : TNormalForm M T := TNormalForm.single 1 eP 1 (by simpa using hlt)
  obtain ⟨_, _, huniq⟩ := hU nf₁.eval
  have htail := congrArg TNormalForm.tail
    ((huniq nf₁ rfl).trans (huniq nf₂ (by simp [nf₁, nf₂, eP])).symm)
  simp [nf₁, nf₂] at htail

theorem projections_inf_eq_bot : projections M ⊓ T = ⊥ := by
  ext x; simp only [Submonoid.mem_inf, Submonoid.mem_bot]
  exact ⟨fun ⟨hxE, hxT⟩ ↦ hU.mem_projections_and_submonoid_eq_one hxE hxT,
    fun h ↦ h ▸ ⟨(projections M).one_mem, T.one_mem⟩⟩

theorem prodT_normalForm_eq_of_alternating {a : M} {t₀ : T} {tail : List (Projection M × T)}
    (ha : (t₀ : M) * evalTail tail = a) : (hU.normalForm a).prodT = t₀ * prodTail tail :=
  (hU.eq_normalForm_of_eval_eq ((TNormalForm.eval_reduce t₀ tail).trans ha)) ▸
    TNormalForm.prodT_reduce t₀ tail

/-- The canonical collapse homomorphism $c_T : M \to^* T$. -/
noncomputable def cT : M →* T where
  toFun a := (hU.normalForm a).prodT
  map_one' := by
    rw [← hU.eq_normalForm_of_eval_eq (nf := TNormalForm.ofSubmonoid (1 : T)) (by simp)]; simp
  map_mul' a b := by
    have hab : ((hU.normalForm a).head : M) * evalTail ((hU.normalForm a).tail ++
        (1, (hU.normalForm b).head) :: (hU.normalForm b).tail) = a * b := by
      simp only [evalTail_append, evalTail_cons, Projection.coe_one, one_mul, ← mul_assoc]
      have ha := hU.eval_normalForm a; have hb := hU.eval_normalForm b
      rw [TNormalForm.eval_def] at ha hb; rw [ha, mul_assoc, hb]
    rw [hU.prodT_normalForm_eq_of_alternating hab, prodTail_append, prodTail_cons, ← mul_assoc]; rfl

@[simp, grind =] theorem cT_apply (a : M) : hU.cT a = (hU.normalForm a).prodT := by rfl
theorem cT_coe (t : T) : hU.cT (t : M) = t := by
  rw [cT_apply, ← hU.eq_normalForm_of_eval_eq (TNormalForm.eval_ofSubmonoid t)]
  exact TNormalForm.prodT_ofSubmonoid t
theorem cT_surjective : Function.Surjective hU.cT := fun t ↦ ⟨(t : M), hU.cT_coe t⟩
theorem cT_eq_one_of_mem_projections {e : M} (he : e ∈ projections M) : hU.cT e = 1 := by
  rw [cT_apply, hU.prodT_normalForm_eq_of_alternating (a := e) (t₀ := 1)
    (tail := [(⟨e, he⟩, 1)]) (by simp)]; simp

omit hU in
private theorem sigmaCon_evalTail_prodTail : ∀ tail : List (Projection M × T),
    sigmaCon M (evalTail tail) (prodTail tail : M)
  | [] => (sigmaCon M).refl 1
  | (e, t) :: rest => by
    rw [evalTail_cons, prodTail_cons, Submonoid.coe_mul]
    have hmul : sigmaCon M ((e : M) * (t : M)) (1 * (t : M)) :=
      (sigmaCon M).mul (sigmaCon_mem_projections_one e.coe_mem) ((sigmaCon M).refl (t : M))
    rw [one_mul] at hmul; exact (sigmaCon M).mul hmul (sigmaCon_evalTail_prodTail rest)

theorem sigmaCon_self_cT (a : M) : sigmaCon M a (hU.cT a : M) := by
  have ha := hU.eval_normalForm a; conv_lhs => rw [← ha, TNormalForm.eval_def]
  rw [cT_apply, TNormalForm.prodT_def, Submonoid.coe_mul]
  exact (sigmaCon M).mul ((sigmaCon M).refl _) (sigmaCon_evalTail_prodTail _)

theorem ker_cT_eq_sigmaCon : Con.ker hU.cT = sigmaCon M := by
  refine le_antisymm (fun a b hab ↦ ?_) (sigmaCon_le_iff_rel_one.mpr fun e he ↦ by
    rw [Con.ker_rel, hU.cT_eq_one_of_mem_projections he, map_one])
  rw [Con.ker_rel] at hab
  exact (sigmaCon M).trans (hU.sigmaCon_self_cT a) (hab ▸ (sigmaCon M).symm (hU.sigmaCon_self_cT b))

/-- Canonical monoid isomorphism $M / \sigma \simeq^* T$. -/
noncomputable def quotientSigmaEquiv : (sigmaCon M).Quotient ≃* T :=
  (Con.congr (MulEquiv.refl M) hU.ker_cT_eq_sigmaCon.symm).trans <|
    Con.quotientKerEquivOfRightInverse hU.cT (fun t ↦ (t : M)) hU.cT_coe

@[simp] theorem quotientSigmaEquiv_mk (a : M) :
    hU.quotientSigmaEquiv (a : (sigmaCon M).Quotient) = hU.cT a := by rfl
@[simp] theorem quotientSigmaEquiv_symm (t : T) :
    hU.quotientSigmaEquiv.symm t = ((t : M) : (sigmaCon M).Quotient) := by rfl

end IsUniqueTNormalForm
end LeftEhresmannMonoid

/-! ### 6. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

theorem exists_nontrivial_reduced_isUniqueTNormalForm.{u} :
    ∃ (M : Type u) (mon : Monoid M) (inst : @LeftEhresmannMonoid M mon) (T : Submonoid M),
      Nontrivial M ∧ @LeftEhresmannMonoid.IsReduced M mon inst ∧
        @LeftEhresmannMonoid.IsUniqueTNormalForm M mon inst T := by
  let inst : LeftEhresmannMonoid (ULift.{u} (Multiplicative ℤ)) :=
    { lproj := fun _ ↦ 1, lproj_mul_self := one_mul, lproj_mul_lproj := fun _ _ ↦ by simp,
      lproj_comm := fun _ _ ↦ rfl, lproj_mul := fun _ _ ↦ rfl }
  refine ⟨ULift.{u} (Multiplicative ℤ), inferInstance, inst, ⊤, inferInstance,
    (@LeftEhresmannMonoid.isReduced_iff_forall_lproj_eq_one _ _ inst).mpr fun _ ↦ rfl, fun a ↦ ?_⟩
  refine ⟨@LeftEhresmannMonoid.TNormalForm.ofSubmonoid _ _ inst ⊤ ⟨a, trivial⟩,
    by dsimp; rw [LeftEhresmannMonoid.TNormalForm.eval_ofSubmonoid], ?_⟩
  rintro ⟨head, tail, hne1, _, _⟩ hev
  cases tail with
  | nil =>
    have hhead : (head : ULift.{u} (Multiplicative ℤ)) = a := by
      simpa [LeftEhresmannMonoid.TNormalForm.eval] using hev
    exact LeftEhresmannMonoid.TNormalForm.ext (Subtype.ext hhead) rfl
  | cons p _ =>
    exfalso; apply hne1 p List.mem_cons_self; apply LeftEhresmannMonoid.Projection.ext
    obtain ⟨_, hb⟩ := p.1.mem; exact hb.symm

theorem exists_nontrivial_not_isReduced_isUniqueTNormalForm.{u} :
    ∃ (M : Type u) (mon : Monoid M) (inst : @LeftEhresmannMonoid M mon) (T : Submonoid M),
      Nontrivial M ∧ ¬ @LeftEhresmannMonoid.IsReduced M mon inst ∧
        @LeftEhresmannMonoid.IsUniqueTNormalForm M mon inst T := by
  let mon : Monoid (ULift.{u} Bool) :=
    { mul := fun a b ↦ ⟨a.down && b.down⟩,
      mul_assoc := fun a b c ↦ ULift.ext (Bool.and_assoc a.down b.down c.down),
      one := ⟨true⟩, one_mul := fun a ↦ ULift.ext (Bool.true_and a.down),
      mul_one := fun a ↦ ULift.ext (Bool.and_true a.down) }
  let inst : LeftEhresmannMonoid (ULift.{u} Bool) :=
    { lproj := id, lproj_mul_self := fun a ↦ ULift.ext (Bool.and_self a.down),
      lproj_mul_lproj := fun _ _ ↦ rfl, lproj_comm :=
        fun a b ↦ ULift.ext (Bool.and_comm a.down b.down),
      lproj_mul := fun _ _ ↦ rfl }
  let T : Submonoid (ULift.{u} Bool) := @Bot.bot (Submonoid (ULift.{u} Bool)) _
  refine ⟨ULift.{u} Bool, mon, inst, T, ⟨⟨⟨true⟩, ⟨false⟩, by simp⟩⟩,
    fun hred ↦ by simpa using congrArg ULift.down (hred ⟨false⟩ ⟨⟨false⟩, rfl⟩), ?_⟩
  intro ⟨b⟩; have hsub : ∀ p : T, p = 1 := fun p ↦ Subtype.ext p.2
  cases b with
  | true =>
    refine ⟨@LeftEhresmannMonoid.TNormalForm.ofSubmonoid _ mon inst T 1,
      by dsimp; rw [LeftEhresmannMonoid.TNormalForm.eval_ofSubmonoid]; rfl, ?_⟩
    rintro ⟨head, tail, hne1, _, _⟩ hev
    cases tail with
    | nil => exact LeftEhresmannMonoid.TNormalForm.ext (hsub head) rfl
    | cons p rest =>
      exfalso; rcases p with ⟨e, t⟩
      have h1 : (head : ULift.{u} Bool) = 1 := congrArg Subtype.val (hsub head)
      have ht : (t : ULift.{u} Bool) = 1 := congrArg Subtype.val (hsub t)
      have hd : (1 * ((e : ULift.{u} Bool) * 1 *
          @LeftEhresmannMonoid.evalTail _ mon inst T rest)).down = true := by
        simpa only [LeftEhresmannMonoid.TNormalForm.eval_def, LeftEhresmannMonoid.evalTail_cons,
          h1, ht] using congrArg ULift.down hev
      change (true && ((e : ULift.{u} Bool).down && true &&
        (@LeftEhresmannMonoid.evalTail _ mon inst T rest).down)) = true at hd
      simp only [Bool.true_and, Bool.and_true, Bool.and_eq_true] at hd
      exact hne1 (e, t) List.mem_cons_self
        (LeftEhresmannMonoid.Projection.coe_injective (ULift.ext hd.1))
  | false =>
    let fP : @LeftEhresmannMonoid.Projection _ mon inst := ⟨⟨false⟩, ⟨⟨false⟩, rfl⟩⟩
    have hlt : fP < @LeftEhresmannMonoid.proj _ mon inst (1 : ULift.{u} Bool) :=
      lt_of_le_of_ne ((@LeftEhresmannMonoid.Projection.le_iff_coe_mul_eq _ mon inst).mpr rfl)
        fun heq ↦ Bool.false_ne_true (congrArg ULift.down
          (congrArg LeftEhresmannMonoid.Projection.coe heq))
    refine ⟨@LeftEhresmannMonoid.TNormalForm.single _ mon inst T 1 fP 1 hlt, rfl, ?_⟩
    rintro ⟨head, tail, hne1, hdrop, _⟩ hev; have hhd : head = 1 := hsub head
    cases tail with
    | nil =>
      exfalso; have hd : ((head : ULift.{u} Bool)).down = false := by
        simpa [LeftEhresmannMonoid.TNormalForm.eval] using congrArg ULift.down hev
      rw [congrArg ULift.down (congrArg Subtype.val hhd)] at hd; simp [mon] at hd
    | cons p rest =>
      cases rest with
      | nil =>
        rcases p with ⟨e, t⟩; have heeq : e = fP := by
          cases h : (e : ULift.{u} Bool).down with
          | false => exact LeftEhresmannMonoid.Projection.coe_injective (ULift.ext h)
          | true => exact absurd (hne1 (e, t) List.mem_cons_self
              (LeftEhresmannMonoid.Projection.coe_injective (ULift.ext h))) False.elim
        exact LeftEhresmannMonoid.TNormalForm.ext hhd (by simp [heeq, hsub t])
      | cons _ _ => exact absurd (hdrop p (by simp) (hsub p.2)) False.elim

end Witnesses
end Semigroup
end PaperLib
