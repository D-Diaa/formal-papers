module

public import CslibFrontier.Computability.Complexity.Parameterized.CrossComposition

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.ResourceFacts
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation

/-!
# Polynomial Parameter Transformations and Compression Lower Bounds

Textbook theory of polynomial parameter transformations (PPTs) between parameterized decision
problems under standard Lean axioms, following Bodlaender, Thomassé, and Yeo (2011) and Fomin,
Lokshtanov, Saurabh, and Zehavi (2019, Chapter 15).

A polynomial parameter transformation from `(A, κA)` to `(B, κB)` is a polynomial-time many-one
reduction `f : α → β` whose output parameter is bounded by a polynomial function of the input
parameter (`κB (f a) ≤ g (κA a)` with `PolynomiallyBounded g`). Every polynomial parameter
transformation is an FPT reduction, composes with OR-cross-compositions, and pulls back polynomial
compressions from `(B, κB)` to `(A, κA)`; contrapositively, if `(A, κA)` admits no polynomial
compression (for instance unless `coNP ⊆ NP/poly`), then neither does `(B, κB)`.

## Main definitions

* `PaperLib.Computability.IsPolyParamTransform`: a polynomial-time reduction `f` from `(A, κA)` to
  `(B, κB)` satisfying `κB (f a) ≤ g (κA a)`.
* `PaperLib.Computability.PolyParamTransformable`: existence of a polynomial parameter
  transformation with `PolynomiallyBounded g`.

## Main results

* `PaperLib.Computability.PolyParamTransformable.refl`,
  `PaperLib.Computability.PolyParamTransformable.trans`: reflexivity and transitivity.
* `PaperLib.Computability.PolyParamTransformable.fptReducible`: every PPT is an FPT reduction.
* `PaperLib.Computability.PolyParamTransformable.hasPolyCompression`: pulling back a polynomial
  compression along a PPT.
* `PaperLib.Computability.PolyParamTransformable.not_hasPolyCompression`,
  `PaperLib.Computability.PolyParamTransformable.not_hasPolyKernel`: transferring compression and
  kernelization lower bounds along a PPT.
* `PaperLib.Computability.PolyParamTransformable.orCrossComposes`: composing an
  OR-cross-composition with a PPT.

## References

* H. L. Bodlaender, S. Thomassé, and A. Yeo, *Kernel bounds for disjoint cycles and disjoint
  paths*, Theoret. Comput. Sci. 412 (2011), no. 35, 4570–4578, doi:10.1016/j.tcs.2011.04.039.
* F. V. Fomin, D. Lokshtanov, S. Saurabh, and M. Zehavi, *Kernelization: Theory of Parameterized
  Preprocessing*, Cambridge University Press, 2019, Chapter 15, doi:10.1017/9781107415157.
-/

public section

namespace PaperLib.Computability

open Cslib Cslib.Complexity Turing.MultiTapeTM

section Defs

variable {α β : Type}

/-- `f` is a *parameter transformation* from `(A, κA)` to `(B, κB)` with parameter bound `g`:
`f` is computable in polynomial time, preserves membership (`f a ∈ B ↔ a ∈ A`), and satisfies
`κB (f a) ≤ g (κA a)` for every instance `a`. -/
structure IsPolyParamTransform (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    (κA : α → ℕ) (κB : β → ℕ) (A : Set α) (B : Set β) (f : α → β) (g : ℕ → ℕ) : Prop where
  /-- The reduction runs in polynomial time in the input length. -/
  polyTime : ComputableInPolyTime f encA encB
  /-- The reduction preserves and reflects yes-instances. -/
  mem_iff : ∀ a, f a ∈ B ↔ a ∈ A
  /-- The output parameter is bounded by `g` of the input parameter. -/
  param_le : ∀ a, κB (f a) ≤ g (κA a)

/-- `(A, κA)` admits a *polynomial parameter transformation* (PPT) to `(B, κB)` if there exist `f`
and a polynomially bounded `g : ℕ → ℕ` forming an `IsPolyParamTransform`. -/
def PolyParamTransformable (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    (κA : α → ℕ) (κB : β → ℕ) (A : Set α) (B : Set β) : Prop :=
  ∃ (f : α → β) (g : ℕ → ℕ), PolynomiallyBounded g ∧
    IsPolyParamTransform encA encB κA κB A B f g

/-- Logical characterization of `PolyParamTransformable`. -/
theorem polyParamTransformable_iff {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {κA : α → ℕ} {κB : β → ℕ} {A : Set α} {B : Set β} :
    PolyParamTransformable encA encB κA κB A B ↔
      ∃ (f : α → β) (g : ℕ → ℕ), PolynomiallyBounded g ∧
        IsPolyParamTransform encA encB κA κB A B f g :=
  Iff.rfl

end Defs

section Properties

variable {α β γ : Type}
  {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
  {κA : α → ℕ} {κB : β → ℕ} {κC : γ → ℕ}
  {A : Set α} {B : Set β} {C : Set γ}

/-- Every `IsPolyParamTransform` with polynomially bounded `g` witnesses
`PolyParamTransformable`. -/
theorem IsPolyParamTransform.polyParamTransformable {f : α → β} {g : ℕ → ℕ}
    (hf : IsPolyParamTransform encA encB κA κB A B f g) (hg : PolynomiallyBounded g) :
    PolyParamTransformable encA encB κA κB A B :=
  ⟨f, g, hg, hf⟩

/-- Every parameter transformation is an FPT reduction. -/
theorem IsPolyParamTransform.fptReducible {f : α → β} {g : ℕ → ℕ}
    (hf : IsPolyParamTransform encA encB κA κB A B f g) :
    FPTReducible encA encB κA κB A B :=
  FPTReducible.of_computableInPolyTime hf.polyTime hf.param_le fun a ↦ (hf.mem_iff a).symm

/-- Every polynomial parameter transformation is an FPT reduction. -/
theorem PolyParamTransformable.fptReducible
    (h : PolyParamTransformable encA encB κA κB A B) :
    FPTReducible encA encB κA κB A B :=
  let ⟨_, _, _, hf⟩ := h
  hf.fptReducible

/-- Reflexivity of `PolyParamTransformable`. -/
theorem PolyParamTransformable.refl (encA : α ↪ List Bool) (κA : α → ℕ) (A : Set α) :
    PolyParamTransformable encA encA κA κA A A :=
  ⟨id, id, by fun_prop, ComputableInPolyTime.id', fun _ ↦ Iff.rfl, fun _ ↦ le_rfl⟩

/-- Changing to a polynomially dominated parameter on the same problem is a PPT. -/
theorem PolyParamTransformable.of_param_le {κ₁ κ₂ : α → ℕ} {g : ℕ → ℕ}
    (hg : PolynomiallyBounded g) (hle : ∀ a, κ₂ a ≤ g (κ₁ a)) :
    PolyParamTransformable encA encA κ₁ κ₂ A A :=
  ⟨id, g, hg, ComputableInPolyTime.id', fun _ ↦ Iff.rfl, hle⟩

/-- Transitivity of `PolyParamTransformable`. -/
theorem PolyParamTransformable.trans
    (hAB : PolyParamTransformable encA encB κA κB A B)
    (hBC : PolyParamTransformable encB encC κB κC B C) :
    PolyParamTransformable encA encC κA κC A C := by
  obtain ⟨f₁, g₁, hg₁, hf₁⟩ := hAB
  obtain ⟨f₂, g₂, hg₂, hf₂⟩ := hBC
  obtain ⟨c₂, d₂, hc₂⟩ := polynomiallyBounded_iff_le.mp hg₂
  refine ⟨f₂ ∘ f₁, fun n ↦ c₂ * (g₁ n + 1) ^ d₂, by fun_prop,
    hf₂.polyTime.comp hf₁.polyTime,
    fun a ↦ (hf₂.mem_iff (f₁ a)).trans (hf₁.mem_iff a),
    fun a ↦ (hf₂.param_le (f₁ a)).trans ((hc₂ _).trans ?_)⟩
  exact Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_left (Nat.succ_le_succ (hf₁.param_le a)) d₂)

/-- Composing an `ORCrossComposes` relation with a polynomial parameter transformation yields an
`ORCrossComposes` relation into the target problem. -/
theorem PolyParamTransformable.orCrossComposes
    (hcomp : ORCrossComposes encA A encB κB B)
    (hppt : PolyParamTransformable encB encC κB κC B C) :
    ORCrossComposes encA A encC κC C := by
  obtain ⟨r, F, gF, hr, hgF, hF⟩ := hcomp
  obtain ⟨f, gf, hgf, hf⟩ := hppt
  obtain ⟨cf, df, hcf⟩ := polynomiallyBounded_iff_le.mp hgf
  refine ⟨r, f ∘ F, fun n ↦ cf * (gF n + 1) ^ df, hr, by fun_prop,
    hf.polyTime.comp hF.polyTime,
    fun l hl hrel ↦ (hf.mem_iff (F l)).trans (hF.mem_iff l hl hrel),
    fun n l hl hrel hlen ↦ (hf.param_le (F l)).trans ((hcf _).trans ?_)⟩
  exact Nat.mul_le_mul_left cf
    (Nat.pow_le_pow_left (Nat.succ_le_succ (hF.parameter_le n l hl hrel hlen)) df)

/-- **Polynomial Parameter Transformation Theorem** (Bodlaender–Thomassé–Yeo 2011; Fomin et al.
2019, Theorem 15.15): if `(A, κA)` admits a polynomial parameter transformation to `(B, κB)` and
`(B, κB)` has a polynomial compression, then `(A, κA)` has a polynomial compression. -/
theorem PolyParamTransformable.hasPolyCompression
    (hppt : PolyParamTransformable encA encB κA κB A B)
    (hcomp : HasPolyCompression encB κB B) :
    HasPolyCompression encA κA A := by
  obtain ⟨f, g, hg, hf⟩ := hppt
  obtain ⟨Z, K, h, hh, hK⟩ := hcomp
  obtain ⟨T, hT, hKT⟩ := hK.polyTime
  obtain ⟨cT, dT, hcT⟩ := polynomiallyBounded_iff_le.mp hT
  obtain ⟨cg, dg, hcg⟩ := polynomiallyBounded_iff_le.mp hg
  obtain ⟨ch, dh, hch⟩ := polynomiallyBounded_iff_le.mp hh
  obtain ⟨cS, hcS⟩ := hKT.exists_space_linear
  have hKO : ComputableInO K encB encBits
      (fun b ↦ T ((encB b).length + κB b))
      (fun b ↦ T ((encB b).length + κB b)) :=
    .of_bounds hcS (cS + 1) (fun _ ↦ by nlinarith) (fun _ ↦ by nlinarith)
      fun b ↦ (hKT.length_le b).trans (by nlinarith)
  obtain ⟨df, ef, hfd⟩ := hf.polyTime.exists_degree
  obtain ⟨cO, hcompO, _⟩ := hKO.comp hfd.inO
  obtain ⟨cf, hflen⟩ := hfd.2
  let P (m : ℕ) : ℕ := cf * (m + 1) ^ ef + cg * (m + 1) ^ dg
  let Q (m : ℕ) : ℕ := cO * ((m + 1) ^ df + cT * (P m + 1) ^ dT + 1)
  have hP : PolynomiallyBounded P := by dsimp [P]; fun_prop
  have hQ : PolynomiallyBounded Q := by dsimp [Q]; fun_prop
  have hbound (a : α) :
      T ((encB (f a)).length + κB (f a)) ≤ cT * (P ((encA a).length + κA a) + 1) ^ dT := by
    have hlen : (encB (f a)).length ≤ cf * ((encA a).length + κA a + 1) ^ ef :=
      (hflen a).trans (Nat.mul_le_mul_left cf (Nat.pow_le_pow_left (by dsimp; omega) ef))
    have hpar : κB (f a) ≤ cg * ((encA a).length + κA a + 1) ^ dg :=
      (hf.param_le a).trans ((hcg (κA a)).trans
        (Nat.mul_le_mul_left cg (Nat.pow_le_pow_left (by omega) dg)))
    exact (hcT _).trans (Nat.mul_le_mul_left cT (Nat.pow_le_pow_left (by dsimp [P]; omega) dT))
  have hstep (a : α) :
      cO * (((encA a).length + 1) ^ df + T ((encB (f a)).length + κB (f a)) + 1) ≤
        Q ((encA a).length + κA a) := by
    have ht1 : ((encA a).length + 1) ^ df ≤ ((encA a).length + κA a + 1) ^ df :=
      Nat.pow_le_pow_left (by omega) df
    have ht2 := hbound a
    exact Nat.mul_le_mul_left cO (by omega)
  refine ⟨Z, fun a ↦ K (f a), fun k ↦ ch * (g k + 1) ^ dh, by fun_prop,
    ⟨Q, hQ, hcompO.mono hstep hstep⟩,
    fun a ↦ (hK.mem_iff (f a)).trans (hf.mem_iff a),
    fun a ↦ (hK.length_le (f a)).trans ((hch _).trans
      (Nat.mul_le_mul_left ch (Nat.pow_le_pow_left (Nat.succ_le_succ (hf.param_le a)) dh)))⟩

/-- Contrapositive compression lower bound along a polynomial parameter transformation. -/
theorem PolyParamTransformable.not_hasPolyCompression
    (hppt : PolyParamTransformable encA encB κA κB A B)
    (hno : ¬ HasPolyCompression encA κA A) :
    ¬ HasPolyCompression encB κB B :=
  fun hB ↦ hno (hppt.hasPolyCompression hB)

/-- Contrapositive polynomial-kernel lower bound along a polynomial parameter transformation. -/
theorem PolyParamTransformable.not_hasPolyKernel
    (hppt : PolyParamTransformable encA encB κA κB A B)
    (hno : ¬ HasPolyCompression encA κA A) :
    ¬ HasPolyKernel encB κB B :=
  fun hB ↦ hno (hppt.hasPolyCompression hB.hasPolyCompression)

end Properties

end PaperLib.Computability
