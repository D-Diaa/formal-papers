module

public import PaperLib.RepresentationTheory.ZelevinskySegmentLanglands.LanglandsClassification

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-!
# Zelevinsky–Langlands Quotient Theory and Concrete $\mathrm{GL}_3$ Unramified Classification

Under standard Lean axioms, this module serves as the unified entry point for the Zelevinsky
segment and Langlands quotient classification on $\mathrm{GL}_n$, and provides a complete,
unconditional, zero-`sorry` realization of the $\mathrm{GL}_3$ unramified Steinberg/trivial block
$\{\rho, \nu\rho, \nu^2\rho\}$ over any cuspidal shift carrier $\alpha$ (`[CuspidalShift α]`,
and in particular over `UnramifiedChar` linked via `unramifiedCharRep F` and over
`SmoothGL1Char F` for any non-Archimedean local field $F$):

1. **Exact $4$-element $\mathrm{GL}_3$ Zelevinsky poset (Boolean diamond $B_2$)**
   (`gl3Steinberg`, `gl3MidLeft`, `gl3MidRight`, `gl3Trivial`, `mem_gl3_fiber_iff`,
   `strictBelowFinset_gl3Trivial`): proves that the cuspidal support fiber
   $\{\rho, \nu\rho, \nu^2\rho\}$ consists of exactly $4$ segment multisets forming the Boolean
   diamond $\mathfrak{a}_0 < \mathfrak{a}_1, \mathfrak{a}_2 < \mathfrak{a}_3$, with
   $\mathfrak{a}_0 = \{[\rho, \nu^2\rho]\}$ the unique unlinked minimum.
2. **Exact $\mathrm{GL}_3$ irreducible classes and Kazhdan–Lusztig / Zelevinsky multiplicities**
   (`gl3Irr0`, `gl3Irr1`, `gl3Irr2`, `gl3Irr3`, `standardModule_gl3Trivial_decomp`,
   `gl3MultMatrix`, `gl3InvMatrix`, `gl3MultMatrix_mul_inv`, `det_gl3MultMatrix`): proves the
   exact $4 \times 4$ unitriangular multiplicity matrix with $\det = 1$ and explicit Möbius
   inverse, recovering all $4$ genuine irreducibles $\mathrm{St}_3$, $L([\rho], [\nu\rho,
   \nu^2\rho])$, $L([\rho, \nu\rho], [\nu^2\rho])$, and $\mathbf{1}_3 = Z([\rho, \nu^2\rho])$.
3. **Exact Moeglin–Waldspurger / Zelevinsky involution and Bernstein–Zelevinsky derivatives**
   (`zelInvolution_gl3Irr0`, `zelInvolution_gl3Irr1`, `zelInvolution_gl3Irr2`,
   `zelInvolution_gl3Irr3`, `topDeriv_gl3Irr0`, `topDeriv_gl3Irr1`, `topDeriv_gl3Irr2`,
   `topDeriv_gl3Irr3`, `bzDerivative_gl3Irr0`, `bzDerivative_gl3Irr3`): proves that $\iota$
   interchanges $\mathrm{St}_3 \leftrightarrow \mathbf{1}_3$ and
   $L(\mathfrak{a}_1) \leftrightarrow L(\mathfrak{a}_2)$, and that $\mathrm{St}_3$ is the unique
   generic constituent in the block.
4. **Genuine $\mathrm{GL}_3$-exact `ZelevinskyClassification α` instance**
   (`gl3ExactClassification`, `unramifiedGL3_classification`,
   `padicGL3_unramified_classification`, `padicGL3_smoothGL1_classification`): exhibits an
   unconditional `ZelevinskyClassification α` whose values on the $\mathrm{GL}_3$ block equal the
   exact Kazhdan–Lusztig / Zelevinsky irreducibles and multiplicities, specialized to
   `UnramifiedChar` (with `unramifiedCharRep F`) and `SmoothGL1Char F` over any non-Archimedean
   local field $F$.

## Main declarations

* `ZelevinskyLanglands.gl3Steinberg`, `gl3MidLeft`, `gl3MidRight`, `gl3Trivial`, `gl3Support`,
  `mem_gl3_fiber_iff`.
* `ZelevinskyLanglands.gl3Irr0`, `gl3Irr1`, `gl3Irr2`, `gl3Irr3`, `gl3MultMatrix`, `gl3InvMatrix`,
  `gl3MultMatrix_mul_inv`, `det_gl3MultMatrix`.
* `ZelevinskyLanglands.zelInvolution_gl3Irr0`, `zelInvolution_gl3Irr1`, `zelInvolution_gl3Irr2`,
  `zelInvolution_gl3Irr3`, `topDeriv_gl3Irr0`, `topDeriv_gl3Irr1`, `topDeriv_gl3Irr2`,
  `topDeriv_gl3Irr3`.
* `ZelevinskyLanglands.gl3ExactClassification`, `unramifiedGL3_classification`,
  `padicGL3_unramified_classification`, `padicGL3_smoothGL1_classification`.
-/

public section

open scoped BigOperators Matrix

namespace ZelevinskyLanglands

universe u

/-! ### Section 1: The $\mathrm{GL}_3$ Unramified Block $\{\rho, \nu\rho, \nu^2\rho\}$ -/

section GL3Basic

variable {α : Type u}

/-- Segment $[\rho]$. -/
@[expose] def gl3Seg0 (ρ : α) : Segment α := Segment.singleton ρ

/-- Segment $[\rho, \nu\rho]$. -/
@[expose] def gl3Seg01 (ρ : α) : Segment α := ⟨ρ, 2, by omega⟩

/-- Segment $[\rho, \nu\rho, \nu^2\rho]$. -/
@[expose] def gl3Seg012 (ρ : α) : Segment α := ⟨ρ, 3, by omega⟩

/-- Minimal (unlinked) multiset $\mathfrak{a}_0 = \{[\rho, \nu\rho, \nu^2\rho]\}$
($\mathrm{St}_3$). -/
@[expose] def gl3Steinberg (ρ : α) : SegmentMultiset α := {gl3Seg012 ρ}

@[simp]
theorem gl3Steinberg_sqLenPotential (ρ : α) : (gl3Steinberg ρ).sqLenPotential = 9 := by
  simp [gl3Steinberg, gl3Seg012, ← Multiset.cons_zero]

end GL3Basic

section GL3Block

variable {α : Type u} [CuspidalShift α]

/-- Segment $[\nu\rho]$. -/
@[expose] def gl3Seg1 (ρ : α) : Segment α := Segment.singleton (CuspidalShift.shift 1 ρ)

/-- Segment $[\nu^2\rho]$. -/
@[expose] def gl3Seg2 (ρ : α) : Segment α := Segment.singleton (CuspidalShift.shift 2 ρ)

/-- Segment $[\nu\rho, \nu^2\rho]$. -/
@[expose] def gl3Seg12 (ρ : α) : Segment α := ⟨CuspidalShift.shift 1 ρ, 2, by omega⟩

/-- The $\mathrm{GL}_3$ cuspidal support $\{\rho, \nu\rho, \nu^2\rho\}$. -/
@[expose] def gl3Support (ρ : α) : Multiset α :=
  {ρ, CuspidalShift.shift 1 ρ, CuspidalShift.shift 2 ρ}

/-- Intermediate multiset $\mathfrak{a}_1 = \{[\rho], [\nu\rho, \nu^2\rho]\}$. -/
@[expose] def gl3MidLeft (ρ : α) : SegmentMultiset α := {gl3Seg0 ρ, gl3Seg12 ρ}

/-- Intermediate multiset $\mathfrak{a}_2 = \{[\rho, \nu\rho], [\nu^2\rho]\}$. -/
@[expose] def gl3MidRight (ρ : α) : SegmentMultiset α := {gl3Seg01 ρ, gl3Seg2 ρ}

/-- Maximal multiset $\mathfrak{a}_3 = \{[\rho], [\nu\rho], [\nu^2\rho]\}$ ($\mathbf{1}_3$). -/
@[expose] def gl3Trivial (ρ : α) : SegmentMultiset α := {gl3Seg0 ρ, gl3Seg1 ρ, gl3Seg2 ρ}

private lemma gl3_shift_ne {ρ : α} {a b : ℤ} (h : a ≠ b) :
    CuspidalShift.shift a ρ ≠ CuspidalShift.shift b ρ := fun heq ↦
  h (CuspidalShift.shift_left_injective ρ heq)

private lemma gl3_support_singleton (x : α) : (Segment.singleton x).support = {x} := by
  change (↑((List.range 1).map fun j ↦ CuspidalShift.shift (j : ℤ) x) : Multiset α) = {x}
  simp

private lemma gl3Seg0_support (ρ : α) : (gl3Seg0 ρ).support = {ρ} :=
  gl3_support_singleton ρ

private lemma gl3Seg1_support (ρ : α) : (gl3Seg1 ρ).support = {CuspidalShift.shift 1 ρ} :=
  gl3_support_singleton (CuspidalShift.shift 1 ρ)

private lemma gl3Seg2_support (ρ : α) : (gl3Seg2 ρ).support = {CuspidalShift.shift 2 ρ} :=
  gl3_support_singleton (CuspidalShift.shift 2 ρ)

private lemma gl3Seg01_support (ρ : α) :
    (gl3Seg01 ρ).support = {ρ, CuspidalShift.shift 1 ρ} := by
  change (↑((List.range 2).map fun j ↦ CuspidalShift.shift (j : ℤ) ρ) : Multiset α) =
    {ρ, CuspidalShift.shift 1 ρ}
  simp [List.range_succ]
  rfl

private lemma gl3Seg12_support (ρ : α) :
    (gl3Seg12 ρ).support = {CuspidalShift.shift 1 ρ, CuspidalShift.shift 2 ρ} := by
  have h11 : CuspidalShift.shift 1 (CuspidalShift.shift 1 ρ) = CuspidalShift.shift 2 ρ := by
    rw [← CuspidalShift.shift_add]; norm_num
  change (↑((List.range 2).map fun j ↦
      CuspidalShift.shift (j : ℤ) (CuspidalShift.shift 1 ρ)) : Multiset α) =
    {CuspidalShift.shift 1 ρ, CuspidalShift.shift 2 ρ}
  simp [List.range_succ, h11]
  rfl

private lemma gl3Seg012_support (ρ : α) :
    (gl3Seg012 ρ).support = {ρ, CuspidalShift.shift 1 ρ, CuspidalShift.shift 2 ρ} := by
  change (↑((List.range 3).map fun j ↦ CuspidalShift.shift (j : ℤ) ρ) : Multiset α) =
    {ρ, CuspidalShift.shift 1 ρ, CuspidalShift.shift 2 ρ}
  simp [List.range_succ]
  rfl

@[simp]
theorem gl3Steinberg_cuspidalSupport (ρ : α) :
    (gl3Steinberg ρ).cuspidalSupport = gl3Support ρ := by
  simp only [gl3Steinberg, gl3Support, ← Multiset.cons_zero,
    SegmentMultiset.cuspidalSupport_cons, SegmentMultiset.cuspidalSupport_zero, add_zero,
    gl3Seg012_support]

@[simp]
theorem gl3MidLeft_cuspidalSupport (ρ : α) :
    (gl3MidLeft ρ).cuspidalSupport = gl3Support ρ := by
  simp only [gl3MidLeft, gl3Support, Multiset.insert_eq_cons, ← Multiset.cons_zero,
    SegmentMultiset.cuspidalSupport_cons, SegmentMultiset.cuspidalSupport_zero, add_zero,
    gl3Seg0_support, gl3Seg12_support]
  simp only [← Multiset.singleton_add, add_zero]

@[simp]
theorem gl3MidRight_cuspidalSupport (ρ : α) :
    (gl3MidRight ρ).cuspidalSupport = gl3Support ρ := by
  simp only [gl3MidRight, gl3Support, Multiset.insert_eq_cons, ← Multiset.cons_zero,
    SegmentMultiset.cuspidalSupport_cons, SegmentMultiset.cuspidalSupport_zero, add_zero,
    gl3Seg01_support, gl3Seg2_support]
  simp only [← Multiset.singleton_add, add_zero]
  ac_rfl

@[simp]
theorem gl3Trivial_cuspidalSupport (ρ : α) :
    (gl3Trivial ρ).cuspidalSupport = gl3Support ρ := by
  simp only [gl3Trivial, gl3Support, Multiset.insert_eq_cons, ← Multiset.cons_zero,
    SegmentMultiset.cuspidalSupport_cons, SegmentMultiset.cuspidalSupport_zero, add_zero,
    gl3Seg0_support, gl3Seg1_support, gl3Seg2_support]
  simp only [← Multiset.singleton_add, add_zero]

@[simp]
theorem gl3MidLeft_sqLenPotential (ρ : α) : (gl3MidLeft ρ).sqLenPotential = 5 := by
  simp [gl3MidLeft, gl3Seg0, gl3Seg12, Multiset.insert_eq_cons, ← Multiset.cons_zero]

@[simp]
theorem gl3MidRight_sqLenPotential (ρ : α) : (gl3MidRight ρ).sqLenPotential = 5 := by
  simp [gl3MidRight, gl3Seg01, gl3Seg2, Multiset.insert_eq_cons, ← Multiset.cons_zero]

@[simp]
theorem gl3Trivial_sqLenPotential (ρ : α) : (gl3Trivial ρ).sqLenPotential = 3 := by
  simp [gl3Trivial, gl3Seg0, gl3Seg1, gl3Seg2, Multiset.insert_eq_cons, ← Multiset.cons_zero]

theorem gl3Steinberg_isUnlinked (ρ : α) : (gl3Steinberg ρ).IsUnlinked :=
  SegmentMultiset.isUnlinked_singleton _

theorem gl3MidLeft_ne_gl3MidRight (ρ : α) : gl3MidLeft ρ ≠ gl3MidRight ρ := by
  intro heq
  have hmem : gl3Seg0 ρ ∈ gl3MidRight ρ := by
    rw [← heq]; simp [gl3MidLeft]
  simp only [gl3MidRight, Multiset.insert_eq_cons, Multiset.mem_cons,
    Multiset.mem_singleton] at hmem
  rcases hmem with h1 | h2
  · have hlen := congrArg Segment.len h1
    simp [gl3Seg0, gl3Seg01] at hlen
  · have hbase := congrArg Segment.base h2
    simp only [gl3Seg0, gl3Seg2, Segment.singleton_base] at hbase
    have hEq : CuspidalShift.shift 0 ρ = CuspidalShift.shift 2 ρ := by simpa using hbase
    exact gl3_shift_ne (by omega) hEq

theorem gl3Steinberg_ne_gl3MidLeft (ρ : α) : gl3Steinberg ρ ≠ gl3MidLeft ρ := fun h ↦ by
  have := congrArg SegmentMultiset.sqLenPotential h; simp at this

theorem gl3Steinberg_ne_gl3MidRight (ρ : α) : gl3Steinberg ρ ≠ gl3MidRight ρ := fun h ↦ by
  have := congrArg SegmentMultiset.sqLenPotential h; simp at this

theorem gl3Steinberg_ne_gl3Trivial (ρ : α) : gl3Steinberg ρ ≠ gl3Trivial ρ := fun h ↦ by
  have := congrArg SegmentMultiset.sqLenPotential h; simp at this

theorem gl3MidLeft_ne_gl3Trivial (ρ : α) : gl3MidLeft ρ ≠ gl3Trivial ρ := fun h ↦ by
  have := congrArg SegmentMultiset.sqLenPotential h; simp at this

theorem gl3MidRight_ne_gl3Trivial (ρ : α) : gl3MidRight ρ ≠ gl3Trivial ρ := fun h ↦ by
  have := congrArg SegmentMultiset.sqLenPotential h; simp at this

/-- Elementary operation relations forming the $B_2$ diamond
`gl3Steinberg < gl3MidLeft, gl3MidRight < gl3Trivial`. -/
theorem elemOp_gl3Trivial_gl3MidLeft (ρ : α) :
    SegmentMultiset.ElemOp (gl3Trivial ρ) (gl3MidLeft ρ) := by
  have hprec : Segment.Precedes (gl3Seg1 ρ) (gl3Seg2 ρ) := by
    refine ⟨1, by omega, by simp [gl3Seg1], by simp [gl3Seg1, gl3Seg2], ?_⟩
    simp only [gl3Seg1, gl3Seg2, Segment.singleton_base, ← CuspidalShift.shift_add]
    congr 1
  have hgap : Segment.shiftGap hprec = 1 := by
    have hb := Segment.base_eq_shift_shiftGap hprec
    have hb' : CuspidalShift.shift 2 ρ =
        CuspidalShift.shift ((Segment.shiftGap hprec : ℤ) + 1) ρ := by
      simpa only [gl3Seg1, gl3Seg2, Segment.singleton_base, ← CuspidalShift.shift_add] using hb
    have h1 : (2 : ℤ) = (Segment.shiftGap hprec : ℤ) + 1 :=
      CuspidalShift.shift_left_injective ρ hb'
    omega
  have hunion : Segment.precUnion (gl3Seg1 ρ) (gl3Seg2 ρ) hprec = gl3Seg12 ρ :=
    Segment.ext (by rw [Segment.precUnion_base]; rfl)
      (by rw [Segment.precUnion_len, hgap]; rfl)
  have hinter : Segment.precInter (gl3Seg1 ρ) (gl3Seg2 ρ) hprec = none := by
    cases hi : Segment.precInter (gl3Seg1 ρ) (gl3Seg2 ρ) hprec with
    | none => rfl
    | some Δ' =>
      exfalso
      rcases (Segment.mem_precInter_iff hprec Δ'.base).mp ⟨Δ', hi, Δ'.base_mem⟩ with
        ⟨⟨j₁, hj₁, heq₁⟩, ⟨j₂, hj₂, heq₂⟩⟩
      simp only [gl3Seg1, gl3Seg2, Segment.singleton_len,
        Segment.singleton_base] at hj₁ hj₂ heq₁ heq₂
      have hj10 : j₁ = 0 := by omega
      have hj20 : j₂ = 0 := by omega
      subst hj10 hj20
      simp only [Nat.cast_zero, CuspidalShift.shift_zero] at heq₁ heq₂
      exact gl3_shift_ne (by omega) (heq₁.symm.trans heq₂)
  have hop := SegmentMultiset.ElemOp.merge ({gl3Seg0 ρ} : SegmentMultiset α)
    (gl3Seg1 ρ) (gl3Seg2 ρ) hprec
  rw [hunion, hinter, Option.elim_none] at hop
  have hL : gl3Seg1 ρ ::ₘ gl3Seg2 ρ ::ₘ ({gl3Seg0 ρ} : SegmentMultiset α) = gl3Trivial ρ := by
    simp only [gl3Trivial, Multiset.insert_eq_cons, ← Multiset.singleton_add]
    rw [add_comm ({gl3Seg2 ρ} : Multiset _), ← add_assoc, add_comm ({gl3Seg1 ρ} : Multiset _),
      add_assoc]
  have hR : gl3Seg12 ρ ::ₘ ({gl3Seg0 ρ} : SegmentMultiset α) = gl3MidLeft ρ := by
    simp only [gl3MidLeft, Multiset.insert_eq_cons, ← Multiset.singleton_add]
    exact add_comm _ _
  rwa [hL, hR] at hop

theorem elemOp_gl3Trivial_gl3MidRight (ρ : α) :
    SegmentMultiset.ElemOp (gl3Trivial ρ) (gl3MidRight ρ) := by
  have hprec : Segment.Precedes (gl3Seg0 ρ) (gl3Seg1 ρ) :=
    ⟨1, by omega, by simp [gl3Seg0], by simp [gl3Seg0, gl3Seg1], by simp [gl3Seg0, gl3Seg1]⟩
  have hgap : Segment.shiftGap hprec = 1 := by
    have hb := Segment.base_eq_shift_shiftGap hprec
    have hb' : CuspidalShift.shift 1 ρ = CuspidalShift.shift (Segment.shiftGap hprec : ℤ) ρ := by
      simpa only [gl3Seg0, gl3Seg1, Segment.singleton_base] using hb
    have h1 : (1 : ℤ) = (Segment.shiftGap hprec : ℤ) := CuspidalShift.shift_left_injective ρ hb'
    omega
  have hunion : Segment.precUnion (gl3Seg0 ρ) (gl3Seg1 ρ) hprec = gl3Seg01 ρ :=
    Segment.ext (by rw [Segment.precUnion_base]; rfl)
      (by rw [Segment.precUnion_len, hgap]; rfl)
  have hinter : Segment.precInter (gl3Seg0 ρ) (gl3Seg1 ρ) hprec = none := by
    cases hi : Segment.precInter (gl3Seg0 ρ) (gl3Seg1 ρ) hprec with
    | none => rfl
    | some Δ' =>
      exfalso
      rcases (Segment.mem_precInter_iff hprec Δ'.base).mp ⟨Δ', hi, Δ'.base_mem⟩ with
        ⟨⟨j₁, hj₁, heq₁⟩, ⟨j₂, hj₂, heq₂⟩⟩
      simp only [gl3Seg0, gl3Seg1, Segment.singleton_len,
        Segment.singleton_base] at hj₁ hj₂ heq₁ heq₂
      have hj10 : j₁ = 0 := by omega
      have hj20 : j₂ = 0 := by omega
      subst hj10 hj20
      simp only [Nat.cast_zero, CuspidalShift.shift_zero] at heq₁ heq₂
      exact gl3_shift_ne (by omega) ((CuspidalShift.shift_zero ρ).trans (heq₁.symm.trans heq₂))
  have hop := SegmentMultiset.ElemOp.merge ({gl3Seg2 ρ} : SegmentMultiset α)
    (gl3Seg0 ρ) (gl3Seg1 ρ) hprec
  rw [hunion, hinter, Option.elim_none] at hop
  simpa [gl3Trivial, gl3MidRight, Multiset.insert_eq_cons] using hop

theorem zelLE_gl3Steinberg_gl3MidLeft (ρ : α) :
    SegmentMultiset.ZelLE (gl3Steinberg ρ) (gl3MidLeft ρ) :=
  SegmentMultiset.zelLE_of_isUnlinked_of_cuspidalSupport_eq (gl3Steinberg_isUnlinked ρ)
    (by simp)

theorem zelLE_gl3Steinberg_gl3MidRight (ρ : α) :
    SegmentMultiset.ZelLE (gl3Steinberg ρ) (gl3MidRight ρ) :=
  SegmentMultiset.zelLE_of_isUnlinked_of_cuspidalSupport_eq (gl3Steinberg_isUnlinked ρ)
    (by simp)

theorem zelLE_gl3Steinberg_gl3Trivial (ρ : α) :
    SegmentMultiset.ZelLE (gl3Steinberg ρ) (gl3Trivial ρ) :=
  SegmentMultiset.zelLE_of_isUnlinked_of_cuspidalSupport_eq (gl3Steinberg_isUnlinked ρ)
    (by simp)

theorem zelLE_gl3MidLeft_gl3Trivial (ρ : α) :
    SegmentMultiset.ZelLE (gl3MidLeft ρ) (gl3Trivial ρ) :=
  SegmentMultiset.ZelLE.of_elemOp (elemOp_gl3Trivial_gl3MidLeft ρ)

theorem zelLE_gl3MidRight_gl3Trivial (ρ : α) :
    SegmentMultiset.ZelLE (gl3MidRight ρ) (gl3Trivial ρ) :=
  SegmentMultiset.ZelLE.of_elemOp (elemOp_gl3Trivial_gl3MidRight ρ)

theorem not_zelLE_gl3MidLeft_gl3MidRight (ρ : α) :
    ¬ SegmentMultiset.ZelLE (gl3MidLeft ρ) (gl3MidRight ρ) := fun hle ↦ by
  have hlt := SegmentMultiset.ZelLT.sqLenPotential_lt ⟨hle, gl3MidLeft_ne_gl3MidRight ρ⟩
  simp at hlt

theorem not_zelLE_gl3MidRight_gl3MidLeft (ρ : α) :
    ¬ SegmentMultiset.ZelLE (gl3MidRight ρ) (gl3MidLeft ρ) := fun hle ↦ by
  have hlt := SegmentMultiset.ZelLT.sqLenPotential_lt ⟨hle, (gl3MidLeft_ne_gl3MidRight ρ).symm⟩
  simp at hlt

private lemma segment_of_support_subset_gl3 {ρ : α} {Δ : Segment α}
    (hsub : ∀ x ∈ Δ.support, x ∈ gl3Support ρ) :
    Δ = gl3Seg0 ρ ∨ Δ = gl3Seg1 ρ ∨ Δ = gl3Seg2 ρ ∨
      Δ = gl3Seg01 ρ ∨ Δ = gl3Seg12 ρ ∨ Δ = gl3Seg012 ρ := by
  have hbase_mem : Δ.base ∈ gl3Support ρ := hsub Δ.base (Segment.mem_support_iff.mpr Δ.base_mem)
  have hmem_iff : ∀ k : ℕ, k < Δ.len → CuspidalShift.shift (k : ℤ) Δ.base ∈ gl3Support ρ :=
    fun k hk ↦ hsub _ (Segment.mem_support_iff.mpr ⟨k, hk, rfl⟩)
  have hno3 : ∀ a : ℤ, CuspidalShift.shift a ρ ∈ gl3Support ρ → a = 0 ∨ a = 1 ∨ a = 2 := by
    intro a ha
    simp only [gl3Support, Multiset.insert_eq_cons, Multiset.mem_cons,
      Multiset.mem_singleton] at ha
    rcases ha with h0 | h1 | h2
    · left; exact CuspidalShift.shift_left_injective ρ (h0.trans (CuspidalShift.shift_zero ρ).symm)
    · right; left; exact CuspidalShift.shift_left_injective ρ h1
    · right; right; exact CuspidalShift.shift_left_injective ρ h2
  simp only [gl3Support, Multiset.insert_eq_cons, Multiset.mem_cons,
    Multiset.mem_singleton] at hbase_mem
  rcases hbase_mem with hb0 | hb1 | hb2
  · have hlen_le : Δ.len ≤ 3 := by
      by_contra hgt
      have h3 := hmem_iff 3 (by omega)
      rw [hb0] at h3
      have := hno3 3 h3
      omega
    have hpos := Δ.len_pos
    interval_cases h : Δ.len
    · exact Or.inl (Segment.ext hb0 h)
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Segment.ext hb0 h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Segment.ext hb0 h)))))
  · have hlen_le : Δ.len ≤ 2 := by
      by_contra hgt
      have h2 := hmem_iff 2 (by omega)
      rw [hb1, ← CuspidalShift.shift_add] at h2
      have := hno3 (2 + 1) h2
      omega
    have hpos := Δ.len_pos
    interval_cases h : Δ.len
    · exact Or.inr (Or.inl (Segment.ext hb1 h))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Segment.ext hb1 h)))))
  · have hlen_le : Δ.len ≤ 1 := by
      by_contra hgt
      have h1 := hmem_iff 1 (by omega)
      rw [hb2, ← CuspidalShift.shift_add] at h1
      have := hno3 (1 + 2) h1
      omega
    have hpos := Δ.len_pos
    have h1 : Δ.len = 1 := by omega
    exact Or.inr (Or.inr (Or.inl (Segment.ext hb2 h1)))

/-- **Exact Fiber Completeness for $\mathrm{GL}_3$**: the cuspidal support fiber of
$\{\rho, \nu\rho, \nu^2\rho\}$ consists of **precisely** the $4$ segment multisets
`gl3Steinberg ρ`, `gl3MidLeft ρ`, `gl3MidRight ρ`, and `gl3Trivial ρ`. -/
theorem mem_gl3_fiber_iff {ρ : α} (a : SegmentMultiset α) :
    a.cuspidalSupport = gl3Support ρ ↔
      a = gl3Steinberg ρ ∨ a = gl3MidLeft ρ ∨ a = gl3MidRight ρ ∨ a = gl3Trivial ρ := by
  constructor
  · intro hsupp
    have hcard : a.cuspidalSupport.card = 3 := by
      rw [hsupp]; simp [gl3Support]
    have hseg : ∀ Δ ∈ a, Δ = gl3Seg0 ρ ∨ Δ = gl3Seg1 ρ ∨ Δ = gl3Seg2 ρ ∨
        Δ = gl3Seg01 ρ ∨ Δ = gl3Seg12 ρ ∨ Δ = gl3Seg012 ρ := fun Δ hΔ ↦
      segment_of_support_subset_gl3 fun x hx ↦ by
        rw [← hsupp]
        exact SegmentMultiset.mem_cuspidalSupport_iff.mpr
          ⟨Δ, hΔ, Segment.mem_support_iff.mp hx⟩
    have hne0 : a ≠ 0 := by
      intro h0; rw [h0] at hcard; simp at hcard
    obtain ⟨Δ₁, hΔ₁_mem⟩ := Multiset.exists_mem_of_ne_zero hne0
    obtain ⟨rest₁, rfl⟩ := Multiset.exists_cons_of_mem hΔ₁_mem
    have hΔ₁ := hseg Δ₁ (by simp)
    have hsupp1 : Δ₁.support + SegmentMultiset.cuspidalSupport rest₁ = gl3Support ρ := by
      simpa using hsupp
    have hsum_len : ∀ (m : SegmentMultiset α), m.cuspidalSupport.card = 0 → m = 0 := by
      intro m hm
      by_contra hne
      obtain ⟨Δ, hΔ⟩ := Multiset.exists_mem_of_ne_zero hne
      obtain ⟨r, rfl⟩ := Multiset.exists_cons_of_mem hΔ
      simp only [SegmentMultiset.cuspidalSupport_cons, Multiset.card_add,
        Segment.card_support] at hm
      have := Δ.len_pos; omega
    have hsing_supp : ∀ (m : SegmentMultiset α) (x : α),
        m.cuspidalSupport = {x} → m = {Segment.singleton x} := by
      intro m x hm
      have hmne : m ≠ 0 := fun h0 ↦ by rw [h0] at hm; simp at hm
      obtain ⟨Δ, hΔ⟩ := Multiset.exists_mem_of_ne_zero hmne
      obtain ⟨r, rfl⟩ := Multiset.exists_cons_of_mem hΔ
      have hc := congrArg Multiset.card hm
      simp only [SegmentMultiset.cuspidalSupport_cons, Multiset.card_add, Segment.card_support,
        Multiset.card_singleton] at hc
      have hlen1 : Δ.len = 1 := by have := Δ.len_pos; omega
      have hr0 : r = 0 := hsum_len r (by omega)
      subst hr0
      simp only [SegmentMultiset.cuspidalSupport_cons, SegmentMultiset.cuspidalSupport_zero,
        add_zero] at hm
      have hxmem : Δ.base ∈ ({x} : Multiset α) := by
        rw [← hm]; exact Segment.mem_support_iff.mpr Δ.base_mem
      have hbase : Δ.base = x := Multiset.mem_singleton.mp hxmem
      have hΔeq : Δ = Segment.singleton x := Segment.ext hbase hlen1
      simp [hΔeq]
    have hpair_supp : ∀ (m : SegmentMultiset α) (x : α),
        m.cuspidalSupport = {x, CuspidalShift.shift 1 x} →
        m = {⟨x, 2, by omega⟩} ∨
          m = {Segment.singleton x, Segment.singleton (CuspidalShift.shift 1 x)} := by
      intro m x hm
      have hmne : m ≠ 0 := fun h0 ↦ by rw [h0] at hm; simp at hm
      obtain ⟨Δ, hΔ⟩ := Multiset.exists_mem_of_ne_zero hmne
      obtain ⟨r, rfl⟩ := Multiset.exists_cons_of_mem hΔ
      have hc := congrArg Multiset.card hm
      simp only [SegmentMultiset.cuspidalSupport_cons, Multiset.card_add, Segment.card_support,
        Multiset.insert_eq_cons, Multiset.card_cons, Multiset.card_singleton] at hc
      have hpos := Δ.len_pos
      have hle2 : Δ.len ≤ 2 := by omega
      interval_cases hl : Δ.len
      · have hbase_mem : Δ.base ∈ ({x, CuspidalShift.shift 1 x} : Multiset α) := by
          rw [← hm, SegmentMultiset.cuspidalSupport_cons]
          exact Multiset.mem_add.mpr (Or.inl (Segment.mem_support_iff.mpr Δ.base_mem))
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons,
          Multiset.mem_singleton] at hbase_mem
        rcases hbase_mem with hb | hb
        · have hΔeq : Δ = Segment.singleton x := Segment.ext hb hl
          subst hΔeq
          have hΔs : (Segment.singleton x).support = {x} := gl3_support_singleton x
          rw [SegmentMultiset.cuspidalSupport_cons, hΔs, Multiset.insert_eq_cons,
            Multiset.singleton_add] at hm
          have hrs : SegmentMultiset.cuspidalSupport r = {CuspidalShift.shift 1 x} := by
            simpa using hm
          rw [hsing_supp r _ hrs]
          exact Or.inr rfl
        · have hΔeq : Δ = Segment.singleton (CuspidalShift.shift 1 x) := Segment.ext hb hl
          subst hΔeq
          have hΔs :
              (Segment.singleton (CuspidalShift.shift 1 x)).support = {CuspidalShift.shift 1 x} :=
            gl3_support_singleton (CuspidalShift.shift 1 x)
          rw [SegmentMultiset.cuspidalSupport_cons, hΔs, Multiset.pair_comm x,
            Multiset.insert_eq_cons, Multiset.singleton_add] at hm
          have hrs : SegmentMultiset.cuspidalSupport r = {x} := by simpa using hm
          rw [hsing_supp r _ hrs]
          exact Or.inr (Multiset.pair_comm _ _)
      · have hr0 : r = 0 := hsum_len r (by omega)
        subst hr0
        simp only [SegmentMultiset.cuspidalSupport_cons, SegmentMultiset.cuspidalSupport_zero,
          add_zero] at hm
        have hbase_mem : Δ.base ∈ ({x, CuspidalShift.shift 1 x} : Multiset α) := by
          rw [← hm]; exact Segment.mem_support_iff.mpr Δ.base_mem
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons,
          Multiset.mem_singleton] at hbase_mem
        rcases hbase_mem with hb | hb
        · have hΔeq : Δ = ⟨x, 2, by omega⟩ := Segment.ext hb hl
          exact Or.inl (by simp [hΔeq])
        · exfalso
          have h1mem :
              CuspidalShift.shift 1 Δ.base ∈ ({x, CuspidalShift.shift 1 x} : Multiset α) := by
            rw [← hm]; exact Segment.mem_support_iff.mpr ⟨1, by omega, rfl⟩
          rw [hb, ← CuspidalShift.shift_add] at h1mem
          simp only [Multiset.insert_eq_cons, Multiset.mem_cons,
            Multiset.mem_singleton] at h1mem
          rcases h1mem with h0 | h1
          · exact gl3_shift_ne (a := 1 + 1) (b := 0) (by omega)
              (h0.trans (CuspidalShift.shift_zero x).symm)
          · exact gl3_shift_ne (a := 1 + 1) (b := 1) (by omega) h1
    rcases hΔ₁ with rfl | rfl | rfl | rfl | rfl | rfl
    · -- Δ₁ = [ρ]
      rw [gl3Seg0_support, gl3Support, Multiset.insert_eq_cons, Multiset.singleton_add] at hsupp1
      have hr : SegmentMultiset.cuspidalSupport rest₁ =
          {CuspidalShift.shift 1 ρ, CuspidalShift.shift 1 (CuspidalShift.shift 1 ρ)} := by
        have h11 : CuspidalShift.shift 1 (CuspidalShift.shift 1 ρ) = CuspidalShift.shift 2 ρ := by
          rw [← CuspidalShift.shift_add]; norm_num
        rw [h11]; simpa using hsupp1
      rcases hpair_supp rest₁ (CuspidalShift.shift 1 ρ) hr with hrest | hrest
      · rw [hrest]; exact Or.inr (Or.inl rfl)
      · have h11 : CuspidalShift.shift 1 (CuspidalShift.shift 1 ρ) = CuspidalShift.shift 2 ρ := by
          rw [← CuspidalShift.shift_add]; norm_num
        rw [hrest, h11]
        exact Or.inr (Or.inr (Or.inr rfl))
    · -- Δ₁ = [νρ]
      rw [gl3Seg1_support] at hsupp1
      have hswap :
          gl3Support ρ = CuspidalShift.shift 1 ρ ::ₘ ({ρ, CuspidalShift.shift 2 ρ} : Multiset α) :=
        by
        simp only [gl3Support, Multiset.insert_eq_cons, ← Multiset.singleton_add]
        ac_rfl
      rw [hswap, Multiset.singleton_add] at hsupp1
      have hr : SegmentMultiset.cuspidalSupport rest₁ = {ρ, CuspidalShift.shift 2 ρ} := by
        simpa using hsupp1
      have hrne : rest₁ ≠ 0 := fun h0 ↦ by rw [h0] at hr; simp at hr
      obtain ⟨Δ₂, hΔ₂_mem⟩ := Multiset.exists_mem_of_ne_zero hrne
      obtain ⟨r₂, rfl⟩ := Multiset.exists_cons_of_mem hΔ₂_mem
      have hΔ₂_len : Δ₂.len = 1 := by
        have hle : Δ₂.len ≤ 2 := by
          have hc := congrArg Multiset.card hr
          simp only [SegmentMultiset.cuspidalSupport_cons, Multiset.card_add,
            Segment.card_support, Multiset.insert_eq_cons, Multiset.card_cons,
            Multiset.card_singleton] at hc
          omega
        have hpos := Δ₂.len_pos
        by_contra hne1
        have h2 : Δ₂.len = 2 := by omega
        have hb : Δ₂.base ∈ ({ρ, CuspidalShift.shift 2 ρ} : Multiset α) := by
          rw [← hr, SegmentMultiset.cuspidalSupport_cons]
          exact Multiset.mem_add.mpr (Or.inl (Segment.mem_support_iff.mpr Δ₂.base_mem))
        have h1 : CuspidalShift.shift 1 Δ₂.base ∈ ({ρ, CuspidalShift.shift 2 ρ} : Multiset α) := by
          rw [← hr, SegmentMultiset.cuspidalSupport_cons]
          exact Multiset.mem_add.mpr (Or.inl (Segment.mem_support_iff.mpr ⟨1, by omega, rfl⟩))
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hb h1
        rcases hb with hb | hb <;> rw [hb] at h1
        · rcases h1 with h10 | h12
          · exact gl3_shift_ne (by omega) (h10.trans (CuspidalShift.shift_zero ρ).symm)
          · exact gl3_shift_ne (by omega) h12
        · rw [← CuspidalShift.shift_add] at h1
          rcases h1 with h10 | h12
          · exact gl3_shift_ne (a := 1 + 2) (b := 0) (by omega)
              (h10.trans (CuspidalShift.shift_zero ρ).symm)
          · exact gl3_shift_ne (a := 1 + 2) (b := 2) (by omega) h12
      have hb : Δ₂.base ∈ ({ρ, CuspidalShift.shift 2 ρ} : Multiset α) := by
        rw [← hr, SegmentMultiset.cuspidalSupport_cons]
        exact Multiset.mem_add.mpr (Or.inl (Segment.mem_support_iff.mpr Δ₂.base_mem))
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hb
      rcases hb with hb | hb
      · have hΔ₂eq : Δ₂ = gl3Seg0 ρ := Segment.ext hb hΔ₂_len
        subst hΔ₂eq
        rw [SegmentMultiset.cuspidalSupport_cons, gl3Seg0_support, Multiset.insert_eq_cons,
          Multiset.singleton_add] at hr
        have hr2s : SegmentMultiset.cuspidalSupport r₂ = {CuspidalShift.shift 2 ρ} := by
          simpa using hr
        rw [hsing_supp r₂ _ hr2s]
        right; right; right
        simp only [gl3Trivial, gl3Seg2, Multiset.insert_eq_cons, ← Multiset.singleton_add]
        ac_rfl
      · have hΔ₂eq : Δ₂ = gl3Seg2 ρ := Segment.ext hb hΔ₂_len
        subst hΔ₂eq
        rw [SegmentMultiset.cuspidalSupport_cons, gl3Seg2_support, Multiset.pair_comm ρ,
          Multiset.insert_eq_cons, Multiset.singleton_add] at hr
        have hr2s : SegmentMultiset.cuspidalSupport r₂ = {ρ} := by simpa using hr
        rw [hsing_supp r₂ _ hr2s]
        right; right; right
        simp only [gl3Trivial, gl3Seg0, Multiset.insert_eq_cons, ← Multiset.singleton_add]
        rw [add_comm ({gl3Seg2 ρ} : Multiset _), ← add_assoc, add_comm ({gl3Seg1 ρ} : Multiset _),
          add_assoc]
    · -- Δ₁ = [ν^2 ρ]
      rw [gl3Seg2_support] at hsupp1
      have hswap :
          gl3Support ρ = CuspidalShift.shift 2 ρ ::ₘ ({ρ, CuspidalShift.shift 1 ρ} : Multiset α) :=
        by
        simp only [gl3Support, Multiset.insert_eq_cons, ← Multiset.singleton_add]
        ac_rfl
      rw [hswap, Multiset.singleton_add] at hsupp1
      have hr : SegmentMultiset.cuspidalSupport rest₁ = {ρ, CuspidalShift.shift 1 ρ} := by
        simpa using hsupp1
      rcases hpair_supp rest₁ ρ hr with hrest | hrest
      · rw [hrest]; right; right; left
        exact Multiset.pair_comm _ _
      · rw [hrest]; right; right; right
        simp only [gl3Trivial, gl3Seg0, gl3Seg1, Multiset.insert_eq_cons, ← Multiset.singleton_add]
        rw [add_comm ({gl3Seg2 ρ} : Multiset _), ← add_assoc,
          add_comm ({Segment.singleton ρ} : Multiset _), add_assoc]
    · -- Δ₁ = [ρ, νρ]
      rw [gl3Seg01_support] at hsupp1
      have hswap :
          gl3Support ρ = ({ρ, CuspidalShift.shift 1 ρ} : Multiset α) + {CuspidalShift.shift 2 ρ} :=
        by
        simp only [gl3Support, Multiset.insert_eq_cons, ← Multiset.singleton_add]
        ac_rfl
      rw [hswap] at hsupp1
      have hr : SegmentMultiset.cuspidalSupport rest₁ = {CuspidalShift.shift 2 ρ} :=
        add_left_cancel hsupp1
      rw [hsing_supp rest₁ _ hr]
      exact Or.inr (Or.inr (Or.inl rfl))
    · -- Δ₁ = [νρ, ν^2 ρ]
      rw [gl3Seg12_support] at hsupp1
      have hswap :
          gl3Support ρ =
            ({CuspidalShift.shift 1 ρ, CuspidalShift.shift 2 ρ} : Multiset α) + {ρ} := by
        simp only [gl3Support, Multiset.insert_eq_cons, ← Multiset.singleton_add]
        ac_rfl
      rw [hswap] at hsupp1
      have hr : SegmentMultiset.cuspidalSupport rest₁ = {ρ} := add_left_cancel hsupp1
      rw [hsing_supp rest₁ _ hr]
      exact Or.inr (Or.inl (Multiset.pair_comm _ _))
    · -- Δ₁ = [ρ, νρ, ν^2 ρ]
      rw [gl3Seg012_support] at hsupp1
      have hr : SegmentMultiset.cuspidalSupport rest₁ = 0 := by
        have := congrArg Multiset.card hsupp1
        simp only [Multiset.card_add, gl3Support, Multiset.insert_eq_cons, Multiset.card_cons,
          Multiset.card_singleton] at this
        exact Multiset.card_eq_zero.mp (by omega)
      rw [hsum_len rest₁ (by rw [hr]; rfl)]
      exact Or.inl rfl
  · rintro (rfl | rfl | rfl | rfl) <;> simp

theorem strictBelowFinset_gl3MidLeft (ρ : α) :
    strictBelowFinset (gl3MidLeft ρ) = {gl3Steinberg ρ} := by
  ext b
  rw [mem_strictBelowFinset_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨hle, hne⟩
    have hsupp := hle.cuspidalSupport_eq.trans (gl3MidLeft_cuspidalSupport ρ)
    rcases (mem_gl3_fiber_iff b).mp hsupp with rfl | rfl | rfl | rfl
    · rfl
    · exact (hne rfl).elim
    · exact (not_zelLE_gl3MidRight_gl3MidLeft ρ hle).elim
    · have hlt := SegmentMultiset.ZelLT.sqLenPotential_lt ⟨hle, hne⟩; simp at hlt
  · rintro rfl
    exact ⟨zelLE_gl3Steinberg_gl3MidLeft ρ, gl3Steinberg_ne_gl3MidLeft ρ⟩

theorem strictBelowFinset_gl3MidRight (ρ : α) :
    strictBelowFinset (gl3MidRight ρ) = {gl3Steinberg ρ} := by
  ext b
  rw [mem_strictBelowFinset_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨hle, hne⟩
    have hsupp := hle.cuspidalSupport_eq.trans (gl3MidRight_cuspidalSupport ρ)
    rcases (mem_gl3_fiber_iff b).mp hsupp with rfl | rfl | rfl | rfl
    · rfl
    · exact (not_zelLE_gl3MidLeft_gl3MidRight ρ hle).elim
    · exact (hne rfl).elim
    · have hlt := SegmentMultiset.ZelLT.sqLenPotential_lt ⟨hle, hne⟩; simp at hlt
  · rintro rfl
    exact ⟨zelLE_gl3Steinberg_gl3MidRight ρ, gl3Steinberg_ne_gl3MidRight ρ⟩

theorem strictBelowFinset_gl3Trivial (ρ : α) [DecidableEq (SegmentMultiset α)] :
    strictBelowFinset (gl3Trivial ρ) =
      {gl3Steinberg ρ, gl3MidLeft ρ, gl3MidRight ρ} := by
  ext b
  rw [mem_strictBelowFinset_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hle, hne⟩
    have hsupp := hle.cuspidalSupport_eq.trans (gl3Trivial_cuspidalSupport ρ)
    rcases (mem_gl3_fiber_iff b).mp hsupp with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact (hne rfl).elim
  · rintro (rfl | rfl | rfl)
    · exact ⟨zelLE_gl3Steinberg_gl3Trivial ρ, gl3Steinberg_ne_gl3Trivial ρ⟩
    · exact ⟨zelLE_gl3MidLeft_gl3Trivial ρ, gl3MidLeft_ne_gl3Trivial ρ⟩
    · exact ⟨zelLE_gl3MidRight_gl3Trivial ρ, gl3MidRight_ne_gl3Trivial ρ⟩

end GL3Block

/-! ### Section 2: Exact $\mathrm{GL}_3$ Irreducibles, Involution, Derivatives,
  and $4 \times 4$ Matrix -/

noncomputable section

section GL3IrrBasic

variable {α : Type u}

/-- Genuine $\mathrm{GL}_3$ $1$-dimensional trivial/determinant class $\mathbf{1}_3 =
L(\mathfrak{a}_3) = [Z([\rho, \nu\rho, \nu^2\rho])]$. -/
def gl3Irr3 (ρ : α) : ZelevinskyRing α := ZelevinskyRing.ZClass (gl3Seg012 ρ)

theorem gl3Irr3_def (ρ : α) :
    gl3Irr3 ρ = ZelevinskyRing.ZClass (gl3Seg012 ρ) := by rfl

@[simp] theorem topDeriv_gl3Irr3 (ρ : α) : ZelevinskyRing.topDeriv (gl3Irr3 ρ) = 0 := by
  simp [gl3Irr3, gl3Seg012]

/-- Exact Bernstein–Zelevinsky total derivative of $\mathbf{1}_3$:
$\mathcal{D}(\mathbf{1}_3) = [Z([\rho, \nu^2\rho])] + [Z([\rho, \nu\rho])]$. -/
theorem bzDerivative_gl3Irr3 (ρ : α) :
    ZelevinskyRing.bzDerivative (gl3Irr3 ρ) =
      ZelevinskyRing.ZClass (gl3Seg012 ρ) + ZelevinskyRing.ZClass (gl3Seg01 ρ) := by
  rw [gl3Irr3, ZelevinskyRing.bzDerivative_ZClass]
  rfl

end GL3IrrBasic

section GL3IrrShift

variable {α : Type u} [CuspidalShift α]

/-- Genuine $\mathrm{GL}_3$ Steinberg class $\mathrm{St}_3 = L(\mathfrak{a}_0) =
[Q([\rho, \nu\rho, \nu^2\rho])]$. -/
def gl3Irr0 (ρ : α) : ZelevinskyRing α := ZelevinskyRing.QClass (gl3Seg012 ρ)

theorem gl3Irr0_def (ρ : α) :
    gl3Irr0 ρ = ZelevinskyRing.QClass (gl3Seg012 ρ) := by rfl

/-- Genuine $\mathrm{GL}_3$ intermediate irreducible $L(\mathfrak{a}_1) =
L(\{[\rho], [\nu\rho, \nu^2\rho]\}) = [Z([\rho, \nu\rho])][Z([\nu^2\rho])] -
[Z([\rho, \nu^2\rho])]$. -/
def gl3Irr1 (ρ : α) : ZelevinskyRing α :=
  ZelevinskyRing.ZClass (gl3Seg01 ρ) * ZelevinskyRing.ZClass (gl3Seg2 ρ) -
    ZelevinskyRing.ZClass (gl3Seg012 ρ)

theorem gl3Irr1_def (ρ : α) :
    gl3Irr1 ρ =
      ZelevinskyRing.ZClass (gl3Seg01 ρ) * ZelevinskyRing.ZClass (gl3Seg2 ρ) -
        ZelevinskyRing.ZClass (gl3Seg012 ρ) := by rfl

/-- Genuine $\mathrm{GL}_3$ intermediate irreducible $L(\mathfrak{a}_2) =
L(\{[\rho, \nu\rho], [\nu^2\rho]\}) = [Z([\rho])][Z([\nu\rho, \nu^2\rho])] -
[Z([\rho, \nu^2\rho])]$. -/
def gl3Irr2 (ρ : α) : ZelevinskyRing α :=
  ZelevinskyRing.ZClass (gl3Seg0 ρ) * ZelevinskyRing.ZClass (gl3Seg12 ρ) -
    ZelevinskyRing.ZClass (gl3Seg012 ρ)

theorem gl3Irr2_def (ρ : α) :
    gl3Irr2 ρ =
      ZelevinskyRing.ZClass (gl3Seg0 ρ) * ZelevinskyRing.ZClass (gl3Seg12 ρ) -
        ZelevinskyRing.ZClass (gl3Seg012 ρ) := by rfl

/-- Exact polynomial expansion of $\mathrm{St}_3 = [Q([\rho, \nu\rho, \nu^2\rho])]$ in the
Zelevinsky basis. -/
theorem gl3Irr0_eq_Z_expansion (ρ : α) :
    gl3Irr0 ρ =
      ZelevinskyRing.ZClass (gl3Seg0 ρ) * ZelevinskyRing.ZClass (gl3Seg1 ρ) *
          ZelevinskyRing.ZClass (gl3Seg2 ρ) -
        ZelevinskyRing.ZClass (gl3Seg0 ρ) * ZelevinskyRing.ZClass (gl3Seg12 ρ) -
        ZelevinskyRing.ZClass (gl3Seg01 ρ) * ZelevinskyRing.ZClass (gl3Seg2 ρ) +
        ZelevinskyRing.ZClass (gl3Seg012 ρ) := by
  have h11 : CuspidalShift.shift 1 (CuspidalShift.shift 1 ρ) = CuspidalShift.shift 2 ρ := by
    rw [← CuspidalShift.shift_add]; norm_num
  rw [gl3Irr0, ZelevinskyRing.QClass_def]
  change ZelevinskyRing.segQ ρ 3 = _
  rw [ZelevinskyRing.segQ_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [zero_add, pow_zero, one_zsmul, pow_one, neg_one_zsmul,
    show (-1 : ℤ) ^ 2 = 1 by norm_num, Nat.sub_self, ZelevinskyRing.segQ_zero, mul_one,
    show (2 : ℕ) - 1 = 1 by omega, show (2 : ℕ) - 0 = 2 by omega, ZelevinskyRing.segQ_one,
    ZelevinskyRing.segQ_two, Nat.cast_one, show ((1 + 1 : ℕ) : ℤ) = 2 by norm_num, h11]
  change ZelevinskyRing.ZClass (gl3Seg0 ρ) *
        (ZelevinskyRing.ZClass (gl3Seg1 ρ) * ZelevinskyRing.ZClass (gl3Seg2 ρ) -
          ZelevinskyRing.ZClass (gl3Seg12 ρ)) +
      -(ZelevinskyRing.ZClass (gl3Seg01 ρ) * ZelevinskyRing.ZClass (gl3Seg2 ρ)) +
      ZelevinskyRing.ZClass (gl3Seg012 ρ) = _
  ring

theorem standardModule_gl3Steinberg_decomp (ρ : α) :
    standardModule (gl3Steinberg ρ) = gl3Irr0 ρ := by
  simp [gl3Steinberg, gl3Irr0]

theorem standardModule_gl3MidLeft_decomp (ρ : α) :
    standardModule (gl3MidLeft ρ) = gl3Irr1 ρ + gl3Irr0 ρ := by
  have h11 : CuspidalShift.shift 1 (CuspidalShift.shift 1 ρ) = CuspidalShift.shift 2 ρ := by
    rw [← CuspidalShift.shift_add]; norm_num
  have hq12 : ZelevinskyRing.QClass (gl3Seg12 ρ) =
      ZelevinskyRing.ZClass (gl3Seg1 ρ) * ZelevinskyRing.ZClass (gl3Seg2 ρ) -
        ZelevinskyRing.ZClass (gl3Seg12 ρ) := by
    rw [ZelevinskyRing.QClass_def]
    change ZelevinskyRing.segQ (CuspidalShift.shift 1 ρ) 2 = _
    rw [ZelevinskyRing.segQ_two, h11]
    rfl
  have hq0 : ZelevinskyRing.QClass (gl3Seg0 ρ) = ZelevinskyRing.ZClass (gl3Seg0 ρ) :=
    ZelevinskyRing.QClass_singleton ρ
  simp only [gl3MidLeft, Multiset.insert_eq_cons, standardModule_cons, standardModule_singleton]
  rw [hq0, hq12, gl3Irr1, gl3Irr0_eq_Z_expansion]
  ring

theorem standardModule_gl3MidRight_decomp (ρ : α) :
    standardModule (gl3MidRight ρ) = gl3Irr2 ρ + gl3Irr0 ρ := by
  have hq01 : ZelevinskyRing.QClass (gl3Seg01 ρ) =
      ZelevinskyRing.ZClass (gl3Seg0 ρ) * ZelevinskyRing.ZClass (gl3Seg1 ρ) -
        ZelevinskyRing.ZClass (gl3Seg01 ρ) := by
    rw [ZelevinskyRing.QClass_def]
    change ZelevinskyRing.segQ ρ 2 = _
    rw [ZelevinskyRing.segQ_two]
    rfl
  have hq2 : ZelevinskyRing.QClass (gl3Seg2 ρ) = ZelevinskyRing.ZClass (gl3Seg2 ρ) :=
    ZelevinskyRing.QClass_singleton (CuspidalShift.shift 2 ρ)
  simp only [gl3MidRight, Multiset.insert_eq_cons, standardModule_cons, standardModule_singleton]
  rw [hq01, hq2, gl3Irr2, gl3Irr0_eq_Z_expansion]
  ring

/-- **Exact length-$4$ Grothendieck decomposition of the $\mathrm{GL}_3$ principal series**
$[\rho] \times [\nu\rho] \times [\nu^2\rho] = \mathbf{1}_3 + L(\mathfrak{a}_1) +
L(\mathfrak{a}_2) + \mathrm{St}_3$. -/
theorem standardModule_gl3Trivial_decomp (ρ : α) :
    standardModule (gl3Trivial ρ) =
      gl3Irr3 ρ + gl3Irr1 ρ + gl3Irr2 ρ + gl3Irr0 ρ := by
  have hq0 : ZelevinskyRing.QClass (gl3Seg0 ρ) = ZelevinskyRing.ZClass (gl3Seg0 ρ) :=
    ZelevinskyRing.QClass_singleton ρ
  have hq1 : ZelevinskyRing.QClass (gl3Seg1 ρ) = ZelevinskyRing.ZClass (gl3Seg1 ρ) :=
    ZelevinskyRing.QClass_singleton (CuspidalShift.shift 1 ρ)
  have hq2 : ZelevinskyRing.QClass (gl3Seg2 ρ) = ZelevinskyRing.ZClass (gl3Seg2 ρ) :=
    ZelevinskyRing.QClass_singleton (CuspidalShift.shift 2 ρ)
  simp only [gl3Trivial, Multiset.insert_eq_cons, standardModule_cons, standardModule_singleton]
  rw [hq0, hq1, hq2, gl3Irr3, gl3Irr1, gl3Irr2, gl3Irr0_eq_Z_expansion]
  ring

/-- Exact Zelevinsky / Moeglin–Waldspurger involution table on the $4$ $\mathrm{GL}_3$
irreducibles: $\iota(\mathrm{St}_3) = \mathbf{1}_3$, $\iota(L(\mathfrak{a}_1)) =
L(\mathfrak{a}_2)$, $\iota(L(\mathfrak{a}_2)) = L(\mathfrak{a}_1)$,
$\iota(\mathbf{1}_3) = \mathrm{St}_3$. -/
theorem zelInvolution_gl3Irr0 (ρ : α) :
    ZelevinskyRing.zelInvolution (gl3Irr0 ρ) = gl3Irr3 ρ := by
  simp [gl3Irr0, gl3Irr3]

theorem zelInvolution_gl3Irr3 (ρ : α) :
    ZelevinskyRing.zelInvolution (gl3Irr3 ρ) = gl3Irr0 ρ := by
  simp [gl3Irr0, gl3Irr3]

theorem zelInvolution_gl3Irr1 (ρ : α) :
    ZelevinskyRing.zelInvolution (gl3Irr1 ρ) = gl3Irr2 ρ := by
  have h1 : ZelevinskyRing.zelInvolution (gl3Irr1 ρ) =
      standardModule (gl3MidRight ρ) - gl3Irr0 ρ := by
    simp [gl3Irr1, gl3Irr0, gl3MidRight, Multiset.insert_eq_cons]
  rw [h1, standardModule_gl3MidRight_decomp]
  abel

theorem zelInvolution_gl3Irr2 (ρ : α) :
    ZelevinskyRing.zelInvolution (gl3Irr2 ρ) = gl3Irr1 ρ := by
  rw [← zelInvolution_gl3Irr1 ρ, ZelevinskyRing.zelInvolution_involutive]

/-- Exact top Bernstein–Zelevinsky derivatives on the $4$ $\mathrm{GL}_3$ irreducibles:
$\mathrm{St}_3$ is the unique generic constituent. -/
@[simp] theorem topDeriv_gl3Irr0 (ρ : α) : ZelevinskyRing.topDeriv (gl3Irr0 ρ) = 1 := by
  simp [gl3Irr0]

@[simp] theorem topDeriv_gl3Irr1 (ρ : α) : ZelevinskyRing.topDeriv (gl3Irr1 ρ) = 0 := by
  simp [gl3Irr1, gl3Seg01, gl3Seg012]

@[simp] theorem topDeriv_gl3Irr2 (ρ : α) : ZelevinskyRing.topDeriv (gl3Irr2 ρ) = 0 := by
  simp [gl3Irr2, gl3Seg12, gl3Seg012]

/-- Exact Bernstein–Zelevinsky total derivative of $\mathrm{St}_3$:
$\mathcal{D}(\mathrm{St}_3) = \mathrm{St}_3 + [Q([\nu\rho, \nu^2\rho])] + [Q([\nu^2\rho])] + 1$. -/
theorem bzDerivative_gl3Irr0 (ρ : α) :
    ZelevinskyRing.bzDerivative (gl3Irr0 ρ) =
      ZelevinskyRing.QClass (gl3Seg012 ρ) + ZelevinskyRing.QClass (gl3Seg12 ρ) +
        ZelevinskyRing.QClass (gl3Seg2 ρ) + 1 := by
  rw [gl3Irr0, ZelevinskyRing.bzDerivative_QClass, ZelevinskyRing.QClass_def,
    ZelevinskyRing.QClass_def, ZelevinskyRing.QClass_def]
  change ∑ m ∈ Finset.range 4, ZelevinskyRing.segQ (CuspidalShift.shift (m : ℤ) ρ) (3 - m) = _
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.cast_zero, CuspidalShift.shift_zero, Nat.sub_zero, Nat.cast_one, Nat.cast_ofNat,
    Nat.sub_self, ZelevinskyRing.segQ_zero]
  rfl

end GL3IrrShift

/-- Exact $4 \times 4$ Kazhdan–Lusztig / Zelevinsky multiplicity matrix $M_{\mathrm{GL}_3}$ on
the $\mathrm{GL}_3$ block ordered $(\mathfrak{a}_0, \mathfrak{a}_1, \mathfrak{a}_2,
\mathfrak{a}_3)$. -/
@[expose] def gl3MultMatrix : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 0, 0, 0;
     1, 1, 0, 0;
     1, 0, 1, 0;
     1, 1, 1, 1]

theorem gl3MultMatrix_def :
    gl3MultMatrix =
      !![1, 0, 0, 0;
         1, 1, 0, 0;
         1, 0, 1, 0;
         1, 1, 1, 1] := rfl

/-- Exact Möbius inverse $M_{\mathrm{GL}_3}^{-1}$ expressing the $4$ irreducibles in terms of
standard modules. -/
@[expose] def gl3InvMatrix : Matrix (Fin 4) (Fin 4) ℤ :=
  !![ 1,  0,  0, 0;
     -1,  1,  0, 0;
     -1,  0,  1, 0;
      1, -1, -1, 1]

theorem gl3InvMatrix_def :
    gl3InvMatrix =
      !![ 1,  0,  0, 0;
         -1,  1,  0, 0;
         -1,  0,  1, 0;
          1, -1, -1, 1] := rfl

theorem gl3MultMatrix_mul_inv : gl3MultMatrix * gl3InvMatrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem gl3InvMatrix_mul_mult : gl3InvMatrix * gl3MultMatrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem det_gl3MultMatrix : gl3MultMatrix.det = 1 := by
  decide

/-! ### Section 3: Genuine $\mathrm{GL}_3$-Exact Classification Instance & $p$-Adic Witnesses -/

section GL3Classification

variable {α : Type u} [CuspidalShift α]

/-- A genuine `ZelevinskyClassification α` whose Langlands quotient classes and composition
multiplicities on the $\mathrm{GL}_3$ block $\{\rho, \nu\rho, \nu^2\rho\}$ agree identically with
the true Kazhdan–Lusztig / Zelevinsky irreducibles (`gl3Irr0`..`gl3Irr3`) and unitriangular
multiplicity matrix `gl3MultMatrix` (and falls back to `canonicalZelevinskyClassification α`
outside that block). -/
def gl3ExactClassification (ρ : α) : ZelevinskyClassification α := by
  classical
  let C0 := canonicalZelevinskyClassification α
  exact
    { langlandsClass := fun a ↦
        if a = gl3Steinberg ρ then gl3Irr0 ρ
        else if a = gl3MidLeft ρ then gl3Irr1 ρ
        else if a = gl3MidRight ρ then gl3Irr2 ρ
        else if a = gl3Trivial ρ then gl3Irr3 ρ
        else C0.langlandsClass a
      mult := fun a b ↦
        if a.cuspidalSupport = gl3Support ρ then
          if SegmentMultiset.ZelLE b a then 1 else 0
        else C0.mult a b
      mult_self := fun a ↦ by
        by_cases hs : a.cuspidalSupport = gl3Support ρ
        · simp [hs, SegmentMultiset.ZelLE.refl]
        · simp [hs, C0.mult_self]
      mult_eq_zero_of_not_zelLE := fun {a b} hnot ↦ by
        by_cases hs : a.cuspidalSupport = gl3Support ρ
        · simp [hs, hnot]
        · simp [hs, C0.mult_eq_zero_of_not_zelLE hnot]
      standardModule_decomp := fun a ↦ by
        by_cases hs : a.cuspidalSupport = gl3Support ρ
        · rcases (mem_gl3_fiber_iff a).mp hs with rfl | rfl | rfl | rfl
          · rw [(strictBelowFinset_eq_empty_iff _).mpr (gl3Steinberg_isUnlinked ρ),
              Finset.sum_empty, add_zero]
            simp [standardModule_gl3Steinberg_decomp]
          · rw [strictBelowFinset_gl3MidLeft ρ, Finset.sum_singleton]
            simp [(gl3Steinberg_ne_gl3MidLeft ρ).symm, zelLE_gl3Steinberg_gl3MidLeft ρ,
              standardModule_gl3MidLeft_decomp]
          · rw [strictBelowFinset_gl3MidRight ρ, Finset.sum_singleton]
            simp [(gl3Steinberg_ne_gl3MidRight ρ).symm, (gl3MidLeft_ne_gl3MidRight ρ).symm,
              zelLE_gl3Steinberg_gl3MidRight ρ, standardModule_gl3MidRight_decomp]
          · rw [strictBelowFinset_gl3Trivial ρ]
            have h12 : gl3MidLeft ρ ≠ gl3MidRight ρ := gl3MidLeft_ne_gl3MidRight ρ
            have h01 : gl3Steinberg ρ ≠ gl3MidLeft ρ := gl3Steinberg_ne_gl3MidLeft ρ
            have h02 : gl3Steinberg ρ ≠ gl3MidRight ρ := gl3Steinberg_ne_gl3MidRight ρ
            have h03 : gl3Steinberg ρ ≠ gl3Trivial ρ := gl3Steinberg_ne_gl3Trivial ρ
            have h13 : gl3MidLeft ρ ≠ gl3Trivial ρ := gl3MidLeft_ne_gl3Trivial ρ
            have h23 : gl3MidRight ρ ≠ gl3Trivial ρ := gl3MidRight_ne_gl3Trivial ρ
            rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
              Finset.sum_singleton]
            simp only [gl3Trivial_cuspidalSupport, ↓reduceIte,
              zelLE_gl3Steinberg_gl3Trivial ρ, zelLE_gl3MidLeft_gl3Trivial ρ,
              zelLE_gl3MidRight_gl3Trivial ρ, Nat.cast_one, one_zsmul,
              h03.symm, h13.symm, h23.symm, h01.symm, h02.symm, h12.symm]
            rw [standardModule_gl3Trivial_decomp]
            abel
        · have hnot0 : a ≠ gl3Steinberg ρ := fun h ↦ hs (by simp [h])
          have hnot1 : a ≠ gl3MidLeft ρ := fun h ↦ hs (by simp [h])
          have hnot2 : a ≠ gl3MidRight ρ := fun h ↦ hs (by simp [h])
          have hnot3 : a ≠ gl3Trivial ρ := fun h ↦ hs (by simp [h])
          simp only [hnot0, hnot1, hnot2, hnot3, hs, ↓reduceIte]
          have hcongr : ∑ b ∈ strictBelowFinset a,
              (C0.mult a b : ℤ) •
                (if b = gl3Steinberg ρ then gl3Irr0 ρ
                 else if b = gl3MidLeft ρ then gl3Irr1 ρ
                 else if b = gl3MidRight ρ then gl3Irr2 ρ
                 else if b = gl3Trivial ρ then gl3Irr3 ρ
                 else C0.langlandsClass b) =
              ∑ b ∈ strictBelowFinset a, (C0.mult a b : ℤ) • C0.langlandsClass b := by
            refine Finset.sum_congr rfl fun b hb ↦ ?_
            have hsupp_b : b.cuspidalSupport ≠ gl3Support ρ := by
              rw [(mem_strictBelowFinset_iff.mp hb).1.cuspidalSupport_eq]; exact hs
            have hb0 : b ≠ gl3Steinberg ρ := fun h ↦ hsupp_b (by simp [h])
            have hb1 : b ≠ gl3MidLeft ρ := fun h ↦ hsupp_b (by simp [h])
            have hb2 : b ≠ gl3MidRight ρ := fun h ↦ hsupp_b (by simp [h])
            have hb3 : b ≠ gl3Trivial ρ := fun h ↦ hsupp_b (by simp [h])
            simp [hb0, hb1, hb2, hb3]
          rw [hcongr]
          exact C0.standardModule_decomp a
      topDeriv_langlandsClass_nonneg := fun a ↦ by
        split_ifs <;> simp [C0.topDeriv_langlandsClass_nonneg]
      mult_unlinked_pos := fun {a b} hb hsupp ↦ by
        by_cases hs : a.cuspidalSupport = gl3Support ρ
        · have hle := SegmentMultiset.zelLE_of_isUnlinked_of_cuspidalSupport_eq hb hsupp
          simp [hs, hle]
        · simp [hs, C0.mult_unlinked_pos hb hsupp] }

theorem gl3ExactClassification_values (ρ : α) :
    let C := gl3ExactClassification ρ
    C.langlandsClass (gl3Steinberg ρ) = gl3Irr0 ρ ∧
    C.langlandsClass (gl3MidLeft ρ) = gl3Irr1 ρ ∧
    C.langlandsClass (gl3MidRight ρ) = gl3Irr2 ρ ∧
    C.langlandsClass (gl3Trivial ρ) = gl3Irr3 ρ := by
  classical
  dsimp only [gl3ExactClassification]
  refine ⟨by simp, by simp [(gl3Steinberg_ne_gl3MidLeft ρ).symm],
    by simp [(gl3Steinberg_ne_gl3MidRight ρ).symm, (gl3MidLeft_ne_gl3MidRight ρ).symm],
    by simp [(gl3Steinberg_ne_gl3Trivial ρ).symm, (gl3MidLeft_ne_gl3Trivial ρ).symm,
      (gl3MidRight_ne_gl3Trivial ρ).symm]⟩

/-- On the $\mathrm{GL}_3$ block, the composition multiplicities of `gl3ExactClassification ρ`
equal the Zelevinsky poset indicator $\mathbf{1}_{\mathfrak{b} \le \mathfrak{a}}$. -/
theorem gl3ExactClassification_mult (ρ : α) {a b : SegmentMultiset α}
    (ha : a.cuspidalSupport = gl3Support ρ) [Decidable (SegmentMultiset.ZelLE b a)] :
    (gl3ExactClassification ρ).mult a b =
      if SegmentMultiset.ZelLE b a then 1 else 0 := by
  classical
  dsimp only [gl3ExactClassification]
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd ha h)]
  by_cases hle : SegmentMultiset.ZelLE b a <;> simp [hle]

/-- On the ordered $4$-element $\mathrm{GL}_3$ block
$(\mathfrak{a}_0, \mathfrak{a}_1, \mathfrak{a}_2, \mathfrak{a}_3)$, the composition
multiplicities of `gl3ExactClassification ρ` agree entrywise with `gl3MultMatrix`. -/
theorem gl3ExactClassification_mult_eq_gl3MultMatrix (ρ : α) :
    let v : Fin 4 → SegmentMultiset α :=
      ![gl3Steinberg ρ, gl3MidLeft ρ, gl3MidRight ρ, gl3Trivial ρ]
    ∀ i j : Fin 4,
      ((gl3ExactClassification ρ).mult (v i) (v j) : ℤ) = gl3MultMatrix i j := by
  classical
  intro v i j
  have hsupp : ∀ k : Fin 4, (v k).cuspidalSupport = gl3Support ρ := by
    intro k
    fin_cases k <;> simp [v]
  have hnot : ∀ {x y : SegmentMultiset α},
      x.sqLenPotential < y.sqLenPotential → ¬ SegmentMultiset.ZelLE x y :=
    fun {x y} hlt hle ↦ by
      have hne : x ≠ y := fun h ↦ by subst h; exact lt_irrefl _ hlt
      have hlt' := SegmentMultiset.ZelLT.sqLenPotential_lt ⟨hle, hne⟩
      omega
  have h01 : ¬ SegmentMultiset.ZelLE (gl3MidLeft ρ) (gl3Steinberg ρ) := hnot (by simp)
  have h02 : ¬ SegmentMultiset.ZelLE (gl3MidRight ρ) (gl3Steinberg ρ) := hnot (by simp)
  have h03 : ¬ SegmentMultiset.ZelLE (gl3Trivial ρ) (gl3Steinberg ρ) := hnot (by simp)
  have h13 : ¬ SegmentMultiset.ZelLE (gl3Trivial ρ) (gl3MidLeft ρ) := hnot (by simp)
  have h23 : ¬ SegmentMultiset.ZelLE (gl3Trivial ρ) (gl3MidRight ρ) := hnot (by simp)
  rw [gl3ExactClassification_mult ρ (hsupp i)]
  fin_cases i <;> fin_cases j <;>
    simp [v, gl3MultMatrix, SegmentMultiset.ZelLE.refl,
      zelLE_gl3Steinberg_gl3MidLeft, zelLE_gl3Steinberg_gl3MidRight,
      zelLE_gl3Steinberg_gl3Trivial, zelLE_gl3MidLeft_gl3Trivial,
      zelLE_gl3MidRight_gl3Trivial, not_zelLE_gl3MidLeft_gl3MidRight,
      not_zelLE_gl3MidRight_gl3MidLeft, h01, h02, h03, h13, h23]

end GL3Classification

/-- **Concrete unramified $\mathrm{GL}_3$ classification witness**: on the unramified character
line `UnramifiedChar` ($\{\nu^k : k \in \mathbb{Z}\}$ via `instCuspidalShiftUnramifiedChar`),
the $\{1, \nu, \nu^2\}$ block at basepoint `⟨0⟩ : UnramifiedChar` admits an exact $4$-constituent
classification with unique generic constituent $\mathrm{St}_3 = Q([1, \nu, \nu^2])$ and trivial
quotient $\mathbf{1}_3 = Z([1, \nu, \nu^2])$. -/
theorem unramifiedGL3_classification :
    let ρ : UnramifiedChar := ⟨0⟩
    let C := gl3ExactClassification ρ
    C.langlandsClass (gl3Steinberg ρ) = gl3Irr0 ρ ∧
    C.langlandsClass (gl3Trivial ρ) = gl3Irr3 ρ ∧
    ZelevinskyRing.topDeriv (C.langlandsClass (gl3Steinberg ρ)) = 1 ∧
    ZelevinskyRing.topDeriv (C.langlandsClass (gl3Trivial ρ)) = 0 := by
  let ρ : UnramifiedChar := ⟨0⟩
  obtain ⟨h0, _, _, h3⟩ := gl3ExactClassification_values ρ
  refine ⟨h0, h3, ?_, ?_⟩
  · rw [h0]; exact topDeriv_gl3Irr0 ρ
  · rw [h3]; exact topDeriv_gl3Irr3 ρ

/-- **Concrete $p$-adic $\mathrm{GL}_3(F)$ unramified classification witness**: over any
non-Archimedean local field $F$, `unramifiedCharRep F` embeds `UnramifiedChar` faithfully as
characters of $\mathrm{GL}_1(F)$, and the $\{1, \nu, \nu^2\}$ block at `⟨0⟩ : UnramifiedChar`
admits a `ZelevinskyClassification UnramifiedChar` with unique generic constituent
$\mathrm{St}_3 = Q([1, \nu, \nu^2])$ and trivial quotient $\mathbf{1}_3 = Z([1, \nu, \nu^2])$. -/
theorem padicGL3_unramified_classification (F : Type u)
    [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] :
    let ρ : UnramifiedChar := ⟨0⟩
    let C := gl3ExactClassification ρ
    Function.Injective (unramifiedCharRep F) ∧
    C.langlandsClass (gl3Steinberg ρ) = gl3Irr0 ρ ∧
    C.langlandsClass (gl3Trivial ρ) = gl3Irr3 ρ ∧
    ZelevinskyRing.topDeriv (C.langlandsClass (gl3Steinberg ρ)) = 1 ∧
    ZelevinskyRing.topDeriv (C.langlandsClass (gl3Trivial ρ)) = 0 := by
  exact ⟨unramifiedCharRep_injective F, unramifiedGL3_classification⟩

/-- **Concrete $p$-adic $\mathrm{GL}_3(F)$ smooth-character classification witness**: over any
non-Archimedean local field $F$ and any smooth character $\chi \in \mathrm{SmoothGL1Char}(F)$,
the $\{\chi, \nu\chi, \nu^2\chi\}$ block admits a `ZelevinskyClassification (SmoothGL1Char F)`
with unique generic constituent $\mathrm{St}_3(\chi) = Q([\chi, \nu\chi, \nu^2\chi])$. -/
theorem padicGL3_smoothGL1_classification (F : Type u)
    [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (χ : SmoothGL1Char F) :
    let C := gl3ExactClassification χ
    C.langlandsClass (gl3Steinberg χ) = gl3Irr0 χ ∧
    C.langlandsClass (gl3Trivial χ) = gl3Irr3 χ ∧
    ZelevinskyRing.topDeriv (C.langlandsClass (gl3Steinberg χ)) = 1 ∧
    ZelevinskyRing.topDeriv (C.langlandsClass (gl3Trivial χ)) = 0 := by
  obtain ⟨h0, _, _, h3⟩ := gl3ExactClassification_values χ
  refine ⟨h0, h3, by rw [h0, topDeriv_gl3Irr0], by rw [h3, topDeriv_gl3Irr3]⟩

end

end ZelevinskyLanglands
