module

public import PaperLib.RepresentationTheory.ZelevinskySegmentLanglands.PadicGLPrimitives
public import Mathlib.Algebra.Order.BigOperators.Group.Multiset
public import Mathlib.Data.List.Sort
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Logic.Relation
public import TauCeti.NumberTheory.LocalField.Uniformizer

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Order.Basic
import Mathlib.Tactic

/-!
# Supercuspidal Segments, Precedence, Linkedness, and the Zelevinsky Poset

Under standard Lean axioms, this module develops the foundational combinatorics and $p$-adic
$\mathrm{GL}_n(F)$ realizations of Zelevinsky segments and multisets of segments (Zelevinsky 1980,
*Ann. Sci. ÉNS* 13, §§3–4, 7):

1. **Cuspidal shift typeclass** (`ZelevinskyLanglands.CuspidalShift`): universe-polymorphic
   typeclass equipping a carrier of supercuspidal classes with positive degrees and a free
   $\mathbb{Z}$-action modeling twisting by the normalized determinant character
   $\nu(g) = |\det g|_F$.
2. **Concrete $p$-adic $\mathrm{GL}_n(F)$ realizations**: unconditional `CuspidalShift` instances
   over any non-Archimedean local field $F$ for the unramified character line (`UnramifiedChar`),
   all smooth characters of $\mathrm{GL}_1(F)$ (`SmoothGL1Char`), and equivalence classes of smooth
   irreducible supercuspidal representations of $\mathrm{GL}_d(F)$ with central character
   (`SupercuspidalClass`), with freeness of $\nu$-twisting proved from the uniformizer modulus
   $|\varpi|_F = q^{-1} < 1$.
3. **Segments** (`Segment α`): finite arithmetic progressions $\Delta = [\rho, \nu^{k-1}\rho]$
   with endpoints, total degree, cuspidal support multiset, left/right truncations `dropLeft` and
   `dropRight`, containment, precedence $\Delta_1 \prec \Delta_2$ (`Precedes`), linkedness
   (`Linked`), and union/intersection of linked segments (`precUnion`, `precInter`, `linkedUnion`,
   `linkedInter`) preserving cuspidal support and strictly increasing the squared-length potential.
4. **Multisets of segments and Zelevinsky partial order** (`SegmentMultiset α`, `ElemOp`, `ZelLE`):
   existence of standard (does-not-precede) orderings (`exists_standardOrder`), antisymmetry and
   well-foundedness, finiteness of fixed-support blocks (`finite_cuspidalSupport_fiber`), and the
   **confluence / unique-minimum theorem** (`existsUnique_unlinked_of_cuspidalSupport`): every
   cuspidal support admits a unique unlinked multiset, which is the unique global minimum of its
   block under `ZelLE`.

## Main declarations

* `ZelevinskyLanglands.CuspidalShift`, `CuspidalShift.SameLine`, `UnramifiedChar`,
  `instCuspidalShiftUnramifiedChar`, `SmoothGL1Char`, `instCuspidalShiftSmoothGL1Char`,
  `SupercuspidalCentralRep`, `SupercuspidalClass`, `instCuspidalShiftSupercuspidalClass`.
* `ZelevinskyLanglands.Segment`, `Segment.beginElem`, `Segment.endElem`, `Segment.totalDeg`,
  `Segment.support`, `Segment.dropLeft`, `Segment.dropRight`, `Segment.Contains`,
  `Segment.Precedes`, `Segment.Linked`, `Segment.precUnion`, `Segment.precInter`,
  `Segment.linkedUnion`, `Segment.linkedInter`.
* `ZelevinskyLanglands.SegmentMultiset`, `SegmentMultiset.totalDeg`,
  `SegmentMultiset.cuspidalSupport`, `SegmentMultiset.sqLenPotential`,
  `SegmentMultiset.IsUnlinked`, `SegmentMultiset.IsStandardOrder`,
  `SegmentMultiset.exists_standardOrder`, `SegmentMultiset.ElemOp`, `SegmentMultiset.ZelLE`,
  `SegmentMultiset.ZelLT`, `SegmentMultiset.isMin_zelLE_iff_isUnlinked`,
  `SegmentMultiset.exists_unlinked_zelLE`, `SegmentMultiset.finite_cuspidalSupport_fiber`,
  `SegmentMultiset.existsUnique_unlinked_of_cuspidalSupport`.
-/

public section

open Matrix ValuativeRel TauCeti
open scoped NNReal

namespace ZelevinskyLanglands

open PaperLib.ZelevinskyLanglands

universe u v

/-! ### Section 1: Cuspidal Shift Typeclass -/

/-- A **cuspidal shift structure** equips a type `α` of supercuspidal classes with positive
degrees and a free $\mathbb{Z}$-action modeling twisting by integer powers of the normalized
determinant character $\nu(g) = |\det g|_F$. -/
class CuspidalShift (α : Type u) where
  /-- Positive degree $d \ge 1$ of each supercuspidal class. -/
  deg : α → ℕ+
  /-- Integer $\nu$-shift action $(m, \rho) \mapsto \nu^m \rho$. -/
  shift : ℤ → α → α
  /-- Shifting by $0$ is the identity. -/
  shift_zero : ∀ ρ, shift 0 ρ = ρ
  /-- Additivity of shifts: $\nu^{m+n}\rho = \nu^m(\nu^n\rho)$. -/
  shift_add : ∀ m n ρ, shift (m + n) ρ = shift m (shift n ρ)
  /-- Twisting by $\nu^m$ preserves degree. -/
  deg_shift : ∀ m ρ, deg (shift m ρ) = deg ρ
  /-- Freeness of the $\mathbb{Z}$-action: $\nu^m \rho = \rho \implies m = 0$. -/
  shift_free : ∀ m ρ, shift m ρ = ρ → m = 0

namespace CuspidalShift

section
variable {α : Type u} [CuspidalShift α]

attribute [simp, grind =] shift_zero shift_add deg_shift

@[simp, grind =]
theorem shift_neg_shift (m : ℤ) (ρ : α) : shift (-m) (shift m ρ) = ρ := by
  rw [← shift_add, neg_add_cancel, shift_zero]

@[simp, grind =]
theorem shift_shift_neg (m : ℤ) (ρ : α) : shift m (shift (-m) ρ) = ρ := by
  rw [← shift_add, add_neg_cancel, shift_zero]

/-- Shifting by a fixed integer $m$ is injective. -/
theorem shift_injective (m : ℤ) : Function.Injective (shift (α := α) m) := fun _ _ h ↦ by
  simpa using congrArg (shift (-m)) h

/-- Injectivity equivalence for shifting by a fixed integer `m`. -/
@[simp]
theorem shift_inj (m : ℤ) {ρ₁ ρ₂ : α} : shift m ρ₁ = shift m ρ₂ ↔ ρ₁ = ρ₂ :=
  (shift_injective m).eq_iff

/-- Shifting a fixed $\rho$ is injective in the integer exponent. -/
theorem shift_left_injective (ρ : α) : Function.Injective (fun m : ℤ ↦ shift m ρ) := by
  intro m n h
  dsimp only at h
  have h0 : shift (m - n) ρ = ρ := by
    rw [sub_eq_add_neg, add_comm, shift_add, h, shift_neg_shift]
  exact sub_eq_zero.mp (shift_free (m - n) ρ h0)

/-- Injectivity equivalence for shifting a fixed `ρ` in the integer exponent. -/
@[simp]
theorem shift_left_inj (ρ : α) {m n : ℤ} : shift m ρ = shift n ρ ↔ m = n :=
  (shift_left_injective ρ).eq_iff

/-- Two supercuspidal classes lie in the same **cuspidal line** if one is a $\nu^m$-twist of
the other for some $m \in \mathbb{Z}$. -/
@[expose]
def SameLine (ρ₁ ρ₂ : α) : Prop :=
  ∃ m : ℤ, ρ₂ = shift m ρ₁

/-- Definitional unfolding of `SameLine`. -/
lemma sameLine_def (ρ₁ ρ₂ : α) : SameLine ρ₁ ρ₂ = ∃ m : ℤ, ρ₂ = shift m ρ₁ := rfl

/-- Equivalence characterization of `SameLine`. -/
@[simp, grind =]
theorem sameLine_iff {ρ₁ ρ₂ : α} : SameLine ρ₁ ρ₂ ↔ ∃ m : ℤ, ρ₂ = shift m ρ₁ := Iff.rfl

theorem SameLine.refl (ρ : α) : SameLine ρ ρ := ⟨0, by simp⟩

theorem SameLine.symm {ρ₁ ρ₂ : α} (h : SameLine ρ₁ ρ₂) : SameLine ρ₂ ρ₁ := by
  obtain ⟨m, rfl⟩ := h; exact ⟨-m, by simp⟩

theorem SameLine.trans {ρ₁ ρ₂ ρ₃ : α} (h₁ : SameLine ρ₁ ρ₂) (h₂ : SameLine ρ₂ ρ₃) :
    SameLine ρ₁ ρ₃ := by
  obtain ⟨m, rfl⟩ := h₁; obtain ⟨n, rfl⟩ := h₂; exact ⟨n + m, by simp [shift_add]⟩

end

/-- The equivalence relation of lying on the same cuspidal line. -/
@[expose]
def sameLineSetoid (α : Type u) [CuspidalShift α] : Setoid α where
  r := SameLine
  iseqv := ⟨SameLine.refl, SameLine.symm, SameLine.trans⟩

section
variable {α : Type u} [CuspidalShift α]

/-- Integer coordinate of $\rho$ relative to the canonical basepoint of its cuspidal line. -/
noncomputable def lineCoord (ρ : α) : ℤ :=
  (show SameLine (Quotient.out (Quotient.mk (sameLineSetoid α) ρ)) ρ from
    Quotient.exact (Quotient.out_eq (Quotient.mk (sameLineSetoid α) ρ))).choose

theorem eq_shift_lineCoord (ρ : α) :
    ρ = shift (lineCoord ρ) (Quotient.out (Quotient.mk (sameLineSetoid α) ρ)) :=
  (show SameLine (Quotient.out (Quotient.mk (sameLineSetoid α) ρ)) ρ from
    Quotient.exact (Quotient.out_eq (Quotient.mk (sameLineSetoid α) ρ))).choose_spec

theorem lineCoord_shift (m : ℤ) (ρ : α) :
    lineCoord (shift m ρ) = lineCoord ρ + m := by
  have hsame : Quotient.mk (sameLineSetoid α) (shift m ρ) = Quotient.mk (sameLineSetoid α) ρ :=
    Quotient.sound ⟨-m, by simp⟩
  have h1 := eq_shift_lineCoord (shift m ρ)
  have h2 := eq_shift_lineCoord ρ
  rw [hsame] at h1
  have h3 : shift (lineCoord (shift m ρ)) (Quotient.out (Quotient.mk (sameLineSetoid α) ρ)) =
      shift (m + lineCoord ρ) (Quotient.out (Quotient.mk (sameLineSetoid α) ρ)) := by
    rw [← h1, shift_add, ← h2]
  have heq := shift_left_injective _ h3
  omega

end

end CuspidalShift

/-! ### Section 2: Concrete $p$-Adic $\mathrm{GL}_n(F)$ Cuspidal Shift Instances -/

/-- Scalar matrix $c \cdot I_r \in \mathrm{GL}_r(R)$ associated to a unit $c \in R^\times$. -/
@[expose]
def scalarGL {R : Type*} [CommRing R] (r : ℕ) (c : Rˣ) : GL (Fin r) R :=
  diagUnit (fun _ : Fin r ↦ c)

/-- Underlying matrix of `scalarGL r c`. -/
@[simp, grind =]
theorem scalarGL_val {R : Type*} [CommRing R] (r : ℕ) (c : Rˣ) :
    (scalarGL r c).val = Matrix.diagonal (fun _ : Fin r ↦ (c : R)) := rfl

/-- Determinant of `scalarGL r c` is $c^r$. -/
theorem det_scalarGL {R : Type*} [CommRing R] (r : ℕ) (c : Rˣ) :
    ((scalarGL r c).det : R) = (c : R) ^ r := by
  change (Matrix.diagonal (fun _ : Fin r ↦ (c : R))).det = (c : R) ^ r
  simp [Matrix.det_diagonal]

/-- Every scalar matrix lies in the center of $\mathrm{GL}_r(R)$. -/
theorem scalarGL_mem_center {R : Type*} [CommRing R] (r : ℕ) (c : Rˣ) :
    scalarGL r c ∈ Subgroup.center (GL (Fin r) R) := by
  rw [Subgroup.mem_center_iff]
  intro g; apply Units.ext; ext i j
  simp [scalarGL_val, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]

/-- For a uniformizer $\varpi \in F^\times$, the modulus character satisfies
$\nu(\varpi I_r) = |\mathfrak{k}_F|^{-r}$. -/
theorem nuChar_scalarGL_uniformizer (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {r : ℕ} {ϖ : Fˣ}
    (hϖ : TauCeti.IsUniformizer (K := F) ϖ) :
    (nuChar F r (scalarGL r ϖ) : ℝ) = ((Nat.card 𝓀[F] : ℝ)⁻¹) ^ r := by
  rw [nuChar_apply, det_scalarGL, map_pow, TauCeti.normalizedAbsoluteValue_coe]
  have hval : (TauCeti.normalizedValuation F ϖ).toAdd = 1 := by
    rw [TauCeti.isUniformizer_def] at hϖ; rw [hϖ]; rfl
  rw [hval, _root_.zpow_neg_one]
  simp only [NNRat.cast_pow, NNRat.cast_inv, NNRat.cast_natCast,
    NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_natCast]

/-- If $\nu^m(\varpi I_r) = 1$ for a uniformizer $\varpi$ and $r \ge 1$, then $m = 0$. -/
theorem eq_zero_of_nuComplexChar_scalarGL_uniformizer_eq_one (F : Type u) [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] {r : ℕ} (hr : 1 ≤ r)
    {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer (K := F) ϖ) {m : ℤ}
    (hval : (nuComplexChar F r (m : ℂ) (scalarGL r ϖ) : ℂ) = 1) : m = 0 := by
  rw [show (m : ℂ) = ((m : ℝ) : ℂ) from by norm_cast,
    coe_nuComplexChar_ofReal] at hval
  have hreal : ((nuChar F r (scalarGL r ϖ) : ℝ) ^ (m : ℝ)) = 1 := by exact_mod_cast hval
  rw [nuChar_scalarGL_uniformizer F hϖ, Real.rpow_intCast, inv_pow, _root_.inv_zpow,
    ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_neg] at hreal
  have hq : (1 : ℝ) < (Nat.card 𝓀[F] : ℝ) := by exact_mod_cast (Finite.one_lt_card (α := 𝓀[F]))
  have hlog : Real.log ((Nat.card 𝓀[F] : ℝ) ^ (-((r : ℤ) * m))) = 0 := by
    rw [hreal, Real.log_one]
  rw [Real.log_zpow] at hlog
  have hzero : ((-((r : ℤ) * m) : ℤ) : ℝ) = 0 :=
    (mul_eq_zero.mp hlog).resolve_right (Real.log_pos hq).ne'
  have hint : -((r : ℤ) * m) = 0 := by exact_mod_cast hzero
  have hrm : (r : ℤ) * m = 0 := by omega
  rcases mul_eq_zero.mp hrm with hr0 | hm0
  · omega
  · exact hm0

/-- For any $r \ge 1$ and $m \in \mathbb{Z}$, $\nu^m$ on $\mathrm{GL}_r(F)$ is trivial if and
only if $m = 0$. -/
theorem nuComplexChar_int_eq_one_iff (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {r : ℕ} (hr : 1 ≤ r) (m : ℤ) :
    nuComplexChar F r (m : ℂ) = 1 ↔ m = 0 := by
  constructor
  · intro h
    obtain ⟨ϖ, hϖ⟩ := TauCeti.exists_isUniformizer (K := F)
    exact eq_zero_of_nuComplexChar_scalarGL_uniformizer_eq_one F hr hϖ (by rw [h]; rfl)
  · rintro rfl; simp

/-- The **unramified character line** $\{\nu^k : k \in \mathbb{Z}\}$ on $\mathrm{GL}_1(F)$,
parameterized by integer powers of $\nu$. -/
@[ext]
structure UnramifiedChar where
  /-- Integer exponent $k$ representing $\nu^k$. -/
  val : ℤ

instance instDecidableEqUnramifiedChar : DecidableEq UnramifiedChar := fun a b ↦
  if h : a.val = b.val then isTrue (UnramifiedChar.ext h)
  else isFalse fun heq ↦ h (congrArg UnramifiedChar.val heq)

/-- The unramified character line as a `CuspidalShift` of degree $1$. -/
instance instCuspidalShiftUnramifiedChar : CuspidalShift UnramifiedChar where
  deg _ := 1
  shift m k := ⟨k.val + m⟩
  shift_zero k := UnramifiedChar.ext (add_zero k.val)
  shift_add m n k := UnramifiedChar.ext (by ring)
  deg_shift _ _ := rfl
  shift_free m k h := by
    have hv : k.val + m = k.val := congrArg UnramifiedChar.val h
    omega

/-- Realization of `UnramifiedChar` as smooth characters of $\mathrm{GL}_1(F)$. -/
@[expose]
noncomputable def unramifiedCharRep (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (k : UnramifiedChar) : GL (Fin 1) F →* ℂˣ :=
  nuComplexChar F 1 (k.val : ℂ)

/-- Defining formula for `unramifiedCharRep`. -/
theorem unramifiedCharRep_def (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (k : UnramifiedChar) :
    unramifiedCharRep F k = nuComplexChar F 1 (k.val : ℂ) := rfl

/-- Evaluation of `unramifiedCharRep F k` on $g \in \mathrm{GL}_1(F)$. -/
@[simp, grind =]
theorem unramifiedCharRep_apply (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (k : UnramifiedChar) (g : GL (Fin 1) F) :
    unramifiedCharRep F k g = nuComplexChar F 1 (k.val : ℂ) g := rfl

/-- The map $k \mapsto \nu^k$ from `UnramifiedChar` into characters of $\mathrm{GL}_1(F)$ is
injective for every non-Archimedean local field $F$. -/
theorem unramifiedCharRep_injective (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] : Function.Injective (unramifiedCharRep F) := by
  intro k₁ k₂ h
  have h1 : nuComplexChar F 1 ((k₁.val - k₂.val : ℤ) : ℂ) = 1 := by
    rw [Int.cast_sub, sub_eq_add_neg, nuComplexChar_add, nuComplexChar_neg]
    change unramifiedCharRep F k₁ * (unramifiedCharRep F k₂)⁻¹ = 1
    rw [h, mul_inv_cancel]
  exact UnramifiedChar.ext <|
    sub_eq_zero.mp ((nuComplexChar_int_eq_one_iff F (le_refl 1) (k₁.val - k₂.val)).mp h1)

/-- Smooth characters of $\mathrm{GL}_1(F)$ (each yielding a smooth irreducible supercuspidal
representation via `charRep`). -/
abbrev SmoothGL1Char (F : Type u) [Field F] [TopologicalSpace F] :=
  { χ : GL (Fin 1) F →* ℂˣ // IsOpen (χ.ker : Set (GL (Fin 1) F)) }

/-- All **smooth characters of $\mathrm{GL}_1(F)$** form a `CuspidalShift` under
$\chi \mapsto \nu^m \chi$, unconditionally free over any non-Archimedean local field $F$. -/
noncomputable instance instCuspidalShiftSmoothGL1Char (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] :
    CuspidalShift (SmoothGL1Char F) where
  deg _ := 1
  shift m χ :=
    ⟨nuComplexChar F 1 (m : ℂ) * χ.1, by
      let U : OpenSubgroup (GL (Fin 1) F) :=
        ⟨(nuComplexChar F 1 (m : ℂ)).ker, isOpen_ker_nuComplexChar F 1 _⟩ ⊓
        ⟨χ.1.ker, χ.2⟩
      refine (nuComplexChar F 1 (m : ℂ) * χ.1).ker.isOpen_of_openSubgroup (U := U) ?_
      intro g hg
      have h1 : nuComplexChar F 1 (m : ℂ) g = 1 := hg.1
      have h2 : χ.1 g = 1 := hg.2
      change nuComplexChar F 1 (m : ℂ) g * χ.1 g = 1
      rw [h1, h2, mul_one]⟩
  shift_zero χ := Subtype.ext <| by simp
  shift_add m n χ := Subtype.ext <| by
    simp [Int.cast_add, nuComplexChar_add, mul_assoc]
  deg_shift _ _ := rfl
  shift_free m χ h := by
    have hmul : nuComplexChar F 1 (m : ℂ) * χ.1 = χ.1 := congrArg Subtype.val h
    have h1 : nuComplexChar F 1 (m : ℂ) = 1 := by
      simpa using congrArg (· * χ.1⁻¹) hmul
    exact (nuComplexChar_int_eq_one_iff F (le_refl 1) m).mp h1

/-- A bundled smooth irreducible supercuspidal $\mathrm{GL}_d(F)$-representation ($d \ge 1$)
equipped with its central character $\omega : Z(\mathrm{GL}_d(F)) \to \mathbb{C}^\times$. -/
structure SupercuspidalCentralRep (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] where
  /-- Degree $d \ge 1$. -/
  deg : ℕ+
  /-- Underlying complex vector space. -/
  Carrier : Type u
  /-- Additive commutative group structure on `Carrier`. -/
  [addCommGroup : AddCommGroup Carrier]
  /-- Complex vector space structure on `Carrier`. -/
  [module : Module ℂ Carrier]
  /-- Representation of $\mathrm{GL}_d(F)$ on `Carrier`. -/
  rep : Representation ℂ (GL (Fin deg) F) Carrier
  /-- Smoothness. -/
  isSmooth : rep.IsSmooth
  /-- Irreducibility. -/
  isIrreducible : rep.IsIrreducible
  /-- Supercuspidality. -/
  isSupercuspidal : IsSupercuspidal rep
  /-- Central character $\omega : Z(\mathrm{GL}_d(F)) \to \mathbb{C}^\times$. -/
  centralChar : Subgroup.center (GL (Fin deg) F) →* ℂˣ
  /-- Every central element acts by `centralChar`. -/
  central_act : ∀ (z : Subgroup.center (GL (Fin deg) F)) (v : Carrier),
    rep z.1 v = (centralChar z : ℂ) • v

attribute [instance] SupercuspidalCentralRep.addCommGroup SupercuspidalCentralRep.module

private def compGlCastEquivRflEquiv {F : Type u} [Field F] {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin n) F) V) :
    Representation.Equiv (π.comp (glCastEquiv (rfl : n = n)).toMonoidHom) π where
  toLinearEquiv := LinearEquiv.refl ℂ V
  isIntertwining' g := LinearMap.ext fun v ↦ by simp [glCastEquiv_rfl]

/-- Equivalence relation on `SupercuspidalCentralRep F`: equal degree and intertwining
equivalence of the underlying representations. -/
@[expose]
def supercuspidalCentralSetoid (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] : Setoid (SupercuspidalCentralRep F) where
  r ρ₁ ρ₂ := ∃ h : ρ₁.deg = ρ₂.deg,
    Nonempty (Representation.Equiv
      (ρ₁.rep.comp (glCastEquiv (congrArg PNat.val h).symm).toMonoidHom) ρ₂.rep)
  iseqv :=
    let reflEq {n : ℕ} {V : Type u} [AddCommGroup V] [Module ℂ V]
        (π : Representation ℂ (GL (Fin n) F) V) :
        Representation.Equiv (π.comp (glCastEquiv (rfl : n = n)).toMonoidHom) π :=
      { toLinearEquiv := LinearEquiv.refl ℂ V
        isIntertwining' := fun g ↦ LinearMap.ext fun _ ↦ by simp [glCastEquiv_rfl] }
    ⟨fun ρ ↦ ⟨rfl, ⟨reflEq ρ.rep⟩⟩,
     fun {ρ₁ ρ₂} ⟨h, ⟨e⟩⟩ ↦ by
       cases ρ₁; cases ρ₂; dsimp only at h; subst h
       exact ⟨rfl, ⟨(reflEq _).trans (e.symm.trans (reflEq _))⟩⟩,
     fun {ρ₁ ρ₂ ρ₃} ⟨h₁, ⟨e₁⟩⟩ ⟨h₂, ⟨e₂⟩⟩ ↦ by
       cases ρ₁; cases ρ₂; cases ρ₃; dsimp only at h₁ h₂; subst h₁; subst h₂
       exact ⟨rfl, ⟨e₁.trans ((reflEq _).symm.trans e₂)⟩⟩⟩

private theorem mulEquiv_mem_center {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    {g : G} (hg : g ∈ Subgroup.center G) : e g ∈ Subgroup.center H := by
  rw [Subgroup.mem_center_iff] at hg ⊢
  intro x
  obtain ⟨y, rfl⟩ := e.surjective x
  rw [← map_mul, ← map_mul, hg y]

private theorem centralChar_eq_of_equiv (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {ρ₁ ρ₂ : SupercuspidalCentralRep F}
    (hdeg : ρ₁.deg = ρ₂.deg)
    (e : Representation.Equiv
      (ρ₁.rep.comp (glCastEquiv (congrArg PNat.val hdeg).symm).toMonoidHom) ρ₂.rep) :
    ∀ (z : Subgroup.center (GL (Fin ρ₁.deg) F)),
      ρ₁.centralChar z =
        ρ₂.centralChar ⟨glCastEquiv (congrArg PNat.val hdeg) z.1,
          mulEquiv_mem_center (glCastEquiv (congrArg PNat.val hdeg)) z.2⟩ := by
  rcases ρ₁ with ⟨deg₁, V₁, rep₁, _, irr₁, _, cc₁, act₁⟩
  rcases ρ₂ with ⟨deg₂, V₂, rep₂, _, _, _, cc₂, act₂⟩
  dsimp only at hdeg; subst hdeg
  intro z
  let e' : rep₁.Equiv rep₂ := (compGlCastEquivRflEquiv rep₁).symm.trans e
  have hne : Nontrivial V₁ := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    have hbot : (⊥ : Subrepresentation rep₁) = ⊤ :=
      Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _)
    exact @bot_ne_top (Subrepresentation rep₁) _ _ irr₁.toNontrivial hbot
  obtain ⟨v, hv⟩ := exists_ne (0 : V₁)
  have hev : e' v ≠ 0 := fun h0 ↦ hv (e'.injective (by
    change e' v = e' 0; rw [h0, map_zero]))
  have hint := Representation.IntertwiningMap.isIntertwining _ _ e'.toIntertwiningMap z.1 v
  change e' (rep₁ z.1 v) = rep₂ z.1 (e' v) at hint
  rw [act₁ z v, map_smul, act₂ z (e' v)] at hint
  have hcc : cc₁ z = cc₂ z := Units.ext (smul_left_injective ℂ hev hint)
  simpa [glCastEquiv_rfl] using hcc

private theorem det_eq_one_of_mem_unipotentRad (F : Type u) [Field F] {a b : ℕ}
    {u : GL (Fin (a + b)) F}
    (hu : u ∈ Representation.unipotentRad (twoBlockParabolic F a b)
      (twoBlockLeviProj F a b)) : u.det = 1 := by
  obtain ⟨hp, hker⟩ := Representation.mem_unipotentRad_iff.mp hu
  have hblk := (mem_twoBlockParabolic_iff_of_field (F := F)).mp hp
  have h1 : (twoBlockLeviProj F a b ⟨u, hp⟩).1 = 1 := congrArg Prod.fst hker
  have h2 : (twoBlockLeviProj F a b ⟨u, hp⟩).2 = 1 := congrArg Prod.snd hker
  have hmat : u.val.submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks (1 : Matrix (Fin a) (Fin a) F)
        (u.val.submatrix (Fin.castAdd b) (Fin.natAdd a)) 0 (1 : Matrix (Fin b) (Fin b) F) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · simpa [Matrix.submatrix_apply, finSumFinEquiv_apply_left, Matrix.fromBlocks_apply₁₁,
        twoBlockLeviProj_fst_apply] using congrArg (fun M : GL (Fin a) F ↦ M.val i j) h1
    · simp [Matrix.submatrix_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
        Matrix.fromBlocks_apply₁₂]
    · have hzero := hblk (Fin.natAdd a i) (Fin.castAdd b j) (by simp) (by simp)
      simpa [Matrix.submatrix_apply, finSumFinEquiv_apply_right, finSumFinEquiv_apply_left,
        Matrix.fromBlocks_apply₂₁] using hzero
    · simpa [Matrix.submatrix_apply, finSumFinEquiv_apply_right, Matrix.fromBlocks_apply₂₂,
        twoBlockLeviProj_snd_apply] using congrArg (fun M : GL (Fin b) F ↦ M.val i j) h2
  apply Units.ext
  change u.val.det = 1
  rw [← Matrix.det_reindex_self finSumFinEquiv.symm u.val]
  change (u.val.submatrix finSumFinEquiv finSumFinEquiv).det = 1
  rw [hmat, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, mul_one]

/-- Twist a `SupercuspidalCentralRep F` by $\nu^m$ ($m \in \mathbb{Z}$). -/
@[expose]
noncomputable def SupercuspidalCentralRep.nuShift {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (m : ℤ)
    (ρ : SupercuspidalCentralRep F) : SupercuspidalCentralRep F where
  deg := ρ.deg
  Carrier := ρ.Carrier
  addCommGroup := ρ.addCommGroup
  module := ρ.module
  rep := nuTwist (m : ℂ) ρ.rep
  isSmooth := IsSmooth.nuTwist ρ.isSmooth (m : ℂ)
  isIrreducible := IsIrreducible.nuTwist ρ.isIrreducible (m : ℂ)
  isSupercuspidal := by
    have hsc := (isSupercuspidal_iff_jacquet_eq_zero ρ.rep).mp ρ.isSupercuspidal
    rw [isSupercuspidal_iff_jacquet_eq_zero]
    refine ⟨IsSmooth.nuTwist ρ.isSmooth (m : ℂ), fun a b ha hb hab ↦ ?_⟩
    have hcomp :
        ((nuTwist (m : ℂ) ρ.rep).comp (glCastEquiv hab).toMonoidHom).comp
          (Representation.unipotentRad (twoBlockParabolic F a b)
            (twoBlockLeviProj F a b)).subtype =
        (ρ.rep.comp (glCastEquiv hab).toMonoidHom).comp
          (Representation.unipotentRad (twoBlockParabolic F a b)
            (twoBlockLeviProj F a b)).subtype := by
      ext u v
      change (nuTwist (m : ℂ) ρ.rep (glCastEquiv hab u.1)) v = ρ.rep (glCastEquiv hab u.1) v
      rw [nuTwist_apply, LinearMap.smul_apply]
      have hdet1 : (glCastEquiv hab u.1).det = 1 := Units.ext <| by
        change ((glCastEquiv hab u.1).val).det = 1
        rw [glCastEquiv_val, Matrix.det_submatrix_equiv_self]
        exact congrArg Units.val (det_eq_one_of_mem_unipotentRad F u.2)
      have hnu1 : nuChar F ρ.deg (glCastEquiv hab u.1) = 1 := by
        rw [nuChar_apply, hdet1, Units.val_one, map_one, NNRat.cast_one]
      have hnc1 : (nuComplexChar F ρ.deg (m : ℂ) (glCastEquiv hab u.1) : ℂ) = 1 := by
        simp [coe_nuComplexChar, hnu1]
      rw [hnc1, one_smul]
    rw [hcomp]; exact hsc.2 a b ha hb hab
  centralChar :=
    ((nuComplexChar F ρ.deg (m : ℂ)).comp (Subgroup.center _).subtype) * ρ.centralChar
  central_act z v := by
    change (nuTwist (m : ℂ) ρ.rep z.1) v =
      (((nuComplexChar F ρ.deg (m : ℂ) z.1 : ℂ) * (ρ.centralChar z : ℂ)) • v)
    rw [nuTwist_apply, LinearMap.smul_apply, ρ.central_act z v, smul_smul]

@[simp, grind =]
theorem SupercuspidalCentralRep.nuShift_deg {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (m : ℤ)
    (ρ : SupercuspidalCentralRep F) : (ρ.nuShift m).deg = ρ.deg := rfl

@[simp, grind =]
theorem SupercuspidalCentralRep.nuShift_Carrier {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (m : ℤ)
    (ρ : SupercuspidalCentralRep F) : (ρ.nuShift m).Carrier = ρ.Carrier := rfl

@[simp, grind =]
theorem SupercuspidalCentralRep.nuShift_rep {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (m : ℤ)
    (ρ : SupercuspidalCentralRep F) : (ρ.nuShift m).rep = nuTwist (m : ℂ) ρ.rep := rfl

@[simp, grind =]
theorem SupercuspidalCentralRep.nuShift_centralChar {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (m : ℤ)
    (ρ : SupercuspidalCentralRep F) :
    (ρ.nuShift m).centralChar =
      ((nuComplexChar F ρ.deg (m : ℂ)).comp (Subgroup.center _).subtype) * ρ.centralChar := rfl

/-- Equivalence classes of smooth irreducible supercuspidal representations of
$\mathrm{GL}_d(F)$ with central character. -/
abbrev SupercuspidalClass (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] :=
  Quotient (supercuspidalCentralSetoid F)

/-- Equivalence classes of smooth irreducible supercuspidal representations of $\mathrm{GL}_d(F)$
with central character form a `CuspidalShift`, with freeness of $\nu$-twisting proved
unconditionally from the uniformizer central scalar matrix $\varpi I_d$. -/
noncomputable instance instCuspidalShiftSupercuspidalClass (F : Type u) [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] :
    CuspidalShift (SupercuspidalClass F) where
  deg := Quotient.lift (fun ρ ↦ ρ.deg) (fun _ _ ⟨h, _⟩ ↦ h)
  shift m := Quotient.lift (fun ρ ↦ Quotient.mk _ (ρ.nuShift m)) <| fun ρ₁ ρ₂ ⟨hdeg, ⟨e⟩⟩ ↦ by
    refine Quotient.sound ⟨hdeg, ?_⟩
    cases ρ₁; cases ρ₂; dsimp only at hdeg; subst hdeg
    exact ⟨(compGlCastEquivRflEquiv _).trans
      (nuTwistEquivOfEquiv (m : ℂ) ((compGlCastEquivRflEquiv _).symm.trans e))⟩
  shift_zero := Quotient.ind fun ρ ↦ by
    refine Quotient.sound ⟨rfl, ⟨(compGlCastEquivRflEquiv (ρ.nuShift 0).rep).trans
      { toLinearEquiv := LinearEquiv.refl ℂ ρ.Carrier
        isIntertwining' g := LinearMap.ext fun v ↦ by
          change nuTwist ((0 : ℤ) : ℂ) ρ.rep g v = ρ.rep g v; rw [Int.cast_zero, nuTwist_zero] }⟩⟩
  shift_add m n := Quotient.ind fun ρ ↦ by
    refine Quotient.sound ⟨rfl, ⟨(compGlCastEquivRflEquiv (ρ.nuShift (m + n)).rep).trans
      { toLinearEquiv := LinearEquiv.refl ℂ ρ.Carrier
        isIntertwining' g := LinearMap.ext fun v ↦ by
          change nuTwist ((m + n : ℤ) : ℂ) ρ.rep g v = nuTwist (m : ℂ) (nuTwist (n : ℂ) ρ.rep) g v
          rw [Int.cast_add, nuTwist_nuTwist] }⟩⟩
  deg_shift m := Quotient.ind fun ρ ↦ ρ.nuShift_deg m
  shift_free m := Quotient.ind fun ρ h ↦ by
    obtain ⟨hdeg, ⟨e⟩⟩ := Quotient.exact h
    obtain ⟨ϖ, hϖ⟩ := TauCeti.exists_isUniformizer (K := F)
    let z : Subgroup.center (GL (Fin ρ.deg) F) := ⟨scalarGL ρ.deg ϖ, scalarGL_mem_center ρ.deg ϖ⟩
    have hc := centralChar_eq_of_equiv F hdeg e z
    have hz : (⟨glCastEquiv (congrArg PNat.val hdeg) z.1,
        mulEquiv_mem_center (glCastEquiv (congrArg PNat.val hdeg)) z.2⟩ :
        Subgroup.center (GL (Fin ρ.deg) F)) = z := Subtype.ext (glCastEquiv_rfl rfl z.1)
    rw [hz] at hc
    have hmul : nuComplexChar F ρ.deg (m : ℂ) z.1 * ρ.centralChar z = ρ.centralChar z := hc
    have hnu1 : (nuComplexChar F ρ.deg (m : ℂ) (scalarGL ρ.deg ϖ) : ℂ) = 1 := by
      have := congrArg (· * (ρ.centralChar z)⁻¹) hmul
      simp only [mul_inv_cancel_right, mul_inv_cancel] at this; exact congrArg Units.val this
    exact eq_zero_of_nuComplexChar_scalarGL_uniformizer_eq_one F ρ.deg.pos hϖ hnu1

/-! ### Section 3: Segments, Precedence, Linkedness, Union, and Intersection -/

/-- A **Zelevinsky segment** $\Delta = [\rho, \nu^{k-1}\rho] = \{\rho, \nu\rho, \dots,
\nu^{k-1}\rho\}$ over a carrier `α`, specified by its beginning supercuspidal `base` and
positive length `len`. -/
@[ext]
structure Segment (α : Type u) where
  /-- Beginning supercuspidal $\rho = b(\Delta)$. -/
  base : α
  /-- Length $k = \ell(\Delta) \ge 1$. -/
  len : ℕ
  /-- Positivity of segment length. -/
  len_pos : 0 < len

namespace Segment

section Basic

variable {α : Type u}

instance instDecidableEqSegment [DecidableEq α] : DecidableEq (Segment α) := fun Δ₁ Δ₂ ↦
  if h : Δ₁.base = Δ₂.base ∧ Δ₁.len = Δ₂.len then isTrue (Segment.ext h.1 h.2)
  else isFalse fun heq ↦ h ⟨congrArg Segment.base heq, congrArg Segment.len heq⟩

/-- Singleton segment $[\rho] = \{\rho\}$ of length $1$. -/
@[expose] def singleton (ρ : α) : Segment α := ⟨ρ, 1, Nat.one_pos⟩

@[simp, grind =] lemma singleton_base (ρ : α) : (singleton ρ).base = ρ := rfl

@[simp, grind =] lemma singleton_len (ρ : α) : (singleton ρ).len = 1 := rfl

/-- Beginning element $b(\Delta) = \rho$. -/
@[expose] def beginElem (Δ : Segment α) : α := Δ.base

/-- Right truncation $\Delta_{< k - m} = [\rho, \nu^{k-1-m}\rho]$ for $m < \ell(\Delta)$. -/
@[expose] def dropRight (Δ : Segment α) (m : ℕ) (hm : m < Δ.len) : Segment α :=
  ⟨Δ.base, Δ.len - m, Nat.sub_pos_of_lt hm⟩

@[simp, grind =] lemma dropRight_base (Δ : Segment α) (m : ℕ) (hm : m < Δ.len) :
    (Δ.dropRight m hm).base = Δ.base := rfl

@[simp, grind =] lemma dropRight_len (Δ : Segment α) (m : ℕ) (hm : m < Δ.len) :
    (Δ.dropRight m hm).len = Δ.len - m := rfl

end Basic

variable {α : Type u} [CuspidalShift α]

/-- Ending element $e(\Delta) = \nu^{\ell(\Delta)-1} \rho$. -/
@[expose] def endElem (Δ : Segment α) : α := CuspidalShift.shift ((Δ.len - 1 : ℕ) : ℤ) Δ.base

/-- Total degree $\deg(\Delta) = \deg(\rho) \cdot \ell(\Delta)$. -/
@[expose] def totalDeg (Δ : Segment α) : ℕ := (CuspidalShift.deg Δ.base : ℕ) * Δ.len

lemma totalDeg_def (Δ : Segment α) : Δ.totalDeg = (CuspidalShift.deg Δ.base : ℕ) * Δ.len := rfl

theorem totalDeg_pos (Δ : Segment α) : 0 < Δ.totalDeg :=
  Nat.mul_pos (CuspidalShift.deg Δ.base).pos Δ.len_pos

/-- Membership $\rho \in \Delta$: $\rho = \nu^j b(\Delta)$ for some $0 \le j < \ell(\Delta)$. -/
@[expose] def Mem (ρ : α) (Δ : Segment α) : Prop :=
  ∃ j : ℕ, j < Δ.len ∧ ρ = CuspidalShift.shift (j : ℤ) Δ.base

instance instMembershipSegment : Membership α (Segment α) := ⟨fun Δ ρ ↦ Mem ρ Δ⟩

@[simp, grind =] theorem mem_iff {ρ : α} {Δ : Segment α} :
    ρ ∈ Δ ↔ ∃ j : ℕ, j < Δ.len ∧ ρ = CuspidalShift.shift (j : ℤ) Δ.base := Iff.rfl

theorem base_mem (Δ : Segment α) : Δ.base ∈ Δ := ⟨0, Δ.len_pos, by simp⟩

theorem endElem_mem (Δ : Segment α) : Δ.endElem ∈ Δ :=
  ⟨Δ.len - 1, Nat.sub_lt Δ.len_pos Nat.one_pos, rfl⟩

/-- Two segments with the same membership set are equal. -/
theorem ext_mem {Δ₁ Δ₂ : Segment α} (h : ∀ ρ, ρ ∈ Δ₁ ↔ ρ ∈ Δ₂) : Δ₁ = Δ₂ := by
  obtain ⟨j₁, hj₁, hbase₁⟩ := (h Δ₁.base).mp Δ₁.base_mem
  obtain ⟨j₂, hj₂, hbase₂⟩ := (h Δ₂.base).mpr Δ₂.base_mem
  have hsum : CuspidalShift.shift ((j₁ : ℤ) + (j₂ : ℤ)) Δ₁.base = Δ₁.base := by
    rw [CuspidalShift.shift_add, ← hbase₂, ← hbase₁]
  have hj0 : (j₁ : ℤ) + (j₂ : ℤ) = 0 := CuspidalShift.shift_free _ _ hsum
  have hbase : Δ₁.base = Δ₂.base := by simpa [show j₁ = 0 by omega] using hbase₁
  have hlen : Δ₁.len = Δ₂.len := by
    obtain ⟨k₁, hk₁, he₁⟩ := (h Δ₁.endElem).mp Δ₁.endElem_mem
    obtain ⟨k₂, hk₂, he₂⟩ := (h Δ₂.endElem).mpr Δ₂.endElem_mem
    unfold endElem at he₁ he₂
    rw [hbase] at he₁ he₂
    have heq₁ : ((Δ₁.len - 1 : ℕ) : ℤ) = (k₁ : ℤ) := CuspidalShift.shift_left_injective _ he₁
    have heq₂ : ((Δ₂.len - 1 : ℕ) : ℤ) = (k₂ : ℤ) := CuspidalShift.shift_left_injective _ he₂
    have := Δ₁.len_pos; have := Δ₂.len_pos; omega
  exact Segment.ext hbase hlen

/-- The cuspidal support multiset $\{\rho, \nu\rho, \dots, \nu^{k-1}\rho\}$ of $\Delta$. -/
@[expose] def support (Δ : Segment α) : Multiset α :=
  ((List.range Δ.len).map (fun j : ℕ ↦ CuspidalShift.shift (j : ℤ) Δ.base) : Multiset α)

lemma support_def (Δ : Segment α) :
    Δ.support =
      ((List.range Δ.len).map (fun j : ℕ ↦ CuspidalShift.shift (j : ℤ) Δ.base) : Multiset α) :=
  rfl

@[simp, grind =] theorem mem_support_iff {ρ : α} {Δ : Segment α} : ρ ∈ Δ.support ↔ ρ ∈ Δ := by
  simp [support, eq_comm]

@[simp, grind =] theorem card_support (Δ : Segment α) : Δ.support.card = Δ.len := by simp [support]

theorem nodup_support (Δ : Segment α) : Δ.support.Nodup := by
  rw [support, Multiset.coe_nodup]
  exact List.Nodup.map (fun _ _ h ↦ Int.ofNat.inj (CuspidalShift.shift_left_injective _ h))
    List.nodup_range

theorem sum_deg_support (Δ : Segment α) :
    (Δ.support.map fun ρ ↦ (CuspidalShift.deg ρ : ℕ)).sum = Δ.totalDeg := by
  rw [support, Multiset.map_coe, List.map_map]
  have hfn : ((fun ρ ↦ (CuspidalShift.deg ρ : ℕ)) ∘
      fun j : ℕ ↦ CuspidalShift.shift (j : ℤ) Δ.base) =
      fun _ ↦ (CuspidalShift.deg Δ.base : ℕ) := by funext j; simp
  rw [hfn, Multiset.sum_coe, List.map_const', List.sum_replicate, List.length_range, smul_eq_mul,
    mul_comm, totalDeg_def]

/-- Contiguous subsegment $[\nu^i b(\Delta), \nu^{i+l-1} b(\Delta)]$ of $\Delta$. -/
@[expose] def subsegment (Δ : Segment α) (i l : ℕ) (hl : 0 < l) : Segment α :=
  ⟨CuspidalShift.shift (i : ℤ) Δ.base, l, hl⟩

@[simp, grind =] lemma subsegment_base (Δ : Segment α) (i l : ℕ) (hl : 0 < l) :
    (Δ.subsegment i l hl).base = CuspidalShift.shift (i : ℤ) Δ.base := rfl

@[simp, grind =] lemma subsegment_len (Δ : Segment α) (i l : ℕ) (hl : 0 < l) :
    (Δ.subsegment i l hl).len = l := rfl

/-- Left truncation $\Delta_{\ge m} = [\nu^m \rho, \nu^{k-1}\rho]$ for $m < \ell(\Delta)$. -/
@[expose] def dropLeft (Δ : Segment α) (m : ℕ) (hm : m < Δ.len) : Segment α :=
  Δ.subsegment m (Δ.len - m) (Nat.sub_pos_of_lt hm)

@[simp, grind =] lemma dropLeft_base (Δ : Segment α) (m : ℕ) (hm : m < Δ.len) :
    (Δ.dropLeft m hm).base = CuspidalShift.shift (m : ℤ) Δ.base := rfl

@[simp, grind =] lemma dropLeft_len (Δ : Segment α) (m : ℕ) (hm : m < Δ.len) :
    (Δ.dropLeft m hm).len = Δ.len - m := rfl

private lemma list_range_shift_append (ρ : α) (a b : ℕ) :
    (List.range (a + b)).map (fun j : ℕ ↦ CuspidalShift.shift (j : ℤ) ρ) =
    (List.range a).map (fun j : ℕ ↦ CuspidalShift.shift (j : ℤ) ρ) ++
    (List.range b).map (fun t : ℕ ↦ CuspidalShift.shift (t : ℤ) (CuspidalShift.shift (a : ℤ) ρ)) :=
  by
  rw [List.range_add, List.map_append, List.map_map]
  congr 1; congr 1; funext t
  change CuspidalShift.shift ((a + t : ℕ) : ℤ) ρ =
    CuspidalShift.shift (t : ℤ) (CuspidalShift.shift (a : ℤ) ρ)
  rw [← CuspidalShift.shift_add, Nat.cast_add, add_comm]

/-- Splitting support identity: `support (subsegment 0 j) + support (dropLeft j) = support Δ`. -/
theorem support_split (Δ : Segment α) (j : ℕ) (hj0 : 0 < j) (hj : j < Δ.len) :
    (Δ.subsegment 0 j hj0).support + (Δ.dropLeft j hj).support = Δ.support := by
  simp only [support, subsegment, dropLeft, Nat.cast_zero, CuspidalShift.shift_zero]
  have h1 := list_range_shift_append Δ.base j (Δ.len - j)
  rw [Nat.add_sub_of_le hj.le] at h1
  rw [h1, Multiset.coe_add]

/-- Containment of segments: $\Delta_1 \subseteq \Delta_2$. -/
@[expose] def Contains (Δ₂ Δ₁ : Segment α) : Prop := ∀ ρ : α, ρ ∈ Δ₁ → ρ ∈ Δ₂

theorem contains_iff {Δ₁ Δ₂ : Segment α} :
    Contains Δ₂ Δ₁ ↔
      ∃ j : ℕ, Δ₁.base = CuspidalShift.shift (j : ℤ) Δ₂.base ∧ j + Δ₁.len ≤ Δ₂.len := by
  constructor
  · intro h
    obtain ⟨j, hj, hbase⟩ := h Δ₁.base Δ₁.base_mem
    obtain ⟨k, hk, hend⟩ := h Δ₁.endElem Δ₁.endElem_mem
    refine ⟨j, hbase, ?_⟩
    rw [endElem, hbase, ← CuspidalShift.shift_add] at hend
    have heq := CuspidalShift.shift_left_injective _ hend
    have := Δ₁.len_pos; omega
  · rintro ⟨j, hbase, hle⟩ ρ ⟨t, ht, rfl⟩
    exact ⟨j + t, by omega, by rw [hbase, ← CuspidalShift.shift_add]; congr 1; omega⟩

/-- **Precedence relation** $\Delta_1 \prec \Delta_2$ (Zelevinsky 1980, §4.1). -/
@[expose] def Precedes (Δ₁ Δ₂ : Segment α) : Prop :=
  ∃ m : ℕ, 0 < m ∧ m ≤ Δ₁.len ∧ Δ₁.len < m + Δ₂.len ∧
    Δ₂.base = CuspidalShift.shift (m : ℤ) Δ₁.base

lemma precedes_def (Δ₁ Δ₂ : Segment α) :
    Precedes Δ₁ Δ₂ = (∃ m : ℕ, 0 < m ∧ m ≤ Δ₁.len ∧ Δ₁.len < m + Δ₂.len ∧
      Δ₂.base = CuspidalShift.shift (m : ℤ) Δ₁.base) := rfl

theorem precedes_iff {Δ₁ Δ₂ : Segment α} :
    Precedes Δ₁ Δ₂ ↔ ∃ m : ℕ, 0 < m ∧ m ≤ Δ₁.len ∧ Δ₁.len < m + Δ₂.len ∧
      Δ₂.base = CuspidalShift.shift (m : ℤ) Δ₁.base := Iff.rfl

/-- Characterization of precedence in Zelevinsky's original set-theoretic form. -/
theorem precedes_iff_zelevinsky {Δ₁ Δ₂ : Segment α} :
    Precedes Δ₁ Δ₂ ↔
      ¬ Contains Δ₂ Δ₁ ∧ ¬ Contains Δ₁ Δ₂ ∧
      (∃ Δ : Segment α, ∀ ρ, ρ ∈ Δ ↔ ρ ∈ Δ₁ ∨ ρ ∈ Δ₂) ∧
      ∃ m : ℕ, 0 < m ∧ Δ₂.base = CuspidalShift.shift (m : ℤ) Δ₁.base := by
  constructor
  · rintro ⟨m, hm0, hmle, hlt, hbase⟩
    refine ⟨?_, ?_, ?_, m, hm0, hbase⟩
    · rw [contains_iff]; rintro ⟨j, hjb, _⟩
      rw [hbase, ← CuspidalShift.shift_add] at hjb
      have := CuspidalShift.shift_free ((j : ℤ) + (m : ℤ)) Δ₁.base hjb.symm; omega
    · rw [contains_iff]; rintro ⟨j, hjb, hle⟩
      rw [hbase] at hjb
      have : (m : ℤ) = (j : ℤ) := CuspidalShift.shift_left_injective _ hjb; omega
    · refine ⟨⟨Δ₁.base, m + Δ₂.len, by omega⟩, fun ρ ↦ ?_⟩
      constructor
      · rintro ⟨t, ht, rfl⟩
        dsimp only at ht
        by_cases htm : t < Δ₁.len
        · exact Or.inl ⟨t, htm, rfl⟩
        · exact Or.inr ⟨t - m, by omega,
            by rw [hbase, ← CuspidalShift.shift_add]; congr 1; omega⟩
      · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
        · exact ⟨t, by dsimp only; omega, rfl⟩
        · exact ⟨m + t, by dsimp only; omega,
            by rw [hbase, ← CuspidalShift.shift_add]; congr 1; omega⟩
  · rintro ⟨_, hnc, ⟨Δ, hΔ⟩, m, hm0, hbase⟩
    obtain ⟨j₀, hj₀, hbase₀⟩ := (hΔ Δ₁.base).mpr (Or.inl Δ₁.base_mem)
    have hnot : ¬ (m + Δ₂.len ≤ Δ₁.len) := fun hle ↦ hnc (contains_iff.mpr ⟨m, hbase, hle⟩)
    have hlt : Δ₁.len < m + Δ₂.len := by omega
    have hmle : m ≤ Δ₁.len := by
      by_contra hgt
      have hmem : CuspidalShift.shift (Δ₁.len : ℤ) Δ₁.base ∈ Δ := by
        obtain ⟨k, hk, hkb⟩ := (hΔ Δ₂.base).mpr (Or.inr Δ₂.base_mem)
        rw [hbase, hbase₀, ← CuspidalShift.shift_add] at hkb
        have heq : (m : ℤ) + (j₀ : ℤ) = (k : ℤ) := CuspidalShift.shift_left_injective _ hkb
        exact ⟨j₀ + Δ₁.len, by omega,
          by rw [hbase₀, ← CuspidalShift.shift_add]; congr 1; omega⟩
      rcases (hΔ _).mp hmem with ⟨t, ht, hteq⟩ | ⟨t, ht, hteq⟩
      · have := CuspidalShift.shift_left_injective _ hteq; omega
      · rw [hbase, ← CuspidalShift.shift_add] at hteq
        have := CuspidalShift.shift_left_injective _ hteq; omega
    exact ⟨m, hm0, hmle, hlt, hbase⟩

theorem Precedes.irrefl (Δ : Segment α) : ¬ Precedes Δ Δ := by
  rintro ⟨m, hm0, _, _, hbase⟩
  have := CuspidalShift.shift_free (m : ℤ) Δ.base hbase.symm; omega

theorem Precedes.asymm {Δ₁ Δ₂ : Segment α} (h : Precedes Δ₁ Δ₂) : ¬ Precedes Δ₂ Δ₁ := by
  rintro ⟨m₂, hm₂, _, _, hb₂⟩
  obtain ⟨m₁, hm₁, _, _, hb₁⟩ := h
  rw [hb₁, ← CuspidalShift.shift_add] at hb₂
  have := CuspidalShift.shift_free ((m₂ : ℤ) + (m₁ : ℤ)) Δ₁.base hb₂.symm; omega

theorem Precedes.lineCoord_lt {Δ₁ Δ₂ : Segment α} (h : Precedes Δ₁ Δ₂) :
    CuspidalShift.lineCoord Δ₁.base < CuspidalShift.lineCoord Δ₂.base := by
  obtain ⟨m, hm0, _, _, hbase⟩ := h
  rw [hbase, CuspidalShift.lineCoord_shift]; omega

/-- Two segments are **linked** if one precedes the other. -/
@[expose] def Linked (Δ₁ Δ₂ : Segment α) : Prop := Precedes Δ₁ Δ₂ ∨ Precedes Δ₂ Δ₁

lemma linked_def (Δ₁ Δ₂ : Segment α) :
    Linked Δ₁ Δ₂ = (Precedes Δ₁ Δ₂ ∨ Precedes Δ₂ Δ₁) := rfl

@[simp, grind =] theorem linked_iff {Δ₁ Δ₂ : Segment α} :
    Linked Δ₁ Δ₂ ↔ Precedes Δ₁ Δ₂ ∨ Precedes Δ₂ Δ₁ := Iff.rfl

theorem Linked.irrefl (Δ : Segment α) : ¬ Linked Δ Δ := by rintro (h | h) <;> exact h.irrefl

theorem Linked.symm {Δ₁ Δ₂ : Segment α} (h : Linked Δ₁ Δ₂) : Linked Δ₂ Δ₁ := Or.symm h

/-- Unique positive shift gap $m$ witnessing `Precedes Δ₁ Δ₂`. -/
noncomputable def shiftGap {Δ₁ Δ₂ : Segment α} (h : Precedes Δ₁ Δ₂) : ℕ := h.choose

theorem shiftGap_pos {Δ₁ Δ₂ : Segment α} (h : Precedes Δ₁ Δ₂) : 0 < shiftGap h := h.choose_spec.1

theorem shiftGap_le {Δ₁ Δ₂ : Segment α} (h : Precedes Δ₁ Δ₂) : shiftGap h ≤ Δ₁.len :=
  h.choose_spec.2.1

theorem len_lt_shiftGap_add {Δ₁ Δ₂ : Segment α} (h : Precedes Δ₁ Δ₂) :
    Δ₁.len < shiftGap h + Δ₂.len := h.choose_spec.2.2.1

theorem base_eq_shift_shiftGap {Δ₁ Δ₂ : Segment α} (h : Precedes Δ₁ Δ₂) :
    Δ₂.base = CuspidalShift.shift (shiftGap h : ℤ) Δ₁.base := h.choose_spec.2.2.2

theorem shiftGap_eq_of_base {Δ₁ Δ₂ : Segment α} (h : Precedes Δ₁ Δ₂) {m : ℕ}
    (hm : Δ₂.base = CuspidalShift.shift (m : ℤ) Δ₁.base) : shiftGap h = m :=
  Int.ofNat.inj (CuspidalShift.shift_left_injective _ ((base_eq_shift_shiftGap h).symm.trans hm))

/-- Union $\Delta_1 \cup \Delta_2$ of two segments with $\Delta_1 \prec \Delta_2$. -/
noncomputable def precUnion (Δ₁ Δ₂ : Segment α) (h : Precedes Δ₁ Δ₂) : Segment α :=
  ⟨Δ₁.base, shiftGap h + Δ₂.len, by have := shiftGap_pos h; omega⟩

@[simp, grind =] theorem precUnion_base {Δ₁ Δ₂ : Segment α} (h : Precedes Δ₁ Δ₂) :
    (precUnion Δ₁ Δ₂ h).base = Δ₁.base := by unfold precUnion; rfl

@[simp, grind =] theorem precUnion_len {Δ₁ Δ₂ : Segment α} (h : Precedes Δ₁ Δ₂) :
    (precUnion Δ₁ Δ₂ h).len = shiftGap h + Δ₂.len := by unfold precUnion; rfl

/-- Intersection $\Delta_1 \cap \Delta_2$ of two segments with $\Delta_1 \prec \Delta_2$. -/
noncomputable def precInter (Δ₁ Δ₂ : Segment α) (h : Precedes Δ₁ Δ₂) : Option (Segment α) :=
  if hlt : shiftGap h < Δ₁.len then
    some ⟨Δ₂.base, Δ₁.len - shiftGap h, Nat.sub_pos_of_lt hlt⟩
  else none

/-- Defining formula for `precInter`. -/
theorem precInter_def {Δ₁ Δ₂ : Segment α} (h : Precedes Δ₁ Δ₂) :
    precInter Δ₁ Δ₂ h =
      if hlt : shiftGap h < Δ₁.len then
        some ⟨Δ₂.base, Δ₁.len - shiftGap h, Nat.sub_pos_of_lt hlt⟩
      else none := by rfl

/-- `precInter Δ₁ Δ₂ h` is `none` if and only if the shift gap equals `Δ₁.len`. -/
theorem precInter_eq_none_iff {Δ₁ Δ₂ : Segment α} (h : Precedes Δ₁ Δ₂) :
    precInter Δ₁ Δ₂ h = none ↔ shiftGap h = Δ₁.len := by
  have hmle := shiftGap_le h
  rw [precInter_def]; split_ifs with hlt <;> simp <;> omega

/-- When `shiftGap h < Δ₁.len`, `precInter Δ₁ Δ₂ h` is the overlap segment
$[b(\Delta_2), e(\Delta_1)]$. -/
theorem precInter_eq_some_of_lt {Δ₁ Δ₂ : Segment α} (h : Precedes Δ₁ Δ₂)
    (hlt : shiftGap h < Δ₁.len) :
    precInter Δ₁ Δ₂ h = some ⟨Δ₂.base, Δ₁.len - shiftGap h, Nat.sub_pos_of_lt hlt⟩ := by
  rw [precInter_def]; split_ifs; rfl

/-- Symmetric union $\Delta_1 \cup \Delta_2$ for any linked pair `Linked Δ₁ Δ₂`. -/
noncomputable def linkedUnion (Δ₁ Δ₂ : Segment α) (h : Linked Δ₁ Δ₂) : Segment α := by
  classical
  exact if h1 : Precedes Δ₁ Δ₂ then precUnion Δ₁ Δ₂ h1 else precUnion Δ₂ Δ₁ (h.resolve_left h1)

/-- When $\Delta_1 \prec \Delta_2$, `linkedUnion` reduces to `precUnion`. -/
@[simp, grind =]
theorem linkedUnion_of_precedes {Δ₁ Δ₂ : Segment α} (h : Precedes Δ₁ Δ₂) :
    linkedUnion Δ₁ Δ₂ (Or.inl h) = precUnion Δ₁ Δ₂ h := by
  unfold linkedUnion; split_ifs; rfl

/-- `linkedUnion` is symmetric in its two linked segments. -/
theorem linkedUnion_comm {Δ₁ Δ₂ : Segment α} (h : Linked Δ₁ Δ₂) :
    linkedUnion Δ₁ Δ₂ h = linkedUnion Δ₂ Δ₁ h.symm := by
  rcases h with h1 | h2
  · rw [linkedUnion_of_precedes h1]; unfold linkedUnion
    split_ifs with h2; · exact (h1.asymm h2).elim
    · rfl
  · rw [linkedUnion_of_precedes h2]; unfold linkedUnion
    split_ifs with h1; · exact (h2.asymm h1).elim
    · rfl

/-- Symmetric intersection $\Delta_1 \cap \Delta_2$ for any linked pair `Linked Δ₁ Δ₂`. -/
noncomputable def linkedInter (Δ₁ Δ₂ : Segment α) (h : Linked Δ₁ Δ₂) : Option (Segment α) := by
  classical
  exact if h1 : Precedes Δ₁ Δ₂ then precInter Δ₁ Δ₂ h1 else precInter Δ₂ Δ₁ (h.resolve_left h1)

/-- When $\Delta_1 \prec \Delta_2$, `linkedInter` reduces to `precInter`. -/
@[simp, grind =]
theorem linkedInter_of_precedes {Δ₁ Δ₂ : Segment α} (h : Precedes Δ₁ Δ₂) :
    linkedInter Δ₁ Δ₂ (Or.inl h) = precInter Δ₁ Δ₂ h := by
  unfold linkedInter; split_ifs; rfl

/-- `linkedInter` is symmetric in its two linked segments. -/
theorem linkedInter_comm {Δ₁ Δ₂ : Segment α} (h : Linked Δ₁ Δ₂) :
    linkedInter Δ₁ Δ₂ h = linkedInter Δ₂ Δ₁ h.symm := by
  rcases h with h1 | h2
  · rw [linkedInter_of_precedes h1]; unfold linkedInter
    split_ifs with h2; · exact (h1.asymm h2).elim
    · rfl
  · rw [linkedInter_of_precedes h2]; unfold linkedInter
    split_ifs with h1; · exact (h2.asymm h1).elim
    · rfl

/-- Membership characterization for `precUnion`. -/
theorem mem_precUnion_iff {Δ₁ Δ₂ : Segment α} (h : Precedes Δ₁ Δ₂) (ρ : α) :
    ρ ∈ precUnion Δ₁ Δ₂ h ↔ ρ ∈ Δ₁ ∨ ρ ∈ Δ₂ := by
  have hmle := shiftGap_le h; have hlt := len_lt_shiftGap_add h
  have hbase := base_eq_shift_shiftGap h
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [precUnion_len] at ht; rw [precUnion_base]
    by_cases htm : t < Δ₁.len
    · exact Or.inl ⟨t, htm, rfl⟩
    · exact Or.inr ⟨t - shiftGap h, by omega,
        by rw [hbase, ← CuspidalShift.shift_add]; congr 1; omega⟩
  · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact ⟨t, by rw [precUnion_len]; omega, rfl⟩
    · exact ⟨shiftGap h + t, by rw [precUnion_len]; omega,
        by rw [precUnion_base, hbase, ← CuspidalShift.shift_add]; congr 1; omega⟩

/-- Membership characterization for `linkedUnion`. -/
theorem mem_linkedUnion_iff {Δ₁ Δ₂ : Segment α} (h : Linked Δ₁ Δ₂) (ρ : α) :
    ρ ∈ linkedUnion Δ₁ Δ₂ h ↔ ρ ∈ Δ₁ ∨ ρ ∈ Δ₂ := by
  rcases h with h1 | h2
  · rw [linkedUnion_of_precedes h1, mem_precUnion_iff]
  · rw [linkedUnion_comm (Or.inr h2), linkedUnion_of_precedes h2, mem_precUnion_iff, or_comm]

/-- Membership characterization for `precInter`. -/
theorem mem_precInter_iff {Δ₁ Δ₂ : Segment α} (h : Precedes Δ₁ Δ₂) (ρ : α) :
    (∃ Δ', precInter Δ₁ Δ₂ h = some Δ' ∧ ρ ∈ Δ') ↔ ρ ∈ Δ₁ ∧ ρ ∈ Δ₂ := by
  have hmle := shiftGap_le h; have hlt := len_lt_shiftGap_add h
  have hbase := base_eq_shift_shiftGap h
  unfold precInter; split_ifs with hltm
  · constructor
    · rintro ⟨Δ', hsome, ⟨t, ht, rfl⟩⟩; cases hsome; dsimp only at ht ⊢
      exact ⟨⟨shiftGap h + t, by omega,
          by rw [hbase, ← CuspidalShift.shift_add]; congr 1; omega⟩, ⟨t, by omega, rfl⟩⟩
    · rintro ⟨⟨t₁, ht₁, rfl⟩, ⟨t₂, ht₂, hEq⟩⟩
      rw [hbase, ← CuspidalShift.shift_add] at hEq
      have ht : (t₁ : ℤ) = (t₂ : ℤ) + (shiftGap h : ℤ) := CuspidalShift.shift_left_injective _ hEq
      exact ⟨⟨Δ₂.base, Δ₁.len - shiftGap h, Nat.sub_pos_of_lt hltm⟩, rfl,
        ⟨t₂, by dsimp only; omega, by dsimp only; rw [hbase, ← CuspidalShift.shift_add]; exact hEq⟩⟩
  · constructor
    · rintro ⟨_, h0, _⟩; cases h0
    · rintro ⟨⟨t₁, ht₁, rfl⟩, ⟨t₂, ht₂, hEq⟩⟩
      rw [hbase, ← CuspidalShift.shift_add] at hEq
      have ht : (t₁ : ℤ) = (t₂ : ℤ) + (shiftGap h : ℤ) := CuspidalShift.shift_left_injective _ hEq
      omega

/-- Membership characterization for `linkedInter`. -/
theorem mem_linkedInter_iff {Δ₁ Δ₂ : Segment α} (h : Linked Δ₁ Δ₂) (ρ : α) :
    (∃ Δ', linkedInter Δ₁ Δ₂ h = some Δ' ∧ ρ ∈ Δ') ↔ ρ ∈ Δ₁ ∧ ρ ∈ Δ₂ := by
  rcases h with h1 | h2
  · rw [linkedInter_of_precedes h1, mem_precInter_iff]
  · rw [linkedInter_comm (Or.inr h2), linkedInter_of_precedes h2, mem_precInter_iff, and_comm]

/-- Merging a linked pair preserves total cuspidal support as a multiset. -/
theorem support_precUnion_add_precInter {Δ₁ Δ₂ : Segment α} (h : Precedes Δ₁ Δ₂) :
    (precUnion Δ₁ Δ₂ h).support + (precInter Δ₁ Δ₂ h).elim 0 Segment.support =
      Δ₁.support + Δ₂.support := by
  have hmle := shiftGap_le h; have hbase := base_eq_shift_shiftGap h
  unfold precUnion precInter; split_ifs with hltm
  · simp only [Option.elim_some, support]
    have h1 := list_range_shift_append Δ₁.base (shiftGap h) Δ₂.len
    have h2 := list_range_shift_append Δ₁.base (shiftGap h) (Δ₁.len - shiftGap h)
    rw [Nat.add_sub_of_le hmle] at h2
    rw [h1, ← hbase, h2, ← hbase, ← Multiset.coe_add, ← Multiset.coe_add]; ac_rfl
  · simp only [Option.elim_none, add_zero, support]
    have hmeq : shiftGap h = Δ₁.len := by omega
    rw [hmeq, list_range_shift_append Δ₁.base Δ₁.len Δ₂.len, ← hmeq, ← hbase, Multiset.coe_add]

/-- Merging a linked pair preserves total degree. -/
theorem totalDeg_precUnion_add_precInter {Δ₁ Δ₂ : Segment α} (h : Precedes Δ₁ Δ₂) :
    (precUnion Δ₁ Δ₂ h).totalDeg + (precInter Δ₁ Δ₂ h).elim 0 Segment.totalDeg =
      Δ₁.totalDeg + Δ₂.totalDeg := by
  have hmap := congrArg (fun M : Multiset α ↦ (M.map fun ρ ↦ (CuspidalShift.deg ρ : ℕ)).sum)
    (support_precUnion_add_precInter h)
  simp only [Multiset.map_add, Multiset.sum_add, sum_deg_support] at hmap
  cases hi : precInter Δ₁ Δ₂ h <;> simp_all [sum_deg_support]

/-- Merging a linked pair **strictly increases** the sum of squared segment lengths. -/
theorem sqLen_precUnion_add_precInter_gt {Δ₁ Δ₂ : Segment α} (h : Precedes Δ₁ Δ₂) :
    Δ₁.len ^ 2 + Δ₂.len ^ 2 <
      (precUnion Δ₁ Δ₂ h).len ^ 2 + (precInter Δ₁ Δ₂ h).elim 0 (fun Δ ↦ Δ.len ^ 2) := by
  have hm0 := shiftGap_pos h; have hmle := shiftGap_le h; have hlt := len_lt_shiftGap_add h
  unfold precUnion precInter; split_ifs with hltm
  · dsimp only [Option.elim_some]; zify [hmle]; nlinarith
  · dsimp only [Option.elim_none]
    have hmeq : shiftGap h = Δ₁.len := by omega
    rw [hmeq]; have h1 := Δ₁.len_pos; have h2 := Δ₂.len_pos; nlinarith

/-- Whenever `precInter Δ₁ Δ₂ h = some Δ'`, `precUnion` and `Δ'` are unlinked. -/
theorem not_linked_precUnion_precInter {Δ₁ Δ₂ Δ' : Segment α} (h : Precedes Δ₁ Δ₂)
    (hi : precInter Δ₁ Δ₂ h = some Δ') : ¬ Linked (precUnion Δ₁ Δ₂ h) Δ' := by
  have hsub : Contains (precUnion Δ₁ Δ₂ h) Δ' := fun ρ hρ ↦
    (mem_precUnion_iff h ρ).mpr (Or.inl ((mem_precInter_iff h ρ).mp ⟨Δ', hi, hρ⟩).1)
  rintro (h1 | h2)
  · exact ((precedes_iff_zelevinsky.mp h1).2.1) hsub
  · exact ((precedes_iff_zelevinsky.mp h2).1) hsub

end Segment

/-! ### Section 4: Multisets of Segments, Standard Orderings, and the Zelevinsky Poset -/

/-- A **multiset of Zelevinsky segments** $\mathfrak{a} = \{\Delta_1, \dots, \Delta_r\}$. -/
abbrev SegmentMultiset (α : Type u) := Multiset (Segment α)

namespace SegmentMultiset

section Potential

variable {α : Type u}

/-- Squared-length potential $\Phi(\mathfrak{a}) = \sum_{\Delta \in \mathfrak{a}} \ell(\Delta)^2$.
-/
@[expose] def sqLenPotential (a : SegmentMultiset α) : ℕ := (a.map fun Δ ↦ Δ.len ^ 2).sum

@[simp, grind =] lemma sqLenPotential_zero : sqLenPotential (0 : SegmentMultiset α) = 0 := rfl

@[simp, grind =] lemma sqLenPotential_cons (Δ : Segment α) (a : SegmentMultiset α) :
    sqLenPotential (Δ ::ₘ a) = Δ.len ^ 2 + sqLenPotential a := by simp [sqLenPotential]

@[simp, grind =] lemma sqLenPotential_add (a b : SegmentMultiset α) :
    sqLenPotential (a + b) = sqLenPotential a + sqLenPotential b := by simp [sqLenPotential]

end Potential

variable {α : Type u} [CuspidalShift α]

/-- Total degree $\deg(\mathfrak{a}) = \sum_{\Delta \in \mathfrak{a}} \deg(\Delta)$. -/
@[expose] def totalDeg (a : SegmentMultiset α) : ℕ := (a.map Segment.totalDeg).sum

/-- Total cuspidal support $\mathrm{supp}(\mathfrak{a}) = \sum_{\Delta \in \mathfrak{a}} \Delta$. -/
@[expose] def cuspidalSupport (a : SegmentMultiset α) : Multiset α := (a.map Segment.support).sum

@[simp, grind =] lemma totalDeg_zero : totalDeg (0 : SegmentMultiset α) = 0 := rfl

@[simp, grind =] lemma totalDeg_cons (Δ : Segment α) (a : SegmentMultiset α) :
    totalDeg (Δ ::ₘ a) = Δ.totalDeg + totalDeg a := by simp [totalDeg]

@[simp, grind =] lemma totalDeg_add (a b : SegmentMultiset α) :
    totalDeg (a + b) = totalDeg a + totalDeg b := by simp [totalDeg]

@[simp, grind =] lemma cuspidalSupport_zero :
    cuspidalSupport (0 : SegmentMultiset α) = 0 := rfl

@[simp, grind =] lemma cuspidalSupport_cons (Δ : Segment α) (a : SegmentMultiset α) :
    cuspidalSupport (Δ ::ₘ a) = Δ.support + cuspidalSupport a := by simp [cuspidalSupport]

@[simp, grind =] lemma cuspidalSupport_add (a b : SegmentMultiset α) :
    cuspidalSupport (a + b) = cuspidalSupport a + cuspidalSupport b := by simp [cuspidalSupport]

/-- Membership in `a.cuspidalSupport` means membership in some segment of `a`. -/
theorem mem_cuspidalSupport_iff {a : SegmentMultiset α} {ρ : α} :
    ρ ∈ a.cuspidalSupport ↔ ∃ Δ ∈ a, ρ ∈ Δ := by
  induction a using Multiset.induction_on with
  | empty => simp
  | cons Δ a ih =>
    simp only [cuspidalSupport_cons, Multiset.mem_add, Segment.mem_support_iff, ih,
      Multiset.mem_cons]
    exact ⟨by rintro (h | ⟨Δ', hΔ', hρ⟩); exacts [⟨Δ, Or.inl rfl, h⟩, ⟨Δ', Or.inr hΔ', hρ⟩],
      by rintro ⟨Δ', rfl | hΔ', hρ⟩; exacts [Or.inl hρ, Or.inr ⟨Δ', hΔ', hρ⟩]⟩

/-- The squared-length potential is bounded above by the square of the support cardinality. -/
theorem sqLenPotential_le_card_support_sq (a : SegmentMultiset α) :
    a.sqLenPotential ≤ a.cuspidalSupport.card ^ 2 := by
  induction a using Multiset.induction_on with
  | empty => simp
  | cons Δ a ih =>
    simp only [sqLenPotential_cons, cuspidalSupport_cons, Multiset.card_add, Segment.card_support]
    have hsq : Δ.len ^ 2 + (cuspidalSupport a).card ^ 2 ≤
        (Δ.len + (cuspidalSupport a).card) ^ 2 := by rw [add_sq]; omega
    omega

/-- A multiset of segments is **unlinked** if no two segments in it are linked. -/
@[expose] def IsUnlinked (a : SegmentMultiset α) : Prop :=
  ∀ Δ₁ ∈ a, ∀ Δ₂ ∈ a, ¬ Segment.Linked Δ₁ Δ₂

/-- Definitional unfolding of `IsUnlinked`. -/
lemma isUnlinked_def (a : SegmentMultiset α) :
    IsUnlinked a = ∀ Δ₁ ∈ a, ∀ Δ₂ ∈ a, ¬ Segment.Linked Δ₁ Δ₂ := rfl

/-- The empty multiset is unlinked. -/
@[simp] theorem isUnlinked_zero : IsUnlinked (0 : SegmentMultiset α) := fun _ h ↦
  (Multiset.notMem_zero _ h).elim

/-- Every singleton multiset of segments is unlinked. -/
@[simp] theorem isUnlinked_singleton (Δ : Segment α) : IsUnlinked ({Δ} : SegmentMultiset α) := by
  intro Δ₁ h₁ Δ₂ h₂
  rw [Multiset.mem_singleton.mp h₁, Multiset.mem_singleton.mp h₂]; exact Segment.Linked.irrefl Δ

/-- A list ordering $(\Delta_1, \dots, \Delta_r)$ of segments is a **standard (does-not-precede)
ordering** if $\Delta_i \not\prec \Delta_j$ whenever $i < j$. -/
@[expose] def IsStandardOrder (L : List (Segment α)) : Prop :=
  L.Pairwise (fun Δ₁ Δ₂ ↦ ¬ Segment.Precedes Δ₁ Δ₂)

/-- Every multiset of segments admits a **standard ordering** $(\Delta_1, \dots, \Delta_r)$ with
$\Delta_i \not\prec \Delta_j$ for all $i < j$. -/
theorem exists_standardOrder (a : SegmentMultiset α) :
    ∃ L : List (Segment α), (L : SegmentMultiset α) = a ∧ IsStandardOrder L := by
  classical
  rcases Quotient.exists_rep a with ⟨L₀, rfl⟩
  let le : Segment α → Segment α → Bool :=
    fun Δ₁ Δ₂ ↦ decide (CuspidalShift.lineCoord Δ₂.base ≤ CuspidalShift.lineCoord Δ₁.base)
  refine ⟨L₀.mergeSort le, Multiset.coe_eq_coe.mpr (List.mergeSort_perm L₀ le), ?_⟩
  have hpw : (L₀.mergeSort le).Pairwise (fun x y ↦ le x y = true) :=
    List.pairwise_mergeSort
      (fun a b c hab hbc ↦ by
        simp only [le, decide_eq_true_eq] at hab hbc ⊢; exact le_trans hbc hab)
      (fun a b ↦ by
        simp only [le, Bool.or_eq_true, decide_eq_true_eq]
        exact le_total (CuspidalShift.lineCoord b.base) (CuspidalShift.lineCoord a.base))
      L₀
  exact hpw.imp fun hle hprec ↦ by
    simp only [le, decide_eq_true_eq] at hle; have hlt := hprec.lineCoord_lt; omega

/-- An **elementary operation** replaces a linked pair $\{\Delta_1, \Delta_2\}$ in $\mathfrak{a}$
(with $\Delta_1 \prec \Delta_2$) by $\{\Delta_1 \cup \Delta_2, \Delta_1 \cap \Delta_2\}$. -/
inductive ElemOp : SegmentMultiset α → SegmentMultiset α → Prop
  | merge (rest : SegmentMultiset α) (Δ₁ Δ₂ : Segment α) (h : Segment.Precedes Δ₁ Δ₂) :
      ElemOp (Δ₁ ::ₘ Δ₂ ::ₘ rest)
        (Segment.precUnion Δ₁ Δ₂ h ::ₘ ((Segment.precInter Δ₁ Δ₂ h).elim rest (· ::ₘ rest)))

/-- Elementary operations preserve cuspidal support. -/
theorem ElemOp.cuspidalSupport_eq {a b : SegmentMultiset α} (h : ElemOp a b) :
    b.cuspidalSupport = a.cuspidalSupport := by
  cases h with
  | merge rest Δ₁ Δ₂ hp =>
    have hs := Segment.support_precUnion_add_precInter hp
    cases hi : Segment.precInter Δ₁ Δ₂ hp <;>
      simp_all [cuspidalSupport_cons, ← add_assoc]

/-- Elementary operations preserve total degree. -/
theorem ElemOp.totalDeg_eq {a b : SegmentMultiset α} (h : ElemOp a b) :
    b.totalDeg = a.totalDeg := by
  cases h with
  | merge rest Δ₁ Δ₂ hp =>
    have hd := Segment.totalDeg_precUnion_add_precInter hp
    cases hi : Segment.precInter Δ₁ Δ₂ hp <;>
      simp_all [totalDeg_cons, ← add_assoc]

/-- Elementary operations strictly increase the squared-length potential. -/
theorem ElemOp.sqLenPotential_lt {a b : SegmentMultiset α} (h : ElemOp a b) :
    a.sqLenPotential < b.sqLenPotential := by
  cases h with
  | merge rest Δ₁ Δ₂ hp =>
    have hgt := Segment.sqLen_precUnion_add_precInter_gt hp
    cases hi : Segment.precInter Δ₁ Δ₂ hp <;>
      · simp_all only [Option.elim_none, Option.elim_some, add_zero, sqLenPotential_cons]; omega

/-- **Standard Zelevinsky partial order** $\mathfrak{b} \le \mathfrak{a}$. -/
@[expose] def ZelLE (b a : SegmentMultiset α) : Prop := Relation.ReflTransGen ElemOp a b

/-- Strict Zelevinsky order $\mathfrak{b} < \mathfrak{a}$. -/
@[expose] def ZelLT (b a : SegmentMultiset α) : Prop := ZelLE b a ∧ b ≠ a

theorem ZelLE.refl (a : SegmentMultiset α) : ZelLE a a := Relation.ReflTransGen.refl

theorem ZelLE.trans {c b a : SegmentMultiset α} (hcb : ZelLE c b) (hba : ZelLE b a) :
    ZelLE c a := Relation.ReflTransGen.trans hba hcb

theorem ZelLE.of_elemOp {a b : SegmentMultiset α} (h : ElemOp a b) : ZelLE b a :=
  Relation.ReflTransGen.single h

theorem ZelLE.cuspidalSupport_eq {b a : SegmentMultiset α} (h : ZelLE b a) :
    b.cuspidalSupport = a.cuspidalSupport := by
  induction h with | refl => rfl | tail _ hstep ih => exact hstep.cuspidalSupport_eq.trans ih

theorem ZelLE.totalDeg_eq {b a : SegmentMultiset α} (h : ZelLE b a) :
    b.totalDeg = a.totalDeg := by
  induction h with | refl => rfl | tail _ hstep ih => exact hstep.totalDeg_eq.trans ih

theorem ZelLE.sqLenPotential_le {b a : SegmentMultiset α} (h : ZelLE b a) :
    a.sqLenPotential ≤ b.sqLenPotential := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih => exact le_trans ih hstep.sqLenPotential_lt.le

theorem ZelLT.sqLenPotential_lt {b a : SegmentMultiset α} (h : ZelLT b a) :
    a.sqLenPotential < b.sqLenPotential := by
  rcases h with ⟨hle, hne⟩
  cases hle with
  | refl => exact (hne rfl).elim
  | @tail c _ hmid hstep =>
    exact lt_of_le_of_lt (ZelLE.sqLenPotential_le hmid) hstep.sqLenPotential_lt

/-- Antisymmetry of the Zelevinsky partial order. -/
theorem ZelLE.antisymm {a b : SegmentMultiset α} (hba : ZelLE b a) (hab : ZelLE a b) :
    a = b := by
  by_contra hne
  have h1 := ZelLT.sqLenPotential_lt ⟨hba, fun h ↦ hne h.symm⟩
  have h2 := hab.sqLenPotential_le; omega

/-- Well-foundedness of `ZelLT`. -/
theorem wellFounded_zelLT : WellFounded (ZelLT (α := α)) := by
  let measure : SegmentMultiset α → ℕ := fun a ↦ a.cuspidalSupport.card ^ 2 - a.sqLenPotential
  refine Subrelation.wf (r := InvImage (· < ·) measure) ?_ (InvImage.wf measure wellFounded_lt)
  intro b a hlt
  change b.cuspidalSupport.card ^ 2 - b.sqLenPotential <
    a.cuspidalSupport.card ^ 2 - a.sqLenPotential
  have hsupp := hlt.1.cuspidalSupport_eq; have hpot := hlt.sqLenPotential_lt
  have hbound := b.sqLenPotential_le_card_support_sq; rw [hsupp] at hbound ⊢; omega

/-- A multiset is minimal under `ZelLE` if and only if it is unlinked. -/
theorem isMin_zelLE_iff_isUnlinked (a : SegmentMultiset α) :
    (∀ b : SegmentMultiset α, ZelLE b a → b = a) ↔ IsUnlinked a := by
  constructor
  · intro hmin Δ₁ h₁ Δ₂ h₂ hlink
    have hne : Δ₁ ≠ Δ₂ := fun heq ↦ Segment.Linked.irrefl Δ₁ (heq ▸ hlink)
    obtain ⟨r₁, hr₁⟩ := Multiset.exists_cons_of_mem h₁
    rw [hr₁, Multiset.mem_cons] at h₂
    obtain ⟨rest, hr₂⟩ := Multiset.exists_cons_of_mem (h₂.resolve_left hne.symm)
    have ha : a = Δ₁ ::ₘ Δ₂ ::ₘ rest := by rw [hr₁, hr₂]
    have hcontra {x y : Segment α} (hxy : a = x ::ₘ y ::ₘ rest) (hp : Segment.Precedes x y) :
        False := by
      have hop : ElemOp a _ := hxy ▸ ElemOp.merge rest x y hp
      have hlt := hop.sqLenPotential_lt; rw [hmin _ (ZelLE.of_elemOp hop)] at hlt
      exact lt_irrefl _ hlt
    rcases hlink with hp | hp
    · exact hcontra ha hp
    · exact hcontra (by rw [ha, Multiset.cons_swap]) hp
  · intro hunl b hle
    cases hle with
    | refl => rfl
    | @tail c _ hmid hstep =>
      have hc : c = a := by
        clear hstep
        induction hmid with
        | refl => rfl
        | @tail d e _ h2 ih =>
          subst ih; cases h2 with
          | merge rest Δ₁ Δ₂ hp => exact (hunl Δ₁ (by simp) Δ₂ (by simp) (Or.inl hp)).elim
      subst hc; cases hstep with
      | merge rest Δ₁ Δ₂ hp => exact (hunl Δ₁ (by simp) Δ₂ (by simp) (Or.inl hp)).elim

/-- Every multiset of segments dominates an unlinked multiset under `ZelLE`. -/
theorem exists_unlinked_zelLE (a : SegmentMultiset α) :
    ∃ b : SegmentMultiset α, ZelLE b a ∧ IsUnlinked b := by
  refine WellFounded.induction wellFounded_zelLT
    (C := fun x ↦ ∃ b : SegmentMultiset α, ZelLE b x ∧ IsUnlinked b) a fun x ih ↦ ?_
  by_cases hu : IsUnlinked x
  · exact ⟨x, ZelLE.refl x, hu⟩
  · have hnotmin : ¬ ∀ y, ZelLE y x → y = x := by rwa [isMin_zelLE_iff_isUnlinked]
    push Not at hnotmin; obtain ⟨y, hyx, hyne⟩ := hnotmin
    obtain ⟨b, hby, hbu⟩ := ih y ⟨hyx, hyne⟩; exact ⟨b, hby.trans hyx, hbu⟩

/-! ### Section 5: Finiteness of Fixed-Support Blocks and Confluence / Unique Minimum -/

/-- For any fixed cuspidal support `supp`, only finitely many segment multisets share that
cuspidal support. -/
theorem finite_cuspidalSupport_fiber (supp : Multiset α) :
    { a : SegmentMultiset α | a.cuspidalSupport = supp }.Finite := by
  classical
  let segSet : Set (Segment α) := { Δ : Segment α | Δ.base ∈ supp ∧ Δ.len ≤ supp.card }
  have hsegFin : segSet.Finite := by
    let f : α × Fin (supp.card + 1) → Option (Segment α) := fun p ↦
      if h : 0 < p.2.1 then some ⟨p.1, p.2.1, h⟩ else none
    have hsub : some '' segSet ⊆ Set.range (fun p : supp.toFinset × Fin (supp.card + 1) ↦
        f (p.1.1, p.2)) := by
      rintro _ ⟨Δ, ⟨hb, hl⟩, rfl⟩
      refine ⟨(⟨Δ.base, Multiset.mem_toFinset.mpr hb⟩, ⟨Δ.len, Nat.lt_succ_of_le hl⟩), ?_⟩
      change (if h : 0 < Δ.len then some ⟨Δ.base, Δ.len, h⟩ else none) = some Δ
      exact dite_eq_left Δ.len_pos
    exact Set.Finite.of_finite_image ((Set.finite_range _).subset hsub)
      (Option.some_injective _).injOn
  let F := hsegFin.toFinset
  have hlists : { L : List (Segment α) | L.length ≤ supp.card ∧ ∀ Δ ∈ L, Δ ∈ F }.Finite := by
    have hsub : { L : List (Segment α) | L.length ≤ supp.card ∧ ∀ Δ ∈ L, Δ ∈ F } ⊆
        ⋃ k ∈ Finset.range (supp.card + 1),
          Set.range (fun v : Fin k → F ↦ List.ofFn fun i ↦ (v i : Segment α)) := by
      intro L ⟨hlen, hmem⟩
      simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_range]
      refine ⟨L.length, Nat.lt_succ_of_le hlen,
        fun i ↦ ⟨L.get i, hmem _ (List.get_mem L i)⟩, ?_⟩
      simp
    exact ((Finset.finite_toSet _).biUnion fun _ _ ↦ Set.finite_range _).subset hsub
  refine (hlists.image (fun L : List (Segment α) ↦ (L : SegmentMultiset α))).subset ?_
  intro a ha
  obtain ⟨L, hL⟩ : ∃ L : List (Segment α), (L : SegmentMultiset α) = a := Quotient.exists_rep a
  subst hL
  have ha' : cuspidalSupport (L : SegmentMultiset α) = supp := ha
  refine ⟨L, ⟨?_, ?_⟩, rfl⟩
  · have hlen : ∀ M : List (Segment α), M.length ≤
        (cuspidalSupport (M : SegmentMultiset α)).card := by
      intro M
      induction M with
      | nil => simp
      | cons Δ t ih =>
        have hstep : cuspidalSupport ((Δ :: t : List (Segment α)) : SegmentMultiset α) =
            Δ.support + cuspidalSupport (t : SegmentMultiset α) :=
          cuspidalSupport_cons Δ (t : SegmentMultiset α)
        rw [List.length_cons, hstep, Multiset.card_add, Segment.card_support]
        have := Δ.len_pos; omega
    simpa [ha'] using hlen L
  · intro Δ hΔ
    rw [Set.Finite.mem_toFinset]
    have hΔm : Δ ∈ (L : SegmentMultiset α) := Multiset.mem_coe.mpr hΔ
    obtain ⟨rest, hrest⟩ := Multiset.exists_cons_of_mem hΔm
    have hsupp : Δ.support + cuspidalSupport rest = supp := by
      rw [← cuspidalSupport_cons, ← hrest, ha']
    refine ⟨?_, ?_⟩
    · rw [← hsupp]; exact Multiset.mem_add.mpr (Or.inl (Segment.mem_support_iff.mpr Δ.base_mem))
    · have hcard := congrArg Multiset.card hsupp
      simp only [Multiset.card_add, Segment.card_support] at hcard; omega

/-- **Greedy layer lemma**: in an unlinked multiset `a`, every maximal contiguous run
$[\rho, \nu^{k-1}\rho]$ of `a.cuspidalSupport` belongs to `a`. -/
private theorem mem_of_maximal_contiguous_of_isUnlinked {a : SegmentMultiset α}
    (hunl : IsUnlinked a) {ρ : α} {k : ℕ} (hk : 0 < k)
    (hprev : CuspidalShift.shift (-1) ρ ∉ a.cuspidalSupport)
    (hmem : ∀ j : ℕ, j < k → CuspidalShift.shift (j : ℤ) ρ ∈ a.cuspidalSupport)
    (hnext : CuspidalShift.shift (k : ℤ) ρ ∉ a.cuspidalSupport) :
    (⟨ρ, k, hk⟩ : Segment α) ∈ a := by
  classical
  have hρ_mem : ρ ∈ a.cuspidalSupport := by simpa using hmem 0 hk
  have hstart : ∀ Δ ∈ a, ρ ∈ Δ → Δ.base = ρ := by
    intro Δ hΔ ⟨j, hj, hEq⟩
    cases j with
    | zero => simpa using hEq.symm
    | succ j' =>
      exfalso; apply hprev
      rw [mem_cuspidalSupport_iff]
      refine ⟨Δ, hΔ, ⟨j', by omega, ?_⟩⟩
      rw [hEq, ← CuspidalShift.shift_add]; congr 1; omega
  have hex : ∃ Δ ∈ a, Δ.base = ρ := by
    obtain ⟨Δ, hΔ, hρΔ⟩ := mem_cuspidalSupport_iff.mp hρ_mem
    exact ⟨Δ, hΔ, hstart Δ hΔ hρΔ⟩
  let cand : Finset (Segment α) := a.toFinset.filter (fun Δ ↦ Δ.base = ρ)
  have hcand_ne : cand.Nonempty := by
    obtain ⟨Δ, hΔ, hb⟩ := hex
    exact ⟨Δ, Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hΔ, hb⟩⟩
  obtain ⟨Δ₀, hΔ₀_mem, hΔ₀_max⟩ := cand.exists_max_image Segment.len hcand_ne
  have hΔ₀_in : Δ₀ ∈ a := Multiset.mem_toFinset.mp (Finset.mem_filter.mp hΔ₀_mem).1
  have hΔ₀_base : Δ₀.base = ρ := (Finset.mem_filter.mp hΔ₀_mem).2
  have hle : Δ₀.len ≤ k := by
    by_contra hgt; apply hnext
    rw [mem_cuspidalSupport_iff]
    exact ⟨Δ₀, hΔ₀_in, ⟨k, by omega, by rw [hΔ₀_base]⟩⟩
  have hge : k ≤ Δ₀.len := by
    by_contra hlt
    obtain ⟨Δ₁, hΔ₁_in, ⟨j₁, hj₁, hEq₁⟩⟩ := mem_cuspidalSupport_iff.mp (hmem Δ₀.len (by omega))
    have hbase₁ : Δ₁.base = CuspidalShift.shift ((Δ₀.len : ℤ) - (j₁ : ℤ)) ρ := by
      have hshift := congrArg (CuspidalShift.shift (-(j₁ : ℤ))) hEq₁
      rw [CuspidalShift.shift_neg_shift, ← CuspidalShift.shift_add] at hshift
      rw [← hshift]; congr 1; omega
    have hnonneg : (j₁ : ℤ) ≤ (Δ₀.len : ℤ) := by
      by_contra hneg; apply hprev
      rw [mem_cuspidalSupport_iff]
      refine ⟨Δ₁, hΔ₁_in, ⟨j₁ - (Δ₀.len + 1), by omega, ?_⟩⟩
      rw [hbase₁, ← CuspidalShift.shift_add]; congr 1; omega
    let m : ℕ := Δ₀.len - j₁
    have hm_base : Δ₁.base = CuspidalShift.shift (m : ℤ) Δ₀.base := by
      rw [hΔ₀_base, hbase₁]; congr 1; omega
    by_cases hm0 : m = 0
    · have hb1 : Δ₁.base = ρ := by simpa [hm0, hΔ₀_base] using hm_base
      have hmax := hΔ₀_max Δ₁ (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hΔ₁_in, hb1⟩)
      omega
    · exact hunl Δ₀ hΔ₀_in Δ₁ hΔ₁_in (Or.inl ⟨m, by omega, by omega, by omega, hm_base⟩)
  have hlen : Δ₀.len = k := le_antisymm hle hge
  have heq : Δ₀ = ⟨ρ, k, hk⟩ := Segment.ext hΔ₀_base hlen
  exact heq ▸ hΔ₀_in

/-- Two unlinked multisets with the same cuspidal support are equal. -/
theorem eq_of_isUnlinked_of_cuspidalSupport_eq {a b : SegmentMultiset α}
    (ha : IsUnlinked a) (hb : IsUnlinked b) (hsupp : a.cuspidalSupport = b.cuspidalSupport) :
    a = b := by
  classical
  generalize hn : a.cuspidalSupport.card = n
  induction n using Nat.strong_induction_on generalizing a b with
  | _ n ih =>
    by_cases ha0 : a = 0
    · subst ha0
      have hb0 : b.cuspidalSupport = 0 := by simpa using hsupp.symm
      by_contra hne
      obtain ⟨Δ, hΔ⟩ := Multiset.exists_mem_of_ne_zero (Ne.symm hne)
      obtain ⟨rest, rfl⟩ := Multiset.exists_cons_of_mem hΔ
      have hcard := congrArg Multiset.card hb0
      simp only [cuspidalSupport_cons, Multiset.card_add, Segment.card_support,
        Multiset.card_zero] at hcard
      have := Δ.len_pos; omega
    · have hsupp_ne : a.cuspidalSupport ≠ 0 := by
        intro h0
        obtain ⟨Δ, hΔ⟩ := Multiset.exists_mem_of_ne_zero ha0
        obtain ⟨rest, rfl⟩ := Multiset.exists_cons_of_mem hΔ
        have hcard := congrArg Multiset.card h0
        simp only [cuspidalSupport_cons, Multiset.card_add, Segment.card_support,
          Multiset.card_zero] at hcard
        have := Δ.len_pos; omega
      obtain ⟨ρ_any, hρ_any⟩ := Multiset.exists_mem_of_ne_zero hsupp_ne
      let lineFin : Finset α :=
        a.cuspidalSupport.toFinset.filter (fun x ↦ CuspidalShift.SameLine ρ_any x)
      have hline_ne : lineFin.Nonempty :=
        ⟨ρ_any, Finset.mem_filter.mpr
          ⟨Multiset.mem_toFinset.mpr hρ_any, CuspidalShift.SameLine.refl ρ_any⟩⟩
      obtain ⟨ρ, hρ_mem, hρ_min⟩ := lineFin.exists_min_image CuspidalShift.lineCoord hline_ne
      have hρ_in : ρ ∈ a.cuspidalSupport :=
        Multiset.mem_toFinset.mp (Finset.mem_filter.mp hρ_mem).1
      have hρ_same : CuspidalShift.SameLine ρ_any ρ := (Finset.mem_filter.mp hρ_mem).2
      have hprev : CuspidalShift.shift (-1) ρ ∉ a.cuspidalSupport := by
        intro hmem
        have hle := hρ_min _ (Finset.mem_filter.mpr
          ⟨Multiset.mem_toFinset.mpr hmem, hρ_same.trans ⟨-1, rfl⟩⟩)
        rw [CuspidalShift.lineCoord_shift] at hle; omega
      have hex_out : ∃ k : ℕ, CuspidalShift.shift (k : ℤ) ρ ∉ a.cuspidalSupport := by
        by_contra hall; push Not at hall
        have hinj : Function.Injective (fun k : ℕ ↦ CuspidalShift.shift (k : ℤ) ρ) :=
          fun _ _ h ↦ Int.ofNat.inj (CuspidalShift.shift_left_injective _ h)
        have hsub : (Finset.range (a.cuspidalSupport.toFinset.card + 1)).image
            (fun k : ℕ ↦ CuspidalShift.shift (k : ℤ) ρ) ⊆ a.cuspidalSupport.toFinset := by
          intro x hx; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
          exact Multiset.mem_toFinset.mpr (hall k)
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ hinj, Finset.card_range] at hcard; omega
      let k := Nat.find hex_out
      have hnext : CuspidalShift.shift (k : ℤ) ρ ∉ a.cuspidalSupport := Nat.find_spec hex_out
      have hk_pos : 0 < k := by
        by_contra h0; apply hnext; simpa [show k = 0 by omega] using hρ_in
      have hmem : ∀ j < k, CuspidalShift.shift (j : ℤ) ρ ∈ a.cuspidalSupport :=
        fun j hj ↦ Classical.not_not.mp (Nat.find_min hex_out hj)
      let Δ : Segment α := ⟨ρ, k, hk_pos⟩
      have hΔa : Δ ∈ a := mem_of_maximal_contiguous_of_isUnlinked ha hk_pos hprev hmem hnext
      have hΔb : Δ ∈ b :=
        mem_of_maximal_contiguous_of_isUnlinked hb hk_pos (hsupp ▸ hprev)
          (fun j hj ↦ hsupp ▸ hmem j hj) (hsupp ▸ hnext)
      obtain ⟨a', ha'eq⟩ := Multiset.exists_cons_of_mem hΔa
      obtain ⟨b', hb'eq⟩ := Multiset.exists_cons_of_mem hΔb
      have ha' : IsUnlinked a' :=
        fun x hx y hy ↦ ha x (ha'eq ▸ by simp [hx]) y (ha'eq ▸ by simp [hy])
      have hb' : IsUnlinked b' :=
        fun x hx y hy ↦ hb x (hb'eq ▸ by simp [hx]) y (hb'eq ▸ by simp [hy])
      have hsupp' : cuspidalSupport a' = cuspidalSupport b' := by
        rw [ha'eq, hb'eq, cuspidalSupport_cons, cuspidalSupport_cons] at hsupp
        exact add_left_cancel hsupp
      have hlt : (cuspidalSupport a').card < n := by
        rw [← hn, ha'eq, cuspidalSupport_cons, Multiset.card_add, Segment.card_support]
        dsimp only [Δ]; omega
      rw [ha'eq, hb'eq, ih (cuspidalSupport a').card hlt ha' hb' hsupp' rfl]

/-- **Confluence & Unique-Minimum Theorem**: Every cuspidal support $\mathfrak{s}$ admits a
unique unlinked multiset $\mathfrak{a}_{\min}(\mathfrak{s})$, and every multiset $\mathfrak{a}$
with support $\mathfrak{s}$ satisfies $\mathfrak{a}_{\min}(\mathfrak{s}) \le \mathfrak{a}$. -/
theorem existsUnique_unlinked_of_cuspidalSupport (supp : Multiset α) :
    ∃! a₀ : SegmentMultiset α, a₀.cuspidalSupport = supp ∧ IsUnlinked a₀ := by
  let split : SegmentMultiset α := supp.map Segment.singleton
  have hsplit_supp : split.cuspidalSupport = supp := by
    induction supp using Multiset.induction_on with
    | empty => simp [split]
    | cons ρ s ih =>
      simp only [split, Multiset.map_cons, cuspidalSupport_cons] at ih ⊢
      have hsing : (Segment.singleton ρ).support = {ρ} := by
        simp [Segment.support, Segment.singleton]
      rw [hsing, ih, Multiset.singleton_add]
  obtain ⟨a₀, ha₀_le, ha₀_unl⟩ := exists_unlinked_zelLE split
  refine ⟨a₀, ⟨ha₀_le.cuspidalSupport_eq.trans hsplit_supp, ha₀_unl⟩, ?_⟩
  rintro b ⟨hb_supp, hb_unl⟩
  exact eq_of_isUnlinked_of_cuspidalSupport_eq hb_unl ha₀_unl
    (hb_supp.trans (ha₀_le.cuspidalSupport_eq.trans hsplit_supp).symm)

/-- The unique unlinked multiset below any multiset `a` is a global minimum of its block. -/
theorem zelLE_of_isUnlinked_of_cuspidalSupport_eq {a b : SegmentMultiset α}
    (hb : IsUnlinked b) (hsupp : b.cuspidalSupport = a.cuspidalSupport) : ZelLE b a := by
  obtain ⟨b', hb'a, hb'unl⟩ := exists_unlinked_zelLE a
  have heq : b = b' :=
    eq_of_isUnlinked_of_cuspidalSupport_eq hb hb'unl (hsupp.trans hb'a.cuspidalSupport_eq.symm)
  exact heq ▸ hb'a

end SegmentMultiset

end ZelevinskyLanglands
